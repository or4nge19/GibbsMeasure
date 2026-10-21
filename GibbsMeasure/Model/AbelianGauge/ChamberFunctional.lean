/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberLawIsometry
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.GrassmannIntegral
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution
public import GibbsMeasure.Model.AbelianGauge.ImaginaryShift

/-!
# The Grassmann functional of the chamber law

For a Grassmann-valued integrand `G` of the photon configurations `(A, z)`, the unnormalized
functional of the photon coupled to the chamber fermion is ([LP1, eq:reg-functional])

  `Z_𝕋[G] = ∫ e^{-‖F‖²/2} ∫_𝕋 e^{-S_𝕋(A)} G(A, z) d(A, z)`,

`S_𝕋(A) = ψ̄ 𝒟_A ψ` the chamber action (`-S = ExteriorAlgebra.gaussianForm 𝒟`). This file owns it,
as the Grassmann functional `MeasureTheory.grassmannIntegral` of the Maxwell measure
`e^{-‖F‖²/2} d(A, z)` with the chamber action; the generators are `ψ_a = e (a, 0)` and
`ψ̄_a = e (a, 1)` of `κ ×ₗ Fin 2 → ℂ`, `κ` the chamber sites times the spin index.

## Main definitions

* `AbelianGauge.maxwellMeasure`: `e^{-‖F‖²/2} d(A, z)`.
* `AbelianGauge.chamberFunctional p γ w ρ M τ r G`: `Z_𝕋[G]`.
* `AbelianGauge.isometrySubst φ S S'`: the substitution of the generators by a lattice isometry
  `φ` with spin matrices `(S, S')`.

## Main results

* `chamberFunctional_eq_integral`: `Z[G] = ∫ e^{-‖F‖²/2} ∫dψ e^{-S} G d(A, z)`.
* **One object**: `chamberFunctional_algebraMap` (`Z[g] = ∫ e^{-‖F‖²/2} det 𝒟 g` for scalar
  `g`), `chamberFunctional_algebraMap_fromBlocks` (for `γ = diag(σ, -σ)` the integral of
  `photonFermionWeight · g`), `integral_chamberLaw_eq_chamberFunctional_div`
  (`∫ g dchamberLaw = Z[g] / Z[1]`).
* `chamberFunctional_add`, `chamberFunctional_smul`, `chamberFunctional_sum`: linearity.
* **The bound in the weighted coefficient norm**:
  `exists_norm_berezin_exp_gaussianForm_chamberDirac_mul_le`, `norm_chamberFunctional_le`: for
  `G = ∑ⱼ aⱼ Ψⱼ`, `|Z[G]| ≤ ∑ⱼ Kⱼ ∫ e^{-‖F‖²/2} |aⱼ|`, `Kⱼ` a bound of `|∫dψ e^{-S(u)} Ψⱼ|` over
  the compact torus of link fields.
* **Covariance under lattice isometries**: `measurableEmbedding_pullbackConfig`;
  `map_isometrySubst_gaussianForm` (`ℓ (S_X(φ* u)) = S_Y(u)` for a linear spin intertwiner,
  `S S' = 1`, `S γ_v S' = γ_{R v}`), `berezin_map_isometrySubst` (`ℓ` preserves the Berezin
  integral), `chamberFunctional_pullbackConfig` (`Z_{φ* τ}[G] = Z_τ[ℓ (G ∘ φ*)]`),
  `chamberFunctional_algebraMap_pullbackConfig` (scalar integrands); for the Pauli doubling a
  linear intertwiner exists for every signed permutation (`exists_spinIntertwiner_fromBlocks`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §2.3 (eq:reg-functional) and §3.1.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm ExteriorAlgebra Real

/-- **Gaussian moments of arbitrary Grassmann elements are continuous** in the matrix: as
`ExteriorAlgebra.continuous_gaussianMoment`, for every `x`. -/
theorem ExteriorAlgebra.continuous_berezin_exp_gaussianForm_mul {κ : Type*} [Fintype κ]
    [LinearOrder κ] (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    Continuous fun A : Matrix κ κ ℂ ↦
      berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm A) * x) := by
  set b := Pi.basisFun ℂ (κ ×ₗ Fin 2)
  set N := Fintype.card (κ ×ₗ Fin 2) + 1
  have hpow (A : Matrix κ κ ℂ) : gaussianForm A ^ N = 0 :=
    eq_zero_of_mem_exteriorPower b (SetLike.pow_mem_graded _ (gaussianForm_mem_exteriorPower A))
      (by rw [smul_eq_mul]; lia)
  have key (j : ℕ) : ∀ y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ),
      Continuous fun A : Matrix κ κ ℂ ↦ berezin b (gaussianForm A ^ j * y) := by
    induction j with
    | zero => simpa only [pow_zero, one_mul] using fun _ ↦ continuous_const
    | succ j ih =>
      intro y
      have h (A : Matrix κ κ ℂ) : berezin b (gaussianForm A ^ (j + 1) * y) =
          -∑ i, ∑ k, A i k * berezin b (gaussianForm A ^ j *
            (ι ℂ (Pi.single (toLex (i, 1)) 1) * ι ℂ (Pi.single (toLex (k, 0)) 1) * y)) := by
        simp only [gaussianForm, pow_succ, mul_neg, Finset.mul_sum, Algebra.mul_smul_comm,
          neg_mul, Finset.sum_mul, Algebra.smul_mul_assoc, mul_assoc, map_neg, map_sum, map_smul,
          smul_eq_mul]
      simp only [h]
      exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
        (continuous_id.matrix_elem i k).mul (ih _)).neg
  have hexp (A : Matrix κ κ ℂ) : berezin b (IsNilpotent.exp (gaussianForm A) * x) =
      ∑ j ∈ Finset.range N, algebraMap ℚ ℂ (j.factorial : ℚ)⁻¹ *
        berezin b (gaussianForm A ^ j * x) := by
    rw [IsNilpotent.exp_eq_sum (hpow A), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, map_rat_smul, Algebra.smul_def]
  simp only [hexp]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (key j _)

namespace AbelianGauge

section Functional

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)

omit [DecidableEq X] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem measurable_maxwellWeight :
    Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) :=
  measurable_exp.comp ((Finset.measurable_sum _ fun b _ ↦
    ((measurable_pi_apply b).comp measurable_fieldStrength).pow_const 2).neg.div_const 2)

/-- **The Maxwell measure** `e^{-‖F‖²/2} d(A, z)` of the photon configurations. -/
noncomputable def maxwellMeasure : Measure (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :=
  volume.withDensity fun c ↦ ENNReal.ofReal (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2))

/-- **The Grassmann functional of the chamber law** ([LP1, eq:reg-functional]):
`Z_𝕋[G] = ∫ e^{-‖F‖²/2} ∫_𝕋 e^{-S_𝕋(A)} G(A, z) d(A, z)`, with
`-S_𝕋(A) = gaussianForm 𝒟_A`, `𝒟_A` the chamber Dirac matrix in the link field `τ · u(A)`. -/
noncomputable def chamberFunctional
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) : ℂ :=
  grassmannIntegral (maxwellMeasure p r) (Pi.basisFun ℂ _)
    (fun c ↦ -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) G

/-- **The functional as an integral** against Lebesgue times counting measure. -/
theorem chamberFunctional_eq_integral
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M τ r G = ∫ c, (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) : ℂ) *
      berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * G c) := by
  rw [chamberFunctional, grassmannIntegral, maxwellMeasure]
  have h := integral_withDensity_eq_integral_smul (μ := volume)
    (f := fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)).toNNReal)
    (measurable_maxwellWeight p r).real_toNNReal
    (fun c ↦ berezin (Pi.basisFun ℂ _)
      (IsNilpotent.exp (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * G c))
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_))
  simp only [neg_neg, NNReal.smul_def, Real.coe_toNNReal _ (exp_pos _).le, Complex.real_smul]

/-- **The scalar case**: `Z[g] = ∫ e^{-‖F‖²/2} det 𝒟_A g d(A, z)`. -/
theorem chamberFunctional_algebraMap (g : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ algebraMap ℂ _ (g c)) =
      ∫ c, (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) : ℂ) *
        (det (chamberDirac p γ w ρ M (τ * linkField c)) * g c) := by
  rw [chamberFunctional_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, berezin_exp_gaussianForm, smul_eq_mul,
    mul_comm (g c)]
  congr 2
  convert rfl

/-- **The scalar case for the Pauli doubling** `γ = diag(σ, -σ)`, `σ` Hermitian: `Z[g]` is the
integral of the photon–fermion weight `e^{-‖F‖²/2} |det 𝒟̄|²` times `g`. -/
theorem chamberFunctional_algebraMap_fromBlocks {t : Type*} [DecidableEq t] [Fintype t]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (t ⊕ t))] {σ : Fin (n + 1) → Matrix t t ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (g : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r
        (fun c ↦ algebraMap ℂ _ (g c)) =
      ∫ c, (photonFermionWeight p σ w ρ M τ c : ℂ) * g c := by
  rw [chamberFunctional_algebraMap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only
  rw [ofReal_photonFermionWeight p σ w ρ M τ hσ c, mul_assoc]

/-- **The chamber law is the normalized functional** (one object, [LP1, eq:reg-functional]): for
`γ = diag(σ, -σ)`, `∫ g dν_𝕋 = Z_𝕋[g] / Z_𝕋[1]`. -/
theorem integral_chamberLaw_eq_chamberFunctional_div {t : Type*} [DecidableEq t] [Fintype t]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (t ⊕ t))] {σ : Fin (n + 1) → Matrix t t ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (g : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    ∫ c, g c ∂chamberLaw p σ w ρ M τ r =
      chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r
          (fun c ↦ algebraMap ℂ _ (g c)) /
        chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r 1 := by
  have h1 : chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r 1 =
      ((∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        photonFermionWeight p σ w ρ M τ c : ℝ) : ℂ) := by
    have h : (1 : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2 → ℂ)) =
        fun _ ↦ algebraMap ℂ _ 1 := funext fun _ ↦ (map_one _).symm
    rw [h, chamberFunctional_algebraMap_fromBlocks p w ρ M τ r hσ]
    simp only [mul_one]
    exact integral_complex_ofReal
  rw [integral_chamberLaw, chamberFunctional_algebraMap_fromBlocks p w ρ M τ r hσ, h1,
    Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  simp only [Complex.real_smul]

/-- **Linearity**: additivity, for integrands with integrable Berezin integrals. -/
theorem chamberFunctional_add
    {G G' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hG : Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * G c)) (maxwellMeasure p r))
    (hG' : Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * G' c)) (maxwellMeasure p r)) :
    chamberFunctional p γ w ρ M τ r (G + G') =
      chamberFunctional p γ w ρ M τ r G + chamberFunctional p γ w ρ M τ r G' :=
  grassmannIntegral_add hG hG'

/-- **Linearity**: homogeneity. -/
theorem chamberFunctional_smul (a : ℂ)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M τ r (a • G) = a * chamberFunctional p γ w ρ M τ r G :=
  grassmannIntegral_smul a G

/-- **Linearity**: finite sums of integrands with integrable Berezin integrals. -/
theorem chamberFunctional_sum {T : Type*} (t : Finset T)
    (G : T → Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (hG : ∀ j ∈ t, Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * G j c))
        (maxwellMeasure p r)) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ ∑ j ∈ t, G j c) =
      ∑ j ∈ t, chamberFunctional p γ w ρ M τ r (G j) := by
  simp only [chamberFunctional, grassmannIntegral, Finset.mul_sum, map_sum]
  exact integral_finsetSum t hG

/-- **The Berezin integrals of a fixed Grassmann element are bounded** over the compact torus of
`U(1)` link fields: `|∫dψ e^{-S(u)} Ψ| ≤ K`. -/
theorem exists_norm_berezin_exp_gaussianForm_chamberDirac_mul_le
    (Ψ : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    ∃ K, ∀ u : CubicalCell X (Fin (n + 1)) 1 → Circle,
      ‖berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M u)) * Ψ)‖ ≤ K := by
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((continuous_berezin_exp_gaussianForm_mul Ψ).comp
      (continuous_chamberDirac p γ w ρ M)).norm.continuousOn
  exact ⟨_, fun u ↦ hu₀ (Set.mem_univ u)⟩

/-- **The bound in the weighted coefficient norm** ([LP1, §2.3]): for `G = ∑ⱼ aⱼ Ψⱼ` with
`|∫dψ e^{-S(u)} Ψⱼ| ≤ Kⱼ` on all link fields and `e^{-‖F‖²/2} |aⱼ|` integrable (as the growth
bound eq:slab-box-growth of [LP1, §4.1] provides), `|Z[G]| ≤ ∑ⱼ Kⱼ ∫ e^{-‖F‖²/2} |aⱼ|`. -/
theorem norm_chamberFunctional_le {T : Type*} [Fintype T]
    (a : T → Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
    (Ψ : T → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (K : T → ℝ) (hK : ∀ j u, ‖berezin (Pi.basisFun ℂ _)
      (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M u)) * Ψ j)‖ ≤ K j)
    (hint : ∀ j, Integrable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) * ‖a j c‖) :
    ‖chamberFunctional p γ w ρ M τ r (fun c ↦ ∑ j, a j c • Ψ j)‖ ≤
      ∑ j, K j * ∫ c, exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) * ‖a j c‖ := by
  rw [chamberFunctional_eq_integral]
  have hsum : Integrable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      ∑ j, K j * (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) * ‖a j c‖) :=
    integrable_finsetSum _ fun j _ ↦ (hint j).const_mul (K j)
  have hpt : ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      ‖(exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) : ℂ) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
          (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * ∑ j, a j c • Ψ j)‖ ≤
      ∑ j, K j * (exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2) * ‖a j c‖) := by
    intro c
    set E := exp (-(∑ b, fieldStrength _ r 1 c b ^ 2) / 2)
    have hE : 0 ≤ E := (exp_pos _).le
    rw [Finset.mul_sum, map_sum, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hE).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, norm_mul]
    have := hK j (τ * linkField c)
    calc E * (‖a j c‖ * ‖berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
          (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * Ψ j)‖)
        ≤ E * (‖a j c‖ * K j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (norm_nonneg _)) hE
      _ = K j * (E * ‖a j c‖) := by ring
  refine (norm_integral_le_of_norm_le hsum (Filter.Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul (K j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

end Functional

section Measurable

variable {X Y ι ι' : Type*} [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι] [Fintype ι]
  [LinearOrder ι'] [Fintype ι'] {e : ι → X} {e' : ι' → Y} {r : ℝ} {k : ℕ}
  (φ : LatticeIsometry e e') [Finite X] [Finite Y]

/-- **The pullback of the configurations is a measurable embedding**: its inverse is the
quotient map of the inverse pullback of the representatives. -/
theorem measurableEmbedding_pullbackConfig (hr : 0 < r) :
    MeasurableEmbedding (pullbackConfig φ r k) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  set L := pullbackRep φ k
  have hinv : ∀ q, q ∈ (integerShift e r k).range → L.symm q ∈ (integerShift e' r k).range :=
    fun q hq ↦ (pullbackRep_mem_range_iff φ (L.symm q)).1 (by rwa [AddEquiv.apply_symm_apply])
  set g : Configuration e r k →+ Configuration e' r k :=
    QuotientAddGroup.map _ _ L.symm.toAddMonoidHom hinv
  have hLs : Measurable L.symm := by
    have h1 : Measurable ((φ.pullbackEquiv ℝ k).symm : (CubicalCell X ι k → ℝ) → _) :=
      (φ.pullbackEquiv ℝ k).symm.toLinearMap.continuous_of_finiteDimensional.measurable
    exact (h1.comp measurable_fst).prodMk (Measurable.of_discrete.comp measurable_snd)
  have hg : Measurable g := measurable_from_quotient.2 (measurable_mk.comp hLs)
  have hgf : Function.LeftInverse g (pullbackConfig φ r k) := fun c ↦ by
    induction c using QuotientAddGroup.induction_on with
    | H q => exact congrArg _ (L.symm_apply_apply q)
  have hfg : Function.RightInverse g (pullbackConfig φ r k) := fun c ↦ by
    induction c using QuotientAddGroup.induction_on with
    | H q => exact congrArg _ (L.apply_symm_apply q)
  refine MeasurableEmbedding.of_measurable_inverse
    (measurePreserving_pullbackConfig φ hr).measurable ?_ hg hgf
  rw [hfg.surjective.range_eq]
  exact MeasurableSet.univ

end Measurable

section Covariance

open scoped Kronecker

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  [Fintype X] [Fintype Y] {s : Type*} [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))

/-- **The generator substitution of a lattice isometry** `φ` with spin matrices `(S, S')`:
`ψ_{(x, β)} ↦ ∑_α S'_{βα} ψ_{(Φ x, α)}` and `ψ̄_{(x, α)} ↦ ∑_β S_{βα} ψ̄_{(Φ x, β)}`, where
`Φ = chamberEquiv φ R` is the chamber lift and `R` the linear part of `φ`. -/
noncomputable def isometrySubst (S S' : Matrix s s ℂ) :
    (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Y × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  (relabel ((chamberEquiv φ.toEquiv φ.signedPerm).prodCongr (Equiv.refl s))).toLinearMap ∘ₗ
    pairMap ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')ᵀ
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S)

/-- **The substitution carries the chamber action** of the pulled-back link field to that of the
link field, for a linear spin intertwiner: `S S' = 1`, `S γ_v S' = γ_{R v}`. -/
theorem map_isometrySubst_gaussianForm {γ : Fin (n + 1) → Matrix s s ℂ} (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {S S' : Matrix s s ℂ} (hSS' : S * S' = 1)
    (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ (φ.signedPerm • v))
    (u : CubicalCell Y (Fin (n + 1)) 1 → Circle) :
    map (isometrySubst φ S S') (gaussianForm (chamberDirac p γ w ρ M (pullbackLinkField φ u))) =
      gaussianForm (chamberDirac p' γ w ρ M u) := by
  have hB : ∀ r i, bondHopping γ w ρ (φ.signedPerm * r) i =
      S * bondHopping γ w ρ r i * S' := fun r i ↦ by
    rw [bondHopping_eq_spinMatrix, bondHopping_eq_spinMatrix, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS', hS,
      bondDirection_mul]
  set e := (chamberEquiv φ.toEquiv φ.signedPerm).prodCongr (Equiv.refl s)
  set K := (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S
  set K' := (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S'
  have key : (chamberDirac p' γ w ρ M u).submatrix e e =
      K * chamberDirac p γ w ρ M (pullbackLinkField φ u) * K' := by
    ext a b
    rw [one_kronecker_mul_mul_one_kronecker_apply,
      ← submatrix_chamberDirac_chamberEquiv_eq_mul_mul (φ := φ.toEquiv) M φ.toFun_add
        (fun x i ↦ bondPhase_pullbackLinkField φ u x i) hSS' hB]
    rfl
  have hD : chamberDirac p' γ w ρ M u =
      reindex e e (K * chamberDirac p γ w ρ M (pullbackLinkField φ u) * K') := by
    rw [← key, reindex_apply, submatrix_submatrix, e.self_comp_symm, submatrix_id_id]
  have hP := map_pairMap_gaussianForm K'ᵀ K (chamberDirac p γ w ρ M (pullbackLinkField φ u))
  rw [transpose_transpose] at hP
  rw [hD, ← map_relabel_gaussianForm, ← hP, isometrySubst, ← map_comp_map]
  rfl

omit [DecidableEq Y] in
/-- **The substitution preserves the Berezin integral** when `S S' = 1`: its determinant is
`det (1 ⊗ S') det (1 ⊗ S) = 1`, and the relabeling moves even pairs. -/
theorem berezin_map_isometrySubst {S S' : Matrix s s ℂ} (hSS' : S * S' = 1)
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    berezin (Pi.basisFun ℂ _) (map (isometrySubst φ S S') x) = berezin (Pi.basisFun ℂ _) x := by
  have hdet : det ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      S')ᵀ * det ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      S) = 1 := by
    rw [det_transpose, mul_comm, ← det_mul, ← mul_kronecker_mul, Matrix.one_mul, hSS',
      one_kronecker_one, det_one]
  rw [isometrySubst, ← map_comp_map, AlgHom.comp_apply, berezin_map_relabel, berezin_map_pairMap]
  convert one_mul _ using 2
  convert hdet

/-- **Covariance of the functional under lattice isometries** ([LP1, §3.1]): for a linear spin
intertwiner `(S, S')` of the linear part of `φ`, `Z_X[G]` in the pulled-back background is
`Z_Y` of the substituted pulled-back integrand, `Z_{φ* τ}[G] = Z_τ[ℓ (G ∘ φ*)]`. -/
theorem chamberFunctional_pullbackConfig {γ : Fin (n + 1) → Matrix s s ℂ} (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (τ : CubicalCell Y (Fin (n + 1)) 1 → Circle) {r : ℝ} (hr : 0 < r)
    {S S' : Matrix s s ℂ} (hSS' : S * S' = 1)
    (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ (φ.signedPerm • v))
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M (pullbackLinkField φ τ) r G =
      chamberFunctional p' γ w ρ M τ r
        fun c ↦ map (isometrySubst φ S S') (G (pullbackConfig φ r 1 c)) := by
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral,
    ← (measurePreserving_pullbackConfig φ hr).integral_comp
      (measurableEmbedding_pullbackConfig φ hr)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only
  rw [sum_sq_fieldStrength_pullbackConfig, linkField_pullbackConfig, ← pullbackLinkField_mul,
    ← map_isometrySubst_gaussianForm φ w ρ M hSS' hS,
    ← IsNilpotent.map_exp (isNilpotent_gaussianForm _), ← map_mul,
    berezin_map_isometrySubst φ hSS']

/-- **Covariance of scalar integrands**: `Z_{φ* τ}[g] = Z_τ[g ∘ φ*]`. -/
theorem chamberFunctional_algebraMap_pullbackConfig {γ : Fin (n + 1) → Matrix s s ℂ}
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell Y (Fin (n + 1)) 1 → Circle) {r : ℝ}
    (hr : 0 < r) {S S' : Matrix s s ℂ} (hSS' : S * S' = 1)
    (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ (φ.signedPerm • v))
    (g : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    chamberFunctional p γ w ρ M (pullbackLinkField φ τ) r (fun c ↦ algebraMap ℂ _ (g c)) =
      chamberFunctional p' γ w ρ M τ r fun c ↦ algebraMap ℂ _ (g (pullbackConfig φ r 1 c)) := by
  rw [chamberFunctional_pullbackConfig φ w ρ M τ hr hSS' hS]
  simp only [AlgHom.commutes]

end Covariance

section Pauli

variable {n : ℕ} {t : Type*} [Fintype t] [DecidableEq t] {σ : Fin (n + 1) → Matrix t t ℂ}

/-- **Linear spin intertwiners of the Pauli doubling** ([LP1, §3.1]): for `γ = diag(σ, -σ)`, `σ` a
Clifford family, every signed permutation `R` has `S S' = 1` with `S γ_v S' = γ_{R v}`; the odd
sign of `exists_spinIntertwiner` is absorbed by `γ₅ = (0 1; 1 0)`, which anticommutes with `γ`. -/
theorem exists_spinIntertwiner_fromBlocks
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (R : SignedPerm (Fin (n + 1))) :
    ∃ S S' : Matrix (t ⊕ t) (t ⊕ t) ℂ, S * S' = 1 ∧ ∀ v,
      S * spinMatrix (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) v * S' =
        spinMatrix (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) (R • v) := by
  set g5 : Matrix (t ⊕ t) (t ⊕ t) ℂ := fromBlocks 0 1 1 0
  have h55 : g5 * g5 = 1 := by
    simp only [g5, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero,
      fromBlocks_one]
  have h5 : ∀ v, g5 * spinMatrix (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) v * g5 =
      -spinMatrix (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) v := fun v ↦ by
    simp only [spinMatrix, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_neg_distrib, ← smul_neg]
    refine Finset.sum_congr rfl fun μ _ ↦ congrArg _ ?_
    simp only [g5, fromBlocks_multiply, fromBlocks_neg]
    simp
  obtain ⟨S, S', hSS', ε, hε⟩ := exists_spinIntertwiner (fromBlocks_neg_anticomm hσσ) R
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_smul] at hε
    exact ⟨S, S', hSS', hε⟩
  · refine ⟨S * g5, g5 * S', ?_, fun v ↦ ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc g5, h55, Matrix.one_mul, hSS']
    · calc S * g5 * spinMatrix (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) v * (g5 * S') =
            S * (g5 * spinMatrix (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) v * g5) * S' := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [h5, Matrix.mul_neg, Matrix.neg_mul, hε]
            simp

end Pauli

end AbelianGauge
