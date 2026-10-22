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
public import GibbsMeasure.Model.BondHoppingInverse
public import GibbsMeasure.Model.ChamberGraphLayers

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
* **Field replacement** ([LP1, §8.2]): `chamberFunctional_sum_psiBar_mul`,
  `chamberFunctional_sum_psi_mul` (eq:diag-equations-of-motion, for every bosonic factor `Φ`);
  `chamberFunctional_mapRingHom_eq` (Gaussian identities over a coefficient ring specialize);
  `exists_chamberFunctional_layer_eq`, `exists_chamberFunctional_layer_eq_of_forall`,
  `exists_chamberFunctional_layer_eq_of_chamberNeighbor` (eq:diag-thin-layer-identity: the
  fields of a layer are removed exactly, for every `Φ`, when each layer site has a simple matching
  bond whose far end sees only `T'` besides it), `exists_chamberFunctional_siteLayer_eq`,
  `exists_chamberFunctional_siteLayer_eq_down` (the thin layers `siteLayer` over a torus, matched
  upwards or downwards: `R^±_𝕃`); `submatrix_chamberDirac_eq_zero`,
  `isUnit_det_submatrix_chamberDirac_chamberNeighbor` (the blocks of `𝒟`).
* **Within the class `𝒫`**: `linkPolynomials` (the `ℚ`-algebra of trigonometric polynomials in the
  link phases), `chamberDirac_apply_mem_linkPolynomials`, `chamberDiracCoeff` (the chamber Dirac
  matrices as one matrix over a coefficient algebra `𝒜 ⊇ linkPolynomials`),
  `isUnit_det_submatrix_chamberDiracCoeff` (simple bonds are invertible over `𝒜`),
  `exists_chamberFunctional_level_eq_of_le`, `exists_chamberFunctional_siteLayer_eq_of_le`,
  `exists_chamberFunctional_siteLayer_eq_down_of_le` (eq:diag-thin-layer-identity with
  coefficients in `𝒜` before and after: `R^±_𝕃` preserves the coefficient class).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §2.3 (eq:reg-functional), §3.1 and §8.2.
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

/-! ### Field replacement under the functional -/

section Replacement

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)

/-- **The equation of motion of `ψ` under the functional** ([LP1,
eq:diag-equations-of-motion]): for every bosonic factor `Φ`,
`Z[Φ (ψ̄ 𝒟_A)_a G] = -Z[Φ ∂_{ψ_a} G]`. -/
theorem chamberFunctional_sum_psiBar_mul (a : (X × SignedPerm (Fin (n + 1))) × s)
    (Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
        ((∑ i, chamberDirac p γ w ρ M (τ * linkField c) i a •
          ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) (toLex (i, 1)))) *
            G c)) =
      -chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
        CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 0))) (G c)) := by
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only [mul_smul_comm, map_smul, berezin_exp_gaussianForm_sum_psiBar_mul, smul_neg,
    mul_neg]

/-- **The equation of motion of `ψ̄` under the functional** ([LP1,
eq:diag-equations-of-motion]): `Z[Φ (𝒟_A ψ)_a G] = Z[Φ ∂_{ψ̄_a} G]`. -/
theorem chamberFunctional_sum_psi_mul (a : (X × SignedPerm (Fin (n + 1))) × s)
    (Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
        ((∑ j, chamberDirac p γ w ρ M (τ * linkField c) a j •
          ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) (toLex (j, 0)))) *
            G c)) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
        CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 1))) (G c)) := by
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only [mul_smul_comm, map_smul, berezin_exp_gaussianForm_sum_psi_mul]

/-- **Gaussian identities over a coefficient ring specialize under the functional**: if the
chamber Dirac matrix at `c` is the image of a matrix `D` over a commutative `ℚ`-algebra `R` under
`ev c : R →+* ℂ`, and `y, y'` have the same Gaussian integral for `D`, then the functional agrees
on the specialized integrands, for every bosonic factor `Φ`. -/
theorem chamberFunctional_mapRingHom_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (ev : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → R →+* ℂ)
    (D : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) R)
    (hD : ∀ c, D.map (ev c) = chamberDirac p γ w ρ M (τ * linkField c))
    {y y' : ExteriorAlgebra R (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → R)}
    (h : berezin (Pi.basisFun R _) (IsNilpotent.exp (gaussianForm D) * y) =
      berezin (Pi.basisFun R _) (IsNilpotent.exp (gaussianForm D) * y'))
    (Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (ev c) y) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (ev c) y') := by
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only [mul_smul_comm, map_smul, ← hD c, berezin_exp_gaussianForm_map_mul_mapRingHom, h]

/-- **[LP1, eq:diag-thin-layer-identity] on the chamber functional**, over a coefficient ring:
let `D` over `R` specialize to the chamber Dirac matrices, `L` a layer of chamber sites disjoint
from `T'`, with matching sites `m x` whose blocks `D(x, m x)`, `D(m x, x)` are invertible over `R`
and whose fields see no site outside `T' ∪ {x}`. Then every product of fields over `L ∪ T'` has an
`R`-combination `y` of products of fields over `T'` with `Z[Φ P] = Z[Φ y]` for every bosonic
factor `Φ`. -/
theorem exists_chamberFunctional_layer_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (ev : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → R →+* ℂ)
    (D : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) R)
    (hD : ∀ c, D.map (ev c) = chamberDirac p γ w ρ M (τ * linkField c))
    (L T' : Finset (X × SignedPerm (Fin (n + 1))))
    (m : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))) (hLT : Disjoint L T')
    (hDz : ∀ x ∈ L, ∀ i : (X × SignedPerm (Fin (n + 1))) × s, i.1 ≠ x → i.1 ∉ T' → ∀ β,
      D i (m x, β) = 0 ∧ D (m x, β) i = 0)
    (hW : ∀ x ∈ L, IsUnit (D.submatrix (Prod.mk x) (Prod.mk (m x))).det)
    (hW' : ∀ x ∈ L, IsUnit (D.submatrix (Prod.mk (m x)) (Prod.mk x)).det)
    (l : List (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2))
    (hl : ∀ q ∈ l, (ofLex q).1.1 ∈ L ∪ T') :
    ∃ y ∈ Algebra.adjoin R ((fun q ↦ ι R (Pi.basisFun R _ q)) '' {q | (ofLex q).1.1 ∈ T'}),
      ∀ Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ,
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
            mapRingHom (ev c) ((l.map fun q ↦ ι R (Pi.basisFun R _ q)).prod)) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (ev c) y) := by
  obtain ⟨y, hy, h⟩ := exists_mem_adjoin_berezin_exp_gaussianForm_mul_eq Prod.fst
    (fun x ↦ ⟨Prod.mk x, Prod.mk_right_injective x⟩) (fun i ↦ ⟨i.2, rfl⟩) D L T' m hLT hDz hW hW'
    l hl
  exact ⟨y, hy, fun Φ ↦ chamberFunctional_mapRingHom_eq p γ w ρ M τ r ev D hD h Φ⟩

/-- **[LP1, eq:diag-thin-layer-identity] on the chamber functional**, over a coefficient ring,
on the subalgebra generated by the fields over `L ∪ T'`: as `exists_chamberFunctional_layer_eq`,
for every element `y` of that subalgebra. -/
theorem exists_chamberFunctional_layer_eq_of_mem_adjoin {R : Type*} [CommRing R] [Algebra ℚ R]
    (ev : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → R →+* ℂ)
    (D : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) R)
    (hD : ∀ c, D.map (ev c) = chamberDirac p γ w ρ M (τ * linkField c))
    (L T' : Finset (X × SignedPerm (Fin (n + 1))))
    (m : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))) (hLT : Disjoint L T')
    (hDz : ∀ x ∈ L, ∀ i : (X × SignedPerm (Fin (n + 1))) × s, i.1 ≠ x → i.1 ∉ T' → ∀ β,
      D i (m x, β) = 0 ∧ D (m x, β) i = 0)
    (hW : ∀ x ∈ L, IsUnit (D.submatrix (Prod.mk x) (Prod.mk (m x))).det)
    (hW' : ∀ x ∈ L, IsUnit (D.submatrix (Prod.mk (m x)) (Prod.mk x)).det)
    {y : ExteriorAlgebra R (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → R)}
    (hy : y ∈ Algebra.adjoin R ((fun q ↦ ι R (Pi.basisFun R _ q)) ''
      {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 | (ofLex q).1.1 ∈ L ∪ T'})) :
    ∃ y' ∈ Algebra.adjoin R ((fun q ↦ ι R (Pi.basisFun R _ q)) '' {q | (ofLex q).1.1 ∈ T'}),
      ∀ Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ,
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (ev c) y) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (ev c) y') := by
  obtain ⟨y', hy', h⟩ := exists_mem_adjoin_berezin_exp_gaussianForm_mul_eq_of_mem_adjoin
    (Z := X × SignedPerm (Fin (n + 1))) (s := s) Prod.fst
    (fun x ↦ ⟨Prod.mk x, Prod.mk_right_injective x⟩) (fun i ↦ ⟨i.2, rfl⟩) D L T' m hLT hDz hW
    hW' hy
  exact ⟨y', hy', fun Φ ↦ chamberFunctional_mapRingHom_eq p γ w ρ M τ r ev D hD h Φ⟩

/-- **[LP1, eq:diag-thin-layer-identity] on the chamber functional**, pointwise data: over the
ring of functions of the configuration, if at every configuration the blocks of the chamber Dirac
matrix from and to the matching sites `m x` vanish off `T' ∪ {x}` and the matching blocks are
invertible, every product `P` of fields over `L ∪ T'` has a combination `y` of products of fields
over `T'`, with coefficients functions of the configuration, such that `Z[Φ P] = Z[Φ y]` for every
bosonic factor `Φ`. -/
theorem exists_chamberFunctional_layer_eq_of_forall (L T' : Finset (X × SignedPerm (Fin (n + 1))))
    (m : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))) (hLT : Disjoint L T')
    (hDz : ∀ x ∈ L, ∀ z, z ≠ x → z ∉ T' → ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      (chamberDirac p γ w ρ M (τ * linkField c)).submatrix (Prod.mk z) (Prod.mk (m x)) = 0 ∧
        (chamberDirac p γ w ρ M (τ * linkField c)).submatrix (Prod.mk (m x)) (Prod.mk z) = 0)
    (hW : ∀ x ∈ L, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      IsUnit ((chamberDirac p γ w ρ M (τ * linkField c)).submatrix (Prod.mk x)
        (Prod.mk (m x))).det)
    (hW' : ∀ x ∈ L, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      IsUnit ((chamberDirac p γ w ρ M (τ * linkField c)).submatrix (Prod.mk (m x))
        (Prod.mk x)).det)
    (l : List (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2))
    (hl : ∀ q ∈ l, (ofLex q).1.1 ∈ L ∪ T') :
    ∃ y ∈ Algebra.adjoin (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
        ((fun q ↦ ι _ (Pi.basisFun _ _ q)) '' {q | (ofLex q).1.1 ∈ T'}),
      ∀ Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ,
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
            (l.map fun q ↦ ι ℂ (Pi.basisFun ℂ _ q)).prod) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
            mapRingHom (Pi.evalRingHom (fun _ ↦ ℂ) c) y) := by
  set D : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s)
      (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :=
    Matrix.of fun i j c ↦ chamberDirac p γ w ρ M (τ * linkField c) i j
  have hD : ∀ c, D.map (Pi.evalRingHom (fun _ ↦ ℂ) c) =
      chamberDirac p γ w ρ M (τ * linkField c) := fun c ↦ by
    ext i j
    rfl
  have hdet (x y : X × SignedPerm (Fin (n + 1)))
      (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      (D.submatrix (Prod.mk x) (Prod.mk y)).det c =
        ((chamberDirac p γ w ρ M (τ * linkField c)).submatrix (Prod.mk x) (Prod.mk y)).det := by
    exact RingHom.map_det (Pi.evalRingHom (fun _ ↦ ℂ) c) (D.submatrix (Prod.mk x) (Prod.mk y))
  obtain ⟨y, hy, h⟩ := exists_chamberFunctional_layer_eq p γ w ρ M τ r
    (fun c ↦ Pi.evalRingHom (fun _ ↦ ℂ) c) D hD L T' m hLT
    (fun x hx i hi hT β ↦ ⟨funext fun c ↦ congrFun (congrFun (hDz x hx i.1 hi hT c).1 i.2) β,
      funext fun c ↦ congrFun (congrFun (hDz x hx i.1 hi hT c).2 β) i.2⟩)
    (fun x hx ↦ Pi.isUnit_iff.2 fun c ↦ by rw [hdet]; exact hW x hx c)
    (fun x hx ↦ Pi.isUnit_iff.2 fun c ↦ by rw [hdet]; exact hW' x hx c) l hl
  refine ⟨y, hy, fun Φ ↦ (Eq.trans ?_ (h Φ))⟩
  congr 1
  funext c
  congr 1
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun q _ ↦ (mapRingHom_ι_basisFun _ q).symm

end Replacement

/-! ### The blocks of the chamber Dirac matrix -/

section Blocks

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  [Fintype s] {p : (Fin (n + 1) → ℤ) →+ X} {γ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)

omit [Fintype s] in
/-- **The blocks between non-neighbours vanish.** -/
theorem submatrix_chamberDirac_eq_zero {z z' : X × SignedPerm (Fin (n + 1))} (h : z ≠ z')
    (hn : ∀ i, chamberNeighbor p z i ≠ z') :
    (chamberDirac p γ w ρ M u).submatrix (Prod.mk z) (Prod.mk z') = 0 := by
  rw [submatrix_chamberDirac]
  simp [h, hn]

omit [Fintype s] in
/-- **The block of a simple bond**: if the bond of type `i` at `x` is not a loop and is the only
bond from `x` to its end, the block `𝒟(x, x')` is `-u(x, x') w(x, x')`. -/
theorem submatrix_chamberDirac_chamberNeighbor {x : X × SignedPerm (Fin (n + 1))}
    {i : Fin (n + 2)} (hx : chamberNeighbor p x i ≠ x)
    (huniq : ∀ i', chamberNeighbor p x i' = chamberNeighbor p x i → i' = i) :
    (chamberDirac p γ w ρ M u).submatrix (Prod.mk x) (Prod.mk (chamberNeighbor p x i)) =
      -(((bondPhase p u x i : Circle) : ℂ) • bondHopping γ w ρ x.2 i) := by
  have hsum : (∑ i', if chamberNeighbor p x i' = chamberNeighbor p x i then
      ((bondPhase p u x i' : Circle) : ℂ) • bondHopping γ w ρ x.2 i' else 0) =
      ((bondPhase p u x i : Circle) : ℂ) • bondHopping γ w ρ x.2 i := by
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by rw [ite_eq_right fun h ↦ hi' (huniq i' h)])
      (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left rfl]
  rw [submatrix_chamberDirac, ite_eq_right (Ne.symm hx), hsum, zero_sub]

/-- **The block of a simple bond is invertible** ([LP1, §8.2]): if the bond of type `i` at `x`
is not a loop and is the only bond from `x` to its end, the block `𝒟(x, x')` is
`-u(x, x') w(x, x')`, invertible for `w_i ≠ 0` and `ρ² ≠ 1`. -/
theorem isUnit_det_submatrix_chamberDirac_chamberNeighbor
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)} (hx : chamberNeighbor p x i ≠ x)
    (huniq : ∀ i', chamberNeighbor p x i' = chamberNeighbor p x i → i' = i) (hw : w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) :
    IsUnit ((chamberDirac p γ w ρ M u).submatrix (Prod.mk x)
      (Prod.mk (chamberNeighbor p x i))).det := by
  rw [submatrix_chamberDirac_chamberNeighbor M u hx huniq, det_neg, det_smul]
  exact (isUnit_neg_one.pow _).mul (((Ne.isUnit (Circle.coe_ne_zero _)).pow _).mul
    ((isUnit_iff_isUnit_det _).1 (isUnit_bondHopping hγ x.2 i hw hρ)))

omit [Fintype s] in
/-- **The blocks from and to a matching site vanish off the layer data**: if every neighbour of
`x' = x^{(t)}` other than `x` lies in `T'`, and `x' ∈ T'`, then for `z ∉ T' ∪ {x}` the blocks
`𝒟(z, x')` and `𝒟(x', z)` vanish. -/
theorem submatrix_chamberDirac_matching_eq_zero {x z : X × SignedPerm (Fin (n + 1))}
    {i : Fin (n + 2)} {T' : Finset (X × SignedPerm (Fin (n + 1)))}
    (hT : chamberNeighbor p x i ∈ T' ∧ ∀ j,
      chamberNeighbor p (chamberNeighbor p x i) j = x ∨
        chamberNeighbor p (chamberNeighbor p x i) j ∈ T') (hzx : z ≠ x) (hz : z ∉ T') :
    (chamberDirac p γ w ρ M u).submatrix (Prod.mk z) (Prod.mk (chamberNeighbor p x i)) = 0 ∧
      (chamberDirac p γ w ρ M u).submatrix (Prod.mk (chamberNeighbor p x i)) (Prod.mk z) =
        0 := by
  refine ⟨submatrix_chamberDirac_eq_zero M u (fun h ↦ hz (h ▸ hT.1)) fun j h ↦ ?_,
    submatrix_chamberDirac_eq_zero M u (fun h ↦ hz (h ▸ hT.1)) fun j h ↦ ?_⟩
  · have h' : chamberNeighbor p (chamberNeighbor p x i) j = z := by
      rw [← h, chamberNeighbor_chamberNeighbor]
    rcases hT.2 j with h'' | h''
    · exact hzx (h'.symm.trans h'')
    · exact hz (h' ▸ h'')
  · rcases hT.2 j with h'' | h''
    · exact hzx (h.symm.trans h'')
    · exact hz (h ▸ h'')

end Blocks

/-! ### Layers of the chamber graph -/

section Layer

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
  (M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)

/-- **[LP1, eq:diag-thin-layer-identity] for a layer of the chamber graph** ([LP1, §8.2]): let
`L` be a set of chamber sites disjoint from `T'`, each `x ∈ L` matched to its neighbour
`x' = x^{(t x)}` along a simple non-loop bond, with `x' ∈ T'` and every other neighbour of `x'`
in `T'`. For a Clifford family, nonzero weights and `ρ² ≠ 1`, every product `P` of fields over
`L ∪ T'` has a combination `y` of products of fields over `T'`, with coefficients functions of
the configuration, such that `Z[Φ P] = Z[Φ y]` for every bosonic factor `Φ`. -/
theorem exists_chamberFunctional_layer_eq_of_chamberNeighbor
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (L T' : Finset (X × SignedPerm (Fin (n + 1)))) (hLT : Disjoint L T')
    (t : X × SignedPerm (Fin (n + 1)) → Fin (n + 2))
    (hloop : ∀ x ∈ L, chamberNeighbor p x (t x) ≠ x)
    (huniq : ∀ x ∈ L, ∀ i, chamberNeighbor p x i = chamberNeighbor p x (t x) → i = t x)
    (huniq' : ∀ x ∈ L, ∀ i, chamberNeighbor p (chamberNeighbor p x (t x)) i = x → i = t x)
    (hT : ∀ x ∈ L, chamberNeighbor p x (t x) ∈ T' ∧ ∀ i,
      chamberNeighbor p (chamberNeighbor p x (t x)) i = x ∨
        chamberNeighbor p (chamberNeighbor p x (t x)) i ∈ T')
    (l : List (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2))
    (hl : ∀ q ∈ l, (ofLex q).1.1 ∈ L ∪ T') :
    ∃ y ∈ Algebra.adjoin (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
        ((fun q ↦ ι _ (Pi.basisFun _ _ q)) '' {q | (ofLex q).1.1 ∈ T'}),
      ∀ Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ,
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
            (l.map fun q ↦ ι ℂ (Pi.basisFun ℂ _ q)).prod) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
            mapRingHom (Pi.evalRingHom (fun _ ↦ ℂ) c) y) := by
  refine exists_chamberFunctional_layer_eq_of_forall p γ w ρ M τ r L T'
    (fun x ↦ chamberNeighbor p x (t x)) hLT (fun x hx z hzx hz c ↦ ⟨?_, ?_⟩)
    (fun x hx c ↦ isUnit_det_submatrix_chamberDirac_chamberNeighbor M _ hγ (hloop x hx)
      (huniq x hx) (hw _) hρ)
    (fun x hx c ↦ ?_) l hl
  · refine submatrix_chamberDirac_eq_zero M _ (fun h ↦ hz (h ▸ (hT x hx).1)) fun i h ↦ ?_
    have h' : chamberNeighbor p (chamberNeighbor p x (t x)) i = z := by
      rw [← h, chamberNeighbor_chamberNeighbor]
    rcases (hT x hx).2 i with h'' | h''
    · exact hzx (h'.symm.trans h'')
    · exact hz (h' ▸ h'')
  · refine submatrix_chamberDirac_eq_zero M _ (fun h ↦ hz (h ▸ (hT x hx).1)) fun i h ↦ ?_
    rcases (hT x hx).2 i with h'' | h''
    · exact hzx (h.symm.trans h'')
    · exact hz (h ▸ h'')
  · have hxx := chamberNeighbor_chamberNeighbor p x (t x)
    have h := isUnit_det_submatrix_chamberDirac_chamberNeighbor (p := p) M (τ * linkField c) hγ
      (x := chamberNeighbor p x (t x)) (i := t x) (by rw [hxx]; exact (hloop x hx).symm)
      (fun i hi ↦ huniq' x hx i (hi.trans hxx)) (hw _) hρ
    rwa [hxx] at h

/-- **[LP1, eq:diag-thin-layer-identity] for a thin layer over a torus** (the upward recursion
`R^+_𝕃`): with the layers `siteLayer H μ` of the chamber sites modulo `N ≥ 3`, from a height
`H : X →+ ZMod N` with `H (p v) = (2n + 2) v_μ`, every product `P` of fields has a combination `y`
of products of fields off the layer `ℓ`, with coefficients functions of the configuration, such
that `Z[Φ P] = Z[Φ y]` for every bosonic factor `Φ`: each site of the layer is matched along its
upward bond, whose far end has no other neighbour in the layer. -/
theorem exists_chamberFunctional_siteLayer_eq
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {N : ℕ} (hN : 3 ≤ N) (H : X →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N)) (ℓ : ZMod N)
    (l : List (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) :
    ∃ y ∈ Algebra.adjoin (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
        ((fun q ↦ ι _ (Pi.basisFun _ _ q)) '' {q | siteLayer H μ (ofLex q).1.1 ≠ ℓ}),
      ∀ Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ,
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
            (l.map fun q ↦ ι ℂ (Pi.basisFun ℂ _ q)).prod) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
            mapRingHom (Pi.evalRingHom (fun _ ↦ ℂ) c) y) := by
  have hNz (k : ℕ) (hk0 : 0 < k) (hk : k < N) : ((k : ℤ) : ZMod N) ≠ 0 := fun h ↦ by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd (by omega) h
    omega
  have h10 : (1 : ZMod N) ≠ 0 := by simpa using hNz 1 one_pos (by omega)
  have h1n : (1 : ZMod N) ≠ -1 := fun h ↦ hNz 2 two_pos (by omega) (by
    push_cast
    rw [show (2 : ZMod N) = 1 + 1 by norm_num]
    nth_rewrite 2 [h]
    exact add_neg_cancel 1)
  set L := Finset.univ.filter fun x : X × SignedPerm (Fin (n + 1)) ↦ siteLayer H μ x = ℓ
  set T' := Finset.univ.filter fun x : X × SignedPerm (Fin (n + 1)) ↦ ¬siteLayer H μ x = ℓ
  set t : X × SignedPerm (Fin (n + 1)) → Fin (n + 2) :=
    fun x ↦ upwardType (thinLayer μ (SemidirectProduct.inr x.2))
  have hstep := siteLayer_chamberNeighbor (p := p) hH
  have hup (x : X × SignedPerm (Fin (n + 1))) :
      siteLayer H μ (chamberNeighbor p x (t x)) = siteLayer H μ x + 1 := by
    rw [hstep, ite_eq_left rfl]
  have hthin (x : X × SignedPerm (Fin (n + 1))) :
      thinLayer μ (SemidirectProduct.inr (chamberNeighbor p x (t x)).2) =
        thinLayer μ (SemidirectProduct.inr x.2) + 1 :=
    thinLayer_mul_wallReflection_upwardType μ (SemidirectProduct.inr x.2)
  have hdown (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2))
      (h : siteLayer H μ (chamberNeighbor p (chamberNeighbor p x (t x)) i) = siteLayer H μ x) :
      i = t x := by
    rw [hstep, hup, hthin, downwardType_add_one] at h
    split_ifs at h with h1 h2
    · exact absurd (by linear_combination h) h1n
    · exact h2
    · exact absurd (by linear_combination h) h10
  have hne (x : X × SignedPerm (Fin (n + 1))) :
      siteLayer H μ (chamberNeighbor p x (t x)) ≠ siteLayer H μ x := fun h ↦
    h10 (by linear_combination (hup x).symm.trans h)
  have hL (x : X × SignedPerm (Fin (n + 1))) : x ∈ L ↔ siteLayer H μ x = ℓ := by simp [L]
  have hT (x : X × SignedPerm (Fin (n + 1))) : x ∈ T' ↔ siteLayer H μ x ≠ ℓ := by simp [T']
  obtain ⟨y, hy, h⟩ := exists_chamberFunctional_layer_eq_of_chamberNeighbor p M τ r hγ hw hρ L T'
    (Finset.disjoint_filter_filter_not _ _ _) t
    (fun x _ h ↦ hne x (congrArg _ h))
    (fun x _ i hi ↦ by
      have h' := congrArg (siteLayer H μ) hi
      rw [hstep, hup] at h'
      split_ifs at h' with h1 h2
      · exact h1
      · exact absurd (by linear_combination -h') h1n
      · exact absurd (by linear_combination h'.symm) h10)
    (fun x _ i hi ↦ hdown x i (congrArg _ hi))
    (fun x hx ↦ ⟨(hT _).2 fun h ↦ hne x (h.trans ((hL x).1 hx).symm), fun i ↦ by
      by_cases hi : siteLayer H μ (chamberNeighbor p (chamberNeighbor p x (t x)) i) = ℓ
      · left
        rw [hdown x i (hi.trans ((hL x).1 hx).symm), chamberNeighbor_chamberNeighbor]
      · exact Or.inr ((hT _).2 hi)⟩)
    l (fun q _ ↦ by
      by_cases hq : siteLayer H μ (ofLex q).1.1 = ℓ
      · exact Finset.mem_union_left _ ((hL _).2 hq)
      · exact Finset.mem_union_right _ ((hT _).2 hq))
  refine ⟨y, ?_, h⟩
  convert hy using 4
  ext q
  simp [hT]

/-- **[LP1, eq:diag-thin-layer-identity] for a thin layer over a torus**, the downward recursion
`R^-_𝕃`: as `exists_chamberFunctional_siteLayer_eq`, each site of the layer matched along its
downward bond. -/
theorem exists_chamberFunctional_siteLayer_eq_down
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {N : ℕ} (hN : 3 ≤ N) (H : X →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N)) (ℓ : ZMod N)
    (l : List (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) :
    ∃ y ∈ Algebra.adjoin (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
        ((fun q ↦ ι _ (Pi.basisFun _ _ q)) '' {q | siteLayer H μ (ofLex q).1.1 ≠ ℓ}),
      ∀ Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ,
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
            (l.map fun q ↦ ι ℂ (Pi.basisFun ℂ _ q)).prod) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c •
            mapRingHom (Pi.evalRingHom (fun _ ↦ ℂ) c) y) := by
  have hNz (k : ℕ) (hk0 : 0 < k) (hk : k < N) : ((k : ℤ) : ZMod N) ≠ 0 := fun h ↦ by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd (by omega) h
    omega
  have h10 : (1 : ZMod N) ≠ 0 := by simpa using hNz 1 one_pos (by omega)
  have h1n : (1 : ZMod N) ≠ -1 := fun h ↦ hNz 2 two_pos (by omega) (by
    push_cast
    rw [show (2 : ZMod N) = 1 + 1 by norm_num]
    nth_rewrite 2 [h]
    exact add_neg_cancel 1)
  set L := Finset.univ.filter fun x : X × SignedPerm (Fin (n + 1)) ↦ siteLayer H μ x = ℓ
  set T' := Finset.univ.filter fun x : X × SignedPerm (Fin (n + 1)) ↦ ¬siteLayer H μ x = ℓ
  set t : X × SignedPerm (Fin (n + 1)) → Fin (n + 2) :=
    fun x ↦ downwardType (thinLayer μ (SemidirectProduct.inr x.2))
  have hstep := siteLayer_chamberNeighbor (p := p) hH
  have hdn (x : X × SignedPerm (Fin (n + 1))) :
      siteLayer H μ (chamberNeighbor p x (t x)) = siteLayer H μ x + -1 := by
    rw [hstep, ite_eq_right (upwardType_ne_downwardType _).symm, ite_eq_left rfl]
  have hthin (x : X × SignedPerm (Fin (n + 1))) :
      thinLayer μ (SemidirectProduct.inr (chamberNeighbor p x (t x)).2) =
        thinLayer μ (SemidirectProduct.inr x.2) - 1 :=
    thinLayer_mul_wallReflection_downwardType μ (SemidirectProduct.inr x.2)
  have hback (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2))
      (h : siteLayer H μ (chamberNeighbor p (chamberNeighbor p x (t x)) i) = siteLayer H μ x) :
      i = t x := by
    rw [hstep, hdn, hthin, upwardType_sub_one] at h
    split_ifs at h with h1 h2
    · exact h1
    · exact absurd (by linear_combination -h) h1n
    · exact absurd (by linear_combination -h) h10
  have hne (x : X × SignedPerm (Fin (n + 1))) :
      siteLayer H μ (chamberNeighbor p x (t x)) ≠ siteLayer H μ x := fun h ↦
    h10 (by linear_combination (h.symm.trans (hdn x)))
  have hL (x : X × SignedPerm (Fin (n + 1))) : x ∈ L ↔ siteLayer H μ x = ℓ := by simp [L]
  have hT (x : X × SignedPerm (Fin (n + 1))) : x ∈ T' ↔ siteLayer H μ x ≠ ℓ := by simp [T']
  obtain ⟨y, hy, h⟩ := exists_chamberFunctional_layer_eq_of_chamberNeighbor p M τ r hγ hw hρ L T'
    (Finset.disjoint_filter_filter_not _ _ _) t
    (fun x _ h ↦ hne x (congrArg _ h))
    (fun x _ i hi ↦ by
      have h' := congrArg (siteLayer H μ) hi
      rw [hstep, hdn] at h'
      split_ifs at h' with h1 h2
      · exact absurd (by linear_combination h') h1n
      · exact h2
      · exact absurd (by linear_combination h') h10)
    (fun x _ i hi ↦ hback x i (congrArg _ hi))
    (fun x hx ↦ ⟨(hT _).2 fun h ↦ hne x (h.trans ((hL x).1 hx).symm), fun i ↦ by
      by_cases hi : siteLayer H μ (chamberNeighbor p (chamberNeighbor p x (t x)) i) = ℓ
      · left
        rw [hback x i (hi.trans ((hL x).1 hx).symm), chamberNeighbor_chamberNeighbor]
      · exact Or.inr ((hT _).2 hi)⟩)
    l (fun q _ ↦ by
      by_cases hq : siteLayer H μ (ofLex q).1.1 = ℓ
      · exact Finset.mem_union_left _ ((hL _).2 hq)
      · exact Finset.mem_union_right _ ((hT _).2 hq))
  refine ⟨y, ?_, h⟩
  convert hy using 4
  ext q
  simp [hT]

end Layer

/-! ### Coefficients in an algebra of trigonometric polynomials -/

section Coefficients

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ)

/-- **The trigonometric polynomials in the link phases** ([LP1, §8.1], the coefficients of the
class `𝒫` read on the configuration): the `ℚ`-algebra of functions of the configuration generated
by the constants and the link phases `u_b^{±1}`. -/
noncomputable def linkPolynomials :
    Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :=
  Algebra.adjoin ℚ (Set.range (fun z : ℂ ↦ fun _ ↦ z) ∪
    (Set.range (fun b c ↦ ((linkField c b : Circle) : ℂ)) ∪
      Set.range (fun b c ↦ (((linkField c b)⁻¹ : Circle) : ℂ))))

theorem const_mem_linkPolynomials (z : ℂ) : (fun _ ↦ z) ∈ linkPolynomials p r :=
  Algebra.subset_adjoin (Or.inl ⟨z, rfl⟩)

theorem linkField_mem_linkPolynomials (b : CubicalCell X (Fin (n + 1)) 1) :
    (fun c ↦ ((linkField c b : Circle) : ℂ)) ∈ linkPolynomials p r :=
  Algebra.subset_adjoin (Or.inr (Or.inl ⟨b, rfl⟩))

theorem linkField_inv_mem_linkPolynomials (b : CubicalCell X (Fin (n + 1)) 1) :
    (fun c ↦ (((linkField c b)⁻¹ : Circle) : ℂ)) ∈ linkPolynomials p r :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨b, rfl⟩))

/-- The background times the link field, and its inverse, at a link. -/
theorem mul_linkField_mem_linkPolynomials (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (b : CubicalCell X (Fin (n + 1)) 1) :
    (fun c ↦ (((τ * linkField c) b : Circle) : ℂ)) ∈ linkPolynomials p r ∧
      (fun c ↦ ((((τ * linkField c) b)⁻¹ : Circle) : ℂ)) ∈ linkPolynomials p r := by
  constructor
  · have h : (fun c ↦ (((τ * linkField c) b : Circle) : ℂ)) =
        (fun _ ↦ ((τ b : Circle) : ℂ)) *
          fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            ((linkField c b : Circle) : ℂ) := by
      funext c
      simp
    rw [h]
    exact mul_mem (const_mem_linkPolynomials p r _) (linkField_mem_linkPolynomials p r b)
  · have h : (fun c ↦ ((((τ * linkField c) b)⁻¹ : Circle) : ℂ)) =
        (fun _ ↦ (((τ b)⁻¹ : Circle) : ℂ)) *
          fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            (((linkField c b)⁻¹ : Circle) : ℂ) := by
      funext c
      simp [mul_comm]
    rw [h]
    exact mul_mem (const_mem_linkPolynomials p r _) (linkField_inv_mem_linkPolynomials p r b)

variable [DecidableEq X]

omit [DecidableEq X] in
/-- **The bond phases and their inverses are link polynomials.** -/
theorem bondPhase_mem_linkPolynomials (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    (fun c ↦ ((bondPhase p (τ * linkField c) x i : Circle) : ℂ)) ∈ linkPolynomials p r ∧
      (fun c ↦ (((bondPhase p (τ * linkField c) x i)⁻¹ : Circle) : ℂ)) ∈
        linkPolynomials p r := by
  unfold bondPhase
  split_ifs
  · exact mul_linkField_mem_linkPolynomials p r τ _
  · simpa only [inv_inv] using (mul_linkField_mem_linkPolynomials p r τ _).symm
  · exact ⟨by simpa only [Circle.coe_one] using const_mem_linkPolynomials p r 1,
      by simpa only [inv_one, Circle.coe_one] using const_mem_linkPolynomials p r 1⟩

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)

omit [Fintype s] in
/-- **The entries of the chamber Dirac matrix are link polynomials.** -/
theorem chamberDirac_apply_mem_linkPolynomials (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    (fun c ↦ chamberDirac p γ w ρ M (τ * linkField c) a b) ∈ linkPolynomials p r := by
  have h : (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      chamberDirac p γ w ρ M (τ * linkField c) a b) =
      (fun _ ↦ if a = b then (M : ℂ) else 0) - ∑ i, fun c ↦
        if chamberNeighbor p a.1 i = b.1 then
          ((bondPhase p (τ * linkField c) a.1 i : Circle) : ℂ) * bondHopping γ w ρ a.1.2 i a.2 b.2
        else 0 := by
    funext c
    simp [chamberDirac_apply, Finset.sum_apply]
  rw [h]
  refine sub_mem (const_mem_linkPolynomials p r _) (Subalgebra.sum_mem _ fun i _ ↦ ?_)
  by_cases hi : chamberNeighbor p a.1 i = b.1
  · simp only [hi, ite_true]
    exact mul_mem (bondPhase_mem_linkPolynomials p r τ a.1 i).1 (const_mem_linkPolynomials p r _)
  · simp only [hi, ite_false]
    exact zero_mem _

/-- **Evaluation of coefficient functions** at a configuration. -/
noncomputable def coeffEval (𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) : 𝒜 →+* ℂ :=
  (Pi.evalRingHom (fun _ ↦ ℂ) c).comp 𝒜.val.toRingHom

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem coeffEval_apply (𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) (f : 𝒜) :
    coeffEval p r 𝒜 c f = (f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) c :=
  rfl

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
/-- A square matrix of coefficient functions is invertible if it is invertible at every
configuration with inverse of coefficient functions. -/
theorem isUnit_det_of_forall_coeffEval {t : Type*} [Fintype t] [DecidableEq t]
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)} {A B : Matrix t t 𝒜}
    (h : ∀ c, A.map (coeffEval p r 𝒜 c) * B.map (coeffEval p r 𝒜 c) = 1) : IsUnit A.det := by
  refine isUnit_det_of_right_inverse (B := B) ?_
  ext α β c
  have := congrFun (congrFun (h c) α) β
  rw [← Matrix.map_mul, Matrix.map_apply, coeffEval_apply] at this
  rw [this, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

variable {p r}

/-- **The chamber Dirac matrices as one matrix of link polynomials** in a coefficient algebra
`𝒜` containing them. -/
noncomputable def chamberDiracCoeff
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) 𝒜 :=
  Matrix.of fun a b ↦ ⟨_, h𝒜 (chamberDirac_apply_mem_linkPolynomials p r γ w ρ M τ a b)⟩

omit [Fintype s] in
theorem chamberDiracCoeff_map
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    (chamberDiracCoeff γ w ρ M τ h𝒜).map (coeffEval p r 𝒜 c) =
      chamberDirac p γ w ρ M (τ * linkField c) := by
  ext a b
  rfl

/-- **The block of a simple bond is invertible over the link polynomials**: its inverse
`-u(x, x')⁻¹ w(x, x')⁻¹` has link-polynomial entries. -/
theorem isUnit_det_submatrix_chamberDiracCoeff
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {x y : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)} (hxy : chamberNeighbor p x i = y)
    (hx : y ≠ x) (huniq : ∀ i', chamberNeighbor p x i' = y → i' = i) (hw : w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) :
    IsUnit ((chamberDiracCoeff γ w ρ M τ h𝒜).submatrix (Prod.mk x) (Prod.mk y)).det := by
  subst hxy
  set Hi := (bondHopping γ w ρ x.2 i)⁻¹
  have hH : bondHopping γ w ρ x.2 i * Hi = 1 := Matrix.mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).1 (isUnit_bondHopping hγ x.2 i hw hρ))
  have hmem (α β : s) : (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      -((((bondPhase p (τ * linkField c) x i)⁻¹ : Circle) : ℂ) * Hi α β)) ∈ 𝒜 := by
    have h := h𝒜 (neg_mem (mul_mem (bondPhase_mem_linkPolynomials p r τ x i).2
      (const_mem_linkPolynomials p r (Hi α β))))
    convert h using 1
  set B : Matrix s s 𝒜 := Matrix.of fun α β ↦ ⟨_, hmem α β⟩
  refine isUnit_det_of_forall_coeffEval p r (B := B) fun c ↦ ?_
  have hA : ((chamberDiracCoeff γ w ρ M τ h𝒜).submatrix (Prod.mk x)
      (Prod.mk (chamberNeighbor p x i))).map (coeffEval p r 𝒜 c) =
      -(((bondPhase p (τ * linkField c) x i : Circle) : ℂ) • bondHopping γ w ρ x.2 i) := by
    rw [← submatrix_chamberDirac_chamberNeighbor M _ hx huniq,
      ← chamberDiracCoeff_map γ w ρ M τ h𝒜 c]
    rfl
  have hB : B.map (coeffEval p r 𝒜 c) =
      -((((bondPhase p (τ * linkField c) x i)⁻¹ : Circle) : ℂ) • Hi) := by
    ext α β
    rfl
  rw [hA, hB, neg_mul_neg, smul_mul_smul_comm, hH, Circle.coe_inv,
    mul_inv_cancel₀ (Circle.coe_ne_zero _), one_smul]

omit [Fintype s] in
/-- **The blocks from and to a matching site vanish off the layer data**, over the link
polynomials (`submatrix_chamberDirac_matching_eq_zero`). -/
theorem chamberDiracCoeff_matching_eq_zero
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜) {x z : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    {T' : Finset (X × SignedPerm (Fin (n + 1)))}
    (hT : chamberNeighbor p x i ∈ T' ∧ ∀ j,
      chamberNeighbor p (chamberNeighbor p x i) j = x ∨
        chamberNeighbor p (chamberNeighbor p x i) j ∈ T') (hzx : z ≠ x) (hz : z ∉ T')
    (α β : s) :
    chamberDiracCoeff γ w ρ M τ h𝒜 (z, α) (chamberNeighbor p x i, β) = 0 ∧
      chamberDiracCoeff γ w ρ M τ h𝒜 (chamberNeighbor p x i, β) (z, α) = 0 := by
  have hz' := fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
    submatrix_chamberDirac_matching_eq_zero (γ := γ) (w := w) (ρ := ρ) M (τ * linkField c) hT
      hzx hz
  exact ⟨Subtype.ext (funext fun c ↦ congrFun (congrFun (hz' c).1 α) β),
    Subtype.ext (funext fun c ↦ congrFun (congrFun (hz' c).2 β) α)⟩

end Coefficients

/-! ### Thin-layer identities within the class of link-polynomial coefficients -/

section LayerCoefficients

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
  (M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)

omit [DecidableEq X] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **Level sets of a layer function are matched layers**: if the matching neighbour `x^{(t x)}`
changes the level `λ`, is reached from `x` only along `t x`, and returns to the level of `x` only
along `t x`, then the level set `L = {λ = ℓ}` and its complement `T'` satisfy the hypotheses of
`exists_chamberFunctional_layer_eq_of_chamberNeighbor`. -/
theorem level_layerData {G : Type*} (lev : X × SignedPerm (Fin (n + 1)) → G) (ℓ : G)
    [DecidablePred fun x ↦ lev x = ℓ] (t : X × SignedPerm (Fin (n + 1)) → Fin (n + 2))
    (hA : ∀ x, lev (chamberNeighbor p x (t x)) ≠ lev x)
    (hC : ∀ x i, lev (chamberNeighbor p (chamberNeighbor p x (t x)) i) = lev x → i = t x)
    (x : X × SignedPerm (Fin (n + 1))) (hx : lev x = ℓ) :
    chamberNeighbor p x (t x) ≠ x ∧
      (∀ i, chamberNeighbor p (chamberNeighbor p x (t x)) i = x → i = t x) ∧
      (chamberNeighbor p x (t x) ∈ Finset.univ.filter (fun y ↦ ¬lev y = ℓ) ∧ ∀ i,
        chamberNeighbor p (chamberNeighbor p x (t x)) i = x ∨
          chamberNeighbor p (chamberNeighbor p x (t x)) i ∈
            Finset.univ.filter (fun y ↦ ¬lev y = ℓ)) := by
  refine ⟨fun h ↦ hA x (congrArg lev h), fun i hi ↦ hC x i (congrArg lev hi),
    by simpa [hx] using hA x, fun i ↦ ?_⟩
  by_cases hi : lev (chamberNeighbor p (chamberNeighbor p x (t x)) i) = ℓ
  · left
    rw [hC x i (hi.trans hx.symm), chamberNeighbor_chamberNeighbor]
  · exact Or.inr (by simpa using hi)

/-- **[LP1, eq:diag-thin-layer-identity] within the class `𝒫`**: for a coefficient algebra `𝒜`
of functions of the configuration containing the link polynomials, a level set `L = {λ = ℓ}`
matched along `t` (as in `level_layerData`), a Clifford family, nonzero weights and `ρ² ≠ 1`,
every integrand `y` with coefficients in `𝒜` has an integrand `y'` with coefficients in `𝒜` and no
field over `L`, such that `Z[Φ y] = Z[Φ y']` for every bosonic factor `Φ`. -/
theorem exists_chamberFunctional_level_eq_of_le
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {G : Type*} (lev : X × SignedPerm (Fin (n + 1)) → G) (ℓ : G)
    (t : X × SignedPerm (Fin (n + 1)) → Fin (n + 2))
    (hA : ∀ x, lev (chamberNeighbor p x (t x)) ≠ lev x)
    (hB : ∀ x i, chamberNeighbor p x i = chamberNeighbor p x (t x) → i = t x)
    (hC : ∀ x i, lev (chamberNeighbor p (chamberNeighbor p x (t x)) i) = lev x → i = t x)
    (y : ExteriorAlgebra 𝒜 (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → 𝒜)) :
    ∃ y' ∈ Algebra.adjoin 𝒜 ((fun q ↦ ι 𝒜 (Pi.basisFun 𝒜 _ q)) '' {q | lev (ofLex q).1.1 ≠ ℓ}),
      ∀ Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ,
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (coeffEval p r 𝒜 c) y) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (coeffEval p r 𝒜 c) y') := by
  classical
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (X × SignedPerm (Fin (n + 1))),
      T' = Finset.univ.filter fun x ↦ ¬lev x = ℓ := ⟨_, rfl⟩
  have hdata (x : X × SignedPerm (Fin (n + 1))) (hx : x ∈ Finset.univ.filter fun x ↦ lev x = ℓ) :=
    hT' ▸ level_layerData p lev ℓ t hA hC x (by simpa using hx)
  have hT (x : X × SignedPerm (Fin (n + 1))) : x ∈ T' ↔ lev x ≠ ℓ := by simp [hT']
  have hy : y ∈ Algebra.adjoin 𝒜 ((fun q ↦ ι 𝒜 (Pi.basisFun 𝒜 _ q)) ''
      {q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 |
        (ofLex q).1.1 ∈ (Finset.univ.filter fun x ↦ lev x = ℓ) ∪ T'}) := by
    refine mem_adjoin_ι_basisFun_of_forall (fun q ↦ ?_) y
    change (ofLex q).1.1 ∈ (Finset.univ.filter fun x ↦ lev x = ℓ) ∪ T'
    by_cases hq : lev (ofLex q).1.1 = ℓ
    · exact Finset.mem_union_left _ (by simpa using hq)
    · exact Finset.mem_union_right _ ((hT _).2 hq)
  obtain ⟨y', hy', h⟩ := exists_chamberFunctional_layer_eq_of_mem_adjoin p γ w ρ M τ r
    (coeffEval p r 𝒜) (chamberDiracCoeff γ w ρ M τ h𝒜) (chamberDiracCoeff_map γ w ρ M τ h𝒜)
    (Finset.univ.filter fun x ↦ lev x = ℓ) T' (fun x ↦ chamberNeighbor p x (t x))
    (hT' ▸ Finset.disjoint_filter_filter_not _ _ _)
    (fun x hx i hi hT β ↦ chamberDiracCoeff_matching_eq_zero γ w ρ M τ h𝒜 (hdata x hx).2.2 hi hT
      i.2 β)
    (fun x hx ↦ isUnit_det_submatrix_chamberDiracCoeff γ w ρ M τ h𝒜 hγ rfl (hdata x hx).1
      (hB x) (hw _) hρ)
    (fun x hx ↦ isUnit_det_submatrix_chamberDiracCoeff γ w ρ M τ h𝒜 hγ
      (chamberNeighbor_chamberNeighbor p x (t x)) (hdata x hx).1.symm (hdata x hx).2.1 (hw _)
      hρ) hy
  refine ⟨y', ?_, h⟩
  convert hy' using 4
  ext q
  exact (hT _).symm

/-- **[LP1, eq:diag-thin-layer-identity] within the class `𝒫`, on a thin layer of a torus**
(`R^+_𝕃`): as `exists_chamberFunctional_siteLayer_eq`, with coefficients in any algebra `𝒜`
containing the link polynomials. -/
theorem exists_chamberFunctional_siteLayer_eq_of_le
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {N : ℕ} (hN : 3 ≤ N) (H : X →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N)) (ℓ : ZMod N)
    (y : ExteriorAlgebra 𝒜 (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → 𝒜)) :
    ∃ y' ∈ Algebra.adjoin 𝒜 ((fun q ↦ ι 𝒜 (Pi.basisFun 𝒜 _ q)) ''
        {q | siteLayer H μ (ofLex q).1.1 ≠ ℓ}),
      ∀ Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ,
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (coeffEval p r 𝒜 c) y) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (coeffEval p r 𝒜 c) y') :=
  exists_chamberFunctional_level_eq_of_le p M τ r h𝒜 hγ hw hρ (siteLayer H μ) ℓ
    (fun x ↦ upwardType (thinLayer μ (SemidirectProduct.inr x.2)))
    (fun x ↦ (siteLayer_matching_upwardType hN hH x).1)
    (fun x ↦ (siteLayer_matching_upwardType hN hH x).2.1)
    (fun x ↦ (siteLayer_matching_upwardType hN hH x).2.2) y

/-- **[LP1, eq:diag-thin-layer-identity] within the class `𝒫`, on a thin layer of a torus**
(`R^-_𝕃`). -/
theorem exists_chamberFunctional_siteLayer_eq_down_of_le
    {𝒜 : Subalgebra ℚ (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)}
    (h𝒜 : linkPolynomials p r ≤ 𝒜)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {N : ℕ} (hN : 3 ≤ N) (H : X →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H (p v) = (((2 * n + 2) * v μ : ℤ) : ZMod N)) (ℓ : ZMod N)
    (y : ExteriorAlgebra 𝒜 (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → 𝒜)) :
    ∃ y' ∈ Algebra.adjoin 𝒜 ((fun q ↦ ι 𝒜 (Pi.basisFun 𝒜 _ q)) ''
        {q | siteLayer H μ (ofLex q).1.1 ≠ ℓ}),
      ∀ Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ,
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (coeffEval p r 𝒜 c) y) =
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • mapRingHom (coeffEval p r 𝒜 c) y') :=
  exists_chamberFunctional_level_eq_of_le p M τ r h𝒜 hγ hw hρ (siteLayer H μ) ℓ
    (fun x ↦ downwardType (thinLayer μ (SemidirectProduct.inr x.2)))
    (fun x ↦ (siteLayer_matching_downwardType hN hH x).1)
    (fun x ↦ (siteLayer_matching_downwardType hN hH x).2.1)
    (fun x ↦ (siteLayer_matching_downwardType hN hH x).2.2) y

end LayerCoefficients

end AbelianGauge
