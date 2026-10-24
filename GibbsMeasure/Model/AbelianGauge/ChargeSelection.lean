/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.OuterPlane
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MonomialSubstitution

/-!
# Gauge covariance of the chamber functional and the charge selection rule

A real gauge transformation `A ↦ A + dχ` preserves the configuration measure and the field
strength, and conjugates the chamber Dirac matrix by the site-diagonal phases `g = e^{iqχ ∘ π}`
(`chamberDirac_eq_diagonal_mul_mul_diagonal`, `bondPhase_exp_add_coboundary`). Substituting
`ψ ↦ g⁻¹ ψ`, `ψ̄ ↦ g ψ̄` (Jacobian one) gives the **gauge covariance of the functional**
(`chamberFunctional_gauge`): `Z[G] = Z[c ↦ φ_g (G (c + dχ))]`.

A term `Φ(F) χ_k e_S` (a function of the field strength, a link character and a basis monomial of
the fields) picks up the phase `e^{iq⟨d*k - 𝔮_S, χ⟩}`, `𝔮_S` the charge of the monomial
(`fieldCharge`: `+1` for each `ψ`, `-1` for each `ψ̄` over a photon site). Choosing `χ`
concentrated at one site gives the **charge selection rule** (`chamberFunctional_basis_eq_zero`):
the functional of such a term vanishes unless `d*k = 𝔮_S`. This is the gauge invariance used in
[LP1, eq:diag-lowest-plane-charge]: after the thin-layer maps only terms whose photon exponent has
the divergence of their fermion charge contribute.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.2 (the class `𝒫`) and §8.3 (eq:diag-lowest-plane-charge).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm ExteriorAlgebra

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **A diagonal pair substitution is a monomial substitution**: `ψⱼ ↦ dⱼ ψⱼ`, `ψ̄ᵢ ↦ d'ᵢ ψ̄ᵢ`. -/
theorem pairMap_diagonal (d d' : κ → R) :
    pairMap (diagonal d) (diagonal d') = monomialSubst (Equiv.refl _)
      (fun q : κ ×ₗ Fin 2 ↦ if (ofLex q).2 = 0 then d (ofLex q).1 else d' (ofLex q).1) := by
  refine LinearMap.ext fun v ↦ funext fun q ↦ ?_
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective q
  simp only [pairMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, reindex_apply,
    submatrix_apply, monomialSubst, LinearMap.coe_mk, AddHom.coe_mk, Equiv.refl_symm,
    Equiv.refl_apply]
  rw [← toLex.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  fin_cases c
  · simp [blockDiagonal_apply, diagonal_apply]
  · simp [blockDiagonal_apply, diagonal_apply]

end ExteriorAlgebra

namespace AbelianGauge

section Gauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

variable (r) in
/-- **The real gauge shift** `A ↦ A + dχ` of the configurations. -/
noncomputable def gaugeShift (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ) :
    Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 :=
  ((coboundary (fun μ ↦ p (Pi.single μ 1)) 0 χ,
    (0 : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1))) :
      Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)

variable (r) in
/-- **The gauge phase** `e^{2πi χ(x) / r}` at a photon site. -/
noncomputable def gaugePhase (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ) (x : X) : Circle :=
  Circle.exp (2 * Real.pi / r * χ (vertexEquiv x))

omit [DecidableEq X] [Fintype X] in
theorem bondPhase_one (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p (1 : CubicalCell X (Fin (n + 1)) 1 → Circle) x i = 1 := by
  unfold bondPhase
  split_ifs <;> simp

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The bond phases after a gauge shift.** -/
theorem bondPhase_linkField_add_gaugeShift (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    bondPhase p (τ * linkField (c + gaugeShift p r χ)) x i =
      (gaugePhase r χ x.1)⁻¹ * bondPhase p (τ * linkField c) x i *
        gaugePhase r χ (chamberNeighbor p x i).1 := by
  have h0 := bondPhase_exp_add_coboundary p (2 * Real.pi / r) 0 χ x i
  simp only [Pi.zero_apply, mul_zero, Circle.exp_zero, zero_add] at h0
  have h1 : (fun _ : CubicalCell X (Fin (n + 1)) 1 ↦ (1 : Circle)) = 1 := rfl
  rw [h1, bondPhase_one, mul_one] at h0
  rw [gaugeShift, linkField_add, linkField_mk, ← mul_assoc, bondPhase_mul, bondPhase_mul, h0,
    gaugePhase, gaugePhase]
  ac_rfl

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem fieldStrength_add_gaugeShift (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    fieldStrength _ r 1 (c + gaugeShift p r χ) = fieldStrength _ r 1 c :=
  fieldStrength_add_mk_coboundary c χ

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem measurableEmbedding_add_gaugeShift [Finite X] (hr : 0 < r)
    (c₀ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    MeasurableEmbedding (· + c₀) :=
  have := Fintype.ofFinite X
  MeasurableEmbedding.of_measurable_inverse (measurePreserving_add_right hr c₀).measurable
    (by
      have h : Function.Surjective fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
          c + c₀ := fun c ↦ ⟨c - c₀, sub_add_cancel c c₀⟩
      rw [h.range_eq]
      exact MeasurableSet.univ)
    (measurePreserving_add_right hr (-c₀)).measurable fun c ↦ add_neg_cancel_right c c₀

/-- **Gauge covariance of the chamber functional** ([LP1, §2]): for a real gauge `χ` with phases
`g = e^{2πiχ/r}`, `Z[G] = Z[c ↦ φ_g (G (c + dχ))]`, `φ_g` the substitution `ψ ↦ g⁻¹ ψ`,
`ψ̄ ↦ g ψ̄` (a site-diagonal pair substitution of determinant one). -/
theorem chamberFunctional_gauge (hr : 0 < r) (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M τ r G = chamberFunctional p γ w ρ M τ r (fun c ↦
      map (pairMap (diagonal fun a ↦ (((gaugePhase r χ a.1.1)⁻¹ : Circle) : ℂ))
        (diagonal fun a ↦ ((gaugePhase r χ a.1.1 : Circle) : ℂ)))
        (G (c + gaugeShift p r χ))) := by
  set c₀ := gaugeShift p r χ with hc₀
  set g := gaugePhase (X := X) (n := n) r χ
  set P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
    diagonal fun a ↦ ((g a.1.1 : Circle) : ℂ)
  set P' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
    diagonal fun a ↦ (((g a.1.1)⁻¹ : Circle) : ℂ)
  have hPP' : P * P' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hP'P : P' * P = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have hdet : P.det * P'.det = 1 := by rw [← det_mul, hPP', det_one]
  have hD (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      chamberDirac p γ w ρ M (τ * linkField (c + c₀)) =
        P' * chamberDirac p γ w ρ M (τ * linkField c) * P :=
    chamberDirac_eq_diagonal_mul_mul_diagonal p γ w ρ M g
      (bondPhase_linkField_add_gaugeShift p τ χ c)
  have hinv (y : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
      map (pairMap P P') (map (pairMap P' P) y) = y := by
    rw [← AlgHom.comp_apply, map_comp_map, pairMap_comp_pairMap, hPP', hP'P, pairMap_one_one,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral]
  conv_lhs => rw [← (measurePreserving_add_right hr c₀).integral_comp
    (measurableEmbedding_add_gaugeShift p hr c₀)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only
  rw [hc₀, fieldStrength_add_gaugeShift, ← hc₀, hD c]
  congr 1
  have hgf : gaussianForm (P' * chamberDirac p γ w ρ M (τ * linkField c) * P) =
      map (pairMap P P') (gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) := by
    rw [map_pairMap_gaussianForm, diagonal_transpose]
  conv_lhs => rw [hgf, ← IsNilpotent.map_exp (isNilpotent_gaussianForm _), ← hinv (G (c + c₀)),
    ← map_mul, berezin_map_pairMap]
  convert one_mul _ using 2
  convert hdet

end Gauge

/-! ### The charge selection rule -/

section Charge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The charge of a monomial of the fields** at a photon site: the number of `ψ` minus the
number of `ψ̄` over it. -/
def fieldCharge (S : Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) (x : X) : ℤ :=
  ∑ q ∈ S with (ofLex q).1.1.1 = x, if (ofLex q).2 = 0 then 1 else -1

omit [AddCommGroup X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- A monomial with no field over `x` has no charge there. -/
theorem fieldCharge_eq_zero {S : Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)} {x : X}
    (h : ∀ q ∈ S, (ofLex q).1.1.1 ≠ x) : fieldCharge S x = 0 := by
  rw [fieldCharge, Finset.filter_false_of_mem h, Finset.sum_empty]

omit [DecidableEq X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem linkChar_add_config (k : CubicalCell X (Fin (n + 1)) 1 → ℤ)
    (c c' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    linkChar p r k (c + c') = linkChar p r k c * linkChar p r k c' := by
  rw [linkChar, linkChar, linkChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [linkField_add, Pi.mul_apply, Circle.coe_mul, mul_zpow]

omit [DecidableEq X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The link character of a gauge shift** is `e^{(2πi/r)⟨d*k, χ⟩}`. -/
theorem linkChar_gaugeShift (k : CubicalCell X (Fin (n + 1)) 1 → ℤ)
    (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ) :
    linkChar p r k (gaugeShift p r χ) =
      Complex.exp (((2 * Real.pi / r * ∑ v, χ v *
        ((codiff (R := ℤ) (fun μ ↦ p (Pi.single μ 1)) 0 k v : ℤ) : ℝ) : ℝ) : ℂ) *
          Complex.I) := by
  rw [gaugeShift, linkChar_mk]
  congr 1
  have h := sum_coboundary_mul (e := fun μ ↦ p (Pi.single μ 1)) χ
    (fun b ↦ (k b : ℝ))
  have hc : codiff (fun μ ↦ p (Pi.single μ 1)) 0 (fun b ↦ (k b : ℝ)) =
      fun v ↦ ((codiff (fun μ ↦ p (Pi.single μ 1)) 0 k v : ℤ) : ℝ) :=
    codiff_map (Int.castRingHom ℝ) k
  rw [hc] at h
  rw [← h]
  push_cast
  congr 2
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- **The charge selection rule** ([LP1, §8.2–§8.3]): for a function `Φ` of the field strength,
a link character `χ_k` and a basis monomial `e_S` of the fields, the functional of
`Φ(F) χ_k e_S` vanishes unless the divergence of `k` is the charge of `S` at every photon site. -/
theorem chamberFunctional_basis_eq_zero (hr : 0 < r)
    (Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) (k : CubicalCell X (Fin (n + 1)) 1 → ℤ)
    (S : Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) {x₀ : X}
    (hm : codiff (R := ℤ) (fun μ ↦ p (Pi.single μ 1)) 0 k (vertexEquiv x₀) ≠ fieldCharge S x₀) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
      (linkChar p r k c • (Pi.basisFun ℂ _).ExteriorAlgebra S)) = 0 := by
  set m : ℤ := codiff (R := ℤ) (fun μ ↦ p (Pi.single μ 1)) 0 k (vertexEquiv x₀) - fieldCharge S x₀
    with hmdef
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hm
  set t : ℝ := r / (2 * m) with ht
  set χ : CubicalCell X (Fin (n + 1)) 0 → ℝ := fun v ↦ if v = vertexEquiv x₀ then t else 0
    with hχ
  have hχv (a : X) : χ (vertexEquiv a) = if a = x₀ then t else 0 := by
    simp only [hχ, EmbeddingLike.apply_eq_iff_eq]
  set lam : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ := fun q ↦
    if (ofLex q).2 = 0 then (((gaugePhase r χ (ofLex q).1.1.1)⁻¹ : Circle) : ℂ)
    else ((gaugePhase r χ (ofLex q).1.1.1 : Circle) : ℂ) with hlamdef
  have hlam (q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) : lam q =
      Complex.exp (((2 * Real.pi / r * (if (ofLex q).1.1.1 = x₀ then t else 0) *
        (if (ofLex q).2 = 0 then -1 else 1) : ℝ) : ℂ) * Complex.I) := by
    simp only [hlamdef, gaugePhase, hχv]
    split_ifs <;> simp [← Circle.exp_neg, Circle.coe_exp]
  have hsum : ∑ q ∈ S, 2 * Real.pi / r * (if (ofLex q).1.1.1 = x₀ then t else 0) *
      (if (ofLex q).2 = 0 then (-1 : ℝ) else 1) = -(2 * Real.pi / r * t * fieldCharge S x₀) := by
    rw [fieldCharge, Int.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp
  have hphase : linkChar p r k (gaugeShift p r χ) * ∏ q ∈ S, lam q = -1 := by
    rw [linkChar_gaugeShift, Finset.prod_congr rfl fun q _ ↦ hlam q, ← Complex.exp_sum,
      ← Finset.sum_mul, ← Complex.exp_add, ← add_mul]
    have hv : ∑ v, χ v * ((codiff (R := ℤ) (fun μ ↦ p (Pi.single μ 1)) 0 k v : ℤ) : ℝ) =
        t * (codiff (R := ℤ) (fun μ ↦ p (Pi.single μ 1)) 0 k (vertexEquiv x₀) : ℝ) := by
      simp only [hχ, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hexp : ((2 * Real.pi / r * ∑ v, χ v *
        ((codiff (R := ℤ) (fun μ ↦ p (Pi.single μ 1)) 0 k v : ℤ) : ℝ) : ℝ) : ℂ) +
        ∑ q ∈ S, (((2 * Real.pi / r * (if (ofLex q).1.1.1 = x₀ then t else 0) *
          (if (ofLex q).2 = 0 then -1 else 1) : ℝ) : ℂ)) = (Real.pi : ℂ) := by
      rw [← Complex.ofReal_sum, hsum, hv, ← Complex.ofReal_add]
      congr 1
      have hr0 : r ≠ 0 := hr.ne'
      have hmm : (m : ℝ) = (codiff (R := ℤ) (fun μ ↦ p (Pi.single μ 1)) 0 k (vertexEquiv x₀) : ℝ) -
          (fieldCharge S x₀ : ℝ) := by rw [hmdef]; push_cast; ring
      rw [ht]
      field_simp
      rw [hmm]
      ring
    rw [hexp, Complex.exp_pi_mul_I]
  have key : (fun c ↦ map (pairMap (diagonal fun a ↦ (((gaugePhase r χ a.1.1)⁻¹ : Circle) : ℂ))
      (diagonal fun a ↦ ((gaugePhase r χ a.1.1 : Circle) : ℂ)))
        (Φ (fieldStrength _ r 1 (c + gaugeShift p r χ)) •
          (linkChar p r k (c + gaugeShift p r χ) • (Pi.basisFun ℂ _).ExteriorAlgebra S))) =
      (-1 : ℂ) • fun c ↦ Φ (fieldStrength _ r 1 c) •
        (linkChar p r k c • (Pi.basisFun ℂ _).ExteriorAlgebra S) := by
    funext c
    rw [pairMap_diagonal, map_smul, map_smul, map_monomialSubst_refl_basis,
      fieldStrength_add_gaugeShift, linkChar_add_config, Pi.smul_apply, ← hphase]
    simp only [hlamdef, smul_smul]
    ring_nf
  have h := chamberFunctional_gauge p γ w ρ M τ hr χ (fun c ↦ Φ (fieldStrength _ r 1 c) •
    (linkChar p r k c • (Pi.basisFun ℂ _).ExteriorAlgebra S))
  rw [key, chamberFunctional_smul] at h
  linear_combination h / 2

end Charge

end AbelianGauge
