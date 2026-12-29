/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorZero

/-!
# The quadratic coefficient of an interaction, bounded by its weighted coefficient norm

QED3_supplement.tex Step 9 of the proof of Theorem 5.16 (l.4596–4609): from the weighted norm
`|∑_X E(X; Ω, H^♯ Ψ)|_{aw₂}` "the moduli of the entries of `K_E` have a sum not larger than
`ℓ_⋆³ δ_⋆`", and with `|Ψ_u(y)| = ℓ_⋆^{-3/2}`, `|z̄ - d_⋆| ≤ δ_⋆`. This file owns the first,
norm-theoretic half of that step, at every element of the Grassmann algebra and every constant
weight `a ≥ 0`:

* `AbelianGauge.Extraction.sq_mul_norm_bilinearCoeff_le_of_le_weight`: the component of degree
  `(1, 1)` at `(v', v)` is bounded by `a⁻² sup |v'| sup |v|` times the weighted coefficient norm at
  generator weights `w ≥ 0` that are at least `a` on the generators where `v'` (barred) or `v`
  (unbarred) does not vanish (QED3_supplement.tex l.5022–5024: the weights `h_k` of the ordinary
  legs, the Hölder legs carrying zero);
* `AbelianGauge.Extraction.sq_mul_norm_bilinearCoeff_le`: its case of the constant weight `a` (the
  pair monomials `ψ̄_i ψ_j` are distinct and each carries the weight `a²`);
* `AbelianGauge.Extraction.sq_mul_norm_quadraticReading_val_gaussianDensity_sub_le`: the reading
  of `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)` at `v` differs from `⟨v, A v⟩` by at most
  `a⁻² (sup |v|)² ‖V‖_a`;
* `AbelianGauge.norm_rpow_smul_towerConstantMode_apply_le` and
  `AbelianGauge.sq_mul_norm_quadraticReading_val_gaussianDensity_towerConstantMode_sub_le`: at
  the normalized constant mode `N^{-3/2} e^{-i θ·y/N} u` with `|u| ≤ 1` the deviation is at most
  `a⁻² N⁻³ ‖V‖_a` (the print's `ℓ_⋆^{-3}` factor).

The bound of `‖V‖_{aw₂}` at the tuned activity (Step 9's first display) and the calibration
`ℓ_⋆³ δ_⋆ ≤ 10⁻⁵ e_⋆^{3/4 - 10ε} d_⋆` (l.4605–4607) are not proved here.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 7–9 (l.4577–4609).
-/

@[expose] public section

noncomputable section

open Matrix Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

section Bound

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The component of degree `(1, 1)` is bounded by the weighted coefficient norm, at weights
that are large on the support of the vectors** (QED3_supplement.tex 4c4750b l.5022–5024: the
weighted norm bounds the pair coefficients `E_{20}(X)_{ββ'}` with the weights `h_k` of the legs
that the inserted fields occupy): for `‖v' i‖ ≤ r'`, `‖v j‖ ≤ r` (`r, r' ≥ 0`), a weight `a ≥ 0`
and generator weights `w ≥ 0` with `a ≤ w(ψ̄_i)` where `v' i ≠ 0` and `a ≤ w(ψ_j)` where
`v j ≠ 0`, `a² |∑_{ij} v'_i v_j x_{ψ̄_i ψ_j}| ≤ r' r ‖x‖_w`. -/
theorem sq_mul_norm_bilinearCoeff_le_of_le_weight (v' v : κ → ℂ) {w : κ ×ₗ Fin 2 → ℝ}
    (hw : 0 ≤ w) {r' r a : ℝ} (hr' : 0 ≤ r') (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hv' : ∀ i, ‖v' i‖ ≤ r') (hv : ∀ j, ‖v j‖ ≤ r)
    (hw' : ∀ i, v' i ≠ 0 → a ≤ w (toLex (i, 1))) (hw₀ : ∀ j, v j ≠ 0 → a ≤ w (toLex (j, 0)))
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    a ^ 2 * ‖bilinearCoeff v' v x‖ ≤
      r' * r * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w x := by
  classical
  have hpq : ∀ t : κ × κ, toLex (t.1, (1 : Fin 2)) ≠ toLex (t.2, (0 : Fin 2)) := fun t h ↦ by
    simp at h
  have hinj : Function.Injective fun t : κ × κ ↦
      ({toLex (t.1, (1 : Fin 2)), toLex (t.2, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) := by
    intro t t' h
    have h' : ({toLex (t.1, (1 : Fin 2)), toLex (t.2, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) =
        {toLex (t'.1, (1 : Fin 2)), toLex (t'.2, (0 : Fin 2))} := h
    have h1 : toLex (t.1, (1 : Fin 2)) ∈
        ({toLex (t'.1, (1 : Fin 2)), toLex (t'.2, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) := by
      rw [← h']
      simp
    have h2 : toLex (t.2, (0 : Fin 2)) ∈
        ({toLex (t'.1, (1 : Fin 2)), toLex (t'.2, (0 : Fin 2))} : Finset (κ ×ₗ Fin 2)) := by
      rw [← h']
      simp
    have e1 : t.1 = t'.1 := by simpa using h1
    have e2 : t.2 = t'.2 := by simpa using h2
    exact Prod.ext e1 e2
  have hsum := norm_constCoeff_add_sum_le (G := κ ×ₗ Fin 2) (w := w) hw
    (fun t : κ × κ ↦ toLex (t.1, (1 : Fin 2))) (fun t ↦ toLex (t.2, (0 : Fin 2))) hpq hinj x
  have hterm : ∀ i j, a ^ 2 * ‖v' i * v j *
      pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖ ≤
        r' * r * (‖pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖ *
          (w (toLex (i, (1 : Fin 2))) * w (toLex (j, (0 : Fin 2))))) := by
    intro i j
    have hR : 0 ≤ r' * r * (‖pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖ *
        (w (toLex (i, (1 : Fin 2))) * w (toLex (j, (0 : Fin 2))))) :=
      mul_nonneg (mul_nonneg hr' hr) (mul_nonneg (norm_nonneg _) (mul_nonneg (hw _) (hw _)))
    by_cases h1 : v' i = 0
    · rw [h1, zero_mul, zero_mul, norm_zero, mul_zero]
      exact hR
    by_cases h2 : v j = 0
    · rw [h2, mul_zero, zero_mul, norm_zero, mul_zero]
      exact hR
    have hww : a ^ 2 ≤ w (toLex (i, (1 : Fin 2))) * w (toLex (j, (0 : Fin 2))) := by
      rw [sq]
      exact mul_le_mul (hw' i h1) (hw₀ j h2) ha (hw _)
    have hvv : ‖v' i‖ * ‖v j‖ ≤ r' * r := mul_le_mul (hv' i) (hv j) (norm_nonneg _) hr'
    rw [norm_mul, norm_mul]
    calc a ^ 2 * (‖v' i‖ * ‖v j‖ *
          ‖pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖)
        = ‖v' i‖ * ‖v j‖ *
          (a ^ 2 * ‖pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖) := by ring
      _ ≤ r' * r * ((w (toLex (i, (1 : Fin 2))) * w (toLex (j, (0 : Fin 2)))) *
          ‖pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖) :=
          mul_le_mul hvv (mul_le_mul_of_nonneg_right hww (norm_nonneg _))
            (mul_nonneg (sq_nonneg a) (norm_nonneg _)) (mul_nonneg hr' hr)
      _ = _ := by ring
  have hb : ‖bilinearCoeff v' v x‖ ≤ ∑ i, ∑ j, ‖v' i * v j *
      pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖ := by
    simp only [bilinearCoeff, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
  have hS : ∑ i, ∑ j, a ^ 2 * ‖v' i * v j *
      pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖ ≤
        r' * r * ∑ t : κ × κ,
          ‖pairCoeff (toLex (t.1, (1 : Fin 2))) (toLex (t.2, (0 : Fin 2))) x‖ *
            (w (toLex (t.1, (1 : Fin 2))) * w (toLex (t.2, (0 : Fin 2)))) := by
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  have hc := norm_nonneg (constCoeff x)
  calc a ^ 2 * ‖bilinearCoeff v' v x‖
      ≤ a ^ 2 * ∑ i, ∑ j, ‖v' i * v j *
          pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖ :=
        mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    _ = ∑ i, ∑ j, a ^ 2 * ‖v' i * v j *
          pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x‖ := by
        simp only [Finset.mul_sum]
    _ ≤ _ := hS
    _ ≤ r' * r * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w x :=
        mul_le_mul_of_nonneg_left (by linarith [hsum]) (mul_nonneg hr' hr)

/-- **The component of degree `(1, 1)` is bounded by the weighted coefficient norm**: for
`‖v' i‖ ≤ r'`, `‖v j‖ ≤ r` (`r, r' ≥ 0`) and a constant weight `a ≥ 0`,
`a² |∑_{ij} v'_i v_j x_{ψ̄_i ψ_j}| ≤ r' r ‖x‖_a`. The case `w = a` of
`sq_mul_norm_bilinearCoeff_le_of_le_weight`. -/
theorem sq_mul_norm_bilinearCoeff_le (v' v : κ → ℂ) {r' r a : ℝ} (hr' : 0 ≤ r') (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hv' : ∀ i, ‖v' i‖ ≤ r') (hv : ∀ j, ‖v j‖ ≤ r)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    a ^ 2 * ‖bilinearCoeff v' v x‖ ≤
      r' * r * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ a) x :=
  sq_mul_norm_bilinearCoeff_le_of_le_weight v' v (fun _ ↦ ha) hr' hr ha hv' hv
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) x

/-- **The reading of a Gaussian density with an interaction differs from the Gaussian form by
at most the weighted norm of the interaction**: for `det D₀ ≠ 0`, `‖v i‖ ≤ r` (`r ≥ 0`) and a
constant weight `a ≥ 0`, `a² |z(v) - ⟨v, A v⟩| ≤ r² ‖V‖_a` for the reading `z` of
`(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)`. -/
theorem sq_mul_norm_quadraticReading_val_gaussianDensity_sub_le [DecidableEq κ]
    (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] (v : κ → ℂ) {r a : ℝ} (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hv : ∀ i, ‖v i‖ ≤ r) {D₀ : Matrix κ κ ℂ} (hD₀ : D₀.det ≠ 0)
    (A : Matrix κ κ ℂ) (c : ℂ) (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    a ^ 2 * ‖quadraticReading v (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) -
        star v ⬝ᵥ (A *ᵥ v)‖ ≤
      r ^ 2 * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ a)
        (WeightedEven.val _ w V) := by
  rw [quadraticReading_val_gaussianDensity w v hD₀ A c V, sub_sub_cancel_left, norm_neg]
  have h := sq_mul_norm_bilinearCoeff_le (star v) v hr hr ha
    (fun i ↦ by rw [Pi.star_apply, norm_star]; exact hv i) hv (WeightedEven.val _ w V)
  calc a ^ 2 * ‖bilinearCoeff (star v) v (WeightedEven.val _ w V)‖
      ≤ r * r * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ a)
        (WeightedEven.val _ w V) := h
    _ = r ^ 2 * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ a)
        (WeightedEven.val _ w V) := by ring

end Bound

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction

section ConstantMode

variable {s : Type*} [DecidableEq s] [Fintype s]

omit [DecidableEq s] [Fintype s] in
/-- **The normalized constant mode has entries of modulus at most `N^{-3/2}`**
(QED3_supplement.tex l.4455, `|Ψ_u(y)| = ℓ_⋆^{-3/2}` for a unit spinor `u`): for `‖u σ‖ ≤ 1`. -/
theorem norm_rpow_smul_towerConstantMode_apply_le (N : ℕ) (θ : Fin 3 → ℝ) (u : s → ℂ)
    (hu : ∀ σ, ‖u σ‖ ≤ 1) (e : (Fin 3 → ZMod N) × s) :
    ‖((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N θ u) e‖ ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hN : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  simp only [Pi.smul_apply, norm_smul, towerConstantMode, norm_mul, Circle.norm_coe, one_mul,
    Real.norm_of_nonneg hN]
  exact mul_le_of_le_one_right hN (hu e.2)

/-- **The reading at the normalized constant mode differs from the Gaussian form by at most
`a⁻² N⁻³ ‖V‖_a`** (QED3_supplement.tex l.4601 and l.4609, the factor `ℓ_⋆^{-3}` from
`|Ψ_u(y)| = ℓ_⋆^{-3/2}`): for `det D₀ ≠ 0`, `‖u σ‖ ≤ 1` and a constant weight `a ≥ 0`. -/
theorem sq_mul_norm_quadraticReading_val_gaussianDensity_towerConstantMode_sub_le (N : ℕ)
    [NeZero N] [LinearOrder ((Fin 3 → ZMod N) × s)] (w : ((Fin 3 → ZMod N) × s) ×ₗ Fin 2 → ℝ)
    [Fact (∀ q, 0 < w q)] (θ : Fin 3 → ℝ) (u : s → ℂ) (hu : ∀ σ, ‖u σ‖ ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) {D₀ : Matrix ((Fin 3 → ZMod N) × s) ((Fin 3 → ZMod N) × s) ℂ}
    (hD₀ : D₀.det ≠ 0) (A : Matrix ((Fin 3 → ZMod N) × s) ((Fin 3 → ZMod N) × s) ℂ) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × s) ×ₗ Fin 2)) w) :
    a ^ 2 * ‖quadraticReading ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N θ u)
        (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) -
        star ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N θ u) ⬝ᵥ
          (A *ᵥ ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N θ u))‖ ≤
      ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 *
        weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × s) ×ₗ Fin 2)) (fun _ ↦ a)
          (WeightedEven.val _ w V) :=
  sq_mul_norm_quadraticReading_val_gaussianDensity_sub_le w _
    (Real.rpow_nonneg (Nat.cast_nonneg N) _) ha
    (norm_rpow_smul_towerConstantMode_apply_le N θ u hu) hD₀ A c V

end ConstantMode

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.sq_mul_norm_bilinearCoeff_le_of_le_weight' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.sq_mul_norm_bilinearCoeff_le_of_le_weight

/-- info:
'AbelianGauge.Extraction.sq_mul_norm_bilinearCoeff_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.sq_mul_norm_bilinearCoeff_le

/-- info:
'AbelianGauge.Extraction.sq_mul_norm_quadraticReading_val_gaussianDensity_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.sq_mul_norm_quadraticReading_val_gaussianDensity_sub_le

/-- info:
'AbelianGauge.norm_rpow_smul_towerConstantMode_apply_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_rpow_smul_towerConstantMode_apply_le

/-- info:
'AbelianGauge.sq_mul_norm_quadraticReading_val_gaussianDensity_towerConstantMode_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.sq_mul_norm_quadraticReading_val_gaussianDensity_towerConstantMode_sub_le
