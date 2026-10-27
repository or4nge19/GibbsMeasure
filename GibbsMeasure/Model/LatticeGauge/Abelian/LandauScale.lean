/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScaleDiff
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockMeanPropagator
public import GibbsMeasure.Model.LatticeGauge.LandauFormula
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# The pieces of the Landau projection of block means, uniformly in the lattice spacing

On the fine torus `(ℤ/L^k N)^ι` (`d = #ι`) with blocks of side `ℓ = L^k` (`L` odd, `L ≥ 3`), the
block mean `Q′` (`torusSiteAverage`) and the Green function
`G′ = (∇ᵀ∇ + a ℓ^{d-2} Q′ᵀ Q′)⁻¹` (`meanForm (L^k) N ι (meanWeight ι a (L^k))`, lattice units),
the Landau projection of T. Bałaban, CMP 99 (1985), 389, (3.25) at `U = 1`,
`R = 1 - G′ Q′ᵀ (Q′ G′² Q′ᵀ)⁻¹ Q′ G′` (`Matrix.landauProjectionOf_eq_one_sub`), is built from
three pieces. Their entries obey, with constants depending on `d`, `L` and `a` only (not on `k`
or `N`):

* `exists_abs_inv_meanForm_mul_transpose_apply_le`:
  `|(G′ Q′ᵀ)(x, z)| ≤ B ℓ^{2-d} e^{-δ d(⌊x⌋, z)}` (the first bound of (3.42) for the block
  indicator `Q′ᵀ e_z = ℓ^{-d} 1_{B(z)}`);
* `exists_abs_gradient_mul_inv_meanForm_mul_transpose_apply_le`:
  `|(∇ G′ Q′ᵀ)(b, z)| ≤ B ℓ^{1-d} e^{-δ d(⌊b⌋, z)}` (the second bound of (3.42));
* `mul_dotProduct_le_dotProduct_siteAverage_inv_meanForm_sq`: the lower bound
  `γ₄ ℓ^{4-d} ‖ψ‖² ≤ ⟨ψ, Q′ G′² Q′ᵀ ψ⟩` of the coarse operator (CMP 95 (1.42)–(1.45),
  `blockMeanPropagatorConst_mul_le`);
* `exists_abs_siteAverage_inv_meanForm_sq_apply_le`: its entries,
  `|(Q′ G′² Q′ᵀ)(z, z')| ≤ B ℓ^{4-d} e^{-δ d(z, z')}`, from the first bound and the sum of two
  exponentials over the fibres of the blocking (`sum_comp_torusBlockIndex`,
  `sum_exp_neg_mul_torusDist_add_le`);
* `exists_abs_inv_siteAverage_inv_meanForm_sq_apply_le`: **the decay of its inverse**,
  `|(Q′ G′² Q′ᵀ)⁻¹(z, z')| ≤ B ℓ^{d-4} e^{-δ d(z, z')}` (CMP 99 (3.48) at `U = 1`, one layer), by
  the Combes–Thomas estimate for matrices with decaying entries
  (`Matrix.norm_star_dotProduct_inv_mulVec_le_of_decay`).
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

section Entries

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The column of `Q′ᵀ` at `z` is `ℓ^{-d}` times the indicator of the block `z`. -/
theorem toMatrix'_torusSiteAverage_transpose_apply {n N : ℕ} [NeZero n] [NeZero N]
    (y : ι → ZMod (n * N)) (z : ι → ZMod N) :
    (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ y z =
      if torusBlockIndex n N y = z then ((n : ℝ) ^ Fintype.card ι)⁻¹ else 0 := by
  rw [transpose_apply, toMatrix'_torusSiteAverage_apply]

variable (ι) in
/-- **The block indicators under `G′`** (the first bound of (3.42) at `U = 1`, one layer):
`|(G′ Q′ᵀ)(x, z)| ≤ B ℓ^{2-d} e^{-δ d(⌊x⌋, z)}`, `ℓ = L^k`, uniformly in `k` and `N`. -/
theorem exists_abs_inv_meanForm_mul_transpose_apply_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (x : ι → ZMod (L ^ k * N))
      (z : ι → ZMod N),
      |((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ) x z| ≤
        B * ((L : ℝ) ^ k) ^ 2 / ((L : ℝ) ^ k) ^ Fintype.card ι *
          Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z)) := by
  obtain ⟨B, δ, hB, hδ, h⟩ := exists_abs_inv_meanForm_mulVec_le_of_block ι hL hLo ha
  refine ⟨B, δ, hB, hδ, fun k N _ x z ↦ ?_⟩
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  set f : (ι → ZMod (L ^ k * N)) → ℝ := fun y ↦
    (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ y z
  have hGf : (G * (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ) x z =
      (G *ᵥ f) x := by
    simp only [mul_apply, mulVec, dotProduct, f]
  have hfy : ∀ y, f y = if torusBlockIndex (L ^ k) N y = z then
      (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ else 0 := fun y ↦
    toMatrix'_torusSiteAverage_transpose_apply y z
  have hsupp : ∀ y, f y ≠ 0 → torusBlockIndex (L ^ k) N y = z := fun y hy ↦ by
    by_contra hne
    rw [hfy, ite_eq_right_iff.2 fun h ↦ absurd h hne] at hy
    exact hy rfl
  have hm : ∀ y, |f y| ≤ (((L : ℝ) ^ k) ^ Fintype.card ι)⁻¹ := fun y ↦ by
    rw [hfy, Nat.cast_pow]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · simp only [abs_zero]
      positivity
  rw [hGf]
  refine (h k N x z f _ hsupp hm).trans (le_of_eq ?_)
  ring

variable (ι) in
/-- **The block indicators under `∇ G′`** (the second bound of (3.42) at `U = 1`, one layer):
`|(∇ G′ Q′ᵀ)(b, z)| ≤ B ℓ^{1-d} e^{-δ d(⌊b⌋, z)}`, `ℓ = L^k`, uniformly in `k` and `N`. -/
theorem exists_abs_gradient_mul_inv_meanForm_mul_transpose_apply_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N]
      (b : LatticeLink (ι → ZMod (L ^ k * N)) ι) (z : ι → ZMod N),
      |(LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι) (Pi.single · 1)) *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ) b z| ≤
        B * (L : ℝ) ^ k / ((L : ℝ) ^ k) ^ Fintype.card ι *
          Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N b.site) z)) := by
  obtain ⟨B, δ, hB, hδ, h⟩ := exists_abs_inv_meanForm_mulVec_sub_le_of_block ι hL hLo ha
  refine ⟨B, δ, hB, hδ, fun k N _ b z ↦ ?_⟩
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  set f : (ι → ZMod (L ^ k * N)) → ℝ := fun y ↦
    (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ y z
  have hGf : (LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι)
        (Pi.single · 1)) * G * (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ) b z =
      (G *ᵥ f) (b.site + Pi.single b.dir 1) - (G *ᵥ f) b.site := by
    have h1 : (LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι)
          (Pi.single · 1)) * G * (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ)
          b z =
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι)
          (Pi.single · 1)) *ᵥ (G *ᵥ f)) b := by
      rw [Matrix.mul_assoc]
      simp only [mul_apply, mulVec, dotProduct, f]
    rw [h1, LinearMap.toMatrix'_mulVec, gradient_apply]
    rfl
  have hfy : ∀ y, f y = if torusBlockIndex (L ^ k) N y = z then
      (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ else 0 := fun y ↦
    toMatrix'_torusSiteAverage_transpose_apply y z
  have hsupp : ∀ y, f y ≠ 0 → torusBlockIndex (L ^ k) N y = z := fun y hy ↦ by
    by_contra hne
    rw [hfy, ite_eq_right_iff.2 fun h ↦ absurd h hne] at hy
    exact hy rfl
  have hm : ∀ y, |f y| ≤ (((L : ℝ) ^ k) ^ Fintype.card ι)⁻¹ := fun y ↦ by
    rw [hfy, Nat.cast_pow]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · simp only [abs_zero]
      positivity
  rw [hGf]
  refine (h k N b.site b.dir z f _ hsupp hm).trans (le_of_eq ?_)
  ring

end Entries

/-! ### The coarse operator `Q′ G′² Q′ᵀ` -/

section Coarse

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The coarse operator is bounded below** (CMP 95 (1.42)–(1.45)):
`γ₄ ℓ^{4-d} ‖ψ‖² ≤ ⟨ψ, Q′ G′² Q′ᵀ ψ⟩`, `G′ = (meanForm ℓ N ι (meanWeight ι a ℓ))⁻¹`. -/
theorem mul_dotProduct_le_dotProduct_siteAverage_inv_meanForm_sq {ℓ N : ℕ} [NeZero ℓ]
    [NeZero N] {a : ℝ} (ha : 0 < a) (ψ : (ι → ZMod N) → ℝ) :
    blockMeanPropagatorConst ι a * (ℓ : ℝ) ^ 4 / (ℓ : ℝ) ^ Fintype.card ι * (ψ ⬝ᵥ ψ) ≤
      ψ ⬝ᵥ ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N) *
        (meanForm ℓ N ι (meanWeight ι a ℓ))⁻¹ * (meanForm ℓ N ι (meanWeight ι a ℓ))⁻¹ *
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ) *ᵥ ψ) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have h := blockMeanPropagatorConst_mul_le (ℓ := ℓ) (N := N) (ι := ι) ha ψ
  have hdet : IsUnit (meanForm ℓ N ι (meanWeight ι a ℓ)).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_meanForm (n := ℓ) (N := N) (ι := ι) ha).isUnit
  have hinv : (blockMeanForm ℓ N ι a)⁻¹ =
      ((ℓ : ℝ) ^ 2)⁻¹ • (meanForm ℓ N ι (meanWeight ι a ℓ))⁻¹ := by
    rw [blockMeanForm_eq_smul_meanForm]
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
      nonsing_inv_mul _ hdet]
  rw [hinv] at h
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_mulVec, dotProduct_smul,
    smul_eq_mul] at h
  set X := ψ ⬝ᵥ ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N) *
    (meanForm ℓ N ι (meanWeight ι a ℓ))⁻¹ * (meanForm ℓ N ι (meanWeight ι a ℓ))⁻¹ *
      (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ) *ᵥ ψ)
  have hpow : (0 : ℝ) < (ℓ : ℝ) ^ Fintype.card ι := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpow]
  have h4 : (ℓ : ℝ) ^ 4 * (((ℓ : ℝ) ^ 2)⁻¹ * ((ℓ : ℝ) ^ 2)⁻¹) = 1 := by
    field_simp
  have h5 : (0 : ℝ) ≤ (ℓ : ℝ) ^ 4 := by positivity
  calc blockMeanPropagatorConst ι a * (ℓ : ℝ) ^ 4 * (ψ ⬝ᵥ ψ)
      = (ℓ : ℝ) ^ 4 * (blockMeanPropagatorConst ι a * (ψ ⬝ᵥ ψ)) := by ring
    _ ≤ (ℓ : ℝ) ^ 4 * ((ℓ : ℝ) ^ Fintype.card ι * (((ℓ : ℝ) ^ 2)⁻¹ * ((ℓ : ℝ) ^ 2)⁻¹ * X)) :=
        mul_le_mul_of_nonneg_left h h5
    _ = X * (ℓ : ℝ) ^ Fintype.card ι := by
        rw [show (ℓ : ℝ) ^ 4 * ((ℓ : ℝ) ^ Fintype.card ι * (((ℓ : ℝ) ^ 2)⁻¹ *
            ((ℓ : ℝ) ^ 2)⁻¹ * X)) = ((ℓ : ℝ) ^ 4 * (((ℓ : ℝ) ^ 2)⁻¹ * ((ℓ : ℝ) ^ 2)⁻¹)) *
            (X * (ℓ : ℝ) ^ Fintype.card ι) by ring, h4, one_mul]

/-- **The fibres of the blocking have `ℓ^d` sites**: `∑_x F(⌊x⌋) = ℓ^d ∑_z F(z)`. -/
theorem sum_comp_torusBlockIndex {n N : ℕ} [NeZero n] [NeZero N] (F : (ι → ZMod N) → ℝ) :
    ∑ x : ι → ZMod (n * N), F (torusBlockIndex n N x) =
      (n : ℝ) ^ Fintype.card ι * ∑ z, F z := by
  have hn : (n : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne n))
  have hrow : ∀ z : ι → ZMod N, ∑ x : ι → ZMod (n * N),
      (if torusBlockIndex n N x = z then ((n : ℝ) ^ Fintype.card ι)⁻¹ else 0) = 1 := fun z ↦ by
    have h := congrFun (LinearMap.toMatrix'_mulVec (torusSiteAverage (ι := ι) n N)
      (fun _ ↦ (1 : ℝ))) z
    simp only [mulVec, dotProduct, mul_one, toMatrix'_torusSiteAverage_apply] at h
    rw [h, torusSiteAverage_apply]
    simpa using sum_blockOffsets_inv_pow (ι := ι) (L := n) (1 : ℝ)
  have hcount : ∀ z : ι → ZMod N, ∑ x : ι → ZMod (n * N),
      (if torusBlockIndex n N x = z then (1 : ℝ) else 0) = (n : ℝ) ^ Fintype.card ι := fun z ↦ by
    have h := hrow z
    have : ∑ x : ι → ZMod (n * N),
        (if torusBlockIndex n N x = z then ((n : ℝ) ^ Fintype.card ι)⁻¹ else 0) =
        ((n : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → ZMod (n * N),
          (if torusBlockIndex n N x = z then (1 : ℝ) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [this] at h
    field_simp at h
    linarith
  calc ∑ x : ι → ZMod (n * N), F (torusBlockIndex n N x)
      = ∑ x : ι → ZMod (n * N), ∑ z, (if torusBlockIndex n N x = z then F z else 0) :=
        sum_congr rfl fun x _ ↦ by rw [sum_ite_eq]; simp
    _ = ∑ z, F z * ∑ x : ι → ZMod (n * N),
          (if torusBlockIndex n N x = z then (1 : ℝ) else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
    _ = _ := by
        simp only [hcount, mul_sum]
        exact sum_congr rfl fun z _ ↦ mul_comm _ _

/-- **Two exponentials along a path**:
`∑_w e^{-δ (d(w, z) + d(w, z'))} ≤ T(δ/2) e^{-(δ/2) d(z, z')}`, `T(δ) = (2 / (1 - e^{-δ}))^d`. -/
theorem sum_exp_neg_mul_torusDist_add_le {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ)
    (z z' : ι → ZMod N) :
    ∑ w, Real.exp (-(δ * (torusDist w z + torusDist w z'))) ≤
      (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι *
        Real.exp (-(δ / 2 * torusDist z z')) := by
  have hterm : ∀ w : ι → ZMod N, Real.exp (-(δ * (torusDist w z + torusDist w z'))) ≤
      Real.exp (-(δ / 2 * torusDist z z')) * Real.exp (-(δ / 2 * torusDist z w)) := fun w ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := torusDist_triangle z w z'
    rw [torusDist_comm z w] at h1 ⊢
    have h2 : 0 ≤ torusDist w z' := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    nlinarith
  calc ∑ w, Real.exp (-(δ * (torusDist w z + torusDist w z')))
      ≤ ∑ w, Real.exp (-(δ / 2 * torusDist z z')) * Real.exp (-(δ / 2 * torusDist z w)) :=
        sum_le_sum fun w _ ↦ hterm w
    _ = Real.exp (-(δ / 2 * torusDist z z')) * ∑ w, Real.exp (-(δ / 2 * torusDist z w)) :=
        (mul_sum _ _ _).symm
    _ ≤ Real.exp (-(δ / 2 * torusDist z z')) * (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_le z (half_pos hδ))
          (Real.exp_pos _).le
    _ = _ := mul_comm _ _

variable (ι) in
/-- **The entries of the coarse operator** `K = Q′ G′² Q′ᵀ`:
`|K(z, z')| ≤ B ℓ^{4-d} e^{-δ d(z, z')}`, uniformly in `k` and `N`. -/
theorem exists_abs_siteAverage_inv_meanForm_sq_apply_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (z z' : ι → ZMod N),
      |(LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N) *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ) z z'| ≤
        B * ((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι *
          Real.exp (-(δ * torusDist z z')) := by
  obtain ⟨B₁, δ₁, hB₁, hδ₁, h₁⟩ := exists_abs_inv_meanForm_mul_transpose_apply_le ι hL hLo ha
  set T := (2 / (1 - Real.exp (-(δ₁ / 2)))) ^ Fintype.card ι
  have hT : 0 ≤ T := by
    have : 0 < 1 - Real.exp (-(δ₁ / 2)) := by
      have := Real.exp_lt_one_iff.2 (by linarith : -(δ₁ / 2) < 0)
      linarith
    positivity
  refine ⟨B₁ ^ 2 * T, δ₁ / 2, by positivity, half_pos hδ₁, fun k N _ z z' ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  set Q := LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)
  have hG : ∀ x y, G x y = G y x := fun x y ↦ inv_meanForm_apply_comm ha x y
  have hQG : ∀ w x, (Q * G) w x = (G * Qᵀ) x w := fun w x ↦ by
    simp only [mul_apply, transpose_apply]
    exact sum_congr rfl fun y _ ↦ by rw [hG y x, mul_comm]
  have hK : (Q * G * G * Qᵀ) z z' = ∑ x, (G * Qᵀ) x z * (G * Qᵀ) x z' := by
    rw [Matrix.mul_assoc (Q * G), mul_apply]
    exact sum_congr rfl fun x _ ↦ by rw [hQG]
  set c := B₁ * ℓ ^ 2 / ℓ ^ Fintype.card ι
  have hc : 0 ≤ c := by positivity
  rw [hK]
  calc |∑ x, (G * Qᵀ) x z * (G * Qᵀ) x z'|
      ≤ ∑ x, |(G * Qᵀ) x z| * |(G * Qᵀ) x z'| := by
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact sum_congr rfl fun x _ ↦ abs_mul _ _
    _ ≤ ∑ x : ι → ZMod (L ^ k * N), c ^ 2 *
          Real.exp (-(δ₁ * (torusDist (torusBlockIndex (L ^ k) N x) z +
            torusDist (torusBlockIndex (L ^ k) N x) z'))) := by
        refine sum_le_sum fun x _ ↦ ?_
        calc |(G * Qᵀ) x z| * |(G * Qᵀ) x z'|
            ≤ (c * Real.exp (-(δ₁ * torusDist (torusBlockIndex (L ^ k) N x) z))) *
              (c * Real.exp (-(δ₁ * torusDist (torusBlockIndex (L ^ k) N x) z'))) :=
              mul_le_mul (h₁ k N x z) (h₁ k N x z') (abs_nonneg _) (by positivity)
          _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add, ← sq]; ring_nf
    _ = c ^ 2 * (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι * ∑ w,
          Real.exp (-(δ₁ * (torusDist w z + torusDist w z')))) := by
        rw [← mul_sum, sum_comp_torusBlockIndex
          (fun w ↦ Real.exp (-(δ₁ * (torusDist w z + torusDist w z'))))]
    _ ≤ c ^ 2 * (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι *
          (T * Real.exp (-(δ₁ / 2 * torusDist z z')))) := by
        gcongr
        exact sum_exp_neg_mul_torusDist_add_le hδ₁ z z'
    _ = _ := by
        simp only [c, Nat.cast_pow, ℓ]
        field_simp

/-- The exponential sums of the torus are positive. -/
theorem torusExpSum_pos (d : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < torusExpSum d δ := by
  unfold torusExpSum
  have : 0 < 1 - Real.exp (-δ) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -δ < 0)
    linarith
  positivity

variable (ι) in
/-- **The inverse of the coarse operator decays** (CMP 99 (1985), 389, (3.48) at `U = 1`, one
layer): `|(Q′ G′² Q′ᵀ)⁻¹(z, z')| ≤ B ℓ^{d-4} e^{-δ d(z, z')}`, uniformly in `k` and `N`, from the
lower bound `γ₄ ℓ^{4-d}` and the entries `B ℓ^{4-d} e^{-δ d}` by the Combes–Thomas estimate for
matrices with decaying entries. -/
theorem exists_abs_inv_siteAverage_inv_meanForm_sq_apply_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (z z' : ι → ZMod N),
      |(LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N) *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ)⁻¹ z z'| ≤
        B * ((L : ℝ) ^ k) ^ Fintype.card ι / ((L : ℝ) ^ k) ^ 4 *
          Real.exp (-(δ * torusDist z z')) := by
  classical
  obtain ⟨BK, δK, hBK, hδK, hK⟩ := exists_abs_siteAverage_inv_meanForm_sq_apply_le ι hL hLo ha
  set γ₄ := blockMeanPropagatorConst ι a
  have hγ₄ : 0 < γ₄ := blockMeanPropagatorConst_pos ι ha
  set S₀ := (2 / (1 - Real.exp (-(δK / 2)))) ^ Fintype.card ι
  have hS₀ : 0 < S₀ := torusExpSum_pos (Fintype.card ι) (half_pos hδK)
  set η := δK / 4
  have hη : 0 < η := by positivity
  set t := min 1 (γ₄ / (2 * (BK * S₀ + γ₄)))
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  set ε' := η * t
  have hε' : 0 < ε' := mul_pos hη ht0
  have hε'η : ε' ≤ η := mul_le_of_le_one_right hη.le ht1
  have hs : (ε' / η) ^ 2 * BK * 1 * S₀ / γ₄ ≤ 1 / 2 := by
    have h1 : ε' / η = t := by simp only [ε']; field_simp
    rw [h1]
    have h2 : t ^ 2 ≤ t := by nlinarith
    have h3 : t ≤ γ₄ / (2 * (BK * S₀ + γ₄)) := min_le_right _ _
    have h4 : 0 ≤ BK * S₀ := by positivity
    calc t ^ 2 * BK * 1 * S₀ / γ₄ ≤ t * (BK * S₀) / γ₄ := by
          rw [div_le_div_iff_of_pos_right hγ₄]; nlinarith
      _ ≤ γ₄ / (2 * (BK * S₀ + γ₄)) * (BK * S₀) / γ₄ := by gcongr
      _ = BK * S₀ / (2 * (BK * S₀ + γ₄)) := by field_simp
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  refine ⟨2 / γ₄, ε', by positivity, hε', fun k N _ z z' ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  set Q := LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)
  set K := Q * G * G * Qᵀ
  have hGs : Gᵀ = G := PosDef.isSymm_inv (posDef_meanForm (n := L ^ k) (N := N) (ι := ι) ha)
  have hH : K.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [K, transpose_mul, transpose_transpose, hGs, Matrix.mul_assoc]
  set c₀ := γ₄ * ℓ ^ 4 / ℓ ^ Fintype.card ι
  have hc₀ : 0 < c₀ := by positivity
  have hlow : ∀ v : (ι → ZMod N) → ℝ, ∑ x, c₀ * 1 ^ 2 * ‖v x‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (K *ᵥ v)) := fun v ↦ by
    have h := mul_dotProduct_le_dotProduct_siteAverage_inv_meanForm_sq (ℓ := L ^ k) (N := N)
      (ι := ι) ha v
    simp only [one_pow, mul_one, Real.norm_eq_abs, sq_abs, star_trivial, RCLike.re_to_real]
    rw [← mul_sum]
    have hvv : v ⬝ᵥ v = ∑ x, v x ^ 2 := by simp [dotProduct, sq]
    rw [← hvv]
    simpa [c₀, ℓ, Nat.cast_pow] using h
  have hent : ∀ x y, ‖K x y‖ ≤ (BK * ℓ ^ 4 / ℓ ^ Fintype.card ι) * 1 * 1 *
      Real.exp (-(δK * torusDist x y)) := fun x y ↦ by
    rw [Real.norm_eq_abs, mul_one, mul_one]
    exact hK k N x y
  have hdecay := Matrix.norm_star_dotProduct_inv_mulVec_le_of_decay (𝕜 := ℝ) hH (μ := fun _ ↦ 1)
    (δ := fun x y ↦ torusDist x y) (w := fun x ↦ ε' * torusDist x z')
    (C := BK * ℓ ^ 4 / ℓ ^ Fintype.card ι) (A := 1) (ε := δK) (κ := 0) (ε' := ε') (η := η)
    (S₀ := S₀) (c₀ := c₀) (fun _ ↦ one_pos) hc₀ hlow
    (fun x y ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity) hη hent
    (fun x y ↦ by simp)
    (fun x y ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos hε']
      refine mul_le_mul_of_nonneg_left ?_ hε'.le
      rw [abs_sub_le_iff]
      constructor
      · linarith [torusDist_triangle x y z']
      · linarith [torusDist_triangle y x z', torusDist_comm x y])
    (fun x ↦ by
      refine le_trans (sum_le_sum fun y _ ↦ Real.exp_le_exp.2 ?_)
        (sum_exp_neg_mul_torusDist_le x (half_pos hδK))
      have h0 : 0 ≤ torusDist x y := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have : δK / 2 ≤ δK - 0 - ε' - η := by simp only [η] at hε'η ⊢; linarith
      nlinarith)
    (by
      have : (ε' / η) ^ 2 * (BK * ℓ ^ 4 / ℓ ^ Fintype.card ι) * 1 * S₀ / c₀ =
          (ε' / η) ^ 2 * BK * 1 * S₀ / γ₄ := by
        simp only [c₀]; field_simp
      rw [this]; linarith)
    (f := Pi.single z' 1) (g := Pi.single z 1) (D₀ := ε' * torusDist z z')
    (fun x hx ↦ by
      have : x = z' := by by_contra h; exact hx (by simp [h])
      simp [this, torusDist_self])
    (fun x hx ↦ by
      have : x = z := by by_contra h; exact hx (by simp [h])
      simp [this])
  have hdot : star (Pi.single z (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ Pi.single z' 1) = K⁻¹ z z' := by
    simp [star_trivial]
  have hsums : ∀ y : ι → ZMod N, ∑ x, ‖(Pi.single y (1 : ℝ) : (ι → ZMod N) → ℝ) x‖ ^ 2 /
      (c₀ * 1 ^ 2) = 1 / c₀ := fun y ↦ by
    rw [sum_eq_single y (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp
  rw [hdot, hsums, hsums] at hdecay
  have hs' : (ε' / η) ^ 2 * (BK * ℓ ^ 4 / ℓ ^ Fintype.card ι) * 1 * S₀ / c₀ ≤ 1 / 2 := by
    have : (ε' / η) ^ 2 * (BK * ℓ ^ 4 / ℓ ^ Fintype.card ι) * 1 * S₀ / c₀ =
        (ε' / η) ^ 2 * BK * 1 * S₀ / γ₄ := by
      simp only [c₀]; field_simp
    rw [this]; exact hs
  have hinv : (1 - (ε' / η) ^ 2 * (BK * ℓ ^ 4 / ℓ ^ Fintype.card ι) * 1 * S₀ / c₀)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hsq : Real.sqrt (1 / c₀) * Real.sqrt (1 / c₀) = 1 / c₀ :=
    Real.mul_self_sqrt (by positivity)
  rw [Real.norm_eq_abs] at hdecay
  refine hdecay.trans ?_
  rw [hsq]
  calc (1 - (ε' / η) ^ 2 * (BK * ℓ ^ 4 / ℓ ^ Fintype.card ι) * 1 * S₀ / c₀)⁻¹ *
        Real.exp (-(ε' * torusDist z z')) * (1 / c₀)
      ≤ 2 * Real.exp (-(ε' * torusDist z z')) * (1 / c₀) := by gcongr
    _ = _ := by simp only [c₀]; field_simp

end Coarse

end LatticeGauge.Abelian
