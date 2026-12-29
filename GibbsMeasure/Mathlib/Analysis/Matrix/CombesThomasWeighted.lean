/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.Matrix.MulVecExtend
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomas

/-!
# The Combes–Thomas estimate with a variable lower bound

The `L²` Combes–Thomas estimates of `GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomas` assume a
uniform lower bound `γ ‖v‖² ≤ Re ⟨v, A v⟩`. Operators with several scales (a Laplacian plus
averaging terms on blocks of different sizes) are bounded below only by a weighted norm
`∑_x Γ x ‖v x‖² ≤ Re ⟨v, A v⟩`, `Γ x > 0` varying with `x`. Then the conjugation cost has to be
measured in the same weighted norm, and the inverse decays between weighted norms:

* `Matrix.abs_re_dotProduct_exp_conj_mulVec_sub_le_of_isHermitian_weighted`: for Hermitian `A`,
  if `∑_y (cosh (a x - a y) - 1) ‖A x y‖ ≤ s Γ x` for every `x`, then conjugating by `exp a`
  changes the form by at most `s ∑ Γ ‖v‖²` in absolute value (the second-order error; rs17 (25.12)
  for `Γ = m⁻²`); the lower bound
  `Matrix.re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian_weighted`.
* `Matrix.norm_star_dotProduct_inv_mulVec_le_of_weighted`: if moreover `s < 1`, `a = 0` on the
  support of `f` and `a ≥ D₀` on that of `g`, then
  `‖⟨g, A⁻¹ f⟩‖ ≤ (1 - s)⁻¹ e^{-D₀} ‖g‖_{Γ⁻¹} ‖f‖_{Γ⁻¹}`, `‖h‖_{Γ⁻¹}² = ∑ ‖h x‖² / Γ x`.
* `Matrix.norm_star_dotProduct_mulVec_inv_mulVec_le_of_weighted`: for a derivative `D` with
  `‖D v‖² ≤ Re ⟨v, A v⟩` whose commutator with the weights is at most `η` in the weighted norm,
  `‖⟨g, D A⁻¹ f⟩‖ ≤ √(2 (1 + η²)) (1 - s)⁻¹ e^{-D₀} ‖g‖ ‖f‖_{Γ⁻¹}`.
* `Matrix.norm_star_dotProduct_inv_mulVec_conjTranspose_mulVec_le_of_weighted`: for Hermitian
  `A`, `A⁻¹ Dᴴ` by adjunction.
* `Matrix.norm_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le_of_weighted`: with the
  opposite commutator also at most `η`,
  `‖⟨g, D A⁻¹ Dᴴ h⟩‖ ≤ (1 + η)² (1 - s)⁻¹ e^{-D₀} ‖g‖ ‖h‖`.

With `Γ ≡ γ` these are the estimates of the uniform case, with other constants.
-/

@[expose] public section

open Finset RCLike

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [RCLike 𝕜]

/-! ### Weighted norms -/

section Weighted

omit [DecidableEq ι] in
/-- **Weighted Cauchy–Schwarz**: `∑ ‖p‖ ‖q‖ ≤ (∑ Γ ‖p‖²)^{1/2} (∑ ‖q‖² / Γ)^{1/2}`, `Γ > 0`. -/
theorem sum_norm_mul_norm_le_sqrt_mul_sqrt {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x) (p q : ι → 𝕜) :
    ∑ x, ‖p x‖ * ‖q x‖ ≤
      Real.sqrt (∑ x, Γ x * ‖p x‖ ^ 2) * Real.sqrt (∑ x, ‖q x‖ ^ 2 / Γ x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x ↦ Real.sqrt (Γ x) * ‖p x‖)
    (fun x ↦ ‖q x‖ / Real.sqrt (Γ x))
  have e1 : ∀ x, Real.sqrt (Γ x) * ‖p x‖ * (‖q x‖ / Real.sqrt (Γ x)) = ‖p x‖ * ‖q x‖ := fun x ↦ by
    have := Real.sqrt_pos.2 (hΓ x)
    field_simp
  have e2 : ∀ x, (Real.sqrt (Γ x) * ‖p x‖) ^ 2 = Γ x * ‖p x‖ ^ 2 := fun x ↦ by
    rw [mul_pow, Real.sq_sqrt (hΓ x).le]
  have e3 : ∀ x, (‖q x‖ / Real.sqrt (Γ x)) ^ 2 = ‖q x‖ ^ 2 / Γ x := fun x ↦ by
    rw [div_pow, Real.sq_sqrt (hΓ x).le]
  simp only [e1, e2, e3] at h
  have h0 : 0 ≤ ∑ x, ‖p x‖ * ‖q x‖ := sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.sqrt_mul (sum_nonneg fun x _ ↦ by have := hΓ x; positivity)]
  exact Real.le_sqrt_of_sq_le h

omit [DecidableEq ι] in
theorem norm_star_dotProduct_le_sum (u v : ι → 𝕜) : ‖star u ⬝ᵥ v‖ ≤ ∑ x, ‖u x‖ * ‖v x‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ ↦ ?_))
  rw [Pi.star_apply, norm_mul, norm_star]

end Weighted

/-! ### The conjugation cost -/

section Cost

omit [DecidableEq κ] in
/-- **Conjugating a Hermitian matrix costs at second order, in a weighted norm, on both sides.**
If `A` is Hermitian and `∑_y (cosh (a x - a y) - 1) ‖A x y‖ ≤ s Γ x` for every `x`, then
`|Re ⟨v, exp a · A · exp (-a) v⟩ - Re ⟨v, A v⟩| ≤ s ∑ Γ ‖v‖²`: the Hermitian part of the
conjugate is `cosh (a x - a y) A x y`. With `Γ = m⁻²`, `m` the scale, this is the form of rs17
(25.12). -/
theorem abs_re_dotProduct_exp_conj_mulVec_sub_le_of_isHermitian_weighted
    {A : Matrix ι ι 𝕜} (hH : A.IsHermitian) {Γ : ι → ℝ} {s : ℝ} {a : ι → ℝ}
    (hs : ∀ x, ∑ y, (Real.cosh (a x - a y) - 1) * ‖A x y‖ ≤ s * Γ x) (v : ι → 𝕜) :
    |re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)) - re (star v ⬝ᵥ (A *ᵥ v))| ≤
      s * ∑ x, Γ x * ‖v x‖ ^ 2 := by
  set M := diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A * diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))
  set D : Matrix ι ι 𝕜 := of fun x y ↦ ((Real.cosh (a x - a y) - 1 : ℝ) : 𝕜) * A x y
  have hMH : M + Mᴴ = (2 : 𝕜) • (A + D) := by
    ext x y
    have key : Real.exp (a x) * Real.exp (-a y) + Real.exp (a y) * Real.exp (-a x) =
        2 * (1 + (Real.cosh (a x - a y) - 1)) := by
      rw [Real.cosh_eq, neg_sub, ← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg,
        ← sub_eq_add_neg]
      ring
    have hk := congrArg (fun r : ℝ ↦ (r : 𝕜) * A x y) key
    simp only [M, D, Matrix.add_apply, conjTranspose_apply, mul_diagonal, diagonal_mul,
      Matrix.smul_apply, of_apply, smul_eq_mul, star_mul', RCLike.star_def, conj_ofReal]
    rw [← RCLike.star_def, hH.apply x y]
    push_cast at hk ⊢
    linear_combination hk
  have hre : re (star v ⬝ᵥ (M *ᵥ v)) = re (star v ⬝ᵥ (A *ᵥ v)) + re (star v ⬝ᵥ (D *ᵥ v)) := by
    have hstar : star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
      rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
    have h2 : 2 * re (star v ⬝ᵥ (M *ᵥ v)) = re (star v ⬝ᵥ ((M + Mᴴ) *ᵥ v)) := by
      rw [add_mulVec, dotProduct_add, map_add, hstar, RCLike.star_def, conj_re]
      ring
    rw [hMH, smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
      show (2 : 𝕜) = ((2 : ℝ) : 𝕜) by norm_cast, re_ofReal_mul, map_add] at h2
    linarith
  have hw : ∀ x y, 0 ≤ Real.cosh (a x - a y) - 1 := fun x y ↦ by
    linarith [Real.one_le_cosh (a x - a y)]
  have hD : ∀ x y, ‖D x y‖ = (Real.cosh (a x - a y) - 1) * ‖A x y‖ := fun x y ↦ by
    simp only [D, of_apply, norm_mul, norm_ofReal, abs_of_nonneg (hw x y)]
  have hDsymm : ∀ x y, ‖D x y‖ = ‖D y x‖ := fun x y ↦ by
    rw [hD, hD, ← hH.apply y x, norm_star, ← Real.cosh_neg, neg_sub]
  -- `|⟨v, D v⟩| ≤ ∑_{x,y} ‖D x y‖ (‖v x‖² + ‖v y‖²) / 2 ≤ s ∑ Γ ‖v‖²`
  have hrow : ∀ x, ∑ y, ‖D x y‖ ≤ s * Γ x := fun x ↦
    (sum_congr rfl fun y _ ↦ hD x y).le.trans (hs x)
  have hcol : ∀ y, ∑ x, ‖D x y‖ ≤ s * Γ y := fun y ↦
    (sum_congr rfl fun x _ ↦ hDsymm x y).le.trans (hrow y)
  have h1 : ∑ x, ∑ y, ‖D x y‖ * ‖v x‖ ^ 2 ≤ s * ∑ x, Γ x * ‖v x‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← sum_mul]
    calc (∑ y, ‖D x y‖) * ‖v x‖ ^ 2 ≤ (s * Γ x) * ‖v x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow x) (by positivity)
      _ = s * (Γ x * ‖v x‖ ^ 2) := by ring
  have h2 : ∑ x, ∑ y, ‖D x y‖ * ‖v y‖ ^ 2 ≤ s * ∑ x, Γ x * ‖v x‖ ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    rw [← sum_mul]
    calc (∑ x, ‖D x y‖) * ‖v y‖ ^ 2 ≤ (s * Γ y) * ‖v y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hcol y) (by positivity)
      _ = s * (Γ y * ‖v y‖ ^ 2) := by ring
  have hbound : ‖star v ⬝ᵥ (D *ᵥ v)‖ ≤ s * ∑ x, Γ x * ‖v x‖ ^ 2 := by
    calc ‖star v ⬝ᵥ (D *ᵥ v)‖ ≤ ∑ x, ‖v x‖ * ∑ y, ‖D x y‖ * ‖v y‖ := by
          refine (norm_star_dotProduct_le_sum v _).trans (sum_le_sum fun x _ ↦ ?_)
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [mulVec, dotProduct]
          refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun y _ ↦ ?_))
          rw [norm_mul]
      _ ≤ ∑ x, ∑ y, (‖D x y‖ * ‖v x‖ ^ 2 + ‖D x y‖ * ‖v y‖ ^ 2) / 2 := by
          refine sum_le_sum fun x _ ↦ ?_
          rw [mul_sum]
          refine sum_le_sum fun y _ ↦ ?_
          have hDn := norm_nonneg (D x y)
          nlinarith [mul_nonneg hDn (sq_nonneg (‖v x‖ - ‖v y‖))]
      _ = (∑ x, ∑ y, ‖D x y‖ * ‖v x‖ ^ 2 + ∑ x, ∑ y, ‖D x y‖ * ‖v y‖ ^ 2) / 2 := by
          simp only [← sum_div, sum_add_distrib]
      _ ≤ (s * ∑ x, Γ x * ‖v x‖ ^ 2 + s * ∑ x, Γ x * ‖v x‖ ^ 2) / 2 := by
          gcongr
      _ = s * ∑ x, Γ x * ‖v x‖ ^ 2 := by ring
  rw [hre, add_sub_cancel_left]
  exact (abs_re_le_norm _).trans hbound

omit [DecidableEq κ] in
/-- **Conjugating a Hermitian matrix costs at second order, in a weighted norm.** If `A` is
Hermitian and `∑_y (cosh (a x - a y) - 1) ‖A x y‖ ≤ s Γ x` for every `x`, then
`Re ⟨v, A v⟩ - s ∑ Γ ‖v‖² ≤ Re ⟨v, exp a · A · exp (-a) v⟩`
(`Matrix.abs_re_dotProduct_exp_conj_mulVec_sub_le_of_isHermitian_weighted`). -/
theorem re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian_weighted
    {A : Matrix ι ι 𝕜} (hH : A.IsHermitian) {Γ : ι → ℝ} {s : ℝ} {a : ι → ℝ}
    (hs : ∀ x, ∑ y, (Real.cosh (a x - a y) - 1) * ‖A x y‖ ≤ s * Γ x) (v : ι → 𝕜) :
    re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)) := by
  have h := neg_le_of_abs_le (abs_re_dotProduct_exp_conj_mulVec_sub_le_of_isHermitian_weighted
    hH hs v)
  linarith

end Cost

/-! ### Decay of the inverse between weighted norms -/

section Decay

omit [DecidableEq κ] in
/-- A matrix bounded below by a positive weighted norm is invertible. -/
theorem isUnit_of_sum_mul_norm_sq_le {A : Matrix ι ι 𝕜} {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x)
    (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v))) : IsUnit A := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : A *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have h := hA (v - w)
  rw [h0, dotProduct_zero, map_zero] at h
  have hz : ∀ x, Γ x * ‖(v - w) x‖ ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun x _ ↦ by have := hΓ x; positivity).1
      (le_antisymm h (sum_nonneg fun x _ ↦ by have := hΓ x; positivity)) |> fun h x ↦ h x
      (mem_univ x)
  funext x
  have := hz x
  rw [mul_eq_zero] at this
  rcases this with h1 | h1
  · exact absurd h1 (hΓ x).ne'
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    rw [norm_eq_zero, Pi.sub_apply, sub_eq_zero] at this
    exact this

omit [DecidableEq ι] [DecidableEq κ] in
/-- The weight `exp (-a)` at least `D₀` on the support of `g` damps its weighted norm. -/
theorem sum_norm_exp_neg_sq_div_le {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x) {a : ι → ℝ} {D₀ : ℝ}
    {g : ι → 𝕜} (hg : ∀ z, g z ≠ 0 → D₀ ≤ a z) :
    ∑ z, ‖(Real.exp (-a z) : 𝕜) * g z‖ ^ 2 / Γ z ≤
      Real.exp (-D₀) ^ 2 * ∑ z, ‖g z‖ ^ 2 / Γ z := by
  rw [mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  have hΓz := hΓ z
  rw [norm_mul, norm_ofReal, abs_of_pos (Real.exp_pos _), mul_pow, mul_div_assoc]
  by_cases hz : g z = 0
  · simp [hz]
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2)
      (by positivity)
    exact Real.exp_le_exp.2 (neg_le_neg (hg z hz))

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The weighted energy estimate.** If `∑ Γ ‖v‖² ≤ Re ⟨v, A v⟩`, the conjugate
`M = exp a · A · exp (-a)` costs at most `s ∑ Γ ‖v‖²` with `s < 1`, and `M u' = f`, then
`(∑ Γ ‖u'‖²)^{1/2} ≤ (1 - s)⁻¹ (∑ ‖f‖² / Γ)^{1/2}`. -/
theorem sqrt_sum_mul_norm_sq_le_of_weighted {A : Matrix ι ι 𝕜} {Γ : ι → ℝ}
    (hΓ : ∀ x, 0 < Γ x) (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    {s : ℝ} (hs : s < 1) {M : Matrix ι ι 𝕜}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ (M *ᵥ v))) {u' f : ι → 𝕜} (hMu : M *ᵥ u' = f) :
    Real.sqrt (∑ x, Γ x * ‖u' x‖ ^ 2) ≤ (1 - s)⁻¹ * Real.sqrt (∑ x, ‖f x‖ ^ 2 / Γ x) := by
  set X := ∑ x, Γ x * ‖u' x‖ ^ 2
  set F := ∑ x, ‖f x‖ ^ 2 / Γ x
  have hX : 0 ≤ X := sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have hF : 0 ≤ F := sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have h1 : (1 - s) * X ≤ re (star u' ⬝ᵥ f) := by
    have := hA u'
    have := hconj u'
    rw [hMu] at this
    linarith
  have h2 : re (star u' ⬝ᵥ f) ≤ Real.sqrt X * Real.sqrt F :=
    (re_le_norm _).trans ((norm_star_dotProduct_le_sum u' f).trans
      (sum_norm_mul_norm_le_sqrt_mul_sqrt hΓ u' f))
  have hs' : 0 < 1 - s := by linarith
  rw [le_inv_mul_iff₀ hs']
  rcases eq_or_lt_of_le (Real.sqrt_nonneg X) with h0 | h0
  · rw [← h0, mul_zero]; exact Real.sqrt_nonneg _
  · have : (1 - s) * Real.sqrt X * Real.sqrt X ≤ Real.sqrt F * Real.sqrt X := by
      rw [mul_assoc, Real.mul_self_sqrt hX]
      linarith
    exact le_of_mul_le_mul_right this h0

omit [DecidableEq κ] in
/-- **Weighted `L²` decay of the inverse** (Combes–Thomas with a variable lower bound). If
`∑ Γ ‖v‖² ≤ Re ⟨v, A v⟩` with `Γ > 0`, the conjugate by `exp a` costs at most `s ∑ Γ ‖v‖²` with
`s < 1`, `a = 0` on the support of `f` and `a ≥ D₀` on the support of `g`, then
`‖⟨g, A⁻¹ f⟩‖ ≤ (1 - s)⁻¹ e^{-D₀} (∑ ‖g‖² / Γ)^{1/2} (∑ ‖f‖² / Γ)^{1/2}`. -/
theorem norm_star_dotProduct_inv_mulVec_le_of_weighted {A : Matrix ι ι 𝕜} {Γ : ι → ℝ}
    (hΓ : ∀ x, 0 < Γ x) (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    {s : ℝ} (hs : s < 1) {a : ι → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)))
    {f g : ι → 𝕜} {D₀ : ℝ} (hf : ∀ z, f z ≠ 0 → a z = 0) (hg : ∀ z, g z ≠ 0 → D₀ ≤ a z) :
    ‖star g ⬝ᵥ (A⁻¹ *ᵥ f)‖ ≤ (1 - s)⁻¹ * Real.exp (-D₀) *
      (Real.sqrt (∑ z, ‖g z‖ ^ 2 / Γ z) * Real.sqrt (∑ z, ‖f z‖ ^ 2 / Γ z)) := by
  set Wa := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set Wa' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  have hU := isUnit_of_sum_mul_norm_sq_le hΓ hA
  set u := A⁻¹ *ᵥ f
  have hAu : A *ᵥ u = f := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  set u' := Wa *ᵥ u
  have hu : Wa' *ᵥ u' = u := by
    rw [mulVec_mulVec, diagonal_exp_neg_mul_diagonal_exp, one_mulVec]
  have hMu : (Wa * A * Wa') *ᵥ u' = f := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu, hAu, mulVec_exp_of_eq_zero hf]
  have hX := sqrt_sum_mul_norm_sq_le_of_weighted hΓ hA hs hconj hMu
  rw [star_dotProduct_eq_exp_neg_exp a g u]
  have hs' : 0 < 1 - s := by linarith
  calc ‖star (Wa' *ᵥ g) ⬝ᵥ u'‖ ≤ ∑ z, ‖(Wa' *ᵥ g) z‖ * ‖u' z‖ := norm_star_dotProduct_le_sum _ _
    _ = ∑ z, ‖u' z‖ * ‖(Wa' *ᵥ g) z‖ := sum_congr rfl fun z _ ↦ mul_comm _ _
    _ ≤ Real.sqrt (∑ z, Γ z * ‖u' z‖ ^ 2) * Real.sqrt (∑ z, ‖(Wa' *ᵥ g) z‖ ^ 2 / Γ z) :=
        sum_norm_mul_norm_le_sqrt_mul_sqrt hΓ _ _
    _ ≤ ((1 - s)⁻¹ * Real.sqrt (∑ z, ‖f z‖ ^ 2 / Γ z)) *
          Real.sqrt (Real.exp (-D₀) ^ 2 * ∑ z, ‖g z‖ ^ 2 / Γ z) := by
        refine mul_le_mul hX (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity)
        simp only [Wa', mulVec_diagonal]
        exact sum_norm_exp_neg_sq_div_le hΓ hg
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
        ring

/-- **Weighted `L²` decay of the derivative of the inverse.** In addition, let
`‖D v‖² ≤ Re ⟨v, A v⟩` and let the commutator `exp a' · D · exp (-a) - D` cost at most
`η² ∑ Γ ‖v‖²`. If `a = 0` on the support of `f` and `a' ≥ D₀` on that of `g`, then
`‖⟨g, D A⁻¹ f⟩‖ ≤ √(2 (1 + η²)) (1 - s)⁻¹ e^{-D₀} ‖g‖ (∑ ‖f‖² / Γ)^{1/2}`. -/
theorem norm_star_dotProduct_mulVec_inv_mulVec_le_of_weighted {A : Matrix ι ι 𝕜}
    {Dm : Matrix κ ι 𝕜} {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x)
    (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hDm : ∀ v, ∑ b, ‖(Dm *ᵥ v) b‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    {s η : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) {a : ι → ℝ} {a' : κ → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)))
    (hcomm : ∀ v, ∑ b, ‖((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm) *ᵥ v) b‖ ^ 2 ≤
          η ^ 2 * ∑ x, Γ x * ‖v x‖ ^ 2)
    {f : ι → 𝕜} {g : κ → 𝕜} {D₀ : ℝ} (hf : ∀ z, f z ≠ 0 → a z = 0)
    (hg : ∀ b, g b ≠ 0 → D₀ ≤ a' b) :
    ‖star g ⬝ᵥ (Dm *ᵥ (A⁻¹ *ᵥ f))‖ ≤ Real.sqrt (2 * (1 + η ^ 2)) * (1 - s)⁻¹ *
      Real.exp (-D₀) * (Real.sqrt (∑ b, ‖g b‖ ^ 2) * Real.sqrt (∑ z, ‖f z‖ ^ 2 / Γ z)) := by
  set Wa := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set Wa' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  set Wb := diagonal (fun b ↦ (Real.exp (a' b) : 𝕜))
  set C := Wb * Dm * Wa' - Dm
  have hU := isUnit_of_sum_mul_norm_sq_le hΓ hA
  set u := A⁻¹ *ᵥ f
  have hAu : A *ᵥ u = f := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  set u' := Wa *ᵥ u
  have hu : Wa' *ᵥ u' = u := by
    rw [mulVec_mulVec, diagonal_exp_neg_mul_diagonal_exp, one_mulVec]
  have hMu : (Wa * A * Wa') *ᵥ u' = f := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu, hAu, mulVec_exp_of_eq_zero hf]
  set X := ∑ x, Γ x * ‖u' x‖ ^ 2
  set F := ∑ x, ‖f x‖ ^ 2 / Γ x
  set Y := ∑ b, ‖(Dm *ᵥ u') b‖ ^ 2
  have hX0 : 0 ≤ X := sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have hF0 : 0 ≤ F := sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have hs' : 0 < 1 - s := by linarith
  have hsX := sqrt_sum_mul_norm_sq_le_of_weighted hΓ hA hs hconj hMu
  have hXF : X ≤ (1 - s)⁻¹ ^ 2 * F := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsX 2
    rwa [Real.sq_sqrt hX0, mul_pow, Real.sq_sqrt hF0] at this
  -- the energy of `u'`
  have hRe : re (star u' ⬝ᵥ ((Wa * A * Wa') *ᵥ u')) ≤ Real.sqrt X * Real.sqrt F := by
    rw [hMu]
    exact (re_le_norm _).trans ((norm_star_dotProduct_le_sum u' f).trans
      (sum_norm_mul_norm_le_sqrt_mul_sqrt hΓ u' f))
  have hY : Y ≤ (1 - s)⁻¹ ^ 2 * F := by
    have h1 := hDm u'
    have h2 := hconj u'
    have h3 : Real.sqrt X * Real.sqrt F ≤ (1 - s)⁻¹ * F := by
      calc Real.sqrt X * Real.sqrt F ≤ (1 - s)⁻¹ * Real.sqrt F * Real.sqrt F :=
            mul_le_mul_of_nonneg_right hsX (Real.sqrt_nonneg _)
        _ = (1 - s)⁻¹ * F := by rw [mul_assoc, Real.mul_self_sqrt hF0]
    have h4 : s * X ≤ s * ((1 - s)⁻¹ ^ 2 * F) := mul_le_mul_of_nonneg_left hXF hs0
    have h5 : (1 - s)⁻¹ * F + s * ((1 - s)⁻¹ ^ 2 * F) = (1 - s)⁻¹ ^ 2 * F := by
      field_simp
      ring
    linarith
  -- the weighted derivative
  have hsplit : Wb *ᵥ (Dm *ᵥ u) = Dm *ᵥ u' + C *ᵥ u' := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hu]
    abel
  have hW : ∑ b, ‖(Wb *ᵥ (Dm *ᵥ u)) b‖ ^ 2 ≤ 2 * (1 + η ^ 2) * ((1 - s)⁻¹ ^ 2 * F) := by
    rw [hsplit]
    have hC := hcomm u'
    calc ∑ b, ‖(Dm *ᵥ u' + C *ᵥ u') b‖ ^ 2
        ≤ ∑ b, 2 * (‖(Dm *ᵥ u') b‖ ^ 2 + ‖(C *ᵥ u') b‖ ^ 2) := by
          refine sum_le_sum fun b _ ↦ ?_
          rw [Pi.add_apply]
          have := norm_add_le ((Dm *ᵥ u') b) ((C *ᵥ u') b)
          nlinarith [norm_nonneg ((Dm *ᵥ u') b), norm_nonneg ((C *ᵥ u') b),
            sq_nonneg (‖(Dm *ᵥ u') b‖ - ‖(C *ᵥ u') b‖),
            norm_nonneg ((Dm *ᵥ u') b + (C *ᵥ u') b)]
      _ = 2 * (Y + ∑ b, ‖(C *ᵥ u') b‖ ^ 2) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ 2 * ((1 - s)⁻¹ ^ 2 * F + η ^ 2 * ((1 - s)⁻¹ ^ 2 * F)) := by
          gcongr
          exact hC.trans (mul_le_mul_of_nonneg_left hXF (sq_nonneg _))
      _ = 2 * (1 + η ^ 2) * ((1 - s)⁻¹ ^ 2 * F) := by ring
  -- pairing
  rw [star_dotProduct_eq_exp_neg_exp a' g (Dm *ᵥ u)]
  set gW := diagonal (fun b ↦ (Real.exp (-a' b) : 𝕜)) *ᵥ g
  have hgW : ∑ b, ‖gW b‖ ^ 2 ≤ Real.exp (-D₀) ^ 2 * ∑ b, ‖g b‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    simp only [gW, mulVec_diagonal, norm_mul, norm_ofReal, abs_of_pos (Real.exp_pos _),
      mul_pow]
    by_cases hb : g b = 0
    · simp [hb]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.2 (neg_le_neg (hg b hb))) 2) (by positivity)
  have hCS := (norm_star_dotProduct_le gW (Wb *ᵥ (Dm *ᵥ u)))
  rw [re_star_dotProduct_self, re_star_dotProduct_self] at hCS
  refine hCS.trans ?_
  calc Real.sqrt (∑ b, ‖gW b‖ ^ 2) * Real.sqrt (∑ b, ‖(Wb *ᵥ (Dm *ᵥ u)) b‖ ^ 2)
      ≤ Real.sqrt (Real.exp (-D₀) ^ 2 * ∑ b, ‖g b‖ ^ 2) *
          Real.sqrt (2 * (1 + η ^ 2) * ((1 - s)⁻¹ ^ 2 * F)) := by gcongr
    _ = _ := by
        rw [Real.sqrt_mul (x := Real.exp (-D₀) ^ 2) (by positivity),
          Real.sqrt_sq (Real.exp_pos _).le,
          Real.sqrt_mul (x := 2 * (1 + η ^ 2)) (by positivity),
          Real.sqrt_mul (x := (1 - s)⁻¹ ^ 2) (by positivity),
          Real.sqrt_sq (inv_nonneg.2 hs'.le)]
        ring

/-- **Weighted `L²` decay of `A⁻¹ Dᴴ`**, for Hermitian `A`, by adjunction: with `a = 0` on the
support of `g` and `a' ≥ D₀` on the support of `h`,
`‖⟨g, A⁻¹ Dᴴ h⟩‖ ≤ √(2 (1 + η²)) (1 - s)⁻¹ e^{-D₀} (∑ ‖g‖² / Γ)^{1/2} ‖h‖`. -/
theorem norm_star_dotProduct_inv_mulVec_conjTranspose_mulVec_le_of_weighted {A : Matrix ι ι 𝕜}
    (hH : A.IsHermitian) {Dm : Matrix κ ι 𝕜} {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x)
    (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hDm : ∀ v, ∑ b, ‖(Dm *ᵥ v) b‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    {s η : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) {a : ι → ℝ} {a' : κ → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)))
    (hcomm : ∀ v, ∑ b, ‖((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm) *ᵥ v) b‖ ^ 2 ≤
          η ^ 2 * ∑ x, Γ x * ‖v x‖ ^ 2)
    {g : ι → 𝕜} {h : κ → 𝕜} {D₀ : ℝ} (hg : ∀ z, g z ≠ 0 → a z = 0)
    (hh : ∀ b, h b ≠ 0 → D₀ ≤ a' b) :
    ‖star g ⬝ᵥ (A⁻¹ *ᵥ (Dmᴴ *ᵥ h))‖ ≤ Real.sqrt (2 * (1 + η ^ 2)) * (1 - s)⁻¹ *
      Real.exp (-D₀) * (Real.sqrt (∑ z, ‖g z‖ ^ 2 / Γ z) * Real.sqrt (∑ b, ‖h b‖ ^ 2)) := by
  rw [star_dotProduct_inv_mulVec_conjTranspose_mulVec hH, norm_star, mul_comm
    (Real.sqrt (∑ z, ‖g z‖ ^ 2 / Γ z))]
  exact norm_star_dotProduct_mulVec_inv_mulVec_le_of_weighted hΓ hA hDm hs0 hs hconj hcomm hg hh

/-- **Weighted `L²` decay of `D A⁻¹ Dᴴ`.** Under the hypotheses of
`Matrix.norm_star_dotProduct_mulVec_inv_mulVec_le_of_weighted`, let also the opposite commutator
`exp (-a') · D · exp a - D` cost at most `η² ∑ Γ ‖v‖²`. If `a' = 0` on the support of `h` and
`a' ≥ D₀` on the support of `g`, then
`‖⟨g, D A⁻¹ Dᴴ h⟩‖ ≤ (1 + η)² (1 - s)⁻¹ e^{-D₀} ‖g‖ ‖h‖`. -/
theorem norm_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le_of_weighted
    {A : Matrix ι ι 𝕜} {Dm : Matrix κ ι 𝕜} {Γ : ι → ℝ} (hΓ : ∀ x, 0 < Γ x)
    (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hDm : ∀ v, ∑ b, ‖(Dm *ᵥ v) b‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    {s η : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) (hη : 0 ≤ η) {a : ι → ℝ} {a' : κ → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)))
    (hcomm : ∀ v, ∑ b, ‖((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm) *ᵥ v) b‖ ^ 2 ≤
          η ^ 2 * ∑ x, Γ x * ‖v x‖ ^ 2)
    (hcomm' : ∀ v, ∑ b, ‖((diagonal (fun b ↦ (Real.exp (-a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (a z) : 𝕜)) - Dm) *ᵥ v) b‖ ^ 2 ≤
          η ^ 2 * ∑ x, Γ x * ‖v x‖ ^ 2)
    {g h : κ → 𝕜} {D₀ : ℝ} (hh : ∀ b, h b ≠ 0 → a' b = 0) (hg : ∀ b, g b ≠ 0 → D₀ ≤ a' b) :
    ‖star g ⬝ᵥ (Dm *ᵥ (A⁻¹ *ᵥ (Dmᴴ *ᵥ h)))‖ ≤ (1 + η) ^ 2 * (1 - s)⁻¹ * Real.exp (-D₀) *
      (Real.sqrt (∑ b, ‖g b‖ ^ 2) * Real.sqrt (∑ b, ‖h b‖ ^ 2)) := by
  set Wa := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set Wa' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  set Wb := diagonal (fun b ↦ (Real.exp (a' b) : 𝕜))
  set Wb' := diagonal (fun b ↦ (Real.exp (-a' b) : 𝕜))
  set C := Wb * Dm * Wa' - Dm
  set C' := Wb' * Dm * Wa - Dm
  have hU := isUnit_of_sum_mul_norm_sq_le hΓ hA
  set u := A⁻¹ *ᵥ (Dmᴴ *ᵥ h)
  have hAu : A *ᵥ u = Dmᴴ *ᵥ h := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  set u' := Wa *ᵥ u
  have hu : Wa' *ᵥ u' = u := by
    rw [mulVec_mulVec, diagonal_exp_neg_mul_diagonal_exp, one_mulVec]
  -- `M u' = e^{a} Dᴴ h = (e^{-a'} D e^{a})ᴴ h = Dᴴ h + C'ᴴ h`
  have hWb : Wb *ᵥ h = h := mulVec_exp_of_eq_zero hh
  have hMu : (Wa * A * Wa') *ᵥ u' = Dmᴴ *ᵥ h + C'ᴴ *ᵥ h := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu, hAu]
    have hWaH : Waᴴ = Wa := by
      simp only [Wa, diagonal_conjTranspose, Pi.star_def, RCLike.star_def, conj_ofReal]
    have hWb'H : Wb'ᴴ = Wb' := by
      simp only [Wb', diagonal_conjTranspose, Pi.star_def, RCLike.star_def, conj_ofReal]
    have hC'H : C'ᴴ = Wa * Dmᴴ * Wb' - Dmᴴ := by
      simp only [C', conjTranspose_sub, conjTranspose_mul, hWaH, hWb'H, Matrix.mul_assoc]
    have hWbb : Wb' *ᵥ h = h := by
      simp only [Wb']
      exact mulVec_exp_of_eq_zero (a := fun b ↦ -a' b) fun b hb ↦ by rw [hh b hb, neg_zero]
    rw [hC'H, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hWbb]
    abel
  set X := ∑ x, Γ x * ‖u' x‖ ^ 2
  set Y := ∑ b, ‖(Dm *ᵥ u') b‖ ^ 2
  set H := ∑ b, ‖h b‖ ^ 2
  set R := re (star u' ⬝ᵥ ((Wa * A * Wa') *ᵥ u'))
  have hX0 : 0 ≤ X := sum_nonneg fun x _ ↦ by have := hΓ x; positivity
  have hY0 : 0 ≤ Y := sum_nonneg fun _ _ ↦ by positivity
  have hH0 : 0 ≤ H := sum_nonneg fun _ _ ↦ by positivity
  have hs' : 0 < 1 - s := by linarith
  have hXR : (1 - s) * X ≤ R := by
    have := hA u'
    have := hconj u'
    linarith
  have hYR : Y ≤ R + s * X := by
    have := hDm u'
    have := hconj u'
    linarith
  -- `R ≤ (‖D u'‖ + ‖C' u'‖) ‖h‖`
  have hC'u : Real.sqrt (∑ b, ‖(C' *ᵥ u') b‖ ^ 2) ≤ η * Real.sqrt X := by
    rw [← Real.sqrt_sq hη, ← Real.sqrt_mul (sq_nonneg η)]
    exact Real.sqrt_le_sqrt (hcomm' u')
  have hR : R ≤ (Real.sqrt Y + η * Real.sqrt X) * Real.sqrt H := by
    have e : R = re (star u' ⬝ᵥ (Dmᴴ *ᵥ h)) + re (star u' ⬝ᵥ (C'ᴴ *ᵥ h)) := by
      simp only [R]
      rw [hMu, dotProduct_add, map_add]
    have e1 : star u' ⬝ᵥ (Dmᴴ *ᵥ h) = star (Dm *ᵥ u') ⬝ᵥ h :=
      star_dotProduct_conjTranspose_mulVec Dm u' h
    have e2 : star u' ⬝ᵥ (C'ᴴ *ᵥ h) = star (C' *ᵥ u') ⬝ᵥ h :=
      star_dotProduct_conjTranspose_mulVec C' u' h
    rw [e, e1, e2]
    have h1 := (re_le_norm (star (Dm *ᵥ u') ⬝ᵥ h)).trans (norm_star_dotProduct_le _ _)
    have h2 := (re_le_norm (star (C' *ᵥ u') ⬝ᵥ h)).trans (norm_star_dotProduct_le _ _)
    rw [re_star_dotProduct_self, re_star_dotProduct_self] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right hC'u (Real.sqrt_nonneg H)
    nlinarith
  -- solving the quadratic inequality
  have hR0 : 0 ≤ R := (mul_nonneg hs'.le hX0).trans hXR
  have hXle : X ≤ R / (1 - s) := by rw [le_div_iff₀ hs']; linarith
  have hYle : Y ≤ R / (1 - s) := by
    have : s * X ≤ s * (R / (1 - s)) := mul_le_mul_of_nonneg_left hXle hs0
    have e : R + s * (R / (1 - s)) = R / (1 - s) := by field_simp; ring
    linarith
  have hsq : Real.sqrt Y + η * Real.sqrt X ≤ (1 + η) * Real.sqrt (R / (1 - s)) := by
    have h1 := Real.sqrt_le_sqrt hYle
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXle) hη
    linarith
  have hRb : R ≤ (1 + η) ^ 2 * (1 - s)⁻¹ * H := by
    have h1 : R ≤ (1 + η) * Real.sqrt (R / (1 - s)) * Real.sqrt H :=
      hR.trans (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg H))
    have hsR : Real.sqrt (R / (1 - s)) = Real.sqrt R / Real.sqrt (1 - s) := by
      rw [Real.sqrt_div' _ hs'.le]
    rw [hsR] at h1
    have hs1 : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.2 hs'
    rcases eq_or_lt_of_le (Real.sqrt_nonneg R) with h0 | h0
    · have : R = 0 := by
        have := Real.sq_sqrt hR0
        rw [← h0] at this
        linarith
      rw [this]
      positivity
    · have h2 : Real.sqrt R ≤ (1 + η) * Real.sqrt H / Real.sqrt (1 - s) := by
        have h3 : Real.sqrt R * Real.sqrt R ≤
            ((1 + η) * Real.sqrt H / Real.sqrt (1 - s)) * Real.sqrt R := by
          rw [Real.mul_self_sqrt hR0]
          calc R ≤ (1 + η) * (Real.sqrt R / Real.sqrt (1 - s)) * Real.sqrt H := h1
            _ = ((1 + η) * Real.sqrt H / Real.sqrt (1 - s)) * Real.sqrt R := by ring
        exact le_of_mul_le_mul_right h3 h0
      have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg R) h2 2
      rw [Real.sq_sqrt hR0, div_pow, mul_pow, Real.sq_sqrt hH0, Real.sq_sqrt hs'.le] at h4
      calc R ≤ (1 + η) ^ 2 * H / (1 - s) := h4
        _ = (1 + η) ^ 2 * (1 - s)⁻¹ * H := by field_simp
  -- the weighted derivative of `u`
  have hsplit : Wb *ᵥ (Dm *ᵥ u) = Dm *ᵥ u' + C *ᵥ u' := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hu]
    abel
  have hCu : Real.sqrt (∑ b, ‖(C *ᵥ u') b‖ ^ 2) ≤ η * Real.sqrt X := by
    rw [← Real.sqrt_sq hη, ← Real.sqrt_mul (sq_nonneg η)]
    exact Real.sqrt_le_sqrt (hcomm u')
  have hW : Real.sqrt (∑ b, ‖(Wb *ᵥ (Dm *ᵥ u)) b‖ ^ 2) ≤
      (1 + η) ^ 2 * (1 - s)⁻¹ * Real.sqrt H := by
    rw [hsplit]
    have h1 := sqrt_re_star_dotProduct_add_le (Dm *ᵥ u') (C *ᵥ u')
    rw [re_star_dotProduct_self, re_star_dotProduct_self, re_star_dotProduct_self] at h1
    refine h1.trans ?_
    have h2 : Real.sqrt Y + η * Real.sqrt X ≤ (1 + η) * Real.sqrt (R / (1 - s)) := hsq
    have h3 : Real.sqrt (R / (1 - s)) ≤ (1 + η) * (1 - s)⁻¹ * Real.sqrt H := by
      have : R / (1 - s) ≤ ((1 + η) * (1 - s)⁻¹ * Real.sqrt H) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hH0, div_le_iff₀ hs']
        have : (1 + η) ^ 2 * (1 - s)⁻¹ * H ≤ (1 + η) ^ 2 * ((1 - s)⁻¹ ^ 2 * H) * (1 - s) := by
          rw [show (1 + η) ^ 2 * ((1 - s)⁻¹ ^ 2 * H) * (1 - s) =
            (1 + η) ^ 2 * (1 - s)⁻¹ * H by field_simp]
        nlinarith
      calc Real.sqrt (R / (1 - s)) ≤ Real.sqrt (((1 + η) * (1 - s)⁻¹ * Real.sqrt H) ^ 2) :=
            Real.sqrt_le_sqrt this
        _ = (1 + η) * (1 - s)⁻¹ * Real.sqrt H := Real.sqrt_sq (by positivity)
    calc Real.sqrt Y + Real.sqrt (∑ b, ‖(C *ᵥ u') b‖ ^ 2) ≤ Real.sqrt Y + η * Real.sqrt X :=
          add_le_add le_rfl hCu
      _ ≤ (1 + η) * Real.sqrt (R / (1 - s)) := h2
      _ ≤ (1 + η) * ((1 + η) * (1 - s)⁻¹ * Real.sqrt H) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (1 + η) ^ 2 * (1 - s)⁻¹ * Real.sqrt H := by ring
  -- pairing
  rw [star_dotProduct_eq_exp_neg_exp a' g (Dm *ᵥ u)]
  set gW := diagonal (fun b ↦ (Real.exp (-a' b) : 𝕜)) *ᵥ g
  have hgW : ∑ b, ‖gW b‖ ^ 2 ≤ Real.exp (-D₀) ^ 2 * ∑ b, ‖g b‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    simp only [gW, mulVec_diagonal, norm_mul, norm_ofReal, abs_of_pos (Real.exp_pos _),
      mul_pow]
    by_cases hb : g b = 0
    · simp [hb]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.2 (neg_le_neg (hg b hb))) 2) (by positivity)
  have hCS := norm_star_dotProduct_le gW (Wb *ᵥ (Dm *ᵥ u))
  rw [re_star_dotProduct_self, re_star_dotProduct_self] at hCS
  refine hCS.trans ?_
  calc Real.sqrt (∑ b, ‖gW b‖ ^ 2) * Real.sqrt (∑ b, ‖(Wb *ᵥ (Dm *ᵥ u)) b‖ ^ 2)
      ≤ Real.sqrt (Real.exp (-D₀) ^ 2 * ∑ b, ‖g b‖ ^ 2) *
          ((1 + η) ^ 2 * (1 - s)⁻¹ * Real.sqrt H) :=
        mul_le_mul (Real.sqrt_le_sqrt hgW) hW (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.sqrt_mul (x := Real.exp (-D₀) ^ 2) (by positivity),
          Real.sqrt_sq (Real.exp_pos _).le]
        ring

end Decay

/-! ### The variational lower bound for the inverse -/

section Variational

omit [DecidableEq κ] in
/-- **The variational lower bound**: for an invertible Hermitian `A` with `Re ⟨v, A v⟩ ≥ 0`,
`Re ⟨g, A⁻¹ g⟩ ≥ 2 Re ⟨g, φ⟩ - Re ⟨φ, A φ⟩` for every `φ`. -/
theorem two_mul_re_sub_le_re_star_dotProduct_inv_mulVec {A : Matrix ι ι 𝕜} (hH : A.IsHermitian)
    (hU : IsUnit A) (hA : ∀ v, 0 ≤ re (star v ⬝ᵥ (A *ᵥ v))) (g φ : ι → 𝕜) :
    2 * re (star g ⬝ᵥ φ) - re (star φ ⬝ᵥ (A *ᵥ φ)) ≤ re (star g ⬝ᵥ (A⁻¹ *ᵥ g)) := by
  set u := A⁻¹ *ᵥ g
  have hAu : A *ᵥ u = g := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hU), one_mulVec]
  have hstar : ∀ v w : ι → 𝕜, re (star v ⬝ᵥ w) = re (star w ⬝ᵥ v) := fun v w ↦ by
    rw [show star v ⬝ᵥ w = star (star w ⬝ᵥ v) by rw [star_dotProduct],
      RCLike.star_def, RCLike.conj_re]
  have h0 := hA (u - φ)
  have e : star (u - φ) ⬝ᵥ (A *ᵥ (u - φ)) = star u ⬝ᵥ g - star u ⬝ᵥ (A *ᵥ φ) -
      star φ ⬝ᵥ g + star φ ⬝ᵥ (A *ᵥ φ) := by
    rw [mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hAu]
    ring
  rw [e] at h0
  have h1 : re (star u ⬝ᵥ (A *ᵥ φ)) = re (star g ⬝ᵥ φ) := by
    conv_lhs => rw [← hH.eq, star_dotProduct_conjTranspose_mulVec, hAu]
  have h2 : re (star φ ⬝ᵥ g) = re (star g ⬝ᵥ φ) := hstar φ g
  have h3 : re (star u ⬝ᵥ g) = re (star g ⬝ᵥ u) := hstar u g
  simp only [map_add, map_sub] at h0
  linarith

omit [DecidableEq ι] [DecidableEq κ] in
/-- **`A G² Aᴴ` dominates `A G Aᴴ` squared**: for Hermitian `G` and `‖Aᴴ y‖² ≤ M ∑ ν ‖y‖²`
(`ν > 0`, `M ≥ 0`), `∑ ν⁻¹ ‖(A G Aᴴ f)_i‖² ≤ M Re ⟨f, A G G Aᴴ f⟩`. -/
theorem sum_inv_mul_norm_sq_le_re_mul_mul_mul_conjTranspose {A : Matrix κ ι 𝕜}
    {G : Matrix ι ι 𝕜} (hG : G.IsHermitian) {ν : κ → ℝ} (hν : ∀ i, 0 < ν i) {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ y, ∑ x, ‖(Aᴴ *ᵥ y) x‖ ^ 2 ≤ M * ∑ i, ν i * ‖y i‖ ^ 2) (f : κ → 𝕜) :
    ∑ i, (ν i)⁻¹ * ‖((A * G * Aᴴ) *ᵥ f) i‖ ^ 2 ≤
      M * re (star f ⬝ᵥ ((A * G * G * Aᴴ) *ᵥ f)) := by
  set u := G *ᵥ (Aᴴ *ᵥ f)
  set h := (A * G * Aᴴ) *ᵥ f
  have hh : h = A *ᵥ u := by simp only [h, u, mulVec_mulVec, Matrix.mul_assoc]
  set y : κ → 𝕜 := fun i ↦ (((ν i)⁻¹ : ℝ) : 𝕜) * h i
  set X := ∑ i, (ν i)⁻¹ * ‖h i‖ ^ 2
  set Un := ∑ x, ‖u x‖ ^ 2
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ ↦ by have := hν i; positivity
  have hU0 : 0 ≤ Un := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu : re (star f ⬝ᵥ ((A * G * G * Aᴴ) *ᵥ f)) = Un := by
    have e : (A * G * G * Aᴴ) *ᵥ f = A *ᵥ (G *ᵥ u) := by
      simp only [u, mulVec_mulVec, Matrix.mul_assoc]
    have e1 : star f ⬝ᵥ (A *ᵥ (G *ᵥ u)) = star (Aᴴ *ᵥ f) ⬝ᵥ (G *ᵥ u) := by
      simpa [conjTranspose_conjTranspose] using star_dotProduct_conjTranspose_mulVec Aᴴ f
        (G *ᵥ u)
    have e2 : star (Aᴴ *ᵥ f) ⬝ᵥ (G *ᵥ u) = star u ⬝ᵥ u := by
      conv_lhs => rw [← hG.eq]
      exact star_dotProduct_conjTranspose_mulVec G (Aᴴ *ᵥ f) u
    rw [e, e1, e2, re_star_dotProduct_self]
  have hre : re (star h ⬝ᵥ y) = X := by
    simp only [X, y, dotProduct, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show star (h i) * (((ν i)⁻¹ : ℝ) * h i : 𝕜) = (((ν i)⁻¹ : ℝ) : 𝕜) * (star (h i) * h i)
      by ring, re_ofReal_mul, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  have hyA : star h ⬝ᵥ y = star u ⬝ᵥ (Aᴴ *ᵥ y) := by
    rw [hh, star_dotProduct_conjTranspose_mulVec]
  have hy : ∑ i, ν i * ‖y i‖ ^ 2 = X := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hν i
    simp only [y, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 this), mul_pow]
    field_simp
  have hAy : ∑ x, ‖(Aᴴ *ᵥ y) x‖ ^ 2 ≤ M * X := by rw [← hy]; exact hA y
  have hCS : X ≤ Real.sqrt Un * Real.sqrt (M * X) := by
    calc X = re (star u ⬝ᵥ (Aᴴ *ᵥ y)) := by rw [← hyA, hre]
      _ ≤ _ := ?_
    refine (re_le_norm _).trans ((norm_star_dotProduct_le _ _).trans ?_)
    rw [re_star_dotProduct_self, re_star_dotProduct_self]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAy) (Real.sqrt_nonneg _)
  rw [hu]
  rcases eq_or_lt_of_le hX0 with h0 | h0
  · rw [← h0]; positivity
  · have h2 : X ^ 2 ≤ Un * (M * X) := by
      calc X ^ 2 ≤ (Real.sqrt Un * Real.sqrt (M * X)) ^ 2 := pow_le_pow_left₀ hX0 hCS 2
        _ = Un * (M * X) := by
            rw [mul_pow, Real.sq_sqrt hU0, Real.sq_sqrt (mul_nonneg hM hX0)]
    nlinarith

end Variational

/-! ### Matrices with exponentially decaying entries -/

section Decaying

/-- `sinh y ≤ y cosh y` for `y ≥ 0`. -/
theorem _root_.Real.sinh_le_mul_cosh {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  have hd : ∀ x, HasDerivAt (fun x ↦ x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x :=
    fun x ↦ by
      have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      convert this using 1
      · rfl
      · simp only [id]
        ring
  have hmono : MonotoneOn (fun x ↦ x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hd x).deriv]
    exact mul_nonneg hx.le (Real.sinh_nonneg_iff.2 hx.le)
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp only [zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

/-- `cosh t - 1 ≤ (t² / 2) exp |t|`. -/
theorem _root_.Real.cosh_sub_one_le_mul_exp (t : ℝ) :
    Real.cosh t - 1 ≤ t ^ 2 / 2 * Real.exp |t| := by
  have h1 : Real.cosh t = 2 * Real.sinh (t / 2) ^ 2 + 1 := by
    have := Real.cosh_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring, Real.cosh_sq] at this
    linarith
  have h2 : Real.cosh (t / 2) ^ 2 = (Real.cosh t + 1) / 2 := by
    rw [h1, Real.cosh_sq]; ring
  have h3 : Real.sinh (t / 2) ^ 2 ≤ (t / 2) ^ 2 * Real.cosh (t / 2) ^ 2 := by
    have hs : Real.sinh (|t / 2|) ≤ |t / 2| * Real.cosh (|t / 2|) :=
      Real.sinh_le_mul_cosh (abs_nonneg _)
    have h0 : 0 ≤ Real.sinh |t / 2| := Real.sinh_nonneg_iff.2 (abs_nonneg _)
    rw [← sq_abs (Real.sinh (t / 2)), Real.abs_sinh, ← sq_abs (t / 2), ← Real.cosh_abs (t / 2),
      ← mul_pow]
    exact pow_le_pow_left₀ h0 hs 2
  have h4 : Real.cosh t ≤ Real.exp |t| := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_le_exp.2 (show -|t| ≤ |t| by linarith [abs_nonneg t])
    linarith
  have h5 : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have ht : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

variable {J : Type*} [Fintype J]

/-- **The conjugation cost of a matrix with exponentially decaying entries.** If
`‖K a b‖ ≤ C μ a μ b exp (-ε δ a b)`, `μ b ≤ A μ a exp (κ δ a b)`, `|w a - w b| ≤ ε' δ a b` and
`∑_b exp (-(ε - κ - ε' - η) δ a b) ≤ S₀` with `η > 0`, then
`∑_b (cosh (w a - w b) - 1) ‖K a b‖ ≤ (ε' / η)² C A S₀ μ a²`. -/
theorem sum_cosh_sub_one_mul_norm_le_of_decay {K : Matrix J J 𝕜} {μ : J → ℝ}
    {δ : J → J → ℝ} {w : J → ℝ} {C A ε κ ε' η S₀ : ℝ} (hδ : ∀ a b, 0 ≤ δ a b)
    (hμ0 : ∀ a, 0 ≤ μ a) (hC : 0 ≤ C) (hη : 0 < η)
    (hent : ∀ a b, ‖K a b‖ ≤ C * μ a * μ b * Real.exp (-(ε * δ a b)))
    (hμ : ∀ a b, μ b ≤ A * μ a * Real.exp (κ * δ a b))
    (hw : ∀ a b, |w a - w b| ≤ ε' * δ a b)
    (hsum : ∀ a, ∑ b, Real.exp (-((ε - κ - ε' - η) * δ a b)) ≤ S₀) (a : J) :
    ∑ b, (Real.cosh (w a - w b) - 1) * ‖K a b‖ ≤ (ε' / η) ^ 2 * C * A * S₀ * μ a ^ 2 := by
  have hterm : ∀ b, (Real.cosh (w a - w b) - 1) * ‖K a b‖ ≤
      (ε' / η) ^ 2 * C * A * μ a ^ 2 * Real.exp (-((ε - κ - ε' - η) * δ a b)) := fun b ↦ by
    set t := δ a b
    have ht := hδ a b
    have hc0 : 0 ≤ Real.cosh (w a - w b) - 1 := by
      linarith [Real.one_le_cosh (w a - w b)]
    -- the cosh factor
    have hcosh : Real.cosh (w a - w b) - 1 ≤ (ε' / η) ^ 2 * Real.exp ((ε' + η) * t) := by
      have h1 := Real.cosh_sub_one_le_mul_exp (w a - w b)
      have habs := hw a b
      have hsq : (w a - w b) ^ 2 ≤ (ε' * t) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hexp : Real.exp |w a - w b| ≤ Real.exp (ε' * t) := Real.exp_le_exp.2 habs
      have hq : (η * t) ^ 2 / 2 ≤ Real.exp (η * t) := by
        have := Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le ht)
        nlinarith [mul_nonneg hη.le ht]
      have ht2 : t ^ 2 ≤ 2 / η ^ 2 * Real.exp (η * t) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      calc Real.cosh (w a - w b) - 1 ≤ (w a - w b) ^ 2 / 2 * Real.exp |w a - w b| := h1
        _ ≤ (ε' * t) ^ 2 / 2 * Real.exp (ε' * t) := by gcongr
        _ = ε' ^ 2 / 2 * t ^ 2 * Real.exp (ε' * t) := by ring
        _ ≤ ε' ^ 2 / 2 * (2 / η ^ 2 * Real.exp (η * t)) * Real.exp (ε' * t) := by gcongr
        _ = (ε' / η) ^ 2 * Real.exp ((ε' + η) * t) := by
            rw [add_mul, Real.exp_add]
            field_simp
    -- the entry
    have hK : ‖K a b‖ ≤ C * A * μ a ^ 2 * Real.exp ((κ - ε) * t) := by
      refine (hent a b).trans ?_
      calc C * μ a * μ b * Real.exp (-(ε * t))
          ≤ C * μ a * (A * μ a * Real.exp (κ * t)) * Real.exp (-(ε * t)) := by
            gcongr
            · exact mul_nonneg hC (hμ0 a)
            · exact hμ a b
        _ = C * A * μ a ^ 2 * Real.exp ((κ - ε) * t) := by
            rw [sub_mul, sub_eq_add_neg, Real.exp_add]
            ring
    calc (Real.cosh (w a - w b) - 1) * ‖K a b‖
        ≤ ((ε' / η) ^ 2 * Real.exp ((ε' + η) * t)) * (C * A * μ a ^ 2 *
            Real.exp ((κ - ε) * t)) := mul_le_mul hcosh hK (norm_nonneg _) (by positivity)
      _ = (ε' / η) ^ 2 * C * A * μ a ^ 2 * Real.exp (-((ε - κ - ε' - η) * t)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          ring_nf
  have hA : 0 ≤ C * A * μ a ^ 2 := by
    have := (norm_nonneg (K a a)).trans (hent a a)
    by_cases hμa : μ a = 0
    · simp [hμa]
    · have h1 : 0 ≤ A := by
        have h := hμ a a
        have hpos : 0 < μ a := lt_of_le_of_ne (hμ0 a) (Ne.symm hμa)
        by_contra hA''
        have hA' : A < 0 := lt_of_not_ge hA''
        have : A * μ a * Real.exp (κ * δ a a) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hA' hpos) (Real.exp_pos _)
        linarith
      positivity
  calc ∑ b, (Real.cosh (w a - w b) - 1) * ‖K a b‖
      ≤ ∑ b, (ε' / η) ^ 2 * C * A * μ a ^ 2 * Real.exp (-((ε - κ - ε' - η) * δ a b)) :=
        Finset.sum_le_sum fun b _ ↦ hterm b
    _ = (ε' / η) ^ 2 * (C * A * μ a ^ 2) *
          ∑ b, Real.exp (-((ε - κ - ε' - η) * δ a b)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ ≤ (ε' / η) ^ 2 * (C * A * μ a ^ 2) * S₀ := by gcongr; exact hsum a
    _ = (ε' / η) ^ 2 * C * A * S₀ * μ a ^ 2 := by ring

/-- **Weighted `L²` decay of the inverse of a matrix with exponentially decaying entries.** Let
`K` be Hermitian with `∑ c₀ μ² ‖v‖² ≤ Re ⟨v, K v⟩` (`μ > 0`, `c₀ > 0`) and entries
`‖K a b‖ ≤ C μ a μ b exp (-ε δ a b)`, with `μ b ≤ A μ a exp (κ δ a b)` and
`∑_b exp (-(ε - κ - ε' - η) δ a b) ≤ S₀`. For a weight `w` with `|w a - w b| ≤ ε' δ a b`, if
`s = (ε' / η)² C A S₀ / c₀ < 1`, `w = 0` on the support of `f` and `w ≥ D₀` on that of `g`, then
`‖⟨g, K⁻¹ f⟩‖ ≤ (1 - s)⁻¹ e^{-D₀} (∑ ‖g‖² / (c₀ μ²))^{1/2} (∑ ‖f‖² / (c₀ μ²))^{1/2}`. -/
theorem norm_star_dotProduct_inv_mulVec_le_of_decay [DecidableEq J] {K : Matrix J J 𝕜}
    (hH : K.IsHermitian)
    {μ : J → ℝ} {δ : J → J → ℝ} {w : J → ℝ} {C A ε κ ε' η S₀ c₀ : ℝ} (hμ0 : ∀ a, 0 < μ a)
    (hc₀ : 0 < c₀) (hK : ∀ v, ∑ a, c₀ * μ a ^ 2 * ‖v a‖ ^ 2 ≤ re (star v ⬝ᵥ (K *ᵥ v)))
    (hδ : ∀ a b, 0 ≤ δ a b) (hC : 0 ≤ C) (hη : 0 < η)
    (hent : ∀ a b, ‖K a b‖ ≤ C * μ a * μ b * Real.exp (-(ε * δ a b)))
    (hμ : ∀ a b, μ b ≤ A * μ a * Real.exp (κ * δ a b))
    (hw : ∀ a b, |w a - w b| ≤ ε' * δ a b)
    (hsum : ∀ a, ∑ b, Real.exp (-((ε - κ - ε' - η) * δ a b)) ≤ S₀)
    (hs : (ε' / η) ^ 2 * C * A * S₀ / c₀ < 1)
    {f g : J → 𝕜} {D₀ : ℝ} (hf : ∀ z, f z ≠ 0 → w z = 0) (hg : ∀ z, g z ≠ 0 → D₀ ≤ w z) :
    ‖star g ⬝ᵥ (K⁻¹ *ᵥ f)‖ ≤ (1 - (ε' / η) ^ 2 * C * A * S₀ / c₀)⁻¹ * Real.exp (-D₀) *
      (Real.sqrt (∑ z, ‖g z‖ ^ 2 / (c₀ * μ z ^ 2)) *
        Real.sqrt (∑ z, ‖f z‖ ^ 2 / (c₀ * μ z ^ 2))) := by
  have hΓ : ∀ a, 0 < c₀ * μ a ^ 2 := fun a ↦ by have := hμ0 a; positivity
  refine norm_star_dotProduct_inv_mulVec_le_of_weighted hΓ hK hs (a := w) ?_ hf hg
  refine re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian_weighted hH
    (fun a ↦ ?_)
  refine (sum_cosh_sub_one_mul_norm_le_of_decay hδ (fun a ↦ (hμ0 a).le) hC hη hent hμ hw
    hsum a).trans (le_of_eq ?_)
  field_simp

/-- **A weighted bound from the entries of the inverse.** If `‖K⁻¹ i j‖ α_i β_j ≤ Z i j` with row
and column sums of `Z` at most `R` (`α, β > 0`), then
`∑ α_i² ‖f_i‖² ≤ R² ∑ β_j⁻² ‖(K f)_j‖²`. -/
theorem sum_mul_norm_sq_le_of_inv_apply_le [DecidableEq J] {K : Matrix J J 𝕜} (hK : IsUnit K)
    {α β : J → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {Z : J → J → ℝ}
    (hZ : ∀ i j, α i * ‖K⁻¹ i j‖ * β j ≤ Z i j)
    {R : ℝ} (hR0 : 0 ≤ R) (hrow : ∀ i, ∑ j, Z i j ≤ R) (hcol : ∀ j, ∑ i, Z i j ≤ R) (f : J → 𝕜) :
    ∑ i, α i ^ 2 * ‖f i‖ ^ 2 ≤ R ^ 2 * ∑ j, (β j ^ 2)⁻¹ * ‖(K *ᵥ f) j‖ ^ 2 := by
  set W : Matrix J J 𝕜 := of fun i j ↦ (α i : 𝕜) * K⁻¹ i j * (β j : 𝕜)
  set v : J → 𝕜 := fun j ↦ ((β j)⁻¹ : 𝕜) * (K *ᵥ f) j
  have hWv : ∀ i, (W *ᵥ v) i = (α i : 𝕜) * f i := fun i ↦ by
    have hf : (K⁻¹ *ᵥ (K *ᵥ f)) i = f i := by
      rw [mulVec_mulVec, nonsing_inv_mul K ((isUnit_iff_isUnit_det K).1 hK), one_mulVec]
    rw [← hf]
    simp only [W, v, mulVec, dotProduct, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : (β j : 𝕜) ≠ 0 := by exact_mod_cast (hβ j).ne'
    field_simp
  have hWZ : ∀ i j, ‖W i j‖ ≤ Z i j := fun i j ↦ by
    simp only [W, of_apply, norm_mul, norm_ofReal, abs_of_pos (hα i), abs_of_pos (hβ j)]
    exact hZ i j
  have hS := sum_norm_sq_mulVec_le_of_row_col_sum_le hR0
    (fun i ↦ (Finset.sum_le_sum fun j _ ↦ hWZ i j).trans (hrow i))
    (fun j ↦ (Finset.sum_le_sum fun i _ ↦ hWZ i j).trans (hcol j)) v
  calc ∑ i, α i ^ 2 * ‖f i‖ ^ 2 = ∑ i, ‖(W *ᵥ v) i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hWv, norm_mul, norm_ofReal, abs_of_pos (hα i), mul_pow]
    _ ≤ R * R * ∑ j, ‖v j‖ ^ 2 := hS
    _ = R ^ 2 * ∑ j, (β j ^ 2)⁻¹ * ‖(K *ᵥ f) j‖ ^ 2 := by
        rw [sq R]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [v, norm_mul, norm_inv, norm_ofReal, abs_of_pos (hβ j), mul_pow, inv_pow]

end Decaying

/-! ### Restriction to a subset: Dirichlet conditions -/

section Restriction

variable {ι' : Type*} [Fintype ι'] {e : ι' → ι}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem sum_extend_zero [Fintype ι] {M : Type*} [AddCommMonoid M] (he : Function.Injective e)
    (v : ι' → 𝕜) (h : ι → 𝕜 → M) (h0 : ∀ x, h x 0 = 0) :
    ∑ x, h x (Function.extend e v 0 x) = ∑ i, h (e i) (v i) := by
  classical
  rw [← sum_subset (subset_univ (univ.map ⟨e, he⟩)) fun x _ hx ↦ ?_, sum_map]
  · exact sum_congr rfl fun i _ ↦ by simp [he.extend_apply]
  · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hx (hi ▸ mem_map_of_mem _ (mem_univ i)),
      Pi.zero_apply, h0]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The quadratic form of a principal submatrix is that of the matrix on the extension by
zero. -/
theorem star_dotProduct_submatrix_mulVec (he : Function.Injective e) (A : Matrix ι ι 𝕜)
    (v : ι' → 𝕜) : star v ⬝ᵥ (A.submatrix e e *ᵥ v) =
      star (Function.extend e v 0) ⬝ᵥ (A *ᵥ Function.extend e v 0) := by
  rw [submatrix_mulVec_eq_mulVec_extend he e]
  simp only [dotProduct, Pi.star_apply]
  exact (sum_extend_zero he v (fun x w ↦ star w * (A *ᵥ Function.extend e v 0) x)
    fun _ ↦ by simp).symm

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_mul_norm_sq_extend (he : Function.Injective e) (Γ : ι → ℝ) (v : ι' → 𝕜) :
    ∑ x, Γ x * ‖Function.extend e v 0 x‖ ^ 2 = ∑ i, Γ (e i) * ‖v i‖ ^ 2 :=
  sum_extend_zero he v (fun x w ↦ Γ x * ‖w‖ ^ 2) fun _ ↦ by simp

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Restriction keeps the weighted lower bound.** -/
theorem sum_mul_norm_sq_le_re_submatrix (he : Function.Injective e) {A : Matrix ι ι 𝕜}
    {Γ : ι → ℝ} (hA : ∀ v, ∑ x, Γ x * ‖v x‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v))) (v : ι' → 𝕜) :
    ∑ i, Γ (e i) * ‖v i‖ ^ 2 ≤ re (star v ⬝ᵥ (A.submatrix e e *ᵥ v)) := by
  rw [star_dotProduct_submatrix_mulVec he, ← sum_mul_norm_sq_extend he]
  exact hA _

omit [DecidableEq κ] in
/-- Conjugating a principal submatrix by `exp (a ∘ e)` is the submatrix of the conjugate. -/
theorem diagonal_mul_submatrix_mul_diagonal [DecidableEq ι'] (A : Matrix ι ι 𝕜) (a : ι → ℝ) :
    diagonal (fun i ↦ (Real.exp (a (e i)) : 𝕜)) * A.submatrix e e *
        diagonal (fun i ↦ (Real.exp (-a (e i)) : 𝕜)) =
      (diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))).submatrix e e := by
  ext i j
  simp [mul_diagonal, diagonal_mul]

omit [DecidableEq κ] in
/-- **Restriction keeps the conjugation cost.** -/
theorem re_submatrix_exp_conj [DecidableEq ι'] (he : Function.Injective e) {A : Matrix ι ι 𝕜}
    {Γ : ι → ℝ} {s : ℝ} {a : ι → ℝ}
    (hconj : ∀ v, re (star v ⬝ᵥ (A *ᵥ v)) - s * ∑ x, Γ x * ‖v x‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v))) (v : ι' → 𝕜) :
    re (star v ⬝ᵥ (A.submatrix e e *ᵥ v)) - s * ∑ i, Γ (e i) * ‖v i‖ ^ 2 ≤
      re (star v ⬝ᵥ ((diagonal (fun i ↦ (Real.exp (a (e i)) : 𝕜)) * A.submatrix e e *
        diagonal (fun i ↦ (Real.exp (-a (e i)) : 𝕜))) *ᵥ v)) := by
  rw [diagonal_mul_submatrix_mul_diagonal, star_dotProduct_submatrix_mulVec he,
    star_dotProduct_submatrix_mulVec he, ← sum_mul_norm_sq_extend he]
  exact hconj _

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Restriction keeps the derivative bound.** -/
theorem sum_norm_submatrix_mulVec_sq_le (he : Function.Injective e) {A : Matrix ι ι 𝕜}
    {Dm : Matrix κ ι 𝕜} (hDm : ∀ v, ∑ b, ‖(Dm *ᵥ v) b‖ ^ 2 ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (v : ι' → 𝕜) :
    ∑ b, ‖(Dm.submatrix id e *ᵥ v) b‖ ^ 2 ≤ re (star v ⬝ᵥ (A.submatrix e e *ᵥ v)) := by
  rw [submatrix_id_mulVec_eq_mulVec_extend he, star_dotProduct_submatrix_mulVec he]
  exact hDm _

/-- **Restriction keeps the commutator bound.** -/
theorem sum_norm_submatrix_exp_conj_sub_mulVec_sq_le [DecidableEq ι']
    (he : Function.Injective e) {Dm : Matrix κ ι 𝕜} {Γ : ι → ℝ} {η : ℝ} {a : ι → ℝ}
    {a' : κ → ℝ}
    (hcomm : ∀ v, ∑ b, ‖((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm) *ᵥ v) b‖ ^ 2 ≤
          η ^ 2 * ∑ x, Γ x * ‖v x‖ ^ 2) (v : ι' → 𝕜) :
    ∑ b, ‖((diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm.submatrix id e *
        diagonal (fun i ↦ (Real.exp (-a (e i)) : 𝕜)) - Dm.submatrix id e) *ᵥ v) b‖ ^ 2 ≤
          η ^ 2 * ∑ i, Γ (e i) * ‖v i‖ ^ 2 := by
  have h : diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm.submatrix id e *
        diagonal (fun i ↦ (Real.exp (-a (e i)) : 𝕜)) - Dm.submatrix id e =
      (diagonal (fun b ↦ (Real.exp (a' b) : 𝕜)) * Dm *
        diagonal (fun z ↦ (Real.exp (-a z) : 𝕜)) - Dm).submatrix id e := by
    ext b i
    simp [mul_diagonal, diagonal_mul]
  rw [h, submatrix_id_mulVec_eq_mulVec_extend he, ← sum_mul_norm_sq_extend he]
  exact hcomm _

end Restriction

end Matrix
