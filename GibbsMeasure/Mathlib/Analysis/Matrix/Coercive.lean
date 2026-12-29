/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Coercive matrices: invertibility, entries and energy estimates

A matrix `A : Matrix ι ι 𝕜` over `𝕜 = ℝ` or `ℂ` is `c`-coercive when `c ‖v‖² ≤ Re ⟨v, A v⟩` for
every `v`, with `⟨u, v⟩ = star u ⬝ᵥ v` and `‖v‖² = Re ⟨v, v⟩ = ∑ ‖v i‖ ^ 2`
(`re_star_dotProduct_self`); `A` need not be Hermitian. In Mathlib's terms this is
`(A + Aᴴ - 2c).PosSemidef`, the Hermitian part of `A` is at least `c`
(`mul_re_dotProduct_le_re_dotProduct_mulVec`); the form passes to
submatrices along injective maps (`posSemidef_submatrix_add_conjTranspose_sub`) and is shifted by
`Re t` when `t` is added (`re_dotProduct_add_smul_one_mulVec`).

## Main results

* `isUnit_of_mul_re_dotProduct_le`: a `c`-coercive matrix, `c > 0`, is invertible;
  `isUnit_add_smul_one_of_posSemidef`: so is `A + t` when `0 < γ + Re t`.
* `norm_apply_le_inv_of_mul_eq_one`, `norm_inv_apply_le_inv`: the entries of a right inverse, and
  of the inverse, are at most `c⁻¹`.
* `re_star_dotProduct_inv_mulVec_le`: `‖A⁻¹ v‖² ≤ c⁻² ‖v‖²`.
* **Energy estimates.** If moreover `‖D u‖² ≤ Re ⟨u, A u⟩` for a matrix `D : Matrix κ ι 𝕜` (for
  instance `A = Dᴴ D + V` with `V` of nonnegative Hermitian part: `D` a difference operator), then
  `‖D A⁻¹ v‖² ≤ c⁻¹ ‖v‖²` (`re_star_dotProduct_mulVec_inv_mulVec_le`),
  `‖A⁻¹ Dᴴ w‖² ≤ c⁻¹ ‖w‖²` (`re_star_dotProduct_inv_mulVec_conjTranspose_mulVec_le`) and
  `‖D A⁻¹ Dᴴ w‖² ≤ ‖w‖²` (`re_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le`): the
  `L²` bounds of a Green's function and of its first differences on either side, with constants
  depending on `c` only.
* `two_mul_re_dotProduct_sub_le_re_dotProduct_inv_mulVec` (the variational principle): for `B`
  Hermitian, invertible and with nonnegative quadratic form,
  `2 Re ⟨χ, f⟩ - Re ⟨χ, B χ⟩ ≤ Re ⟨f, B⁻¹ f⟩` for every test vector `χ`.

## Provenance

Ported from balaban-lean `Balaban/Green/Coercive.lean` at `7721834` (Scott Armstrong, Apache 2.0):
`reQuad`, `isUnit_of_isCoercive`, `norm_entry_le_of_mul_eq_one`, here in `RCLike` scalars with the
quadratic form written `re (star v ⬝ᵥ (A *ᵥ v))` and the lower bound in Mathlib's `PosSemidef`
form. Original additions: Cauchy–Schwarz for the dot product, the variational principle, the
`L²` bound of the inverse and
the energy estimates.
-/

@[expose] public section

open Finset RCLike
open scoped ComplexOrder

namespace Matrix

variable {ι ι' κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]


omit [DecidableEq ι] in
/-- `⟨v, v⟩ = ∑ ‖v i‖ ^ 2`. -/
theorem star_dotProduct_self_eq (v : ι → 𝕜) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp [dotProduct, RCLike.star_def, RCLike.conj_mul]

omit [DecidableEq ι] in
theorem re_star_dotProduct_self (v : ι → 𝕜) : re (star v ⬝ᵥ v) = ∑ i, ‖v i‖ ^ 2 := by
  rw [star_dotProduct_self_eq, ofReal_re]

/-- A matrix whose Hermitian part is at least `γ` has `γ ‖v‖² ≤ Re ⟨v, A v⟩`. -/
theorem mul_re_dotProduct_le_re_dotProduct_mulVec {A : Matrix ι ι 𝕜} {γ : ℝ}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef) (v : ι → 𝕜) :
    γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)) := by
  have h := hA.re_dotProduct_nonneg v
  have hstar : star v ⬝ᵥ (Aᴴ *ᵥ v) = star (star v ⬝ᵥ (A *ᵥ v)) := by
    rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, hstar, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, map_sub, map_add, RCLike.star_def, conj_re, re_ofReal_mul] at h
  linarith

/-- Adding `t` shifts the quadratic form by `Re t ‖v‖²`. -/
theorem re_dotProduct_add_smul_one_mulVec (A : Matrix ι ι 𝕜) (t : 𝕜) (v : ι → 𝕜) :
    re (star v ⬝ᵥ ((A + t • 1) *ᵥ v)) = re (star v ⬝ᵥ (A *ᵥ v)) + re t * re (star v ⬝ᵥ v) := by
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, map_add,
    star_dotProduct_self_eq, re_mul_ofReal, ofReal_re]

/-- A matrix with `γ ‖v‖² ≤ Re ⟨v, A v⟩`, `γ > 0`, is invertible. -/
theorem isUnit_of_mul_re_dotProduct_le {A : Matrix ι ι 𝕜} {γ : ℝ} (hγ : 0 < γ)
    (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) : IsUnit A := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w hvw
  have h := hA (v - w)
  rw [mulVec_sub, hvw, sub_self, dotProduct_zero, map_zero, re_star_dotProduct_self] at h
  have h0 : 0 ≤ ∑ i, ‖(v - w) i‖ ^ 2 := sum_nonneg fun i _ ↦ by positivity
  have hS : ∑ i, ‖(v - w) i‖ ^ 2 = 0 := by nlinarith
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1 hS i (mem_univ i)
  simpa [sub_eq_zero] using this

/-- **Entries of a right inverse.** If `c ‖v‖² ≤ Re ⟨v, A v⟩` with `c > 0` and `A * B = 1`, then
`‖B x y‖ ≤ c⁻¹`. -/
theorem norm_apply_le_inv_of_mul_eq_one {A B : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) (hAB : A * B = 1) (x y : ι) :
    ‖B x y‖ ≤ c⁻¹ := by
  set u : ι → 𝕜 := fun i ↦ B i y with hu
  have hAu : A *ᵥ u = Pi.single y 1 := by
    funext i
    have := congrFun (congrFun hAB i) y
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [mulVec, dotProduct, hu, Pi.single_apply]
    exact this
  have h := hA u
  rw [hAu, re_star_dotProduct_self, dotProduct_single, mul_one, Pi.star_apply, RCLike.star_def,
    conj_re] at h
  set S := ∑ i, ‖u i‖ ^ 2
  have hx : ‖u x‖ ^ 2 ≤ S :=
    single_le_sum (f := fun i ↦ ‖u i‖ ^ 2) (fun _ _ ↦ by positivity) (mem_univ x)
  have hy : ‖u y‖ ^ 2 ≤ S :=
    single_le_sum (f := fun i ↦ ‖u i‖ ^ 2) (fun _ _ ↦ by positivity) (mem_univ y)
  have hre : re (u y) ≤ ‖u y‖ := re_le_norm _
  have hy1 : c * ‖u y‖ ≤ 1 := by
    rcases (norm_nonneg (u y)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact zero_le_one
    · nlinarith
  have hS : S ≤ c⁻¹ ^ 2 := by
    have hcy : ‖u y‖ ≤ c⁻¹ := calc
      ‖u y‖ = c⁻¹ * (c * ‖u y‖) := by field_simp
      _ ≤ c⁻¹ * 1 := by gcongr
      _ = c⁻¹ := mul_one _
    have : c * S ≤ c⁻¹ := by linarith
    calc S = c⁻¹ * (c * S) := by field_simp
      _ ≤ c⁻¹ * c⁻¹ := by gcongr
      _ = c⁻¹ ^ 2 := (sq _).symm
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (inv_pos.2 hc).le two_ne_zero).1 (hx.trans hS)

/-- **Entries of the inverse.** If `c ‖v‖² ≤ Re ⟨v, A v⟩` with `c > 0`, then `‖A⁻¹ x y‖ ≤ c⁻¹`. -/
theorem norm_inv_apply_le_inv {A : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) (x y : ι) : ‖A⁻¹ x y‖ ≤ c⁻¹ :=
  norm_apply_le_inv_of_mul_eq_one hc hA
    (mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 (isUnit_of_mul_re_dotProduct_le hc hA))) x y

/-- A matrix with `γ ‖v‖² ≤ Re ⟨v, A v⟩` is invertible after adding `t` with `0 < γ + Re t`. -/
theorem isUnit_add_smul_one_of_mul_re_dotProduct_le {A : Matrix ι ι 𝕜} {γ : ℝ}
    (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) {t : 𝕜} (ht : 0 < γ + re t) :
    IsUnit (A + t • 1) :=
  isUnit_of_mul_re_dotProduct_le ht fun v ↦ by
    rw [re_dotProduct_add_smul_one_mulVec, add_mul]
    linarith [hA v]

/-- A matrix whose Hermitian part is at least `γ` is invertible after adding `t` with
`0 < γ + Re t`. -/
theorem isUnit_add_smul_one_of_posSemidef {A : Matrix ι ι 𝕜} {γ : ℝ}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef) {t : 𝕜} (ht : 0 < γ + re t) :
    IsUnit (A + t • 1) :=
  isUnit_add_smul_one_of_mul_re_dotProduct_le (mul_re_dotProduct_le_re_dotProduct_mulVec hA) ht

omit [Fintype ι] in
/-- The lower bound of the Hermitian part passes to submatrices along injective maps. -/
theorem posSemidef_submatrix_add_conjTranspose_sub [DecidableEq ι'] {A : Matrix ι ι 𝕜} {c : 𝕜}
    (hA : (A + Aᴴ - c • 1).PosSemidef) {e : ι' → ι} (he : Function.Injective e) :
    (A.submatrix e e + (A.submatrix e e)ᴴ - c • 1).PosSemidef := by
  have heq : (A + Aᴴ - c • 1).submatrix e e = A.submatrix e e + (A.submatrix e e)ᴴ - c • 1 := by
    ext a b
    simp only [submatrix_apply, Matrix.sub_apply, Matrix.add_apply, conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, he.eq_iff]
  rw [← heq]
  exact hA.submatrix e

/-! ### Cauchy–Schwarz and `L²` bounds of the inverse -/

omit [DecidableEq ι] in
theorem re_star_dotProduct_nonneg (v : ι → 𝕜) : 0 ≤ re (star v ⬝ᵥ v) :=
  re_star_dotProduct_self v ▸ sum_nonneg fun i _ ↦ by positivity

omit [DecidableEq ι] in
/-- `‖p + q‖² ≤ 2 ‖p‖² + 2 ‖q‖²`. -/
theorem re_star_dotProduct_add_le (p q : ι → 𝕜) :
    re (star (p + q) ⬝ᵥ (p + q)) ≤ 2 * re (star p ⬝ᵥ p) + 2 * re (star q ⬝ᵥ q) := by
  rw [re_star_dotProduct_self, re_star_dotProduct_self, re_star_dotProduct_self, mul_sum,
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have h := norm_add_le (p i) (q i)
  simp only [Pi.add_apply]
  nlinarith [norm_nonneg (p i + q i), norm_nonneg (p i), norm_nonneg (q i),
    sq_nonneg (‖p i‖ - ‖q i‖)]

omit [DecidableEq ι] in
/-- The triangle inequality: `‖p + q‖ ≤ ‖p‖ + ‖q‖`. -/
theorem sqrt_re_star_dotProduct_add_le (p q : ι → 𝕜) :
    Real.sqrt (re (star (p + q) ⬝ᵥ (p + q))) ≤
      Real.sqrt (re (star p ⬝ᵥ p)) + Real.sqrt (re (star q ⬝ᵥ q)) := by
  have key : ∀ v : ι → 𝕜,
      Real.sqrt (re (star v ⬝ᵥ v)) = ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 ι)‖ := fun v ↦ by
    rw [EuclideanSpace.norm_eq, re_star_dotProduct_self]
  rw [key, key, key, WithLp.toLp_add]
  exact norm_add_le _ _

omit [DecidableEq ι] in
/-- **Cauchy–Schwarz** for the dot product: `‖⟨u, v⟩‖ ≤ ‖u‖ ‖v‖`. -/
theorem norm_star_dotProduct_le (u v : ι → 𝕜) :
    ‖star u ⬝ᵥ v‖ ≤ Real.sqrt (re (star u ⬝ᵥ u)) * Real.sqrt (re (star v ⬝ᵥ v)) := by
  rw [re_star_dotProduct_self, re_star_dotProduct_self]
  calc ‖star u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
        rw [Pi.star_apply, norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

omit [Fintype ι] [DecidableEq ι] in
/-- From `c a² ≤ a b`, `a, b ≥ 0`, `c > 0`: `a ≤ c⁻¹ b`. -/
theorem le_inv_mul_of_mul_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : c * a ^ 2 ≤ a * b) : a ≤ c⁻¹ * b := by
  rcases ha.eq_or_lt with rfl | ha'
  · positivity
  · rw [le_inv_mul_iff₀ hc]
    nlinarith

/-- **The `L²` bound of the inverse**: if `c ‖v‖² ≤ Re ⟨v, A v⟩` with `c > 0`, then
`‖A⁻¹ v‖² ≤ c⁻² ‖v‖²`. -/
theorem re_star_dotProduct_inv_mulVec_le {A : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) (v : ι → 𝕜) :
    re (star (A⁻¹ *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ v)) ≤ c⁻¹ ^ 2 * re (star v ⬝ᵥ v) := by
  set u := A⁻¹ *ᵥ v
  have hAu : A *ᵥ u = v := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1
      (isUnit_of_mul_re_dotProduct_le hc hA)), one_mulVec]
  have hu0 := re_star_dotProduct_self u ▸ sum_nonneg fun i _ ↦ by positivity
  have hv0 := re_star_dotProduct_self v ▸ sum_nonneg fun i _ ↦ by positivity
  have h : c * re (star u ⬝ᵥ u) ≤ Real.sqrt (re (star u ⬝ᵥ u)) * Real.sqrt (re (star v ⬝ᵥ v)) :=
    (hA u).trans ((re_le_norm _).trans (by rw [hAu]; exact norm_star_dotProduct_le u v))
  have h' : c * Real.sqrt (re (star u ⬝ᵥ u)) ^ 2 ≤
      Real.sqrt (re (star u ⬝ᵥ u)) * Real.sqrt (re (star v ⬝ᵥ v)) := by
    rwa [Real.sq_sqrt hu0]
  have := le_inv_mul_of_mul_sq_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hc h'
  calc re (star u ⬝ᵥ u) = Real.sqrt (re (star u ⬝ᵥ u)) ^ 2 := (Real.sq_sqrt hu0).symm
    _ ≤ (c⁻¹ * Real.sqrt (re (star v ⬝ᵥ v))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
    _ = c⁻¹ ^ 2 * re (star v ⬝ᵥ v) := by rw [mul_pow, Real.sq_sqrt hv0]

/-! ### Energy estimates -/

omit [DecidableEq ι] in
/-- `⟨u, Dᴴ w⟩ = ⟨D u, w⟩`. -/
theorem star_dotProduct_conjTranspose_mulVec [Fintype κ] (D : Matrix κ ι 𝕜) (u : ι → 𝕜)
    (w : κ → 𝕜) : star u ⬝ᵥ (Dᴴ *ᵥ w) = star (D *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

/-- **Energy estimate for the derivative of the Green's function.** If `c ‖u‖² ≤ Re ⟨u, A u⟩`,
`c > 0`, and `‖D u‖² ≤ Re ⟨u, A u⟩` for every `u`, then `‖D A⁻¹ v‖² ≤ c⁻¹ ‖v‖²`. -/
theorem re_star_dotProduct_mulVec_inv_mulVec_le [Fintype κ] {A : Matrix ι ι 𝕜}
    {D : Matrix κ ι 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hD : ∀ u, re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u)) ≤ re (star u ⬝ᵥ (A *ᵥ u))) (v : ι → 𝕜) :
    re (star (D *ᵥ (A⁻¹ *ᵥ v)) ⬝ᵥ (D *ᵥ (A⁻¹ *ᵥ v))) ≤ c⁻¹ * re (star v ⬝ᵥ v) := by
  set u := A⁻¹ *ᵥ v
  have hAu : A *ᵥ u = v := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1
      (isUnit_of_mul_re_dotProduct_le hc hA)), one_mulVec]
  have hu0 := re_star_dotProduct_self u ▸ sum_nonneg fun i _ ↦ by positivity
  have hv0 := re_star_dotProduct_self v ▸ sum_nonneg fun i _ ↦ by positivity
  have hsq : Real.sqrt (re (star u ⬝ᵥ u)) ≤ c⁻¹ * Real.sqrt (re (star v ⬝ᵥ v)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ c⁻¹), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (re_star_dotProduct_inv_mulVec_le hc hA v)
  calc re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u)) ≤ re (star u ⬝ᵥ (A *ᵥ u)) := hD u
    _ ≤ Real.sqrt (re (star u ⬝ᵥ u)) * Real.sqrt (re (star v ⬝ᵥ v)) :=
        (re_le_norm _).trans (hAu ▸ norm_star_dotProduct_le u v)
    _ ≤ c⁻¹ * Real.sqrt (re (star v ⬝ᵥ v)) * Real.sqrt (re (star v ⬝ᵥ v)) :=
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    _ = c⁻¹ * re (star v ⬝ᵥ v) := by rw [mul_assoc, Real.mul_self_sqrt hv0]

/-- **Energy estimate for the Green's function of a divergence.** If `c ‖u‖² ≤ Re ⟨u, A u⟩`,
`c > 0`, and `‖D u‖² ≤ Re ⟨u, A u⟩` for every `u`, then `‖D A⁻¹ Dᴴ w‖² ≤ ‖w‖²`. -/
theorem re_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le [Fintype κ]
    {A : Matrix ι ι 𝕜} {D : Matrix κ ι 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hD : ∀ u, re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u)) ≤ re (star u ⬝ᵥ (A *ᵥ u))) (w : κ → 𝕜) :
    re (star (D *ᵥ (A⁻¹ *ᵥ (Dᴴ *ᵥ w))) ⬝ᵥ (D *ᵥ (A⁻¹ *ᵥ (Dᴴ *ᵥ w)))) ≤ re (star w ⬝ᵥ w) := by
  set u := A⁻¹ *ᵥ (Dᴴ *ᵥ w)
  have hAu : A *ᵥ u = Dᴴ *ᵥ w := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1
      (isUnit_of_mul_re_dotProduct_le hc hA)), one_mulVec]
  have hDu0 := re_star_dotProduct_self (D *ᵥ u) ▸ sum_nonneg fun i _ ↦ by positivity
  have hw0 := re_star_dotProduct_self w ▸ sum_nonneg fun i _ ↦ by positivity
  have h : re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u)) ≤
      Real.sqrt (re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u))) * Real.sqrt (re (star w ⬝ᵥ w)) :=
    (hD u).trans ((re_le_norm _).trans (by
      rw [hAu, star_dotProduct_conjTranspose_mulVec]
      exact norm_star_dotProduct_le (D *ᵥ u) w))
  have h' : 1 * Real.sqrt (re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u))) ^ 2 ≤
      Real.sqrt (re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u))) * Real.sqrt (re (star w ⬝ᵥ w)) := by
    rwa [one_mul, Real.sq_sqrt hDu0]
  have := le_inv_mul_of_mul_sq_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) one_pos h'
  rw [inv_one, one_mul] at this
  calc re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u)) = Real.sqrt (re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u))) ^ 2 :=
        (Real.sq_sqrt hDu0).symm
    _ ≤ Real.sqrt (re (star w ⬝ᵥ w)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
    _ = re (star w ⬝ᵥ w) := Real.sq_sqrt hw0

/-- **Energy estimate for the Green's function of a divergence, undifferentiated.** If
`c ‖u‖² ≤ Re ⟨u, A u⟩`, `c > 0`, and `‖D u‖² ≤ Re ⟨u, A u⟩` for every `u`, then
`‖A⁻¹ Dᴴ w‖² ≤ c⁻¹ ‖w‖²`. -/
theorem re_star_dotProduct_inv_mulVec_conjTranspose_mulVec_le [Fintype κ] {A : Matrix ι ι 𝕜}
    {D : Matrix κ ι 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hD : ∀ u, re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u)) ≤ re (star u ⬝ᵥ (A *ᵥ u))) (w : κ → 𝕜) :
    re (star (A⁻¹ *ᵥ (Dᴴ *ᵥ w)) ⬝ᵥ (A⁻¹ *ᵥ (Dᴴ *ᵥ w))) ≤ c⁻¹ * re (star w ⬝ᵥ w) := by
  set u := A⁻¹ *ᵥ (Dᴴ *ᵥ w)
  have hAu : A *ᵥ u = Dᴴ *ᵥ w := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1
      (isUnit_of_mul_re_dotProduct_le hc hA)), one_mulVec]
  have hw0 := re_star_dotProduct_self w ▸ sum_nonneg fun i _ ↦ by positivity
  have hDu := re_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le hc hA hD w
  have hDu0 := re_star_dotProduct_self (D *ᵥ u) ▸ sum_nonneg fun i _ ↦ by positivity
  have hsq : Real.sqrt (re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u))) ≤ Real.sqrt (re (star w ⬝ᵥ w)) :=
    Real.sqrt_le_sqrt hDu
  have h : c * re (star u ⬝ᵥ u) ≤ re (star w ⬝ᵥ w) := by
    calc c * re (star u ⬝ᵥ u) ≤ re (star u ⬝ᵥ (A *ᵥ u)) := hA u
      _ ≤ Real.sqrt (re (star (D *ᵥ u) ⬝ᵥ (D *ᵥ u))) * Real.sqrt (re (star w ⬝ᵥ w)) := by
          refine (re_le_norm _).trans ?_
          rw [hAu, star_dotProduct_conjTranspose_mulVec]
          exact norm_star_dotProduct_le (D *ᵥ u) w
      _ ≤ Real.sqrt (re (star w ⬝ᵥ w)) * Real.sqrt (re (star w ⬝ᵥ w)) :=
          mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
      _ = re (star w ⬝ᵥ w) := Real.mul_self_sqrt hw0
  rw [← le_div_iff₀' hc, div_eq_inv_mul] at h
  exact h

/-- **The variational principle for the inverse**: if `B` is Hermitian, invertible, with
nonnegative quadratic form, then `2 Re ⟨χ, f⟩ - Re ⟨χ, B χ⟩ ≤ Re ⟨f, B⁻¹ f⟩` for every `χ`
(`0 ≤ Re ⟨χ - B⁻¹ f, B (χ - B⁻¹ f)⟩`). -/
theorem two_mul_re_dotProduct_sub_le_re_dotProduct_inv_mulVec {B : Matrix ι ι 𝕜}
    (hH : B.IsHermitian) (hpos : ∀ v, 0 ≤ re (star v ⬝ᵥ (B *ᵥ v))) (hB : IsUnit B)
    (χ f : ι → 𝕜) :
    2 * re (star χ ⬝ᵥ f) - re (star χ ⬝ᵥ (B *ᵥ χ)) ≤ re (star f ⬝ᵥ (B⁻¹ *ᵥ f)) := by
  set g := B⁻¹ *ᵥ f
  have hBg : B *ᵥ g = f := by
    rw [mulVec_mulVec, mul_nonsing_inv B ((isUnit_iff_isUnit_det B).1 hB), one_mulVec]
  clear_value g
  have h0 := hpos (χ - g)
  have hgB : star g ⬝ᵥ (B *ᵥ χ) = star (star χ ⬝ᵥ f) := by
    have h1 : star g ᵥ* B = star f := by
      rw [← hBg, star_mulVec, hH.eq]
    rw [dotProduct_mulVec, h1, star_dotProduct]
  have hgf : re (star g ⬝ᵥ f) = re (star f ⬝ᵥ g) := by
    rw [star_dotProduct, RCLike.star_def, conj_re]
  rw [mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hBg, hgB] at h0
  simp only [map_sub, RCLike.star_def, conj_re] at h0
  linarith

/-- **Inverting a bound of the quadratic form**: if `B` is Hermitian, invertible, with nonnegative
quadratic form, and `P Re ⟨v, B v⟩ ≤ Λ ‖v‖²` for every `v` (`0 < P`, `0 < Λ`), then
`P ‖f‖² ≤ Λ Re ⟨f, B⁻¹ f⟩`: `B ≤ Λ / P` gives `B⁻¹ ≥ P / Λ`. -/
theorem mul_re_dotProduct_le_mul_re_dotProduct_inv_mulVec {B : Matrix ι ι 𝕜}
    (hH : B.IsHermitian) (hpos : ∀ v, 0 ≤ re (star v ⬝ᵥ (B *ᵥ v))) (hB : IsUnit B) {P Λ : ℝ}
    (hP : 0 < P) (hΛ : 0 < Λ) (hle : ∀ v, P * re (star v ⬝ᵥ (B *ᵥ v)) ≤ Λ * re (star v ⬝ᵥ v))
    (f : ι → 𝕜) :
    P * re (star f ⬝ᵥ f) ≤ Λ * re (star f ⬝ᵥ (B⁻¹ *ᵥ f)) := by
  set t : ℝ := P / Λ
  have ht : t * Λ = P := div_mul_cancel₀ _ hΛ.ne'
  have ht0 : 0 ≤ t := by positivity
  have hvar := two_mul_re_dotProduct_sub_le_re_dotProduct_inv_mulVec hH hpos hB
    ((t : 𝕜) • f) f
  simp only [star_smul, RCLike.star_def, conj_ofReal, smul_dotProduct, mulVec_smul,
    dotProduct_smul, smul_eq_mul, re_ofReal_mul] at hvar
  have hB' := mul_le_mul_of_nonneg_left (hle f) ht0
  rw [← ht] at hB' ⊢
  have hf := re_star_dotProduct_nonneg f
  nlinarith [mul_le_mul_of_nonneg_left hvar hΛ.le]

/-- A real matrix with `γ ‖v‖² ≤ ⟨v, A v⟩` has `A + Aᴴ - 2 γ` positive semidefinite. -/
theorem posSemidef_add_conjTranspose_sub_of_mul_dotProduct_le {A : Matrix ι ι ℝ} {γ : ℝ}
    (hA : ∀ v, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    (A + Aᴴ - ((2 * γ : ℝ) : ℝ) • 1).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      transpose_sub, transpose_add, transpose_transpose, transpose_smul, transpose_one, add_comm]
  · have h2 : v ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, conjTranspose_eq_transpose_of_trivial, h2, smul_eq_mul]
    have := hA v
    linarith

end Matrix
