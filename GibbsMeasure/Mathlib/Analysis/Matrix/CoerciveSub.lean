/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted
public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreen

/-!
# A weighted lower bound absorbs a small Hermitian form

If `0 < C`, `C e ≤ 1/2`, `∑ Γ_i ‖v_i‖² ≤ C Re ⟨v, M v⟩` and `‖⟨v, Ξ v⟩‖ ≤ e ∑ Γ_i ‖v_i‖²`, then
`∑ Γ_i ‖v_i‖² ≤ 2 C Re ⟨v, (M - Ξ) v⟩`; with `Γ > 0` and `M`, `Ξ` Hermitian, `M - Ξ` is `PosDef`.

On a real subspace, a one-sided relative bound with `C e < 1` suffices to control the
constrained Green operator between the reciprocal weighted norms.
-/

@[expose] public section

open Finset
open scoped ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

theorem sum_mul_norm_sq_le_two_mul_re_sub_of_norm_star_dotProduct_le {M Ξ : Matrix n n 𝕜}
    {Γ : n → ℝ} (hΓ : ∀ i, 0 ≤ Γ i) {C e : ℝ} (hC : 0 < C) (he : C * e ≤ 1 / 2) (v : n → 𝕜)
    (h : ∑ i, Γ i * ‖v i‖ ^ 2 ≤ C * RCLike.re (star v ⬝ᵥ (M *ᵥ v)))
    (hf : ‖star v ⬝ᵥ (Ξ *ᵥ v)‖ ≤ e * ∑ i, Γ i * ‖v i‖ ^ 2) :
    ∑ i, Γ i * ‖v i‖ ^ 2 ≤ 2 * C * RCLike.re (star v ⬝ᵥ ((M - Ξ) *ᵥ v)) := by
  have hS : 0 ≤ ∑ i, Γ i * ‖v i‖ ^ 2 := sum_nonneg fun i _ ↦ mul_nonneg (hΓ i) (sq_nonneg _)
  have h4 : RCLike.re (star v ⬝ᵥ (Ξ *ᵥ v)) ≤ e * ∑ i, Γ i * ‖v i‖ ^ 2 :=
    (RCLike.re_le_norm _).trans hf
  have h5 := mul_le_mul_of_nonneg_left h4 hC.le
  have h6 : C * (e * ∑ i, Γ i * ‖v i‖ ^ 2) ≤ 1 / 2 * ∑ i, Γ i * ‖v i‖ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hS
  rw [sub_mulVec, dotProduct_sub, map_sub, mul_sub]
  linarith

theorem IsHermitian.posDef_sub_of_sum_mul_norm_sq_le_of_norm_star_dotProduct_le
    {M Ξ : Matrix n n 𝕜} (hM : M.IsHermitian) (hΞ : Ξ.IsHermitian) {Γ : n → ℝ}
    (hΓ : ∀ i, 0 < Γ i) {C e : ℝ} (hC : 0 < C) (he : C * e ≤ 1 / 2)
    (h : ∀ v : n → 𝕜, ∑ i, Γ i * ‖v i‖ ^ 2 ≤ C * RCLike.re (star v ⬝ᵥ (M *ᵥ v)))
    (hf : ∀ v : n → 𝕜, ‖star v ⬝ᵥ (Ξ *ᵥ v)‖ ≤ e * ∑ i, Γ i * ‖v i‖ ^ 2) :
    (M - Ξ).PosDef := by
  have h2C : 0 < 2 * C := mul_pos two_pos hC
  refine (hM.sub hΞ).posDef_of_sum_mul_norm_sq_le (Γ := fun i ↦ (2 * C)⁻¹ * Γ i)
    (fun i ↦ mul_pos (inv_pos.2 h2C) (hΓ i)) fun v ↦ ?_
  have key := sum_mul_norm_sq_le_two_mul_re_sub_of_norm_star_dotProduct_le
    (fun i ↦ (hΓ i).le) hC he v (h v) (hf v)
  have e1 : ∑ i, (2 * C)⁻¹ * Γ i * ‖v i‖ ^ 2 = (2 * C)⁻¹ * ∑ i, Γ i * ‖v i‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [e1]
  calc (2 * C)⁻¹ * ∑ i, Γ i * ‖v i‖ ^ 2 ≤
        (2 * C)⁻¹ * (2 * C * RCLike.re (star v ⬝ᵥ ((M - Ξ) *ᵥ v))) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.2 h2C.le)
    _ = RCLike.re (star v ⬝ᵥ ((M - Ξ) *ᵥ v)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2C.ne', one_mul]

/-- The weighted bound for a constrained inverse, with a one-sided perturbation.
Only the quadratic forms on the constraint space enter. The perturbation need not
preserve that space or be Hermitian. -/
theorem exists_isPosOn_and_sum_mul_norm_constrainedGreen_sq_le [DecidableEq n]
    (K : Submodule ℝ (EuclideanSpace 𝕜 n)) {M Ξ : Matrix n n 𝕜}
    {Γ : n → ℝ} (hΓ : ∀ i, 0 < Γ i) {C e : ℝ} (hC : 0 < C) (he : C * e < 1)
    (h : ∀ v ∈ K, ∑ i, Γ i * ‖v i‖ ^ 2 ≤ C * RCLike.re (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)))
    (hf : ∀ v ∈ K, RCLike.re (star v.ofLp ⬝ᵥ (Ξ *ᵥ v.ofLp)) ≤ e * ∑ i, Γ i * ‖v i‖ ^ 2) :
    ∃ hp : K.IsPosOn ((M - Ξ).toEuclideanLin.restrictScalars ℝ),
      ∀ f : EuclideanSpace 𝕜 n,
        let u : EuclideanSpace 𝕜 n :=
          K.constrainedGreen ((M - Ξ).toEuclideanLin.restrictScalars ℝ) hp f
        ∑ i, Γ i * ‖u i‖ ^ 2 ≤ (C / (1 - C * e)) ^ 2 * ∑ i, ‖f i‖ ^ 2 / Γ i := by
  let T := (M - Ξ).toEuclideanLin.restrictScalars ℝ
  let B := C / (1 - C * e)
  have he' : 0 < 1 - C * e := sub_pos.mpr he
  have hB : 0 < B := div_pos hC he'
  have hinner (x y : EuclideanSpace 𝕜 n) :
      inner ℝ x y = RCLike.re (star x.ofLp ⬝ᵥ y.ofLp) := by
    change inner ℝ x y = (RCLike.reLm : 𝕜 →ₗ[ℝ] ℝ) (star x.ofLp ⬝ᵥ y.ofLp)
    rw [dotProduct, map_sum]
    simp only [PiLp.inner_apply, real_inner_eq_re_inner 𝕜, RCLike.inner_apply,
      RCLike.reLm_coe, Pi.star_apply, RCLike.star_def, mul_comm]
  have hbound (v : EuclideanSpace 𝕜 n) (hv : v ∈ K) :
      ∑ i, Γ i * ‖v i‖ ^ 2 ≤ B * inner ℝ v (T v) := by
    rw [hinner]
    change _ ≤ C / (1 - C * e) * RCLike.re (star v.ofLp ⬝ᵥ ((M - Ξ) *ᵥ v.ofLp))
    rw [div_mul_eq_mul_div, le_div_iff₀ he', sub_mulVec, dotProduct_sub, map_sub]
    linarith only [h v hv, mul_le_mul_of_nonneg_left (hf v hv) hC.le]
  have hp : K.IsPosOn T := by
    intro v hv hne
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 :=
      Function.ne_iff.1 (show v.ofLp ≠ 0 from fun e ↦ hne (by ext j; exact congrFun e j))
    have hx : 0 < ∑ j, Γ j * ‖v j‖ ^ 2 :=
      sum_pos' (fun j _ ↦ mul_nonneg (hΓ j).le (sq_nonneg _))
        ⟨i, mem_univ _, mul_pos (hΓ i) (sq_pos_of_pos (norm_pos_iff.2 hi))⟩
    exact pos_of_mul_pos_right (hx.trans_le (hbound v hv)) hB.le
  refine ⟨hp, fun f ↦ ?_⟩
  let u := K.constrainedGreen T hp f
  let X := ∑ i, Γ i * ‖(u : EuclideanSpace 𝕜 n) i‖ ^ 2
  let F := ∑ i, ‖f i‖ ^ 2 / Γ i
  have hX : 0 ≤ X := sum_nonneg fun i _ ↦ mul_nonneg (hΓ i).le (sq_nonneg _)
  have hF : 0 ≤ F := sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hΓ i).le
  have hu := hbound u u.property
  have hweak : inner ℝ (u : EuclideanSpace 𝕜 n) (T u) = inner ℝ (u : EuclideanSpace 𝕜 n) f :=
    Submodule.inner_apply_constrainedGreen hp u.property f
  rw [hweak, hinner] at hu
  have hx : X ≤ B * (Real.sqrt X * Real.sqrt F) :=
    hu.trans (mul_le_mul_of_nonneg_left ((RCLike.re_le_norm _).trans
      ((norm_star_dotProduct_le_sum _ _).trans (sum_norm_mul_norm_le_sqrt_mul_sqrt hΓ _ _))) hB.le)
  change X ≤ B ^ 2 * F
  rcases hX.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have hle : Real.sqrt X ≤ B * Real.sqrt F := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr h0)
    rw [Real.mul_self_sqrt hX]
    exact hx.trans_eq (by ring)
  simpa only [Real.sq_sqrt hX, mul_pow, Real.sq_sqrt hF] using
    pow_le_pow_left₀ (Real.sqrt_nonneg X) hle 2

end Matrix

/-- info: 'Matrix.sum_mul_norm_sq_le_two_mul_re_sub_of_norm_star_dotProduct_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_mul_norm_sq_le_two_mul_re_sub_of_norm_star_dotProduct_le

/-- info: 'Matrix.IsHermitian.posDef_sub_of_sum_mul_norm_sq_le_of_norm_star_dotProduct_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsHermitian.posDef_sub_of_sum_mul_norm_sq_le_of_norm_star_dotProduct_le
