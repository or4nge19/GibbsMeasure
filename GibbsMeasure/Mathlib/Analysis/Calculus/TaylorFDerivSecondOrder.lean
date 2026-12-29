/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.TaylorFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Taylor's theorem to second order along a segment, from the diagonal of the second derivative

* `norm_sub_sub_fderiv_zero_apply_le_of_norm_fderiv_fderiv_apply_le`:
  `‖g x - g 0 - g′(0) x‖ ≤ K / 2` from `‖g″(t x)(x, x)‖ ≤ K` on the segment (only the diagonal
  value is read).
-/

@[expose] public section

open Set

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The quadratic Taylor bound along a segment from the diagonal of the second derivative**:
if `g` and `g′` are differentiable at the points `(t : 𝕜) • x`, `t ∈ [0, 1]`, and
`‖g″(t x)(x, x)‖ ≤ K` there, then `‖g x - g 0 - g′(0) x‖ ≤ K / 2`. -/
theorem norm_sub_sub_fderiv_zero_apply_le_of_norm_fderiv_fderiv_apply_le {g : E → F} {x : E}
    {K : ℝ} (hg : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt 𝕜 g ((t : 𝕜) • x))
    (hg₁ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt 𝕜 (fderiv 𝕜 g) ((t : 𝕜) • x))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv 𝕜 (fderiv 𝕜 g) ((t : 𝕜) • x) x x‖ ≤ K) :
    ‖g x - g 0 - fderiv 𝕜 g 0 x‖ ≤ K / 2 := by
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  have hIco {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  have hlin (w : F) (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : 𝕜) • w) w t := by
    have := (hasDerivAt_id t).smul_const w
    rw [one_smul] at this
    exact this
  have hθ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ fderiv 𝕜 g ((t : 𝕜) • x) x - fderiv 𝕜 g 0 x)
      (fderiv 𝕜 (fderiv 𝕜 g) ((t : 𝕜) • x) x x) t := fun t ht ↦ by
    have h := ((hg₁ t ht).hasFDerivAt.clm_apply (hasFDerivAt_const x _)).hasDerivAt_ofReal_smul
    exact (h.sub_const _).congr_deriv (by simp)
  have hθb : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv 𝕜 g ((t : 𝕜) • x) x - fderiv 𝕜 g 0 x‖ ≤ K * t := by
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun t : ℝ ↦ fderiv 𝕜 g ((t : 𝕜) • x) x - fderiv 𝕜 g 0 x)
      (B := fun t ↦ K * t) (B' := fun _ ↦ K)
      (fun t ht ↦ (hθ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hθ t (hIco ht)).hasDerivWithinAt) (by simp)
      (fun t ↦ ?_) (fun t ht ↦ hK t (hIco ht))
    · exact this
    · simpa using (hasDerivAt_id t).const_mul K
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ g ((t : 𝕜) • x) - g 0 - (t : 𝕜) • fderiv 𝕜 g 0 x)
      (fderiv 𝕜 g ((t : 𝕜) • x) x - fderiv 𝕜 g 0 x) t := fun t ht ↦
    (((hg t ht).hasFDerivAt.hasDerivAt_ofReal_smul).sub_const (g 0)).sub (hlin _ t)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t : ℝ ↦ g ((t : 𝕜) • x) - g 0 - (t : 𝕜) • fderiv 𝕜 g 0 x)
    (B := fun t ↦ K * t ^ 2 / 2) (B' := fun t ↦ K * t)
    (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ t (hIco ht)).hasDerivWithinAt) (by simp)
    (fun t ↦ ?_) (fun t ht ↦ hθb t (hIco ht)) (right_mem_Icc.2 zero_le_one)
  · simpa using h
  · have := ((hasDerivAt_pow 2 t).const_mul K).div_const 2
    convert this using 1
    push_cast
    ring

/-! ### Axiom guards -/

/-- info:
'norm_sub_sub_fderiv_zero_apply_le_of_norm_fderiv_fderiv_apply_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_sub_fderiv_zero_apply_le_of_norm_fderiv_fderiv_apply_le
