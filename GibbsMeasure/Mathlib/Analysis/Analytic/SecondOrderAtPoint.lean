/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.SecondOrderAt
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

/-!
# The second-order Taylor bound of a map analytic at a general point

`AnalyticAt.exists_norm_sub_sub_fderiv_le_sq_of_analyticAt`: a map `f` analytic at `x` satisfies
`‖f y - f x - f′(x) (y - x)‖ ≤ C ‖y - x‖²` on a ball about `x`, with `C ≥ 0`. It is the form at
`0` (`AnalyticAt.exists_norm_sub_sub_fderiv_le_sq`) for the translate `z ↦ f (x + z)`, whose
derivative at `0` is `f′(x)` (`fderiv_comp_add_left`). No bound of `f` on a ball is assumed.
-/

@[expose] public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}

/-- **The second-order Taylor bound at a general point of analyticity**: if `f` is analytic at
`x`, there are `C ≥ 0` and `r > 0` with `‖f y - f x - f′(x) (y - x)‖ ≤ C ‖y - x‖²` for
`‖y - x‖ < r`. -/
theorem AnalyticAt.exists_norm_sub_sub_fderiv_le_sq_of_analyticAt (hf : AnalyticAt 𝕜 f x) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
      ∀ y : E, ‖y - x‖ < r → ‖f y - f x - fderiv 𝕜 f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hg : AnalyticAt 𝕜 (fun z ↦ f (x + z)) 0 :=
    hf.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  obtain ⟨C, r, hC, hr, H⟩ := hg.exists_norm_sub_sub_fderiv_le_sq
  refine ⟨C, r, hC, hr, fun y hy ↦ ?_⟩
  have h := H (y - x) hy
  rwa [fderiv_comp_add_left, add_zero, add_sub_cancel] at h

/-- **Witness of the hypothesis at a map with a nonzero remainder**: the square `z ↦ z ²` on `𝕜`
is analytic at every point `x`, so the bound holds there (its remainder is `(y - x)²`). -/
theorem exists_norm_sq_sub_sq_sub_fderiv_le_sq (x : 𝕜) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ y : 𝕜, ‖y - x‖ < r →
      ‖y ^ 2 - x ^ 2 - fderiv 𝕜 (fun z : 𝕜 ↦ z ^ 2) x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 :=
  (show AnalyticAt 𝕜 (fun z : 𝕜 ↦ z ^ 2) x from
    analyticAt_id.pow 2).exists_norm_sub_sub_fderiv_le_sq_of_analyticAt
