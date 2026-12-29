/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# An upper bound for the Gamma function on `(0, 1]`

`Real.Gamma_le_inv_of_le_one`: `Γ(x) ≤ x⁻¹` for `0 < x ≤ 1`, from the convexity of `Γ` on
`(0, ∞)` (`Real.convexOn_Gamma`) and `x Γ(x) = Γ(x + 1)`.
-/

@[expose] public section

open Set

namespace Real

/-- `Γ(x) ≤ x⁻¹` for `0 < x ≤ 1`: `x Γ(x) = Γ(x + 1) ≤ max (Γ 1) (Γ 2) = 1` by convexity. -/
theorem Gamma_le_inv_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Gamma x ≤ x⁻¹ := by
  have h1 : Gamma (x + 1) ≤ 1 := by
    have := ConvexOn.le_on_segment convexOn_Gamma (by norm_num : (1 : ℝ) ∈ Ioi 0)
      (by norm_num : (2 : ℝ) ∈ Ioi 0) (z := x + 1)
      (by rw [segment_eq_Icc (by norm_num)]; constructor <;> linarith)
    rwa [Gamma_one, Gamma_two, max_self] at this
  rw [Gamma_add_one hx0.ne'] at h1
  calc Gamma x = x⁻¹ * (x * Gamma x) := by field_simp
    _ ≤ x⁻¹ * 1 := by gcongr
    _ = x⁻¹ := mul_one _

end Real
