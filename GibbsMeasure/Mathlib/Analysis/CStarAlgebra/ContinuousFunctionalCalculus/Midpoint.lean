/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# The midpoint estimate for a self-adjoint element

In a unital C⋆-algebra `A`, a self-adjoint `a` with real spectrum in `[lo, hi]`, `0 < lo ≤ hi`,
is mapped by the affine change `a ↦ 1 - c⁻¹ a` at the midpoint `c = (lo + hi) / 2` into the ball of
radius `(hi - lo) / (hi + lo) < 1`:

* `IsSelfAdjoint.norm_one_sub_inv_smul_le`: `‖1 - c⁻¹ a‖ ≤ (hi - lo) / (hi + lo)`.

The proof writes `1 - c⁻¹ a` as `cfc (x ↦ 1 - c⁻¹ x) a` and bounds the function on the spectrum
(`norm_cfc_le`, isometric continuous functional calculus of the self-adjoint elements).

## Searches

Mathlib `d13f23b7` has `norm_cfc_le` and `norm_le_iff_le_algebraMap` (for `0 ≤ a`), and no
statement of this affine form.
-/

@[expose] public section

namespace IsSelfAdjoint

variable {A : Type*} [CStarAlgebra A]

/-- **The midpoint estimate** (e.g. YM3_main.tex L38506–38510): if `a` is self-adjoint with real
spectrum in `[lo, hi]`, `0 < lo ≤ hi`, then at the midpoint `c = (lo + hi) / 2`,
`‖1 - c⁻¹ a‖ ≤ (hi - lo) / (hi + lo)`. -/
theorem norm_one_sub_inv_smul_le {a : A} (ha : IsSelfAdjoint a) {lo hi : ℝ} (hlo : 0 < lo)
    (hle : lo ≤ hi) (hs : spectrum ℝ a ⊆ Set.Icc lo hi) :
    ‖1 - ((lo + hi) / 2)⁻¹ • a‖ ≤ (hi - lo) / (hi + lo) := by
  have hpos : 0 < lo + hi := by linarith
  have e : cfc (fun x : ℝ ↦ 1 - ((lo + hi) / 2)⁻¹ * x) a = 1 - ((lo + hi) / 2)⁻¹ • a := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ ((lo + hi) / 2)⁻¹ * x) a, cfc_const_one ℝ a,
      cfc_const_mul_id ((lo + hi) / 2)⁻¹ a]
  rw [← e]
  refine norm_cfc_le (div_nonneg (by linarith) (by linarith)) fun x hx ↦ ?_
  obtain ⟨h1, h2⟩ := hs hx
  have hne : lo + hi ≠ 0 := hpos.ne'
  have ex : 1 - ((lo + hi) / 2)⁻¹ * x = (lo + hi - 2 * x) / (lo + hi) := by
    field_simp
  rw [ex, Real.norm_eq_abs, abs_div, abs_of_pos hpos, add_comm hi lo]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hpos.le

end IsSelfAdjoint
