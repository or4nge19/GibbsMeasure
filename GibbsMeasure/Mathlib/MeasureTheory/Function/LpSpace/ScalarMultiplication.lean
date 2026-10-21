/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.Holder

/-!
# Multiplication by an essentially bounded function on `L^p`

For an essentially bounded measurable `m : α → 𝕜` (`MemLp m ∞ μ`), multiplication by `m` is a
bounded operator on `Lp 𝕜 p μ` (`MeasureTheory.Lp.mulOfMemLpTop`), with
`(mulOfMemLpTop m hm f) x = m x * f x` almost everywhere (`coeFn_mulOfMemLpTop`). It is
`ContinuousLinearMap.holderL` for the Hölder triple `(∞, p, p)` and the multiplication of `𝕜`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α 𝕜 : Type*} {m0 : MeasurableSpace α} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {μ : Measure α}

variable (p μ) in
/-- **Multiplication by an essentially bounded function** on `Lp 𝕜 p μ`. -/
noncomputable def mulOfMemLpTop (m : α → 𝕜) (hm : MemLp m ∞ μ) : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ :=
  (ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ p p (hm.toLp m)

theorem coeFn_mulOfMemLpTop (m : α → 𝕜) (hm : MemLp m ∞ μ) (f : Lp 𝕜 p μ) :
    mulOfMemLpTop p μ m hm f =ᵐ[μ] fun x ↦ m x * f x := by
  have h := (ContinuousLinearMap.mul 𝕜 𝕜).coeFn_holder (μ := μ) (p := ∞) (q := p) (r := p)
    (hm.toLp m) f
  filter_upwards [h, hm.coeFn_toLp] with x hx hm'
  rw [mulOfMemLpTop, ContinuousLinearMap.holderL_apply_apply, hx,
    ContinuousLinearMap.mul_apply', hm']

/-- A bounded strongly measurable function is essentially bounded. -/
theorem memLp_top_of_norm_le {m : α → 𝕜} (hm : AEStronglyMeasurable m μ) {C : ℝ}
    (hC : ∀ x, ‖m x‖ ≤ C) : MemLp m ∞ μ :=
  memLp_top_of_bound hm C (ae_of_all _ hC)

end MeasureTheory.Lp
