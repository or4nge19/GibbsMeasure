/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.MultiplicationOperator

/-!
# Multiplication by an essentially bounded function on `L^p`

For an essentially bounded measurable `m : α → 𝕜` (`MemLp m ∞ μ`), multiplication by `m` is a
bounded operator on `Lp 𝕜 p μ` (`MeasureTheory.Lp.mulOfMemLpTop`), with
`(mulOfMemLpTop m hm f) x = m x * f x` almost everywhere (`coeFn_mulOfMemLpTop`). It is
`ContinuousLinearMap.holderL` for the Hölder triple `(∞, p, p)` and the multiplication of `𝕜`.

On a bounded continuous function `f` it is the multiplication operator `Lp.mulL` of the
operator field `x ↦ f x • id` (`mulL_mul_compLeftContinuousBounded`). Both are the Hölder
action `holderL μ ∞ p p` of an `L∞` class, `mulOfMemLpTop` for the scalar pairing of `𝕜`, `mulL`
for the evaluation pairing of `F →L[𝕜] F` restricted to bounded continuous fields: the primitive is
the multiplication by an essentially bounded (operator-valued) field, of which `mulL` is the
bounded continuous case and `mulOfMemLpTop` the scalar one.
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

section Continuous

open _root_.BoundedContinuousFunction

variable [TopologicalSpace α] [BorelSpace α] [SecondCountableTopology α]

/-- **The scalar multiplication operator of a bounded continuous function is `mulL`** of the
operator field `x ↦ f x • id` (`ContinuousLinearMap.mul 𝕜 𝕜 (f x)`). -/
theorem mulL_mul_compLeftContinuousBounded (f : α →ᵇ 𝕜) :
    mulL p μ ((ContinuousLinearMap.mul 𝕜 𝕜).compLeftContinuousBounded α f) =
      mulOfMemLpTop p μ f (_root_.BoundedContinuousFunction.memLp_top f) := by
  ext g : 1
  refine Lp.ext ((coeFn_mulL _ g).trans ((coeFn_mulOfMemLpTop _ _ g).trans ?_).symm)
  exact ae_of_all _ fun x ↦ rfl

end Continuous

end MeasureTheory.Lp
