/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Convolution

/-!
# Characters and convolution

Multiplying both convolution factors by an additive character multiplies their convolution
by the same character. The statement uses the original functions and arbitrary measures.
-/

@[expose] public section

open MeasureTheory
open scoped Convolution

namespace AddChar

/-- A common additive character factors out of convolution. No integrability premise is
needed: multiplication by a constant commutes with the total Bochner integral. -/
theorem mul_convolution_mul {G 𝕜 : Type*} [AddCommGroup G] [MeasurableSpace G] [RCLike 𝕜]
    (c : AddChar G 𝕜) (f g : G → 𝕜) (μ : Measure G) :
    (fun x ↦ c x * f x) ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] (fun x ↦ c x * g x) =
      fun x ↦ c x * (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] g) x := by
  funext x
  change (∫ y, c y * f y * (c (x - y) * g (x - y)) ∂μ) =
    c x * ∫ y, f y * g (x - y) ∂μ
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hc : c y * c (x - y) = c x := by
    rw [← c.map_add_eq_mul, add_sub_cancel]
  calc c y * f y * (c (x - y) * g (x - y)) =
        (c y * c (x - y)) * (f y * g (x - y)) := by ring
    _ = c x * (f y * g (x - y)) := by rw [hc]

end AddChar
