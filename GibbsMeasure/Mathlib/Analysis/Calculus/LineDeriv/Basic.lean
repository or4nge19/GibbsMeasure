/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Additivity of the line derivative in the direction

* `lineDeriv_add_of_differentiableAt`: if `(s, t) ↦ f (x + s v + t w)` is differentiable at `0`,
  then `lineDeriv 𝕜 f x (v + w) = lineDeriv 𝕜 f x v + lineDeriv 𝕜 f x w`. The space `E` carries
  no norm (a product over an infinite index, say): only the plane spanned by `v` and `w` is
  differentiated. With `lineDeriv_smul`, the line derivative is linear in the direction whenever
  `f` is differentiable along every such plane.
-/

@[expose] public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [AddCommGroup E] [Module 𝕜 E]

/-- **The line derivative is additive in the direction** along a plane on which `f` is
differentiable: if `(s, t) ↦ f (x + s v + t w)` is differentiable at `0`, then
`lineDeriv 𝕜 f x (v + w) = lineDeriv 𝕜 f x v + lineDeriv 𝕜 f x w`. -/
theorem lineDeriv_add_of_differentiableAt {f : E → F} {x v w : E}
    (h : DifferentiableAt 𝕜 (fun p : 𝕜 × 𝕜 ↦ f (x + p.1 • v + p.2 • w)) 0) :
    lineDeriv 𝕜 f x (v + w) = lineDeriv 𝕜 f x v + lineDeriv 𝕜 f x w := by
  have key (a b : 𝕜) : HasDerivAt (fun t : 𝕜 ↦ f (x + (t * a) • v + (t * b) • w))
      (fderiv 𝕜 (fun p : 𝕜 × 𝕜 ↦ f (x + p.1 • v + p.2 • w)) 0 (a, b)) 0 :=
    h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : 𝕜)
      ((hasDerivAt_mul_const a).prodMk (hasDerivAt_mul_const b)) (Prod.ext (by simp) (by simp))
  have e (a b : 𝕜) (u : E) (hu : u = a • v + b • w) :
      (fun t : 𝕜 ↦ f (x + t • u)) = fun t ↦ f (x + (t * a) • v + (t * b) • w) := by
    funext t
    rw [hu, smul_add, mul_smul, mul_smul, add_assoc]
  simp only [lineDeriv]
  rw [e 1 1 (v + w) (by simp), e 1 0 v (by simp), e 0 1 w (by simp), (key 1 1).deriv,
    (key 1 0).deriv, (key 0 1).deriv, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
