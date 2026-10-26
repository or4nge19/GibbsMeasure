/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.Ring.Periodic

/-!
# Derivatives of periodic functions

Translation commutes with differentiation, including the zero value of `deriv` at points where
the derivative does not exist. Thus periodicity passes to all iterated derivatives without
regularity assumptions.
-/

@[expose] public section

namespace Function.Periodic

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {f : 𝕜 → E} {c : 𝕜}

/-- The derivative of a periodic function has the same period. -/
protected theorem deriv (hf : Periodic f c) : Periodic (deriv f) c := by
  intro x
  rw [← deriv_comp_add_const]
  exact congrArg (fun g ↦ deriv g x) (funext hf)

/-- Every iterated derivative of a periodic function has the same period. -/
protected theorem iteratedDeriv (hf : Periodic f c) (n : ℕ) :
    Periodic (iteratedDeriv n f) c := by
  intro x
  rw [← congrFun (iteratedDeriv_comp_add_const (n := n) (f := f) (s := c)) x]
  exact congrArg (fun g ↦ iteratedDeriv n g x) (funext hf)

end Function.Periodic
