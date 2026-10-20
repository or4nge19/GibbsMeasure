/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Logic.Equiv.Basic

/-!
# Equivalences involving sigma types

This file stages small equivalences for dependent sigma types.

## Tags

equivalence, sigma type

Ported from ManyBody `ManyBody/ToMathlib/Logic/Equiv/Sigma.lean`
at `1a9977c0` (module patch `99c9a1fe`).
-/

@[expose] public section


namespace Equiv

/-- The fiber of a sigma type over a fixed index, as an equivalence with the corresponding
subtype of the total space. -/
def sigmaFiberSubtypeEquiv {ι : Type*} (β : ι → Type*) (i : ι) :
    β i ≃ {x : Sigma β // x.1 = i} where
  toFun b := ⟨⟨i, b⟩, rfl⟩
  invFun x := by
    rcases x with ⟨⟨j, b⟩, h⟩
    subst h
    exact b
  left_inv b := rfl
  right_inv x := by
    rcases x with ⟨⟨j, b⟩, h⟩
    subst h
    rfl

@[simp]
theorem sigmaFiberSubtypeEquiv_apply {ι : Type*} (β : ι → Type*) (i : ι) (b : β i) :
    sigmaFiberSubtypeEquiv β i b = ⟨⟨i, b⟩, rfl⟩ :=
  rfl

end Equiv
