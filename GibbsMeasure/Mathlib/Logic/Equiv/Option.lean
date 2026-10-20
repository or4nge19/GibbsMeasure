/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Logic.Equiv.Basic

/-!
# Equivalences involving `Option`

This file stages small equivalences for types indexed by `Option`.

## Tags

equivalence, option, sigma type

Ported from ManyBody `ManyBody/ToMathlib/Logic/Equiv/Option.lean`
at `1a9977c0` (module patch `99c9a1fe`).
-/

@[expose] public section


namespace Equiv

/-- A sigma type over `Option ι` is the sum of the `none` fiber and the sigma type over the
`some` fibers. -/
def sigmaOptionEquivSum {ι : Type*} (β : Option ι → Type*) :
    (Σ o : Option ι, β o) ≃ β none ⊕ Σ i : ι, β (some i) where
  toFun x := by
    rcases x with ⟨(_ | i), b⟩
    · exact Sum.inl b
    · exact Sum.inr ⟨i, b⟩
  invFun x := by
    rcases x with b | x
    · exact ⟨none, b⟩
    · exact ⟨some x.1, x.2⟩
  left_inv x := by
    rcases x with ⟨(_ | i), b⟩ <;> rfl
  right_inv x := by
    rcases x with b | x <;> rfl

@[simp]
theorem sigmaOptionEquivSum_apply_none {ι : Type*} (β : Option ι → Type*)
    (b : β none) : sigmaOptionEquivSum β ⟨none, b⟩ = Sum.inl b :=
  rfl

@[simp]
theorem sigmaOptionEquivSum_apply_some {ι : Type*} (β : Option ι → Type*)
    (i : ι) (b : β (some i)) : sigmaOptionEquivSum β ⟨some i, b⟩ = Sum.inr ⟨i, b⟩ :=
  rfl

end Equiv
