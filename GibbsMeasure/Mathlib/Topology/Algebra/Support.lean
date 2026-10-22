/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Pi

/-!
# The submodule of compactly supported functions

`compactSupportSubmodule R α M`: the functions `α → M` with compact support form an
`R`-submodule.
-/

@[expose] public section

/-- **The compactly supported functions** `α → M`, an `R`-submodule. -/
def compactSupportSubmodule (R α M : Type*) [TopologicalSpace α] [Semiring R] [AddCommMonoid M]
    [Module R M] : Submodule R (α → M) where
  carrier := {f | HasCompactSupport f}
  add_mem' hf hg := hf.add hg
  zero_mem' := HasCompactSupport.zero
  smul_mem' c f hf := hf.mono (Function.support_const_smul_subset c f)

@[simp]
theorem mem_compactSupportSubmodule {R α M : Type*} [TopologicalSpace α] [Semiring R]
    [AddCommMonoid M] [Module R M] {f : α → M} :
    f ∈ compactSupportSubmodule R α M ↔ HasCompactSupport f :=
  Iff.rfl
