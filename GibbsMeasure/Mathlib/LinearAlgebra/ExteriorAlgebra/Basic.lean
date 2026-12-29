/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The constant term of a generator

The left inverse `ExteriorAlgebra.algebraMapInv` of `algebraMap` vanishes on the generators
(`ExteriorAlgebra.algebraMapInv_ι`), as `SymmetricAlgebra.algebraMapInv_ι` states for the
symmetric algebra.

## Searches

Declaration search for `algebraMapInv` applied to `ι`: in pinned Mathlib only
`SymmetricAlgebra.algebraMapInv_ι`; in this library no hit.
-/

@[expose] public section

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The constant term of a generator is `0`. -/
@[simp]
theorem algebraMapInv_ι (m : M) : algebraMapInv (ι R m) = 0 := by
  simp [algebraMapInv]

end ExteriorAlgebra
