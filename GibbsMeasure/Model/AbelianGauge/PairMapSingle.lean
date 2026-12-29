/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SplitGram

/-!
# The entries of a pair substitution at a generator

The value of `pairMap P Q` (`ψⱼ ↦ ∑ₖ P k j ψₖ`, `ψ̄ᵢ ↦ ∑ₗ Q l i ψ̄ₗ`) at a standard basis vector,
read at a generator: the column of `P` (unbarred) or of `Q` (barred), zero across the bars. These
are the entry formulas `ExteriorAlgebra.pairMap_apply_toLex_zero` and
`ExteriorAlgebra.pairMap_apply_toLex_one` (`Model/AbelianGauge/SplitGram`) at a standard basis
vector, and are derived from them.

* `ExteriorAlgebra.pairMap_single_zero_toLex_apply`,
  `ExteriorAlgebra.pairMap_single_one_toLex_apply`.
-/

@[expose] public section

namespace ExteriorAlgebra

variable {R κ κ' : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]

/-- **The unbarred column of a pair substitution**: `(pairMap P Q e_{j,0})_{(k, c)} = P k j` at
`c = 0` and `0` at `c = 1` (`pairMap_apply_toLex_zero`, `pairMap_apply_toLex_one` at
`v = e_{j,0}`). -/
theorem pairMap_single_zero_toLex_apply (P Q : Matrix κ' κ R) (j : κ) (k : κ') (c : Fin 2) :
    pairMap P Q (Pi.single (toLex (j, 0)) 1) (toLex (k, c)) = if c = 0 then P k j else 0 := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · rw [pairMap_apply_toLex_zero]
    simp [Pi.single_apply]
  · rw [pairMap_apply_toLex_one]
    simp

/-- **The barred column of a pair substitution**: `(pairMap P Q e_{j,1})_{(k, c)} = Q k j` at
`c = 1` and `0` at `c = 0` (`pairMap_apply_toLex_zero`, `pairMap_apply_toLex_one` at
`v = e_{j,1}`). -/
theorem pairMap_single_one_toLex_apply (P Q : Matrix κ' κ R) (j : κ) (k : κ') (c : Fin 2) :
    pairMap P Q (Pi.single (toLex (j, 1)) 1) (toLex (k, c)) = if c = 1 then Q k j else 0 := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · rw [pairMap_apply_toLex_zero]
    simp
  · rw [pairMap_apply_toLex_one]
    simp [Pi.single_apply]

end ExteriorAlgebra
