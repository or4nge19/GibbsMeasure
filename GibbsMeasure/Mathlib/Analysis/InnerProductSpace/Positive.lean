/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Positive operators and the Loewner order

The two directions of `ContinuousLinearMap.nonneg_iff_isPositive` (for a continuous linear
endomorphism of an inner product space, `0 ≤ f ↔ f.IsPositive`) as aliases for dot notation:
`ContinuousLinearMap.IsPositive.of_nonneg : 0 ≤ f → f.IsPositive` and
`ContinuousLinearMap.IsPositive.nonneg : f.IsPositive → 0 ≤ f`.

## Provenance
Both for `Mathlib/Analysis/InnerProductSpace/Positive.lean`, by Tjeerd Jan Heeringa:
`IsPositive.nonneg` is Mathlib master (Mathlib PR #44997, commit `5198cccbd0`, 2026-11-18, after
the pin `d13f23b7`), `IsPositive.of_nonneg` is open Mathlib PR #44994 (branch `trace_hilbert`,
head `447752da`); both at their names. Not restaged: the attribute
`@[aesop safe (rule_sets := [CStarAlgebra])]` that Mathlib master puts on `IsPositive.nonneg` (it
changes the `CStarAlgebra` proof search in every module importing this file, which this file's
consumers were not built with). Delete each alias at a pin that has it.
-/

public section

namespace ContinuousLinearMap

alias ⟨_, IsPositive.nonneg⟩ := nonneg_iff_isPositive

alias ⟨IsPositive.of_nonneg, _⟩ := nonneg_iff_isPositive

end ContinuousLinearMap
