/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Algebra.Support

/-!
# Compact support through `WithLp.toLp`

`HasCompactSupport.comp_toLp`: a compactly supported function of `PiLp p β` is compactly supported
as a function of `Π i, β i` (`PiLp.homeomorph`).
-/

@[expose] public section

variable {p : ENNReal} {ι : Type*} {β : ι → Type*} [∀ i, TopologicalSpace (β i)] {M : Type*}
  [Zero M]

/-- A compactly supported function of `PiLp p β`, read on `Π i, β i`, is compactly supported. -/
theorem HasCompactSupport.comp_toLp {F : PiLp p β → M} (hF : HasCompactSupport F) :
    HasCompactSupport fun x : (Π i, β i) ↦ F (WithLp.toLp p x) :=
  hF.comp_homeomorph (PiLp.homeomorph p β).symm
