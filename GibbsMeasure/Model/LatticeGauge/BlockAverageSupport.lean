/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep

/-!
# The links read by the block average and by its iterates

The double-contour average (0.4) of CMP 109 on a coarse link `c` reads the fine field only on the
links of the straight transport from the centre of the block of `c` and of the loops of the
average (`blockAverageReadLinks`, research note RS11 `box_average.md` (3.1)):

* `torusBlockAverageMap_apply_congr`, `torusSpecialUnitaryBlockAverageMap_apply_congr` (RS11
  Lemma 3.1): two fields equal on those links have the same average on `c`, for unitary and for
  special unitary fields. No smallness is used.
* `levelReadLinks`, `levelAverage_apply_congr` (RS11 Corollary 3.2): the read cone of the iterated
  average `M^k` of the tower, `R_0(T) = T` and `R_{k+1}(T) = ⋃_{c ∈ R_k(T)} Read(c)`; two fields
  of the finest level equal on `R_k(T)` have the same `M^k` on `T`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section OneStep

variable {L N : ℕ}

variable (L N) in
/-- **The links read by the block average on a coarse link** (RS11 (3.1)): those of the straight
transport from the centre of the block of `c` and of the loops of the double-contour average. -/
def blockAverageReadLinks (c : LatticeLink (ι → ZMod N) ι) :
    Set (LatticeLink (ι → ZMod (L * N)) ι) :=
  {l | l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) ∨
    ∃ t ∈ loopIndex (ι := ι) L, l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2)}

variable {A : Type*} [CStarAlgebra A]

/-- **The double-contour average reads only its links** (RS11 Lemma 3.1). -/
theorem torusBlockAverageMap_apply_congr {U U' : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
    {c : LatticeLink (ι → ZMod N) ι} (h : ∀ l ∈ blockAverageReadLinks L N c, U l = U' l) :
    torusBlockAverageMap L N U c = torusBlockAverageMap L N U' c := by
  rw [torusBlockAverageMap, torusBlockAverageMap, blockAverage_eq_expUnitary_sum,
    blockAverage_eq_expUnitary_sum, pathHolonomy_congr fun l hl ↦ h l (Or.inl hl)]
  congr 2
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [pathHolonomy_congr fun l hl ↦ h l (Or.inr ⟨t, ht, hl⟩)]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The special unitary block average reads only its links** (RS11 Lemma 3.1). -/
theorem torusSpecialUnitaryBlockAverageMap_apply_congr
    {U U' : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {c : LatticeLink (ι → ZMod N) ι} (h : ∀ l ∈ blockAverageReadLinks L N c, U l = U' l) :
    torusSpecialUnitaryBlockAverageMap L N U c = torusSpecialUnitaryBlockAverageMap L N U' c := by
  have hu : ∀ l ∈ blockAverageReadLinks L N c, toUnitaryField U l = toUnitaryField U' l :=
    fun l hl ↦ by simp only [toUnitaryField, h l hl]
  have hg : torusSpecialUnitaryBlockGenerator L N U c =
      torusSpecialUnitaryBlockGenerator L N U' c := by
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBlockGenerator, coe_torusSpecialUnitaryBlockGenerator,
      blockAverageGenerator_eq_sum, blockAverageGenerator_eq_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [pathHolonomy_congr fun l hl ↦ hu l (Or.inr ⟨t, ht, hl⟩)]
  simp only [torusSpecialUnitaryBlockAverageMap]
  rw [hg, pathHolonomy_congr fun l hl ↦ h l (Or.inl hl)]

end OneStep

section Tower

variable {n : Type*} [Fintype n] [DecidableEq n] {L N : ℕ}

variable (L N) in
/-- **The read cone of the iterated average** `M^k` from level `m + k` to level `m` (RS11,
before Corollary 3.2): `R_0(T) = T` and `R_{k+1}(T) = ⋃_{c ∈ R_k(T)} Read(c)`. -/
def levelReadLinks (m : ℕ) :
    (k : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N m)) ι) →
      Set (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι)
  | 0 => fun T ↦ T
  | k + 1 => fun T ↦ ⋃ c ∈ levelReadLinks m k T, blockAverageReadLinks L (towerSize L N (m + k)) c

/-- **The iterated average reads only its cone** (RS11 Corollary 3.2): two fields of level
`m + k` equal on `R_k(T)` have the same `M^k` on `T`. -/
theorem levelAverage_apply_congr (m k : ℕ) {T : Set (LatticeLink (ι → ZMod (towerSize L N m)) ι)}
    {U U' : LevelField ι n L N (m + k)} (h : ∀ l ∈ levelReadLinks L N m k T, U l = U' l) :
    ∀ c ∈ T, levelAverage L N m k U c = levelAverage L N m k U' c := by
  induction k with
  | zero => exact h
  | succ k ih =>
    refine ih (U := torusSpecialUnitaryBlockAverageMap L (towerSize L N (m + k)) U)
      (U' := torusSpecialUnitaryBlockAverageMap L (towerSize L N (m + k)) U') fun c hc ↦ ?_
    exact torusSpecialUnitaryBlockAverageMap_apply_congr fun l hl ↦
      h l (Set.mem_biUnion hc hl)

end Tower

end LatticeGauge
