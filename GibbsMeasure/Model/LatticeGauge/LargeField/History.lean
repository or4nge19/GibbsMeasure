/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.Regions

/-!
# Admissible histories of the large-field expansion

The histories of the terms of the effective densities of T. Bałaban, CMP 119 (1988) 243, (2.18)
(review E8; the paper is not on disk), and CMP 122 (1989) 175, pp. 176–177. Bałaban never
defines the admissible sequences of domains (ledger ER-185); the companion account [CA] I fixes
them in Defs `4.15:def-no-creation`, `4.15:def-creation-set` and `4.15:def-histories`, which this
file follows.

**The data.** All the regions of all the levels are subsets of one torus (the type `X`; [CA] Def
`4.15:def-torus-partitions`); the regions of the step `j - 1 → j` are sets of cubes of its coarse
partition, the cells `ι → ZMod (Nc j)`, and `cell j : X → (ι → ZMod (Nc j))` is the cube of a
point. One level of a history (`HistoryStep`) records the hulls `P′`, `Q′`, `R′` of the
large-field sets of the decompositions of unity of the step, the cube sets `A_n = K(I_n) ∪ R^lo_n`
of the tests of the stages, the stopping stage `n_*`, the components acted upon by `𝐑` at the
level and the large-field region `Z_j^post` after these actions.

**The regions** of level `j` of a history `h`: the incoming hull `Ŷ` of `Z_{j-1}^post`
(`incomingHull`), the small-field complement `Ω_jᶜ = Q′̃² ∪ P′̃⁴ ∪ Ŷ̃⁸` (`smallFieldComplement`,
[CA] (4.15.a)), the large-field region `Z_j = Z^{[n_*]}` of the creation recursion
(`largeFieldRegion`) and the creation set `𝒲^∧_j` (`creationRegion`).

**Admissibility** (`IsAdmissibleHistory`): at every level `1 ≤ j ≤ k` the run stops at `n_*`
(no cubes found at stage `n_*`, strict growth before); every component acted upon is a component
of `Z_j` fitting in `100` cells per axis (condition (i)) with the no-creation clause (ii′) of [CA]
Def `4.15:def-no-creation`: `j ≥ 𝖭_j` and `C ∩ 𝒲^∧_t = ∅` for `j - 𝖭_j < t ≤ j`; and
`Z_j^post = Z_j` when nothing is acted upon ([CA] (4.15.c)); `Z_0^post = ∅`. The rule that `j`
is the *first* level at which (i)–(iii) hold, and condition (iii), only restrict the levels of
action further, and no argument uses them ([CA] proof of Def `4.15:def-no-creation`, last
paragraph); they are not imposed.

**The cell partitions are data.** Admissibility does not relate `cell i` and `cell j`: an
admissible history can have two partitions neither of which refines the other (research note
RS11 `solution.md` Proposition 5.1). The alignment of the levels is `IsCellTower`
(`LargeField.CellTower`), which holds for the physical partitions `physicalCell` into the cubes of
side `M L^j` (`isCellTower_physicalCell`), with one-sided neighbourhood comparisons.

**Proved**: the creation set of a level is the union of `P′`, `Q′`, `R′` and the tested cubes
(`creationRegion_eq`); `Z_j` contains `(Ω_jᶜ)̃²` (`cubeNbhd_two_subset_largeFieldRegion`), hence
the enlargements of `Q′` and of the incoming hull; an acted component misses the creation set
of its own level (`AcceptsAction.disjoint_creationRegion_self`), so a component created at level
`j` is never acted upon at level `j`.
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

variable {ι X : Type*} {Nc : ℕ → ℕ}

/-- **One level of a history** ([CA] Def `4.15:def-histories`): the outcome of the step
`j - 1 → j` on cells `C` (the hulls `P′`, `Q′`, `R′`, the tested cube sets and the stopping
stage of the creation recursion) and the actions of level `j` (the components acted upon by `𝐑`
and the large-field region after them). -/
structure HistoryStep (C : Type*) where
  /-- The hull `P′` of the large-field set of the plaquette decomposition. -/
  hullP : Set C
  /-- The hull `Q′` of the large-field set of the link decomposition. -/
  hullQ : Set C
  /-- The hull `R′` of the large-field set `R` of the outcome. -/
  hullR : Set C
  /-- The cubes `A_n = K(I_n) ∪ R^lo_n` found by the tests of stage `n`. -/
  tested : ℕ → Set C
  /-- The stopping stage `n_*`. -/
  stop : ℕ
  /-- The components of `Z_j` acted upon by `𝐑` at level `j`. -/
  acted : Set (Set C)
  /-- The large-field region `Z_j^post` after the actions of level `j`. -/
  post : Set C

variable (cell : (j : ℕ) → X → (ι → ZMod (Nc j)))
  (h : (j : ℕ) → HistoryStep (ι → ZMod (Nc j)))

/-- **The incoming hull** `Ŷ` of the step `j - 1 → j`: the cubes of level `j` meeting the
large-field region `Z_{j-1}^post` after the actions of level `j - 1`; empty at `j = 0`. -/
def incomingHull : (j : ℕ) → Set (ι → ZMod (Nc j))
  | 0 => ∅
  | j + 1 => cell (j + 1) '' (cell j ⁻¹' (h j).post)

/-- **The small-field complement** `Ω_jᶜ = Q′̃² ∪ P′̃⁴ ∪ Ŷ̃⁸` of the step `j - 1 → j`
([CA] (4.15.a); `compl_smallFieldDomain`). -/
def smallFieldComplement (j : ℕ) : Set (ι → ZMod (Nc j)) :=
  cubeNbhd 2 (h j).hullQ ∪ cubeNbhd 4 (h j).hullP ∪ cubeNbhd 8 (incomingHull cell h j)

/-- **The creation set** `𝒲^∧_j` of the step `j - 1 → j` ([CA] (4.15.a)). -/
def creationRegion (j : ℕ) : Set (ι → ZMod (Nc j)) :=
  creationSet (h j).hullP (h j).hullQ (h j).hullR (h j).tested (h j).stop

theorem creationRegion_eq (j : ℕ) :
    creationRegion h j = (h j).hullP ∪ (h j).hullQ ∪ (h j).hullR ∪
      ⋃ m < (h j).stop, (h j).tested m :=
  creationSet_eq _ _ _ _ _

variable [∀ j, NeZero (Nc j)]

/-- **The large-field region** `Z_j = Z^{[n_*]}` of the step `j - 1 → j` ([CA] (4.15.5)), with
the boxing of the components fitting in `100` cells per axis. -/
noncomputable def largeFieldRegion (j : ℕ) : Set (ι → ZMod (Nc j)) :=
  creationStage 100 (smallFieldComplement cell h j) (h j).hullR (h j).tested (h j).stop

theorem cubeNbhd_two_subset_largeFieldRegion (j : ℕ) :
    cubeNbhd 2 (smallFieldComplement cell h j) ⊆ largeFieldRegion cell h j :=
  cubeNbhd_two_subset_creationStage _ _ _ _ _

/-- **The conditions under which `𝐑` may act on `C` at level `j`** ([CA] Def
`4.15:def-histories`, (4.15.a) of the histories): `C` is a component of `Z_j`, it fits in `100`
cells per axis (condition (i)), and the no-creation clause (ii′) holds with waiting depth
`𝖭_j`: `j ≥ 𝖭_j` and `C` meets no creation set `𝒲^∧_t` with `j - 𝖭_j < t ≤ j` (as point
sets of the torus). -/
def AcceptsAction (Nwait : ℕ → ℕ) (j : ℕ) (C : Set (ι → ZMod (Nc j))) : Prop :=
  (∃ x ∈ largeFieldRegion cell h j, C = regionComponent (largeFieldRegion cell h j) x) ∧
    FitsIn 100 C ∧ Nwait j ≤ j ∧
    ∀ t, j - Nwait j < t → t ≤ j → Disjoint (cell j ⁻¹' C) (cell t ⁻¹' creationRegion h t)

/-- **An admissible history up to level `k`** ([CA] Defs `4.15:def-creation-set`,
`4.15:def-histories`; the large-field recursion of the steps fixes the tests, which enter only
through the cube sets they produce): `Z_0^post = ∅`, and at every level `1 ≤ j ≤ k` the run of
the creation recursion stops at `n_*` (no cubes found at `n_*`, new cubes at every earlier stage),
every component acted upon accepts the action, and `Z_j^post = Z_j` when none is acted upon. -/
def IsAdmissibleHistory (Nwait : ℕ → ℕ) (k : ℕ) : Prop :=
  (h 0).post = ∅ ∧ ∀ j, 1 ≤ j → j ≤ k →
    (h j).tested (h j).stop = ∅ ∧
    (∀ m < (h j).stop, ¬ (h j).tested m ⊆ creationCubes (h j).hullR (h j).tested m) ∧
    (∀ C ∈ (h j).acted, AcceptsAction cell h Nwait j C) ∧
    ((h j).acted = ∅ → (h j).post = largeFieldRegion cell h j)

variable {cell h}

/-- **A component acted upon at level `j` misses the creation set of level `j`**: in particular a
component in which a large-field region is created at level `j` is not acted upon at level `j`
(the waiting depth is at least `1`). -/
theorem AcceptsAction.disjoint_creationRegion_self {Nwait : ℕ → ℕ} {j : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C) (hN : 1 ≤ Nwait j) :
    Disjoint (cell j ⁻¹' C) (cell j ⁻¹' creationRegion h j) := by
  have := hC.2.2.1
  exact hC.2.2.2 j (by omega) le_rfl

/-- **The creations before the waiting window are the only ones allowed inside an acted
component**: a creation at level `t ≤ j` inside a component acted upon at level `j` is at least
`𝖭_j` levels old ([CA] proof of Def `4.15:def-no-creation`). -/
theorem AcceptsAction.le_sub_of_not_disjoint {Nwait : ℕ → ℕ} {j t : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C) (htj : t ≤ j)
    (ht : ¬ Disjoint (cell j ⁻¹' C) (cell t ⁻¹' creationRegion h t)) : t + Nwait j ≤ j := by
  have := hC.2.2.1
  by_contra hlt
  exact ht (hC.2.2.2 t (by omega) htj)

end LatticeGauge.LargeField
