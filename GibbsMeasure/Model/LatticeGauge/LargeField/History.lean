/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Lebesgue.VolumeLoss
public import GibbsMeasure.Model.LatticeGauge.LargeField.Regions
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Admissible histories of the large-field expansion

The histories of the terms of the effective densities of T. Bałaban, CMP 119 (1988) 243, (2.18)
and CMP 122 (1989) 175, pp. 176–177. Bałaban never
defines the admissible sequences of domains (ledger ER-185); the companion account [CA] I fixes
them in Defs `4.15:def-no-creation`, `4.15:def-creation-set`, `4.15:def-histories` and
`4.15:def-post-action-region`, which this file follows.

**The data.** All the regions of all the levels are subsets of one torus (the type `X`; [CA] Def
`4.15:def-torus-partitions`); the regions of the step `j - 1 → j` are sets of cubes of its coarse
partition, the cells `ι → ZMod (Nc j)`, and `cell j : X → (ι → ZMod (Nc j))` is the cube of a
point. One level of a history (`HistoryStep`) records the outcome of the step: the hulls `P′`,
`Q′`, `R′` of the large-field sets of its decompositions of unity, the cube sets
`A_n = K(I_n) ∪ R^lo_n` of the tests of the stages and the stopping stage `n_*`; and the outcome
of the actions of `𝐑` at the level: the components acted upon and, for each, its residual
`S(X)`, the part of `X` left large-field by the decompositions of unity inside `𝐑`.

**The regions** of level `j` of a history `h`, all computed from these outcomes: the incoming hull
`Ŷ` of `Z_{j-1}^post` (`incomingHull`), the small-field complement `Ω_jᶜ = Q′̃² ∪ P′̃⁴ ∪ Ŷ̃⁸`
(`smallFieldComplement`, [CA] (4.15.a)), the large-field region `Z_j = Z^{[n_*]}` of the creation
recursion (`largeFieldRegion`), the creation set `𝒲^∧_j` (`creationRegion`) and the region
`Z_j^post = Λ_j(τ_j)ᶜ = (Z_j ∖ 𝒵) ∪ ⋃_{X ∈ 𝒜_j} S(X)` after the actions of the level
(`postRegion`, [CA] I (4.15.post-action-region-a); `Z_0^post = ∅`). The post-region is not a
free datum: it is the region of the outcome `τ_j` of `𝐑` ([CA] I Def `4.15:def-histories`).

**Admissibility** (`IsAdmissibleHistory`): at every level `1 ≤ j ≤ k` the run stops at `n_*`
(no cubes found at stage `n_*`, strict growth before); every component acted upon is a component
of `Z_j` of the class (i)–(ii) of CMP 122 p. 178 (`AcceptsAction`): it fits in `100` cells per
axis (i); `j ≥ 𝖭_j` and `C ∩ 𝒲^∧_t = ∅` for `j - 𝖭_j < t ≤ j` (the no-creation clause (ii′) of
[CA] Def `4.15:def-no-creation`); and every component of `Z_t`, `j - 𝖭_j < t < j`, inside `C` fits
in `100` cells of level `t` (the tail of (ii), `AcceptsAction.fitsIn_of_subset`; [CA] drops it,
but CMP 122 p. 178 and pp. 195–196 use it: the regions of the last `N` steps inside `C` are then
parallelepipeds, `AcceptsAction.regionComponent_eq_regionBox_of_subset`). Its residual is a part
of it, which is then `Z_j^post ∩ C` (`IsAdmissibleHistory.residual_eq_postRegion_inter`).

**Not imposed, owed (Divergences row m16)**: condition (iii) (no component nested strictly inside
`C` is still waiting) and the rule that `j` is the *first* level at which (i)–(iii) hold. [CA]
says they only restrict the levels of action further and that no argument uses them ([CA] proof
of Def `4.15:def-no-creation`, last paragraph). They refer to an identity of components across
levels that [CA] does not define (W118 gap note, round 32). On the literal reading of (iii)
(every earlier component is pending until a component containing it is acted upon:
`IsPendingAt`, `NoPendingInside`), a component other than the whole torus is never acted upon at
the first level of action (`not_noPendingInside_of_acceptsAction`, Codex rs26 §2.3), so on that
reading nothing proper is ever acted upon.

**The whole-component condition** of [CA] Def `4.15:def-post-action-region` (`S(X) ∈ {∅, X}`) is
not a clause of the histories there: [CA] adopts it as a hypothesis of the statements that use it.
It is `HistoryStep.IsWholeComponent`, with the equivalent form "`Z_j^post` is a union of components
of `Z_j` containing every component not acted upon" (`IsAdmissibleHistory.isWholeComponent_iff`).

**The cell partitions are data.** Admissibility does not relate `cell i` and `cell j`: an
admissible history can have two partitions neither of which refines the other (research note
RS11 `solution.md` Proposition 5.1). The alignment of the levels is `IsCellTower`
(`LargeField.CellTower`), which holds for the physical partitions `physicalCell` into the cells of
side `M R_j L^j` (`R_j` the cell parameter; `isCellTower_physicalCell`), with one-sided
neighbourhood comparisons.

**Proved**:
* the creation set of a level is the union of `P′`, `Q′`, `R′` and the tested cubes
  (`creationRegion_eq`); `Ω_jᶜ` contains the eight-cell enlargement of the incoming hull
  (`cubeNbhd_eight_incomingHull_subset_smallFieldComplement`, the margin of [CA] I:53823ff, whose
  printed `5 L a_t` is false: `not_forall_mem_preimage_smallFieldComplement_physicalCell`); `Z_j`
  contains `(Ω_jᶜ)̃²` (`cubeNbhd_two_subset_largeFieldRegion`), hence the ten-cell enlargement of
  the incoming hull (`cubeNbhd_ten_incomingHull_subset_largeFieldRegion`, RS18 r3 (3.11));
* `Z_j^post = Z_j` when nothing is acted upon (`postRegion_eq_of_acted_eq_empty`, [CA] (4.15.c));
  nothing changes outside the components acted upon (`diff_sUnion_acted_subset_postRegion`); and
  along an admissible history **the post-region is part of the pre-region**, `Z_j^post ⊆ Z_j`
  (`IsAdmissibleHistory.postRegion_subset_largeFieldRegion`);
* **the (3.11) chain**: a point of `Z_j^post` lies, at level `j + 1`, in the ten-cell enlargement
  of the incoming hull inside `Z_{j+1}`, and in `Z_{j+1}^post` unless a component acted upon at
  level `j + 1` contains its cube (`cubeNbhd_ten_incomingHull_diff_subset_postRegion`,
  `preimage_postRegion_diff_subset_preimage_postRegion`);
* **volume loss on the torus cells** (research note RS18 r3 (3.2), lattice instance through the
  nonwrapping lift of a set fitting in `s < N` cells, Codex rs26 (6.1)–(6.2)):
  `(1 + 2r/s)^d |A| ≤ |C|` when the `r`-cell enlargement of `A` lies in `C`
  (`card_mul_le_card_of_cubeNbhd_subset_of_lt`; the coordinate paths do not wrap,
  `val_add_intCast_eq_of_forall_val_lt`); on a history, for a component `C` of `Z_j` fitting in
  `100` cells, `(6/5)^d |Ŷ_j ∩ C| ≤ |C|` (`ncard_incomingHull_inter_regionComponent_le`), and `C`
  survives into `Z_j^post` when no action meets it (`regionComponent_subset_postRegion`); **along a
  forest of surviving ancestors** (rs26 §6.4), each level a finite union of components of the
  next fitting in `100` cells, with no unique parent assumed, the sites satisfy
  `((6/5)^d)^n |S₀| ≤ |S_n|` (`mul_ncard_preimage_le_of_subset_biUnion`,
  `pow_mul_ncard_preimage_le_of_ancestor_families`; one component per level:
  `pow_mul_ncard_preimage_le_of_chain`, RS18 r3 (3.3)–(3.4): the rate `e^{-c_* n}`,
  `c_* = 4 log (6/5)` in `d = 4`);
* **seeds and ancestry** (Codex rs26 §2.1, §3.1): every component of `Z_j` meets `𝒲^∧_j ∪ Ŷ_j`
  (`regionComponent_meets_creationRegion_or_incomingHull`); under a parent map preserving
  touching, onto cells, the parents of a component of `Z_j^post` lie in one component of
  `Z_{j+1}` (`image_regionComponent_postRegion_subset`), and a component of `Z_{j+1}` meeting the
  incoming hull contains the parents of a component of `Z_j^post`
  (`exists_image_regionComponent_postRegion_subset`); the physical instance is
  `image_regionComponent_postRegion_physicalCell_subset`;
* **strict containment** (Codex rs26 §2.2): a component of `Z_j` inside the incoming hull is the
  whole torus (`regionComponent_eq_univ_of_subset_incomingHull`), so a part of `Z_j^post` inside a
  proper component of `Z_{j+1}` is strictly inside it (`preimage_ssubset_preimage_regionComponent`);
* an acted component misses the creation set of its own level
  (`AcceptsAction.disjoint_creationRegion_self`), so a component created at level `j` is never
  acted upon at level `j`.

The research note RS18 r3 §7.4 refutes `post ⊆ pre` for the former declaration, whose post-region
was a free field constrained only when nothing is acted upon (Divergences D-j).
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

variable {ι X : Type*} {Nc : ℕ → ℕ}

/-- **One level of a history** ([CA] Def `4.15:def-histories`): the outcome of the step
`j - 1 → j` on cells `C` (the hulls `P′`, `Q′`, `R′`, the tested cube sets and the stopping
stage of the creation recursion) and the outcome of the actions of level `j` (the components
acted upon by `𝐑` and their residuals). -/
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
  /-- The residual `S(X) = Λ_j(τ_j)ᶜ ∩ X` of a component `X` acted upon: the part of `X` that is
  large-field in the term `τ_j` produced by the decompositions of unity inside `𝐑` ([CA] I Def
  `4.15:def-post-action-region`). -/
  residual : Set C → Set C

namespace HistoryStep

section Step

variable {C : Type*}

/-- **The region after the actions of a level** ([CA] I Def `4.15:def-post-action-region`,
(4.15.post-action-region-a), from CMP 122 (1989) 175, (1.1) and pp. 176–177, "we do not make any
changes in the operation `T_k(Z_k ∩ Zᶜ)`"): from the region `Z` before the actions nothing changes
outside the union `𝒵` of the components acted upon, and a component `X` acted upon keeps its
residual: `Λ_j(τ)ᶜ = (Z ∖ 𝒵) ∪ ⋃_{X ∈ 𝒜_j} S(X)`. -/
def afterActions (s : HistoryStep C) (Z : Set C) : Set C :=
  (Z \ ⋃₀ s.acted) ∪ ⋃ Y ∈ s.acted, s.residual Y

theorem afterActions_of_acted_eq_empty (s : HistoryStep C) (Z : Set C) (h : s.acted = ∅) :
    s.afterActions Z = Z := by
  simp [afterActions, h]

theorem diff_sUnion_acted_subset_afterActions (s : HistoryStep C) (Z : Set C) :
    Z \ ⋃₀ s.acted ⊆ s.afterActions Z :=
  subset_union_left

/-- **The actions only shrink the region** when every residual lies in it. -/
theorem afterActions_subset {s : HistoryStep C} {Z : Set C}
    (h : ∀ Y ∈ s.acted, s.residual Y ⊆ Z) : s.afterActions Z ⊆ Z :=
  union_subset sdiff_subset (iUnion₂_subset h)

/-- **The whole-component condition at a level** ([CA] I Def `4.15:def-post-action-region`):
every residual `S(X)`, `X ∈ 𝒜_j`, is `∅` or `X`. [CA] does not derive it. It is a hypothesis of
the statements that use it, which list it (e.g. [CA] Prop `4.15:prop-creation-cube` (b)), and its
negation is the *residual alternative*. It is not a clause of `IsAdmissibleHistory`. The
equivalent form is `IsAdmissibleHistory.isWholeComponent_iff`. -/
def IsWholeComponent (s : HistoryStep C) : Prop :=
  ∀ Y ∈ s.acted, s.residual Y = ∅ ∨ s.residual Y = Y

/-- **Witness**: the condition holds vacuously when nothing is acted upon ([CA] I Def
`4.15:def-post-action-region`, last paragraph of the equivalence). -/
theorem isWholeComponent_of_acted_eq_empty {s : HistoryStep C} (h : s.acted = ∅) :
    s.IsWholeComponent := fun Y hY ↦ by
  rw [h] at hY
  exact hY.elim

/-- **Witness**: the condition holds when every component acted upon stays whole (the first
reading of [CA] (4.15.post-action-region-c) with no first-class component). -/
theorem isWholeComponent_of_residual_eq_self {s : HistoryStep C}
    (h : ∀ Y ∈ s.acted, s.residual Y = Y) : s.IsWholeComponent :=
  fun Y hY ↦ Or.inr (h Y hY)

end Step

variable {N : ℕ}

/-- **The small-field complement of a step with incoming hull `Ŷ`**: `Q′̃² ∪ P′̃⁴ ∪ Ŷ̃⁸`
([CA] (4.15.a); `compl_smallFieldDomain`). -/
def complementOf (s : HistoryStep (ι → ZMod N)) (Yhat : Set (ι → ZMod N)) : Set (ι → ZMod N) :=
  cubeNbhd 2 s.hullQ ∪ cubeNbhd 4 s.hullP ∪ cubeNbhd 8 Yhat

/-- **The large-field region `Z = Z^{[n_*]}` produced by a step with incoming hull `Ŷ`** ([CA]
(4.15.5)), with the boxing of the components fitting in `100` cells per axis. -/
noncomputable def regionOf (s : HistoryStep (ι → ZMod N)) (Yhat : Set (ι → ZMod N)) :
    Set (ι → ZMod N) :=
  creationStage (boxing 100) (s.complementOf Yhat) s.hullR s.tested s.stop

end HistoryStep

variable (cell : (j : ℕ) → X → (ι → ZMod (Nc j)))
  (h : (j : ℕ) → HistoryStep (ι → ZMod (Nc j)))

/-- **The creation set** `𝒲^∧_j` of the step `j - 1 → j` ([CA] (4.15.a)). -/
def creationRegion (j : ℕ) : Set (ι → ZMod (Nc j)) :=
  creationSet (h j).hullP (h j).hullQ (h j).hullR (h j).tested (h j).stop

theorem creationRegion_eq (j : ℕ) :
    creationRegion h j = (h j).hullP ∪ (h j).hullQ ∪ (h j).hullR ∪
      ⋃ m < (h j).stop, (h j).tested m :=
  creationSet_eq _ _ _ _ _

/-- **The large-field region `Z_j^post = Λ_j(τ_j)ᶜ` after the actions of level `j`** ([CA] I Def
`4.15:def-histories`): `∅` at `j = 0`; at `j + 1`, the region after the actions of the region
produced by the step `j → j + 1` from the cubes meeting `Z_j^post`. -/
noncomputable def postRegion : (j : ℕ) → Set (ι → ZMod (Nc j))
  | 0 => ∅
  | j + 1 => (h (j + 1)).afterActions
      ((h (j + 1)).regionOf (cell (j + 1) '' (cell j ⁻¹' postRegion j)))

/-- **The incoming hull** `Ŷ` of the step `j - 1 → j`: the cubes of level `j` meeting the
large-field region `Z_{j-1}^post` after the actions of level `j - 1`; empty at `j = 0`. -/
noncomputable def incomingHull : (j : ℕ) → Set (ι → ZMod (Nc j))
  | 0 => ∅
  | j + 1 => cell (j + 1) '' (cell j ⁻¹' postRegion cell h j)

/-- **The small-field complement** `Ω_jᶜ = Q′̃² ∪ P′̃⁴ ∪ Ŷ̃⁸` of the step `j - 1 → j`
([CA] (4.15.a); `compl_smallFieldDomain`). -/
noncomputable def smallFieldComplement (j : ℕ) : Set (ι → ZMod (Nc j)) :=
  (h j).complementOf (incomingHull cell h j)

/-- **The large-field region** `Z_j = Z^{[n_*]}` of the step `j - 1 → j` ([CA] (4.15.5)), with
the boxing of the components fitting in `100` cells per axis. -/
noncomputable def largeFieldRegion (j : ℕ) : Set (ι → ZMod (Nc j)) :=
  (h j).regionOf (incomingHull cell h j)

@[simp]
theorem postRegion_zero : postRegion cell h 0 = ∅ :=
  rfl

theorem postRegion_succ (j : ℕ) :
    postRegion cell h (j + 1) = (h (j + 1)).afterActions (largeFieldRegion cell h (j + 1)) :=
  rfl

theorem cubeNbhd_two_subset_largeFieldRegion (j : ℕ) :
    cubeNbhd 2 (smallFieldComplement cell h j) ⊆ largeFieldRegion cell h j :=
  cubeNbhd_two_subset_creationStage (subset_boxing 100) _ _ _ _

/-- **The incoming margin of the small-field domain** ([CA] (4.15.a)): `Ŷ̃⁸ ⊆ Ω_jᶜ`, eight
layers of the cells of level `j` around the cells meeting `Z_{j-1}^post`. This is the margin
that [CA] I:53823ff derives as `Ω_tᶜ ⊃ (Z′_{t-1})^{∼5}` and then prints as
`Ω_tᶜ ⊃ (Z_{t-1})^{+5 L a_t}`; the cells of level `t` have side `a_t` ([CA] I:50154, I:60977),
and the factor `L` is false (`not_forall_mem_preimage_smallFieldComplement_physicalCell`). -/
theorem cubeNbhd_eight_incomingHull_subset_smallFieldComplement (j : ℕ) :
    cubeNbhd 8 (incomingHull cell h j) ⊆ smallFieldComplement cell h j :=
  subset_union_right

/-- **The ten-cell enlargement of the incoming hull lies in the large-field region**
(research note RS18 r3 (3.11)): `Ŷ̃¹⁰ ⊆ Z_j`, from `Ŷ̃⁸ ⊆ Ω_jᶜ` and `(Ω_jᶜ)̃² ⊆ Z_j`. -/
theorem cubeNbhd_ten_incomingHull_subset_largeFieldRegion (j : ℕ) :
    cubeNbhd 10 (incomingHull cell h j) ⊆ largeFieldRegion cell h j := by
  refine Subset.trans ?_ (cubeNbhd_two_subset_largeFieldRegion cell h j)
  rw [show (10 : ℕ) = 2 + 8 from rfl, ← cubeNbhd_cubeNbhd]
  exact cubeNbhd_mono 2 (cubeNbhd_eight_incomingHull_subset_smallFieldComplement cell h j)

/-- **Nothing is acted upon, nothing changes** ([CA] (4.15.c)): `Z_j^post = Z_j` when no
component of `Z_j` is acted upon at level `j ≥ 1`. -/
theorem postRegion_eq_of_acted_eq_empty {j : ℕ} (hj : 1 ≤ j) (h0 : (h j).acted = ∅) :
    postRegion cell h j = largeFieldRegion cell h j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (h (j + 1)).afterActions_of_acted_eq_empty _ h0

/-- **Outside the components acted upon nothing changes** ([CA] (4.15.post-action-region-a)):
`Z_j ∖ 𝒵 ⊆ Z_j^post` at every level `j ≥ 1`. -/
theorem diff_sUnion_acted_subset_postRegion {j : ℕ} (hj : 1 ≤ j) :
    largeFieldRegion cell h j \ ⋃₀ (h j).acted ⊆ postRegion cell h j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (h (j + 1)).diff_sUnion_acted_subset_afterActions _

/-- **The cubes of `Z_j^post` meet the incoming hull of the next step**: a point of the torus in
a cube of `Z_j^post` has its cube of level `j + 1` in `Ŷ_{j+1}`. -/
theorem preimage_postRegion_subset_preimage_incomingHull (j : ℕ) :
    cell j ⁻¹' postRegion cell h j ⊆ cell (j + 1) ⁻¹' incomingHull cell h (j + 1) :=
  fun x hx ↦ ⟨x, hx, rfl⟩

/-- **The (3.11) chain, one level** (research note RS18 r3 (3.11)): the ten-cell enlargement of
the incoming hull of level `j + 1` lies in `Z_{j+1}^post` off the components acted upon at level
`j + 1`. -/
theorem cubeNbhd_ten_incomingHull_diff_subset_postRegion (j : ℕ) :
    cubeNbhd 10 (incomingHull cell h (j + 1)) \ ⋃₀ (h (j + 1)).acted ⊆
      postRegion cell h (j + 1) :=
  (sdiff_subset_sdiff_left (cubeNbhd_ten_incomingHull_subset_largeFieldRegion cell h _)).trans
    (diff_sUnion_acted_subset_postRegion cell h (by omega))

/-- **A post-region survives the next level off its actions**: a point of the torus whose cube of
level `j` lies in `Z_j^post` and whose cube of level `j + 1` lies in no component acted upon at
level `j + 1` has that cube in `Z_{j+1}^post`. -/
theorem preimage_postRegion_diff_subset_preimage_postRegion (j : ℕ) :
    cell j ⁻¹' postRegion cell h j \ cell (j + 1) ⁻¹' ⋃₀ (h (j + 1)).acted ⊆
      cell (j + 1) ⁻¹' postRegion cell h (j + 1) := fun _ hx ↦
  cubeNbhd_ten_incomingHull_diff_subset_postRegion cell h j
    ⟨subset_cubeNbhd 10 _ (preimage_postRegion_subset_preimage_incomingHull cell h j hx.1), hx.2⟩

/-! ### Seeds and ancestry of components -/

/-- **Every component of `Z_j` meets the creation set or the incoming hull** (Codex rs26 §2.1, the
component seed lemma): the enlargements of `Q′`, `P′`, `Ŷ`, `R_n` are chained to their seeds,
boxing keeps the seeds, and the seeds of `Z_j = Z^{[n_*]}` are `Q′ ∪ P′ ∪ Ŷ ∪ R_{n_*}`. -/
theorem regionComponent_meets_creationRegion_or_incomingHull [Finite ι] {j : ℕ}
    {x : ι → ZMod (Nc j)} (hx : x ∈ largeFieldRegion cell h j) :
    (regionComponent (largeFieldRegion cell h j) x ∩
      (creationRegion h j ∪ incomingHull cell h j)).Nonempty := by
  have hΩ : ∀ y ∈ smallFieldComplement cell h j, ∃ w ∈ (h j).hullQ ∪ (h j).hullP ∪
      incomingHull cell h j, ChainIn (smallFieldComplement cell h j) y w :=
    exists_chainIn_union_of_forall (exists_chainIn_union_of_forall
      (exists_chainIn_cubeNbhd 2 _) (exists_chainIn_cubeNbhd 4 _)) (exists_chainIn_cubeNbhd 8 _)
  obtain ⟨y, hy, hxy⟩ := exists_chainIn_creationStage_of_forall
    (fun _ _ ↦ exists_chainIn_boxing_of_forall) hΩ (h j).stop x hx
  refine ⟨y, ⟨hxy.mem hx, hxy⟩, ?_⟩
  rw [creationRegion, creationSet]
  rcases hy with ((hQ | hP) | hY) | hC
  · exact Or.inl (Or.inl (Or.inr hQ))
  · exact Or.inl (Or.inl (Or.inl hP))
  · exact Or.inr hY
  · exact Or.inl (Or.inr hC)

/-- **A component of `Z_j^post` has one parent** (Codex rs26 §3.1, (3.1); §2.1, second
assertion): if the cell maps factor through a parent map `q` preserving touching (as the floor
quotients do, `cellsTouch_cubeIndex`) and the cells of level `j` are onto, the parent cells of a
component `D` of `Z_j^post` lie in the component of `Z_{j+1}` of the parent of any of its cells;
components being equal or disjoint, it is the unique component of `Z_{j+1}` containing them. -/
theorem image_regionComponent_postRegion_subset {j : ℕ}
    (q : (ι → ZMod (Nc j)) → ι → ZMod (Nc (j + 1))) (hq : ∀ x, cell (j + 1) x = q (cell j x))
    (hqt : ∀ a b, CellsTouch a b → CellsTouch (q a) (q b)) (hsurj : Function.Surjective (cell j))
    (z : ι → ZMod (Nc j)) :
    q '' regionComponent (postRegion cell h j) z ⊆
      regionComponent (largeFieldRegion cell h (j + 1)) (q z) := by
  have hmaps : Set.MapsTo q (postRegion cell h j) (largeFieldRegion cell h (j + 1)) := fun p hp ↦ by
    obtain ⟨x, rfl⟩ := hsurj p
    exact cubeNbhd_ten_incomingHull_subset_largeFieldRegion cell h (j + 1)
      (subset_cubeNbhd 10 _ ⟨x, hp, hq x⟩)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨hmaps hp.1, hp.2.map hqt hmaps⟩

/-- **A component of `Z_{j+1}` meeting the incoming hull contains a component of `Z_j^post`**
(Codex rs26 §2.1, second assertion): under the hypotheses of
`image_regionComponent_postRegion_subset`, a cell `y` of the incoming hull in the component `C`
is the parent of a cell `p` of `Z_j^post`, and the parent cells of the component of `p` lie in
`C`. -/
theorem exists_image_regionComponent_postRegion_subset {j : ℕ}
    (q : (ι → ZMod (Nc j)) → ι → ZMod (Nc (j + 1))) (hq : ∀ x, cell (j + 1) x = q (cell j x))
    (hqt : ∀ a b, CellsTouch a b → CellsTouch (q a) (q b)) (hsurj : Function.Surjective (cell j))
    {w y : ι → ZMod (Nc (j + 1))}
    (hy : y ∈ regionComponent (largeFieldRegion cell h (j + 1)) w ∩ incomingHull cell h (j + 1)) :
    ∃ p ∈ postRegion cell h j, q p = y ∧
      q '' regionComponent (postRegion cell h j) p ⊆
        regionComponent (largeFieldRegion cell h (j + 1)) w := by
  obtain ⟨x, hx, rfl⟩ := hy.2
  refine ⟨cell j x, hx, (hq x).symm, ?_⟩
  rw [← regionComponent_eq_of_mem hy.1, hq x]
  exact image_regionComponent_postRegion_subset cell h q hq hqt hsurj _

/-- **A component of `Z_j` inside the incoming hull is the whole torus** (Codex rs26 §2.2): its
ten-cell enlargement lies in `Z_j` and meets it, so it is closed under neighbouring cells
(`eq_univ_of_cubeNbhd_one_subset`). -/
theorem regionComponent_eq_univ_of_subset_incomingHull {j : ℕ} [NeZero (Nc j)]
    {x : ι → ZMod (Nc j)} (hx : x ∈ largeFieldRegion cell h j)
    (hC : regionComponent (largeFieldRegion cell h j) x ⊆ incomingHull cell h j) :
    regionComponent (largeFieldRegion cell h j) x = univ := by
  refine eq_univ_of_cubeNbhd_one_subset ⟨x, mem_regionComponent_self hx⟩ ?_
  have h10 := cubeNbhd_inter_regionComponent_subset
    (cubeNbhd_ten_incomingHull_subset_largeFieldRegion cell h j) x
  rw [inter_eq_right.2 hC] at h10
  exact (cubeNbhd_mono_left (by norm_num) _).trans h10

/-- **A proper component is not made of cells of the previous post-region** (Codex rs26 §2.2):
if the cells of level `j + 1` are onto, the points of a component of `Z_{j+1}` other than the
whole torus do not all lie in cells of `Z_j^post`. -/
theorem not_preimage_regionComponent_subset_preimage_postRegion {j : ℕ} [NeZero (Nc (j + 1))]
    (hsurj : Function.Surjective (cell (j + 1))) {x : ι → ZMod (Nc (j + 1))}
    (hx : x ∈ largeFieldRegion cell h (j + 1))
    (hC : regionComponent (largeFieldRegion cell h (j + 1)) x ≠ univ) :
    ¬ cell (j + 1) ⁻¹' regionComponent (largeFieldRegion cell h (j + 1)) x ⊆
      cell j ⁻¹' postRegion cell h j := fun hsub ↦
  hC (regionComponent_eq_univ_of_subset_incomingHull cell h hx fun c hc ↦ by
    obtain ⟨y, rfl⟩ := hsurj c
    exact ⟨y, hsub hc, rfl⟩)

/-- **Strict containment of the ancestors** (Codex rs26 §2.2): a part `D` of `Z_j^post` lying, as
a set of points, in a component of `Z_{j+1}` other than the whole torus lies in it strictly. -/
theorem preimage_ssubset_preimage_regionComponent {j : ℕ} [NeZero (Nc (j + 1))]
    (hsurj : Function.Surjective (cell (j + 1))) {x : ι → ZMod (Nc (j + 1))}
    (hx : x ∈ largeFieldRegion cell h (j + 1))
    (hC : regionComponent (largeFieldRegion cell h (j + 1)) x ≠ univ)
    {D : Set (ι → ZMod (Nc j))} (hD : D ⊆ postRegion cell h j)
    (hDC : cell j ⁻¹' D ⊆ cell (j + 1) ⁻¹' regionComponent (largeFieldRegion cell h (j + 1)) x) :
    cell j ⁻¹' D ⊂ cell (j + 1) ⁻¹' regionComponent (largeFieldRegion cell h (j + 1)) x :=
  ssubset_iff_subset_not_subset.2 ⟨hDC, fun h' ↦
    not_preimage_regionComponent_subset_preimage_postRegion cell h hsurj hx hC
      (h'.trans (preimage_mono hD))⟩

/-- **The conditions under which `𝐑` may act on `C` at level `j`**: the class of components of
T. Bałaban, CMP 122 (1989) 175, p. 178, "(i) it is contained in a cube of the size `100 M R_k`,
(ii) in the preceding `N` renormalization steps no new large field regions were created inside
this component, and the previous regions contained in it satisfy the condition (i) on the
corresponding scales" ([CA] Def `4.15:def-histories`, (4.15.a), (ii′)). `C` is a component of
`Z_j` fitting in `100` cells per axis (i); with waiting depth `𝖭_j ≤ j`, `C` meets no creation
set `𝒲^∧_t`, `j - 𝖭_j < t ≤ j` (the first clause of (ii)); and every component of a region
`Z_t`, `j - 𝖭_j < t < j`, contained in `C` fits in `100` cells of level `t` (the tail of (ii)).
Containment is of point sets of the torus. -/
def AcceptsAction (Nwait : ℕ → ℕ) (j : ℕ) (C : Set (ι → ZMod (Nc j))) : Prop :=
  (∃ x ∈ largeFieldRegion cell h j, C = regionComponent (largeFieldRegion cell h j) x) ∧
    FitsIn 100 C ∧ Nwait j ≤ j ∧
    (∀ t, j - Nwait j < t → t ≤ j → Disjoint (cell j ⁻¹' C) (cell t ⁻¹' creationRegion h t)) ∧
    ∀ t, j - Nwait j < t → t < j → ∀ y ∈ largeFieldRegion cell h t,
      cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell j ⁻¹' C →
        FitsIn 100 (regionComponent (largeFieldRegion cell h t) y)

/-- **Witness**: with no waiting (`𝖭_j = 0`) every component of `Z_j` fitting in `100` cells per
axis accepts the action; both clauses of (ii) are then empty. -/
theorem acceptsAction_of_wait_eq_zero {Nwait : ℕ → ℕ} {j : ℕ} (hN : Nwait j = 0)
    {x : ι → ZMod (Nc j)} (hx : x ∈ largeFieldRegion cell h j)
    (hfit : FitsIn 100 (regionComponent (largeFieldRegion cell h j) x)) :
    AcceptsAction cell h Nwait j (regionComponent (largeFieldRegion cell h j) x) :=
  ⟨⟨x, hx, rfl⟩, hfit, by omega, fun t ht ht' ↦ by omega, fun t ht ht' ↦ by omega⟩

/-- **An admissible history up to level `k`** ([CA] Defs `4.15:def-creation-set`,
`4.15:def-histories`, `4.15:def-post-action-region`; the large-field recursion of the steps fixes
the tests, which enter only through the cube sets they produce): at every level `1 ≤ j ≤ k` the
run of the creation recursion stops at `n_*` (no cubes found at `n_*`, new cubes at every earlier
stage), and every component acted upon accepts the action (the class (i)–(ii) of CMP 122 p. 178,
the tail of (ii) included) and contains its residual. -/
def IsAdmissibleHistory (Nwait : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k →
    (h j).tested (h j).stop = ∅ ∧
    (∀ m < (h j).stop, ¬ (h j).tested m ⊆ creationCubes (h j).hullR (h j).tested m) ∧
    ∀ C ∈ (h j).acted, AcceptsAction cell h Nwait j C ∧ (h j).residual C ⊆ C

/-- **Witness**: a history whose steps find no cubes at stage `0`, stop there and act on nothing
is admissible, whatever its hulls. -/
theorem isAdmissibleHistory_of_quiet (Nwait : ℕ → ℕ) (k : ℕ)
    (hq : ∀ j, (h j).stop = 0 ∧ (h j).tested 0 = ∅ ∧ (h j).acted = ∅) :
    IsAdmissibleHistory cell h Nwait k := fun j _ _ ↦ by
  obtain ⟨h₁, h₂, h₃⟩ := hq j
  refine ⟨by rw [h₁, h₂], fun m hm ↦ by omega, fun C hC ↦ ?_⟩
  rw [h₃] at hC
  exact hC.elim

variable {cell h}

/-- **The post-region is part of the pre-region** along an admissible history:
`Z_j^post ⊆ Z_j` at every level `1 ≤ j ≤ k` (Divergences D-j, repaired). -/
theorem IsAdmissibleHistory.postRegion_subset_largeFieldRegion {Nwait : ℕ → ℕ} {k j : ℕ}
    (hh : IsAdmissibleHistory cell h Nwait k) (hj : 1 ≤ j) (hjk : j ≤ k) :
    postRegion cell h j ⊆ largeFieldRegion cell h j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  refine HistoryStep.afterActions_subset fun C hC ↦ ?_
  obtain ⟨⟨⟨x, -, rfl⟩, -⟩, hres⟩ := (hh _ hj hjk).2.2 C hC
  exact hres.trans (regionComponent_subset _ x)

/-- **A component acted upon at level `j` misses the creation set of level `j`**: in particular a
component in which a large-field region is created at level `j` is not acted upon at level `j`
(the waiting depth is at least `1`). -/
theorem AcceptsAction.disjoint_creationRegion_self {Nwait : ℕ → ℕ} {j : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C) (hN : 1 ≤ Nwait j) :
    Disjoint (cell j ⁻¹' C) (cell j ⁻¹' creationRegion h j) := by
  have := hC.2.2.1
  exact hC.2.2.2.1 j (by omega) le_rfl

/-- **The creations before the waiting window are the only ones allowed inside an acted
component**: a creation at level `t ≤ j` inside a component acted upon at level `j` is at least
`𝖭_j` levels old ([CA] proof of Def `4.15:def-no-creation`). -/
theorem AcceptsAction.le_sub_of_not_disjoint {Nwait : ℕ → ℕ} {j t : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C) (htj : t ≤ j)
    (ht : ¬ Disjoint (cell j ⁻¹' C) (cell t ⁻¹' creationRegion h t)) : t + Nwait j ≤ j := by
  have := hC.2.2.1
  by_contra hlt
  exact ht (hC.2.2.2.1 t (by omega) htj)

/-- **The tail of condition (ii)** (CMP 122 p. 178, "the previous regions contained in it satisfy
the condition (i) on the corresponding scales"): a component of `Z_t`, `j - 𝖭_j < t < j`, lying
in a component acted upon at level `j` fits in `100` cells of level `t`. -/
theorem AcceptsAction.fitsIn_of_subset {Nwait : ℕ → ℕ} {j t : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C) (ht : j - Nwait j < t)
    (htj : t < j) {y : ι → ZMod (Nc t)} (hy : y ∈ largeFieldRegion cell h t)
    (hyC : cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell j ⁻¹' C) :
    FitsIn 100 (regionComponent (largeFieldRegion cell h t) y) :=
  hC.2.2.2.2 t ht htj y hy hyC

/-! ### The literal reading of the waiting clause (iii): an audit -/

variable (cell h) in
/-- **A pending occurrence on the literal reading of the waiting clause** ([CA] Def
`4.15:def-no-creation` (iii); Codex rs26 §2.3, §8.1 item 2): a component `D` of `Z_t`,
`1 ≤ t < j`, is pending at level `j` if no component acted upon at a level `t ≤ s < j` contains
it as a set of points. This is the reading under audit, not a clause of `IsAdmissibleHistory`
(Divergences row m16). -/
def IsPendingAt (j t : ℕ) (D : Set (ι → ZMod (Nc t))) : Prop :=
  1 ≤ t ∧ t < j ∧
    (∃ y ∈ largeFieldRegion cell h t, D = regionComponent (largeFieldRegion cell h t) y) ∧
    ∀ s, t ≤ s → s < j → ∀ C ∈ (h s).acted, ¬ cell t ⁻¹' D ⊆ cell s ⁻¹' C

variable (cell h) in
/-- **Condition (iii) on the literal reading**: no pending occurrence lies strictly inside `C`
as a set of points (Codex rs26 §2.3). -/
def NoPendingInside (j : ℕ) (C : Set (ι → ZMod (Nc j))) : Prop :=
  ∀ t (D : Set (ι → ZMod (Nc t))), IsPendingAt cell h j t D → ¬ cell t ⁻¹' D ⊂ cell j ⁻¹' C

/-- **The literal reading deadlocks** (Codex rs26 §2.3, the proposed
`not_first_action_on_proper_component_of_literal_waiting` of §8.1 item 2): if nothing is acted
upon below level `j + 1`, a component `C` of `Z_{j+1}` accepting the action with a positive
waiting depth, other than the whole torus, violates (iii) on the literal reading, when the cells
are onto and factor through a touching-preserving parent map (the physical cells,
`physicalCell_succ_apply`, `cellsTouch_cubeIndex`). Its seed is not a creation (ii′), so it is a
component `D` of `Z_j^post = Z_j` (`exists_image_regionComponent_postRegion_subset`), still
pending, and strictly inside `C` (`preimage_ssubset_preimage_regionComponent`). By induction on
the first action level, on that reading nothing proper is ever acted upon (e.g. more than `100`
cells per axis, `not_fitsIn_univ`). The properness premise is needed: Codex rs26 §2.4. -/
theorem not_noPendingInside_of_acceptsAction [Finite ι] {Nwait : ℕ → ℕ} {j : ℕ}
    [NeZero (Nc (j + 1))]
    (q : (ι → ZMod (Nc j)) → ι → ZMod (Nc (j + 1))) (hq : ∀ x, cell (j + 1) x = q (cell j x))
    (hqt : ∀ a b, CellsTouch a b → CellsTouch (q a) (q b)) (hsurj : Function.Surjective (cell j))
    (hsurj' : Function.Surjective (cell (j + 1))) (hfirst : ∀ s, 1 ≤ s → s ≤ j → (h s).acted = ∅)
    {C : Set (ι → ZMod (Nc (j + 1)))} (hC : AcceptsAction cell h Nwait (j + 1) C)
    (hN : 1 ≤ Nwait (j + 1)) (hCu : C ≠ univ) :
    ¬ NoPendingInside cell h (j + 1) C := by
  intro hiii
  have hdisj := hC.disjoint_creationRegion_self hN
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := hC
  obtain ⟨y, hyC, hy⟩ := regionComponent_meets_creationRegion_or_incomingHull cell h hx
  obtain ⟨z, rfl⟩ := hsurj' y
  rcases hy with hW | hY
  · exact Set.disjoint_left.1 hdisj hyC hW
  obtain ⟨p, hp, -, hpC⟩ :=
    exists_image_regionComponent_postRegion_subset cell h q hq hqt hsurj ⟨hyC, hY⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hp
  have hpost := postRegion_eq_of_acted_eq_empty cell h hj (hfirst j hj le_rfl)
  refine hiii j (regionComponent (postRegion cell h j) p) ⟨hj, by omega, ⟨p, hpost ▸ hp,
    by rw [hpost]⟩, fun s hs hs' C' hC' ↦ ?_⟩ ?_
  · simp [hfirst s (by omega) (by omega)] at hC'
  · refine preimage_ssubset_preimage_regionComponent cell h hsurj' hx hCu
      (regionComponent_subset _ p) fun w hw ↦ ?_
    rw [Set.mem_preimage, hq w]
    exact hpC ⟨_, hw, rfl⟩

/-! ### Residuals and the whole-component condition -/

/-- **Two components acted upon at a level that meet are equal**: they are components of the
same region `Z_j`. -/
theorem IsAdmissibleHistory.eq_of_mem_acted {Nwait : ℕ → ℕ} {k j : ℕ}
    (hh : IsAdmissibleHistory cell h Nwait k) (hj : 1 ≤ j) (hjk : j ≤ k)
    {Y Y' : Set (ι → ZMod (Nc j))} (hY : Y ∈ (h j).acted) (hY' : Y' ∈ (h j).acted)
    {z : ι → ZMod (Nc j)} (hz : z ∈ Y) (hz' : z ∈ Y') : Y = Y' := by
  obtain ⟨⟨⟨x, -, rfl⟩, -⟩, -⟩ := (hh j hj hjk).2.2 Y hY
  obtain ⟨⟨⟨x', -, rfl⟩, -⟩, -⟩ := (hh j hj hjk).2.2 Y' hY'
  exact (regionComponent_eq_of_mem hz).symm.trans (regionComponent_eq_of_mem hz')

/-- **The residual is the post-region inside the component** ([CA] I
(4.15.post-action-region-a), `S(X) := Λ_j(τ)ᶜ ∩ X`): along an admissible history the recorded
residual of a component acted upon is `Z_j^post ∩ X`. -/
theorem IsAdmissibleHistory.residual_eq_postRegion_inter {Nwait : ℕ → ℕ} {k j : ℕ}
    (hh : IsAdmissibleHistory cell h Nwait k) (hj : 1 ≤ j) (hjk : j ≤ k)
    {Y : Set (ι → ZMod (Nc j))} (hY : Y ∈ (h j).acted) :
    (h j).residual Y = postRegion cell h j ∩ Y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  ext z
  refine ⟨fun hz ↦ ⟨Or.inr (mem_iUnion₂.2 ⟨Y, hY, hz⟩), ((hh _ hj hjk).2.2 Y hY).2 hz⟩, ?_⟩
  rintro ⟨⟨-, hn⟩ | hz, hzY⟩
  · exact (hn ⟨Y, hY, hzY⟩).elim
  · obtain ⟨Y', hY', hz'⟩ := mem_iUnion₂.1 hz
    rwa [hh.eq_of_mem_acted hj hjk hY hY' hzY (((hh _ hj hjk).2.2 Y' hY').2 hz')]

/-- **The two forms of the whole-component condition agree** ([CA] I Def
`4.15:def-post-action-region`): along an admissible history, every residual of level `j` is `∅`
or the whole component if and only if `Z_j^post` is the union of a set of components of `Z_j`
that contains every component not acted upon. -/
theorem IsAdmissibleHistory.isWholeComponent_iff {Nwait : ℕ → ℕ} {k j : ℕ}
    (hh : IsAdmissibleHistory cell h Nwait k) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (h j).IsWholeComponent ↔ ∃ 𝒞 : Set (Set (ι → ZMod (Nc j))),
      (∀ D ∈ 𝒞, ∃ x ∈ largeFieldRegion cell h j,
        D = regionComponent (largeFieldRegion cell h j) x) ∧
      (∀ x ∈ largeFieldRegion cell h j,
        regionComponent (largeFieldRegion cell h j) x ∉ (h j).acted →
          regionComponent (largeFieldRegion cell h j) x ∈ 𝒞) ∧
      postRegion cell h j = ⋃₀ 𝒞 := by
  set Z := largeFieldRegion cell h j with hZ
  have hcomp : ∀ Y ∈ (h j).acted, ∃ x ∈ Z, Y = regionComponent Z x :=
    fun Y hY ↦ ((hh j hj hjk).2.2 Y hY).1.1
  have hmeet : ∀ {x y z}, z ∈ regionComponent Z x → z ∈ regionComponent Z y →
      regionComponent Z x = regionComponent Z y := fun hx hy ↦
    (regionComponent_eq_of_mem hx).symm.trans (regionComponent_eq_of_mem hy)
  have hpost : postRegion cell h j = (h j).afterActions Z := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl
  constructor
  · intro hw
    refine ⟨{D | ∃ x ∈ Z, D = regionComponent Z x ∧ (D ∉ (h j).acted ∨ (h j).residual D = D)},
      fun D ⟨x, hx, hD, _⟩ ↦ ⟨x, hx, hD⟩, fun x hx hn ↦ ⟨x, hx, rfl, Or.inl hn⟩, ?_⟩
    rw [hpost]
    ext z
    constructor
    · rintro (⟨hzZ, hn⟩ | hz)
      · refine ⟨regionComponent Z z, ⟨z, hzZ, rfl, Or.inl fun hc ↦ hn ⟨_, hc, ?_⟩⟩, ?_⟩ <;>
          exact mem_regionComponent_self hzZ
      · obtain ⟨Y, hY, hzY⟩ := mem_iUnion₂.1 hz
        obtain ⟨x, hx, rfl⟩ := hcomp Y hY
        rcases hw _ hY with h0 | h1
        · rw [h0] at hzY
          exact hzY.elim
        · exact ⟨_, ⟨x, hx, rfl, Or.inr h1⟩, h1 ▸ hzY⟩
    · rintro ⟨D, ⟨x, hx, rfl, hD⟩, hzD⟩
      by_cases hA : regionComponent Z x ∈ (h j).acted
      · rcases hD with hD | hD
        · exact (hD hA).elim
        · exact Or.inr (mem_iUnion₂.2 ⟨_, hA, hD.symm ▸ hzD⟩)
      · refine Or.inl ⟨regionComponent_subset Z x hzD, fun ⟨Y, hY, hzY⟩ ↦ hA ?_⟩
        obtain ⟨y, -, rfl⟩ := hcomp Y hY
        rwa [hmeet hzD hzY]
  · rintro ⟨𝒞, h𝒞, -, hU⟩ Y hY
    rw [hh.residual_eq_postRegion_inter hj hjk hY, hU]
    obtain ⟨y, -, rfl⟩ := hcomp Y hY
    by_cases hY𝒞 : regionComponent Z y ∈ 𝒞
    · exact Or.inr (inter_eq_right.2 (subset_sUnion_of_mem hY𝒞))
    · refine Or.inl (eq_empty_of_forall_notMem fun z ⟨⟨D, hD, hzD⟩, hzY⟩ ↦ hY𝒞 ?_)
      obtain ⟨x, -, rfl⟩ := h𝒞 D hD
      rwa [← hmeet hzD hzY]

/-! ### Volume loss on the torus cells -/

/-- **A walk that stays below `s < N` does not wrap** (Codex rs26 §6.1, the first exit): if
`(w + m).val < s` for every integer `|m| ≤ |T|`, then `(w + T).val = w.val + T` in `ℤ`. A wrap
would pass through the residue `N - 1 ≥ s` (an exit upwards from `s - 1`, or downwards from `0`). -/
theorem val_add_intCast_eq_of_forall_val_lt {N s : ℕ} [NeZero N] (hsN : s < N) (w : ZMod N)
    {T : ℤ} (hw : ∀ m : ℤ, |m| ≤ |T| → (w + (m : ZMod N)).val < s) :
    ((w + (T : ZMod N)).val : ℤ) = w.val + T := by
  have hval : ∀ m : ℤ, ((w + (m : ZMod N)).val : ℤ) = (w.val + m) % N := fun m ↦ by
    rw [← ZMod.val_intCast]
    congr 2
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hwN : (w.val : ℤ) < N := by exact_mod_cast ZMod.val_lt w
  have hs' : (s : ℤ) < N := by exact_mod_cast hsN
  have hlast : ((N : ℤ) - 1) % N = N - 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hval]
  refine Int.emod_eq_of_lt (not_lt.1 fun hneg ↦ ?_) (not_le.1 fun hpos ↦ ?_)
  · have h := hw (-(w.val : ℤ) - 1) (by
      rw [abs_of_neg (by omega : -(w.val : ℤ) - 1 < 0), abs_of_neg (by omega : T < 0)]
      omega)
    rw [← Nat.cast_lt (α := ℤ), hval, show (w.val : ℤ) + (-(w.val : ℤ) - 1) = (N - 1) + N * (-1)
      by ring, Int.add_mul_emod_self_left, hlast] at h
    omega
  · have h := hw (N - 1 - w.val) (by
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ N - 1 - w.val), abs_of_pos (by omega : 0 < T)]
      omega)
    rw [← Nat.cast_lt (α := ℤ), hval, show (w.val : ℤ) + (N - 1 - w.val) = N - 1 by ring,
      hlast] at h
    omega

/-- **Volume loss on the cells of a torus, nonwrapping** (research note RS18 r3 (3.2); Codex rs26
(6.1)–(6.2)): if the `r`-cell enlargement of `A` lies in `C`, and `C` fits in `s < N` cells per
axis, then `(1 + 2r/s)^{|ι|} |A| ≤ |C|`. A coordinate path from `a ∈ A` stays in `C`, so its lift
cannot leave `[0, s)` (`val_add_intCast_eq_of_forall_val_lt`): the enlargement lifts to `ℤ^ι`
without wrapping, whatever `r`. -/
theorem card_mul_le_card_of_cubeNbhd_subset_of_lt [Fintype ι] {N s r : ℕ} [NeZero N]
    (hs : 0 < s) (hsN : s < N) {A C : Finset (ι → ZMod N)}
    (hC : FitsIn s (C : Set (ι → ZMod N))) (hA : cubeNbhd r (A : Set (ι → ZMod N)) ⊆ C) :
    (1 + 2 * r / s : ℝ) ^ Fintype.card ι * A.card ≤ C.card := by
  classical
  obtain ⟨y, hy⟩ := hC
  set φ : (ι → ZMod N) → ι → ℤ := fun c ν ↦ ((c ν - y ν).val : ℤ) with hφ
  have hφi : Function.Injective φ := fun c c' h ↦ funext fun ν ↦ by
    have := congrFun h ν
    simp only [hφ, Nat.cast_inj] at this
    simpa using ZMod.val_injective N this
  have hmem : ∀ a ∈ A, ∀ t : ι → ℤ, (∀ ν, |t ν| ≤ r) → (a + fun ν ↦ (t ν : ZMod N)) ∈ C :=
    fun a ha t ht ↦ hA ⟨-t, fun ν ↦ by simpa using ht ν, by
      have e : ((a + fun ν ↦ (t ν : ZMod N)) + fun ν ↦ ((-t) ν : ZMod N)) = a :=
        funext fun ν ↦ by simp
      rw [e]
      exact ha⟩
  have key := Finset.card_mul_le_card_of_forall_add_mem (A := A.image φ) (C := C.image φ)
    (y := 0) (r := r) hs (fun x hx ν ↦ by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      have := hy c hc ν
      simp only [hφ, Pi.zero_apply, zero_add, Nat.cast_nonneg, true_and]
      exact_mod_cast this) fun x hx t ht ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      refine Finset.mem_image.2 ⟨_, hmem a ha t ht, funext fun ν ↦ ?_⟩
      have hw := val_add_intCast_eq_of_forall_val_lt hsN (a ν - y ν) (T := t ν) fun m hm ↦ by
        have h := hy _ (hmem a ha (Pi.single ν m) fun μ ↦ by
          rcases eq_or_ne μ ν with rfl | hμ
          · simpa using hm.trans (ht μ)
          · simp [Pi.single_eq_of_ne hμ]) ν
        simpa [sub_add_eq_add_sub] using h
      simp only [hφ, Pi.add_apply]
      rw [← hw]
      congr 2
      ring
  rwa [Finset.card_image_of_injective _ hφi, Finset.card_image_of_injective _ hφi] at key

/-- **Volume loss on the cells of a torus** (research note RS18 r3 (3.2)): if the `r`-cell
enlargement of `A` lies in `C`, and `C` fits in `s` cells per axis with `s + r ≤ N`, then
`(1 + 2r/s)^{|ι|} |A| ≤ |C|`; for `r > 0` this is `card_mul_le_card_of_cubeNbhd_subset_of_lt`, for
`r = 0` it is `A ⊆ C`. -/
theorem card_mul_le_card_of_cubeNbhd_subset [Fintype ι] {N s r : ℕ} [NeZero N] (hs : 0 < s)
    (hsr : s + r ≤ N) {A C : Finset (ι → ZMod N)} (hC : FitsIn s (C : Set (ι → ZMod N)))
    (hA : cubeNbhd r (A : Set (ι → ZMod N)) ⊆ C) :
    (1 + 2 * r / s : ℝ) ^ Fintype.card ι * A.card ≤ C.card := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hAC : A ⊆ C := fun a ha ↦ hA (subset_cubeNbhd 0 _ (Finset.mem_coe.2 ha))
    simpa using Finset.card_le_card hAC
  · exact card_mul_le_card_of_cubeNbhd_subset_of_lt hs (by omega) hC hA

/-- **A component of `Z_j` acted upon by nothing survives into `Z_j^post`**: if every component
acted upon at level `j ≥ 1` misses the component `C` of `Z_j`, then `C ⊆ Z_j^post`. -/
theorem regionComponent_subset_postRegion {j : ℕ} (hj : 1 ≤ j) (x : ι → ZMod (Nc j))
    (hC : ∀ D ∈ (h j).acted, Disjoint D (regionComponent (largeFieldRegion cell h j) x)) :
    regionComponent (largeFieldRegion cell h j) x ⊆ postRegion cell h j := fun _ hy ↦
  diff_sUnion_acted_subset_postRegion cell h hj ⟨hy.1, fun ⟨D, hD, hyD⟩ ↦
    Set.disjoint_left.1 (hC D hD) hyD hy⟩

/-- **The volume-loss step of a history** (research note RS18 r3 (3.2) at `C_box = 100`, `r = 10`,
through (3.11)): for a component `C` of `Z_j` fitting in `100` cells per axis on a torus of more
than `100` cells, `(6/5)^d |Ŷ_j ∩ C| ≤ |C|`; the number of ancestors in `C` is free. -/
theorem ncard_incomingHull_inter_regionComponent_le [Fintype ι] {j : ℕ} (hN : 100 < Nc j)
    (x : ι → ZMod (Nc j)) (hfit : FitsIn 100 (regionComponent (largeFieldRegion cell h j) x)) :
    (1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι *
        (incomingHull cell h j ∩ regionComponent (largeFieldRegion cell h j) x).ncard ≤
      (regionComponent (largeFieldRegion cell h j) x).ncard := by
  classical
  have : NeZero (Nc j) := ⟨by omega⟩
  have hsub := cubeNbhd_inter_regionComponent_subset
    (cubeNbhd_ten_incomingHull_subset_largeFieldRegion cell h j) x
  have key := card_mul_le_card_of_cubeNbhd_subset_of_lt (r := 10) (s := 100) (by norm_num) hN
    (A := (incomingHull cell h j ∩ regionComponent (largeFieldRegion cell h j) x).toFinset)
    (C := (regionComponent (largeFieldRegion cell h j) x).toFinset) (by simpa using hfit)
    (by simpa using hsub)
  simp only [Nat.cast_ofNat] at key
  rwa [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']

/-- **One transition of a family of ancestors, in sites** (research note RS18 r3 (3.1)–(3.2)
through (3.11); Codex rs26 (6.3)): let the cells of level `t + 1` all have `v` sites, let
`D ⊆ Z_t^post` lie, as a set of sites, in the union of a finite family `ℰ` of components of
`Z_{t+1}`, each fitting in `100` cells (torus of more than `100` cells). Then
`(6/5)^d |D| ≤ |⋃ ℰ|` in sites. The parents are not assumed unique, nor their number bounded: the
part of `D` in a parent `E` lies in `Ŷ_{t+1} ∩ E`, and distinct components are disjoint. -/
theorem mul_ncard_preimage_le_of_subset_biUnion [Fintype ι] [Finite X] {t v : ℕ}
    (hv : ∀ S, (cell (t + 1) ⁻¹' S).ncard = v * S.ncard) (hN : 100 < Nc (t + 1))
    (ℰ : Finset (Set (ι → ZMod (Nc (t + 1)))))
    (hℰ : ∀ E ∈ ℰ, (∃ x, E = regionComponent (largeFieldRegion cell h (t + 1)) x) ∧ FitsIn 100 E)
    {D : Set (ι → ZMod (Nc t))} (hD : D ⊆ postRegion cell h t)
    (hDC : cell t ⁻¹' D ⊆ cell (t + 1) ⁻¹' ⋃ E ∈ ℰ, E) :
    (1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι * (cell t ⁻¹' D).ncard ≤
      (cell (t + 1) ⁻¹' ⋃ E ∈ ℰ, E).ncard := by
  classical
  set H := incomingHull cell h (t + 1)
  have hE : ∀ E ∈ ℰ, (1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι * (H ∩ E).ncard ≤ E.ncard :=
    fun E hE ↦ by
      obtain ⟨⟨x, rfl⟩, hfit⟩ := hℰ E hE
      exact ncard_incomingHull_inter_regionComponent_le hN x hfit
  have hdisj : (ℰ : Set (Set (ι → ZMod (Nc (t + 1))))).PairwiseDisjoint
      fun E ↦ cell (t + 1) ⁻¹' E := by
    intro E hE E' hE' hne
    obtain ⟨⟨x, rfl⟩, -⟩ := hℰ E hE
    obtain ⟨⟨x', rfl⟩, -⟩ := hℰ E' hE'
    rcases regionComponent_eq_or_disjoint _ x x' with heq | hd
    · exact absurd heq hne
    · exact hd.preimage _
  have h₁ : cell t ⁻¹' D ⊆ ⋃ E ∈ ℰ, cell (t + 1) ⁻¹' (H ∩ E) := fun y hy ↦ by
    have hH := preimage_postRegion_subset_preimage_incomingHull cell h t (hD hy)
    have hy' := hDC hy
    simp only [Set.preimage_iUnion₂, Set.mem_iUnion₂] at hy'
    obtain ⟨E, hE, hyE⟩ := hy'
    exact Set.mem_iUnion₂.2 ⟨E, hE, hH, hyE⟩
  have h₂ : ((cell t ⁻¹' D).ncard : ℝ) ≤ ∑ E ∈ ℰ, (v : ℝ) * (H ∩ E).ncard := by
    have := (Set.ncard_le_ncard h₁ (Set.toFinite _)).trans (Finset.set_ncard_biUnion_le ℰ _)
    simp only [hv] at this
    exact_mod_cast this
  have h₃ : ((cell (t + 1) ⁻¹' ⋃ E ∈ ℰ, E).ncard : ℝ) = ∑ E ∈ ℰ, (v : ℝ) * E.ncard := by
    rw [Set.preimage_iUnion₂]
    have := Set.Finite.ncard_biUnion ℰ.finite_toSet (fun _ _ ↦ Set.toFinite _) hdisj
    rw [finsum_mem_coe_finset] at this
    simp only [Finset.mem_coe, hv] at this
    rw [this]
    push_cast
    rfl
  rw [h₃]
  calc (1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι * (cell t ⁻¹' D).ncard
      ≤ (1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι * ∑ E ∈ ℰ, (v : ℝ) * (H ∩ E).ncard := by gcongr
    _ = ∑ E ∈ ℰ, (v : ℝ) * ((1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι * (H ∩ E).ncard) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ E ∈ ℰ, (v : ℝ) * E.ncard :=
      Finset.sum_le_sum fun E hE' ↦ mul_le_mul_of_nonneg_left (hE E hE') (Nat.cast_nonneg v)

/-- **One transition of a surviving chain, in sites** (research note RS18 r3 (3.1)–(3.2) through
(3.11)): let the cells of level `t + 1` all have `v` sites, let `D ⊆ Z_t^post` lie, as a set of
sites, in a component `C` of `Z_{t+1}` fitting in `100` cells (torus of more than `100` cells).
Then `(6/5)^d |D| ≤ |C|` in sites (`mul_ncard_preimage_le_of_subset_biUnion` with `ℰ = {C}`). -/
theorem mul_ncard_preimage_le_of_subset_postRegion [Fintype ι] [Finite X] {t v : ℕ}
    (hv : ∀ S, (cell (t + 1) ⁻¹' S).ncard = v * S.ncard) (hN : 100 < Nc (t + 1))
    (x : ι → ZMod (Nc (t + 1)))
    (hfit : FitsIn 100 (regionComponent (largeFieldRegion cell h (t + 1)) x))
    {D : Set (ι → ZMod (Nc t))} (hD : D ⊆ postRegion cell h t)
    (hDC : cell t ⁻¹' D ⊆ cell (t + 1) ⁻¹' regionComponent (largeFieldRegion cell h (t + 1)) x) :
    (1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι * (cell t ⁻¹' D).ncard ≤
      (cell (t + 1) ⁻¹' regionComponent (largeFieldRegion cell h (t + 1)) x).ncard := by
  classical
  have key := mul_ncard_preimage_le_of_subset_biUnion hv hN
    {regionComponent (largeFieldRegion cell h (t + 1)) x}
    (fun E hE ↦ by
      rw [Finset.mem_singleton.1 hE]
      exact ⟨⟨x, rfl⟩, hfit⟩) hD (by simpa using hDC)
  simpa using key

/-- **The volume-loss rate along a forest of ancestors** (Codex rs26 §6.4, (6.3)–(6.4); research
note RS18 r3 (3.3)–(3.4)): let `S k` be sets of cells of the levels `t₀ + k`, `k ≤ n`, such that
for `k < n`, `S k ⊆ Z_{t₀+k}^post` (every member survives the actions of its level), `S (k + 1)` is
the union of a finite family of components of `Z_{t₀+k+1}`, each fitting in `100` cells (torus of
more than `100` cells, cells of a common number of sites per level), and `S k` lies in `S (k + 1)`
as a set of sites. Then `((6/5)^d)^n |S 0| ≤ |S n|` in sites, whatever the number of ancestors and
of parents at each level; no unique ancestor is assumed. -/
theorem pow_mul_ncard_preimage_le_of_ancestor_families [Fintype ι] [Finite X] (t₀ n : ℕ)
    (v : ℕ → ℕ) (S : (k : ℕ) → Set (ι → ZMod (Nc (t₀ + k))))
    (hv : ∀ k < n, ∀ S', (cell (t₀ + k + 1) ⁻¹' S').ncard = v k * S'.ncard)
    (hN : ∀ k < n, 100 < Nc (t₀ + k + 1)) (hpost : ∀ k < n, S k ⊆ postRegion cell h (t₀ + k))
    (hfam : ∀ k < n, ∃ ℰ : Finset (Set (ι → ZMod (Nc (t₀ + k + 1)))),
      S (k + 1) = (⋃ E ∈ ℰ, E) ∧
        ∀ E ∈ ℰ, (∃ x, E = regionComponent (largeFieldRegion cell h (t₀ + k + 1)) x) ∧
          FitsIn 100 E)
    (hnest : ∀ k < n, cell (t₀ + k) ⁻¹' S k ⊆ cell (t₀ + k + 1) ⁻¹' S (k + 1)) :
    ((1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι) ^ n * (cell t₀ ⁻¹' S 0).ncard ≤
      (cell (t₀ + n) ⁻¹' S n).ncard := by
  refine pow_mul_le_of_forall_mul_le_succ (m := fun k ↦ ((cell (t₀ + k) ⁻¹' S k).ncard : ℝ))
    (by positivity) fun k hk ↦ ?_
  obtain ⟨ℰ, hℰ, hcomp⟩ := hfam k hk
  have hℰ' : S (k + 1) = ⋃ E ∈ ℰ, E := hℰ
  have key := mul_ncard_preimage_le_of_subset_biUnion (t := t₀ + k) (hv k hk) (hN k hk)
    ℰ hcomp (hpost k hk) (hℰ' ▸ hnest k hk)
  change _ ≤ ((cell (t₀ + k + 1) ⁻¹' S (k + 1)).ncard : ℝ)
  rw [hℰ']
  exact key

/-- **The volume-loss rate along a surviving chain** (research note RS18 r3 (3.3)–(3.4); the
repair of T. Bałaban, CMP 122 (1989) 355, p. 364, (1.31), Divergences D-i): let `C k` be sets of
cells of the levels `t₀ + k`, `k ≤ n`, such that for `k < n`, `C k ⊆ Z_{t₀+k}^post` (it survives the
actions of its level), `C (k + 1)` is a component of `Z_{t₀+k+1}` fitting in `100` cells (torus of
more than `100` cells, cells of a common number of sites per level), and `C k` lies in `C (k + 1)`
as a set of sites. Then `((6/5)^d)^n |C 0| ≤ |C n|` in sites: in `d = 4`, the oldest surviving
region has at most `e^{-c_* n}` times the sites of the last, `c_* = 4 log (6/5)`
(`Real.exp_four_mul_log_six_div_five`), whatever the number of ancestors
(`pow_mul_ncard_preimage_le_of_ancestor_families` with one component per level). -/
theorem pow_mul_ncard_preimage_le_of_chain [Fintype ι] [Finite X] (t₀ n : ℕ) (v : ℕ → ℕ)
    (C : (k : ℕ) → Set (ι → ZMod (Nc (t₀ + k))))
    (hv : ∀ k < n, ∀ S, (cell (t₀ + k + 1) ⁻¹' S).ncard = v k * S.ncard)
    (hN : ∀ k < n, 100 < Nc (t₀ + k + 1)) (hpost : ∀ k < n, C k ⊆ postRegion cell h (t₀ + k))
    (hcomp : ∀ k < n, ∃ x, C (k + 1) = regionComponent (largeFieldRegion cell h (t₀ + k + 1)) x ∧
      FitsIn 100 (C (k + 1)))
    (hnest : ∀ k < n, cell (t₀ + k) ⁻¹' C k ⊆ cell (t₀ + k + 1) ⁻¹' C (k + 1)) :
    ((1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι) ^ n * (cell t₀ ⁻¹' C 0).ncard ≤
      (cell (t₀ + n) ⁻¹' C n).ncard := by
  classical
  refine pow_mul_ncard_preimage_le_of_ancestor_families t₀ n v C hv hN hpost
    (fun k hk ↦ ?_) hnest
  obtain ⟨x, hx, hfit⟩ := hcomp k hk
  refine ⟨{C (k + 1)}, by simp, fun E hE ↦ ?_⟩
  rw [Finset.mem_singleton.1 hE]
  exact ⟨⟨x, hx⟩, hfit⟩

end LatticeGauge.LargeField
