/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.Regions

/-!
# The collar exploration of a step

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-decomposition, L33741–33803: after the cube tests
of step `t` have fixed `Ω_t` and the failed union `R` of the bond-cube tests, an *exploration*
enlarges the excluded region until its exterior collar and its rim pass the narrower tests. The
recursion is II-4-11 (L33765–33789); it is the creation recursion of the carrier
(`creationStage`) with no boxing (`creationStage id`), whose stage cubes `A_n = 𝖪(I_n) ∪ 𝖱_n^lo`
are produced by the collar and rim answers.

The geometry enters through three maps on the coarse cells `C = ι → ZMod Nc` of `𝒫_t` and the
bonds `B` (the level-`k` bonds of `𝔛`): the collar `Col(𝒴)` of a coarse region (L33743–33748), the
rim `rim(Z)` (L33755–33756) and the cubes `𝖪(I)` hit by a set of bonds (L33756–33757), here
arguments of the recursion. Given an *answer* `(I^♮, 𝖱^♮)` (L33764–33765), from
`𝖱_0 = R′`:

* `explorationState`: `(𝖱_n, ⋃_{i<n} 𝔅_i, ⋃_{i<n} ℭ_i)`;
* `exploredBonds` `𝔅_n = Col(Λ^{[n]}) ∖ ⋃_{i<n} 𝔅_i`, `Λ^{[n]} = (Z^{[n]})ᶜ`,
  `Z^{[n]} = Z[𝖱_n] = (Ω_tᶜ)̃² ∪ 𝖱_n^∼` (`stageRegion`); `exploredRims`
  `ℭ_n = rim(Z^{[n]}) ∖ ⋃_{i<n} ℭ_i`; `foundBonds` `I_n = 𝔅_n ∩ I^♮`; `foundRims`
  `𝖱_n^lo = ℭ_n ∩ 𝖱^♮`; `foundCubes` `A_n = 𝖪(I_n) ∪ 𝖱_n^lo`, so that
  `𝖱_{n+1} = 𝖱_n ∪ A_n` (`explorationState_fst`: `𝖱_n = creationCubes R′ A n`);
* `explorationStop`: the first `n_*` with `I_{n_*} = 𝖱_{n_*}^lo = ∅` (L33783–33785); it exists
  for finite cells and bonds (`exists_foundBonds_eq_empty_and_foundRims_eq_empty`), "since
  successive nonempty answers consume new members of finite sets";
* the outcome `Ξ = (R, I, 𝖱^lo)`, `I = ⋃_{n<n_*} I_n`, `𝖱^lo = ⋃_{n<n_*} 𝖱_n^lo`
  (`explorationBonds`, `explorationRims`), the explored sets `E^T = ⋃_{n≤n_*} 𝔅_n`,
  `E^H = ⋃_{n≤n_*} ℭ_n` (`exploredBondSet`, `exploredRimSet`; L33786–33789);
* `IsAdmissibleOutcome`: a triple is admissible if its recursion with its own answer explores
  every member of `I` and `𝖱^lo` (L33790–33791);
* `explorationRegion`: the output `Z_t = Z^{[n_*]}` (II-4-27), the stage set of the creation
  recursion without boxing at the stopping stage; `explorationRegion_eq` is the printed form
  `Z_t = (Ω_tᶜ)̃² ∪ (R′ ∪ 𝖪(I) ∪ 𝖱^lo)^∼` (L33795–33799) when `𝖪` reads a relation between
  bonds and cubes;
* `explorationEvent`: the event of the fluctuation factor `χ^∧(Ξ)` (II-11-11, L33810–33820) as
  the intersection of the passing and failing sets of the tests it multiplies; the narrower
  passing set of `χ_b^1 = χ_b − χ_b^0` is `pass_b ∖ pass_b^0` (`indicator_diff_eq_sub`).
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

section Exploration

variable {ι : Type*} {Nc : ℕ} {B : Type*}
  (col : Set (ι → ZMod Nc) → Set B) (rim : Set (ι → ZMod Nc) → Set (ι → ZMod Nc))
  (hit : Set B → Set (ι → ZMod Nc)) (Ωc R' : Set (ι → ZMod Nc)) (Ia : Set B)
  (Ra : Set (ι → ZMod Nc))

/-- **The state of the exploration after `n` stages** (YM3_main.tex II-4-11, L33765–33781):
`(𝖱_n, ⋃_{i<n} 𝔅_i, ⋃_{i<n} ℭ_i)`, from `𝖱_0 = R′` and the answer `(I^♮, 𝖱^♮)`. -/
def explorationState : ℕ → Set (ι → ZMod Nc) × Set B × Set (ι → ZMod Nc)
  | 0 => (R', ∅, ∅)
  | n + 1 =>
    let s := explorationState n
    let Bn := col (stageRegion Ωc s.1)ᶜ \ s.2.1
    let Cn := rim (stageRegion Ωc s.1) \ s.2.2
    (s.1 ∪ hit (Bn ∩ Ia) ∪ (Cn ∩ Ra), s.2.1 ∪ Bn, s.2.2 ∪ Cn)

/-- **The bonds explored at stage `n`** `𝔅_n = Col(Λ^{[n]}) ∖ ⋃_{i<n} 𝔅_i`,
`Λ^{[n]} = Z[𝖱_n]ᶜ` (II-4-11). -/
def exploredBonds (n : ℕ) : Set B :=
  col (stageRegion Ωc (explorationState col rim hit Ωc R' Ia Ra n).1)ᶜ \
    (explorationState col rim hit Ωc R' Ia Ra n).2.1

/-- **The rim cubes explored at stage `n`** `ℭ_n = rim(Z^{[n]}) ∖ ⋃_{i<n} ℭ_i` (II-4-11). -/
def exploredRims (n : ℕ) : Set (ι → ZMod Nc) :=
  rim (stageRegion Ωc (explorationState col rim hit Ωc R' Ia Ra n).1) \
    (explorationState col rim hit Ωc R' Ia Ra n).2.2

/-- **The failed collar bonds of stage `n`** `I_n = 𝔅_n ∩ I^♮` (II-4-11). -/
def foundBonds (n : ℕ) : Set B :=
  exploredBonds col rim hit Ωc R' Ia Ra n ∩ Ia

/-- **The failed rim cubes of stage `n`** `𝖱_n^lo = ℭ_n ∩ 𝖱^♮` (II-4-11). -/
def foundRims (n : ℕ) : Set (ι → ZMod Nc) :=
  exploredRims col rim hit Ωc R' Ia Ra n ∩ Ra

/-- **The cubes found at stage `n`** `A_n = 𝖪(I_n) ∪ 𝖱_n^lo`, by which `𝖱_{n+1} = 𝖱_n ∪ A_n`
(II-4-11; the carrier's `HistoryStep.tested`). -/
def foundCubes (n : ℕ) : Set (ι → ZMod Nc) :=
  hit (foundBonds col rim hit Ωc R' Ia Ra n) ∪ foundRims col rim hit Ωc R' Ia Ra n

theorem explorationState_succ_fst (n : ℕ) :
    (explorationState col rim hit Ωc R' Ia Ra (n + 1)).1 =
      (explorationState col rim hit Ωc R' Ia Ra n).1 ∪ foundCubes col rim hit Ωc R' Ia Ra n :=
  union_assoc _ _ _

/-- **The cubes of the stages are those of the creation recursion**: `𝖱_n = R′ ∪ ⋃_{m<n} A_m`. -/
theorem explorationState_fst (n : ℕ) :
    (explorationState col rim hit Ωc R' Ia Ra n).1 =
      creationCubes R' (foundCubes col rim hit Ωc R' Ia Ra) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [explorationState_succ_fst, ih]; rfl

/-- **The explored bonds of the earlier stages** `⋃_{i<n} 𝔅_i`. -/
theorem explorationState_snd_fst (n : ℕ) :
    (explorationState col rim hit Ωc R' Ia Ra n).2.1 =
      ⋃ i < n, exploredBonds col rim hit Ωc R' Ia Ra i := by
  induction n with
  | zero => simp [explorationState]
  | succ n ih =>
    change (explorationState col rim hit Ωc R' Ia Ra n).2.1 ∪
      exploredBonds col rim hit Ωc R' Ia Ra n = _
    rw [ih]
    ext b
    simp only [mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr h

/-- **The explored rim cubes of the earlier stages** `⋃_{i<n} ℭ_i`. -/
theorem explorationState_snd_snd (n : ℕ) :
    (explorationState col rim hit Ωc R' Ia Ra n).2.2 =
      ⋃ i < n, exploredRims col rim hit Ωc R' Ia Ra i := by
  induction n with
  | zero => simp [explorationState]
  | succ n ih =>
    change (explorationState col rim hit Ωc R' Ia Ra n).2.2 ∪
      exploredRims col rim hit Ωc R' Ia Ra n = _
    rw [ih]
    ext b
    simp only [mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr h

/-- **Each bond is explored at most once** (L33782–33783: `𝔅_n ∩ 𝔅_i = ∅` for `i < n`). -/
theorem disjoint_exploredBonds {i n : ℕ} (hin : i < n) :
    Disjoint (exploredBonds col rim hit Ωc R' Ia Ra n) (exploredBonds col rim hit Ωc R' Ia Ra i) :=
  disjoint_left.2 fun b hb hb' ↦ hb.2 (by
    rw [explorationState_snd_fst]
    exact Set.mem_iUnion₂_of_mem hin hb')

/-- **Each rim cube is explored at most once** (L33782–33783: `ℭ_n ∩ ℭ_i = ∅` for `i < n`). -/
theorem disjoint_exploredRims {i n : ℕ} (hin : i < n) :
    Disjoint (exploredRims col rim hit Ωc R' Ia Ra n) (exploredRims col rim hit Ωc R' Ia Ra i) :=
  disjoint_left.2 fun c hc hc' ↦ hc.2 (by
    rw [explorationState_snd_snd]
    exact Set.mem_iUnion₂_of_mem hin hc')

/-- **The stopping stage** `n_*`: the first stage with `I_{n_*} = 𝖱_{n_*}^lo = ∅`
(L33783–33785). It exists for finite cells and bonds
(`exists_foundBonds_eq_empty_and_foundRims_eq_empty`); `sInf` of the empty set is not reached. -/
noncomputable def explorationStop : ℕ :=
  sInf {n | foundBonds col rim hit Ωc R' Ia Ra n = ∅ ∧ foundRims col rim hit Ωc R' Ia Ra n = ∅}

/-- **Successive nonempty answers consume new members of finite sets** (L33784–33785): some stage
finds neither a collar bond nor a rim cube. -/
theorem exists_foundBonds_eq_empty_and_foundRims_eq_empty [Finite ι] [Finite B] [NeZero Nc] :
    ∃ n, foundBonds col rim hit Ωc R' Ia Ra n = ∅ ∧ foundRims col rim hit Ωc R' Ia Ra n = ∅ := by
  by_contra hne
  push Not at hne
  have key : ∀ n, n ≤ ((explorationState col rim hit Ωc R' Ia Ra n).2.1).ncard +
      ((explorationState col rim hit Ωc R' Ia Ra n).2.2).ncard := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      change n + 1 ≤ ((explorationState col rim hit Ωc R' Ia Ra n).2.1 ∪
          exploredBonds col rim hit Ωc R' Ia Ra n).ncard +
        ((explorationState col rim hit Ωc R' Ia Ra n).2.2 ∪
          exploredRims col rim hit Ωc R' Ia Ra n).ncard
      have hB : ((explorationState col rim hit Ωc R' Ia Ra n).2.1 ∪
          exploredBonds col rim hit Ωc R' Ia Ra n).ncard =
          ((explorationState col rim hit Ωc R' Ia Ra n).2.1).ncard +
          (exploredBonds col rim hit Ωc R' Ia Ra n).ncard :=
        ncard_union_eq (disjoint_right.2 fun b hb ↦ hb.2) (toFinite _) (toFinite _)
      have hC : ((explorationState col rim hit Ωc R' Ia Ra n).2.2 ∪
          exploredRims col rim hit Ωc R' Ia Ra n).ncard =
          ((explorationState col rim hit Ωc R' Ia Ra n).2.2).ncard +
          (exploredRims col rim hit Ωc R' Ia Ra n).ncard :=
        ncard_union_eq (disjoint_right.2 fun b hb ↦ hb.2) (toFinite _) (toFinite _)
      rw [hB, hC]
      have hpos : 1 ≤ (exploredBonds col rim hit Ωc R' Ia Ra n).ncard +
          (exploredRims col rim hit Ωc R' Ia Ra n).ncard := by
        by_cases h : foundBonds col rim hit Ωc R' Ia Ra n = ∅
        · obtain ⟨c, hc⟩ := hne n h
          have := (ncard_pos (toFinite _)).2 ⟨c, hc.1⟩
          omega
        · obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 h
          have := (ncard_pos (toFinite _)).2 ⟨b, hb.1⟩
          omega
      omega
  have hB := ncard_le_card ((explorationState col rim hit Ωc R' Ia Ra
    (Nat.card B + Nat.card (ι → ZMod Nc) + 1)).2.1)
  have hC := ncard_le_card ((explorationState col rim hit Ωc R' Ia Ra
    (Nat.card B + Nat.card (ι → ZMod Nc) + 1)).2.2)
  have := key (Nat.card B + Nat.card (ι → ZMod Nc) + 1)
  omega

/-- **The stopping stage is the first stage finding nothing.** -/
theorem isLeast_explorationStop [Finite ι] [Finite B] [NeZero Nc] :
    IsLeast {n | foundBonds col rim hit Ωc R' Ia Ra n = ∅ ∧
      foundRims col rim hit Ωc R' Ia Ra n = ∅} (explorationStop col rim hit Ωc R' Ia Ra) :=
  ⟨Nat.sInf_mem (exists_foundBonds_eq_empty_and_foundRims_eq_empty col rim hit Ωc R' Ia Ra),
    fun _ hn ↦ Nat.sInf_le hn⟩

/-- **The failed collar bonds of the outcome** `I = ⋃_{n<n_*} I_n` (L33786–33787). -/
def explorationBonds : Set B :=
  ⋃ n < explorationStop col rim hit Ωc R' Ia Ra, foundBonds col rim hit Ωc R' Ia Ra n

/-- **The failed rim cubes of the outcome** `𝖱^lo = ⋃_{n<n_*} 𝖱_n^lo` (L33787–33788). -/
def explorationRims : Set (ι → ZMod Nc) :=
  ⋃ n < explorationStop col rim hit Ωc R' Ia Ra, foundRims col rim hit Ωc R' Ia Ra n

/-- **The explored bonds** `E^T = ⋃_{n≤n_*} 𝔅_n` (L33788–33789). -/
def exploredBondSet : Set B :=
  ⋃ n ≤ explorationStop col rim hit Ωc R' Ia Ra, exploredBonds col rim hit Ωc R' Ia Ra n

/-- **The explored rim cubes** `E^H = ⋃_{n≤n_*} ℭ_n` (L33788–33789). -/
def exploredRimSet : Set (ι → ZMod Nc) :=
  ⋃ n ≤ explorationStop col rim hit Ωc R' Ia Ra, exploredRims col rim hit Ωc R' Ia Ra n

/-- **The output region** `Z_t = Z^{[n_*]}` of the exploration (II-4-27): the stage set of the
creation recursion without boxing (`creationStage id`) at the stopping stage. -/
noncomputable def explorationRegion : Set (ι → ZMod Nc) :=
  creationStage id Ωc R' (foundCubes col rim hit Ωc R' Ia Ra)
    (explorationStop col rim hit Ωc R' Ia Ra)

/-- **The printed output** (II-4-27, L33795–33799): `Z_t = (Ω_tᶜ)̃² ∪ (R′ ∪ 𝖪(I) ∪ 𝖱^lo)^∼`,
for a map `𝖪` reading a relation between bonds and cubes (the cubes hit by a set of bonds,
L33756–33757). -/
theorem explorationRegion_eq {rel : B → (ι → ZMod Nc) → Prop}
    (hhit : ∀ I, hit I = {c | ∃ b ∈ I, rel b c}) :
    explorationRegion col rim hit Ωc R' Ia Ra =
      stageRegion Ωc (R' ∪ hit (explorationBonds col rim hit Ωc R' Ia Ra) ∪
        explorationRims col rim hit Ωc R' Ia Ra) := by
  rw [explorationRegion, creationStage_id, creationCubes_eq]
  congr 1
  ext c
  simp only [explorationBonds, explorationRims, foundCubes, hhit, mem_union, mem_iUnion,
    mem_ofPred_eq, exists_prop]
  constructor
  · rintro (h | ⟨m, hm, ⟨b, hb, hbc⟩ | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨b, ⟨m, hm, hb⟩, hbc⟩)
    · exact Or.inr ⟨m, hm, h⟩
  · rintro ((h | ⟨b, ⟨m, hm, hb⟩, hbc⟩) | ⟨m, hm, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, Or.inl ⟨b, hb, hbc⟩⟩
    · exact Or.inr ⟨m, hm, Or.inr h⟩

/-- **A triple is admissible** if its recursion with its own answer explores every member of `I`
and `𝖱^lo` (L33790–33791): the outcome `(R, I, 𝖱^lo)` with `R′` the hull of `R` is admissible when
the exploration from `R′` with the answer `(I, 𝖱^lo)` explores `I` and `𝖱^lo`. -/
def IsAdmissibleOutcome (I : Set B) (Rlo : Set (ι → ZMod Nc)) : Prop :=
  I ⊆ exploredBondSet col rim hit Ωc R' I Rlo ∧ Rlo ⊆ exploredRimSet col rim hit Ωc R' I Rlo

/-- **The found cubes of the stages before the stop** are the cubes hit by the failed collar bonds
and the failed rim cubes of the outcome (`⋃_{n<n_*} A_n = 𝖪(I) ∪ 𝖱^lo`), for a map `𝖪` reading a
relation between bonds and cubes (L33756–33757). -/
theorem iUnion_foundCubes {rel : B → (ι → ZMod Nc) → Prop}
    (hhit : ∀ I, hit I = {c | ∃ b ∈ I, rel b c}) :
    ⋃ n < explorationStop col rim hit Ωc R' Ia Ra, foundCubes col rim hit Ωc R' Ia Ra n =
      hit (explorationBonds col rim hit Ωc R' Ia Ra) ∪ explorationRims col rim hit Ωc R' Ia Ra := by
  ext c
  simp only [foundCubes, explorationBonds, explorationRims, hhit, mem_union, mem_iUnion,
    mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨n, hn, ⟨b, hb, hbc⟩ | h⟩
    · exact Or.inl ⟨b, ⟨n, hn, hb⟩, hbc⟩
    · exact Or.inr ⟨n, hn, h⟩
  · rintro (⟨b, ⟨n, hn, hb⟩, hbc⟩ | ⟨n, hn, h⟩)
    · exact ⟨n, hn, Or.inl ⟨b, hb, hbc⟩⟩
    · exact ⟨n, hn, Or.inr h⟩

/-- **The outcome of an admissible triple is its own answer** (L33786–33791): if the recursion
with the answer `(I, 𝖱^lo)` explores every member of `I`, its failed collar bonds are `I` (a member
explored at the stopping stage would be a failed bond there, but `I_{n_*} = ∅`). -/
theorem explorationBonds_eq_of_isAdmissibleOutcome [Finite ι] [Finite B] [NeZero Nc]
    {I : Set B} {Rlo : Set (ι → ZMod Nc)} (h : IsAdmissibleOutcome col rim hit Ωc R' I Rlo) :
    explorationBonds col rim hit Ωc R' I Rlo = I := by
  refine subset_antisymm (iUnion₂_subset fun n _ ↦ inter_subset_right) fun b hb ↦ ?_
  obtain ⟨n, hn, hbn⟩ := mem_iUnion₂.1 (h.1 hb)
  rcases lt_or_eq_of_le hn with hn | rfl
  · exact mem_iUnion₂.2 ⟨n, hn, hbn, hb⟩
  · have hstop := (isLeast_explorationStop col rim hit Ωc R' I Rlo).1.1
    exact absurd (show b ∈ foundBonds col rim hit Ωc R' I Rlo _ from ⟨hbn, hb⟩)
      (by rw [hstop]; exact notMem_empty b)

/-- **The failed rim cubes of an admissible triple are its own** (L33786–33791). -/
theorem explorationRims_eq_of_isAdmissibleOutcome [Finite ι] [Finite B] [NeZero Nc]
    {I : Set B} {Rlo : Set (ι → ZMod Nc)} (h : IsAdmissibleOutcome col rim hit Ωc R' I Rlo) :
    explorationRims col rim hit Ωc R' I Rlo = Rlo := by
  refine subset_antisymm (iUnion₂_subset fun n _ ↦ inter_subset_right) fun c hc ↦ ?_
  obtain ⟨n, hn, hcn⟩ := mem_iUnion₂.1 (h.2 hc)
  rcases lt_or_eq_of_le hn with hn | rfl
  · exact mem_iUnion₂.2 ⟨n, hn, hcn, hc⟩
  · have hstop := (isLeast_explorationStop col rim hit Ωc R' I Rlo).1.2
    exact absurd (show c ∈ foundRims col rim hit Ωc R' I Rlo _ from ⟨hcn, hc⟩)
      (by rw [hstop]; exact notMem_empty c)

/-- **The recursion reads its answer only on the explored sets** (YM3_main.tex L33982–33985: "At
each stage the recursion asks only for the answer on the newly explored sets"): if a second answer
agrees with the first on the sets the first explores before stage `n`, the two recursions agree up
to stage `n`. -/
theorem explorationState_congr_answer {Ib : Set B} {Rb : Set (ι → ZMod Nc)} {n : ℕ}
    (h : ∀ m < n, exploredBonds col rim hit Ωc R' Ia Ra m ∩ Ia =
        exploredBonds col rim hit Ωc R' Ia Ra m ∩ Ib ∧
      exploredRims col rim hit Ωc R' Ia Ra m ∩ Ra =
        exploredRims col rim hit Ωc R' Ia Ra m ∩ Rb) :
    explorationState col rim hit Ωc R' Ia Ra n = explorationState col rim hit Ωc R' Ib Rb n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih fun m hm ↦ h m (Nat.lt_succ_of_lt hm)
    obtain ⟨hB, hC⟩ := h n (Nat.lt_succ_self n)
    have hEB : exploredBonds col rim hit Ωc R' Ia Ra n =
        exploredBonds col rim hit Ωc R' Ib Rb n := by
      unfold exploredBonds; rw [ih']
    have hER : exploredRims col rim hit Ωc R' Ia Ra n =
        exploredRims col rim hit Ωc R' Ib Rb n := by
      unfold exploredRims; rw [ih']
    have e (Ix : Set B) (Rx : Set (ι → ZMod Nc)) :
        explorationState col rim hit Ωc R' Ix Rx (n + 1) =
          ((explorationState col rim hit Ωc R' Ix Rx n).1 ∪
              hit (exploredBonds col rim hit Ωc R' Ix Rx n ∩ Ix) ∪
                (exploredRims col rim hit Ωc R' Ix Rx n ∩ Rx),
            (explorationState col rim hit Ωc R' Ix Rx n).2.1 ∪
              exploredBonds col rim hit Ωc R' Ix Rx n,
            (explorationState col rim hit Ωc R' Ix Rx n).2.2 ∪
              exploredRims col rim hit Ωc R' Ix Rx n) :=
      rfl
    rw [e, e, hB, hC, ih', hEB, hER]

/-- **Two answers agreeing on the explored sets have the same exploration** (L33982–33986): the
same stopping stage, the same outcome `(I, 𝖱^lo)` and the same explored sets `E^T`, `E^H`. -/
theorem exploration_congr_answer [Finite ι] [Finite B] [NeZero Nc] {Ib : Set B}
    {Rb : Set (ι → ZMod Nc)}
    (h : ∀ m ≤ explorationStop col rim hit Ωc R' Ia Ra,
      exploredBonds col rim hit Ωc R' Ia Ra m ∩ Ia =
          exploredBonds col rim hit Ωc R' Ia Ra m ∩ Ib ∧
        exploredRims col rim hit Ωc R' Ia Ra m ∩ Ra =
          exploredRims col rim hit Ωc R' Ia Ra m ∩ Rb) :
    explorationStop col rim hit Ωc R' Ib Rb = explorationStop col rim hit Ωc R' Ia Ra ∧
      explorationBonds col rim hit Ωc R' Ib Rb = explorationBonds col rim hit Ωc R' Ia Ra ∧
      explorationRims col rim hit Ωc R' Ib Rb = explorationRims col rim hit Ωc R' Ia Ra ∧
      exploredBondSet col rim hit Ωc R' Ib Rb = exploredBondSet col rim hit Ωc R' Ia Ra ∧
      exploredRimSet col rim hit Ωc R' Ib Rb = exploredRimSet col rim hit Ωc R' Ia Ra := by
  have hst (n : ℕ) (hn : n ≤ explorationStop col rim hit Ωc R' Ia Ra) :
      explorationState col rim hit Ωc R' Ia Ra n = explorationState col rim hit Ωc R' Ib Rb n :=
    explorationState_congr_answer col rim hit Ωc R' Ia Ra fun m hm ↦ h m (by omega)
  have hEB (n : ℕ) (hn : n ≤ explorationStop col rim hit Ωc R' Ia Ra) :
      exploredBonds col rim hit Ωc R' Ib Rb n = exploredBonds col rim hit Ωc R' Ia Ra n := by
    unfold exploredBonds; rw [hst n hn]
  have hER (n : ℕ) (hn : n ≤ explorationStop col rim hit Ωc R' Ia Ra) :
      exploredRims col rim hit Ωc R' Ib Rb n = exploredRims col rim hit Ωc R' Ia Ra n := by
    unfold exploredRims; rw [hst n hn]
  have hFB (n : ℕ) (hn : n ≤ explorationStop col rim hit Ωc R' Ia Ra) :
      foundBonds col rim hit Ωc R' Ib Rb n = foundBonds col rim hit Ωc R' Ia Ra n := by
    unfold foundBonds; rw [hEB n hn, (h n hn).1]
  have hFR (n : ℕ) (hn : n ≤ explorationStop col rim hit Ωc R' Ia Ra) :
      foundRims col rim hit Ωc R' Ib Rb n = foundRims col rim hit Ωc R' Ia Ra n := by
    unfold foundRims; rw [hER n hn, (h n hn).2]
  have hA := isLeast_explorationStop col rim hit Ωc R' Ia Ra
  have hB := isLeast_explorationStop col rim hit Ωc R' Ib Rb
  have hle : explorationStop col rim hit Ωc R' Ib Rb ≤ explorationStop col rim hit Ωc R' Ia Ra :=
    hB.2 ⟨(hFB _ le_rfl).trans hA.1.1, (hFR _ le_rfl).trans hA.1.2⟩
  have hstop : explorationStop col rim hit Ωc R' Ib Rb = explorationStop col rim hit Ωc R' Ia Ra :=
    le_antisymm hle (hA.2 ⟨(hFB _ hle).symm.trans hB.1.1, (hFR _ hle).symm.trans hB.1.2⟩)
  refine ⟨hstop, ?_, ?_, ?_, ?_⟩
  · unfold explorationBonds
    rw [hstop]
    exact iUnion₂_congr fun n hn ↦ hFB n hn.le
  · unfold explorationRims
    rw [hstop]
    exact iUnion₂_congr fun n hn ↦ hFR n hn.le
  · unfold exploredBondSet
    rw [hstop]
    exact iUnion₂_congr fun n hn ↦ hEB n hn
  · unfold exploredRimSet
    rw [hstop]
    exact iUnion₂_congr fun n hn ↦ hER n hn

end Exploration

/-! ### The fluctuation factor of an outcome -/

section Event

variable {Ω T B C : Type*}

/-- **The event of the fluctuation factor** `χ^∧(Ξ)` (YM3_main.tex II-11-11, L33810–33820): the
fields failing the bond-cube test `χ^{(k)}(□′)` at every test cube `□′ ⊂ R` (`inR`), passing
`χ_b` on `𝔘(R) ∖ E^T`, passing `χ_b^1` on `I`, `χ_b^0` on `E^T ∖ I`, failing `lo(c)` on `𝖱^lo`
and passing it on `E^H ∖ 𝖱^lo`. The tests are given by their passing sets (`passK`, `pass`,
`pass0`, `passLo`); the passing set of `χ_b^1 = χ_b − χ_b^0` is `pass b ∖ pass0 b`
(`indicator_diff_eq_sub`). Its indicator is the product II-11-11. -/
def explorationEvent (passK : T → Set Ω) (inR : Set T) (pass pass0 : B → Set Ω)
    (passLo : C → Set Ω) (U ET I : Set B) (EH Rlo : Set C) : Set Ω :=
  (⋂ q ∈ inR, (passK q)ᶜ) ∩ (⋂ b ∈ U \ ET, pass b) ∩ (⋂ b ∈ I, pass b \ pass0 b) ∩
    (⋂ b ∈ ET \ I, pass0 b) ∩ (⋂ c ∈ Rlo, (passLo c)ᶜ) ∩ ⋂ c ∈ EH \ Rlo, passLo c

/-- **`χ_b^1 = χ_b − χ_b^0`** (L33728): when the narrower test implies the wider one, the indicator
of `pass ∖ pass0` is the difference of the indicators. -/
theorem indicator_diff_eq_sub {s s₀ : Set Ω} (h : s₀ ⊆ s) (ω : Ω) :
    (s \ s₀).indicator (1 : Ω → ℤ) ω = s.indicator 1 ω - s₀.indicator 1 ω := by
  by_cases h₀ : ω ∈ s₀
  · simp [h₀, h h₀]
  · by_cases hs : ω ∈ s <;> simp [h₀, hs]

end Event

/-! ### The partition of the fluctuation factors -/

section Partition

variable {ι Ω T B : Type*} {Nc : ℕ} [Finite ι] [Finite B] [NeZero Nc]
  (col : Set (ι → ZMod Nc) → Set B) (rim : Set (ι → ZMod Nc) → Set (ι → ZMod Nc))
  (hit : Set B → Set (ι → ZMod Nc)) (Ωc R' : Set (ι → ZMod Nc))

/-- **An admissible outcome passing its fluctuation factor is the exploration of the field's
answer** (YM3_main.tex L33994–34001: "The remaining factors give the actual answer on `E^T` and
`E^H`. Induction through the recursion identifies this triple with the outcome just
constructed"): on `E^T` the outcome's `I` is the set where `χ_b^0` fails, on `E^H` its `𝖱^lo` the
set where `lo` fails, so the recursion of the outcome is that of the answer
`I^♮ = {b : χ_b^0 = 0}`, `𝖱^♮ = {c : lo(c) = 0}` (`exploration_congr_answer`) and the outcome is the
exploration's (`explorationBonds_eq_of_isAdmissibleOutcome`). -/
theorem eq_exploration_of_mem_explorationEvent {passK : T → Set Ω} {inR : Set T}
    {pass pass0 : B → Set Ω} {passLo : (ι → ZMod Nc) → Set Ω} {U : Set B} {ω : Ω}
    {I : Set B} {Rlo : Set (ι → ZMod Nc)} (hI : IsAdmissibleOutcome col rim hit Ωc R' I Rlo)
    (hω : ω ∈ explorationEvent passK inR pass pass0 passLo U
      (exploredBondSet col rim hit Ωc R' I Rlo) I (exploredRimSet col rim hit Ωc R' I Rlo) Rlo) :
    I = explorationBonds col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c} ∧
      Rlo = explorationRims col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c} := by
  obtain ⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hω
  have key := exploration_congr_answer col rim hit Ωc R' I Rlo (Ib := {b | ω ∉ pass0 b})
    (Rb := {c | ω ∉ passLo c}) fun m hm ↦ by
      constructor
      · ext b
        refine ⟨fun hb ↦ ⟨hb.1, (mem_iInter₂.1 h3 b hb.2).2⟩, fun hb ↦ ⟨hb.1, ?_⟩⟩
        by_contra hbI
        exact hb.2 (mem_iInter₂.1 h4 b ⟨mem_iUnion₂.2 ⟨m, hm, hb.1⟩, hbI⟩)
      · ext c
        refine ⟨fun hc ↦ ⟨hc.1, mem_iInter₂.1 h5 c hc.2⟩, fun hc ↦ ⟨hc.1, ?_⟩⟩
        by_contra hcR
        exact hc.2 (mem_iInter₂.1 h6 c ⟨mem_iUnion₂.2 ⟨m, hm, hc.1⟩, hcR⟩)
  exact ⟨(explorationBonds_eq_of_isAdmissibleOutcome col rim hit Ωc R' hI).symm.trans key.2.1.symm,
    (explorationRims_eq_of_isAdmissibleOutcome col rim hit Ωc R' hI).symm.trans key.2.2.1.symm⟩

/-- **A bond explored before the stop is failed iff it is in the answer** (II-4-11): a member of
`𝔅_m`, `m ≤ n_*`, is in `I = ⋃_{n<n_*} I_n` iff it is in `I^♮` (`I_{n_*} = ∅`). -/
theorem mem_explorationBonds_iff {Ia : Set B} {Ra : Set (ι → ZMod Nc)} {m : ℕ}
    (hm : m ≤ explorationStop col rim hit Ωc R' Ia Ra) {b : B}
    (hb : b ∈ exploredBonds col rim hit Ωc R' Ia Ra m) :
    b ∈ explorationBonds col rim hit Ωc R' Ia Ra ↔ b ∈ Ia := by
  refine ⟨fun hbI ↦ ?_, fun hba ↦ ?_⟩
  · obtain ⟨n, -, hbn⟩ := mem_iUnion₂.1 hbI
    exact hbn.2
  · rcases lt_or_eq_of_le hm with hm | rfl
    · exact mem_iUnion₂.2 ⟨m, hm, hb, hba⟩
    · exact absurd (show b ∈ foundBonds col rim hit Ωc R' Ia Ra _ from ⟨hb, hba⟩)
        (by rw [(isLeast_explorationStop col rim hit Ωc R' Ia Ra).1.1]; exact notMem_empty b)

/-- **A rim cube explored before the stop is failed iff it is in the answer** (II-4-11): a member
of `ℭ_m`, `m ≤ n_*`, is in `𝖱^lo` iff it is in `𝖱^♮` (`𝖱^lo_{n_*} = ∅`). -/
theorem mem_explorationRims_iff {Ia : Set B} {Ra : Set (ι → ZMod Nc)} {m : ℕ}
    (hm : m ≤ explorationStop col rim hit Ωc R' Ia Ra) {c : ι → ZMod Nc}
    (hc : c ∈ exploredRims col rim hit Ωc R' Ia Ra m) :
    c ∈ explorationRims col rim hit Ωc R' Ia Ra ↔ c ∈ Ra := by
  refine ⟨fun hcR ↦ ?_, fun hca ↦ ?_⟩
  · obtain ⟨n, -, hcn⟩ := mem_iUnion₂.1 hcR
    exact hcn.2
  · rcases lt_or_eq_of_le hm with hm | rfl
    · exact mem_iUnion₂.2 ⟨m, hm, hc, hca⟩
    · exact absurd (show c ∈ foundRims col rim hit Ωc R' Ia Ra _ from ⟨hc, hca⟩)
        (by rw [(isLeast_explorationStop col rim hit Ωc R' Ia Ra).1.2]; exact notMem_empty c)

/-- **Replacing the answer by its discovered parts leaves the exploration unchanged**
(YM3_main.tex L33986–33989: "Replacing the answer by the union of its discovered parts therefore
leaves every stage unchanged, by induction up to the stopping time"): the exploration with the
answer `(I, 𝖱^lo)` produced by `(I^♮, 𝖱^♮)` has the same stop, outcome and explored sets. -/
theorem exploration_explorationBonds (Ia : Set B) (Ra : Set (ι → ZMod Nc)) :
    explorationStop col rim hit Ωc R' (explorationBonds col rim hit Ωc R' Ia Ra)
        (explorationRims col rim hit Ωc R' Ia Ra) = explorationStop col rim hit Ωc R' Ia Ra ∧
      explorationBonds col rim hit Ωc R' (explorationBonds col rim hit Ωc R' Ia Ra)
        (explorationRims col rim hit Ωc R' Ia Ra) = explorationBonds col rim hit Ωc R' Ia Ra ∧
      explorationRims col rim hit Ωc R' (explorationBonds col rim hit Ωc R' Ia Ra)
        (explorationRims col rim hit Ωc R' Ia Ra) = explorationRims col rim hit Ωc R' Ia Ra ∧
      exploredBondSet col rim hit Ωc R' (explorationBonds col rim hit Ωc R' Ia Ra)
        (explorationRims col rim hit Ωc R' Ia Ra) = exploredBondSet col rim hit Ωc R' Ia Ra ∧
      exploredRimSet col rim hit Ωc R' (explorationBonds col rim hit Ωc R' Ia Ra)
        (explorationRims col rim hit Ωc R' Ia Ra) = exploredRimSet col rim hit Ωc R' Ia Ra :=
  exploration_congr_answer col rim hit Ωc R' Ia Ra fun m hm ↦
    ⟨by ext b; exact ⟨fun h ↦ ⟨h.1, (mem_explorationBonds_iff col rim hit Ωc R' hm h.1).2 h.2⟩,
        fun h ↦ ⟨h.1, (mem_explorationBonds_iff col rim hit Ωc R' hm h.1).1 h.2⟩⟩,
      by ext c; exact ⟨fun h ↦ ⟨h.1, (mem_explorationRims_iff col rim hit Ωc R' hm h.1).2 h.2⟩,
        fun h ↦ ⟨h.1, (mem_explorationRims_iff col rim hit Ωc R' hm h.1).1 h.2⟩⟩⟩

/-- **The exploration of any answer is an admissible outcome** (YM3_main.tex L33989–33992: "Its
outcome is admissible"): its recursion with its own answer explores every member of `I` and
`𝖱^lo` (`exploration_explorationBonds`). -/
theorem isAdmissibleOutcome_exploration (Ia : Set B) (Ra : Set (ι → ZMod Nc)) :
    IsAdmissibleOutcome col rim hit Ωc R' (explorationBonds col rim hit Ωc R' Ia Ra)
      (explorationRims col rim hit Ωc R' Ia Ra) := by
  obtain ⟨-, -, -, hET, hEH⟩ := exploration_explorationBonds col rim hit Ωc R' Ia Ra
  refine ⟨fun b hb ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hET]
    obtain ⟨n, hn, hbn⟩ := mem_iUnion₂.1 hb
    exact mem_iUnion₂.2 ⟨n, hn.le, hbn.1⟩
  · rw [hEH]
    obtain ⟨n, hn, hcn⟩ := mem_iUnion₂.1 hc
    exact mem_iUnion₂.2 ⟨n, hn.le, hcn.1⟩

/-- **The exploration of the field's answer is an admissible outcome passing its fluctuation
factor** (YM3_main.tex L33980–33997, reduction to the explored bonds): run II-4-11 with the answer
`I^♮ = {b : χ_b^0 = 0}`, `𝖱^♮ = {c : lo(c) = 0}`; the outcome `(R, I, 𝖱^lo)` is admissible
(`isAdmissibleOutcome_exploration`), and every factor of II-11-11 is one at a field failing the
cube tests of `R` and passing `χ_b` on `𝔘(R)`, provided the explored bonds lie in `𝔘(R)` (`hET`).
At the history objects `hET` is eq:history-explored-small (L33955–33975),
`ConstructionData.exploredBondSet_subset_unexploredBonds` (HistoryPartition). The source's answer
`I^♮ = {χ_b^1 = 1}` agrees with this one on `𝔘(R)`. -/
theorem mem_explorationEvent_exploration {passK : T → Set Ω} {inR : Set T}
    {pass pass0 : B → Set Ω} {passLo : (ι → ZMod Nc) → Set Ω} {U : Set B} {ω : Ω}
    (hR : ∀ q ∈ inR, ω ∉ passK q) (hU : ∀ b ∈ U, ω ∈ pass b)
    (hET : exploredBondSet col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c} ⊆ U) :
    IsAdmissibleOutcome col rim hit Ωc R'
        (explorationBonds col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c})
        (explorationRims col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c}) ∧
      ω ∈ explorationEvent passK inR pass pass0 passLo U
        (exploredBondSet col rim hit Ωc R'
          (explorationBonds col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c})
          (explorationRims col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c}))
        (explorationBonds col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c})
        (exploredRimSet col rim hit Ωc R'
          (explorationBonds col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c})
          (explorationRims col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c}))
        (explorationRims col rim hit Ωc R' {b | ω ∉ pass0 b} {c | ω ∉ passLo c}) := by
  set Ia : Set B := {b | ω ∉ pass0 b}
  set Ra : Set (ι → ZMod Nc) := {c | ω ∉ passLo c}
  set I := explorationBonds col rim hit Ωc R' Ia Ra
  have hIE : I ⊆ exploredBondSet col rim hit Ωc R' Ia Ra := fun b hb ↦ by
    obtain ⟨n, hn, hbn⟩ := mem_iUnion₂.1 hb
    exact mem_iUnion₂.2 ⟨n, hn.le, hbn.1⟩
  obtain ⟨-, -, -, hET', hEH'⟩ := exploration_explorationBonds col rim hit Ωc R' Ia Ra
  refine ⟨isAdmissibleOutcome_exploration col rim hit Ωc R' Ia Ra, ?_⟩
  rw [hET', hEH']
  refine ⟨⟨⟨⟨⟨mem_iInter₂.2 fun q hq ↦ hR q hq, mem_iInter₂.2 fun b hb ↦ hU b hb.1⟩,
    mem_iInter₂.2 fun b hb ↦ ⟨hU b (hET (hIE hb)), ?_⟩⟩, mem_iInter₂.2 fun b hb ↦ ?_⟩,
      mem_iInter₂.2 fun c hc ↦ ?_⟩, mem_iInter₂.2 fun c hc ↦ ?_⟩
  · obtain ⟨n, -, hbn⟩ := mem_iUnion₂.1 hb
    exact hbn.2
  · obtain ⟨m, hm, hbm⟩ := mem_iUnion₂.1 hb.1
    by_contra hω
    exact hb.2 ((mem_explorationBonds_iff col rim hit Ωc R' hm hbm).2 hω)
  · obtain ⟨n, -, hcn⟩ := mem_iUnion₂.1 hc
    exact hcn.2
  · obtain ⟨m, hm, hcm⟩ := mem_iUnion₂.1 hc.1
    by_contra hω
    exact hc.2 ((mem_explorationRims_iff col rim hit Ωc R' hm hcm).2 hω)

end Partition

end LatticeGauge.LargeField
