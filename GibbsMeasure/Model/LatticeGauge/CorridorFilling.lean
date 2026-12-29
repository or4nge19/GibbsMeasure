/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CorridorGauge
public import GibbsMeasure.Model.LatticeGauge.WordHomotopy
public import GibbsMeasure.Model.LatticeGauge.Block

/-!
# Supported fillings of the corridor tree across a cell interface

**Root words in a cell** (`rootWord_corridorParent`, Codex rs67 §3.1, (4.2)). For the corridor
tree of a box `P = [a, b]` with separated box holes (`SimpleGraph.corridorParent`, rs44 §6.2 with
the canonical crossing of rs66 §3), the root word of a free site `x` is the root word of the lower
corner `Y(x)` of its product cell followed by the axial word of `x - Y(x)` in decreasing order of
the directions.

**A selected cell interface** (`exists_rootWord_corridorParent_of_ne`,
`exists_wordHomotopy_corridorParent_loop_of_ne`, Codex rs67 §3). For a link `x → x + e_k` between
two free cells such that the canonical crossing of the upper cell's corner is its step down along
`k`, the root words are `Γ_c A k^m B` and `Γ_c k^{m+1} A B` (rs67 (3.2)), and the fundamental loop
contracts by the cell interface move (`WordHomotopy.cellInterface`) through exactly
`∑_{ν < k} r_ν + w ∑_{ν > k} r_ν` exchanges (rs67 (3.1)), every face in the box `[Y(x), x + e_k]`
inside the two free cells (`SimpleGraph.Icc_holeCellCorner_add_single_subset`). In the least
direction the selection holds for every cross-cell link
(`exists_wordHomotopy_corridorParent_loop_of_ne_of_forall_le`); the count is at most
`(d - 1) D²` (`corridorInterface_count_le`, rs67 (3.4)).

**The envelope tree** (`rootWord_envelopeParent_of_notMem`, `rootWord_envelopeParent_of_mem`,
Codex rs67 (6.1)). For the concrete envelope parent (`SimpleGraph.envelopeParent`), the root words
in the corridor are those of the corridor tree, so the interface theorems above hold for the
envelope tree; in an envelope `D_i` they are the corridor word of `lo i - e_{μ₁}`, the entering
bond and the root word of the shell tree of `D_i` (`SimpleGraph.shellParent`), by the agreement of
two parent maps on a subtree (`rootWord_eq_append_rootWord`).

Scope: these are theorems about the reconstructed corridor tree (rs67 reconstruction, with the
changed preparation of Codex rs78), a reduction, NOT the source statement of CMP 122 (1989) 355,
p. 382 (B:779–787). Unselected interfaces in later directions and the links between the corridor
and an envelope are not covered here (rs67 §3.3, §7; Divergences m16-par, RS44-FILLING).
-/

@[expose] public section

open SimpleGraph

namespace SimpleGraph

variable {ι κ : Type*} [Fintype κ]

/-- A coordinate of the lower corner of a cell depends only on that coordinate of the site. -/
theorem holeCellCorner_apply_congr (lo hi : κ → ι → ℤ) (a : ι → ℤ) {x y : ι → ℤ} {ν : ι}
    (h : x ν = y ν) : holeCellCorner lo hi a x ν = holeCellCorner lo hi a y ν := by
  simp only [holeCellCorner, h]

/-- **The lower corner across a cell interface**: if the step `x → x + e_k` leaves the product
cell of `x` (`a ≤ x`), the lower corner of the new cell is that of `x` with its `k`-coordinate
moved to `x_k + 1`: the step crosses the lower `k`-face of the new cell. -/
theorem holeCellCorner_add_single_of_ne [DecidableEq ι] {lo hi : κ → ι → ℤ} {a x : ι → ℤ}
    (hax : a ≤ x) {k : ι}
    (h : holeCellCorner lo hi a (x + Pi.single k 1) ≠ holeCellCorner lo hi a x) :
    holeCellCorner lo hi a (x + Pi.single k 1) =
      Function.update (holeCellCorner lo hi a x) k (x k + 1) := by
  have hcoord : ∀ ν, ν ≠ k → holeCellCorner lo hi a (x + Pi.single k 1) ν =
      holeCellCorner lo hi a x ν := fun ν hν ↦
    holeCellCorner_apply_congr lo hi a (by simp [Pi.single_eq_of_ne hν])
  have hk : holeCellCorner lo hi a (x + Pi.single k 1) k = x k + 1 := by
    by_contra hne
    refine h (funext fun ν ↦ ?_)
    by_cases hν : ν = k
    · subst hν
      have hz : a ≤ x + Pi.single ν 1 := fun μ ↦ (hax μ).trans (by
        by_cases hμ : μ = ν
        · subst hμ; simp
        · simp [Pi.single_eq_of_ne hμ])
      have h1 := holeCellCorner_le (lo := lo) (hi := hi) hz ν
      simp only [Pi.add_apply, Pi.single_eq_same] at h1
      have h2 : holeCellCorner lo hi a (x + Pi.single ν 1) ν ≤ x ν := by omega
      refine le_antisymm ?_ ?_
      · have hm := Finset.max'_mem (insert (a ν) ((holeCuts lo hi ν).filter
          (· ≤ (x + Pi.single ν 1 : ι → ℤ) ν))) (Finset.insert_nonempty _ _)
        change holeCellCorner lo hi a (x + Pi.single ν 1) ν ∈ _ at hm
        refine Finset.le_max' _ _ ?_
        rcases Finset.mem_insert.1 hm with hm | hm
        · rw [hm]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hm).1, h2⟩)
      · refine Finset.max'_le _ _ _ fun t ht ↦ Finset.le_max' _ _ ?_
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, ?_⟩)
          have := (Finset.mem_filter.1 ht).2
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
    · exact hcoord ν hν
  funext ν
  by_cases hν : ν = k
  · subst hν; rw [hk, Function.update_self]
  · rw [hcoord ν hν, Function.update_of_ne hν]

/-- **The box between the lower corner of a cell and the far end of a link of it lies in the
free set** (Codex rs67 §3.2, `R ⊆ Q₋ ∪ Q₊`): for a link `x → x + e_k` of
`A = [a, b] ∖ ⋃ H_i`, the sites `y` with `Y(x) ≤ y ≤ x + e_k` (`Y` the lower corner of the cell
of `x`) lie in the cell of `x` or in that of `x + e_k`, hence in `A`. -/
theorem Icc_holeCellCorner_add_single_subset [DecidableEq ι] {a b : ι → ℤ} {lo hi : κ → ι → ℤ}
    {x : ι → ℤ} {k : ι} (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hz : x + Pi.single k 1 ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) :
    Set.Icc (holeCellCorner lo hi a x) (x + Pi.single k 1) ⊆
      Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) := by
  intro y ⟨hy₁, hy₂⟩
  refine ⟨⟨(le_holeCellCorner lo hi a x).trans hy₁, hy₂.trans hz.1.2⟩, fun hU ↦ ?_⟩
  obtain ⟨i, hiy⟩ := Set.mem_iUnion.1 hU
  have hle : ∀ ν, ν ≠ k → y ν ≤ x ν := fun ν hν ↦ by
    have := hy₂ ν
    simpa [Pi.single_eq_of_ne hν] using this
  by_cases hyk : y k ≤ x k
  · have hcell : holeCell lo hi y = holeCell lo hi x :=
      holeCell_eq_of_mem_uIcc (holeCell_holeCellCorner hx.1.1).symm fun ν ↦
        Set.mem_uIcc.2 (Or.inr ⟨hy₁ ν, by
          by_cases hν : ν = k
          · subst hν; exact hyk
          · exact hle ν hν⟩)
    exact hx.2 (Set.mem_iUnion.2 ⟨i, (mem_Icc_iff_of_holeCell_eq hcell i).1 hiy⟩)
  · have hyk' : y k = x k + 1 := by
      have := hy₂ k
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      omega
    have hcell : holeCell lo hi y = holeCell lo hi (x + Pi.single k 1) :=
      holeCell_eq_of_mem_uIcc (holeCell_holeCellCorner hz.1.1).symm fun ν ↦
        Set.mem_uIcc.2 (Or.inr ⟨?_, hy₂ ν⟩)
    · exact hz.2 (Set.mem_iUnion.2 ⟨i, (mem_Icc_iff_of_holeCell_eq hcell i).1 hiy⟩)
    · by_cases hν : ν = k
      · subst hν
        have := holeCellCorner_le (lo := lo) (hi := hi) hz.1.1 ν
        simp only [Pi.add_apply, Pi.single_eq_same] at this
        omega
      · rw [holeCellCorner_apply_congr lo hi a (y := x) (by simp [Pi.single_eq_of_ne hν])]
        exact hy₁ ν

end SimpleGraph

namespace LatticeGauge

variable {ι : Type*} [LinearOrder ι]

/-! ### Positive words -/

section Positive

/-- A path of positive steps ends coordinatewise above its start. -/
theorem le_pathEnd_of_forall_snd {y : ι → ℤ} {w : List (ι × Bool)} (hw : ∀ s ∈ w, s.2 = true) :
    y ≤ pathEnd (Pi.single · 1) y w := by
  induction w generalizing y with
  | nil => exact le_rfl
  | cons s w ih =>
    obtain ⟨μ, β⟩ := s
    obtain rfl : β = true := hw _ List.mem_cons_self
    rw [pathEnd_cons]
    refine le_trans ?_ (ih fun s hs ↦ hw s (List.mem_cons_of_mem _ hs))
    change y ≤ y + Pi.single μ 1
    exact le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)

/-- **Positive paths are monotone in their steps**: a sub-multiset of the steps of a positive
word ends below it. -/
theorem pathEnd_le_pathEnd_of_subperm {y : ι → ℤ} {w v : List (ι × Bool)}
    (hv : ∀ s ∈ v, s.2 = true) (h : w.Subperm v) :
    pathEnd (Pi.single · 1) y w ≤ pathEnd (Pi.single · 1) y v := by
  obtain ⟨l, hl, hsub⟩ := h
  obtain ⟨l', hl'⟩ := hsub.exists_perm_append
  rw [← pathEnd_eq_of_perm hl, pathEnd_eq_of_perm hl', pathEnd_append]
  exact le_pathEnd_of_forall_snd fun s hs ↦ hv s (hl'.mem_iff.2 (List.mem_append_right _ hs))

/-- **The vertices of a final block of a positive path lie between its start and its end.** -/
theorem pathEnd_pathEnd_take_mem_Icc {c y u : ι → ℤ} {W B : List (ι × Bool)}
    (hv : ∀ s ∈ W ++ B, s.2 = true) (hc : c ≤ y)
    (hu : pathEnd (Pi.single · 1) y (W ++ B) ≤ u) (i : ℕ) :
    pathEnd (Pi.single · 1) (pathEnd (Pi.single · 1) y W) (B.take i) ∈ Set.Icc c u := by
  rw [← pathEnd_append]
  refine ⟨hc.trans (le_pathEnd_of_forall_snd fun s hs ↦ hv s ?_), le_trans
    (pathEnd_le_pathEnd_of_subperm hv ((List.take_sublist i B).append_left W).subperm) hu⟩
  rcases List.mem_append.1 hs with hs | hs
  · exact List.mem_append_left _ hs
  · exact List.mem_append_right _ (List.mem_of_mem_take hs)

end Positive

/-! ### Axial words -/

section Axial

omit [LinearOrder ι] in
theorem axialWord_eq_nil {o : List ι} {n : ι → ℤ} (h : ∀ μ ∈ o, n μ = 0) : axialWord o n = [] :=
  (axialWord_congr (n' := 0) h).trans (axialWord_zero o)

omit [LinearOrder ι] in
/-- The steps of an axial word with nonnegative offset are positive, along directions of `o`. -/
theorem mem_axialWord_of_nonneg {o : List ι} {n : ι → ℤ} (hn : 0 ≤ n) {s : ι × Bool}
    (hs : s ∈ axialWord o n) : s.1 ∈ o ∧ s.2 = true := by
  simp only [axialWord, List.mem_flatMap, List.mem_replicate] at hs
  obtain ⟨μ, hμ, -, rfl⟩ := hs
  exact ⟨hμ, decide_eq_true (hn μ)⟩

/-- **A direction splits a decreasing ordering of all directions**: `o = o₁ ++ k :: o₂` with `o₁`
the directions above `k` and `o₂` those below, both duplicate-free. -/
theorem exists_eq_append_cons_of_pairwise {o : List ι} (ho : o.Pairwise (· > ·))
    (ho' : ∀ μ, μ ∈ o) (k : ι) :
    ∃ o₁ o₂, o = o₁ ++ k :: o₂ ∧ (∀ ν, ν ∈ o₁ ↔ k < ν) ∧ (∀ ν, ν ∈ o₂ ↔ ν < k) ∧
      o₁.Nodup ∧ o₂.Nodup := by
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem (ho' k)
  have ho'' := ho'
  rw [List.pairwise_append, List.pairwise_cons] at ho
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := ho
  refine ⟨o₁, o₂, rfl, fun ν ↦ ⟨fun h ↦ h₄ ν h k List.mem_cons_self, fun h ↦ ?_⟩,
    fun ν ↦ ⟨fun h ↦ h₂ ν h, fun h ↦ ?_⟩, h₁.imp fun h ↦ h.ne', h₃.imp fun h ↦ h.ne'⟩
  · rcases List.mem_append.1 (ho'' ν) with h' | h'
    · exact h'
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact absurd h (lt_irrefl _)
      · exact absurd (h₂ ν h') (not_lt.2 h.le)
  · rcases List.mem_append.1 (ho'' ν) with h' | h'
    · exact absurd (h₄ ν h' k List.mem_cons_self) (not_lt.2 h.le)
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact absurd h (lt_irrefl _)
      · exact h'

/-- **The last step of an axial word in decreasing order**: for `n ≥ 0` whose least nonzero
coordinate is `μ`, the axial word of `n` in a decreasing ordering ends with the step `+e_μ`
after the axial word of `n - e_μ`. -/
theorem axialWord_sub_single_append {o : List ι} (ho : o.Pairwise (· > ·))
    (ho' : ∀ μ, μ ∈ o) {n : ι → ℤ} (hn : 0 ≤ n) {μ : ι} (hμ : n μ ≠ 0)
    (hmin : ∀ ν, n ν ≠ 0 → μ ≤ ν) :
    axialWord o (n - Pi.single μ 1) ++ [(μ, true)] = axialWord o n := by
  obtain ⟨o₁, o₂, rfl, h₁, h₂, -, -⟩ := exists_eq_append_cons_of_pairwise ho ho' μ
  have e₁ : axialWord o₁ (n - Pi.single μ 1) = axialWord o₁ n := axialWord_congr fun ν hν ↦ by
    simp [Pi.single_eq_of_ne ((h₁ ν).1 hν).ne']
  have hz : ∀ ν ∈ o₂, n ν = 0 := fun ν hν ↦ by
    by_contra h
    exact absurd (hmin ν h) (not_le.2 ((h₂ ν).1 hν))
  have e₂ : axialWord o₂ (n - Pi.single μ 1) = [] := axialWord_eq_nil fun ν hν ↦ by
    simp [Pi.single_eq_of_ne ((h₂ ν).1 hν).ne, hz ν hν]
  have hpos : 0 < n μ := lt_of_le_of_ne (hn μ) (Ne.symm hμ)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n μ = m + 1 := ⟨(n μ - 1).toNat, by omega⟩
  have hcons : ∀ (n : ι → ℤ) (o : List ι), axialWord (μ :: o) n =
      List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ)) ++ axialWord o n := fun _ _ ↦ by
    simp [axialWord]
  rw [axialWord_append, hcons, axialWord_append, hcons, e₁, e₂, axialWord_eq_nil hz]
  simp only [Pi.sub_apply, Pi.single_eq_same, hm, add_sub_cancel_right, List.append_nil]
  have h1 : (m : ℤ).natAbs = m := Int.natAbs_natCast m
  have h2 : ((m : ℤ) + 1).natAbs = m + 1 := by omega
  have d1 : decide (0 ≤ (m : ℤ)) = true := decide_eq_true (by omega)
  have d2 : decide (0 ≤ (m : ℤ) + 1) = true := decide_eq_true (by omega)
  rw [h1, h2, d1, d2, List.replicate_succ', List.append_assoc]

omit [LinearOrder ι] in
/-- The length of an axial word with nonnegative offset, over the directions of a duplicate-free
`o`, is the sum of the offsets over those directions. -/
theorem length_axialWord_eq_sum_filter [Fintype ι] {o : List ι}
    (hnd : o.Nodup) {p : ι → Prop} [DecidablePred p] (hmem : ∀ ν, ν ∈ o ↔ p ν) {n : ι → ℤ}
    (hn : 0 ≤ n) : (axialWord o n).length = ∑ ν ∈ Finset.univ.filter p, (n ν).toNat := by
  classical
  rw [length_axialWord, ← List.sum_toFinset _ hnd]
  have h : o.toFinset = Finset.univ.filter p := by
    ext ν
    simp [hmem]
  rw [h]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have h0 : 0 ≤ n ν := hn ν
  omega

end Axial

/-! ### The root words of the corridor tree -/

section Corridor

variable [Fintype ι] {κ : Type*} [Fintype κ]

/-- **The root word inside a free cell** (Codex rs67 §3.1, (4.2)): under the hypotheses of the
corridor tree (`SimpleGraph.corridorParent_spec`), the root word of a site `x` of
`A = [a, b] ∖ ⋃ H_i` is the root word of the lower corner `Y(x)` of its product cell followed by
the axial word of `x - Y(x)` in decreasing order of the directions: inside a cell the parent
lowers the first coordinate above the corner, so read from the corner the path raises the last
coordinate first. -/
theorem rootWord_corridorParent [Nontrivial ι] {a b : ι → ℤ} {lo hi : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {o : List ι} (ho : o.Pairwise (· > ·)) (ho' : ∀ μ, μ ∈ o) {x : ι → ℤ}
    (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) :
    rootWord a (corridorParent a b lo hi) x =
      rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a x) ++
        axialWord o (x - holeCellCorner lo hi a x) := by
  obtain ⟨hstep, hpath⟩ := corridorParent_spec hne hP hsep
  suffices key : ∀ m : ℕ, ∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i),
      ∑ ν, (x ν - holeCellCorner lo hi a x ν).toNat = m →
      rootWord a (corridorParent a b lo hi) x =
        rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a x) ++
          axialWord o (x - holeCellCorner lo hi a x) from key _ x hx rfl
  intro m
  induction m with
  | zero =>
    intro x hx hm
    have hxY : holeCellCorner lo hi a x = x := funext fun ν ↦ by
      have h1 := Finset.sum_eq_zero_iff.1 hm ν (Finset.mem_univ _)
      have h2 : holeCellCorner lo hi a x ν ≤ x ν := holeCellCorner_le hx.1.1 ν
      omega
    rw [hxY, sub_self, axialWord_zero, List.append_nil]
  | succ m ih =>
    intro x hx hm
    have hYx : holeCellCorner lo hi a x ≤ x := holeCellCorner_le hx.1.1
    have hxY : x ≠ holeCellCorner lo hi a x := by
      intro h
      rw [← h] at hm
      simp at hm
    have hxa : x ≠ a := fun h ↦ hxY (by rw [h, holeCellCorner_left])
    obtain ⟨μ, hμ, hmin, heq⟩ := axialStep_eq_update hxY
    have hPx : corridorParent a b lo hi x = x - Pi.single μ 1 := by
      rw [corridorParent, ite_eq_right hxY, heq, ite_eq_right (not_lt.2 (hYx μ))]
      funext ν
      by_cases hν : ν = μ
      · subst hν; simp
      · simp [Function.update_of_ne hν, Pi.single_eq_of_ne hν]
    obtain ⟨hPA, hadj, hle⟩ := hstep x hx hxa
    rw [hPx] at hPA hadj hle
    have hlt : holeCellCorner lo hi a x μ < x μ := lt_of_le_of_ne (hYx μ) (Ne.symm hμ)
    have hcell : holeCell lo hi (x - Pi.single μ 1) = holeCell lo hi x :=
      holeCell_eq_of_mem_uIcc (holeCell_holeCellCorner hx.1.1).symm fun ν ↦ by
        refine Set.mem_uIcc.2 (Or.inr ⟨?_, ?_⟩) <;> by_cases hν : ν = μ
        · subst hν; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [Pi.sub_apply, Pi.single_eq_of_ne hν, sub_zero]; exact hYx ν
        · subst hν; simp
        · simp [Pi.single_eq_of_ne hν]
    have hYP : holeCellCorner lo hi a (x - Pi.single μ 1) = holeCellCorner lo hi a x :=
      holeCellCorner_eq_of_holeCell_eq a hcell
    have hm' : ∑ ν, ((x - Pi.single μ 1 : ι → ℤ) ν -
        holeCellCorner lo hi a (x - Pi.single μ 1) ν).toNat = m := by
      rw [hYP]
      have := sum_toNat_sub_add_one_of_adj_of_le (a := holeCellCorner lo hi a x) hadj hle
        (by rw [← hYP]; exact holeCellCorner_le hPA.1.1)
      omega
    have ih' := ih _ hPA hm'
    rw [hYP] at ih'
    obtain ⟨p, hp, -, hget, -, -⟩ := hpath x hx
    have hs : stepTarget (Pi.single · 1) x (μ, false) = corridorParent a b lo hi x := by
      rw [hPx]; rfl
    rw [rootWord_eq_append hxa hp hget hs, hPx, ih', List.append_assoc]
    congr 1
    rw [show x - Pi.single μ 1 - holeCellCorner lo hi a x =
      (x - holeCellCorner lo hi a x) - Pi.single μ 1 by abel]
    exact axialWord_sub_single_append ho ho' (sub_nonneg.2 hYx) (sub_ne_zero.2 hμ)
      fun ν hν ↦ hmin ν (sub_ne_zero.1 hν)

/-- **The root words across a selected cell interface** (Codex rs67 (3.2)): let `x`,
`z = x + e_k` be sites of `A` in different product cells, `c = Y(x)`, and let the canonical
crossing of the corner `Y(z)` be its step down along `k` (its parent cell is that of `x`). Then
with `A_x`, `B_x` the axial words of `x - c` along the directions above and below `k`, and
`m = x_k - c_k`, the root words of `x` and `z` are `Γ_c A_x k^m B_x` and `Γ_c k^{m+1} A_x B_x`. -/
theorem exists_rootWord_corridorParent_of_ne [Nontrivial ι] {a b : ι → ℤ}
    {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {o o₁ o₂ : List ι} (ho : o.Pairwise (· > ·)) (ho' : ∀ μ, μ ∈ o) {k : ι}
    (hoo : o = o₁ ++ k :: o₂) (h₁ : ∀ ν, ν ∈ o₁ ↔ k < ν) (h₂ : ∀ ν, ν ∈ o₂ ↔ ν < k)
    {x : ι → ℤ} (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hz : x + Pi.single k 1 ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hcross : holeCellCorner lo hi a (x + Pi.single k 1) ≠ holeCellCorner lo hi a x)
    (hsel : corridorParent a b lo hi (holeCellCorner lo hi a (x + Pi.single k 1)) =
      holeCellCorner lo hi a (x + Pi.single k 1) - Pi.single k 1) :
    rootWord a (corridorParent a b lo hi) x =
        rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a x) ++
          (axialWord o₁ (x - holeCellCorner lo hi a x) ++
            List.replicate (x k - holeCellCorner lo hi a x k).natAbs (k, true) ++
              axialWord o₂ (x - holeCellCorner lo hi a x)) ∧
      rootWord a (corridorParent a b lo hi) (x + Pi.single k 1) =
        rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a x) ++
          (List.replicate ((x k - holeCellCorner lo hi a x k).natAbs + 1) (k, true) ++
            axialWord o₁ (x - holeCellCorner lo hi a x) ++
              axialWord o₂ (x - holeCellCorner lo hi a x)) := by
  obtain ⟨-, hpath⟩ := corridorParent_spec hne hP hsep
  have hYz := holeCellCorner_add_single_of_ne hx.1.1 hcross
  have hS := Icc_holeCellCorner_add_single_subset hx hz
  have hRx := rootWord_corridorParent hne hP hsep ho ho' hx
  have hRz := rootWord_corridorParent hne hP hsep ho ho' hz
  have hYx : holeCellCorner lo hi a x ≤ x := holeCellCorner_le hx.1.1
  have hc'a : holeCellCorner lo hi a (x + Pi.single k 1) ≠ a := by
    intro h
    have h1 := congrFun hYz k
    rw [h, Function.update_self] at h1
    have h2 : a k ≤ x k := hx.1.1 k
    omega
  have hc'A : holeCellCorner lo hi a (x + Pi.single k 1) ∈
      Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) := by
    refine hS ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩ <;> rw [hYz] <;> by_cases hν : ν = k
    · subst hν
      rw [Function.update_self]
      exact le_trans (hYx ν) (le_add_of_nonneg_right zero_le_one)
    · rw [Function.update_of_ne hν]
    · subst hν; simp
    · rw [Function.update_of_ne hν]; simpa [Pi.single_eq_of_ne hν] using hYx ν
  have hc'' : holeCellCorner lo hi a (x + Pi.single k 1) - Pi.single k 1 =
      Function.update (holeCellCorner lo hi a x) k (x k) := by
    rw [hYz]
    funext ν
    by_cases hν : ν = k
    · subst hν; simp
    · simp [Function.update_of_ne hν, Pi.single_eq_of_ne hν]
  have hc''A : Function.update (holeCellCorner lo hi a x) k (x k) ∈
      Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) := by
    refine hS ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩ <;> by_cases hν : ν = k
    · subst hν; rw [Function.update_self]; exact hYx ν
    · rw [Function.update_of_ne hν]
    · subst hν; simp
    · rw [Function.update_of_ne hν]; simpa [Pi.single_eq_of_ne hν] using hYx ν
  have hc''Y : holeCellCorner lo hi a (Function.update (holeCellCorner lo hi a x) k (x k)) =
      holeCellCorner lo hi a x := by
    refine holeCellCorner_eq_of_holeCell_eq a (holeCell_eq_of_mem_uIcc
      (holeCell_holeCellCorner hx.1.1).symm fun ν ↦ ?_)
    by_cases hν : ν = k
    · subst hν; rw [Function.update_self]; exact Set.left_mem_uIcc
    · rw [Function.update_of_ne hν]; exact Set.right_mem_uIcc
  have hRc'' := rootWord_corridorParent hne hP hsep ho ho' hc''A
  rw [hc''Y] at hRc''
  obtain ⟨p, hp, -, hget, -, -⟩ := hpath _ hc'A
  have hRc' : rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a (x + Pi.single k 1)) =
      rootWord a (corridorParent a b lo hi) (Function.update (holeCellCorner lo hi a x) k (x k)) ++
        [(k, true)] := by
    rw [rootWord_eq_append hc'a hp hget (s := (k, false)) (by rw [hsel]; rfl), hsel, hc'']
    rfl
  have hn0 : 0 ≤ x - holeCellCorner lo hi a x := sub_nonneg.2 hYx
  have hcons : ∀ (n : ι → ℤ) (o : List ι), axialWord (k :: o) n =
      List.replicate (n k).natAbs (k, decide (0 ≤ n k)) ++ axialWord o n := fun _ _ ↦ by
    simp [axialWord]
  have hk₁ : ∀ ν ∈ o₁, ν ≠ k := fun ν hν ↦ ((h₁ ν).1 hν).ne'
  have hk₂ : ∀ ν ∈ o₂, ν ≠ k := fun ν hν ↦ ((h₂ ν).1 hν).ne
  refine ⟨hRx.trans ?_, hRz.trans ?_⟩
  · have hd0 : decide (0 ≤ (x - holeCellCorner lo hi a x) k) = true := decide_eq_true (hn0 k)
    rw [hoo, axialWord_append, hcons, hd0, List.append_assoc]
    simp
  · rw [hRc', hRc'', hYz, hoo, axialWord_append, hcons, axialWord_append, hcons,
      axialWord_eq_nil (o := o₁) fun ν hν ↦ by simp [Function.update_of_ne (hk₁ ν hν)],
      axialWord_eq_nil (o := o₂) fun ν hν ↦ by simp [Function.update_of_ne (hk₂ ν hν)],
      axialWord_congr (o := o₁) (n' := x - holeCellCorner lo hi a x) fun ν hν ↦ by
        simp [Function.update_of_ne (hk₁ ν hν), Pi.single_eq_of_ne (hk₁ ν hν)],
      axialWord_congr (o := o₂) (n' := x - holeCellCorner lo hi a x) fun ν hν ↦ by
        simp [Function.update_of_ne (hk₂ ν hν), Pi.single_eq_of_ne (hk₂ ν hν)]]
    have hd : decide (0 ≤ (Function.update (holeCellCorner lo hi a x) k (x k) -
        holeCellCorner lo hi a x) k) = true := decide_eq_true (by
      simp only [Pi.sub_apply, Function.update_self, Int.sub_nonneg]; exact hYx k)
    rw [hd]
    simp [List.replicate_succ']

/-- **A link across a selected cell interface has a supported filling** (Codex rs67 §3, (3.1),
(3.2); the rs67 reconstruction on the corridor tree of rs44 §6.2 / rs66 §3, with the changed
preparation of Codex rs78: reduction, NOT the source statement). Under the hypotheses of the
corridor tree (`SimpleGraph.corridorParent_spec`), let `x`, `z = x + e_k` be sites of
`A = [a, b] ∖ ⋃ H_i` in different product cells, `c = Y(x)` the lower corner of the cell of `x`,
and let the canonical crossing of the corner `Y(z)` be its step down along `k` (the parent cell of
the cell of `z` is that of `x`: a condition on the tree, not a source hypothesis). Then the
fundamental loop `Γ_x (k, +) Γ_z⁻¹` contracts through exactly
`∑_{ν < k} (x_ν - c_ν) + (x_k + 1 - c_k) ∑_{ν > k} (x_ν - c_ν)` exchanges (rs67 (3.1)), every
face having its four corners in `[c, x + e_k]`, which lies in the two free cells
(`SimpleGraph.Icc_holeCellCorner_add_single_subset`). Unselected interfaces and the links between
the corridor and an envelope are not covered (rs67 §3.3, §7; Divergences m16-par). -/
theorem exists_wordHomotopy_corridorParent_loop_of_ne [Nontrivial ι] {a b : ι → ℤ}
    {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {x : ι → ℤ} {k : ι} (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hz : x + Pi.single k 1 ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hcross : holeCellCorner lo hi a (x + Pi.single k 1) ≠ holeCellCorner lo hi a x)
    (hsel : corridorParent a b lo hi (holeCellCorner lo hi a (x + Pi.single k 1)) =
      holeCellCorner lo hi a (x + Pi.single k 1) - Pi.single k 1) :
    ∃ H : WordHomotopy (rootWord a (corridorParent a b lo hi) x ++ (k, true) ::
        FreeGroup.invRev (rootWord a (corridorParent a b lo hi) (x + Pi.single k 1))) [],
      H.area = ∑ ν ∈ Finset.univ.filter (· < k), (x ν - holeCellCorner lo hi a x ν).toNat +
        (x k + 1 - holeCellCorner lo hi a x k).toNat *
          ∑ ν ∈ Finset.univ.filter (k < ·), (x ν - holeCellCorner lo hi a x ν).toNat ∧
      ∀ f ∈ H.faces (Pi.single · 1) a,
        f.1.site ∈ Set.Icc (holeCellCorner lo hi a x) (x + Pi.single k 1) ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ Set.Icc (holeCellCorner lo hi a x) (x + Pi.single k 1) ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ Set.Icc (holeCellCorner lo hi a x) (x + Pi.single k 1) ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          Set.Icc (holeCellCorner lo hi a x) (x + Pi.single k 1) := by
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Pairwise (· > ·) ∧ ∀ μ, μ ∈ o :=
    ⟨(Finset.univ : Finset ι).sort (· ≥ ·),
      ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
        fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2),
      fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ)⟩
  obtain ⟨o₁, o₂, hoo, h₁, h₂, hn₁, hn₂⟩ := exists_eq_append_cons_of_pairwise ho ho' k
  obtain ⟨hRx, hRz⟩ := exists_rootWord_corridorParent_of_ne hne hP hsep ho ho' hoo h₁ h₂ hx hz
    hcross hsel
  obtain ⟨-, hpath⟩ := corridorParent_spec hne hP hsep
  have hYx : holeCellCorner lo hi a x ≤ x := holeCellCorner_le hx.1.1
  have hxz : x ≤ x + Pi.single k 1 := le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  have hcA : holeCellCorner lo hi a x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) :=
    Icc_holeCellCorner_add_single_subset hx hz ⟨le_rfl, hYx.trans hxz⟩
  obtain ⟨q, hq, -, hgetq, -, -⟩ := hpath _ hcA
  obtain ⟨px, hpx, -, hgetx, -, -⟩ := hpath _ hx
  obtain ⟨pz, hpz, -, hgetz, -, -⟩ := hpath _ hz
  have hΓ := pathEnd_rootWord hq hgetq
  have hEx := pathEnd_rootWord hpx hgetx
  have hEz := pathEnd_rootWord hpz hgetz
  have hn0 : 0 ≤ x - holeCellCorner lo hi a x := sub_nonneg.2 hYx
  generalize holeCellCorner lo hi a x = c at hRx hRz hYx hΓ hn0 ⊢
  generalize rootWord a (corridorParent a b lo hi) c = Γ at hRx hRz hΓ
  generalize hm : (x k - c k).natAbs = m at hRx hRz
  have hAl := length_axialWord_eq_sum_filter hn₁ h₁ hn0
  have hBl := length_axialWord_eq_sum_filter hn₂ h₂ hn0
  have hAp : ∀ s ∈ axialWord o₁ (x - c), s.1 ≠ k ∧ s.2 = true := fun s hs ↦
    ⟨((h₁ _).1 (mem_axialWord_of_nonneg hn0 hs).1).ne', (mem_axialWord_of_nonneg hn0 hs).2⟩
  have hBp : ∀ s ∈ axialWord o₂ (x - c), s.1 ≠ k ∧ s.2 = true := fun s hs ↦
    ⟨((h₂ _).1 (mem_axialWord_of_nonneg hn0 hs).1).ne, (mem_axialWord_of_nonneg hn0 hs).2⟩
  generalize axialWord o₁ (x - c) = A at hRx hRz hAl hAp
  generalize axialWord o₂ (x - c) = B at hRx hRz hBl hBp
  rw [hRx, pathEnd_append, hΓ] at hEx
  rw [hRz, pathEnd_append, hΓ] at hEz
  have hkp : ∀ j, ∀ s ∈ List.replicate j (k, true), s.2 = true := fun j s hs ↦ by
    rw [List.eq_of_mem_replicate hs]
  have hA' : ∀ s ∈ A, s.1 ≠ (k, true).1 := fun s hs ↦ (hAp s hs).1
  have hB' : ∀ s ∈ B, s.1 ≠ (k, true).1 := fun s hs ↦ (hBp s hs).1
  obtain ⟨H₀, hA₀, hF₀⟩ : ∃ H₀ : WordHomotopy (A ++ List.replicate m (k, true) ++ B ++
      [(k, true)] ++ FreeGroup.invRev (List.replicate (m + 1) (k, true) ++ A ++ B)) [],
      H₀.area = B.length + (m + 1) * A.length ∧ ∀ f ∈ H₀.faces (Pi.single · 1) c,
        f ∈ (WordHomotopy.cellInterface (k, true) A B hA' hB' m).faces (Pi.single · 1) c :=
    ⟨((WordHomotopy.cellInterface (k, true) A B hA' hB' m).whisker []
        (FreeGroup.invRev (List.replicate (m + 1) (k, true) ++ A ++ B))).trans
      ((WordHomotopy.cancelInvRev [] [] (List.replicate (m + 1) (k, true) ++ A ++ B)).copy
        (by simp) (by simp)),
      by simp [WordHomotopy.area_trans, WordHomotopy.area_whisker,
        WordHomotopy.area_cancelInvRev, WordHomotopy.area_cellInterface],
      fun f hf ↦ by
        simpa [WordHomotopy.faces_trans, WordHomotopy.faces_whisker,
          WordHomotopy.faces_cancelInvRev] using hf⟩
  have hloop : Γ ++ (A ++ List.replicate m (k, true) ++ B) ++ (k, true) ::
      FreeGroup.invRev (Γ ++ (List.replicate (m + 1) (k, true) ++ A ++ B)) =
        Γ ++ (A ++ List.replicate m (k, true) ++ B ++ [(k, true)] ++
          FreeGroup.invRev (List.replicate (m + 1) (k, true) ++ A ++ B)) ++
            FreeGroup.invRev Γ := by
    simp [FreeGroup.invRev_append]
  rw [hRx, hRz]
  refine ⟨(WordHomotopy.conjStem Γ H₀).copy hloop.symm rfl, ?_, fun f hf ↦ ?_⟩
  · rw [WordHomotopy.area_copy, WordHomotopy.area_conjStem, hA₀, hAl, hBl]
    have : c k ≤ x k := hYx k
    have hm1 : m + 1 = (x k + 1 - c k).toNat := by omega
    rw [hm1]
    rfl
  · rw [WordHomotopy.faces_copy, WordHomotopy.faces_conjStem, hΓ] at hf
    have hpA := List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨fun s hs ↦ (hAp s hs).2, hkp m⟩, fun s hs ↦ (hBp s hs).2⟩
    have hpA' := List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨fun s hs ↦ (hAp s hs).2, hkp (m + 1)⟩, fun s hs ↦ (hBp s hs).2⟩
    have hpZ := List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨hkp (m + 1), fun s hs ↦ (hAp s hs).2⟩, fun s hs ↦ (hBp s hs).2⟩
    refine corners_mem_of_mem_faces_cellInterface _ c (k, true) A B hA' hB' m
      (fun i _ ↦ pathEnd_pathEnd_take_mem_Icc hpA le_rfl (hEx.trans_le hxz) i)
      (fun i _ ↦ pathEnd_pathEnd_take_mem_Icc hpA' le_rfl
        ((pathEnd_eq_of_perm (List.perm_append_comm.append_right B) c).trans hEz).le i)
      (fun j hj i _ ↦ pathEnd_pathEnd_take_mem_Icc
        (List.forall_mem_append.2 ⟨hkp j, fun s hs ↦ (hAp s hs).2⟩) le_rfl
        ((pathEnd_le_pathEnd_of_subperm hpZ ((((List.replicate_sublist_replicate _).2 hj).append
          (List.Sublist.refl A)).trans (List.sublist_append_left _ B)).subperm).trans hEz.le) i)
      (hF₀ f hf)

/-- **Every link in the first direction across a cell interface** (Codex rs67 §3: all
first-coordinate cross-cell corridor links): for `k` the least direction, the canonical crossing of
the corner of the cell of `z = x + e_k` is its step down along `k` (that step ends in the cell of
`x`, so it is free and first), and the filling of
`exists_wordHomotopy_corridorParent_loop_of_ne` holds with no condition on the tree. -/
theorem exists_wordHomotopy_corridorParent_loop_of_ne_of_forall_le [Nontrivial ι] {a b : ι → ℤ}
    {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {x : ι → ℤ} {k : ι} (hk : ∀ ν, k ≤ ν) (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hz : x + Pi.single k 1 ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hcross : holeCellCorner lo hi a (x + Pi.single k 1) ≠ holeCellCorner lo hi a x) :
    ∃ H : WordHomotopy (rootWord a (corridorParent a b lo hi) x ++ (k, true) ::
        FreeGroup.invRev (rootWord a (corridorParent a b lo hi) (x + Pi.single k 1))) [],
      H.area = ∑ ν ∈ Finset.univ.filter (· < k), (x ν - holeCellCorner lo hi a x ν).toNat +
        (x k + 1 - holeCellCorner lo hi a x k).toNat *
          ∑ ν ∈ Finset.univ.filter (k < ·), (x ν - holeCellCorner lo hi a x ν).toNat ∧
      ∀ f ∈ H.faces (Pi.single · 1) a,
        f.1.site ∈ Set.Icc (holeCellCorner lo hi a x) (x + Pi.single k 1) ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ Set.Icc (holeCellCorner lo hi a x) (x + Pi.single k 1) ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ Set.Icc (holeCellCorner lo hi a x) (x + Pi.single k 1) ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          Set.Icc (holeCellCorner lo hi a x) (x + Pi.single k 1) := by
  refine exists_wordHomotopy_corridorParent_loop_of_ne hne hP hsep hx hz hcross ?_
  have hYz := holeCellCorner_add_single_of_ne hx.1.1 hcross
  have hYx : holeCellCorner lo hi a x ≤ x := holeCellCorner_le hx.1.1
  have hmem : holeCellCorner lo hi a (x + Pi.single k 1) - Pi.single k 1 ∈
      Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) := by
    refine Icc_holeCellCorner_add_single_subset hx hz ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩ <;> rw [hYz] <;>
      by_cases hν : ν = k
    · subst hν
      simp only [Pi.sub_apply, Function.update_self, Pi.single_eq_same, add_sub_cancel_right]
      exact hYx ν
    · simp [Function.update_of_ne hν, Pi.single_eq_of_ne hν]
    · subst hν; simp
    · simpa [Function.update_of_ne hν, Pi.single_eq_of_ne hν] using hYx ν
  have hYY : holeCellCorner lo hi a (x + Pi.single k 1) =
      holeCellCorner lo hi a (holeCellCorner lo hi a (x + Pi.single k 1)) :=
    (holeCellCorner_eq_of_holeCell_eq a (holeCell_holeCellCorner hz.1.1)).symm
  rw [corridorParent, ite_eq_left hYY]
  obtain ⟨σ, -, hσ, hd⟩ := corridorDescent_eq hmem
  rw [hd, le_antisymm (hσ k hmem) (hk σ)]

/-- **The count of a cell interface is at most `(d - 1) D²`** (Codex rs67 (3.4); `3 D²` in
dimension four): for `a ≤ c ≤ x`, `x + e_k ≤ b` and sides `b_ν - a_ν ≤ D`, the exact count
`∑_{ν < k} (x_ν - c_ν) + (x_k + 1 - c_k) ∑_{ν > k} (x_ν - c_ν)` of
`exists_wordHomotopy_corridorParent_loop_of_ne` is at most `(|ι| - 1) D²`. -/
theorem corridorInterface_count_le {a b c x : ι → ℤ} {k : ι} {D : ℕ}
    (hD : ∀ ν, b ν - a ν ≤ D) (hac : a ≤ c) (hcx : c ≤ x) (hxb : x + Pi.single k 1 ≤ b) :
    ∑ ν ∈ Finset.univ.filter (· < k), (x ν - c ν).toNat +
        (x k + 1 - c k).toNat * ∑ ν ∈ Finset.univ.filter (k < ·), (x ν - c ν).toNat ≤
      (Fintype.card ι - 1) * D ^ 2 := by
  have hxb' : x ≤ b := (le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)).trans hxb
  have hr : ∀ ν, (x ν - c ν).toNat ≤ D := fun ν ↦ by
    have h1 : a ν ≤ c ν := hac ν
    have h2 : x ν ≤ b ν := hxb' ν
    have := hD ν
    omega
  have hw : (x k + 1 - c k).toNat ≤ D := by
    have h1 : a k ≤ c k := hac k
    have h2 : c k ≤ x k := hcx k
    have h3 := hxb k
    simp only [Pi.add_apply, Pi.single_eq_same] at h3
    have := hD k
    omega
  have hD1 : 1 ≤ D := by
    have : c k ≤ x k := hcx k
    omega
  have hcard : (Finset.univ.filter (· < k)).card + (Finset.univ.filter (k < ·)).card ≤
      Fintype.card ι - 1 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun ν _ h1 h2 ↦
      lt_asymm h1 h2)]
    refine (Finset.card_le_card (t := Finset.univ.erase k) fun ν hν ↦ ?_).trans
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ])
    rcases Finset.mem_union.1 hν with h | h
    · exact Finset.mem_erase.2 ⟨(Finset.mem_filter.1 h).2.ne, Finset.mem_univ _⟩
    · exact Finset.mem_erase.2 ⟨(Finset.mem_filter.1 h).2.ne', Finset.mem_univ _⟩
  have hs₁ := Finset.sum_le_card_nsmul (Finset.univ.filter (· < k)) (fun ν ↦ (x ν - c ν).toNat) D
    fun ν _ ↦ hr ν
  have hs₂ := Finset.sum_le_card_nsmul (Finset.univ.filter (k < ·)) (fun ν ↦ (x ν - c ν).toNat) D
    fun ν _ ↦ hr ν
  simp only [smul_eq_mul] at hs₁ hs₂
  have hDD : D ≤ D ^ 2 := by nlinarith
  calc _ ≤ (Finset.univ.filter (· < k)).card * D +
        D * ((Finset.univ.filter (k < ·)).card * D) := add_le_add hs₁ (Nat.mul_le_mul hw hs₂)
    _ ≤ ((Finset.univ.filter (· < k)).card + (Finset.univ.filter (k < ·)).card) * D ^ 2 := by
        rw [add_mul]
        exact add_le_add (Nat.mul_le_mul_left _ hDD) (le_of_eq (by ring))
    _ ≤ (Fintype.card ι - 1) * D ^ 2 := Nat.mul_le_mul_right _ hcard

end Corridor

/-! ### The root words of the envelope tree -/

section RootWordEq

/-- **Root words of two parent maps agreeing on a subtree**: if on `S` the parent `P` (root `r`)
agrees off `y` with a ranked parent `Q` of root `y ∈ S` that keeps `S`, and both have root paths
from `S`, then the root word of `x ∈ S` for `P` is that of `y` followed by that of `x` for `Q`. -/
theorem rootWord_eq_append_rootWord {r y : ι → ℤ} {P Q : (ι → ℤ) → ι → ℤ} {S : Set (ι → ℤ)}
    (rank : (ι → ℤ) → ℕ)
    (hQ : ∀ v ∈ S, v ≠ y → Q v ∈ S ∧ (hasse (ι → ℤ)).Adj v (Q v) ∧ rank (Q v) < rank v)
    (hPQ : ∀ v ∈ S, v ≠ y → P v = Q v) (hr : ∀ v ∈ S, v ≠ y → v ≠ r)
    (hProot : ∀ v ∈ S, ∃ p : (hasse (ι → ℤ)).Walk v r, p.IsPath ∧ ∀ j, p.getVert j = P^[j] v)
    (hQroot : ∀ v ∈ S, ∃ q : (hasse (ι → ℤ)).Walk v y, q.IsPath ∧ ∀ j, q.getVert j = Q^[j] v)
    {x : ι → ℤ} (hx : x ∈ S) : rootWord r P x = rootWord r P y ++ rootWord y Q x := by
  suffices key : ∀ m, ∀ x ∈ S, rank x = m → rootWord r P x = rootWord r P y ++ rootWord y Q x
    from key _ x hx rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx hm
    by_cases hxy : x = y
    · subst hxy
      rw [rootWord_self, List.append_nil]
    · obtain ⟨hQS, hadj, hlt⟩ := hQ x hx hxy
      obtain ⟨p, hp, hget⟩ := hProot x hx
      obtain ⟨q, hq, hgetq⟩ := hQroot x hx
      have hs := stepTarget_adjStep hadj
      rw [rootWord_eq_append (hr x hx hxy) hp hget (s := adjStep hadj)
        (hs.trans (hPQ x hx hxy).symm), rootWord_eq_append hxy hq hgetq hs, hPQ x hx hxy,
        ih _ (hm ▸ hlt) _ hQS rfl, List.append_assoc]

end RootWordEq

section Envelope

variable [Fintype ι] {κ : Type*} [Fintype κ]

/-- **The envelope parent inside an envelope**: for separated envelopes, at a site of `D_i` it is
the bond from the lower corner, or the shell parent of `D_i`. -/
theorem envelopeParent_of_mem {μ₁ μ₂ : ι} {a b : ι → ℤ} {lo hi hi' : κ → ι → ℤ}
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {i : κ} {x : ι → ℤ} (hx : x ∈ Set.Icc (lo i) (hi i)) :
    envelopeParent μ₁ μ₂ a b lo hi hi' x = if x = lo i then lo i - Pi.single μ₁ 1
      else shellParent μ₁ μ₂ (lo i) (hi i) (hi' i μ₁) x := by
  have h : ∃ j, x ∈ Set.Icc (lo j) (hi j) := ⟨i, hx⟩
  have hch : h.choose = i := by
    by_contra hne
    have := hsep _ _ hne x h.choose_spec x hx
    rw [_root_.dist_self] at this
    norm_num at this
  rw [envelopeParent, dite_eq_left h, hch]

/-- Off the envelopes the envelope parent is the corridor parent. -/
theorem envelopeParent_of_forall_notMem {μ₁ μ₂ : ι} {a b : ι → ℤ} {lo hi hi' : κ → ι → ℤ}
    {x : ι → ℤ} (hx : ∀ i, x ∉ Set.Icc (lo i) (hi i)) :
    envelopeParent μ₁ μ₂ a b lo hi hi' x = corridorParent a b lo hi x := by
  rw [envelopeParent, dite_eq_right fun ⟨i, hi⟩ ↦ hx i hi]

omit [Fintype κ] in
/-- **The site below the lower corner of an envelope** along any direction lies in the corridor:
in `[a, b]`, outside every envelope `D_j`. -/
theorem sub_single_mem_Icc_diff_iUnion {a b : ι → ℤ} {lo hi : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    (i : κ) (μ : ι) : lo i - Pi.single μ 1 ∈ Set.Icc a b \ ⋃ j, Set.Icc (lo j) (hi j) := by
  have hyE : lo i - Pi.single μ 1 ∈ Set.Icc (lo i - 1) (hi i + 1) := by
    refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩ <;> by_cases hν : ν = μ <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    · subst hν; simp
    · simp [Pi.single_eq_of_ne hν]
    · subst hν; have : lo i ν ≤ hi i ν := hne i ν; simp only [Pi.single_eq_same]; omega
    · have : lo i ν ≤ hi i ν := hne i ν; simp only [Pi.single_eq_of_ne hν]; omega
  refine ⟨hP i hyE, fun hU ↦ ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
  by_cases hij : i = j
  · subst hij
    have := hj.1 μ
    simp at this
  · exact Set.disjoint_left.1
      (disjoint_Icc_sub_one_add_one_of_two_le_dist (hne i) (hsep i j hij)) hyE hj

/-- **The root words of the envelope tree in the corridor** are those of the corridor tree
(`rootWord_corridorParent`, `exists_wordHomotopy_corridorParent_loop_of_ne`). -/
theorem rootWord_envelopeParent_of_notMem [Nontrivial ι] {μ₁ μ₂ : ι} (h₁₂ : μ₁ ≠ μ₂)
    {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D) {lo hi lo' hi' : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    (hne' : ∀ i, lo' i ≤ hi' i)
    (hH : ∀ i, Set.Icc (lo' i) (hi' i) ⊆ Set.Icc (lo i + 1) (hi i - 1))
    {x : ι → ℤ} (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) :
    rootWord a (envelopeParent μ₁ μ₂ a b lo hi hi') x =
      rootWord a (corridorParent a b lo hi) x := by
  obtain ⟨rk, -, -, -, -, hroot⟩ := envelopeParent_spec h₁₂ hD hne hP hsep hne' hH
  obtain ⟨hstep, hpath⟩ := corridorParent_spec hne hP hsep
  have hBA : ∀ v ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i),
      v ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i) := fun v hv ↦ ⟨hv.1, fun hU ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
    obtain ⟨h1, h2⟩ := hH j hj
    refine hv.2 (Set.mem_iUnion.2 ⟨j, fun ν ↦ ?_, fun ν ↦ ?_⟩)
    · have := h1 ν
      simp only [Pi.add_apply, Pi.one_apply] at this
      change lo j ν ≤ v ν
      omega
    · have := h2 ν
      simp only [Pi.sub_apply, Pi.one_apply] at this
      change v ν ≤ hi j ν
      omega⟩
  have key := rootWord_eq_append_rootWord (r := a) (y := a)
    (P := envelopeParent μ₁ μ₂ a b lo hi hi') (Q := corridorParent a b lo hi)
    (S := Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) (fun v ↦ ∑ ν, (v ν - a ν).toNat)
    (fun v hv hva ↦ by
      obtain ⟨h1, h2, h3⟩ := hstep v hv hva
      exact ⟨h1, h2, by have := sum_toNat_sub_add_one_of_adj_of_le h2 h3 h1.1.1; omega⟩)
    (fun v hv _ ↦ envelopeParent_of_forall_notMem fun i h ↦ hv.2 (Set.mem_iUnion.2 ⟨i, h⟩))
    (fun v _ hva ↦ hva)
    (fun v hv ↦ by
      obtain ⟨-, p, hp, -, hget, -⟩ := hroot v (hBA v hv)
      exact ⟨p, hp, hget⟩)
    (fun v hv ↦ by
      obtain ⟨p, hp, -, hget, -⟩ := hpath v hv
      exact ⟨p, hp, hget⟩) hx
  rwa [rootWord_self, List.nil_append] at key

/-- **The root words of the envelope tree in an envelope** (Codex rs67 (6.1), rs66 §4): for a
site `x` of `D_i ∖ H_i` the root word is the corridor root word of `lo i - e_{μ₁}`
(`rootWord_corridorParent`), the entering bond `(μ₁, +)`, then the root word of `x` in the shell
tree of `D_i` (root `lo i`, threshold `hi' i μ₁`, `shellParent_spec`). -/
theorem rootWord_envelopeParent_of_mem [Nontrivial ι] {μ₁ μ₂ : ι} (h₁₂ : μ₁ ≠ μ₂)
    {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D) {lo hi lo' hi' : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    (hne' : ∀ i, lo' i ≤ hi' i)
    (hH : ∀ i, Set.Icc (lo' i) (hi' i) ⊆ Set.Icc (lo i + 1) (hi i - 1))
    {i : κ} {x : ι → ℤ} (hx : x ∈ Set.Icc (lo i) (hi i)) (hxH : x ∉ Set.Icc (lo' i) (hi' i)) :
    rootWord a (envelopeParent μ₁ μ₂ a b lo hi hi') x =
      rootWord a (corridorParent a b lo hi) (lo i - Pi.single μ₁ 1) ++ [(μ₁, true)] ++
        rootWord (lo i) (shellParent μ₁ μ₂ (lo i) (hi i) (hi' i μ₁)) x := by
  obtain ⟨rk, -, -, -, -, hroot⟩ := envelopeParent_spec h₁₂ hD hne hP hsep hne' hH
  have hlo : ∀ ν, a ν ≤ lo i ν - 1 ∧ hi i ν + 1 ≤ b ν := fun ν ↦ by
    have h := (Set.Icc_subset_Icc_iff (sub_one_le_add_one (hne i))).1 (hP i)
    have h1 : a ν ≤ (lo i - 1) ν := h.1 ν
    have h2 : (hi i + 1) ν ≤ b ν := h.2 ν
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h1 h2
    exact ⟨h1, h2⟩
  have hsub := (Set.Icc_subset_Icc_iff (hne' i)).1 (hH i)
  have hs : ∀ ν, lo i ν + 1 ≤ lo' i ν ∧ hi' i ν ≤ hi i ν - 1 := fun ν ↦ by
    have h1 := hsub.1 ν
    have h2 := hsub.2 ν
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h1 h2
    exact ⟨h1, h2⟩
  have hDi : ∀ ν, hi i ν - lo i ν ≤ D := fun ν ↦ by
    have := hlo ν; have := hD ν; omega
  have hci : lo i μ₁ ≤ hi' i μ₁ := by
    have := hs μ₁; have : lo' i μ₁ ≤ hi' i μ₁ := hne' i μ₁; omega
  obtain ⟨sr, -, -, hsstep, hsroot⟩ := shellParent_spec (μ₂ := μ₂) h₁₂ hDi hci
  have hvA : ∀ v ∈ Set.Icc (lo i) (hi i) \ Set.Icc (lo' i) (hi' i),
      v ∈ Set.Icc a b \ ⋃ j, Set.Icc (lo' j) (hi' j) := fun v hv ↦ by
    refine ⟨⟨fun ν ↦ ?_, fun ν ↦ ?_⟩, fun hU ↦ ?_⟩
    · have := hlo ν; have : lo i ν ≤ v ν := hv.1.1 ν; change a ν ≤ v ν; omega
    · have := hlo ν; have : v ν ≤ hi i ν := hv.1.2 ν; change v ν ≤ b ν; omega
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
      by_cases hij : j = i
      · subst hij; exact hv.2 hj
      · have hvj : v ∈ Set.Icc (lo j) (hi j) := by
          obtain ⟨h1, h2⟩ := hH j hj
          refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
          · have := h1 ν
            simp only [Pi.add_apply, Pi.one_apply] at this
            change lo j ν ≤ v ν
            omega
          · have := h2 ν
            simp only [Pi.sub_apply, Pi.one_apply] at this
            change v ν ≤ hi j ν
            omega
        have := hsep j i hij v hvj v hv.1
        rw [_root_.dist_self] at this
        norm_num at this
  have key := rootWord_eq_append_rootWord (r := a) (y := lo i)
    (P := envelopeParent μ₁ μ₂ a b lo hi hi') (Q := shellParent μ₁ μ₂ (lo i) (hi i) (hi' i μ₁))
    (S := Set.Icc (lo i) (hi i) \ Set.Icc (lo' i) (hi' i)) sr
    (fun v hv hvy ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hsstep v hv.1 hvy
      refine ⟨⟨h1, h4 (lo' i) (hi' i) ?_ ?_ ?_ ?_ le_rfl hv.2⟩, h2, h3⟩
      · have := hs μ₁; omega
      · have := hs μ₂; omega
      · have := hs μ₁; omega
      · have : lo' i μ₁ ≤ hi' i μ₁ := hne' i μ₁; omega)
    (fun v hv hvy ↦ (envelopeParent_of_mem hsep hv.1).trans (ite_eq_right hvy))
    (fun v hv _ hva ↦ by
      have h1 := hlo μ₁
      have h2 : lo i μ₁ ≤ v μ₁ := hv.1.1 μ₁
      rw [hva] at h2
      omega)
    (fun v hv ↦ by
      obtain ⟨-, p, hp, -, hget, -⟩ := hroot v (hvA v hv)
      exact ⟨p, hp, hget⟩)
    (fun v hv ↦ by
      obtain ⟨-, -, p, hp, -, hget, -⟩ := hsroot v hv.1
      exact ⟨p, hp, hget⟩) ⟨hx, hxH⟩
  have hloH : lo i ∈ Set.Icc (lo i) (hi i) \ Set.Icc (lo' i) (hi' i) :=
    ⟨⟨le_rfl, hne i⟩, fun h ↦ by have := (hs μ₁).1; have : lo' i μ₁ ≤ lo i μ₁ := h.1 μ₁; omega⟩
  have hla : lo i ≠ a := fun h ↦ by
    have := hlo μ₁
    rw [h] at this
    omega
  obtain ⟨-, p, hp, -, hget, -⟩ := hroot (lo i) (hvA (lo i) hloH)
  have hE : envelopeParent μ₁ μ₂ a b lo hi hi' (lo i) = lo i - Pi.single μ₁ 1 :=
    (envelopeParent_of_mem hsep ⟨le_rfl, hne i⟩).trans (ite_eq_left rfl)
  have hcorner : rootWord a (envelopeParent μ₁ μ₂ a b lo hi hi') (lo i) =
      rootWord a (envelopeParent μ₁ μ₂ a b lo hi hi') (lo i - Pi.single μ₁ 1) ++
        [(μ₁, true)] := by
    have h := rootWord_eq_append hla hp hget (s := (μ₁, false)) (hE.trans rfl).symm
    rw [hE] at h
    exact h
  rw [key, hcorner, rootWord_envelopeParent_of_notMem h₁₂ hD hne hP hsep hne' hH
    (sub_single_mem_Icc_diff_iUnion hne hP hsep i μ₁)]

end Envelope


end LatticeGauge
