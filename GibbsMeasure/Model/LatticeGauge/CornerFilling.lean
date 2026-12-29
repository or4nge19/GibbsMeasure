/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CorridorFilling

/-!
# The corner loops of the corridor tree

**Corner root words** (`exists_rootWord_corridorParent_corner`, Codex rs67 (4.2)). For the
corridor tree of a box `P = [a, b]` with separated box holes (`SimpleGraph.corridorParent`), let
`μ₁ < μ₂` be the two least directions. The root word of the lower corner `c` of a free product
cell is the axial word of `c - a` along the directions above `μ₂`, in decreasing order, followed
by a positive word `R_c` in the directions `μ₁`, `μ₂` with `c_{μ₁} - a_{μ₁}` and
`c_{μ₂} - a_{μ₂}` steps. A corner crossing goes down along `μ₁` or `μ₂` while `c_{μ₁} > a_{μ₁}`
(two blocked candidates would put the corner in a hole, `sub_single_mem_of_sub_single_notMem`);
on the face `x_{μ₁} = a_{μ₁}` no hole is met.

**The reduction to corner loops** (`exists_wordHomotopy_corridorParent_loop_cornerLoop`,
Codex rs67 §4.1). For every link `x → x + e_k` between two free cells, selected by the tree or
not, the fundamental loop is homotopic to the corner loop `Γ_c [c, c + w e_k] Γ_{c + w e_k}⁻¹`
of the two lower corners through exactly the count of rs67 (3.1), every face in the box
`[Y(x), x + e_k]` inside the two free cells.

**Corner-loop fillings** (`exists_wordHomotopy_cornerLoop_second`,
`exists_wordHomotopy_cornerLoop_upper`, Codex rs67 §5.2). The corner loop along `μ₂` contracts by
the planar sort of the two corner words (`≤ s₁ (s₂ + w)` exchanges, faces at the tail of `c`);
along a direction `k > μ₂` the block `k^w` first sweeps through `A₂ R_c` (the ribbons keep
`x_{μ₁} = a_{μ₁}` over `A₂` and the coordinates strictly between `μ₂` and `k` over `R_c`), then the
planar sort closes it (`≤ w (s₁ + s₂ + ∑_{μ₂ < ν < k} s_ν) + s₁ s₂`). With rs67 (5.1) (the tail cut
levels avoid the hole intervals; automatic for one envelope) these faces miss every hole; that
corollary and the assembled `≤ 6 D²` bound for every corridor link (rs67 §5.3) are not stated here.

Scope: theorems about the reconstructed corridor tree (rs67 reconstruction, with the changed
preparation of Codex rs78), a reduction, NOT the source statement of CMP 122 (1989) 355, p. 382
(B:779–787); Divergences m16-par, RS44-FILLING.
-/

@[expose] public section

open SimpleGraph

namespace SimpleGraph

variable {ι κ : Type*} [Fintype κ]

/-- The lower corner of the product cell of a free site of `A = [a, b] ∖ ⋃ H_i` lies in `A`. -/
theorem holeCellCorner_mem_Icc_diff_iUnion {a b : ι → ℤ} {lo hi : κ → ι → ℤ} {x : ι → ℤ}
    (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) :
    holeCellCorner lo hi a x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) :=
  ⟨⟨le_holeCellCorner lo hi a x, (holeCellCorner_le hx.1.1).trans hx.1.2⟩, fun hU ↦ hx.2 (by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hU
    exact Set.mem_iUnion.2
      ⟨i, (mem_Icc_iff_of_holeCell_eq (holeCell_holeCellCorner hx.1.1) i).1 hi⟩)⟩

end SimpleGraph

namespace LatticeGauge

variable {ι : Type*} [LinearOrder ι]

/-! ### Straight axial words -/

section Axial

/-- An axial word along an offset vanishing off one direction `σ` of a decreasing ordering is
the straight word along `σ`. -/
theorem axialWord_eq_replicate_of_pairwise {o : List ι} (ho : o.Pairwise (· > ·)) {σ : ι}
    (hσ : σ ∈ o) {n : ι → ℤ} (hn : ∀ ν, ν ≠ σ → n ν = 0) (h0 : 0 ≤ n σ) :
    axialWord o n = List.replicate (n σ).toNat (σ, true) := by
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem hσ
  rw [List.pairwise_append, List.pairwise_cons] at ho
  obtain ⟨-, ⟨h₂, -⟩, h₄⟩ := ho
  have e₁ : axialWord o₁ n = [] :=
    axialWord_eq_nil fun ν hν ↦ hn ν (h₄ ν hν σ List.mem_cons_self).ne'
  have e₂ : axialWord o₂ n = [] := axialWord_eq_nil fun ν hν ↦ hn ν (h₂ ν hν).ne
  have hcons : axialWord (σ :: o₂) n =
      List.replicate (n σ).natAbs (σ, decide (0 ≤ n σ)) ++ axialWord o₂ n := by
    simp [axialWord]
  have hd : decide (0 ≤ n σ) = true := decide_eq_true h0
  rw [axialWord_append, hcons, e₁, e₂, hd, List.nil_append, List.append_nil]
  congr 1
  omega

/-- **Extending the last nonzero block of an axial word**: if `n ≥ 0` at `σ ∈ o` (decreasing),
`n` vanishes along the directions of `o` below `σ`, and `n'` is `n` with `σ`-coordinate raised
by `m`, then the axial word of `n` followed by `m` steps along `σ` is the axial word of `n'`. -/
theorem axialWord_append_replicate {o : List ι} (ho : o.Pairwise (· > ·)) {σ : ι} (hσ : σ ∈ o)
    {n n' : ι → ℤ} {m : ℕ} (h0 : 0 ≤ n σ) (hσ' : n' σ = n σ + m)
    (hne : ∀ ν, ν ≠ σ → n' ν = n ν) (hz : ∀ ν ∈ o, ν < σ → n ν = 0) :
    axialWord o n ++ List.replicate m (σ, true) = axialWord o n' := by
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem hσ
  rw [List.pairwise_append, List.pairwise_cons] at ho
  obtain ⟨-, ⟨h₂, -⟩, h₄⟩ := ho
  have hcons : ∀ n : ι → ℤ, axialWord (σ :: o₂) n =
      List.replicate (n σ).natAbs (σ, decide (0 ≤ n σ)) ++ axialWord o₂ n := fun _ ↦ by
    simp [axialWord]
  have hz₂ : ∀ ν ∈ o₂, n ν = 0 := fun ν hν ↦
    hz ν (List.mem_append_right _ (List.mem_cons_of_mem _ hν)) (h₂ ν hν)
  have e₁ : axialWord o₁ n' = axialWord o₁ n :=
    axialWord_congr fun ν hν ↦ hne ν (h₄ ν hν σ List.mem_cons_self).ne'
  have e₂ : axialWord o₂ n = [] := axialWord_eq_nil hz₂
  have e₂' : axialWord o₂ n' = [] :=
    axialWord_eq_nil fun ν hν ↦ (hne ν (h₂ ν hν).ne).trans (hz₂ ν hν)
  have hd : decide (0 ≤ n σ) = true := decide_eq_true h0
  have hd' : decide (0 ≤ n' σ) = true := decide_eq_true (by omega)
  rw [axialWord_append, hcons, axialWord_append, hcons, e₁, e₂, e₂', hd, hd', List.append_nil,
    List.append_nil, List.append_assoc, ← List.replicate_add]
  congr 2
  omega

end Axial

/-! ### The root words of the cell corners -/

section Corner

variable [Fintype ι] {κ : Type*}

/-- **Two blocked candidates meet in one hole** (Codex rs67 §4.2; the argument of
`SimpleGraph.exists_sub_single_mem_Icc_sdiff_iUnion_Icc`): for a free site `x` of
`A = [a, b] ∖ ⋃ H_i` with `a_μ < x_μ` whose step down `x - e_μ` is blocked, the step down along
any other direction `ν` is free. -/
theorem sub_single_mem_of_sub_single_notMem {a b : ι → ℤ} {lo hi : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {x : ι → ℤ} (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) {μ ν : ι} (hμν : μ ≠ ν)
    (hμ : a μ < x μ) (hblk : x - Pi.single μ 1 ∉ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) :
    x - Pi.single ν 1 ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) := by
  have hlo : ∀ i ν, a ν + 1 ≤ lo i ν := fun i ν ↦ by
    have h := ((Set.Icc_subset_Icc_iff (sub_one_le_add_one (hne i))).1 (hP i)).1 ν
    simp only [Pi.sub_apply, Pi.one_apply] at h
    omega
  have hc : ∀ μ ρ, (x - Pi.single μ 1 : ι → ℤ) ρ = if ρ = μ then x ρ - 1 else x ρ := fun μ ρ ↦ by
    by_cases h : ρ = μ
    · subst h; simp
    · simp [h]
  have hPμ : ∀ μ, a μ < x μ → x - Pi.single μ 1 ∈ Set.Icc a b := fun μ hμ ↦
    ⟨fun ρ ↦ by
        have h1 : a ρ ≤ x ρ := hx.1.1 ρ
        change a ρ ≤ (x - Pi.single μ 1 : ι → ℤ) ρ
        rw [hc]
        split_ifs with h
        · subst h; omega
        · exact h1,
      fun ρ ↦ by
        have h1 : x ρ ≤ b ρ := hx.1.2 ρ
        change (x - Pi.single μ 1 : ι → ℤ) ρ ≤ b ρ
        rw [hc]
        split_ifs <;> omega⟩
  obtain ⟨i, hxi⟩ : ∃ i, x - Pi.single μ 1 ∈ Set.Icc (lo i) (hi i) := by
    by_contra h
    push Not at h
    exact hblk ⟨hPμ μ hμ, fun hU ↦ by
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hU
      exact h i hxi⟩
  have hν : a ν < x ν := by
    have h1 : lo i ν ≤ (x - Pi.single μ 1 : ι → ℤ) ν := hxi.1 ν
    rw [hc, ite_eq_right (Ne.symm hμν)] at h1
    have := hlo i ν
    omega
  refine ⟨hPμ ν hν, fun hU ↦ ?_⟩
  obtain ⟨l, hxl⟩ := Set.mem_iUnion.1 hU
  have hmem : x - Pi.single ν 1 ∈ Set.Icc (lo i - 1) (hi i + 1) := by
    refine ⟨fun ρ ↦ ?_, fun ρ ↦ ?_⟩
    · have h1 : lo i ρ ≤ (x - Pi.single μ 1 : ι → ℤ) ρ := hxi.1 ρ
      change lo i ρ - 1 ≤ (x - Pi.single ν 1 : ι → ℤ) ρ
      simp only [hc] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
    · have h1 : (x - Pi.single μ 1 : ι → ℤ) ρ ≤ hi i ρ := hxi.2 ρ
      change (x - Pi.single ν 1 : ι → ℤ) ρ ≤ hi i ρ + 1
      simp only [hc] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
  obtain rfl : i = l := by
    by_contra h
    exact Set.disjoint_left.1 (disjoint_Icc_sub_one_add_one_of_two_le_dist (hne i) (hsep i l h))
      hmem hxl
  have key : ∀ ρ, lo i ρ ≤ x ρ ∧ x ρ ≤ hi i ρ := fun ρ ↦ by
    have h1 : lo i ρ ≤ (x - Pi.single μ 1 : ι → ℤ) ρ := hxi.1 ρ
    have h2 : (x - Pi.single μ 1 : ι → ℤ) ρ ≤ hi i ρ := hxi.2 ρ
    have h3 : lo i ρ ≤ (x - Pi.single ν 1 : ι → ℤ) ρ := hxl.1 ρ
    have h4 : (x - Pi.single ν 1 : ι → ℤ) ρ ≤ hi i ρ := hxl.2 ρ
    simp only [hc] at h1 h2 h3 h4
    by_cases hρ : ρ = μ
    · have hρν : ρ ≠ ν := fun h ↦ hμν (hρ.symm.trans h)
      rw [ite_eq_right hρν] at h3 h4
      exact ⟨h3, h4⟩
    · rw [ite_eq_right hρ] at h1 h2
      exact ⟨h1, h2⟩
  exact hx.2 (Set.mem_iUnion.2 ⟨i, fun ρ ↦ (key ρ).1, fun ρ ↦ (key ρ).2⟩)

omit [Fintype ι] in
/-- **On a lower face of the box no hole is met**: a site `x` of `[a, b]` with `x_μ = a_μ` has
its step down along any other direction `ν` with `a_ν < x_ν` in `A = [a, b] ∖ ⋃ H_i`, since
every hole lies above the lower faces of the box. -/
theorem sub_single_mem_of_apply_eq {a b : ι → ℤ} {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b) {x : ι → ℤ}
    (hx : x ∈ Set.Icc a b) {μ ν : ι} (hμν : μ ≠ ν) (hxμ : x μ = a μ) (hν : a ν < x ν) :
    x - Pi.single ν 1 ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) := by
  have hlo : ∀ i ν, a ν + 1 ≤ lo i ν := fun i ν ↦ by
    have h := ((Set.Icc_subset_Icc_iff (sub_one_le_add_one (hne i))).1 (hP i)).1 ν
    simp only [Pi.sub_apply, Pi.one_apply] at h
    omega
  refine ⟨⟨fun ρ ↦ ?_, fun ρ ↦ ?_⟩, fun hU ↦ ?_⟩
  · have h1 : a ρ ≤ x ρ := hx.1 ρ
    by_cases hρ : ρ = ν
    · subst hρ; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
    · simpa [Pi.single_eq_of_ne hρ] using h1
  · have h1 : x ρ ≤ b ρ := hx.2 ρ
    by_cases hρ : ρ = ν
    · subst hρ; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
    · simpa [Pi.single_eq_of_ne hρ] using h1
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hU
    have h1 : lo i μ ≤ (x - Pi.single ν 1 : ι → ℤ) μ := hi.1 μ
    simp only [Pi.sub_apply, Pi.single_eq_of_ne hμν, sub_zero, hxμ] at h1
    have := hlo i μ
    omega

/-- **The root word of a cell corner** (Codex rs67 (4.2); rs67 reconstruction on the corridor tree
of rs44 §6.2 / rs66 §3, with the changed preparation of Codex rs78: reduction, NOT the source
statement). Under the hypotheses of the corridor tree (`SimpleGraph.corridorParent_spec`), let
`μ₁ < μ₂` be the two least directions and `o` the directions above `μ₂` in decreasing order. The
root word of the lower corner `c` of a free product cell is `axialWord o (c - a)` followed by a
positive word `R` in the directions `μ₁`, `μ₂` with `c_{μ₁} - a_{μ₁}` and `c_{μ₂} - a_{μ₂}`
steps: in dimension four with `μ₁ = 0`, `μ₂ = 1`, `Γ_c = 3^{c₃ - a₃} 2^{c₂ - a₂} R_c`. -/
theorem exists_rootWord_corridorParent_corner [Nontrivial ι] [Fintype κ] {a b : ι → ℤ}
    {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {μ₁ μ₂ : ι} (h₁₂ : μ₁ < μ₂) (hμ₂ : ∀ ν, ν ≠ μ₁ → μ₂ ≤ ν)
    {o : List ι} (ho : o.Pairwise (· > ·)) (ho' : ∀ ν, ν ∈ o ↔ μ₂ < ν)
    {c : ι → ℤ} (hc : c ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hcY : holeCellCorner lo hi a c = c) :
    ∃ R : List (ι × Bool), (∀ s ∈ R, s = (μ₁, true) ∨ s = (μ₂, true)) ∧
      R.count (μ₁, true) = (c μ₁ - a μ₁).toNat ∧ R.count (μ₂, true) = (c μ₂ - a μ₂).toNat ∧
      rootWord a (corridorParent a b lo hi) c = axialWord o (c - a) ++ R := by
  obtain ⟨hstep, hpath⟩ := corridorParent_spec hne hP hsep
  obtain ⟨oa, hoa, hoa'⟩ : ∃ o : List ι, o.Pairwise (· > ·) ∧ ∀ μ, μ ∈ o :=
    ⟨(Finset.univ : Finset ι).sort (· ≥ ·),
      ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
        fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2),
      fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ)⟩
  have hμ₁ : ∀ ν, μ₁ ≤ ν := fun ν ↦ by
    by_cases h : ν = μ₁
    · exact h ▸ le_rfl
    · exact h₁₂.le.trans (hμ₂ ν h)
  have hroot : rootWord a (corridorParent a b lo hi) a = axialWord o (a - a) ++ [] := by
    rw [rootWord_self, sub_self, axialWord_zero]
    rfl
  suffices key : ∀ n : ℕ, ∀ c ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i),
      holeCellCorner lo hi a c = c → ∑ ν, (c ν - a ν).toNat ≤ n →
      ∃ R : List (ι × Bool), (∀ s ∈ R, s = (μ₁, true) ∨ s = (μ₂, true)) ∧
        R.count (μ₁, true) = (c μ₁ - a μ₁).toNat ∧ R.count (μ₂, true) = (c μ₂ - a μ₂).toNat ∧
        rootWord a (corridorParent a b lo hi) c = axialWord o (c - a) ++ R from
    key _ c hc hcY le_rfl
  intro n
  induction n with
  | zero =>
    intro c hc _ hn
    have hca : c = a := funext fun ν ↦ by
      have h1 := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hn) ν (Finset.mem_univ _)
      have h2 : a ν ≤ c ν := hc.1.1 ν
      omega
    subst hca
    exact ⟨[], by simp, by simp, by simp, hroot⟩
  | succ n ih =>
    intro c hc hcY hn
    by_cases hca : c = a
    · subst hca
      exact ⟨[], by simp, by simp, by simp, hroot⟩
    obtain ⟨μ, -, hμA⟩ := exists_sub_single_mem_Icc_sdiff_iUnion_Icc hne hP hsep hc hca
    obtain ⟨σ, hσA, hσmin, hd⟩ := corridorDescent_eq hμA
    have hPc : corridorParent a b lo hi c = c - Pi.single σ 1 := by
      rw [corridorParent, ite_eq_left hcY.symm, hd]
    have hyc : c - Pi.single σ 1 ≤ c := sub_le_self c (Pi.single_nonneg.2 zero_le_one)
    obtain ⟨c', hc'⟩ : ∃ c', holeCellCorner lo hi a (c - Pi.single σ 1) = c' := ⟨_, rfl⟩
    have hc'y : c' ≤ c - Pi.single σ 1 := by rw [← hc']; exact holeCellCorner_le hσA.1.1
    have hc'A : c' ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) := by
      rw [← hc']
      exact ⟨⟨le_holeCellCorner lo hi a _, (holeCellCorner_le hσA.1.1).trans hσA.1.2⟩,
        fun hU ↦ hσA.2 (by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hU
          exact Set.mem_iUnion.2 ⟨i, (mem_Icc_iff_of_holeCell_eq
            (holeCell_holeCellCorner hσA.1.1) i).1 hi⟩)⟩
    have hc'Y : holeCellCorner lo hi a c' = c' := by
      rw [← hc']
      exact holeCellCorner_eq_of_holeCell_eq a (holeCell_holeCellCorner hσA.1.1)
    have hc'ν : ∀ ν, ν ≠ σ → c' ν = c ν := fun ν hν ↦ by
      rw [← hc', holeCellCorner_apply_congr lo hi a (y := c) (by simp [Pi.single_eq_of_ne hν])]
      exact congrFun hcY ν
    have hc'σ : c' σ + 1 ≤ c σ := by
      have := hc'y σ
      simp only [Pi.sub_apply, Pi.single_eq_same] at this
      omega
    have hac' : a ≤ c' := by rw [← hc']; exact le_holeCellCorner lo hi a _
    have hrank : ∑ ν, (c' ν - a ν).toNat ≤ n := by
      obtain ⟨-, hadj, -⟩ := hstep c hc hca
      rw [hPc] at hadj
      have h1 := sum_toNat_sub_add_one_of_adj_of_le (a := a) hadj hyc hσA.1.1
      have h2 : ∑ ν, (c' ν - a ν).toNat ≤ ∑ ν, ((c - Pi.single σ 1 : ι → ℤ) ν - a ν).toNat :=
        Finset.sum_le_sum fun ν _ ↦ by
          have h3 : c' ν ≤ (c - Pi.single σ 1 : ι → ℤ) ν := hc'y ν
          have h4 : a ν ≤ c' ν := hac' ν
          omega
      omega
    obtain ⟨R', hR', h1', h2', hΓ'⟩ := ih c' hc'A hc'Y hrank
    obtain ⟨p, hp, -, hget, -, -⟩ := hpath c hc
    have hΓ : rootWord a (corridorParent a b lo hi) c =
        rootWord a (corridorParent a b lo hi) c' ++
          List.replicate (c σ - c' σ).toNat (σ, true) := by
      have hy' := rootWord_corridorParent hne hP hsep hoa hoa' hσA
      rw [hc'] at hy'
      have hax : axialWord oa (c - Pi.single σ 1 - c') =
          List.replicate ((c - Pi.single σ 1 - c' : ι → ℤ) σ).toNat (σ, true) :=
        axialWord_eq_replicate_of_pairwise hoa (hoa' σ)
          (fun ν hν ↦ by simp [hc'ν ν hν, Pi.single_eq_of_ne hν]) (sub_nonneg.2 hc'y σ)
      rw [rootWord_eq_append hca hp hget (s := (σ, false)) (by rw [hPc]; rfl), hPc, hy', hax,
        List.append_assoc]
      congr 1
      have h3 : (c σ - c' σ).toNat = ((c - Pi.single σ 1 - c' : ι → ℤ) σ).toNat + 1 := by
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      rw [h3, List.replicate_succ']
      rfl
    have hcnt : ∀ τ, (R' ++ List.replicate (c σ - c' σ).toNat (σ, true)).count (τ, true) =
        R'.count (τ, true) + if σ = τ then (c σ - c' σ).toNat else 0 := fun τ ↦ by
      rw [List.count_append, List.count_replicate]
      by_cases h : σ = τ <;> simp [h]
    by_cases hσ₁₂ : σ = μ₁ ∨ σ = μ₂
    · have hstem : axialWord o (c' - a) = axialWord o (c - a) := axialWord_congr fun ν hν ↦ by
        have hνσ : ν ≠ σ := by
          rintro rfl
          have := (ho' ν).1 hν
          rcases hσ₁₂ with h | h
          · exact absurd (h ▸ this) (not_lt.2 h₁₂.le)
          · exact absurd (h ▸ this) (lt_irrefl _)
        simp only [Pi.sub_apply, hc'ν ν hνσ]
      refine ⟨R' ++ List.replicate (c σ - c' σ).toNat (σ, true), fun s hs ↦ ?_, ?_, ?_, ?_⟩
      · rcases List.mem_append.1 hs with hs | hs
        · exact hR' s hs
        · rw [List.eq_of_mem_replicate hs]
          rcases hσ₁₂ with h | h <;> simp [h]
      · rw [hcnt, h1']
        split_ifs with h
        · have h4 : a σ ≤ c' σ := hac' σ
          rw [h] at hc'σ h4 ⊢
          omega
        · rw [hc'ν μ₁ (Ne.symm h), add_zero]
      · rw [hcnt, h2']
        split_ifs with h
        · have h4 : a σ ≤ c' σ := hac' σ
          rw [h] at hc'σ h4 ⊢
          omega
        · rw [hc'ν μ₂ (Ne.symm h), add_zero]
      · rw [hΓ, hΓ', hstem, List.append_assoc]
    · push Not at hσ₁₂
      have hσ : μ₂ < σ := lt_of_le_of_ne (hμ₂ σ hσ₁₂.1) (Ne.symm hσ₁₂.2)
      have hc₁ : c μ₁ = a μ₁ := by
        by_contra h
        have hlt : a μ₁ < c μ₁ := lt_of_le_of_ne (hc.1.1 μ₁) (Ne.symm h)
        by_cases hA₁ : c - Pi.single μ₁ 1 ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)
        · exact hσ₁₂.1 (le_antisymm (hσmin μ₁ hA₁) (hμ₁ σ))
        · have hA₂ := sub_single_mem_of_sub_single_notMem hne hP hsep hc h₁₂.ne hlt hA₁
          exact absurd (hσmin μ₂ hA₂) (not_le.2 hσ)
      have hlow : ∀ ν, ν ≠ μ₁ → ν < σ → c ν = a ν := fun ν hν₁ hνσ ↦ by
        by_contra h
        have hA := sub_single_mem_of_apply_eq hne hP hc.1 (Ne.symm hν₁) hc₁
          (lt_of_le_of_ne (hc.1.1 ν) (Ne.symm h))
        exact absurd (hσmin ν hA) (not_le.2 hνσ)
      have hc₂ : c μ₂ = a μ₂ := hlow μ₂ h₁₂.ne' hσ
      have hR'0 : R' = [] := by
        have hn₁ : (μ₁, true) ∉ R' := List.count_eq_zero.1 (by
          rw [h1', hc'ν μ₁ (Ne.symm hσ₁₂.1), hc₁, sub_self]; rfl)
        have hn₂ : (μ₂, true) ∉ R' := List.count_eq_zero.1 (by
          rw [h2', hc'ν μ₂ (Ne.symm hσ₁₂.2), hc₂, sub_self]; rfl)
        exact List.eq_nil_iff_forall_not_mem.2 fun s hs ↦
          (hR' s hs).elim (fun h ↦ hn₁ (h ▸ hs)) fun h ↦ hn₂ (h ▸ hs)
      refine ⟨[], by simp, by simp [hc₁], by simp [hc₂], ?_⟩
      rw [hΓ, hΓ', hR'0, List.append_nil, List.append_nil]
      refine axialWord_append_replicate ho ((ho' σ).2 hσ) (sub_nonneg.2 (hac' σ)) ?_
        (fun ν hν ↦ by simp only [Pi.sub_apply, hc'ν ν hν]) fun ν hν hνσ ↦ ?_
      · simp only [Pi.sub_apply]
        omega
      · have hν₁ : ν ≠ μ₁ := fun h ↦ absurd (h ▸ (ho' ν).1 hν) (not_lt.2 h₁₂.le)
        simp only [Pi.sub_apply, hc'ν ν hνσ.ne, hlow ν hν₁ hνσ, sub_self]

end Corner

/-! ### The reduction of an interface loop to the corner loop -/

section CornerLoop

/-- **The corner reduction of a cell-interface loop** (Codex rs67 §4.1, word form): for words
`A`, `B` with no step along `t`, the loop `Γ (A t^m B) t (Γ' (A B))⁻¹` is homotopic to the corner
loop `Γ t^{m+1} Γ'⁻¹` through the cell interface move after `Γ` (`WordHomotopy.cellInterface`,
`|B| + (m + 1) |A|` exchanges) and the free cancellation of `A B`. -/
theorem exists_wordHomotopy_cellInterface_cornerLoop {X : Type*} [AddGroup X] (e : ι → X)
    (x : X) (t : ι × Bool) (Γ Γ' A B : List (ι × Bool)) (hA : ∀ s ∈ A, s.1 ≠ t.1)
    (hB : ∀ s ∈ B, s.1 ≠ t.1) (m : ℕ) :
    ∃ H : WordHomotopy
        (Γ ++ (A ++ List.replicate m t ++ B) ++ t :: FreeGroup.invRev (Γ' ++ (A ++ B)))
        (Γ ++ List.replicate (m + 1) t ++ FreeGroup.invRev Γ'),
      H.area = B.length + (m + 1) * A.length ∧ ∀ f ∈ H.faces e x,
        f ∈ (WordHomotopy.cellInterface t A B hA hB m).faces e (pathEnd e x Γ) :=
  ⟨(((WordHomotopy.cellInterface t A B hA hB m).whisker Γ
      (FreeGroup.invRev (A ++ B) ++ FreeGroup.invRev Γ')).copy
        (by simp [FreeGroup.invRev_append]) rfl).trans
      ((WordHomotopy.cancelInvRev (Γ ++ List.replicate (m + 1) t) (FreeGroup.invRev Γ')
        (A ++ B)).copy (by simp) rfl),
    by simp [WordHomotopy.area_trans, WordHomotopy.area_whisker, WordHomotopy.area_cancelInvRev,
      WordHomotopy.area_cellInterface],
    fun f hf ↦ by
      simpa [WordHomotopy.faces_trans, WordHomotopy.faces_whisker,
        WordHomotopy.faces_cancelInvRev] using hf⟩

variable [Fintype ι] {κ : Type*} [Fintype κ]

/-- **Every cell-interface loop reduces to its corner loop** (Codex rs67 §4.1, (4.1); rs67
reconstruction on the corridor tree of rs44 §6.2 / rs66 §3, with the changed preparation of
Codex rs78: reduction, NOT the source statement). Under the hypotheses of the corridor tree
(`SimpleGraph.corridorParent_spec`), let `x`, `z = x + e_k` be sites of `A = [a, b] ∖ ⋃ H_i` in
different product cells, with lower corners `c = Y(x)` and `c' = Y(z) = c + w e_k`
(`SimpleGraph.holeCellCorner_add_single_of_ne`), selected by the tree or not. The fundamental
loop `Γ_x (k, +) Γ_z⁻¹` is homotopic to the corner loop `M_{c,k} = Γ_c k^w Γ_{c'}⁻¹` through
exactly `∑_{ν < k} (x_ν - c_ν) + w ∑_{ν > k} (x_ν - c_ν)` exchanges (rs67 (3.1)), every face
having its four corners in `[c, x + e_k]`, inside the two free cells
(`SimpleGraph.Icc_holeCellCorner_add_single_subset`). -/
theorem exists_wordHomotopy_corridorParent_loop_cornerLoop [Nontrivial ι] {a b : ι → ℤ}
    {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {x : ι → ℤ} {k : ι} (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hz : x + Pi.single k 1 ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hcross : holeCellCorner lo hi a (x + Pi.single k 1) ≠ holeCellCorner lo hi a x) :
    ∃ H : WordHomotopy (rootWord a (corridorParent a b lo hi) x ++ (k, true) ::
        FreeGroup.invRev (rootWord a (corridorParent a b lo hi) (x + Pi.single k 1)))
      (rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a x) ++
        List.replicate (holeCellCorner lo hi a (x + Pi.single k 1) k -
          holeCellCorner lo hi a x k).toNat (k, true) ++
        FreeGroup.invRev (rootWord a (corridorParent a b lo hi)
          (holeCellCorner lo hi a (x + Pi.single k 1)))),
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
  obtain ⟨-, hpath⟩ := corridorParent_spec hne hP hsep
  have hYz := holeCellCorner_add_single_of_ne hx.1.1 hcross
  have hYx : holeCellCorner lo hi a x ≤ x := holeCellCorner_le hx.1.1
  have hn0 : 0 ≤ x - holeCellCorner lo hi a x := sub_nonneg.2 hYx
  have hxz : x ≤ x + Pi.single k 1 := le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  have hcons : ∀ (n : ι → ℤ) (o : List ι), axialWord (k :: o) n =
      List.replicate (n k).natAbs (k, decide (0 ≤ n k)) ++ axialWord o n := fun _ _ ↦ by
    simp [axialWord]
  have hk₁ : ∀ ν ∈ o₁, ν ≠ k := fun ν hν ↦ ((h₁ ν).1 hν).ne'
  have hk₂ : ∀ ν ∈ o₂, ν ≠ k := fun ν hν ↦ ((h₂ ν).1 hν).ne
  have hRx : rootWord a (corridorParent a b lo hi) x =
      rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a x) ++
        (axialWord o₁ (x - holeCellCorner lo hi a x) ++
          List.replicate (x k - holeCellCorner lo hi a x k).natAbs (k, true) ++
            axialWord o₂ (x - holeCellCorner lo hi a x)) := by
    have hd0 : decide (0 ≤ (x - holeCellCorner lo hi a x) k) = true := decide_eq_true (hn0 k)
    rw [rootWord_corridorParent hne hP hsep ho ho' hx, hoo, axialWord_append, hcons, hd0,
      List.append_assoc]
    simp
  have hRz : rootWord a (corridorParent a b lo hi) (x + Pi.single k 1) =
      rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a (x + Pi.single k 1)) ++
        (axialWord o₁ (x - holeCellCorner lo hi a x) ++
          axialWord o₂ (x - holeCellCorner lo hi a x)) := by
    have hzk : (x + Pi.single k 1 - holeCellCorner lo hi a (x + Pi.single k 1) : ι → ℤ) k = 0 := by
      rw [hYz]; simp
    rw [rootWord_corridorParent hne hP hsep ho ho' hz, hoo, axialWord_append, hcons, hzk,
      axialWord_congr (o := o₁) (n' := x - holeCellCorner lo hi a x) fun ν hν ↦ by
        rw [hYz]; simp [Function.update_of_ne (hk₁ ν hν), Pi.single_eq_of_ne (hk₁ ν hν)],
      axialWord_congr (o := o₂) (n' := x - holeCellCorner lo hi a x) fun ν hν ↦ by
        rw [hYz]; simp [Function.update_of_ne (hk₂ ν hν), Pi.single_eq_of_ne (hk₂ ν hν)]]
    simp
  have hcA : holeCellCorner lo hi a x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) :=
    Icc_holeCellCorner_add_single_subset hx hz ⟨le_rfl, hYx.trans hxz⟩
  obtain ⟨q, hq, -, hgetq, -, -⟩ := hpath _ hcA
  obtain ⟨px, hpx, -, hgetx, -, -⟩ := hpath _ hx
  obtain ⟨pz, hpz, -, hgetz, -, -⟩ := hpath _ hz
  have hΓ := pathEnd_rootWord hq hgetq
  have hEx := pathEnd_rootWord hpx hgetx
  have hEz := pathEnd_rootWord hpz hgetz
  have hw : (holeCellCorner lo hi a (x + Pi.single k 1) k - holeCellCorner lo hi a x k).toNat =
      (x k - holeCellCorner lo hi a x k).natAbs + 1 := by
    rw [hYz, Function.update_self]
    have : holeCellCorner lo hi a x k ≤ x k := hYx k
    omega
  have hYzE : pathEnd (Pi.single · 1) (holeCellCorner lo hi a x)
      (List.replicate ((x k - holeCellCorner lo hi a x k).natAbs + 1) (k, true)) =
        Function.update (holeCellCorner lo hi a x) k (x k + 1) := by
    simp only [pathEnd_eq_add_sum, List.map_replicate, List.sum_replicate, ite_true]
    funext ν
    by_cases hν : ν = k
    · subst hν
      have h4 : holeCellCorner lo hi a x ν ≤ x ν := hYx ν
      have h5 : ((x ν - holeCellCorner lo hi a x ν).natAbs : ℤ) =
          x ν - holeCellCorner lo hi a x ν := Int.natAbs_of_nonneg (by omega)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Function.update_self]
      simp only [nsmul_eq_mul, mul_one]
      rw [Nat.cast_add, h5, Nat.cast_one]
      ring
    · simp [Function.update_of_ne hν, Pi.single_eq_of_ne hν]
  have hYzA := holeCellCorner_mem_Icc_diff_iUnion hz
  obtain ⟨qz, hqz, -, hgetqz, -, -⟩ := hpath _ hYzA
  have hΓz := pathEnd_rootWord hqz hgetqz
  generalize hA : axialWord o₁ (x - holeCellCorner lo hi a x) = A at hRx hRz
  generalize hB : axialWord o₂ (x - holeCellCorner lo hi a x) = B at hRx hRz
  have hAp : ∀ s ∈ A, s.1 ≠ k ∧ s.2 = true := fun s hs ↦ by
    rw [← hA] at hs
    exact ⟨((h₁ _).1 (mem_axialWord_of_nonneg hn0 hs).1).ne', (mem_axialWord_of_nonneg hn0 hs).2⟩
  have hBp : ∀ s ∈ B, s.1 ≠ k ∧ s.2 = true := fun s hs ↦ by
    rw [← hB] at hs
    exact ⟨((h₂ _).1 (mem_axialWord_of_nonneg hn0 hs).1).ne, (mem_axialWord_of_nonneg hn0 hs).2⟩
  have hAl : A.length = ∑ ν ∈ Finset.univ.filter (k < ·),
      (x ν - holeCellCorner lo hi a x ν).toNat := by
    rw [← hA]; exact length_axialWord_eq_sum_filter hn₁ h₁ hn0
  have hBl : B.length = ∑ ν ∈ Finset.univ.filter (· < k),
      (x ν - holeCellCorner lo hi a x ν).toNat := by
    rw [← hB]; exact length_axialWord_eq_sum_filter hn₂ h₂ hn0
  have hA' : ∀ s ∈ A, s.1 ≠ (k, true).1 := fun s hs ↦ (hAp s hs).1
  have hB' : ∀ s ∈ B, s.1 ≠ (k, true).1 := fun s hs ↦ (hBp s hs).1
  rw [hRx, pathEnd_append, hΓ] at hEx
  rw [hRz, pathEnd_append, hΓz, hYz, ← hYzE, ← pathEnd_append] at hEz
  obtain ⟨H, hHA, hHF⟩ := exists_wordHomotopy_cellInterface_cornerLoop (Pi.single · 1) a (k, true)
    (rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a x))
    (rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a (x + Pi.single k 1))) A B hA'
    hB' (x k - holeCellCorner lo hi a x k).natAbs
  rw [hRx, hRz, hw]
  refine ⟨H, ?_, fun f hf ↦ ?_⟩
  · rw [hHA, hAl, hBl]
    have : holeCellCorner lo hi a x k ≤ x k := hYx k
    have hm1 : (x k - holeCellCorner lo hi a x k).natAbs + 1 =
        (x k + 1 - holeCellCorner lo hi a x k).toNat := by omega
    rw [hm1]
  · have hf' := hHF f hf
    rw [hΓ] at hf'
    have hkp : ∀ j, ∀ s ∈ List.replicate j (k, true), s.2 = true := fun j s hs ↦ by
      rw [List.eq_of_mem_replicate hs]
    generalize (x k - holeCellCorner lo hi a x k).natAbs = m at hEx hEz hf' ⊢
    have hpA := List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨fun s hs ↦ (hAp s hs).2, hkp m⟩, fun s hs ↦ (hBp s hs).2⟩
    have hpA' := List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨fun s hs ↦ (hAp s hs).2, hkp (m + 1)⟩, fun s hs ↦ (hBp s hs).2⟩
    have hpZ := List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨hkp (m + 1), fun s hs ↦ (hAp s hs).2⟩, fun s hs ↦ (hBp s hs).2⟩
    rw [← List.append_assoc] at hEz
    refine corners_mem_of_mem_faces_cellInterface _ _ (k, true) A B hA' hB' _
      (fun i _ ↦ pathEnd_pathEnd_take_mem_Icc hpA le_rfl (hEx.trans_le hxz) i)
      (fun i _ ↦ pathEnd_pathEnd_take_mem_Icc hpA' le_rfl
        ((pathEnd_eq_of_perm (List.perm_append_comm.append_right B) _).trans hEz).le i)
      (fun j hj i _ ↦ pathEnd_pathEnd_take_mem_Icc
        (List.forall_mem_append.2 ⟨hkp j, fun s hs ↦ (hAp s hs).2⟩) le_rfl
        ((pathEnd_le_pathEnd_of_subperm hpZ ((((List.replicate_sublist_replicate _).2 hj).append
          (List.Sublist.refl A)).trans (List.sublist_append_left _ B)).subperm).trans hEz.le) i)
      hf'

/-- **A link inside one cell** (Codex rs67 §4.1, last paragraph; rs67 reconstruction on the
corridor tree of rs44 §6.2 / rs66 §3, with the changed preparation of Codex rs78: reduction, NOT
the source statement). Under the hypotheses of the corridor tree, let `x`, `z = x + e_k` be sites
of `A = [a, b] ∖ ⋃ H_i` in the same product cell, `c = Y(x) = Y(z)`. The root words are
`Γ_c A k^m B` and `Γ_c A k^{m+1} B`, and the fundamental loop contracts through at most
`∑_{ν < k} (x_ν - c_ν)` exchanges (`≤ (d - 1) D`; move the new step left through `B`), every face
having its four corners in `[c, x + e_k]`, inside the free cell. -/
theorem exists_wordHomotopy_corridorParent_loop_of_eq [Nontrivial ι] {a b : ι → ℤ}
    {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {x : ι → ℤ} {k : ι} (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hz : x + Pi.single k 1 ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))
    (hsame : holeCellCorner lo hi a (x + Pi.single k 1) = holeCellCorner lo hi a x) :
    ∃ H : WordHomotopy (rootWord a (corridorParent a b lo hi) x ++ (k, true) ::
        FreeGroup.invRev (rootWord a (corridorParent a b lo hi) (x + Pi.single k 1))) [],
      H.area ≤ ∑ ν ∈ Finset.univ.filter (· < k), (x ν - holeCellCorner lo hi a x ν).toNat ∧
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
  obtain ⟨-, hpath⟩ := corridorParent_spec hne hP hsep
  have hYx : holeCellCorner lo hi a x ≤ x := holeCellCorner_le hx.1.1
  have hn0 : 0 ≤ x - holeCellCorner lo hi a x := sub_nonneg.2 hYx
  have hxz : x ≤ x + Pi.single k 1 := le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one)
  have hcons : ∀ (n : ι → ℤ) (o : List ι), axialWord (k :: o) n =
      List.replicate (n k).natAbs (k, decide (0 ≤ n k)) ++ axialWord o n := fun _ _ ↦ by
    simp [axialWord]
  have hk₁ : ∀ ν ∈ o₁, ν ≠ k := fun ν hν ↦ ((h₁ ν).1 hν).ne'
  have hk₂ : ∀ ν ∈ o₂, ν ≠ k := fun ν hν ↦ ((h₂ ν).1 hν).ne
  have hRx : rootWord a (corridorParent a b lo hi) x =
      rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a x) ++
        (axialWord o₁ (x - holeCellCorner lo hi a x) ++
          List.replicate (x k - holeCellCorner lo hi a x k).natAbs (k, true) ++
            axialWord o₂ (x - holeCellCorner lo hi a x)) := by
    have hd0 : decide (0 ≤ (x - holeCellCorner lo hi a x) k) = true := decide_eq_true (hn0 k)
    rw [rootWord_corridorParent hne hP hsep ho ho' hx, hoo, axialWord_append, hcons, hd0,
      List.append_assoc]
    simp
  have hRz : rootWord a (corridorParent a b lo hi) (x + Pi.single k 1) =
      rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a x) ++
        (axialWord o₁ (x - holeCellCorner lo hi a x) ++
          List.replicate ((x k - holeCellCorner lo hi a x k).natAbs + 1) (k, true) ++
            axialWord o₂ (x - holeCellCorner lo hi a x)) := by
    have hzk : (x + Pi.single k 1 - holeCellCorner lo hi a x : ι → ℤ) k =
        x k - holeCellCorner lo hi a x k + 1 := by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      ring
    have hYk : holeCellCorner lo hi a x k ≤ x k := hYx k
    have hd0 : decide (0 ≤ (x + Pi.single k 1 - holeCellCorner lo hi a x : ι → ℤ) k) = true :=
      decide_eq_true (by rw [hzk]; omega)
    have hm : ((x + Pi.single k 1 - holeCellCorner lo hi a x : ι → ℤ) k).natAbs =
        (x k - holeCellCorner lo hi a x k).natAbs + 1 := by
      rw [hzk]; omega
    rw [rootWord_corridorParent hne hP hsep ho ho' hz, hsame, hoo, axialWord_append, hcons, hd0,
      hm, axialWord_congr (o := o₁) (n' := x - holeCellCorner lo hi a x) fun ν hν ↦ by
        simp [Pi.single_eq_of_ne (hk₁ ν hν)],
      axialWord_congr (o := o₂) (n' := x - holeCellCorner lo hi a x) fun ν hν ↦ by
        simp [Pi.single_eq_of_ne (hk₂ ν hν)]]
    simp
  have hcA : holeCellCorner lo hi a x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) :=
    holeCellCorner_mem_Icc_diff_iUnion hx
  obtain ⟨q, hq, -, hgetq, -, -⟩ := hpath _ hcA
  obtain ⟨px, hpx, -, hgetx, -, -⟩ := hpath _ hx
  obtain ⟨pz, hpz, -, hgetz, -, -⟩ := hpath _ hz
  have hΓ := pathEnd_rootWord hq hgetq
  have hEx := pathEnd_rootWord hpx hgetx
  have hEz := pathEnd_rootWord hpz hgetz
  rw [hRx, pathEnd_append, hΓ] at hEx
  rw [hRz, pathEnd_append, hΓ] at hEz
  have hAp : ∀ s ∈ axialWord o₁ (x - holeCellCorner lo hi a x), s.2 = true := fun s hs ↦
    (mem_axialWord_of_nonneg hn0 hs).2
  have hBp : ∀ s ∈ axialWord o₂ (x - holeCellCorner lo hi a x), s.1 ≠ k ∧ s.2 = true :=
    fun s hs ↦ ⟨((h₂ _).1 (mem_axialWord_of_nonneg hn0 hs).1).ne,
      (mem_axialWord_of_nonneg hn0 hs).2⟩
  have hBl := length_axialWord_eq_sum_filter hn₂ h₂ hn0
  simp only [Pi.sub_apply] at hBl
  rw [hRx, hRz]
  generalize rootWord a (corridorParent a b lo hi) (holeCellCorner lo hi a x) = Γ at hΓ ⊢
  generalize axialWord o₁ (x - holeCellCorner lo hi a x) = A at hAp hEx hEz ⊢
  generalize axialWord o₂ (x - holeCellCorner lo hi a x) = B at hBp hBl hEx hEz ⊢
  generalize (x k - holeCellCorner lo hi a x k).natAbs = m at hEx hEz ⊢
  have hkp : ∀ j, ∀ s ∈ List.replicate j (k, true), s.2 = true := fun j s hs ↦ by
    rw [List.eq_of_mem_replicate hs]
  have hloop : Γ ++ (A ++ List.replicate m (k, true) ++ B) ++ (k, true) ::
      FreeGroup.invRev (Γ ++ (A ++ List.replicate (m + 1) (k, true) ++ B)) =
        Γ ++ (A ++ List.replicate m (k, true) ++ B ++ (k, true) ::
          FreeGroup.invRev (A ++ List.replicate (m + 1) (k, true) ++ B)) ++
            FreeGroup.invRev Γ := by
    simp [FreeGroup.invRev_append]
  rw [hloop, ← hBl]
  refine exists_wordHomotopy_conj _ a Γ _ _ ?_
  rw [hΓ]
  have hvA : ∀ j, ∀ s ∈ [] ++ (A ++ List.replicate j (k, true) ++ B), s.2 = true :=
    fun j s hs ↦ by
      rw [List.nil_append] at hs
      rcases List.mem_append.1 hs with hs | hs
      · rcases List.mem_append.1 hs with hs | hs
        · exact hAp s hs
        · exact hkp j s hs
      · exact (hBp s hs).2
  refine exists_wordHomotopy_loop_of_eq_replicate _ _ (k, true) rfl rfl
    (fun s hs ↦ (hBp s hs).1) (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have h := pathEnd_pathEnd_take_mem_Icc (c := holeCellCorner lo hi a x)
      (y := holeCellCorner lo hi a x) (u := x + Pi.single k 1) (W := [])
      (B := A ++ List.replicate m (k, true) ++ B) (hvA m) le_rfl
      (by rw [List.nil_append]; exact hEx.trans_le hxz) i
    rwa [pathEnd_nil] at h
  · have h := pathEnd_pathEnd_take_mem_Icc (c := holeCellCorner lo hi a x)
      (y := holeCellCorner lo hi a x) (u := x + Pi.single k 1) (W := [])
      (B := A ++ List.replicate (m + 1) (k, true) ++ B) (hvA (m + 1)) le_rfl
      (by rw [List.nil_append]; exact hEz.le) i
    rwa [pathEnd_nil] at h

end CornerLoop

/-! ### Coordinates of positive paths -/

section Coord

/-- **The coordinates of the end of a positive path**: its start plus the number of its steps
along each direction. -/
theorem pathEnd_apply_of_forall_snd {y : ι → ℤ} {w : List (ι × Bool)}
    (hw : ∀ s ∈ w, s.2 = true) (ν : ι) :
    pathEnd (Pi.single · 1) y w ν = y ν + w.count (ν, true) := by
  induction w generalizing y with
  | nil => simp
  | cons s w ih =>
    obtain ⟨μ, β⟩ := s
    obtain rfl : β = true := hw _ List.mem_cons_self
    rw [pathEnd_cons, ih fun s hs ↦ hw s (List.mem_cons_of_mem _ hs)]
    change (y + Pi.single μ 1 : ι → ℤ) ν + _ = _
    by_cases h : μ = ν
    · subst h
      rw [List.count_cons_self]
      simp only [Pi.add_apply, Pi.single_eq_same]
      push_cast
      ring
    · simp [h]

/-- The number of steps along `ν` of an axial word with nonnegative offset over a
duplicate-free ordering `o`: `n ν` if `ν ∈ o`, else `0`. -/
theorem count_axialWord_of_nonneg {o : List ι} (ho : o.Nodup) {n : ι → ℤ} (hn : 0 ≤ n)
    (ν : ι) : (axialWord o n).count (ν, true) = if ν ∈ o then (n ν).toNat else 0 := by
  induction o with
  | nil => simp [axialWord]
  | cons μ o ih =>
    rw [List.nodup_cons] at ho
    have hcons : axialWord (μ :: o) n =
        List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ)) ++ axialWord o n := by
      simp [axialWord]
    have hd : decide (0 ≤ n μ) = true := decide_eq_true (hn μ)
    have h0 : 0 ≤ n μ := hn μ
    rw [hcons, hd, List.count_append, List.count_replicate, ih ho.2]
    by_cases h : μ = ν
    · subst h
      simp [ho.1]
      omega
    · have h' : ((μ, true) == (ν, true)) = false := by simp [h]
      simp [h', Ne.symm h]

/-- The coordinates of `y + m e_i + n e_j`. -/
theorem add_nsmul_single_add_nsmul_single_apply (y : ι → ℤ) {i j : ι} (m n : ℕ) (ν : ι) :
    (y + m • Pi.single i (1 : ℤ) + n • Pi.single j 1 : ι → ℤ) ν =
      y ν + (if ν = i then (m : ℤ) else 0) + if ν = j then (n : ℤ) else 0 := by
  by_cases hi : ν = i <;> by_cases hj : ν = j <;> subst_vars <;>
    simp [Pi.single_eq_of_ne, *]

end Coord

/-! ### Corner-loop fillings -/

section CornerFill

variable [Fintype ι] {κ : Type*} [Fintype κ]

/-- **The corner loop along the second direction** (Codex rs67 §5.2, `k = 2`: planar sort; rs67
reconstruction on the corridor tree of rs44 §6.2 / rs66 §3, with the changed preparation of
Codex rs78: reduction, NOT the source statement). Under the hypotheses of the corridor tree, let
`μ₁ < μ₂` be the two least directions and `c`, `c'` lower corners of free cells with `c'` the
translate of `c` by `w = c'_{μ₂} - c_{μ₂} ≥ 0` along `μ₂`. The corner loop
`M_{c,μ₂} = Γ_c μ₂^w Γ_{c'}⁻¹` contracts through at most `(c_{μ₁} - a_{μ₁}) (c'_{μ₂} - a_{μ₂})`
exchanges (`≤ D²`), every face having its four corners in `[a, c']` with the coordinates above
`μ₂` those of `c`: the common stem of the two corner root words (rs67 (4.2)) is removed and the
two planar words are sorted (`exists_wordHomotopy_planarSort`). -/
theorem exists_wordHomotopy_cornerLoop_second [Nontrivial ι] {a b : ι → ℤ} {lo hi : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {μ₁ μ₂ : ι} (h₁₂ : μ₁ < μ₂) (hμ₂ : ∀ ν, ν ≠ μ₁ → μ₂ ≤ ν) {c c' : ι → ℤ}
    (hc : c ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) (hcY : holeCellCorner lo hi a c = c)
    (hc' : c' ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) (hc'Y : holeCellCorner lo hi a c' = c')
    (hcc' : ∀ ν, ν ≠ μ₂ → c' ν = c ν) (hle : c μ₂ ≤ c' μ₂) :
    ∃ H : WordHomotopy (rootWord a (corridorParent a b lo hi) c ++
        List.replicate (c' μ₂ - c μ₂).toNat (μ₂, true) ++
          FreeGroup.invRev (rootWord a (corridorParent a b lo hi) c')) [],
      H.area ≤ (c μ₁ - a μ₁).toNat * (c' μ₂ - a μ₂).toNat ∧
      ∀ f ∈ H.faces (Pi.single · 1) a,
        f.1.site ∈ {y | y ∈ Set.Icc a c' ∧ ∀ ν, μ₂ < ν → y ν = c ν} ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ {y | y ∈ Set.Icc a c' ∧ ∀ ν, μ₂ < ν → y ν = c ν} ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ {y | y ∈ Set.Icc a c' ∧ ∀ ν, μ₂ < ν → y ν = c ν} ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          {y | y ∈ Set.Icc a c' ∧ ∀ ν, μ₂ < ν → y ν = c ν} := by
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Pairwise (· > ·) ∧ ∀ ν, ν ∈ o ↔ μ₂ < ν :=
    ⟨(Finset.univ.filter (μ₂ < ·)).sort (· ≥ ·),
      ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
        fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2),
      fun ν ↦ by simp [Finset.mem_sort]⟩
  have hond : o.Nodup := ho.imp fun h ↦ h.ne'
  obtain ⟨R, hR, hR₁, hR₂, hΓ⟩ :=
    exists_rootWord_corridorParent_corner hne hP hsep h₁₂ hμ₂ ho ho' hc hcY
  obtain ⟨R', hR', hR'₁, hR'₂, hΓ'⟩ :=
    exists_rootWord_corridorParent_corner hne hP hsep h₁₂ hμ₂ ho ho' hc' hc'Y
  have hS : axialWord o (c' - a) = axialWord o (c - a) := axialWord_congr fun ν hν ↦ by
    simp only [Pi.sub_apply, hcc' ν ((ho' ν).1 hν).ne']
  have hac : 0 ≤ c - a := sub_nonneg.2 hc.1.1
  have hx₀ : ∀ ν, pathEnd (Pi.single · 1) a (axialWord o (c - a)) ν =
      a ν + if ν ∈ o then ((c ν - a ν).toNat : ℤ) else 0 := fun ν ↦ by
    rw [pathEnd_apply_of_forall_snd (fun s hs ↦ (mem_axialWord_of_nonneg hac hs).2),
      count_axialWord_of_nonneg hond hac]
    split_ifs <;> simp
  have hword : axialWord o (c - a) ++ R ++ List.replicate (c' μ₂ - c μ₂).toNat (μ₂, true) ++
      FreeGroup.invRev (axialWord o (c - a) ++ R') = axialWord o (c - a) ++
        (R ++ List.replicate (c' μ₂ - c μ₂).toNat (μ₂, true) ++ FreeGroup.invRev R') ++
          FreeGroup.invRev (axialWord o (c - a)) := by
    simp [FreeGroup.invRev_append]
  rw [hΓ, hΓ', hS, hword]
  refine exists_wordHomotopy_conj _ a _ _ _ (exists_wordHomotopy_planarSort (Pi.single · 1)
    h₁₂.ne (S := {y | y ∈ Set.Icc a c' ∧ ∀ ν, μ₂ < ν → y ν = c ν}) hR' ?_ ?_ ?_ ?_ ?_ ?_)
  · intro m hm n hn
    change (_ ∈ Set.Icc a c') ∧ ∀ ν, μ₂ < ν → _ = c ν
    have h2 : a μ₂ ≤ c μ₂ := hc.1.1 μ₂
    refine ⟨⟨fun ν ↦ ?_, fun ν ↦ ?_⟩, fun ν hν ↦ ?_⟩ <;>
      simp only [add_nsmul_single_add_nsmul_single_apply, hx₀]
    · have h1 : a ν ≤ c ν := hc.1.1 ν
      split_ifs <;> omega
    · have h1 : a ν ≤ c ν := hc.1.1 ν
      by_cases hν₂ : ν = μ₂
      · subst hν₂
        have hν₁ : ¬ν ∈ o := fun h ↦ lt_irrefl _ ((ho' ν).1 h)
        simp only [hν₁, ite_false, h₁₂.ne', ite_true]
        omega
      · rw [hcc' ν hν₂]
        by_cases hν₁ : ν = μ₁
        · subst hν₁
          have hν : ¬ν ∈ o := fun h ↦ (not_lt.2 h₁₂.le) ((ho' ν).1 h)
          simp only [hν, ite_false, ite_true, hν₂]
          omega
        · have hν : ν ∈ o := (ho' ν).2 (lt_of_le_of_ne (hμ₂ ν hν₁) (Ne.symm hν₂))
          simp only [hν, ite_true, hν₁, hν₂, ite_false]
          omega
    · have h1 : a ν ≤ c ν := hc.1.1 ν
      have hν₁ : ν ≠ μ₁ := fun h ↦ (not_lt.2 h₁₂.le) (h ▸ hν)
      simp only [(ho' ν).2 hν, ite_true, hν₁, hν.ne', ite_false]
      omega
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact hR s hs
    · exact Or.inr (List.eq_of_mem_replicate hs)
  · rw [List.count_append, hR₁, List.count_replicate]
    simp [h₁₂.ne']
  · rw [List.count_append, hR₂, List.count_replicate]
    simp only [beq_self_eq_true, ite_true]
    have h2 : a μ₂ ≤ c μ₂ := hc.1.1 μ₂
    omega
  · rw [hR'₁, hcc' μ₁ h₁₂.ne]
  · exact hR'₂

omit [Fintype ι] in
/-- A word whose steps are all `(i, +)` or `(j, +)` has length `count (i, +) + count (j, +)`. -/
theorem length_eq_count_add_count {i j : ι} (hij : i ≠ j) {w : List (ι × Bool)}
    (hw : ∀ s ∈ w, s = (i, true) ∨ s = (j, true)) :
    w.length = w.count (i, true) + w.count (j, true) := by
  induction w with
  | nil => simp
  | cons s w ih =>
    have ih' := ih fun s hs ↦ hw s (List.mem_cons_of_mem _ hs)
    have hne : ((i, true) : ι × Bool) ≠ (j, true) := fun h ↦ hij (congrArg Prod.fst h)
    rcases hw s List.mem_cons_self with rfl | rfl
    · rw [List.count_cons_self, List.count_cons_of_ne hne, List.length_cons, ih']
      omega
    · rw [List.count_cons_self, List.count_cons_of_ne hne.symm, List.length_cons, ih']
      omega

/-- **The corner loop along a later direction** (Codex rs67 §5.2, `k = 3, 4`: sweep, then planar
sort; rs67 reconstruction on the corridor tree of rs44 §6.2 / rs66 §3, with the changed
preparation of Codex rs78: reduction, NOT the source statement). Under the hypotheses of the
corridor tree, let `μ₁ < μ₂` be the two least directions, `k` a direction above `μ₂`, and `c`,
`c'` lower corners of free cells with `c'` the translate of `c` by `w = c'_k - c_k ≥ 0` along
`k`. The corner loop `M_{c,k} = Γ_c k^w Γ_{c'}⁻¹` contracts through at most
`w (s₁ + s₂ + ∑_{μ₂ < ν < k} s_ν) + s₁ s₂` exchanges, `s_ν = c_ν - a_ν` (rs67 §5.2:
`w(s₁ + s₂) + s₁ s₂ ≤ 3 D²` and `w(s₁ + s₂ + s₃) + s₁ s₂ ≤ 4 D²` in dimension four): with
`Γ_c = A₁ k^{s_k} A₂ R_c` and `Γ_{c'} = A₁ k^{s_k + w} A₂ R_{c'}` (rs67 (4.2)), the block `k^w`
moves left through `A₂ R_c` (`WordHomotopy.commuteReplicate`), and after the common stem the two
planar words are sorted (`exists_wordHomotopy_planarSort`). Every face has its four corners `y`
in `[a, c']`, with `y_ν = c_ν` above `k`, and `y_{μ₁} = a_{μ₁}` (the ribbons over `A₂`) or
`y_ν = c_ν` strictly between `μ₂` and `k` (the ribbons over `R_c` and the planar caps). -/
theorem exists_wordHomotopy_cornerLoop_upper [Nontrivial ι] {a b : ι → ℤ} {lo hi : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {μ₁ μ₂ : ι} (h₁₂ : μ₁ < μ₂) (hμ₂ : ∀ ν, ν ≠ μ₁ → μ₂ ≤ ν) {k : ι} (hk : μ₂ < k)
    {c c' : ι → ℤ}
    (hc : c ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) (hcY : holeCellCorner lo hi a c = c)
    (hc' : c' ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) (hc'Y : holeCellCorner lo hi a c' = c')
    (hcc' : ∀ ν, ν ≠ k → c' ν = c ν) (hle : c k ≤ c' k) :
    ∃ H : WordHomotopy (rootWord a (corridorParent a b lo hi) c ++
        List.replicate (c' k - c k).toNat (k, true) ++
          FreeGroup.invRev (rootWord a (corridorParent a b lo hi) c')) [],
      H.area ≤ (c' k - c k).toNat * ((c μ₁ - a μ₁).toNat + (c μ₂ - a μ₂).toNat +
          ∑ ν ∈ Finset.univ.filter (fun ν ↦ μ₂ < ν ∧ ν < k), (c ν - a ν).toNat) +
        (c μ₁ - a μ₁).toNat * (c μ₂ - a μ₂).toNat ∧
      ∀ f ∈ H.faces (Pi.single · 1) a,
        f.1.site ∈ {y | y ∈ Set.Icc a c' ∧ (∀ ν, k < ν → y ν = c ν) ∧
          (y μ₁ = a μ₁ ∨ ∀ ν, μ₂ < ν → ν < k → y ν = c ν)} ∧
        f.1.site + Pi.single f.1.dir1 1 ∈ {y | y ∈ Set.Icc a c' ∧ (∀ ν, k < ν → y ν = c ν) ∧
          (y μ₁ = a μ₁ ∨ ∀ ν, μ₂ < ν → ν < k → y ν = c ν)} ∧
        f.1.site + Pi.single f.1.dir2 1 ∈ {y | y ∈ Set.Icc a c' ∧ (∀ ν, k < ν → y ν = c ν) ∧
          (y μ₁ = a μ₁ ∨ ∀ ν, μ₂ < ν → ν < k → y ν = c ν)} ∧
        f.1.site + Pi.single f.1.dir1 1 + Pi.single f.1.dir2 1 ∈
          {y | y ∈ Set.Icc a c' ∧ (∀ ν, k < ν → y ν = c ν) ∧
            (y μ₁ = a μ₁ ∨ ∀ ν, μ₂ < ν → ν < k → y ν = c ν)} := by
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Pairwise (· > ·) ∧ ∀ ν, ν ∈ o ↔ μ₂ < ν :=
    ⟨(Finset.univ.filter (μ₂ < ·)).sort (· ≥ ·),
      ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
        fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2),
      fun ν ↦ by simp [Finset.mem_sort]⟩
  obtain ⟨R, hR, hR₁, hR₂, hΓ⟩ :=
    exists_rootWord_corridorParent_corner hne hP hsep h₁₂ hμ₂ ho ho' hc hcY
  obtain ⟨R', hR', hR'₁, hR'₂, hΓ'⟩ :=
    exists_rootWord_corridorParent_corner hne hP hsep h₁₂ hμ₂ ho ho' hc' hc'Y
  have hac : 0 ≤ c - a := sub_nonneg.2 hc.1.1
  have hac' : 0 ≤ c' - a := sub_nonneg.2 hc'.1.1
  obtain ⟨o₁, o₂, hoo⟩ := List.append_of_mem ((ho' k).2 hk)
  have hpw := ho
  rw [hoo, List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨hpw₁, ⟨hpw₂, hpw₃⟩, hpw₄⟩ := hpw
  have ho₁ : ∀ ν, ν ∈ o₁ ↔ k < ν := fun ν ↦ ⟨fun h ↦ hpw₄ ν h k List.mem_cons_self, fun h ↦ by
    have hm := (ho' ν).2 (hk.trans h)
    rw [hoo] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd h (lt_irrefl _)
      · exact absurd (hpw₂ ν hm) (not_lt.2 h.le)⟩
  have ho₂ : ∀ ν, ν ∈ o₂ ↔ μ₂ < ν ∧ ν < k := fun ν ↦ ⟨fun h ↦ ⟨(ho' ν).1 (by
      rw [hoo]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h)), hpw₂ ν h⟩,
    fun ⟨h, h'⟩ ↦ by
      have hm := (ho' ν).2 h
      rw [hoo] at hm
      rcases List.mem_append.1 hm with hm | hm
      · exact absurd ((ho₁ ν).1 hm) (not_lt.2 h'.le)
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact absurd h' (lt_irrefl _)
        · exact hm⟩
  have hnd₁ : o₁.Nodup := hpw₁.imp fun h ↦ h.ne'
  have hnd₂ : o₂.Nodup := hpw₃.imp fun h ↦ h.ne'
  have hcons : ∀ n : ι → ℤ, axialWord (o₁ ++ k :: o₂) n = axialWord o₁ n ++
      (List.replicate (n k).natAbs (k, decide (0 ≤ n k)) ++ axialWord o₂ n) := fun n ↦ by
    rw [axialWord_append]
    simp [axialWord]
  have hA₁ : axialWord o₁ (c' - a) = axialWord o₁ (c - a) := axialWord_congr fun ν hν ↦ by
    simp only [Pi.sub_apply, hcc' ν ((ho₁ ν).1 hν).ne']
  have hA₂ : axialWord o₂ (c' - a) = axialWord o₂ (c - a) := axialWord_congr fun ν hν ↦ by
    simp only [Pi.sub_apply, hcc' ν ((ho₂ ν).1 hν).2.ne]
  have hd : decide (0 ≤ (c - a) k) = true := decide_eq_true (hac k)
  have hd' : decide (0 ≤ (c' - a) k) = true := decide_eq_true (hac' k)
  have hak : a k ≤ c k := hc.1.1 k
  have hs : ((c - a) k).natAbs = (c k - a k).toNat := by simp only [Pi.sub_apply]; omega
  have hs' : ((c' - a) k).natAbs = (c k - a k).toNat + (c' k - c k).toNat := by
    simp only [Pi.sub_apply]; omega
  have hA₁p : ∀ s ∈ axialWord o₁ (c - a), s.2 = true ∧ k < s.1 := fun s hs ↦
    ⟨(mem_axialWord_of_nonneg hac hs).2, (ho₁ _).1 (mem_axialWord_of_nonneg hac hs).1⟩
  have hA₂p : ∀ s ∈ axialWord o₂ (c - a), s.2 = true ∧ μ₂ < s.1 ∧ s.1 < k := fun s hs ↦
    ⟨(mem_axialWord_of_nonneg hac hs).2, (ho₂ _).1 (mem_axialWord_of_nonneg hac hs).1⟩
  have cA₁ := count_axialWord_of_nonneg hnd₁ hac
  have cA₂ := count_axialWord_of_nonneg hnd₂ hac
  have lA₂ := length_axialWord_eq_sum_filter hnd₂ ho₂ hac
  simp only [Pi.sub_apply] at lA₂
  rw [hΓ, hΓ', hoo, hcons, hcons, hA₁, hA₂, hd, hd', hs, hs']
  generalize axialWord o₁ (c - a) = A₁ at hA₁p cA₁ ⊢
  generalize axialWord o₂ (c - a) = A₂ at hA₂p cA₂ lA₂ ⊢
  simp only [Pi.sub_apply, ho₁, ho₂] at cA₁ cA₂
  have hR₀ : ∀ ν, ν ≠ μ₁ → ν ≠ μ₂ → R.count (ν, true) = 0 := fun ν h₁ h₂ ↦
    List.count_eq_zero.2 fun h ↦ (hR _ h).elim (fun h' ↦ h₁ (congrArg Prod.fst h'))
      fun h' ↦ h₂ (congrArg Prod.fst h')
  have hRp : ∀ s ∈ R, s.2 = true := fun s hs ↦ by rcases hR s hs with rfl | rfl <;> rfl
  have hA₂R : ∀ s ∈ A₂ ++ R, s.1 ≠ (k, true).1 := fun s hs ↦ by
    rcases List.mem_append.1 hs with hs | hs
    · exact (hA₂p s hs).2.2.ne
    · rcases hR s hs with rfl | rfl
      · exact (h₁₂.trans hk).ne
      · exact hk.ne
  have cK : ∀ (j : ℕ) ν, (List.replicate j (k, true)).count (ν, true) = if ν = k then j else 0 :=
    fun j ν ↦ by
      rw [List.count_replicate]
      by_cases h : ν = k
      · subst h; simp
      · simp [Ne.symm h, h]
  have hcls : ∀ ν, ν = μ₁ ∨ ν = μ₂ ∨ (μ₂ < ν ∧ ν < k) ∨ ν = k ∨ k < ν := fun ν ↦ by
    by_cases h₁ : ν = μ₁
    · exact Or.inl h₁
    by_cases h₂ : ν = μ₂
    · exact Or.inr (Or.inl h₂)
    have h₃ : μ₂ < ν := lt_of_le_of_ne (hμ₂ ν h₁) (Ne.symm h₂)
    rcases lt_trichotomy ν k with h | h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h₃, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have h1 : ∀ ν, a ν ≤ c ν := fun ν ↦ hc.1.1 ν
  have hq : ∀ ν, ν < k → A₂.count (ν, true) + R.count (ν, true) = (c ν - a ν).toNat :=
    fun ν hν ↦ by
      rw [cA₂]
      rcases hcls ν with rfl | rfl | ⟨h₂, -⟩ | rfl | h
      · rw [hR₁, ite_eq_right fun h ↦ (not_lt.2 h₁₂.le) h.1, zero_add]
      · rw [hR₂, ite_eq_right fun h ↦ lt_irrefl _ h.1, zero_add]
      · rw [ite_eq_left ⟨h₂, hν⟩, hR₀ ν (h₁₂.trans h₂).ne' h₂.ne', add_zero]
      · exact absurd hν (lt_irrefl _)
      · exact absurd hν (not_lt.2 h.le)
  have hq' : ∀ ν, k ≤ ν → A₂.count (ν, true) + R.count (ν, true) = 0 := fun ν hν ↦ by
    rw [cA₂, ite_eq_right fun h ↦ (not_lt.2 hν) h.2,
      hR₀ ν (h₁₂.trans (hk.trans_le hν)).ne' (hk.trans_le hν).ne']
  have hSW : c' k = a k + ((c k - a k).toNat : ℤ) + ((c' k - c k).toNat : ℤ) := by
    have := h1 k
    omega
  generalize (c' k - c k).toNat = W at hSW ⊢
  generalize hSdef : (c k - a k).toNat = S at hSW ⊢
  have hSk : c k = a k + (S : ℤ) := by rw [← hSdef]; have := h1 k; omega
  -- the coordinates of the band vertices and of the planar caps
  have hS₁ : ∀ j ≤ W, ∀ i ≤ (A₂ ++ R).length, pathEnd (Pi.single · 1) (pathEnd (Pi.single · 1) a
      (A₁ ++ List.replicate S (k, true) ++ List.replicate j (k, true))) ((A₂ ++ R).take i) ∈
        {y | y ∈ Set.Icc a c' ∧ (∀ ν, k < ν → y ν = c ν) ∧
          (y μ₁ = a μ₁ ∨ ∀ ν, μ₂ < ν → ν < k → y ν = c ν)} := by
    intro j hj i hi
    rw [← pathEnd_append]
    have hpos : ∀ s ∈ A₁ ++ List.replicate S (k, true) ++ List.replicate j (k, true) ++
        (A₂ ++ R).take i, s.2 = true := fun s hs ↦ by
      simp only [List.mem_append] at hs
      rcases hs with ((hs | hs) | hs) | hs
      · exact (hA₁p s hs).1
      · rw [List.eq_of_mem_replicate hs]
      · rw [List.eq_of_mem_replicate hs]
      · rcases List.mem_append.1 (List.mem_of_mem_take hs) with hs | hs
        · exact (hA₂p s hs).1
        · exact hRp s hs
    have hy := pathEnd_apply_of_forall_snd (y := a) hpos
    simp only [List.count_append, cK] at hy
    have hT : ∀ ν, ((A₂ ++ R).take i).count (ν, true) ≤ A₂.count (ν, true) + R.count (ν, true) :=
      fun ν ↦ by rw [← List.count_append]; exact (List.take_sublist i _).count_le _
    generalize pathEnd (Pi.single · 1) a (A₁ ++ List.replicate S (k, true) ++
      List.replicate j (k, true) ++ (A₂ ++ R).take i) = y at hy ⊢
    change (y ∈ Set.Icc a c') ∧ (∀ ν, k < ν → y ν = c ν) ∧
      (y μ₁ = a μ₁ ∨ ∀ ν, μ₂ < ν → ν < k → y ν = c ν)
    refine ⟨⟨fun ν ↦ ?_, fun ν ↦ ?_⟩, fun ν hν ↦ ?_, ?_⟩
    · change a ν ≤ y ν
      rw [hy ν]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · change y ν ≤ c' ν
      have h := hy ν
      have hTν := hT ν
      rcases lt_trichotomy ν k with hν | rfl | hν
      · rw [cA₁, ite_eq_right (not_lt.2 hν.le), ite_eq_right hν.ne, ite_eq_right hν.ne] at h
        rw [hq ν hν] at hTν
        rw [hcc' ν hν.ne]
        have := h1 ν
        omega
      · rw [cA₁, ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left rfl] at h
        rw [hq' _ le_rfl] at hTν
        omega
      · rw [cA₁, ite_eq_left hν, ite_eq_right hν.ne', ite_eq_right hν.ne'] at h
        rw [hq' ν hν.le] at hTν
        rw [hcc' ν hν.ne']
        have := h1 ν
        omega
    · have h := hy ν
      have hTν := hT ν
      rw [cA₁, ite_eq_left hν, ite_eq_right hν.ne', ite_eq_right hν.ne'] at h
      rw [hq' ν hν.le] at hTν
      have := h1 ν
      omega
    · by_cases hiA : i ≤ A₂.length
      · left
        have h := hy μ₁
        have hTμ : ((A₂ ++ R).take i).count (μ₁, true) = 0 := by
          rw [List.take_append, Nat.sub_eq_zero_of_le hiA, List.take_zero, List.append_nil,
            List.count_eq_zero]
          intro hm
          exact lt_irrefl _ (h₁₂.trans (hA₂p _ (List.mem_of_mem_take hm)).2.1)
        rw [cA₁, ite_eq_right (not_lt.2 (h₁₂.trans hk).le), ite_eq_right (h₁₂.trans hk).ne,
          ite_eq_right (h₁₂.trans hk).ne, hTμ] at h
        omega
      · right
        intro ν hν₂ hνk
        have h := hy ν
        have hR0 : (R.take (i - A₂.length)).count (ν, true) = 0 := List.count_eq_zero.2 fun hm ↦ by
          have := hR₀ ν (h₁₂.trans hν₂).ne' hν₂.ne'
          exact absurd (List.count_pos_iff.2 (List.mem_of_mem_take hm)) (by omega)
        have hTν : ((A₂ ++ R).take i).count (ν, true) = (c ν - a ν).toNat := by
          rw [List.take_append, List.take_of_length_le (by omega), List.count_append, cA₂,
            ite_eq_left ⟨hν₂, hνk⟩, hR0, add_zero]
        rw [cA₁, ite_eq_right (not_lt.2 hνk.le), ite_eq_right hνk.ne, ite_eq_right hνk.ne,
          hTν] at h
        have := h1 ν
        omega
  have hS₂ : ∀ m ≤ (c μ₁ - a μ₁).toNat, ∀ n ≤ (c μ₂ - a μ₂).toNat,
      pathEnd (Pi.single · 1) a (A₁ ++ List.replicate (S + W) (k, true) ++ A₂) +
        m • Pi.single μ₁ (1 : ℤ) + n • Pi.single μ₂ 1 ∈
          {y | y ∈ Set.Icc a c' ∧ (∀ ν, k < ν → y ν = c ν) ∧
            (y μ₁ = a μ₁ ∨ ∀ ν, μ₂ < ν → ν < k → y ν = c ν)} := by
    intro m hm n hn
    have hpos : ∀ s ∈ A₁ ++ List.replicate (S + W) (k, true) ++ A₂, s.2 = true := fun s hs ↦ by
      simp only [List.mem_append] at hs
      rcases hs with (hs | hs) | hs
      · exact (hA₁p s hs).1
      · rw [List.eq_of_mem_replicate hs]
      · exact (hA₂p s hs).1
    have hy : ∀ ν, (pathEnd (Pi.single · 1) a (A₁ ++ List.replicate (S + W) (k, true) ++ A₂) +
        m • Pi.single μ₁ (1 : ℤ) + n • Pi.single μ₂ 1 : ι → ℤ) ν = a ν +
          ((A₁.count (ν, true) + (if ν = k then S + W else 0) + A₂.count (ν, true) : ℕ) : ℤ) +
            (if ν = μ₁ then (m : ℤ) else 0) + if ν = μ₂ then (n : ℤ) else 0 := fun ν ↦ by
      rw [add_nsmul_single_add_nsmul_single_apply, pathEnd_apply_of_forall_snd hpos,
        List.count_append, List.count_append, cK]
    generalize pathEnd (Pi.single · 1) a (A₁ ++ List.replicate (S + W) (k, true) ++ A₂) +
      m • Pi.single μ₁ (1 : ℤ) + n • Pi.single μ₂ 1 = y at hy ⊢
    change (y ∈ Set.Icc a c') ∧ (∀ ν, k < ν → y ν = c ν) ∧
      (y μ₁ = a μ₁ ∨ ∀ ν, μ₂ < ν → ν < k → y ν = c ν)
    have hμ₁k : μ₁ < k := h₁₂.trans hk
    refine ⟨⟨fun ν ↦ ?_, fun ν ↦ ?_⟩, fun ν hν ↦ ?_, Or.inr fun ν hν₂ hνk ↦ ?_⟩
    · change a ν ≤ y ν
      rw [hy ν, add_assoc, add_assoc]
      refine le_add_of_nonneg_right (add_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ ?_)) <;>
        split_ifs <;> positivity
    · change y ν ≤ c' ν
      have h := hy ν
      rw [cA₁, cA₂] at h
      rcases hcls ν with rfl | rfl | ⟨hν₂, hνk⟩ | rfl | hν
      · rw [ite_eq_right (not_lt.2 hμ₁k.le), ite_eq_right hμ₁k.ne,
          ite_eq_right fun h ↦ (not_lt.2 h₁₂.le) h.1, ite_eq_left rfl, ite_eq_right h₁₂.ne] at h
        rw [hcc' _ hμ₁k.ne]
        have := h1 ν
        omega
      · rw [ite_eq_right (not_lt.2 hk.le), ite_eq_right hk.ne,
          ite_eq_right fun h ↦ lt_irrefl _ h.1, ite_eq_right h₁₂.ne', ite_eq_left rfl] at h
        rw [hcc' _ hk.ne]
        have := h1 ν
        omega
      · rw [ite_eq_right (not_lt.2 hνk.le), ite_eq_right hνk.ne, ite_eq_left ⟨hν₂, hνk⟩,
          ite_eq_right (h₁₂.trans hν₂).ne', ite_eq_right hν₂.ne'] at h
        rw [hcc' _ hνk.ne]
        have := h1 ν
        omega
      · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_right fun h ↦ lt_irrefl _ h.2,
          ite_eq_right hμ₁k.ne', ite_eq_right hk.ne'] at h
        omega
      · rw [ite_eq_left hν, ite_eq_right hν.ne', ite_eq_right fun h ↦ (not_lt.2 hν.le) h.2,
          ite_eq_right (hμ₁k.trans hν).ne', ite_eq_right (hk.trans hν).ne'] at h
        rw [hcc' _ hν.ne']
        have := h1 ν
        omega
    · have h := hy ν
      rw [cA₁, cA₂, ite_eq_left hν, ite_eq_right hν.ne', ite_eq_right fun h ↦ (not_lt.2 hν.le) h.2,
        ite_eq_right (hμ₁k.trans hν).ne', ite_eq_right (hk.trans hν).ne'] at h
      have := h1 ν
      omega
    · have h := hy ν
      rw [cA₁, cA₂, ite_eq_right (not_lt.2 hνk.le), ite_eq_right hνk.ne, ite_eq_left ⟨hν₂, hνk⟩,
        ite_eq_right (h₁₂.trans hν₂).ne', ite_eq_right hν₂.ne'] at h
      have := h1 ν
      omega
  have hR'₁' : R'.count (μ₁, true) = (c μ₁ - a μ₁).toNat := by
    rw [hR'₁, hcc' μ₁ (h₁₂.trans hk).ne]
  have hR'₂' : R'.count (μ₂, true) = (c μ₂ - a μ₂).toNat := by rw [hR'₂, hcc' μ₂ hk.ne]
  obtain ⟨H₂, hH₂A, hH₂F⟩ := exists_wordHomotopy_conj (Pi.single · 1) a
    (A₁ ++ List.replicate (S + W) (k, true) ++ A₂) (R ++ FreeGroup.invRev R') _
    (exists_wordHomotopy_planarSort (Pi.single · 1) h₁₂.ne hR' hS₂ hR hR₁ hR₂ hR'₁' hR'₂')
  have hW₀ : A₁ ++ List.replicate S (k, true) ++ (A₂ ++ R) ++ List.replicate W (k, true) ++
      FreeGroup.invRev (A₁ ++ (List.replicate (S + W) (k, true) ++ A₂) ++ R') =
    A₁ ++ (List.replicate S (k, true) ++ A₂) ++ R ++ List.replicate W (k, true) ++
      FreeGroup.invRev (A₁ ++ (List.replicate (S + W) (k, true) ++ A₂) ++ R') := by
    simp only [List.append_assoc]
  have hW₁ : A₁ ++ List.replicate S (k, true) ++ List.replicate W (k, true) ++ (A₂ ++ R) ++
      FreeGroup.invRev (A₁ ++ (List.replicate (S + W) (k, true) ++ A₂) ++ R') =
    A₁ ++ List.replicate (S + W) (k, true) ++ A₂ ++ (R ++ FreeGroup.invRev R') ++
      FreeGroup.invRev (A₁ ++ List.replicate (S + W) (k, true) ++ A₂) := by
    simp only [List.append_assoc, FreeGroup.invRev_append, List.replicate_add]
  refine ⟨((WordHomotopy.commuteReplicate (k, true) (A₂ ++ R)
      (FreeGroup.invRev (A₁ ++ (List.replicate (S + W) (k, true) ++ A₂) ++ R')) hA₂R W
      (A₁ ++ List.replicate S (k, true))).copy hW₀ hW₁).trans H₂, ?_, fun f hf ↦ ?_⟩
  · rw [WordHomotopy.area_trans, WordHomotopy.area_copy, WordHomotopy.area_commuteReplicate,
      List.length_append, lA₂, length_eq_count_add_count h₁₂.ne hR, hR₁, hR₂]
    linarith
  · rw [WordHomotopy.faces_trans, WordHomotopy.faces_copy, List.mem_append] at hf
    rcases hf with hf | hf
    · exact corners_mem_of_mem_faces_commuteReplicate _ a (k, true) (A₂ ++ R) _ hA₂R W _ hS₁ hf
    · exact hH₂F f hf

end CornerFill

end LatticeGauge
