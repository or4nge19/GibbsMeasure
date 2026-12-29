/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockLoopAxis
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone

/-!
# The seams of the retained bonds of a domain sequence

For a domain sequence (T. Bałaban, CMP 99 (1985), 75, (1.3)–(1.4)) and a retained bond `c` of
level `i < K`, of layer `j = K - i`:

* `seamLink_notMem_retainedBonds_succ`: the seam of `c` (`seamLink`) is not a retained bond of
  level `i + 1`: an end point of `c` lies in `Λ_j`, so the end point of the seam in its block lies
  inside `Ω_j` (`mem_levelInnerSites_succ_of_torusBlockIndex_mem`);
* `mem_of_towerIndex_eq_of_mem_blockAverageReadLinks`: for separation `ϱ ≥ 2 d L`, every finest
  site under a link read by the average on `c` lies in `Ω_{j-1}`
  (`towerCorner_mem_of_eq_torusBlockIndex_add`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **A block of level `i + 1` next to a block over `Ω_{K-i}` lies in `Ω_{K-i-1}`**: on a domain
sequence of separation `ϱ ≥ 2 d L`, if the block of level `i` of `t` is within one step per
direction of a site of level `i` over `Ω_{K-i}`, then the fine corner of `t` (at distance at most
`2 d L^{K-i}`, `dist_towerCorner_le`) lies in `Ω_{K-i-1}`. -/
theorem towerCorner_mem_of_eq_torusBlockIndex_add (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) {i : ℕ} (hi1 : i + 1 ≤ K)
    {a : ι → ZMod (towerSize L N i)} (ha : a ∈ (Ω (K - i)).image (towerIndex L N K i))
    {t : ι → ZMod (towerSize L N (i + 1))} {δ : ι → ℤ} (hδ : ∀ ν, |δ ν| ≤ 1)
    (hat : a = torusBlockIndex L (towerSize L N i) t + fun ν ↦ (δ ν : ZMod (towerSize L N i))) :
    towerCorner L N K (i + 1) t ∈ Ω (K - i - 1) := by
  have hL := NeZero.pos L
  have hiK : i ≤ K := by omega
  by_contra hyΩ
  obtain ⟨x0, hx0, hx0c⟩ := Finset.mem_image.1 ha
  have hx' : towerCorner L N K i a ∈ Ω (K - i - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ K - i)]
    refine hΩ.mem_of_blockCorner_eq hL (Nat.sub_le _ _) ?_ hx0
    rw [← towerIndex_eq_iff hiK, hx0c, towerIndex_towerCorner hiK]
  have hsep := hΩ.separated (K - i - 1) (by omega) _ hyΩ _ hx'
  have hdist := dist_towerCorner_le hi1 hδ hat
  have hpow : (L : ℝ) ^ (K - i) = L * (L : ℝ) ^ (K - i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K - i)]
  have hcast : ((𝕋 (towerSize L N K)).dist (towerCorner L N K (i + 1) t)
      (towerCorner L N K i a) : ℝ) ≤ Fintype.card ι * (2 * (L : ℝ) ^ (K - i)) := by
    exact_mod_cast hdist
  have hLp : (0 : ℝ) ≤ (L : ℝ) ^ (K - i - 1) := by positivity
  nlinarith

/-- **A site of level `i + 1` in a block of `Λ_{K-i}` lies inside `Ω_{K-i}`**: it is a site of
`levelInnerSites` at level `i + 1`. -/
theorem mem_levelInnerSites_succ_of_torusBlockIndex_mem (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : ℕ} (hi1 : i + 1 ≤ K) {w : ι → ZMod (towerSize L N (i + 1))}
    (hw : torusBlockIndex L (towerSize L N i) w ∈ levelSites L N K Ω i) :
    w ∈ levelInnerSites L N K Ω (i + 1) := by
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hi1 w
  have hbt : torusBlockIndex L (towerSize L N i) (towerIndex L N K (i + 1) x) =
      towerIndex L N K i x := by
    rw [← LargeField.towerIndex_towerIndex (by omega : i ≤ i + 1) hi1,
      towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]
  rw [hbt, mem_levelSites_towerIndex_iff hΩ (by omega)] at hw
  rw [mem_levelInnerSites_towerIndex_iff hΩ hi1]
  exact ⟨hw.1, by omega⟩

omit [NeZero L] [NeZero N] in
/-- **`Λ_{K-i}` lies over `Ω_{K-i}`**: a site of `levelSites` at level `i` is the site of level `i`
of a finest site of `Ω_{K-i}`. -/
theorem mem_image_of_mem_levelSites (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ}
    {z : ι → ZMod (towerSize L N i)} (hz : z ∈ levelSites L N K Ω i) :
    z ∈ (Ω (K - i)).image (towerIndex L N K i) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨hx0, hxl⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_image_of_mem _ ((hΩ.mem_iff_le_layer (Nat.sub_le K i) hx0).2 hxl.ge)

/-- **The read cone of a retained bond lies in the previous domain**: on a domain sequence of
separation `ϱ ≥ 2 d L`, for a retained bond `c` of level `i < K` (of layer `j = K - i`), every
finest site in the block of an end point of a link read by the average on `c` lies in
`Ω_{j-1}`. -/
theorem mem_of_towerIndex_eq_of_mem_blockAverageReadLinks (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) {i : Fin (K + 1)} (hi1 : (i : ℕ) + 1 ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hc : c ∈ retainedBonds L N K Ω i)
    {l : LatticeLink (ι → ZMod (towerSize L N ((i : ℕ) + 1))) ι}
    (hl : l ∈ blockAverageReadLinks L (towerSize L N i) c) {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K ((i : ℕ) + 1) x = l.site ∨
      towerIndex L N K ((i : ℕ) + 1) x = l.site + Pi.single l.dir 1) :
    x ∈ Ω (K - i - 1) := by
  have hL := NeZero.pos L
  have hB : torusBlockIndex L (towerSize L N i) (towerIndex L N K ((i : ℕ) + 1) x) = c.site ∨
      torusBlockIndex L (towerSize L N i) (towerIndex L N K ((i : ℕ) + 1) x) =
        c.site + Pi.single c.dir 1 := by
    have h := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
    rcases hx with hx | hx <;> rw [hx]
    exacts [h.1, h.2]
  obtain ⟨a, ha, haΩ⟩ : ∃ a, (a = c.site ∨ a = c.site + Pi.single c.dir 1) ∧
      a ∈ (Ω (K - i)).image (towerIndex L N K i) := by
    rcases (mem_retainedBonds.1 hc).1 with h | h
    · exact ⟨c.site, Or.inl rfl, mem_image_of_mem_levelSites hΩ h⟩
    · exact ⟨c.site + Pi.single c.dir 1, Or.inr rfl, mem_image_of_mem_levelSites hΩ h⟩
  obtain ⟨δ, hδ, hδa⟩ : ∃ δ : ι → ℤ, (∀ ν, |δ ν| ≤ 1) ∧
      a = torusBlockIndex L (towerSize L N i) (towerIndex L N K ((i : ℕ) + 1) x) +
        fun ν ↦ (δ ν : ZMod (towerSize L N i)) := by
    rcases ha with rfl | rfl <;> rcases hB with hB | hB
    · exact ⟨0, fun ν ↦ by simp, by rw [hB]; funext ν; simp⟩
    · refine ⟨Pi.single c.dir (-1), fun ν ↦ ?_, ?_⟩
      · by_cases hν : ν = c.dir <;> simp [hν]
      · rw [hB]
        funext ν
        by_cases hν : ν = c.dir <;> simp [Pi.single_apply, hν]
    · refine ⟨Pi.single c.dir 1, fun ν ↦ ?_, ?_⟩
      · by_cases hν : ν = c.dir <;> simp [hν]
      · rw [hB]
        funext ν
        by_cases hν : ν = c.dir <;> simp [Pi.single_apply, hν]
    · exact ⟨0, fun ν ↦ by simp, by rw [hB]; funext ν; simp⟩
  have hcorner := towerCorner_mem_of_eq_torusBlockIndex_add hΩ hϱ hi1 haΩ hδ hδa
  have e : K - (i : ℕ) - 1 = K - ((i : ℕ) + 1) := by omega
  rw [e] at hcorner ⊢
  refine hΩ.mem_of_blockCorner_eq hL (Nat.sub_le _ _) ?_ hcorner
  rw [← towerIndex_eq_iff hi1, towerIndex_towerCorner hi1]

/-- **The seam of a retained bond is not retained one level finer**: an end point of the bond lies
in `Λ_{K-i}`, so the end point of its seam in that block lies inside `Ω_{K-i}`. -/
theorem seamLink_notMem_retainedBonds_succ (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : Fin (K + 1)} (hi1 : (i : ℕ) + 1 ≤ K) {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ retainedBonds L N K Ω i) :
    seamLink L (towerSize L N i) c ∉ retainedBonds L N K Ω ⟨(i : ℕ) + 1, by omega⟩ := by
  intro h
  have h' := (mem_retainedBonds.1 h).2
  rcases (mem_retainedBonds.1 hc).1 with hs | ht
  · have hw : torusBlockIndex L (towerSize L N i) (seamLink L (towerSize L N i) c).site ∈
        levelSites L N K Ω i := by
      rw [torusBlockIndex_seamLink_site]
      exact hs
    exact h'.1 (mem_levelInnerSites_succ_of_torusBlockIndex_mem hΩ hi1 hw)
  · have hw : torusBlockIndex L (towerSize L N i)
        ((seamLink L (towerSize L N i) c).site + Pi.single c.dir 1) ∈ levelSites L N K Ω i := by
      rw [torusBlockIndex_seamLink_target]
      exact ht
    exact h'.2 (mem_levelInnerSites_succ_of_torusBlockIndex_mem hΩ hi1 hw)

/-- **A site of a finer level in a block of `Λ_{K-i}` lies inside `Ω_{K-j+1}`**: for `i < j ≤ K`,
a site of level `j` whose site of level `i` is in `levelSites` is in `levelInnerSites` at level
`j`. -/
theorem mem_levelInnerSites_of_towerIndex_mem (hΩ : IsDomainSequence L N K M ϱ Ω) {i j : ℕ}
    (hij : i < j) (hjK : j ≤ K) {w : ι → ZMod (towerSize L N j)}
    (hw : towerIndex L N j i w ∈ levelSites L N K Ω i) :
    w ∈ levelInnerSites L N K Ω j := by
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hjK w
  rw [LargeField.towerIndex_towerIndex hij.le hjK, mem_levelSites_towerIndex_iff hΩ (by omega)]
    at hw
  rw [mem_levelInnerSites_towerIndex_iff hΩ hjK]
  exact ⟨hw.1, by omega⟩

/-- **A finer link over a retained bond is not retained**: for a retained bond `b` of level `i`
and `i < j`, a link of level `j` whose end points lie, on level `i`, at the end points of `b` (as
the seams of `b` at every finer level) is not retained: one end point of `b` lies in
`Λ_{K-i}`, so the end point of the link over it lies inside `Ω_{K-j+1}`. -/
theorem notMem_retainedBonds_of_towerIndex_eq (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i j : Fin (K + 1)} (hij : (i : ℕ) < j) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K Ω i) {l : LatticeLink (ι → ZMod (towerSize L N j)) ι}
    (h₁ : towerIndex L N j i l.site = b.site)
    (h₂ : towerIndex L N j i (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) :
    l ∉ retainedBonds L N K Ω j := by
  intro hl
  have h' := (mem_retainedBonds.1 hl).2
  rcases (mem_retainedBonds.1 hb).1 with hs | ht
  · refine h'.1 (mem_levelInnerSites_of_towerIndex_mem hΩ hij (Nat.le_of_lt_succ j.2) ?_)
    rw [h₁]
    exact hs
  · refine h'.2 (mem_levelInnerSites_of_towerIndex_mem hΩ hij (Nat.le_of_lt_succ j.2) ?_)
    change towerIndex L N j i (l.site + Pi.single l.dir 1) ∈ levelSites L N K Ω i
    rw [h₂]
    exact ht

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.towerCorner_mem_of_eq_torusBlockIndex_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerCorner_mem_of_eq_torusBlockIndex_add

/-- info:
'LatticeGauge.mem_levelInnerSites_succ_of_torusBlockIndex_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_levelInnerSites_succ_of_torusBlockIndex_mem

/-- info:
'LatticeGauge.mem_image_of_mem_levelSites'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_image_of_mem_levelSites

/-- info:
'LatticeGauge.mem_of_towerIndex_eq_of_mem_blockAverageReadLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_of_towerIndex_eq_of_mem_blockAverageReadLinks

/-- info:
'LatticeGauge.seamLink_notMem_retainedBonds_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.seamLink_notMem_retainedBonds_succ

/-- info:
'LatticeGauge.mem_levelInnerSites_of_towerIndex_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_levelInnerSites_of_towerIndex_mem

/-- info:
'LatticeGauge.notMem_retainedBonds_of_towerIndex_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.notMem_retainedBonds_of_towerIndex_eq
