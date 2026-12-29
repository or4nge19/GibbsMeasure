/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationTower

/-!
# The chain sites of a domain sequence and the bonds across their boundary

The sites of level `i` whose blocks lie in `Ω_{K-i}` (`domainCoarseSites`, the chain domain of
the step creating level `i`; T. Bałaban, CMP 99 (1985), 75, (1.3)–(1.4)) and the retained bonds
(`retainedBonds`, CMP 99 (1985), (1.12)–(1.13)) at the boundary of the chain domain.

* `mem_retainedBonds_of_mem_domainCoarseSites_of_notMem`: a coarse link leaving the chain
  domain is retained (separation `ϱ ≥ d + 1`).
* `mem_retainedBonds_of_torusBlockIndex_eq_of_notMem`: the links inside the outer block of a
  bond crossing the boundary of the chain domain are retained (separation `ϱ ≥ (d + 1) L`).
* `mem_retainedBonds_of_mem_domainCoarseSites_of_notMem_levelInnerSites`: a link meeting the
  chain domain with no end point inside the next domain is retained.
-/

@[expose] public section

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **A chain site is a site of `Λ_{K-i}` or a site inside `Ω_{K-i+1}`**, for a domain
sequence. -/
theorem mem_levelSites_or_mem_levelInnerSites_of_mem_domainCoarseSites {L N K M : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hi : i ≤ K) {s : ι → ZMod (towerSize L N i)}
    (hs : s ∈ domainCoarseSites Ω i) :
    s ∈ levelSites L N K Ω i ∨ s ∈ levelInnerSites L N K Ω i := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
  by_cases h : 0 < i ∧ x ∈ Ω (K - i + 1)
  · exact Or.inr ((hΩ.towerIndex_mem_levelInnerSites_iff hi x).2 h)
  · exact Or.inl ((hΩ.towerIndex_mem_levelSites_iff hi x).2 ⟨hx, fun hi0 hx' ↦ h ⟨hi0, hx'⟩⟩)

/-- **A site inside `Ω_{K-i+1}` is a chain site**, for a domain sequence. -/
theorem mem_domainCoarseSites_of_mem_levelInnerSites {L N K M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : ℕ} (hi : i ≤ K) {s : ι → ZMod (towerSize L N i)}
    (hs : s ∈ levelInnerSites L N K Ω i) : s ∈ domainCoarseSites Ω i := by
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hi s
  obtain ⟨hi0, hx⟩ := (hΩ.towerIndex_mem_levelInnerSites_iff hi x).1 hs
  exact Finset.mem_image.2 ⟨x, hΩ.antitone_le (by omega) (by omega) hx, rfl⟩

/-- **A neighbour of a site inside `Ω_{K-i+1}` is a chain site** (CMP 99 (1985), (1.4), for
separation `ϱ ≥ d + 1`). -/
theorem mem_domainCoarseSites_of_torusDist_le_one_of_mem_levelInnerSites {L N K M : ℕ}
    [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (Fintype.card ι : ℝ) + 1 ≤ ϱ) {i : ℕ} (hi : i ≤ K)
    {s t : ι → ZMod (towerSize L N i)} (hs : s ∈ levelInnerSites L N K Ω i)
    (hst : torusDist t s ≤ 1) : t ∈ domainCoarseSites Ω i := by
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hi s
  obtain ⟨y, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hi t
  obtain ⟨hi0, hx⟩ := (hΩ.towerIndex_mem_levelInnerSites_iff hi x).1 hs
  have hP : (0 : ℝ) ≤ (L : ℝ) ^ (K - i) := by positivity
  have hy := hΩ.mem_of_torusDist_towerIndex_le (i := i) (j := K - i) hi (by omega) hx hst
    (by nlinarith only [hϱ, hP])
  exact Finset.mem_image.2 ⟨y, hy, rfl⟩

/-- **A link leaving the chain domain is retained** (CMP 99 (1985), (1.12)–(1.13), for
separation `ϱ ≥ d + 1`): a link of level `i` with exactly one end point in a block of `Ω_{K-i}`
has no end point inside `Ω_{K-i+1}`, and its inner end point is a site of `Λ_{K-i}`. -/
theorem mem_retainedBonds_of_mem_domainCoarseSites_of_notMem {L N K M : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (Fintype.card ι : ℝ) + 1 ≤ ϱ) {i : ℕ} (hi : i ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : (c.site ∈ domainCoarseSites Ω i ∧ c.target (Pi.single · 1) ∉ domainCoarseSites Ω i) ∨
      (c.site ∉ domainCoarseSites Ω i ∧ c.target (Pi.single · 1) ∈ domainCoarseSites Ω i)) :
    c ∈ retainedBonds L N K Ω ⟨i, by omega⟩ := by
  have h₁ : torusDist (c.target (Pi.single · 1)) c.site ≤ 1 := by
    rw [torusDist_comm]
    exact torusDist_add_single_le c.site c.dir
  have h₂ : torusDist c.site (c.target (Pi.single · 1)) ≤ 1 :=
    torusDist_add_single_le c.site c.dir
  have hsL : c.site ∉ levelInnerSites L N K Ω i := fun h ↦ by
    rcases hc with ⟨-, ht⟩ | ⟨hs, -⟩
    · exact ht (mem_domainCoarseSites_of_torusDist_le_one_of_mem_levelInnerSites hΩ hϱ hi h h₁)
    · exact hs (mem_domainCoarseSites_of_mem_levelInnerSites hΩ hi h)
  have htL : c.target (Pi.single · 1) ∉ levelInnerSites L N K Ω i := fun h ↦ by
    rcases hc with ⟨-, ht⟩ | ⟨hs, -⟩
    · exact ht (mem_domainCoarseSites_of_mem_levelInnerSites hΩ hi h)
    · exact hs (mem_domainCoarseSites_of_torusDist_le_one_of_mem_levelInnerSites hΩ hϱ hi h h₂)
  refine mem_retainedBonds.2 ⟨?_, hsL, htL⟩
  rcases hc with ⟨hs, -⟩ | ⟨-, ht⟩
  · exact Or.inl
      ((mem_levelSites_or_mem_levelInnerSites_of_mem_domainCoarseSites hΩ hi hs).resolve_right hsL)
  · exact Or.inr
      ((mem_levelSites_or_mem_levelInnerSites_of_mem_domainCoarseSites hΩ hi ht).resolve_right htL)

/-- **A fine site over a neighbour of a chain site lies in the previous domain** (CMP 99 (1985),
(1.4), for separation `ϱ ≥ (d + 1) L`). -/
theorem mem_pred_of_torusDist_towerIndex_le_one {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) {i : ℕ} (hi : i < K)
    {z : ι → ZMod (towerSize L N i)} (hz : z ∈ domainCoarseSites Ω i)
    {y : ι → ZMod (towerSize L N K)} (hy : torusDist (towerIndex L N K i y) z ≤ 1) :
    y ∈ Ω (K - (i + 1)) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  have hP : (0 : ℝ) ≤ (L : ℝ) ^ (K - (i + 1)) := by positivity
  have hx' : x ∈ Ω (K - (i + 1) + 1) := by rwa [show K - (i + 1) + 1 = K - i by omega]
  refine hΩ.mem_of_torusDist_towerIndex_le (i := i) (j := K - (i + 1)) hi.le (by omega) hx'
    (R := 1) hy ?_
  rw [show K - i = K - (i + 1) + 1 by omega, pow_succ]
  nlinarith only [hϱ, hP]

/-- **The block of a site inside `Ω_{K-i}` is a chain site of the level above.** -/
theorem torusBlockIndex_mem_domainCoarseSites_of_mem_levelInnerSites {L N K M : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hi : i < K)
    {s : ι → ZMod (towerSize L N (i + 1))} (hs : s ∈ levelInnerSites L N K Ω (i + 1)) :
    torusBlockIndex L (towerSize L N i) s ∈ domainCoarseSites Ω i := by
  obtain ⟨x, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) (show i + 1 ≤ K by omega) s
  obtain ⟨-, hx⟩ := (hΩ.towerIndex_mem_levelInnerSites_iff (show i + 1 ≤ K by omega) x).1 hs
  rw [torusBlockIndex_towerIndex_succ (show i + 1 ≤ K by omega) x]
  exact Finset.mem_image.2 ⟨x, by rwa [show K - (i + 1) + 1 = K - i by omega] at hx, rfl⟩

/-- **The links inside the outer block of a bond leaving the chain domain are retained**
(CMP 99 (1985), (1.4) and (1.12)–(1.13), for separation `ϱ ≥ (d + 1) L`): if a site `z'` of
level `i < K` next to a chain site is not a chain site, every link of level `i + 1` inside the
block of `z'` has its end points in `Λ_{K-i-1}` and none inside `Ω_{K-i}`. -/
theorem mem_retainedBonds_of_torusBlockIndex_eq_of_notMem {L N K M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) {i : ℕ} (hi : i < K)
    {z z' : ι → ZMod (towerSize L N i)} (hz : z ∈ domainCoarseSites Ω i)
    (hz' : z' ∉ domainCoarseSites Ω i) (hzz : torusDist z' z ≤ 1)
    {l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι}
    (hs : torusBlockIndex L (towerSize L N i) l.site = z')
    (ht : torusBlockIndex L (towerSize L N i) (l.target (Pi.single · 1)) = z') :
    l ∈ retainedBonds L N K Ω ⟨i + 1, by omega⟩ := by
  have key : ∀ w : ι → ZMod (towerSize L N (i + 1)), torusBlockIndex L (towerSize L N i) w = z' →
      w ∈ levelSites L N K Ω (i + 1) ∧ w ∉ levelInnerSites L N K Ω (i + 1) := by
    intro w hw
    refine ⟨?_, fun h ↦
      hz' (hw ▸ torusBlockIndex_mem_domainCoarseSites_of_mem_levelInnerSites hΩ hi h)⟩
    obtain ⟨y, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) (show i + 1 ≤ K by omega) w
    rw [torusBlockIndex_towerIndex_succ (show i + 1 ≤ K by omega) y] at hw
    refine (hΩ.towerIndex_mem_levelSites_iff (show i + 1 ≤ K by omega) y).2
      ⟨mem_pred_of_torusDist_towerIndex_le_one hΩ hϱ hi hz (by rw [hw]; exact hzz),
        fun _ hy ↦ hz' (hw ▸ Finset.mem_image.2 ⟨y, ?_, rfl⟩)⟩
    rwa [show K - (i + 1) + 1 = K - i by omega] at hy
  obtain ⟨hs₁, hs₂⟩ := key _ hs
  obtain ⟨-, ht₂⟩ := key _ ht
  exact mem_retainedBonds.2 ⟨Or.inl hs₁, hs₂, ht₂⟩

/-- **A site of level `i + 1` in a block next to a chain site lies over the previous domain**
(CMP 99 (1985), (1.4), for separation `ϱ ≥ (d + 1) L`). -/
theorem mem_image_pred_of_torusDist_torusBlockIndex_le_one {L N K M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) {i : ℕ} (hi : i < K)
    {z : ι → ZMod (towerSize L N i)} (hz : z ∈ domainCoarseSites Ω i)
    {w : ι → ZMod (towerSize L N (i + 1))}
    (hw : torusDist (torusBlockIndex L (towerSize L N i) w) z ≤ 1) :
    w ∈ (Ω (K - (i + 1))).image (towerIndex L N K (i + 1)) := by
  obtain ⟨y, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) (show i + 1 ≤ K by omega) w
  rw [torusBlockIndex_towerIndex_succ (show i + 1 ≤ K by omega) y] at hw
  exact Finset.mem_image.2 ⟨y, mem_pred_of_torusDist_towerIndex_le_one hΩ hϱ hi hz hw, rfl⟩

/-- **A site of level `i + 1` whose block lies over `Ω_J` lies over `Ω_J`**, when the blocks of
level `i` are no larger than the cubes of `Ω_J` (`K - i ≤ J`). -/
theorem mem_image_towerIndex_succ_of_torusBlockIndex_mem {L N K M : ℕ} [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i J : ℕ} (hi : i < K) (hJ : K - i ≤ J) (hJK : J ≤ K) {w : ι → ZMod (towerSize L N (i + 1))}
    (hw : torusBlockIndex L (towerSize L N i) w ∈ (Ω J).image (towerIndex L N K i)) :
    w ∈ (Ω J).image (towerIndex L N K (i + 1)) := by
  obtain ⟨y, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) (show i + 1 ≤ K by omega) w
  rw [torusBlockIndex_towerIndex_succ (show i + 1 ≤ K by omega) y] at hw
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hw
  exact Finset.mem_image.2 ⟨y, hΩ.mem_of_towerIndex_eq hi.le hJ hJK hxy hx, rfl⟩

omit [Fintype ι] in
/-- **The block of the end point of a link of level `i + 1`** is the block of its start or the
next block along the link. -/
theorem torusBlockIndex_target_eq_or {L N : ℕ} [NeZero L] [NeZero N] {i : ℕ}
    (c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι) :
    torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) =
        torusBlockIndex L (towerSize L N i) c.site ∨
      torusBlockIndex L (towerSize L N i) (c.target (Pi.single · 1)) =
        torusBlockIndex L (towerSize L N i) c.site + Pi.single c.dir 1 := by
  have h := torusBlockIndex_add_single (L := L) (M := towerSize L N i) c.site c.dir
  split_ifs at h
  · exact Or.inr h
  · exact Or.inl (h.trans (add_zero _))

/-- **A link meeting the chain domain with no end point inside `Ω_{K-i+1}` is retained**, for a
domain sequence. -/
theorem mem_retainedBonds_of_mem_domainCoarseSites_of_notMem_levelInnerSites {L N K M : ℕ}
    [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hi : i ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c.site ∈ domainCoarseSites Ω i ∨ c.target (Pi.single · 1) ∈ domainCoarseSites Ω i)
    (hs : c.site ∉ levelInnerSites L N K Ω i)
    (ht : c.target (Pi.single · 1) ∉ levelInnerSites L N K Ω i) :
    c ∈ retainedBonds L N K Ω ⟨i, by omega⟩ := by
  refine mem_retainedBonds.2 ⟨?_, hs, ht⟩
  rcases hc with h | h
  · exact Or.inl
      ((mem_levelSites_or_mem_levelInnerSites_of_mem_domainCoarseSites hΩ hi h).resolve_right hs)
  · exact Or.inr
      ((mem_levelSites_or_mem_levelInnerSites_of_mem_domainCoarseSites hΩ hi h).resolve_right ht)

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.mem_levelSites_or_mem_levelInnerSites_of_mem_domainCoarseSites'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_levelSites_or_mem_levelInnerSites_of_mem_domainCoarseSites

/-- info:
'LatticeGauge.LargeField.mem_domainCoarseSites_of_mem_levelInnerSites'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_domainCoarseSites_of_mem_levelInnerSites

/-- info:
'LatticeGauge.LargeField.mem_domainCoarseSites_of_torusDist_le_one_of_mem_levelInnerSites'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mem_domainCoarseSites_of_torusDist_le_one_of_mem_levelInnerSites

/-- info:
'LatticeGauge.LargeField.mem_retainedBonds_of_mem_domainCoarseSites_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_retainedBonds_of_mem_domainCoarseSites_of_notMem

/-- info:
'LatticeGauge.LargeField.mem_pred_of_torusDist_towerIndex_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_pred_of_torusDist_towerIndex_le_one

/-- info:
'LatticeGauge.LargeField.torusBlockIndex_mem_domainCoarseSites_of_mem_levelInnerSites'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.torusBlockIndex_mem_domainCoarseSites_of_mem_levelInnerSites

/-- info:
'LatticeGauge.LargeField.mem_retainedBonds_of_torusBlockIndex_eq_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_retainedBonds_of_torusBlockIndex_eq_of_notMem

/-- info:
'LatticeGauge.LargeField.mem_image_pred_of_torusDist_torusBlockIndex_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_image_pred_of_torusDist_torusBlockIndex_le_one

/-- info:
'LatticeGauge.LargeField.mem_image_towerIndex_succ_of_torusBlockIndex_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_image_towerIndex_succ_of_torusBlockIndex_mem

/-- info:
'LatticeGauge.LargeField.torusBlockIndex_target_eq_or'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.torusBlockIndex_target_eq_or

/-- info:
'LatticeGauge.LargeField.mem_retainedBonds_of_mem_domainCoarseSites_of_notMem_levelInnerSites'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mem_retainedBonds_of_mem_domainCoarseSites_of_notMem_levelInnerSites
