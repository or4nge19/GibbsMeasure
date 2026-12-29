/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockAverageSupport
public import GibbsMeasure.Model.LatticeGauge.BlockAverageNull

/-!
# The seam of a coarse link in the double-contour average

The straight transport of the double-contour average (0.4) of T. Bałaban, CMP 109 (1987), on the
coarse link `c` runs `L` steps along `c.dir` from the centre of the block of `c.site` and crosses
into the next block at one fine link, the seam `seamLink L N c`: on the axis of `c`, from the last
layer `topOffset L` of the block.

* `count_seamLink_pathLinks_replicate`: the straight transport of `c` traverses its seam once;
* `seamLink_notMem_pathLinks_of_mem_contourFamily`: no contour of a block traverses a seam;
* `seamLink_notMem_pathLinks_loopHead`: a loop of `c` through an offset off the axis traverses
  the seam only on its closing straight segment;
* `seamLink_notMem_blockAverageReadLinks`: the average on another coarse link does not read the
  seam of `c`.

The loops through an offset on the axis are trivial (`pathHolonomy_blockLoopWord_eq_one`, from
`axialWord_eq_replicate`).
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The seam of a coarse link**: the fine link along `c.dir` from the last layer of the block of
`c.site`, on the axis of `c`, into the next block. -/
def seamLink (c : LatticeLink (ι → ZMod N) ι) : LatticeLink (ι → ZMod (L * N)) ι :=
  ⟨blockSite L N c.site (Pi.single c.dir (topOffset L)), c.dir⟩

/-- The offset of the seam, the last layer on the axis, is an offset of the block. -/
theorem single_topOffset_mem_blockOffsets (μ : ι) :
    (Pi.single μ (topOffset L) : ι → ℤ) ∈ blockOffsets L := by
  have hL := NeZero.pos L
  refine mem_blockOffsets.2 fun κ ↦ ?_
  by_cases hκ : κ = μ
  · subst hκ
    rw [Pi.single_eq_same, topOffset]
    omega
  · rw [Pi.single_eq_of_ne hκ]
    omega

omit [Fintype ι] in
theorem seamLink_injective [Finite ι] : Function.Injective (seamLink (ι := ι) L N) := by
  have := Fintype.ofFinite ι
  intro c c' h
  have hd : c.dir = c'.dir := congrArg (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.dir) h
  have hs := congrArg LatticeLink.site h
  simp only [seamLink, hd] at hs
  exact LatticeLink.ext ((blockSite_eq_blockSite_iff (single_topOffset_mem_blockOffsets _)
    (single_topOffset_mem_blockOffsets _)).1 hs).1 hd

/-- **The straight transport of a coarse link traverses its seam exactly once.** -/
theorem count_seamLink_pathLinks_replicate (c : LatticeLink (ι → ZMod N) ι) :
    (pathLinks (Pi.single · 1) (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true))).count (seamLink L N c) = 1 := by
  have hL := NeZero.pos L
  have hLN : L ≤ L * N := Nat.le_mul_of_pos_right L (NeZero.pos N)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = topOffset L :=
    ⟨(topOffset L).toNat, Int.toNat_of_nonneg (by rw [topOffset]; omega)⟩
  have hjL : j < L := by rw [topOffset] at hj; omega
  refine List.count_eq_one_of_mem (nodup_pathLinks_replicate_true fun i hi hi₀ h ↦ ?_)
    (mem_pathLinks_replicate_true.2 ⟨j, hjL, ?_⟩)
  · have hs := congrFun h c.dir
    simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Pi.zero_apply] at hs
    have hd := Nat.le_of_dvd hi₀ ((ZMod.natCast_eq_zero_iff i (L * N)).1 hs)
    omega
  · rw [seamLink, ← blockSite_zero, blockSite_add_nsmul, zero_add, hj]

omit [Fintype ι] in
/-- The seam of `c` starts in the block of `c.site`. -/
theorem torusBlockIndex_seamLink_site [Finite ι] (c : LatticeLink (ι → ZMod N) ι) :
    torusBlockIndex L N (seamLink L N c).site = c.site := by
  have := Fintype.ofFinite ι
  exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add c.site
    (mem_blockOffsets.1 (single_topOffset_mem_blockOffsets c.dir))).1

omit [Fintype ι] in
/-- The seam of `c` ends in the block of the target of `c`. -/
theorem torusBlockIndex_seamLink_target [Finite ι] (c : LatticeLink (ι → ZMod N) ι) :
    torusBlockIndex L N ((seamLink L N c).site + Pi.single c.dir 1) =
      c.site + Pi.single c.dir 1 := by
  have := Fintype.ofFinite ι
  have hL := NeZero.pos L
  have hB : (Pi.single c.dir (-((L / 2 : ℕ) : ℤ)) : ι → ℤ) ∈ blockOffsets L := by
    refine mem_blockOffsets.2 fun κ ↦ ?_
    by_cases hκ : κ = c.dir
    · subst hκ
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hκ]
      omega
  have h : (seamLink L N c).site + Pi.single c.dir 1 =
      blockSite L N (c.site + Pi.single c.dir 1) (Pi.single c.dir (-((L / 2 : ℕ) : ℤ))) := by
    rw [blockSite_add_single]
    ext κ
    by_cases hκ : κ = c.dir
    · subst hκ
      simp only [seamLink, blockSite, topOffset, Pi.add_apply, Pi.single_eq_same, Int.cast_sub,
        Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      ring
    · simp [seamLink, blockSite, hκ]
  rw [h]
  exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add _ (mem_blockOffsets.1 hB)).1

/-- **No contour of a block traverses a seam**: the contours stay in their block, and a seam
leaves it. -/
theorem seamLink_notMem_pathLinks_of_mem_contourFamily (c : LatticeLink (ι → ZMod N) ι)
    (z : ι → ZMod N) {n : ι → ℤ} (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) :
    seamLink L N c ∉ pathLinks (Pi.single · 1) (torusBlockCenter L N z) Γ := by
  intro h
  obtain ⟨q, hq, hqd, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hΓ h
  have hqB : q ∈ blockOffsets L := mem_blockOffsets.2 fun κ ↦ by
    have h₁ := hq κ
    have h₂ := mem_blockOffsets.1 hn κ
    omega
  simp only [seamLink] at hsite hqd
  rw [← blockSite_zero, blockSite_add_sum, zero_add] at hsite
  obtain ⟨-, rfl⟩ :=
    (blockSite_eq_blockSite_iff (single_topOffset_mem_blockOffsets c.dir) hqB).1 hsite
  rw [Pi.single_eq_same, topOffset] at hqd
  have h₂ := mem_blockOffsets.1 hn c.dir
  omega

/-- **A straight path from a block traverses a seam only along its coarse link**: the link `i` of
the straight path along `μ` from the site at offset `n` of the block `z` is the seam of `c` only if
`μ = c.dir`, `z = c.site` and `n + i e μ` is the offset of the seam. -/
theorem eq_of_mk_eq_seamLink (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) (μ : ι)
    {n : ι → ℤ} (hn : n ∈ blockOffsets L) {i : ℕ} (hi : i < L)
    (h : (⟨blockSite L N z n + i • (Pi.single μ 1 : ι → ZMod (L * N)), μ⟩ :
      LatticeLink (ι → ZMod (L * N)) ι) = seamLink L N c) :
    μ = c.dir ∧ z = c.site ∧ n + Pi.single μ (i : ℤ) = Pi.single c.dir (topOffset L) := by
  have hd : μ = c.dir := congrArg (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.dir) h
  subst hd
  have hs := congrArg LatticeLink.site h
  simp only [seamLink, blockSite_add_nsmul] at hs
  have hnμ := mem_blockOffsets.1 hn c.dir
  by_cases hin : n c.dir + i < (L : ℤ) - (L / 2 : ℕ)
  · have hB : n + Pi.single c.dir (i : ℤ) ∈ blockOffsets L := mem_blockOffsets.2 fun κ ↦ by
      by_cases hκ : κ = c.dir
      · subst hκ
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simpa [Pi.single_apply, hκ] using mem_blockOffsets.1 hn κ
    obtain ⟨rfl, h'⟩ :=
      (blockSite_eq_blockSite_iff hB (single_topOffset_mem_blockOffsets c.dir)).1 hs
    exact ⟨rfl, rfl, h'⟩
  · exfalso
    have hB : n + Pi.single c.dir ((i : ℤ) - L) ∈ blockOffsets L :=
      mem_blockOffsets.2 fun κ ↦ by
        by_cases hκ : κ = c.dir
        · subst hκ
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simpa [Pi.single_apply, hκ] using mem_blockOffsets.1 hn κ
    have hs' : blockSite L N (z + Pi.single c.dir 1) (n + Pi.single c.dir ((i : ℤ) - L)) =
        blockSite L N z (n + Pi.single c.dir (i : ℤ)) := by
      rw [blockSite_add_single]
      congr 1
      ext κ
      by_cases hκ : κ = c.dir
      · subst hκ
        simp only [Pi.add_apply, Pi.single_eq_same]
        ring
      · simp [hκ]
    rw [← hs'] at hs
    have h' := congrFun
      ((blockSite_eq_blockSite_iff hB (single_topOffset_mem_blockOffsets c.dir)).1 hs).2 c.dir
    simp only [Pi.add_apply, Pi.single_eq_same, topOffset] at h'
    omega

/-- **A loop through an offset off the axis traverses the seam only on its closing segment**: if
the offset `n` of a loop of `c` has a nonzero coordinate off `c.dir`, its contour out, its straight
segment and its contour back do not traverse the seam of `c`. -/
theorem seamLink_notMem_pathLinks_loopHead (c : LatticeLink (ι → ZMod N) ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {ν : ι} (hν : ν ≠ c.dir) (hnν : n ν ≠ 0)
    {Γ Γ' : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) :
    seamLink L N c ∉ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site)
      (Γ ++ List.replicate L (c.dir, true) ++ FreeGroup.invRev Γ') := by
  intro h
  have hend₁ : pathEnd (Pi.single · 1) (torusBlockCenter L N c.site) Γ =
      blockSite L N c.site n := by
    rw [pathEnd_of_mem_contourFamily hΓ, ← blockSite_zero, blockSite_add_sum, zero_add]
  have hend₂ : pathEnd (Pi.single · 1) (torusBlockCenter L N c.site)
      (Γ ++ List.replicate L (c.dir, true)) =
        pathEnd (Pi.single · 1) (torusBlockCenter L N (c.site + Pi.single c.dir 1)) Γ' := by
    rw [pathEnd_append, pathEnd_replicate, pathEnd_of_mem_contourFamily hΓ,
      pathEnd_of_mem_contourFamily hΓ', torusBlockCenter_add_single]
    abel
  rw [pathLinks_append, pathLinks_append, List.mem_append, List.mem_append, hend₁, hend₂,
    pathLinks_invRev, List.mem_reverse] at h
  rcases h with (h | h) | h
  · exact seamLink_notMem_pathLinks_of_mem_contourFamily c c.site hn hΓ h
  · obtain ⟨i, hi, hi'⟩ := mem_pathLinks_replicate_true.1 h
    have h4 := congrFun (eq_of_mk_eq_seamLink c c.site c.dir hn hi hi'.symm).2.2 ν
    simp [hν, hnν] at h4
  · exact seamLink_notMem_pathLinks_of_mem_contourFamily c _ hn hΓ' h

/-- **The average on another coarse link does not read the seam of `c`**: its straight transport
and its loops traverse a seam only along their own coarse link. -/
theorem seamLink_notMem_blockAverageReadLinks {c c' : LatticeLink (ι → ZMod N) ι} (h : c' ≠ c) :
    seamLink L N c ∉ blockAverageReadLinks L N c' := by
  have key (n : ι → ℤ) (hn : n ∈ blockOffsets L)
      (hl : seamLink L N c ∈ pathLinks (Pi.single · 1) (blockSite L N c'.site n)
        (List.replicate L (c'.dir, true))) : False := by
    obtain ⟨i, hi, hi'⟩ := mem_pathLinks_replicate_true.1 hl
    obtain ⟨h1, h2, -⟩ := eq_of_mk_eq_seamLink c c'.site c'.dir hn hi hi'.symm
    exact h (LatticeLink.ext h2 h1)
  rintro (hl | ⟨t, ht, hl⟩)
  · rw [← blockSite_zero] at hl
    exact key 0 zero_mem_blockOffsets hl
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  have hend₁ : pathEnd (Pi.single · 1) (torusBlockCenter L N c'.site) t.2.1 =
      blockSite L N c'.site t.1 := by
    rw [pathEnd_of_mem_contourFamily hΓ, ← blockSite_zero, blockSite_add_sum, zero_add]
  have hend₂ : pathEnd (Pi.single · 1) (torusBlockCenter L N c'.site)
      (t.2.1 ++ List.replicate L (c'.dir, true)) =
        pathEnd (Pi.single · 1) (torusBlockCenter L N (c'.site + Pi.single c'.dir 1)) t.2.2 := by
    rw [pathEnd_append, pathEnd_replicate, pathEnd_of_mem_contourFamily hΓ,
      pathEnd_of_mem_contourFamily hΓ', torusBlockCenter_add_single]
    abel
  have hend₃ : pathEnd (Pi.single · 1) (torusBlockCenter L N c'.site)
      (t.2.1 ++ List.replicate L (c'.dir, true) ++ FreeGroup.invRev t.2.2) =
        pathEnd (Pi.single · 1) (torusBlockCenter L N c'.site)
          (List.replicate L (c'.dir, true)) := by
    rw [pathEnd_append, hend₂, pathEnd_invRev, pathEnd_replicate, torusBlockCenter_add_single]
  rw [blockLoopWord, pathLinks_append, pathLinks_append, pathLinks_append, List.mem_append,
    List.mem_append, List.mem_append, hend₁, hend₂, hend₃, pathLinks_invRev, pathLinks_invRev,
    List.mem_reverse, List.mem_reverse] at hl
  rcases hl with ((hl | hl) | hl) | hl
  · exact seamLink_notMem_pathLinks_of_mem_contourFamily c c'.site hn hΓ hl
  · exact key t.1 hn hl
  · exact seamLink_notMem_pathLinks_of_mem_contourFamily c _ hn hΓ' hl
  · rw [← blockSite_zero] at hl
    exact key 0 zero_mem_blockOffsets hl

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.seamLink_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.seamLink_injective

/-- info:
'LatticeGauge.count_seamLink_pathLinks_replicate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.count_seamLink_pathLinks_replicate

/-- info:
'LatticeGauge.single_topOffset_mem_blockOffsets'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.single_topOffset_mem_blockOffsets

/-- info:
'LatticeGauge.torusBlockIndex_seamLink_site'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusBlockIndex_seamLink_site

/-- info:
'LatticeGauge.torusBlockIndex_seamLink_target'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusBlockIndex_seamLink_target

/-- info:
'LatticeGauge.seamLink_notMem_pathLinks_of_mem_contourFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.seamLink_notMem_pathLinks_of_mem_contourFamily

/-- info:
'LatticeGauge.eq_of_mk_eq_seamLink'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_of_mk_eq_seamLink

/-- info:
'LatticeGauge.seamLink_notMem_pathLinks_loopHead'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.seamLink_notMem_pathLinks_loopHead

/-- info:
'LatticeGauge.seamLink_notMem_blockAverageReadLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.seamLink_notMem_blockAverageReadLinks

/-- info: 'LatticeGauge.seamLink' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.seamLink
