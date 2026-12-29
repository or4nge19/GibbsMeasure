/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LevelLinear
public import GibbsMeasure.Model.LatticeGauge.TowerStepOnto

/-!
# The retained rows read two adjacent scales; the flat mixed right inverse

For a domain sequence `Ω` (CMP 99 (1985), 75, (1.3)–(1.4)) on the finest torus of the tower and
its retained bonds (`retainedBonds`, CMP 99 (1.12)–(1.13)), the constraint family
`structureLogC A L N K (retainedBonds L N K Ω)` of the structure. Research source: RS18 round 5,
§§17–18 (`codex/research/rs18/solution-r5.md`), equations (R5.1), (R5.7), (R5.9), (R5.11),
(R5.12).

**The scale strip (R5.1).** A fine site `x` in an end-point block of a retained bond of level `i`
(depth `K - i`) has `K - i - 1 ≤ r(x) ≤ K - i`, `r` the layer
(`layer_le_of_towerIndex_mem_retainedBonds`; the lower bound for separation `ϱ ≥ L`,
`sub_le_layer_add_one_of_towerIndex_mem_retainedBonds`). On the read cone `levelReadLinks` of the
row: `layer_le_depth_of_mem_retained_read`, `depth_le_layer_add_one_of_mem_retained_read`.
Hence the rows of depth at most `h` do not see `Ω_{h+1}` (R5.7):
`notMem_of_towerIndex_mem_retainedBonds`, and for the linearised averages
`levelLinearAverageC_apply_eq_zero_of_shallow` (through the locality of the linearised averages,
`levelLinearAverageC_apply_congr`).

**The face fields (R5.9).** A face link of a retained bond of level `j` has an end point of layer
exactly `K - j` (`exists_layer_eq_of_face`, `max_layer_eq_of_face`), so it is read only by the
retained rows of the levels `j` and `j - 1` (`val_eq_or_eq_succ_of_face_read`).

**Two steps are excluded (R5.11).** For separation `ϱ ≥ L + d + 1`, a fine site in the pair of
blocks of a link of level `i + 1`, one of which meets an end-point block of a bond with an end point
in `Λ_{K-i}`, lies in `Ω_{K-i-1}` (`mem_pred_of_towerIndex_mem_pair`).

**The right inverse (R5.12).** The face field of retained data `J b = ∑_j face^{K-j}(I_j b_j)`
(`structureFaceFieldC`, `I_j` the extension by zero), the defect `E = Q J - I`
(`structureFaceDefectC`, `Q` the derivative of `structureLogC` at the flat field) and
`R = J (I - E)` (`structureRightInverseC`). On the retained bonds `E` joins a level only to the
next coarser one (`structureFaceDefectC_apply`, `levelLinearAverageC_levelFaceFieldC_eq_zero`),
`E² = 0` for `ϱ ≥ L + d + 1` (`structureFaceDefectC_structureFaceDefectC`), and so `Q R = I`
(`fderiv_structureLogC_structureRightInverseC`); in particular on the maximal domain sequences
(`fderiv_structureLogC_maximalDomains_structureRightInverseC`).

**The separation.** `ϱ ≥ L` and `ϱ ≥ L + d + 1` are instances of CMP 99 (1.4), `ϱ = R M₁`
with `R` "a sufficiently large positive integer (a power of `L`)": `R ≥ L + d + 1` gives both
(see `LargeField/MixedDataLocality` for why some separation is needed).

**Elsewhere.** `LargeField/MixedRightInverseBound`: the fixed exterior support, the norm bounds
(R5.10), (R5.13)–(R5.14), `R` as a continuous linear map, the count (R5.2) of the rows reading a
site and the curved-background inverse (R5.16). Owed (RS18 §21.1 A1a, lane W118): the face-count
transpose bound (R5.15).
-/

@[expose] public section

open Finset SimpleGraph

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

local notation "𝕋 " n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The scale strip of a retained row -/

section Strip

variable {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

omit [NeZero L] [NeZero N] in
/-- **Outside `Ω₀` the layer is `0`.** -/
theorem IsDomainSequence.layer_eq_zero_of_notMem (hΩ : IsDomainSequence L N K M ϱ Ω)
    {x : ι → ZMod (towerSize L N K)} (hx : x ∉ Ω 0) : Multiscale.layer K Ω x = 0 :=
  Nat.findGreatest_eq_zero_iff.2 fun j _ hj hxj ↦ hx (hΩ.antitone_le (Nat.zero_le j) hj hxj)

/-- **(R5.1), the upper bound**: a fine site in an end-point block of a retained bond of level `i`
has layer at most `K - i`. -/
theorem layer_le_of_towerIndex_mem_retainedBonds (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : Fin (K + 1)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ retainedBonds L N K Ω i) {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K i x = c.site ∨ towerIndex L N K i x = c.site + Pi.single c.dir 1) :
    Multiscale.layer K Ω x ≤ K - i := by
  by_cases hx0 : x ∈ Ω 0
  · by_contra hlt
    obtain ⟨h₁, h₂⟩ := towerIndex_ne_of_mem_retainedBonds hΩ hc hx0 (not_le.1 hlt)
    rcases hx with hx | hx
    exacts [h₁ hx, h₂ hx]
  · rw [hΩ.layer_eq_zero_of_notMem hx0]
    exact Nat.zero_le _

/-- **(R5.1), the lower bound**: for separation `ϱ ≥ L`, a fine site in an end-point block of a
retained bond of level `i` has layer at least `K - i - 1`. -/
theorem sub_le_layer_add_one_of_towerIndex_mem_retainedBonds (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {i : Fin (K + 1)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ retainedBonds L N K Ω i) {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K i x = c.site ∨ towerIndex L N K i x = c.site + Pi.single c.dir 1) :
    K - i ≤ Multiscale.layer K Ω x + 1 := by
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  rcases Nat.eq_or_lt_of_le hiK with hiK' | hiK'
  · omega
  have hpred {s : ι → ZMod (towerSize L N i)} (hs : s ∈ levelSites L N K Ω i)
      (hz : towerIndex L N K i x = s + Pi.single c.dir 1 ∨
        towerIndex L N K i x + Pi.single c.dir 1 = s) : K - i ≤ Multiscale.layer K Ω x + 1 := by
    have hxm := mem_pred_of_towerIndex_eq_add_single hΩ hϱ hiK' hs c.dir hz
    have hx0 := hΩ.antitone_le (Nat.zero_le _) (by omega) hxm
    have := (hΩ.mem_iff_le_layer (by omega) hx0).1 hxm
    omega
  have hown {s : ι → ZMod (towerSize L N i)} (hs : s ∈ levelSites L N K Ω i)
      (hz : towerIndex L N K i x = s) : K - i ≤ Multiscale.layer K Ω x + 1 := by
    have := ((mem_levelSites_towerIndex_iff hΩ hiK x).1 (by rw [hz]; exact hs)).2
    omega
  obtain ⟨hs | hs, -, -⟩ := (mem_retainedBonds).1 hc
  · rcases hx with hx | hx
    · exact hown hs hx
    · exact hpred hs (Or.inl hx)
  · rcases hx with hx | hx
    · exact hpred hs (Or.inr (by rw [hx]; rfl))
    · exact hown hs hx

/-- **(R5.1) on the read cone**: the links read by a retained row of depth `k` have both end
points of layer at most `k`. -/
theorem layer_le_depth_of_mem_retained_read {i k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N (i + k)))} (hΩ : IsDomainSequence L N (i + k) M ϱ Ω)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ retainedBonds L N (i + k) Ω ⟨i, by omega⟩)
    {l : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι} (hl : l ∈ levelReadLinks L N i k {c}) :
    Multiscale.layer (i + k) Ω l.site ≤ k ∧
      Multiscale.layer (i + k) Ω (l.site + Pi.single l.dir 1) ≤ k := by
  obtain ⟨c', hc', h₁, h₂⟩ := towerIndex_mem_of_mem_levelReadLinks i k hl
  obtain rfl : c' = c := hc'
  have h₁' := layer_le_of_towerIndex_mem_retainedBonds hΩ hc h₁
  have h₂' := layer_le_of_towerIndex_mem_retainedBonds hΩ hc h₂
  dsimp only at h₁' h₂'
  exact ⟨by omega, by omega⟩

/-- **(R5.1) on the read cone**, the lower bound: for separation `ϱ ≥ L`, the links read by a
retained row of depth `k` have both end points of layer at least `k - 1`. -/
theorem depth_le_layer_add_one_of_mem_retained_read {i k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N (i + k)))} (hΩ : IsDomainSequence L N (i + k) M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ retainedBonds L N (i + k) Ω ⟨i, by omega⟩)
    {l : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι} (hl : l ∈ levelReadLinks L N i k {c}) :
    k ≤ Multiscale.layer (i + k) Ω l.site + 1 ∧
      k ≤ Multiscale.layer (i + k) Ω (l.site + Pi.single l.dir 1) + 1 := by
  obtain ⟨c', hc', h₁, h₂⟩ := towerIndex_mem_of_mem_levelReadLinks i k hl
  obtain rfl : c' = c := hc'
  have h₁' := sub_le_layer_add_one_of_towerIndex_mem_retainedBonds hΩ hϱ hc h₁
  have h₂' := sub_le_layer_add_one_of_towerIndex_mem_retainedBonds hΩ hϱ hc h₂
  dsimp only at h₁' h₂'
  exact ⟨by omega, by omega⟩

/-- **(R5.7), the shallow rows do not reach `Ω_{h+1}`**: no site of `Ω_{h+1}` lies in an end-point
block of a retained bond of depth at most `h`. -/
theorem notMem_of_towerIndex_mem_retainedBonds (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : Fin (K + 1)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ retainedBonds L N K Ω i) {h : ℕ} (hih : K - i ≤ h) (hhK : h + 1 ≤ K)
    {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K i x = c.site ∨ towerIndex L N K i x = c.site + Pi.single c.dir 1) :
    x ∉ Ω (h + 1) := by
  intro hxh
  have hx0 := hΩ.antitone_le (Nat.zero_le _) hhK hxh
  have h₁ := (hΩ.mem_iff_le_layer hhK hx0).1 hxh
  have h₂ := layer_le_of_towerIndex_mem_retainedBonds hΩ hc hx
  omega

end Strip

/-! ### Locality of the linearised averages -/

section Locality

variable {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The linearised average of level `j` on `c` reads only the links in the blocks of `c₋` and
`c₊`**: two fields equal on the links both of whose end points lie in the blocks of level `j` of
the end points of `c` have the same linearised average on `c`. -/
theorem levelLinearAverageC_apply_congr (k : ℕ) (j : Fin (k + 1))
    {c : LatticeLink (ι → ZMod (towerSize L N j)) ι}
    {h h' : LatticeLink (ι → ZMod (towerSize L N k)) ι → A}
    (hh : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      (towerIndex L N k j l.site = c.site ∨
        towerIndex L N k j l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N k j (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N k j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      h l = h' l) :
    levelLinearAverageC A L N k h j c = levelLinearAverageC A L N k h' j c := by
  induction k with
  | zero =>
    induction j using Fin.lastCases with
    | last =>
      simp only [levelLinearAverageC_last]
      exact hh c (Or.inl (by simp only [Fin.val_last, towerIndex_self]))
        (Or.inr (by simp only [Fin.val_last, towerIndex_self]))
    | cast i => exact i.elim0
  | succ k ih =>
    induction j using Fin.lastCases with
    | last =>
      simp only [levelLinearAverageC_last]
      exact hh c (Or.inl (by simp only [Fin.val_last, towerIndex_self]))
        (Or.inr (by simp only [Fin.val_last, towerIndex_self]))
    | cast i =>
      have hT (y : ι → ZMod (towerSize L N (k + 1))) :
          towerIndex L N (k + 1) i.castSucc y =
            towerIndex L N k i (torusBlockIndex L (towerSize L N k) y) :=
        towerIndex_succ_eq_towerIndex_torusBlockIndex (Nat.le_of_lt_succ i.2) y
      rw [levelLinearAverageC_succ_castSucc, levelLinearAverageC_succ_castSucc]
      refine ih i (fun l' h₁ h₂ ↦ linearAverageC_apply_congr fun l hl ↦ ?_)
      obtain ⟨hs, ht⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
      have key {y : ι → ZMod (towerSize L N (k + 1))}
          (hy : torusBlockIndex L (towerSize L N k) y = l'.site ∨
            torusBlockIndex L (towerSize L N k) y = l'.site + Pi.single l'.dir 1) :
          towerIndex L N (k + 1) i.castSucc y = c.site ∨
            towerIndex L N (k + 1) i.castSucc y = c.site + Pi.single c.dir 1 := by
        rw [hT]
        rcases hy with hy | hy <;> rw [hy]
        exacts [h₁, h₂]
      exact hh l (key hs) (key ht)

variable {K M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **(R5.7) for the linearised averages**: a field supported on the links with an end point in
`Ω_{h+1}` has zero linearised average on every retained bond of depth at most `h`. -/
theorem levelLinearAverageC_apply_eq_zero_of_shallow (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : Fin (K + 1)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ retainedBonds L N K Ω i) {h : ℕ} (hih : K - i ≤ h) (hhK : h + 1 ≤ K)
    {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A}
    (hw : ∀ l, l.site ∉ Ω (h + 1) → l.site + Pi.single l.dir 1 ∉ Ω (h + 1) → w l = 0) :
    levelLinearAverageC A L N K w i c = 0 := by
  refine (levelLinearAverageC_apply_congr K i (h' := 0) fun l h₁ h₂ ↦ ?_).trans ?_
  · exact hw l (notMem_of_towerIndex_mem_retainedBonds hΩ hc hih hhK h₁)
      (notMem_of_towerIndex_mem_retainedBonds hΩ hc hih hhK h₂)
  · rw [levelLinearAverageC_zero_apply]
    rfl

end Locality

/-! ### Face links and the two-step exclusion -/

section Faces

variable {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **(R5.9), a face link of a retained bond of level `j` has an end point of layer `K - j`**: the
end point in the block of the end point of the bond lying in `Λ_{K-j}`. -/
theorem exists_layer_eq_of_face (hΩ : IsDomainSequence L N K M ϱ Ω) {j : Fin (K + 1)}
    {c : LatticeLink (ι → ZMod (towerSize L N j)) ι} (hc : c ∈ retainedBonds L N K Ω j)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} (h₁ : towerIndex L N K j l.site = c.site)
    (h₂ : towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) :
    Multiscale.layer K Ω l.site = K - j ∨
      Multiscale.layer K Ω (l.site + Pi.single l.dir 1) = K - j := by
  have hjK : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
  obtain ⟨hs | hs, -, -⟩ := (mem_retainedBonds).1 hc
  · exact Or.inl ((mem_levelSites_towerIndex_iff hΩ hjK _).1 (by rw [h₁]; exact hs)).2
  · exact Or.inr ((mem_levelSites_towerIndex_iff hΩ hjK _).1 (by rw [h₂]; exact hs)).2

/-- **(R5.9)**: the larger layer of the end points of a face link of a retained bond of level `j`
is the depth `K - j`. -/
theorem max_layer_eq_of_face (hΩ : IsDomainSequence L N K M ϱ Ω) {j : Fin (K + 1)}
    {c : LatticeLink (ι → ZMod (towerSize L N j)) ι} (hc : c ∈ retainedBonds L N K Ω j)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} (h₁ : towerIndex L N K j l.site = c.site)
    (h₂ : towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) :
    max (Multiscale.layer K Ω l.site) (Multiscale.layer K Ω (l.site + Pi.single l.dir 1)) =
      K - j := by
  have a := layer_le_of_towerIndex_mem_retainedBonds hΩ hc (Or.inl h₁)
  have b := layer_le_of_towerIndex_mem_retainedBonds hΩ hc (Or.inr h₂)
  rcases exists_layer_eq_of_face hΩ hc h₁ h₂ with h | h <;> omega

/-- **A face link of a retained bond of level `j` is read only at the levels `j` and `j - 1`**:
for separation `ϱ ≥ L`, if both end points of a face link of `c'` (level `j`) lie in the end-point
blocks of a retained bond `c` of level `i`, then `j = i` or `j = i + 1`. -/
theorem val_eq_or_eq_succ_of_face_read (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    {i j : Fin (K + 1)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ retainedBonds L N K Ω i) {c' : LatticeLink (ι → ZMod (towerSize L N j)) ι}
    (hc' : c' ∈ retainedBonds L N K Ω j) {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (h₁ : towerIndex L N K j l.site = c'.site)
    (h₂ : towerIndex L N K j (l.site + Pi.single l.dir 1) = c'.site + Pi.single c'.dir 1)
    (hr₁ : towerIndex L N K i l.site = c.site ∨
      towerIndex L N K i l.site = c.site + Pi.single c.dir 1)
    (hr₂ : towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
      towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) :
    (j : ℕ) = i ∨ (j : ℕ) = i + 1 := by
  have hi := i.2
  have hj := j.2
  rcases exists_layer_eq_of_face hΩ hc' h₁ h₂ with h | h
  · have a := layer_le_of_towerIndex_mem_retainedBonds hΩ hc hr₁
    have b := sub_le_layer_add_one_of_towerIndex_mem_retainedBonds hΩ hϱ hc hr₁
    omega
  · have a := layer_le_of_towerIndex_mem_retainedBonds hΩ hc hr₂
    have b := sub_le_layer_add_one_of_towerIndex_mem_retainedBonds hΩ hϱ hc hr₂
    omega

omit [Fintype ι] in
/-- **A block of level `i` next to `s` along `μ` is within one block side of `s`**: a fine site
whose block is `s + e_μ` (or `s - e_μ`) has a fine site of the block `s` within `L^{K-i}`. -/
theorem exists_towerIndex_eq_dist_le [Finite ι] {i : ℕ} (hiK : i ≤ K)
    {s : ι → ZMod (towerSize L N i)} (μ : ι) {z : ι → ZMod (towerSize L N K)}
    (hz : towerIndex L N K i z = s + Pi.single μ 1 ∨ towerIndex L N K i z + Pi.single μ 1 = s) :
    ∃ y, towerIndex L N K i y = s ∧ (𝕋 (towerSize L N K)).dist z y ≤ L ^ (K - i) := by
  have hshift := towerIndex_add_single_pow (ι := ι) (L := L) (N := N) hiK
  have hdist := dist_add_single_natCast_le (ι := ι) (m := towerSize L N K)
  rcases hz with hz | hz
  · refine ⟨z - Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K)), ?_, ?_⟩
    · have h := hshift (z - Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K))) μ
      rw [sub_add_cancel, hz] at h
      exact (add_right_cancel h).symm
    · have h := hdist (z - Pi.single μ ((L ^ (K - i) : ℕ) : ZMod (towerSize L N K))) μ
        (L ^ (K - i))
      rwa [sub_add_cancel, SimpleGraph.dist_comm] at h
  · exact ⟨_, by rw [hshift, hz], hdist z μ _⟩

/-- **Two fine sites of one block of level `i` are within `d L^{K-i}`.** -/
theorem dist_le_of_towerIndex_eq {i : ℕ} (hiK : i ≤ K) {x y : ι → ZMod (towerSize L N K)}
    (h : towerIndex L N K i x = towerIndex L N K i y) :
    (𝕋 (towerSize L N K)).dist x y ≤ Fintype.card ι * L ^ (K - i) := by
  classical
  refine LargeField.dist_le_of_add_eq (t := fun ν ↦ ((y ν).val : ℤ) - (x ν).val)
    (fun ν ↦ ?_) ?_
  · have hv := congrArg ZMod.val (congrFun h ν)
    rw [val_towerIndex hiK, val_towerIndex hiK] at hv
    have hP := pow_pos (NeZero.pos L) (K - i)
    have hx := Nat.div_add_mod (x ν).val (L ^ (K - i))
    have hy := Nat.div_add_mod (y ν).val (L ^ (K - i))
    have hxm := Nat.mod_lt (x ν).val hP
    have hym := Nat.mod_lt (y ν).val hP
    rw [hv] at hx
    generalize L ^ (K - i) * ((y ν).val / L ^ (K - i)) = q at hx hy
    change |((y ν).val : ℤ) - (x ν).val| ≤ ((L ^ (K - i) : ℕ) : ℤ)
    generalize L ^ (K - i) = P at hx hy hxm hym ⊢
    rw [abs_le]
    constructor <;> omega
  · funext ν
    simp only [Pi.add_apply, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
      add_sub_cancel]

/-- **Two fine sites of the blocks `s`, `s + e_μ` of level `i` are within `(d + 1) L^{K-i}`.** -/
theorem dist_le_of_towerIndex_mem_pair {i : ℕ} (hiK : i ≤ K)
    {s : ι → ZMod (towerSize L N i)} {μ : ι} {x z : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K i x = s ∨ towerIndex L N K i x = s + Pi.single μ 1)
    (hz : towerIndex L N K i z = s ∨ towerIndex L N K i z = s + Pi.single μ 1) :
    (𝕋 (towerSize L N K)).dist x z ≤ (Fintype.card ι + 1) * L ^ (K - i) := by
  have hconn := Multiscale.torus_connected (ι := ι) (n := towerSize L N K)
  have hsame {x z : ι → ZMod (towerSize L N K)}
      (h : towerIndex L N K i x = towerIndex L N K i z) :
      (𝕋 (towerSize L N K)).dist x z ≤ (Fintype.card ι + 1) * L ^ (K - i) :=
    (dist_le_of_towerIndex_eq hiK h).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hcross {x z : ι → ZMod (towerSize L N K)} (hx : towerIndex L N K i x = s)
      (hz : towerIndex L N K i z = s + Pi.single μ 1) :
      (𝕋 (towerSize L N K)).dist x z ≤ (Fintype.card ι + 1) * L ^ (K - i) := by
    obtain ⟨y, hy, hzy⟩ := exists_towerIndex_eq_dist_le hiK μ (Or.inl hz)
    calc (𝕋 (towerSize L N K)).dist x z
        ≤ (𝕋 (towerSize L N K)).dist x y + (𝕋 (towerSize L N K)).dist y z :=
          hconn.dist_triangle
      _ ≤ Fintype.card ι * L ^ (K - i) + L ^ (K - i) :=
          add_le_add (dist_le_of_towerIndex_eq hiK (hx.trans hy.symm))
            (by rwa [SimpleGraph.dist_comm])
      _ = (Fintype.card ι + 1) * L ^ (K - i) := by ring
  rcases hx with hx | hx <;> rcases hz with hz | hz
  · exact hsame (hx.trans hz.symm)
  · exact hcross hx hz
  · rw [SimpleGraph.dist_comm]
    exact hcross hz hx
  · exact hsame (hx.trans hz.symm)

/-- **(R5.11), no two-step chain**: for separation `ϱ ≥ L + d + 1`, a fine site `x` in the pair
of blocks `s`, `s + e_μ` of level `j = i + 1`, containing a fine site `z` of an end-point block of
a bond `c` of level `i` with an end point in `Λ_{K-i}`, lies in `Ω_{K-i-1}`. -/
theorem mem_pred_of_towerIndex_mem_pair (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) + Fintype.card ι + 1 ≤ ϱ) {i j : ℕ} (hj : j = i + 1) (hjK : j < K)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c.site ∈ levelSites L N K Ω i ∨ c.site + Pi.single c.dir 1 ∈ levelSites L N K Ω i)
    {s : ι → ZMod (towerSize L N j)} {μ : ι} {x z : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K j x = s ∨ towerIndex L N K j x = s + Pi.single μ 1)
    (hz : towerIndex L N K j z = s ∨ towerIndex L N K j z = s + Pi.single μ 1)
    (hzc : towerIndex L N K i z = c.site ∨ towerIndex L N K i z = c.site + Pi.single c.dir 1) :
    x ∈ Ω (K - i - 1) := by
  subst hj
  have hiK : i ≤ K := by omega
  -- a site `y ∈ Ω_{K-i}` within `L^{K-i}` of `z`
  obtain ⟨y, hy, hzy⟩ : ∃ y, y ∈ Ω (K - i) ∧ (𝕋 (towerSize L N K)).dist z y ≤ L ^ (K - i) := by
    have hmem {y : ι → ZMod (towerSize L N K)} {s' : ι → ZMod (towerSize L N i)}
        (hs' : s' ∈ levelSites L N K Ω i) (hys : towerIndex L N K i y = s') : y ∈ Ω (K - i) := by
      have h := (mem_levelSites_towerIndex_iff hΩ hiK y).1 (by rw [hys]; exact hs')
      exact (hΩ.mem_iff_le_layer (Nat.sub_le _ _) h.1).2 h.2.ge
    rcases hc with hs | hs <;> rcases hzc with h | h
    · exact ⟨z, hmem hs h, by simp⟩
    · obtain ⟨y, hys, hd⟩ := exists_towerIndex_eq_dist_le hiK c.dir (Or.inl h)
      exact ⟨y, hmem hs hys, hd⟩
    · obtain ⟨y, hys, hd⟩ := exists_towerIndex_eq_dist_le hiK c.dir (Or.inr (by rw [h]))
      exact ⟨y, hmem hs hys, hd⟩
    · exact ⟨z, hmem hs h, by simp⟩
  have hxz := dist_le_of_towerIndex_mem_pair hjK.le hx hz
  refine Classical.byContradiction fun hx' ↦ ?_
  have hsep := hΩ.separated (K - i - 1) (by omega) x hx' y
    (by rwa [show K - i - 1 + 1 = K - i by omega])
  have htri := (Multiscale.torus_connected (ι := ι) (n := towerSize L N K)).dist_triangle
    (u := x) (v := z) (w := y)
  have hm : K - (i + 1) = K - i - 1 := by omega
  rw [hm] at hxz
  have hP : (L : ℝ) ^ (K - i) = L * L ^ (K - i - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h₁ : ((𝕋 (towerSize L N K)).dist x y : ℝ) ≤
      ((𝕋 (towerSize L N K)).dist x z : ℝ) + ((𝕋 (towerSize L N K)).dist z y : ℝ) := by
    exact_mod_cast htri
  have h₂ : ((𝕋 (towerSize L N K)).dist x z : ℝ) ≤ (Fintype.card ι + 1) * L ^ (K - i - 1) := by
    exact_mod_cast hxz
  have h₃ : ((𝕋 (towerSize L N K)).dist z y : ℝ) ≤ L ^ (K - i) := by exact_mod_cast hzy
  have hpos : (0 : ℝ) ≤ (L : ℝ) ^ (K - i - 1) := by positivity
  have h₄ := mul_le_mul_of_nonneg_right hϱ hpos
  rw [hP] at h₃
  linarith

end Faces

/-! ### The flat mixed right inverse -/

section Mixed

variable {A : Type*} [CStarAlgebra A] {L N K : ℕ}

variable (A L N K) in
/-- **The face field of retained data** (RS18 (R5.9), `J`): for data `b_j` on the retained bonds
`R j` of every level, `J b = ∑_j face^{K-j}(I_j b_j)`, `I_j b_j` the extension of `b_j` by zero to
all links of the level `j` and `face^{K-j}` the face field from the level `j`
(`levelFaceFieldC`). -/
noncomputable def structureFaceFieldC
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (b : (j : Fin (K + 1)) → R j → A) : LatticeLink (ι → ZMod (towerSize L N K)) ι → A :=
  ∑ j, levelFaceFieldC A L N K j fun c ↦ if hc : c ∈ R j then b j ⟨c, hc⟩ else 0

variable (A L N K) in
/-- **The defect of the face field** (RS18 §18.2, `E = Q J - I`): `Q` the derivative of the
constraint family `structureLogC` of the retained bonds at the flat field. -/
noncomputable def structureFaceDefectC [NeZero L] [NeZero N]
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (b : (j : Fin (K + 1)) → R j → A) : (j : Fin (K + 1)) → R j → A :=
  fderiv ℂ (structureLogC A L N K R) 0 (structureFaceFieldC A L N K R b) - b

variable (A L N K) in
/-- **The flat mixed right inverse** (RS18 (R5.12)): `R = J (I - E)`. -/
noncomputable def structureRightInverseC [NeZero L] [NeZero N]
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (b : (j : Fin (K + 1)) → R j → A) : LatticeLink (ι → ZMod (towerSize L N K)) ι → A :=
  structureFaceFieldC A L N K R (b - structureFaceDefectC A L N K R b)

theorem structureFaceFieldC_sub
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (b b' : (j : Fin (K + 1)) → R j → A) :
    structureFaceFieldC A L N K R (b - b') =
      structureFaceFieldC A L N K R b - structureFaceFieldC A L N K R b' := by
  simp only [structureFaceFieldC, ← Finset.sum_sub_distrib, ← levelFaceFieldC_sub]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (funext fun c ↦ ?_)
  by_cases hc : c ∈ R j <;> simp [hc]

variable [NeZero L] [NeZero N]

/-- **The defect on a retained bond** is the sum of the linearised averages of the face fields of
the other levels: the face field of the level of the bond is a right inverse at that level. -/
theorem structureFaceDefectC_apply
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (b : (j : Fin (K + 1)) → R j → A) (i : Fin (K + 1)) (c : R i) :
    structureFaceDefectC A L N K R b i c = ∑ j ∈ univ.erase i,
      levelLinearAverageC A L N K
        (levelFaceFieldC A L N K j fun c ↦ if hc : c ∈ R j then b j ⟨c, hc⟩ else 0) i c := by
  simp only [structureFaceDefectC, Pi.sub_apply, fderiv_structureLogC_zero_apply,
    structureFaceFieldC, levelLinearAverageC_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), levelLinearAverageC_levelFaceFieldC]
  simp [Finset.sum_apply, c.2]

/-- **Vanishing of a linearised average of a face field**: if the data `B` vanish on the link of
level `j` of every face link both of whose end points lie in the end-point blocks of `c`, the
linearised average of level `i` of the face field of `B` on `c` is `0`. -/
theorem levelLinearAverageC_levelFaceFieldC_eq_zero_of_forall {i j : Fin (K + 1)}
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    {B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A}
    (hB : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      towerIndex L N K j (l.site + Pi.single l.dir 1) =
        towerIndex L N K j l.site + Pi.single l.dir 1 →
      B ⟨towerIndex L N K j l.site, l.dir⟩ = 0) :
    levelLinearAverageC A L N K (levelFaceFieldC A L N K j B) i c = 0 := by
  refine (levelLinearAverageC_apply_congr K i (h' := 0) fun l h₁ h₂ ↦ ?_).trans ?_
  · rcases levelFaceFieldC_apply_eq_zero_or K j B l with h | ⟨h, hcross⟩
    · exact h
    · rw [h]
      exact hB l h₁ h₂ hcross
  · rw [levelLinearAverageC_zero_apply]
    rfl

variable {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **(R5.9), the defect joins a level only to the next coarser one**: for separation `ϱ ≥ L`, the
face field of data on the retained bonds of the level `j` has zero linearised average on the
retained bonds of every level `i` with `j ≠ i, i + 1`. -/
theorem levelLinearAverageC_levelFaceFieldC_eq_zero (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {i j : Fin (K + 1)} (hji : (j : ℕ) ≠ i) (hji' : (j : ℕ) ≠ i + 1)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hc : c ∈ retainedBonds L N K Ω i)
    {B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A}
    (hB : ∀ c', c' ∉ retainedBonds L N K Ω j → B c' = 0) :
    levelLinearAverageC A L N K (levelFaceFieldC A L N K j B) i c = 0 := by
  refine levelLinearAverageC_levelFaceFieldC_eq_zero_of_forall fun l hr₁ hr₂ hcross ↦ ?_
  refine hB _ fun hc' ↦ ?_
  rcases val_eq_or_eq_succ_of_face_read hΩ hϱ hc hc' rfl hcross hr₁ hr₂ with h | h
  exacts [hji h, hji' h]

/-- **(R5.11), `E² = 0`**: for separation `ϱ ≥ L + d + 1`, the defect of the face field of the
retained bonds has square zero. -/
theorem structureFaceDefectC_structureFaceDefectC (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) + Fintype.card ι + 1 ≤ ϱ) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    structureFaceDefectC A L N K (retainedBonds L N K Ω)
      (structureFaceDefectC A L N K (retainedBonds L N K Ω) b) = 0 := by
  have hϱL : (L : ℝ) ≤ ϱ := by
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  funext i c
  rw [structureFaceDefectC_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  refine levelLinearAverageC_levelFaceFieldC_eq_zero_of_forall fun l hr₁ hr₂ hcross ↦ ?_
  split_ifs with hc'
  · have hj1 : (j : ℕ) = i + 1 :=
      (val_eq_or_eq_succ_of_face_read hΩ hϱL c.2 hc' rfl hcross hr₁ hr₂).resolve_left
        fun h ↦ hji (Fin.ext h)
    rw [structureFaceDefectC_apply]
    refine Finset.sum_eq_zero fun j' hj' ↦ ?_
    have hj'j : j' ≠ j := Finset.ne_of_mem_erase hj'
    refine levelLinearAverageC_levelFaceFieldC_eq_zero_of_forall fun l' hr₁' hr₂' hcross' ↦ ?_
    split_ifs with hc''
    · exfalso
      have hj'1 : (j' : ℕ) = j + 1 :=
        (val_eq_or_eq_succ_of_face_read hΩ hϱL hc' hc'' rfl hcross' hr₁' hr₂').resolve_left
          fun h ↦ hj'j (Fin.ext h)
      have hj'K := j'.2
      -- `l'.site` has layer at most `K - j'`, so it is not in `Ω_{K-i-1}`
      have hlay := layer_le_of_towerIndex_mem_retainedBonds hΩ hc'' (Or.inl rfl)
      have hmem := mem_pred_of_towerIndex_mem_pair hΩ hϱ hj1 (by omega)
        ((mem_retainedBonds).1 c.2).1 hr₁' (Or.inl rfl) hr₁
      have hx0 := hΩ.antitone_le (Nat.zero_le _) (by omega) hmem
      have := (hΩ.mem_iff_le_layer (by omega) hx0).1 hmem
      omega
    · rfl
  · rfl

/-- **The flat mixed right inverse** (RS18 (R5.12)): for separation `ϱ ≥ L + d + 1`, `R = J (I - E)`
is a right inverse of the derivative at the flat field of the constraint family of the retained
bonds, `Q R = (I + E)(I - E) = I`. -/
theorem fderiv_structureLogC_structureRightInverseC (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) + Fintype.card ι + 1 ≤ ϱ) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) 0
      (structureRightInverseC A L N K (retainedBonds L N K Ω) b) = b := by
  have hQJ (x : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
      fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) 0
        (structureFaceFieldC A L N K (retainedBonds L N K Ω) x) =
        structureFaceDefectC A L N K (retainedBonds L N K Ω) x + x :=
    (sub_add_cancel _ _).symm
  rw [structureRightInverseC, structureFaceFieldC_sub, map_sub, hQJ, hQJ,
    structureFaceDefectC_structureFaceDefectC hΩ hϱ]
  abel

/-- **The flat mixed right inverse on the maximal domains**: for `X` a union of cubes of side `M`
and `ϱ ≥ L + d + 1`, every truncation of the maximal domain sequence of `X` (`maximalDomains`,
the domains of CMP 109 condition (iv), p. 262) has the right inverse `R = J (I - E)`. -/
theorem fderiv_structureLogC_maximalDomains_structureRightInverseC
    (hϱ : (L : ℝ) + Fintype.card ι + 1 ≤ ϱ) {X : Finset (ι → ZMod (towerSize L N K))}
    (hX : ∀ x y : ι → ZMod (towerSize L N K),
      (∀ μ, (x μ).val / (M * L ^ 0) = (y μ).val / (M * L ^ 0)) → x ∈ X → y ∈ X)
    (n : ℕ) (b : (j : Fin (K + 1)) →
      retainedBonds L N K (LargeField.truncatedDomains (maximalDomains L N M ϱ X) n) j → A) :
    fderiv ℂ (structureLogC A L N K
        (retainedBonds L N K (LargeField.truncatedDomains (maximalDomains L N M ϱ X) n))) 0
      (structureRightInverseC A L N K
        (retainedBonds L N K (LargeField.truncatedDomains (maximalDomains L N M ϱ X) n)) b) =
      b := by
  have hϱ0 : 0 ≤ ϱ := by
    have : (0 : ℝ) ≤ L + Fintype.card ι + 1 := by positivity
    linarith
  exact fderiv_structureLogC_structureRightInverseC (LargeField.isDomainSequence_truncatedDomains
    (isDomainSequence_maximalDomains hϱ0 hX) n) hϱ b

end Mixed

end LatticeGauge
