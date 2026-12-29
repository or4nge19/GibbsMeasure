/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplex
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageLocality

/-!
# Locality of the continued source chart

T. Bałaban, CMP 98 (1985), 17, (63), (89)–(91), (105); CMP 99 (1985), 389, (1.23), (3.13): the
continued source chart `towerNewCoordC` (`NewAverageComplex`) on a link `c` of level `i` reads the
background and the field only on the fine links of the union of the two blocks `B^{K-i}(c₋)`,
`B^{K-i}(c₊)` of `c` (the blocks of CMP 99a (1.23); the remark after (1.26), "the result is
local").

* `stepNewAverageUnits_apply_congr`: one step of the new averages reads the links of the block
  average of its link (`blockAverageReadLinks`) and the contours of the relative logarithmic
  averages from the centres of both end blocks.
* `towerNewAverageUnits_apply_congr`, `towerNewCoordC_apply_congr`: along the tower, on a family of
  link sets closed under these reads (the root tower is `levelFieldN_apply_congr`).
* `towerBlockPairLinks` (data), `towerBlockPairLinks_closed`: the links of level `j` of the two
  end blocks of `c`, closed under the reads of one step for a contour choice.
* `towerNewCoordC_apply_congr_of_towerIndex` (**the read region**): for a contour choice, the
  chart on `c` depends only on the background and the field on the fine links whose two end points
  lie in the union of the blocks of level `i` of `c₋` and `c₊`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### One step -/

section Step

variable (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ}

/-- **One step of the new averages reads only its links**: the links of the block average of `c`
and the chosen contours from the centres of the blocks of both end points of `c`. -/
theorem stepNewAverageUnits_apply_congr {V₀ V₀' V V' : LatticeLink (ι → ZMod (L * M)) ι → Aˣ}
    {c : LatticeLink (ι → ZMod M) ι} (hV : ∀ l ∈ blockAverageReadLinks L M c, V l = V' l)
    (hrel : ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L,
      ∀ Γ ∈ F n, ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) Γ,
        V₀ l = V₀' l ∧ V l = V' l) :
    stepNewAverageUnits F L M V₀ V c = stepNewAverageUnits F L M V₀' V' c := by
  have hR (z : ι → ZMod M) (hz : z = c.site ∨ z = c.target (Pi.single · 1)) :
      relativeLogAverageUnits (Pi.single · 1) F L V₀ V (torusBlockCenter L M z) =
        relativeLogAverageUnits (Pi.single · 1) F L V₀' V' (torusBlockCenter L M z) := by
    unfold relativeLogAverageUnits contourAverage
    refine Finset.sum_congr rfl fun n hn ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦ ?_)
    dsimp only
    rw [pathHolonomy_congr fun l hl ↦ (hrel z hz n hn Γ hΓ l hl).2,
      pathHolonomy_congr fun l hl ↦ (hrel z hz n hn Γ hΓ l hl).1]
  have hM : unitBlockAverage (Pi.single · 1) L V (torusBlockCenter L M c.site) c.dir =
      unitBlockAverage (Pi.single · 1) L V' (torusBlockCenter L M c.site) c.dir := by
    unfold unitBlockAverage
    rw [pathHolonomy_congr fun l hl ↦ hV l (Or.inl hl)]
    congr 2
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [pathHolonomy_congr fun l hl ↦ hV l (Or.inr ⟨t, ht, hl⟩)]
  unfold stepNewAverageUnits
  rw [hR _ (Or.inl rfl), hR _ (Or.inr rfl), hM]

end Step

/-! ### Along the tower -/

section Tower

variable {L N K : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))

/-- **The new averages read only a family of links closed under the reads of one step**: the
links of the block averages and the chosen contours from the centres of both end blocks. -/
theorem towerNewAverageUnits_apply_congr
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j,
      (∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) ∧
      ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ,
          l ∈ S (j + 1))
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {W W' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ}
    (hU : ∀ l ∈ S K, U l = U' l) (hW : ∀ l ∈ S K, W l = W' l) {i : ℕ} (hi : i ≤ K) :
    ∀ c ∈ S i, towerNewAverageUnits F U W i c = towerNewAverageUnits F U' W' i c := by
  induction hi using Nat.decreasingInduction with
  | self => simpa only [towerNewAverageUnits_self] using hW
  | of_succ i hiK ih =>
    intro c hc
    rw [towerNewAverageUnits_of_lt F U W hiK, towerNewAverageUnits_of_lt F U' W' hiK]
    refine stepNewAverageUnits_apply_congr F (fun l hl ↦ ih l ((hS i hiK c hc).1 l hl))
      fun z hz n hn Γ hΓ l hl ↦ ⟨?_, ih l ((hS i hiK c hc).2 z hz n hn Γ hΓ l hl)⟩
    exact congrArg Unitary.toUnits (levelFieldN_apply_congr (i := i + 1)
      (fun j hj c' hc' ↦ (hS j hj c' hc').1) hU (by omega) l
      ((hS i hiK c hc).2 z hz n hn Γ hΓ l hl))

/-- **The continued source chart reads only a family of links closed under the reads of one
step** (`towerNewAverageUnits_apply_congr`, `levelFieldN_apply_congr`). -/
theorem towerNewCoordC_apply_congr
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j,
      (∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) ∧
      ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ,
          l ∈ S (j + 1))
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {Z Z' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A}
    (hU : ∀ l ∈ S K, U l = U' l) (hZ : ∀ l ∈ S K, Z l = Z' l) {i : ℕ} (hi : i ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hc : c ∈ S i) :
    towerNewCoordC F U i Z c = towerNewCoordC F U' i Z' c := by
  have hW : ∀ l ∈ S K, (expField Z * (Unitary.toUnits ∘ U)) l =
      (expField Z' * (Unitary.toUnits ∘ U')) l := fun l hl ↦ by
    simp only [Pi.mul_apply, Function.comp_apply, expField, hZ l hl, hU l hl]
  unfold towerNewCoordC
  rw [towerNewAverageUnits_apply_congr F hS hU hW hi c hc,
    levelFieldN_apply_congr (fun j hj c' hc' ↦ (hS j hj c' hc').1) hU hi c hc]

variable [NeZero L] [NeZero N]

variable (L N) in
/-- **The links of the two end blocks of a link `c` of level `i`, at a level `j ≥ i`**: the links
of level `j` whose two end points lie in the union of the blocks of level `i` of `c₋` and `c₊`
(the blocks `B^{j-i}(c₋)`, `B^{j-i}(c₊)` of CMP 99a (1.23); their union, as in the remark after
CMP 99a (1.26)). -/
def towerBlockPairLinks {i : ℕ} (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (j : ℕ) :
    Set (LatticeLink (ι → ZMod (towerSize L N j)) ι) :=
  {l | i ≤ j ∧
    (towerIndex L N j i l.site = c.site ∨ towerIndex L N j i l.site = c.target (Pi.single · 1)) ∧
    (towerIndex L N j i (l.target (Pi.single · 1)) = c.site ∨
      towerIndex L N j i (l.target (Pi.single · 1)) = c.target (Pi.single · 1))}

omit [Fintype ι] in
/-- **Witness**: `c` is a link of its two end blocks. -/
theorem mem_towerBlockPairLinks_self {i : ℕ} (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    c ∈ towerBlockPairLinks L N c i :=
  ⟨le_rfl, Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩

/-- **The links of the two end blocks are closed under the reads of one step** of the new
averages, for a contour choice: the block averages read the two end blocks
(`torusBlockIndex_mem_of_mem_blockAverageReadLinks`), the contours from a block centre stay in
its block (`torusBlockIndex_of_mem_pathLinks_axialWord`), and the blocks are nested
(`towerIndex_succ_eq_towerIndex_torusBlockIndex`). -/
theorem towerBlockPairLinks_closed (hF : IsContourChoice F) {i : ℕ}
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (j : ℕ) :
    ∀ c' ∈ towerBlockPairLinks L N c j,
      (∀ l ∈ blockAverageReadLinks L (towerSize L N j) c', l ∈ towerBlockPairLinks L N c (j + 1)) ∧
      ∀ z, (z = c'.site ∨ z = c'.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ,
          l ∈ towerBlockPairLinks L N c (j + 1) := by
  let B : (ι → ZMod (towerSize L N i)) → Prop := fun x ↦
    x = c.site ∨ x = c.target (Pi.single · 1)
  -- a fine site in the block of level `j` of an end point of `c'` is in `B`
  have hstep : ∀ c' ∈ towerBlockPairLinks L N c j,
      ∀ y : ι → ZMod (towerSize L N (j + 1)),
        (torusBlockIndex L (towerSize L N j) y = c'.site ∨
          torusBlockIndex L (towerSize L N j) y = c'.target (Pi.single · 1)) →
        B (towerIndex L N (j + 1) i y) := by
    intro c' hc' y hy
    rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hc'.1]
    rcases hy with hy | hy
    · rw [hy]; exact hc'.2.1
    · rw [hy]; exact hc'.2.2
  intro c' hc'
  refine ⟨fun l hl ↦ ?_, fun z hz n hn Γ hΓ l hl ↦ ?_⟩
  · have hidx := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
    exact ⟨hc'.1.trans (Nat.le_succ j), hstep c' hc' _ hidx.1, hstep c' hc' _ hidx.2⟩
  · obtain ⟨o, ho, _, rfl⟩ := mem_contourFamily.1 ((hF n).2 hΓ)
    have hb := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
    have hz' : ∀ y : ι → ZMod (L * towerSize L N j),
        torusBlockIndex L (towerSize L N j) y = z →
        (torusBlockIndex L (towerSize L N j) y = c'.site ∨
          torusBlockIndex L (towerSize L N j) y = c'.target (Pi.single · 1)) := by
      intro y hy
      rw [hy]
      exact hz
    exact ⟨hc'.1.trans (Nat.le_succ j), hstep c' hc' _ (hz' _ hb.1), hstep c' hc' _ (hz' _ hb.2)⟩

/-- **The read region of the continued source chart** (the remark after CMP 99a (1.26)): for a
contour choice, the chart on a link `c` of level `i ≤ K` depends only on the background and the
field on the fine links whose two end points lie in the union of the blocks of level `i` of the
end points of `c` (each block of side `L^{K-i}`; `towerBlockPairLinks`,
`towerBlockPairLinks_closed`). -/
theorem towerNewCoordC_apply_congr_of_towerIndex (hF : IsContourChoice F)
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {Z Z' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.target (Pi.single · 1)) →
      (towerIndex L N K i (l.target (Pi.single · 1)) = c.site ∨
        towerIndex L N K i (l.target (Pi.single · 1)) = c.target (Pi.single · 1)) →
      U l = U' l ∧ Z l = Z' l) :
    towerNewCoordC F U i Z c = towerNewCoordC F U' i Z' c :=
  towerNewCoordC_apply_congr F (fun j _ ↦ towerBlockPairLinks_closed F hF c j)
    (fun l hl ↦ (h l hl.2.1 hl.2.2).1) (fun l hl ↦ (h l hl.2.1 hl.2.2).2) hi
    (mem_towerBlockPairLinks_self c)

end Tower

end LatticeGauge
