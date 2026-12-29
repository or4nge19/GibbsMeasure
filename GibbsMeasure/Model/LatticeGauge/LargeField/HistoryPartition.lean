/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryMeasures
public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstructionConstants

/-!
# Exactly one history passes

`YM3/YM3_main.tex` (upstream `5d883a6`), Prop II-5-46 (L33846–33872), partition clause
`#{h ∈ ℋ_k : 𝟏_h(U) = 1} = 1` (L33848–33850), with its proof (L33955–34003).

* `mem_cubeNbhd_singleton_of_torusSupDist_le`, `cellsTouch_cubeIndex_of_torusSupDist_le`,
  `mem_cubeInterior_and_notMem_of_cellsTouch`: the grid facts of L33977–33981 ("touching means
  that each index differs by at most one").
* `ConstructionData.coarseCell_levelEmbedN`: the coarse cell of the bare site of a level-`k` site
  is its level cell.
* `ConstructionData.collar_subset_unexploredBonds`, `exploredBondSet_subset_unexploredBonds`:
  **eq:history-explored-small** `E^T ⊆ 𝔘(R)` (L33955–33975): every explored collar bond lies in a
  passed cube test.
* `passedOutcome`, `passingStage`: the outcome of a step and the history passed by a bare field
  (L33983–34003); `passedOutcome_mem`: it is admissible and passes its step.
* `exists_isHistory_mem_historyEvent`, `existsUnique_isHistory_mem_historyEvent`,
  `ncard_passedHistories_eq_one`: **`#{h ∈ ℋ_k : 𝟏_h(U) = 1} = 1`** at the source's standing data
  (`coarseSide_dvd_towerSize`: eq:history-standing tiles the torus; witness
  `standing_const_exp_one`).
* `densityTestOn`: `χ_t(Ω_t)`, never defined in the source (reconstructed, YM3-HIST-GAPS 1);
  `outcomeEvent_subset_densityTestOn`, `historyEvent_subset_densityTestOn`: `χ_k(Ω_k) = 1` on the
  selected history (L60676–60678).
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

/-! ### Grid facts -/

section Grid

variable {ι : Type*} {m : ℕ}

/-- **A site within sup distance `r` lies in the `r`-layer neighbourhood**: on the torus
`(ℤ/m)^ι`, `|z - y|_∞ ≤ r` gives `z ∈ {y}^{∼r}`. -/
theorem mem_cubeNbhd_singleton_of_torusSupDist_le [Fintype ι] {z y : ι → ZMod m} {r : ℕ}
    (h : ZMod.torusSupDist z y ≤ r) : z ∈ cubeNbhd r ({y} : Set (ι → ZMod m)) := by
  refine ⟨fun μ ↦ (y μ - z μ).valMinAbs, fun μ ↦ ?_, ?_⟩
  · have hμ := ZMod.natAbs_valMinAbs_le_torusSupDist y z μ
    rw [ZMod.torusSupDist_comm] at hμ
    change |(y μ - z μ).valMinAbs| ≤ (r : ℤ)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hμ.trans h
  · rw [Set.mem_singleton_iff]
    funext μ
    simp [ZMod.coe_valMinAbs]

/-- **Sites within one cell side lie in touching cells** (YM3_main.tex L33961–33963,
L33977–33979: "in centered cube coordinates, touching means that each index differs by at most
one"): on a torus tiled by cubes of side `ℓ`, sites at sup distance at most `ℓ` lie in touching
cubes. -/
theorem cellsTouch_cubeIndex_of_torusSupDist_le [Fintype ι] {ℓ Nc : ℕ} [NeZero m] (hm : m = ℓ * Nc)
    {z y : ι → ZMod m} (h : ZMod.torusSupDist z y ≤ ℓ) :
    CellsTouch (cubeIndex ℓ Nc y) (cubeIndex ℓ Nc z) := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne m (by rw [hm, h0, zero_mul])
  have h1 := cubeIndex_image_cubeNbhd_subset hℓ hm ℓ {y}
    ⟨z, mem_cubeNbhd_singleton_of_torusSupDist_le h, rfl⟩
  rw [Set.image_singleton] at h1
  have h2 : (ℓ + ℓ - 1) / ℓ ≤ 1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hℓ).2 (by omega))
  exact cellsTouch_iff_mem_cubeNbhd_one.2 (cubeNbhd_mono_left h2 _ h1)

/-- **A cell touching the remaining region of a stage lies in `Ω^{∼-1}` outside the stage cubes**
(YM3_main.tex L33957–33960: "This cube belongs to `Ω_t^{∼-1}` and not to `𝖱_n`: otherwise its
touching cube would be in `(Ω_tᶜ)^{∼2} ∪ 𝖱_n^∼`"): if `c′ ∉ Z[S] = (Ωᶜ)^{∼2} ∪ S^∼` and `c`
touches `c′`, then `c ∈ Ω^{∼-1}` and `c ∉ S`. -/
theorem mem_cubeInterior_and_notMem_of_cellsTouch {N : ℕ} {Ωc S : Set (ι → ZMod N)}
    {c c' : ι → ZMod N} (hc' : c' ∉ stageRegion Ωc S) (h : CellsTouch c' c) :
    c ∈ cubeInterior 1 Ωcᶜ ∧ c ∉ S := by
  have hc : c' ∈ cubeNbhd 1 ({c} : Set (ι → ZMod N)) := cellsTouch_iff_mem_cubeNbhd_one.1 h.symm
  refine ⟨fun t ht hct ↦ hc' (Or.inl ?_), fun hcS ↦ hc' (Or.inr
    (cubeNbhd_mono 1 (singleton_subset_iff.2 hcS) hc))⟩
  have h2 : c' ∈ cubeNbhd 1 (cubeNbhd 1 Ωc) :=
    cubeNbhd_mono 1 (singleton_subset_iff.2 (show c ∈ cubeNbhd 1 Ωc from ⟨t, ht, hct⟩)) hc
  rw [cubeNbhd_cubeNbhd] at h2
  exact h2

end Grid

namespace ConstructionData

/-! ### The admitted constants -/

section Constants

variable {ι n : Type*} (D : ConstructionData ι n) (x : ℕ → ℝ)

/-- **The test partition refines `𝒫_t` at the admitted constants** (YM3_main.tex L33580–33582:
"The bounds above ensure that all these are standard torus partitions and that the test
partition refines `𝒫_t`"): `L M₂ ∣ M` from `M ≥ L⁴ M₁`, `M₂ = L² M₁` (powers of `L ≥ 13`). -/
theorem HistoryAdmission.dvd_M (hD : D.HistoryAdmission) : D.L * D.M₂ ∣ D.M := by
  have hL : 1 < D.L := by linarith [hD.thirteen_le_L]
  have hle : D.L ^ (4 + D.m₁') ≤ D.L ^ D.m' := by
    rw [pow_add, ← M_eq]
    exact hD.M₁_le_M
  have hexp : 4 + D.m₁' ≤ D.m' := (Nat.pow_le_pow_iff_right hL).1 hle
  rw [M₂_eq, M_eq, ← mul_assoc, ← pow_succ', ← pow_add]
  exact pow_dvd_pow D.L (by omega)

/-- **The rim width is at most the coarse side** `ϖ_T ≤ W_t = L M Ř_t` (from `M ≥ ϖ_T`,
L33544; the source's `ϖ_T + 1 < W_t`, L33970–33971). -/
theorem HistoryAdmission.ϖT_le_levelCellSide [NeZero D.L] (hD : D.HistoryAdmission) (t : ℕ) :
    D.ϖT ≤ D.L * D.M * D.cellLength x t := by
  have h1 : 1 ≤ D.L := NeZero.one_le
  have h2 : 1 ≤ D.cellLength x t := by
    rw [cellLength_eq_pow]
    exact Nat.one_le_pow _ _ (NeZero.pos D.L)
  calc D.ϖT ≤ D.M := hD.ϖT_le_M
    _ = 1 * D.M * 1 := by ring
    _ ≤ D.L * D.M * D.cellLength x t := by gcongr

end Constants

/-! ### The cells of the level sites -/

section Cells

variable {ι n : Type*} (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **The coarse cell of the bare site of a level-`k` site is its level cell** (`k ≤ K`): the
iterated block centre `levelEmbedN` of `z` lies in the block of `z` (`towerIndex_levelEmbedN`),
and the cells of `𝒫_{k+1}` in bare units are unions of these blocks (`cubeIndex_cubeIndex`). -/
theorem coarseCell_levelEmbedN {k : ℕ} (hk : k ≤ K) (z : ι → ZMod (towerSize D.L N (K - k))) :
    D.coarseCell x (towerSize D.L N K) (k + 1) (levelEmbedN D.L N K (K - k) z) =
      D.levelCell x N K k z := by
  have htow : towerIndex (ι := ι) D.L N K (K - k) =
      cubeIndex (D.L ^ k) (towerSize D.L N (K - k)) := by
    funext y μ
    simp only [towerIndex, cubeIndex, Nat.sub_sub_self hk]
  have hm : towerSize D.L N K ≤ D.L ^ k * towerSize D.L N (K - k) := le_of_eq (by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk])
  have e : D.M * D.cellLength x (k + 1) * D.L ^ (k + 1) =
      D.L ^ k * (D.L * D.M * D.cellLength x (k + 1)) := by ring
  simp only [coarseCell, physicalCell, levelCell]
  rw [e, ← cubeIndex_cubeIndex hm, ← htow, towerIndex_levelEmbedN (Nat.sub_le K k)]

omit [NeZero N] in
/-- **The coarse side of a step at level `k`**: when the cells of `𝒫_{k+1}` tile the bare torus
(`M Ř_{k+1} L^{k+1} ∣ L^K N`, the standing assumption eq:history-standing, L33561–33564) the
level-`k` torus is `W_{k+1} = L M Ř_{k+1}` times the torus of cells (`k < K`). -/
theorem towerSize_sub_eq_levelCellSide_mul {k : ℕ} (hk : k < K)
    (hn : D.M * D.cellLength x (k + 1) * D.L ^ (k + 1) ∣ towerSize D.L N K) :
    towerSize D.L N (K - k) = D.L * D.M * D.cellLength x (k + 1) *
      cubeCount (towerSize D.L N K) (D.M * D.cellLength x (k + 1)) D.L (k + 1) := by
  have hT : D.L ^ k * towerSize D.L N (K - k) = towerSize D.L N K := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk.le]
  have hpos : 0 < D.L ^ k := pow_pos (NeZero.pos D.L) k
  obtain ⟨C, hC⟩ : ∃ C, cubeCount (towerSize D.L N K) (D.M * D.cellLength x (k + 1)) D.L
      (k + 1) = C := ⟨_, rfl⟩
  have hc : towerSize D.L N K = D.M * D.cellLength x (k + 1) * D.L ^ (k + 1) * C := by
    rw [← hC, cubeCount, Nat.mul_div_cancel' hn]
  rw [hC]
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [hT, hc]
  ring

end Cells

/-! ### The explored collar bonds lie in passed cube tests -/

section Explored

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι n) (x : ℕ → ℝ)
  (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **eq:history-explored-small at one stage** (YM3_main.tex L33955–33975): at a stage of the
exploration of step `t = k + 1` whose cubes `S` contain the hull `R′` of the failed bond-cube test
cubes, every collar bond of the remaining region `Λ^{[n]} = Z[S]ᶜ` lies in `𝔘(R)`. An endpoint `z`
of a collar bond `b` is within `ϖ_T ≤ W_t` of an inner bond of `Λ^{[n]}`, so its coarse cube
touches `Λ^{[n]}`; that cube is in `Ω_t^{∼-1}` and not in `S ⊇ R′`; the test cube of `z` is
therefore a test cube of `Ω_t^{∼-1}` outside `R`, and `b`, a nonpivot bond at `z`, is one of its
tested bonds. At the admitted constants, `k < K`, and the standing assumption that the cells of
`𝒫_{k+1}` tile the bare torus. -/
theorem collar_subset_unexploredBonds (hD : D.HistoryAdmission) {k : ℕ} (hk : k < K)
    (hn : D.M * D.cellLength x (k + 1) * D.L ^ (k + 1) ∣ towerSize D.L N K)
    (h : D.HistoryRecord x N K) {S : Set (D.HistoryCell x N K (k + 1))}
    (hS : D.testHull x N K k (h.outcome k).failedR ⊆ S) :
    D.stepCollar x N K k (D.historyRegions x N K h k).1
        (stageRegion (D.historyRegions x N K h k).1 S)ᶜ ⊆ D.unexploredBonds x N K h k := by
  intro b hb
  obtain ⟨hbX, -, b', hb', hbb'⟩ := hb
  rw [linkDist_eq] at hbb'
  obtain ⟨z, hz, y, hy, hzy⟩ := ZMod.exists_eq_setTorusSupDist (A := linkEnds b)
    (B := linkEnds b') ⟨_, site_mem_linkEnds b⟩ ⟨_, site_mem_linkEnds b'⟩
  have hzy' : ZMod.torusSupDist z y ≤ D.L * D.M * D.cellLength x (k + 1) := by
    have : ZMod.setTorusSupDist (linkEnds b) (linkEnds b') ≤ D.ϖT := by exact_mod_cast hbb'
    rw [hzy] at this
    exact this.trans (hD.ϖT_le_levelCellSide D x (k + 1))
  have hyΛ : D.levelCell x N K k y ∉ stageRegion (D.historyRegions x N K h k).1 S :=
    hb'.2 y hy
  have htouch := cellsTouch_cubeIndex_of_torusSupDist_le
    (D.towerSize_sub_eq_levelCellSide_mul x N K hk hn) hzy'
  obtain ⟨hcΩ, hcS⟩ := mem_cubeInterior_and_notMem_of_cellsTouch hyΛ htouch
  have hcw := D.coarseCell_levelEmbedN x N K hk.le z
  have hn' : D.L * D.M₂ * D.cellLength x (k + 1) * D.L ^ (k + 1) ∣ towerSize D.L N K :=
    (mul_dvd_mul_right (mul_dvd_mul_right (hD.dvd_M D) _) _).trans hn
  have hcomp := congrFun (D.coarseCell_eq_comp_densityCube x (hD.dvd_M D) hn')
    (levelEmbedN D.L N K (K - k) z)
  refine mem_iUnion₂.2 ⟨D.densityCube x (towerSize D.L N K) (k + 1)
    (levelEmbedN D.L N K (K - k) z), ⟨?_, ?_⟩, ⟨z, hz, ?_⟩, hbX.2⟩
  · rw [D.partitionCellsIn_densityCube_eq x (hD.dvd_M D) hn', mem_preimage]
    have e : cubeIndex (D.M / (D.L * D.M₂)) _ (D.densityCube x (towerSize D.L N K) (k + 1)
        (levelEmbedN D.L N K (K - k) z)) = D.levelCell x N K k z := hcomp.symm.trans hcw
    rw [e]
    exact hcΩ
  · intro hq
    exact hcS (hS ⟨_, hq, hcw⟩)
  · exact D.preimage_densityCube_subset_densityNbhd x _ _ 2 _ rfl

/-- **eq:history-explored-small** `E^T ⊆ 𝔘(R)` (YM3_main.tex L33955–33975): for every answer, the
bonds explored by the exploration of step `t = k + 1` from the hull `R′` of the failed bond-cube
test cubes lie in the bonds `𝔘(R)` of the passed cube tests of `Ω_t^{∼-1}` — at the admitted
constants, `k < K`, and the standing assumption that the cells of `𝒫_{k+1}` tile the bare torus
(eq:history-standing, L33561–33564). The stage cubes contain `R′` (`𝖱_n ⊇ 𝖱_0 = R′`). -/
theorem exploredBondSet_subset_unexploredBonds (hD : D.HistoryAdmission) {k : ℕ} (hk : k < K)
    (hn : D.M * D.cellLength x (k + 1) * D.L ^ (k + 1) ∣ towerSize D.L N K)
    (h : D.HistoryRecord x N K) (Ia : Set (D.HistoryBond N K k))
    (Ra : Set (D.HistoryCell x N K (k + 1))) :
    exploredBondSet (D.stepCollar x N K k (D.historyRegions x N K h k).1)
        (D.stepRim x N K k (D.historyRegions x N K h k).1)
        (D.stepHit x N K k (D.historyRegions x N K h k).1) (D.historyRegions x N K h k).1
        (D.testHull x N K k (h.outcome k).failedR) Ia Ra ⊆ D.unexploredBonds x N K h k := by
  intro b hb
  obtain ⟨m, -, hbm⟩ := mem_iUnion₂.1 hb
  refine D.collar_subset_unexploredBonds x N K hD hk hn h (fun c hc ↦ ?_) hbm.1
  rw [explorationState_fst, creationCubes_eq]
  exact Or.inl hc

end Explored

/-! ### The history passed by a field -/

section Passing

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **A record with the outcome of step `j + 1` replaced** by `o`. -/
def HistoryRecord.updateOutcome {D : ConstructionData ι n} {x : ℕ → ℝ} {N K : ℕ}
    (h : D.HistoryRecord x N K) (j : ℕ)
    (o : StepOutcome (D.HistoryCube x N K (j + 1)) (D.HistoryCell x N K (j + 1))
      (D.HistoryBond N K j)) : D.HistoryRecord x N K :=
  ⟨h.bare, Function.update h.outcome j o⟩

/-- **The outcome of step `j + 1` passed by a bare field** (proof of Prop II-5-46, L33983–33993:
"Fix the fields after the choices of `P_t, Q_t`. Run II-4-11 with `R` the failed cube set"):
given the earlier outcomes of `h`, `P_t` is the set of failed `P`-tests in their selection domain
(L33656–33658), `Q_t` that of the failed `Q`-tests in `B(P_t″)^{∼-1}` (L33668–33669), `R` the
failed bond-cube test cubes of `Ω_t^{∼-1}` (L33732–33734), and `(I, 𝖱^lo)` the outcome of the
exploration II-4-11 with the field's answer `I^♮ = {b : χ_b^0 = 0}`, `𝖱^♮ = {c : lo(c) = 0}` (the
source's `I^♮ = {χ_b^1 = 1}` agrees with it on the bonds of passed cube tests, L33994–33997). -/
noncomputable def passedOutcome (h : D.HistoryRecord x N K) (j : ℕ)
    (U : LevelField ι n D.L N K) :
    StepOutcome (D.HistoryCube x N K (j + 1)) (D.HistoryCell x N K (j + 1))
      (D.HistoryBond N K j) :=
  let P := {q | q ∈ D.selectionP x N K h j ∧ U ∉ D.testPPass x N K j q}
  let Q := {q | q ∈ partitionCellsIn (D.densityCube x (towerSize D.L N K) (j + 1))
      (D.coarseCell x (towerSize D.L N K) (j + 1))
      (cubeInterior 1 (D.gaugeRegion x N K (h.updateOutcome j ⟨P, ∅, ∅, ∅, ∅⟩) j)) ∧
    U ∉ D.testQPass x N K j q}
  let h₂ := h.updateOutcome j ⟨P, Q, ∅, ∅, ∅⟩
  let R := {q | q ∈ partitionCellsIn (D.densityCube x (towerSize D.L N K) (j + 1))
      (D.coarseCell x (towerSize D.L N K) (j + 1)) (cubeInterior 1 (D.historyDomain x N K h₂ j)) ∧
    U ∉ D.cubeBondPass x N K h₂ j q}
  let Ωc := (D.historyRegions x N K h₂ j).1
  let Ia := {b | U ∉ D.bondPass x N K h₂ j b (D.collarThreshold (Real.sqrt (x j))⁻¹)}
  let Ra := {c | U ∉ D.rimPass x N K h₂ j c}
  ⟨P, Q, R,
    explorationBonds (D.stepCollar x N K j Ωc) (D.stepRim x N K j Ωc) (D.stepHit x N K j Ωc) Ωc
      (D.testHull x N K j R) Ia Ra,
    explorationRims (D.stepCollar x N K j Ωc) (D.stepRim x N K j Ωc) (D.stepHit x N K j Ωc) Ωc
      (D.testHull x N K j R) Ia Ra⟩

variable {x N K} in
/-- **The passed outcome read at the history** (L33983–33993): at a record with the same `P₀` and
earlier outcomes as `h` and the passed outcome at step `j + 1`, that outcome consists of the
failed tests of the record's own selection domains and the exploration of the field's answer. -/
theorem passedOutcome_spec {h h' : D.HistoryRecord x N K} {j : ℕ} {U : LevelField ι n D.L N K}
    (hb : h'.bare = h.bare) (ho : ∀ i < j, h'.outcome i = h.outcome i)
    (hj : h'.outcome j = D.passedOutcome x N K h j U) :
    (h'.outcome j).failedP = {q | q ∈ D.selectionP x N K h' j ∧ U ∉ D.testPPass x N K j q} ∧
    (h'.outcome j).failedQ = {q | q ∈ partitionCellsIn
        (D.densityCube x (towerSize D.L N K) (j + 1)) (D.coarseCell x (towerSize D.L N K) (j + 1))
        (cubeInterior 1 (D.gaugeRegion x N K h' j)) ∧ U ∉ D.testQPass x N K j q} ∧
    (h'.outcome j).failedR = {q | q ∈ partitionCellsIn
        (D.densityCube x (towerSize D.L N K) (j + 1)) (D.coarseCell x (towerSize D.L N K) (j + 1))
        (cubeInterior 1 (D.historyDomain x N K h' j)) ∧ U ∉ D.cubeBondPass x N K h' j q} ∧
    (h'.outcome j).bonds = explorationBonds
        (D.stepCollar x N K j (D.historyRegions x N K h' j).1)
        (D.stepRim x N K j (D.historyRegions x N K h' j).1)
        (D.stepHit x N K j (D.historyRegions x N K h' j).1) (D.historyRegions x N K h' j).1
        (D.testHull x N K j (h'.outcome j).failedR)
        {b | U ∉ D.bondPass x N K h' j b (D.collarThreshold (Real.sqrt (x j))⁻¹)}
        {c | U ∉ D.rimPass x N K h' j c} ∧
    (h'.outcome j).rims = explorationRims
        (D.stepCollar x N K j (D.historyRegions x N K h' j).1)
        (D.stepRim x N K j (D.historyRegions x N K h' j).1)
        (D.stepHit x N K j (D.historyRegions x N K h' j).1) (D.historyRegions x N K h' j).1
        (D.testHull x N K j (h'.outcome j).failedR)
        {b | U ∉ D.bondPass x N K h' j b (D.collarThreshold (Real.sqrt (x j))⁻¹)}
        {c | U ∉ D.rimPass x N K h' j c} := by
  set P := {q | q ∈ D.selectionP x N K h j ∧ U ∉ D.testPPass x N K j q} with hPdef
  set h₁ := h.updateOutcome j ⟨P, ∅, ∅, ∅, ∅⟩ with hh₁
  set Q := {q | q ∈ partitionCellsIn (D.densityCube x (towerSize D.L N K) (j + 1))
      (D.coarseCell x (towerSize D.L N K) (j + 1)) (cubeInterior 1 (D.gaugeRegion x N K h₁ j)) ∧
    U ∉ D.testQPass x N K j q} with hQdef
  set h₂ := h.updateOutcome j ⟨P, Q, ∅, ∅, ∅⟩ with hh₂
  have eP : (h'.outcome j).failedP = P := by rw [hj]; rfl
  have eQ : (h'.outcome j).failedQ = Q := by rw [hj]; rfl
  have ho₁ : ∀ i < j, h'.outcome i = h₁.outcome i := fun i hi ↦
    (ho i hi).trans (Function.update_of_ne hi.ne _ _).symm
  have ho₂ : ∀ i < j, h'.outcome i = h₂.outcome i := fun i hi ↦
    (ho i hi).trans (Function.update_of_ne hi.ne _ _).symm
  have h₁j : h₁.outcome j = ⟨P, ∅, ∅, ∅, ∅⟩ := Function.update_self _ _ _
  have h₂j : h₂.outcome j = ⟨P, Q, ∅, ∅, ∅⟩ := Function.update_self _ _ _
  have hgauge : D.gaugeRegion x N K h' j = D.gaugeRegion x N K h₁ j :=
    D.gaugeRegion_congr (h' := h₁) hb ho₁ (by rw [eP, h₁j])
  have hfst : (D.historyRegions x N K h' j).1 = (D.historyRegions x N K h₂ j).1 :=
    D.historyRegions_fst_congr (h' := h₂) hb ho₂ (by rw [eP, h₂j]) (by rw [eQ, h₂j])
  have hdom : ∀ m ≤ j, D.historyDomain x N K h' m = D.historyDomain x N K h₂ m := by
    intro m hm
    rcases lt_or_eq_of_le hm with hm | rfl
    · unfold historyDomain
      rw [D.historyRegions_congr (h' := h₂) hb m fun i hi ↦ ho₂ i (by omega)]
    · unfold historyDomain
      rw [hfst]
  refine ⟨by rw [eP, D.selectionP_congr hb ho], by rw [eQ, hgauge], ?_, ?_, ?_⟩
  · rw [hj, hdom j le_rfl, D.cubeBondPass_congr hdom]
    rfl
  · rw [hj, hfst, D.bondPass_congr hdom, D.rimPass_congr hdom]
    rfl
  · rw [hj, hfst, D.bondPass_congr hdom, D.rimPass_congr hdom]
    rfl

variable {x N K} in
/-- **The passed outcome passes its step and is admissible** (proof of Prop II-5-46,
L33983–33997: "Its outcome is admissible. Every factor in II-11-11 for this outcome is one"): at
a record carrying the passed outcome at step `j + 1` (and, at the first step, the failed bare
density cubes as `P₀`), the outcome lies in the selection domains of the step, its exploration
is admissible, and the field passes `𝟏_t(𝗈_t)`. The factors `χ_b^0` on the collar use
eq:history-explored-small (`exploredBondSet_subset_unexploredBonds`): at the admitted constants,
`j < K`, and the cells of `𝒫_{j+1}` tiling the bare torus. -/
theorem passedOutcome_mem (hD : D.HistoryAdmission) {j : ℕ} (hjK : j < K)
    (hn : D.M * D.cellLength x (j + 1) * D.L ^ (j + 1) ∣ towerSize D.L N K)
    {h h' : D.HistoryRecord x N K} {U : LevelField ι n D.L N K}
    (hb : h'.bare = h.bare) (ho : ∀ i < j, h'.outcome i = h.outcome i)
    (hj : h'.outcome j = D.passedOutcome x N K h j U)
    (hbare : j = 0 → h'.bare = {q | q ∈ Set.univ ∧ U ∉ D.barePass x N K q}) :
    ((h'.outcome j).failedP ⊆ D.selectionP x N K h' j ∧
      (h'.outcome j).failedQ ⊆ partitionCellsIn (D.densityCube x (towerSize D.L N K) (j + 1))
        (D.coarseCell x (towerSize D.L N K) (j + 1)) (cubeInterior 1 (D.gaugeRegion x N K h' j)) ∧
      (h'.outcome j).failedR ⊆ partitionCellsIn (D.densityCube x (towerSize D.L N K) (j + 1))
        (D.coarseCell x (towerSize D.L N K) (j + 1))
        (cubeInterior 1 (D.historyDomain x N K h' j)) ∧
      IsAdmissibleOutcome (D.stepCollar x N K j (D.historyRegions x N K h' j).1)
        (D.stepRim x N K j (D.historyRegions x N K h' j).1)
        (D.stepHit x N K j (D.historyRegions x N K h' j).1)
        (D.historyRegions x N K h' j).1 (D.testHull x N K j (h'.outcome j).failedR)
        (h'.outcome j).bonds (h'.outcome j).rims) ∧
      U ∈ D.outcomeEvent x N K h' j := by
  have : NeZero (cubeCount (towerSize D.L N K) (D.M * D.cellLength x (j + 1)) D.L (j + 1)) :=
    ⟨by have := one_le_cubeCount hn; omega⟩
  obtain ⟨eP, eQ, eR, eI, eRlo⟩ := D.passedOutcome_spec hb ho hj
  refine ⟨⟨by rw [eP]; exact fun q hq ↦ hq.1, by rw [eQ]; exact fun q hq ↦ hq.1,
    by rw [eR]; exact fun q hq ↦ hq.1,
    by rw [eI, eRlo]; exact isAdmissibleOutcome_exploration _ _ _ _ _ _ _⟩,
    ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · rw [eP]
    exact mem_selectorEvent_setOf _ _ _
  · rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [ite_eq_left rfl, hbare rfl]
      exact mem_selectorEvent_setOf _ _ _
    · rw [ite_eq_right hpos.ne']
      trivial
  · rw [eQ]
    exact mem_selectorEvent_setOf _ _ _
  · rw [eI, eRlo]
    refine (mem_explorationEvent_exploration _ _ _ _ _ (fun q hq ↦ ?_) (fun b hb ↦ ?_)
      (D.exploredBondSet_subset_unexploredBonds x N K hD hjK hn h' _ _)).2
    · rw [eR] at hq
      exact hq.2
    · obtain ⟨q, ⟨hq, hqR⟩, hbq⟩ := mem_iUnion₂.1 hb
      have hqU : U ∈ D.cubeBondPass x N K h' j q := by
        by_contra hU
        rw [eR] at hqR
        exact hqR ⟨hq, hU⟩
      exact mem_iInter₂.1 hqU b hbq

/-- **The records of the passed history** (proof of Prop II-5-46, L33983–34003: "induction over
the steps gives one history"): `P₀` the failed bare density cubes (L33672–33675), then the
outcome of each step in turn selected by the field `U` (`passedOutcome`). -/
noncomputable def passingStage (U : LevelField ι n D.L N K) : ℕ → D.HistoryRecord x N K
  | 0 => ⟨{q | q ∈ Set.univ ∧ U ∉ D.barePass x N K q}, fun _ ↦ ∅⟩
  | j + 1 => (passingStage U j).updateOutcome j (D.passedOutcome x N K (passingStage U j) j U)

theorem passingStage_bare (U : LevelField ι n D.L N K) :
    ∀ j, (D.passingStage x N K U j).bare = {q | q ∈ Set.univ ∧ U ∉ D.barePass x N K q}
  | 0 => rfl
  | j + 1 => passingStage_bare U j

theorem passingStage_outcome_of_le (U : LevelField ι n D.L N K) :
    ∀ j i, j ≤ i → (D.passingStage x N K U j).outcome i = ∅
  | 0, _, _ => rfl
  | j + 1, i, hji => (Function.update_of_ne (by omega) _ _).trans
      (passingStage_outcome_of_le U j i (by omega))

theorem passingStage_outcome_of_lt (U : LevelField ι n D.L N K) :
    ∀ j i, i < j → (D.passingStage x N K U j).outcome i =
      D.passedOutcome x N K (D.passingStage x N K U i) i U
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, i, hij => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hi | rfl
    · exact (Function.update_of_ne hi.ne _ _).trans (passingStage_outcome_of_lt U j i hi)
    · exact Function.update_self _ _ _

/-- **Some history passes** (YM3_main.tex Prop II-5-46, L33848–33850, the existence half of
`#{h ∈ ℋ_k : 𝟏_h(U) = 1} = 1`; proof L33983–34003): for every bare field `U` the passed history
(`passingStage`) is a history of depth `k` and `𝟏_h(U) = 1` — at the admitted constants, `k ≤ K`,
and the cells of `𝒫_t`, `t ≤ k`, tiling the bare torus (eq:history-standing, L33561–33564). -/
theorem exists_isHistory_mem_historyEvent (hD : D.HistoryAdmission) {k : ℕ} (hk : k ≤ K)
    (hn : ∀ j < k, D.M * D.cellLength x (j + 1) * D.L ^ (j + 1) ∣ towerSize D.L N K)
    (U : LevelField ι n D.L N K) :
    ∃ h, D.IsHistory x N K k h ∧ U ∈ D.historyEvent x N K h k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨⟨∅, fun _ ↦ ∅⟩, D.isHistory_zero_empty x N K, by simp [historyEvent]⟩
  · have key (j : ℕ) (hj : j < k) := D.passedOutcome_mem hD (by omega) (hn j hj)
      (h := D.passingStage x N K U j) (h' := D.passingStage x N K U k) (U := U)
      ((D.passingStage_bare x N K U k).trans (D.passingStage_bare x N K U j).symm)
      (fun i hi ↦ (D.passingStage_outcome_of_lt x N K U k i (by omega)).trans
        (D.passingStage_outcome_of_lt x N K U j i hi).symm)
      (D.passingStage_outcome_of_lt x N K U k j hj) fun _ ↦ D.passingStage_bare x N K U k
    refine ⟨D.passingStage x N K U k, ⟨fun h0 ↦ absurd h0 hk0.ne',
      fun j hj ↦ D.passingStage_outcome_of_le x N K U k j hj, fun j hj ↦ (key j hj).1⟩, ?_⟩
    exact mem_iInter₂.2 fun j hj ↦ (key j (Finset.mem_range.1 hj)).2

/-- **Exactly one history passes** (YM3_main.tex Prop II-5-46, L33848–33850, proof L33980–34003):
for every bare field `U` there is exactly one `h ∈ ℋ_k` with `𝟏_h(U) = 1` — at the admitted
constants, couplings `x_j > 1` (L33545; so `δ_j > 0`), `k ≤ K`, and the cells of `𝒫_t`,
`t ≤ k`, tiling the bare torus. Existence: `exists_isHistory_mem_historyEvent`; uniqueness:
`eq_of_isHistory_of_mem_historyEvent`. -/
theorem existsUnique_isHistory_mem_historyEvent (hD : D.HistoryAdmission) {k : ℕ} (hk : k ≤ K)
    (hx : ∀ j < k, 1 < x j)
    (hn : ∀ j < k, D.M * D.cellLength x (j + 1) * D.L ^ (j + 1) ∣ towerSize D.L N K)
    (U : LevelField ι n D.L N K) :
    ∃! h, D.IsHistory x N K k h ∧ U ∈ D.historyEvent x N K h k := by
  obtain ⟨h, hh⟩ := D.exists_isHistory_mem_historyEvent x N K hD hk hn U
  have hδ (j : ℕ) (hj : j < k) :
      0 ≤ fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x j))⁻¹ := by
    have h1 : 1 < Real.sqrt (x j) := (Real.lt_sqrt zero_le_one).2 (by simpa using hx j hj)
    exact (fluctuationThreshold_pos hD.A₀_pos hD.A₁_pos _ (inv_pos.2 (by linarith))
      (inv_lt_one_of_one_lt₀ h1)).le
  have hcell (j : ℕ) (hj : j < k) :
      NeZero (cubeCount (towerSize D.L N K) (D.M * D.cellLength x (j + 1)) D.L (j + 1)) :=
    ⟨by have := one_le_cubeCount (hn j hj); omega⟩
  exact ⟨h, hh, fun h' hh' ↦ D.eq_of_isHistory_of_mem_historyEvent hδ hcell hh'.1 hh.1 hh'.2 hh.2⟩

/-- **`#{h ∈ ℋ_k : 𝟏_h(U) = 1} = 1`** (YM3_main.tex Prop II-5-46, L33848–33850), at the admitted
constants, couplings `x_j > 1`, `k ≤ K` and the cells of `𝒫_t`, `t ≤ k`, tiling the bare torus
(`existsUnique_isHistory_mem_historyEvent`). -/
theorem ncard_setOf_isHistory_mem_historyEvent (hD : D.HistoryAdmission) {k : ℕ} (hk : k ≤ K)
    (hx : ∀ j < k, 1 < x j)
    (hn : ∀ j < k, D.M * D.cellLength x (j + 1) * D.L ^ (j + 1) ∣ towerSize D.L N K)
    (U : LevelField ι n D.L N K) :
    {h | D.IsHistory x N K k h ∧ U ∈ D.historyEvent x N K h k}.ncard = 1 := by
  obtain ⟨h, hh, huniq⟩ := D.existsUnique_isHistory_mem_historyEvent x N K hD hk hx hn U
  exact Set.ncard_eq_one.2 ⟨h, Set.ext fun h' ↦ ⟨fun hh' ↦ huniq h' hh',
    fun e ↦ (Set.mem_singleton_iff.1 e) ▸ hh⟩⟩

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The standing assumption tiles the bare torus** (YM3_main.tex eq:history-standing,
L33561–33564, on the torus of `2L^{m+K}` sites per axis, L466): `M Ř_j ≤ L^{m+K-j}` gives
`M Ř_j L^j ∣ 2L^{m+K} = L^K N` (`N = 2L^m`; all sides are powers of `L > 1`). -/
theorem coarseSide_dvd_towerSize (hL : 1 < D.L) {m j : ℕ} (hN : N = 2 * D.L ^ m) (hj : j ≤ K)
    (hst : D.M * D.cellLength x j ≤ D.L ^ (m + K - j)) :
    D.M * D.cellLength x j * D.L ^ j ∣ towerSize D.L N K := by
  rw [M_eq, cellLength_eq_pow, ← pow_add] at hst ⊢
  have h1 : D.m' + D.cellExponent x j ≤ m + K - j := (Nat.pow_le_pow_iff_right hL).1 hst
  rw [← pow_add, towerSize_eq, hN]
  exact (pow_dvd_pow D.L (by omega : D.m' + D.cellExponent x j + j ≤ K + m)).trans
    ⟨2, by rw [pow_add]; ring⟩

/-- **Exactly one history passes** (YM3_main.tex Prop II-5-46, L33848–33850: "For every bare
field `U`, `#{h ∈ ℋ_k : 𝟏_h(U) = 1} = 1`"), at the source's standing data of
§history-decomposition: the admitted constants (L33537–33544), couplings `x_0, …, x_K > 1`
(L33545), the bare torus of `2L^{m+K}` sites per axis (L466; `N = 2L^m` in the carrier's tower
`L^K N`) and eq:history-standing `M Ř_j ≤ L^{m+K-j}`, `0 ≤ j ≤ K` (L33561–33564; its bounds
`ε_j, δ_j ≤ 1` are not used), at every depth `k ≤ K`. -/
theorem ncard_passedHistories_eq_one (hD : D.HistoryAdmission) {m : ℕ} (hN : N = 2 * D.L ^ m)
    (hx : ∀ j ≤ K, 1 < x j) (hst : ∀ j ≤ K, D.M * D.cellLength x j ≤ D.L ^ (m + K - j))
    {k : ℕ} (hk : k ≤ K) (U : LevelField ι n D.L N K) :
    {h | D.IsHistory x N K k h ∧ U ∈ D.historyEvent x N K h k}.ncard = 1 :=
  D.ncard_setOf_isHistory_mem_historyEvent x N K hD hk (fun j hj ↦ hx j (by omega))
    (fun j hj ↦ D.coarseSide_dvd_towerSize x N K (by linarith [hD.thirteen_le_L]) hN (by omega)
      (hst (j + 1) (by omega))) U

/-- **The indicators of the histories sum to one** (YM3_main.tex L34008: "The indicators satisfy
`∑_{h∈ℋ_k} 𝟏_h(U) = 1`"; Prop II-5-46): over the finite set `ℋ_k` (`finite_setOf_isHistory`),
exactly one indicator is nonzero (`existsUnique_isHistory_mem_historyEvent`) — at the admitted
constants, couplings `x_j > 1`, `k ≤ K` and the cells of `𝒫_t`, `t ≤ k`, tiling the bare torus. -/
theorem sum_indicator_historyEvent_eq_one (hD : D.HistoryAdmission) {k : ℕ} (hk : k ≤ K)
    (hx : ∀ j < k, 1 < x j)
    (hn : ∀ j < k, D.M * D.cellLength x (j + 1) * D.L ^ (j + 1) ∣ towerSize D.L N K)
    (hfin : {h : D.HistoryRecord x N K | D.IsHistory x N K k h}.Finite)
    (U : LevelField ι n D.L N K) :
    ∑ h ∈ hfin.toFinset,
      (D.historyEvent x N K h k).indicator (1 : LevelField ι n D.L N K → ℝ) U = 1 := by
  obtain ⟨h₀, hh₀, huniq⟩ := D.existsUnique_isHistory_mem_historyEvent x N K hD hk hx hn U
  rw [Finset.sum_eq_single h₀ (fun h hh hne ↦ Set.indicator_of_notMem
      (fun hU ↦ hne (huniq h ⟨hfin.mem_toFinset.1 hh, hU⟩)) _)
    (fun h₀n ↦ absurd (hfin.mem_toFinset.2 hh₀.1) h₀n),
    Set.indicator_of_mem hh₀.2]
  rfl

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero N] in
/-- **Witness of the standing data** of `ncard_passedHistories_eq_one`: the constant couplings
`x_j = e > 1` (so `Ř_j = R(e) = 1`) and `m = m′` satisfy eq:history-standing
`M Ř_j ≤ L^{m+K-j}` for every `j ≤ K` (with `exists_historyAdmission` for the constants). -/
theorem standing_const_exp_one (K : ℕ) :
    (∀ j ≤ K, 1 < (fun _ : ℕ ↦ Real.exp 1) j) ∧
      ∀ j ≤ K, D.M * D.cellLength (fun _ ↦ Real.exp 1) j ≤ D.L ^ (D.m' + K - j) := by
  refine ⟨fun _ _ ↦ Real.one_lt_exp_iff.2 one_pos, fun j hj ↦ ?_⟩
  obtain ⟨i, -, hi⟩ := exists_prefixMin_eq (fun _ : ℕ ↦ Real.exp 1) j
  rw [cellLength_eq_pow, cellExponent, hi]
  simp only [Real.log_exp, one_pow, Nat.ceil_one, Nat.clog_one_right, pow_zero, mul_one, M_eq]
  exact Nat.pow_le_pow_right (NeZero.pos D.L) (by omega)

end Passing

/-! ### The density test of the small-field region (YM3-HIST-GAPS 1) -/

section DensityTest

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **The density test of the small-field region** `χ_t(Ω_t) = ∏_{□′ ⊂ Ω_t} χ_t(□′)`,
`t = j + 1` (YM3_main.tex: used at L46087, L46313–46315, L46446–46447, L60597, L60676–60678,
L62216, L62400–62409, L62848 — II-203-9 (ii) — and L63617, never defined: RECONSTRUCTED,
Divergences YM3-HIST-GAPS 1): the passing set of the density tests `χ_t(□′)` of level `t`
(`testPPass`, eq:history-density-test, L33604–33608) at the test cubes inside `Ω_t`. The
source's uses fix this reading: "Each factor in that test is a passed `P_k`-test of the selected
history" (L60676–60678, `outcomeEvent_subset_densityTestOn`), and "the fifth [list] is
`χ_t(Ω_t)`", the new density tests of the step (L46436–46447). -/
def densityTestOn (h : D.HistoryRecord x N K) (j : ℕ) : Set (LevelField ι n D.L N K) :=
  ⋂ q ∈ partitionCellsIn (D.densityCube x (towerSize D.L N K) (j + 1))
      (D.coarseCell x (towerSize D.L N K) (j + 1)) (D.historyDomain x N K h j),
    D.testPPass x N K j q

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The failed `P`-cubes lie outside `Ω_t`**: `P_t′ ⊂ P_t′^{∼4} ⊂ Ω_tᶜ`
(eq:history-first-domain, eq:history-step-domain). -/
theorem testHull_failedP_subset (h : D.HistoryRecord x N K) :
    ∀ j, D.testHull x N K j (h.outcome j).failedP ⊆ (D.historyRegions x N K h j).1
  | 0 => fun _ hc ↦ Or.inl (Or.inr (subset_cubeNbhd 4 _ hc))
  | _ + 1 => fun _ hc ↦ Or.inl (Or.inr (subset_cubeNbhd 4 _ hc))

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The test cubes inside `Ω_t` are in the selection domain of the `P`-tests**: `Ω_t` lies
outside `Ŷ^{∼8} ⊃ Ŷ^{∼4}` (outside `P_0′^{∼5} ⊃ P_0′^{∼1}` at the first step). -/
theorem partitionCellsIn_historyDomain_subset_selectionP (h : D.HistoryRecord x N K) :
    ∀ j, partitionCellsIn (D.densityCube x (towerSize D.L N K) (j + 1))
      (D.coarseCell x (towerSize D.L N K) (j + 1)) (D.historyDomain x N K h j) ⊆
        D.selectionP x N K h j
  | 0 => partitionCellsIn_mono _ _ (compl_subset_compl.2 fun _ hc ↦
      Or.inr (cubeNbhd_mono_left (by norm_num) _ hc))
  | _ + 1 => partitionCellsIn_mono _ _ (compl_subset_compl.2 fun _ hc ↦
      Or.inr (cubeNbhd_mono_left (by norm_num) _ hc))

/-- **On the outcome event of a step the density test of `Ω_t` passes** (YM3_main.tex
L60676–60678: "At this point `χ_k(Ω_k) = 1`. Each factor in that test is a passed `P_k`-test of
the selected history"): a test cube inside `Ω_t` lies in the selection domain of the `P`-tests
and outside the failed `P_t` (its hull lies in `P_t′^{∼4} ⊂ Ω_tᶜ`), so its test passes wherever
the selector of the step does — at the admitted constants and the cells of `𝒫_t` tiling the bare
torus. -/
theorem outcomeEvent_subset_densityTestOn (hD : D.HistoryAdmission) {j : ℕ}
    (hn : D.M * D.cellLength x (j + 1) * D.L ^ (j + 1) ∣ towerSize D.L N K)
    {h : D.HistoryRecord x N K} (hP : (h.outcome j).failedP ⊆ D.selectionP x N K h j) :
    D.outcomeEvent x N K h j ⊆ D.densityTestOn x N K h j := by
  intro U hU
  obtain ⟨⟨⟨hPe, -⟩, -⟩, -⟩ := hU
  have heq := eq_setOf_of_mem_selectorEvent hP hPe
  refine mem_iInter₂.2 fun q hq ↦ ?_
  by_contra hqU
  have hqP : q ∈ (h.outcome j).failedP := by
    rw [heq]
    exact ⟨D.partitionCellsIn_historyDomain_subset_selectionP x N K h j hq, hqU⟩
  have hn' : D.L * D.M₂ * D.cellLength x (j + 1) * D.L ^ (j + 1) ∣ towerSize D.L N K :=
    (mul_dvd_mul_right (mul_dvd_mul_right (hD.dvd_M D) _) _).trans hn
  obtain ⟨w, hw⟩ := cubeIndex_surjective (ι := ι) (by rw [cubeCount, Nat.mul_div_cancel' hn']) q
  have hw' : D.densityCube x (towerSize D.L N K) (j + 1) w = q := hw
  have h1 : D.coarseCell x (towerSize D.L N K) (j + 1) w ∈ (D.historyRegions x N K h j).1 :=
    D.testHull_failedP_subset x N K h j ⟨w, show _ ∈ _ by rw [mem_preimage, hw']; exact hqP, rfl⟩
  exact hq hw' h1

/-- **`χ_k(Ω_k) = 1` on the selected history** (YM3_main.tex L60676–60678): every step `t ≤ k`
of a history of depth `k` passed by the field passes the density test of its small-field region
(`outcomeEvent_subset_densityTestOn`). -/
theorem historyEvent_subset_densityTestOn (hD : D.HistoryAdmission) {k j : ℕ} (hj : j < k)
    (hn : D.M * D.cellLength x (j + 1) * D.L ^ (j + 1) ∣ towerSize D.L N K)
    {h : D.HistoryRecord x N K} (hh : D.IsHistory x N K k h) :
    D.historyEvent x N K h k ⊆ D.densityTestOn x N K h j := fun _ hU ↦
  D.outcomeEvent_subset_densityTestOn x N K hD hn (hh.2.2 j hj).1
    (mem_iInter₂.1 hU j (Finset.mem_range.2 hj))

end DensityTest

end ConstructionData

end LatticeGauge.LargeField
