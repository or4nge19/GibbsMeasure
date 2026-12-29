/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryScales
public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryCollar
public import GibbsMeasure.Model.LatticeGauge.LargeField.History

/-!
# The outcomes, the histories and their regions

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-decomposition, L33640–33829, at generic
dimension: the geometric part of a history of depth `k`, its admissible set `ℋ_k` and its label
`𝒮(h) = (Ω_j, Λ_j, S_j^pr)_{j ≤ k}`. The tests that select the outcomes and the weights of the
histories read the fields; this file fixes what the outcomes are and which regions they produce.
The bare torus is `(ℤ/L^K N)^ι` (`towerSize L N K`); step `t = k + 1` reads level `k`.

* `partitionHull fine coarse P`, `partitionCellsIn fine coarse Y`: the hull of a set of fine
  cells in a partition ("a prime or a hat denotes the `𝒫_t`-hull", L33585) and the fine cells
  inside a region.
* `StepOutcome`: an outcome `𝗈_t = (P_t, Q_t, Ξ_t)`, `Ξ_t = (R, I, 𝖱^lo)` (L33786, L33821–33823):
  the failed `P`-, `Q`- and bond-cube test cubes, the failed collar bonds and rim cubes.
* `HistoryRecord D x N K`: the failed bare density cubes `P₀` and the outcome of every step
  (`outcome k` is `𝗈_{k+1}`), on the partitions of `D` at the couplings `x`.
* `ConstructionData.levelCell`, `topCell`: the coarse cells of the level-`k` and level-`t` sites;
  `stepBonds`: `𝔛 = Ω_t^{(k)*}` (L33698); `stepOutput`: the exploration output `Z_t` (II-4-27) of a
  step from its small-field complement `Ω_tᶜ` (`𝖪 = Ω_t^{∼-1}`, `Col` at `ϖ_T`, `rim`, `𝖪(·)`,
  L33720–33757), `R′` and the outcome's answer.
* `ConstructionData.historyRegions h k`: `(Ω_{k+1}ᶜ, Z_{k+1})`: at the first step
  `Ω_1 = (Q_1′^{∼2} ∪ P_1′^{∼4} ∪ P_0′^{∼5})ᶜ` (eq:history-first-domain, L33677–33680), at the
  later steps `Ω_t = (Q_t′^{∼2} ∪ P_t′^{∼4} ∪ Ŷ^{∼8})ᶜ` (eq:history-step-domain, L33660–33667,
  the carrier's `HistoryStep.complementOf`), `Y = Λ_kᶜ = Z_k`; then `Z_t` and `Λ_t = Z_tᶜ`.
* `ConstructionData.IsHistory D x N K k h` (`h ∈ ℋ_k`, L33824–33826): every outcome of a step
  `t ≤ k` is selected in its domain — `P_t` among the test cubes in `(Ŷ^{∼4})ᶜ` (in
  `(P_0′^{∼})ᶜ` at `t = 1`), `Q_t` among those in `B(P_t″)^{∼-1}`,
  `B(P_t″) = (P_t′^{∼1} ∪ Ŷ^{∼5})ᶜ` (`(P_1′^{∼1} ∪ P_0′^{∼2})ᶜ` at `t = 1`), `R` among those in
  `Ω_t^{∼-1}`, and `Ξ_t` is admissible (L33790–33791) — and the outcomes after `k` (and `P₀` at
  `k = 0`) are empty.
* `ConstructionData.historyLabel`: `𝒮(h)`, with the strip `S_t^pr = 𝔖 ∪ R`,
  `𝔖 = Ω_t ∖ Ω_t^{∼-1}` (II-4-27, L33720), as sets of sites of the bare torus.
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

/-! ### Hulls -/

section Hull

variable {X F C : Type*}

/-- **The hull of a set of fine cells** in a partition: the cells of the partition `coarse`
meeting the cells `P` of the partition `fine` (YM3_main.tex L33585, "a prime or a hat denotes
the `𝒫_t`-hull"). -/
def partitionHull (fine : X → F) (coarse : X → C) (P : Set F) : Set C :=
  coarse '' (fine ⁻¹' P)

theorem partitionHull_mono (fine : X → F) (coarse : X → C) {P P' : Set F} (h : P ⊆ P') :
    partitionHull fine coarse P ⊆ partitionHull fine coarse P' :=
  image_mono (preimage_mono h)

@[simp]
theorem partitionHull_empty (fine : X → F) (coarse : X → C) : partitionHull fine coarse ∅ = ∅ := by
  simp [partitionHull]

/-- **The fine cells inside a region** of a partition: the cells of `fine` all of whose points lie
in the region `Y` of `coarse` ("test cubes in `(Ŷ^{∼4})ᶜ`", L33657). -/
def partitionCellsIn (fine : X → F) (coarse : X → C) (Y : Set C) : Set F :=
  {q | fine ⁻¹' {q} ⊆ coarse ⁻¹' Y}

theorem partitionCellsIn_mono (fine : X → F) (coarse : X → C) {Y Y' : Set C} (h : Y ⊆ Y') :
    partitionCellsIn fine coarse Y ⊆ partitionCellsIn fine coarse Y' :=
  fun _ hq ↦ hq.trans (preimage_mono h)

/-- **The hull of fine cells inside a region lies in it.** -/
theorem partitionHull_subset_of_subset_partitionCellsIn (fine : X → F) (coarse : X → C) {P : Set F}
    {Y : Set C} (h : P ⊆ partitionCellsIn fine coarse Y) : partitionHull fine coarse P ⊆ Y := by
  rintro _ ⟨x, hx, rfl⟩
  exact h hx rfl

/-- **In a refining partition, "the fine cells in `Y`" are those whose coarse cell lies in `Y`**:
if the coarse cell is a function `f` of the fine cell and every fine cell has a point, a fine cell
lies inside a region exactly when it meets it, exactly when `f` of it is in the region
(YM3_main.tex L33580–33582: "the test partition refines `𝒫_t`"; "test cubes in `X`", L33657,
L33669, is "`□′ ⊂ X`" as at L33732). -/
theorem partitionCellsIn_eq_preimage {fine : X → F} {coarse : X → C} {f : F → C}
    (hf : coarse = f ∘ fine) (hsurj : Function.Surjective fine) (Y : Set C) :
    partitionCellsIn fine coarse Y = f ⁻¹' Y := by
  ext q
  simp only [partitionCellsIn, mem_ofPred_eq, mem_preimage, hf]
  refine ⟨fun h ↦ ?_, fun hq z hz ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hsurj q
    exact h rfl
  · simp only [mem_preimage, Function.comp_apply, mem_singleton_iff.1 hz]
    exact hq

/-- **In a refining partition the hull is the image** under the refinement map. -/
theorem partitionHull_eq_image {fine : X → F} {coarse : X → C} {f : F → C}
    (hf : coarse = f ∘ fine) (hsurj : Function.Surjective fine) (P : Set F) :
    partitionHull fine coarse P = f '' P := by
  ext c
  simp only [partitionHull, mem_image, mem_preimage, hf, Function.comp_apply]
  refine ⟨fun ⟨z, hz, hc⟩ ↦ ⟨_, hz, hc⟩, fun ⟨q, hq, hc⟩ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hsurj q
  exact ⟨z, hq, hc⟩

end Hull

/-! ### Outcomes -/

/-- **An outcome of a step** `𝗈_t = (P_t, Q_t, Ξ_t)` (YM3_main.tex L33821–33823), with the outcome
`Ξ_t = (R, I, 𝖱^lo)` of the exploration (L33786): the failed `P`-test cubes `P_t`, the failed
`Q`-test cubes `Q_t`, the failed bond-cube test cubes (whose union is `R`), the failed collar
bonds `I` and the failed rim cubes `𝖱^lo`. -/
@[ext]
structure StepOutcome (T C B : Type*) where
  /-- The failed `P`-test cubes `P_t` (L33657–33658). -/
  failedP : Set T
  /-- The failed `Q`-test cubes `Q_t` (L33668–33669). -/
  failedQ : Set T
  /-- The failed bond-cube test cubes; their union is `R` (L33732–33734). -/
  failedR : Set T
  /-- The failed collar bonds `I = ⋃_{n<n_*} I_n` (L33786–33787). -/
  bonds : Set B
  /-- The failed rim cubes `𝖱^lo = ⋃_{n<n_*} 𝖱_n^lo` (L33787–33788). -/
  rims : Set C

namespace StepOutcome

variable {T C B : Type*}

/-- The empty outcome (no failed test). -/
instance : EmptyCollection (StepOutcome T C B) :=
  ⟨⟨∅, ∅, ∅, ∅, ∅⟩⟩

/-- Over finite cubes, cells and bonds there are finitely many outcomes. -/
instance [Finite T] [Finite C] [Finite B] : Finite (StepOutcome T C B) :=
  Finite.of_injective
    (fun o : StepOutcome T C B ↦ (o.failedP, o.failedQ, o.failedR, o.bonds, o.rims))
    fun o o' h ↦ by
      simp only [Prod.mk.injEq] at h
      exact StepOutcome.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end StepOutcome

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] (D : ConstructionData ι n) (x : ℕ → ℝ)
  (N K : ℕ)

/-- The coarse cells of `𝒫_t` on the bare torus `(ℤ/L^K N)^ι`. -/
abbrev HistoryCell (t : ℕ) : Type _ :=
  ι → ZMod (cubeCount (towerSize D.L N K) (D.M * D.cellLength x t) D.L t)

/-- The density cubes of level `t` (the test cubes of step `t`) on the bare torus. -/
abbrev HistoryCube (t : ℕ) : Type _ :=
  ι → ZMod (cubeCount (towerSize D.L N K) (D.L * D.M₂ * D.cellLength x t) D.L t)

/-- The level-`k` bonds (the bonds of step `k + 1`) of the tower of depth `K`. -/
abbrev HistoryBond (k : ℕ) : Type _ :=
  LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι

/-- **A history record** (YM3_main.tex L33821–33826): the failed bare density cubes `P₀`
(L33672–33673) and the outcome `outcome k = 𝗈_{k+1}` of every step. A history of depth `k` uses
the outcomes of the steps `1, …, k` (`IsHistory`). -/
@[ext]
structure HistoryRecord where
  /-- The failed bare density cubes `P₀` (L33672–33673). -/
  bare : Set (D.HistoryCube x N K 0)
  /-- The outcome `𝗈_{k+1}` of the step `k + 1`. -/
  outcome : (k : ℕ) → StepOutcome (D.HistoryCube x N K (k + 1)) (D.HistoryCell x N K (k + 1))
    (D.HistoryBond N K k)

/-! ### The step geometry -/

/-- The level-`k` sites of step `k + 1` in their coarse cells: `W_{k+1} = L M Ř_{k+1}` in level-`k`
units (L33573–33574). -/
noncomputable def levelCell (k : ℕ) :
    (ι → ZMod (towerSize D.L N (K - k))) → D.HistoryCell x N K (k + 1) :=
  cubeIndex (D.L * D.M * D.cellLength x (k + 1)) _

/-- The level-`(k + 1)` sites of step `k + 1` in their coarse cells: `M Ř_{k+1}` in level-`(k+1)`
units. -/
noncomputable def topCell (k : ℕ) :
    (ι → ZMod (towerSize D.L N (K - (k + 1)))) → D.HistoryCell x N K (k + 1) :=
  cubeIndex (D.M * D.cellLength x (k + 1)) _

/-- **The bonds of a step** `𝔛 = Ω_t^{(k)*}` (YM3_main.tex L33698): the level-`k` bonds with an
endpoint in `Ω_t` which are not level pivots (`starLinks`); `stepBonds_eq` is the printed
"pivot bonds of incident level-`t` bonds removed". -/
noncomputable def stepBonds (k : ℕ) (Ω : Set (D.HistoryCell x N K (k + 1))) : Set (D.HistoryBond N K k) :=
  starLinks D.L N K k (D.levelCell x N K k ⁻¹' Ω)

omit [Fintype ι] [DecidableEq ι] in
/-- **The coarse cell of a level-`k` site is that of its block** (`k < K`): the cells of `𝒫_t` in
level-`k` units are unions of level-`t` blocks. -/
theorem levelCell_eq_topCell_levelBlock [NeZero D.L] [NeZero N] {k : ℕ} (hk : k < K) :
    D.levelCell x N K k = D.topCell x N K k ∘ levelBlock D.L N K k := by
  funext y
  simp only [levelCell, topCell, levelBlock, Function.comp_apply]
  rw [cubeIndex_cubeIndex (towerSize_sub_eq_mul D.L N hk).le, mul_assoc]

/-- **The bonds of a step as printed** (YM3_main.tex L33635–33636, L33698): the level-`k` bonds
with an endpoint in `Ω_t`, with the pivot bonds of the incident level-`t` bonds removed (odd `L`,
`k < K`). -/
theorem stepBonds_eq [NeZero D.L] [NeZero N] (hL : Odd D.L) {k : ℕ} (hk : k < K)
    (Ω : Set (D.HistoryCell x N K (k + 1))) :
    D.stepBonds x N K k Ω = incidentLinks (D.levelCell x N K k ⁻¹' Ω) \
      levelPivotLink D.L N K k '' incidentLinks (D.topCell x N K k ⁻¹' Ω) := by
  rw [stepBonds, D.levelCell_eq_topCell_levelBlock x N K hk, Set.preimage_comp,
    starLinks_preimage_levelBlock hL hk]

/-- The `𝒫_{k+1}`-hull of a set of test cubes of step `k + 1`. -/
noncomputable def testHull (k : ℕ) (P : Set (D.HistoryCube x N K (k + 1))) : Set (D.HistoryCell x N K (k + 1)) :=
  partitionHull (D.densityCube x (towerSize D.L N K) (k + 1))
    (D.coarseCell x (towerSize D.L N K) (k + 1)) P

omit [Fintype ι] [DecidableEq ι] in
/-- **The test partition refines `𝒫_t`** (YM3_main.tex L33580–33582): when `L M₂ ∣ M` (from
`M ≥ L⁴M₁ = L²M₂` for powers of `L`, L33543–33544) and the density side divides the torus, the
coarse cell of a site is the cell of its density cube of level `t` in the partition of the
density-cube labels into blocks of `M / (L M₂)`. -/
theorem coarseCell_eq_comp_densityCube {n' t : ℕ} [NeZero n'] (hdvd : D.L * D.M₂ ∣ D.M)
    (hn : D.L * D.M₂ * D.cellLength x t * D.L ^ t ∣ n') :
    D.coarseCell x n' t = cubeIndex (D.M / (D.L * D.M₂)) _ ∘ D.densityCube x n' t := by
  funext y
  have hm : n' ≤ D.L * D.M₂ * D.cellLength x t * D.L ^ t *
      cubeCount n' (D.L * D.M₂ * D.cellLength x t) D.L t := by
    rw [cubeCount, Nat.mul_div_cancel' hn]
  simp only [coarseCell, densityCube, physicalCell, Function.comp_apply]
  rw [cubeIndex_cubeIndex hm]
  congr 1
  obtain ⟨q, hq⟩ := hdvd
  have hLM : 0 < D.L * D.M₂ := Nat.pos_of_ne_zero fun h ↦ NeZero.ne n' (by simpa [h] using hn)
  rw [hq, Nat.mul_div_cancel_left _ hLM]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **The test cubes in a coarse region** (YM3_main.tex L33657, L33669, L33732): under the
refinement (`coarseCell_eq_comp_densityCube`), the density cubes of level `t` inside `Y` are
those whose `𝒫_t`-cell is in `Y`; "in", "contained in" and "meeting" agree. -/
theorem partitionCellsIn_densityCube_eq {n' t : ℕ} [NeZero n'] (hdvd : D.L * D.M₂ ∣ D.M)
    (hn : D.L * D.M₂ * D.cellLength x t * D.L ^ t ∣ n') (Y : Set (ι → ZMod (cubeCount n'
      (D.M * D.cellLength x t) D.L t))) :
    partitionCellsIn (D.densityCube x n' t) (D.coarseCell x n' t) Y =
      cubeIndex (D.M / (D.L * D.M₂)) _ ⁻¹' Y :=
  partitionCellsIn_eq_preimage (D.coarseCell_eq_comp_densityCube x hdvd hn)
    (cubeIndex_surjective (by rw [cubeCount, Nat.mul_div_cancel' hn])) Y

/-- **The collar of a step** `Col(·)` (YM3_main.tex L33743–33748): the collar in the bonds `𝔛` of
the step with small-field complement `Ωc`, at the rim width `ϖ_T`. -/
noncomputable def stepCollar (k : ℕ) (Ωc : Set (D.HistoryCell x N K (k + 1))) :
    Set (D.HistoryCell x N K (k + 1)) → Set (D.HistoryBond N K k) :=
  collarLinks (D.stepBonds x N K k Ωcᶜ) (D.levelCell x N K k) D.ϖT

/-- **The rim of a step** `rim(·)` (L33755–33756), in the cubes `𝖪` of `Ω_t^{∼-1}`
(L33720–33721). -/
noncomputable def stepRim (k : ℕ) (Ωc : Set (D.HistoryCell x N K (k + 1))) :
    Set (D.HistoryCell x N K (k + 1)) → Set (D.HistoryCell x N K (k + 1)) :=
  rimCells (cubeInterior 1 Ωcᶜ)

/-- **The hit cubes of a step** `𝖪(·)` (L33756–33757). -/
noncomputable def stepHit (k : ℕ) (Ωc : Set (D.HistoryCell x N K (k + 1))) :
    Set (D.HistoryBond N K k) → Set (D.HistoryCell x N K (k + 1)) :=
  hitCells (cubeInterior 1 Ωcᶜ) (D.levelCell x N K k)

/-- **The output of a step** `Z_t` (II-4-27, L33795–33799): the exploration of the step with
small-field complement `Ωᶜ = Ω_tᶜ`, from the hull `R′` of the failed bond-cube test cubes and the
answer `(I, 𝖱^lo)` of the outcome, with `𝖪` the coarse cubes of `Ω_t^{∼-1}` (L33720–33721), the
collar `Col` of the bonds `𝔛` at the rim width `ϖ_T` (L33743–33748), the rim and the hit cubes
(L33755–33757). -/
noncomputable def stepOutput (k : ℕ) (Ωc : Set (D.HistoryCell x N K (k + 1)))
    (o : StepOutcome (D.HistoryCube x N K (k + 1)) (D.HistoryCell x N K (k + 1))
      (D.HistoryBond N K k)) : Set (D.HistoryCell x N K (k + 1)) :=
  explorationRegion (D.stepCollar x N K k Ωc) (D.stepRim x N K k Ωc) (D.stepHit x N K k Ωc) Ωc
    (D.testHull x N K k o.failedR) o.bonds o.rims

/-- The `𝒫_1`-hull `P₀′` of the failed bare density cubes. -/
noncomputable def bareHull (P₀ : Set (D.HistoryCube x N K 0)) : Set (D.HistoryCell x N K 1) :=
  partitionHull (D.densityCube x (towerSize D.L N K) 0) (D.coarseCell x (towerSize D.L N K) 1) P₀

/-- **The small-field complement of the first step**
`Ω_1ᶜ = Q_1′^{∼2} ∪ P_1′^{∼4} ∪ P_0′^{∼5}` (eq:history-first-domain, L33677–33680). -/
noncomputable def firstComplement (h : D.HistoryRecord x N K) : Set (D.HistoryCell x N K 1) :=
  cubeNbhd 2 (D.testHull x N K 0 (h.outcome 0).failedQ) ∪
    cubeNbhd 4 (D.testHull x N K 0 (h.outcome 0).failedP) ∪ cubeNbhd 5 (D.bareHull x N K h.bare)

/-- **The incoming hull** `Ŷ` of step `k + 2`: the `𝒫_{k+2}`-hull of `Y = Λ_{k+1}ᶜ = Z_{k+1}`
(L33657). -/
noncomputable def incomingCells (k : ℕ) (Z : Set (D.HistoryCell x N K (k + 1))) :
    Set (D.HistoryCell x N K (k + 2)) :=
  partitionHull (D.coarseCell x (towerSize D.L N K) (k + 1))
    (D.coarseCell x (towerSize D.L N K) (k + 2)) Z

/-- **The projection of an outcome** on the carrier's `HistoryStep` of the cells of its step, for
the small-field complement `Ωc` of the step: the hulls `P′`, `Q′`, `R′`, the cubes
`A_n = 𝖪(I_n) ∪ 𝖱_n^lo` found by the exploration with the outcome's answer and its stopping stage
`n_*` (II-4-11); no action of `𝐑` (YM3 has none, `acted = ∅`). `complementOf` reads only the
hulls (`complementOf_outcomeStep`), and the step's creation region is `𝒲^∧_t` (`createdCells`). -/
noncomputable def outcomeStep (k : ℕ) (Ωc : Set (D.HistoryCell x N K (k + 1)))
    (o : StepOutcome (D.HistoryCube x N K (k + 1)) (D.HistoryCell x N K (k + 1))
      (D.HistoryBond N K k)) : HistoryStep (D.HistoryCell x N K (k + 1)) where
  hullP := D.testHull x N K k o.failedP
  hullQ := D.testHull x N K k o.failedQ
  hullR := D.testHull x N K k o.failedR
  tested := foundCubes (D.stepCollar x N K k Ωc) (D.stepRim x N K k Ωc) (D.stepHit x N K k Ωc) Ωc
    (D.testHull x N K k o.failedR) o.bonds o.rims
  stop := explorationStop (D.stepCollar x N K k Ωc) (D.stepRim x N K k Ωc)
    (D.stepHit x N K k Ωc) Ωc (D.testHull x N K k o.failedR) o.bonds o.rims
  acted := ∅
  residual := id

theorem outcomeStep_hullP (k : ℕ) (Ωc : Set (D.HistoryCell x N K (k + 1)))
    (o : StepOutcome (D.HistoryCube x N K (k + 1)) (D.HistoryCell x N K (k + 1))
      (D.HistoryBond N K k)) :
    (D.outcomeStep x N K k Ωc o).hullP = D.testHull x N K k o.failedP :=
  rfl

theorem outcomeStep_hullQ (k : ℕ) (Ωc : Set (D.HistoryCell x N K (k + 1)))
    (o : StepOutcome (D.HistoryCube x N K (k + 1)) (D.HistoryCell x N K (k + 1))
      (D.HistoryBond N K k)) :
    (D.outcomeStep x N K k Ωc o).hullQ = D.testHull x N K k o.failedQ :=
  rfl

/-- **The complement of a step reads only the hulls** of the outcome. -/
theorem complementOf_outcomeStep (k : ℕ) (Ωc Ωc' : Set (D.HistoryCell x N K (k + 1)))
    (o : StepOutcome (D.HistoryCube x N K (k + 1)) (D.HistoryCell x N K (k + 1))
      (D.HistoryBond N K k)) (Y : Set (D.HistoryCell x N K (k + 1))) :
    (D.outcomeStep x N K k Ωc o).complementOf Y = (D.outcomeStep x N K k Ωc' o).complementOf Y := by
  simp only [HistoryStep.complementOf, outcomeStep_hullP, outcomeStep_hullQ]

/-- **The output of a step is the creation stage of its projection** without boxing
(`creationStage id`, II-4-11 / II-4-27). -/
theorem stepOutput_eq_creationStage (k : ℕ) (Ωc : Set (D.HistoryCell x N K (k + 1)))
    (o : StepOutcome (D.HistoryCube x N K (k + 1)) (D.HistoryCell x N K (k + 1))
      (D.HistoryBond N K k)) :
    D.stepOutput x N K k Ωc o = creationStage id Ωc (D.outcomeStep x N K k Ωc o).hullR
      (D.outcomeStep x N K k Ωc o).tested (D.outcomeStep x N K k Ωc o).stop :=
  rfl

/-- **The regions of a history** `(Ω_{k+1}ᶜ, Z_{k+1})` (YM3_main.tex eq:history-first-domain,
eq:history-step-domain, II-4-27): at the first step `Ω_1ᶜ = Q_1′^{∼2} ∪ P_1′^{∼4} ∪ P_0′^{∼5}`; at
step `k + 2` the complement `Q′^{∼2} ∪ P′^{∼4} ∪ Ŷ^{∼8}` of the carrier (`HistoryStep.complementOf`,
[CA] (4.15.a), which reads only the hulls, `complementOf_outcomeStep`) at the hull `Ŷ` of
`Z_{k+1}`; then `Z` is the exploration output (`stepOutput`). -/
noncomputable def historyRegions (h : D.HistoryRecord x N K) :
    (k : ℕ) → Set (D.HistoryCell x N K (k + 1)) × Set (D.HistoryCell x N K (k + 1))
  | 0 => (D.firstComplement x N K h, D.stepOutput x N K 0 (D.firstComplement x N K h) (h.outcome 0))
  | k + 1 =>
    let Ωc := (D.outcomeStep x N K (k + 1) ∅ (h.outcome (k + 1))).complementOf
      (D.incomingCells x N K k (historyRegions h k).2)
    (Ωc, D.stepOutput x N K (k + 1) Ωc (h.outcome (k + 1)))

/-- **The small-field domain** `Ω_{k+1}` of a history. -/
noncomputable def historyDomain (h : D.HistoryRecord x N K) (k : ℕ) : Set (D.HistoryCell x N K (k + 1)) :=
  (D.historyRegions x N K h k).1ᶜ

/-- **The remaining region** `Λ_{k+1} = Z_{k+1}ᶜ` of a history (II-4-27). -/
noncomputable def historyRest (h : D.HistoryRecord x N K) (k : ℕ) : Set (D.HistoryCell x N K (k + 1)) :=
  (D.historyRegions x N K h k).2ᶜ

/-! ### The admissible histories -/

/-- **The selection domain of the `P`-tests** of step `k + 1`: the test cubes in `(Ŷ^{∼4})ᶜ`
(L33656–33657), and in `(P_0′^{∼})ᶜ` at the first step (L33674–33675). -/
noncomputable def selectionP (h : D.HistoryRecord x N K) :
    (k : ℕ) → Set (D.HistoryCube x N K (k + 1))
  | 0 => partitionCellsIn (D.densityCube x (towerSize D.L N K) 1)
      (D.coarseCell x (towerSize D.L N K) 1) (cubeNbhd 1 (D.bareHull x N K h.bare))ᶜ
  | k + 1 => partitionCellsIn (D.densityCube x (towerSize D.L N K) (k + 2))
      (D.coarseCell x (towerSize D.L N K) (k + 2))
      (cubeNbhd 4 (D.incomingCells x N K k (D.historyRegions x N K h k).2))ᶜ

/-- **The gauge-fixing region** `B(P_t″)` of step `k + 1` (L33661–33662, L33677–33678):
`(P_t′^{∼1} ∪ Ŷ^{∼5})ᶜ`, and `(P_1′^{∼1} ∪ P_0′^{∼2})ᶜ` at the first step; `P_t″` is the set of
its level-`t` sites. -/
noncomputable def gaugeRegion (h : D.HistoryRecord x N K) :
    (k : ℕ) → Set (D.HistoryCell x N K (k + 1))
  | 0 => (cubeNbhd 1 (D.testHull x N K 0 (h.outcome 0).failedP) ∪
      cubeNbhd 2 (D.bareHull x N K h.bare))ᶜ
  | k + 1 => (cubeNbhd 1 (D.testHull x N K (k + 1) (h.outcome (k + 1)).failedP) ∪
      cubeNbhd 5 (D.incomingCells x N K k (D.historyRegions x N K h k).2))ᶜ

/-- **The admissible histories of depth `k`** `ℋ_k` (YM3_main.tex L33824–33826): each step
`t ≤ k` selects `P_t` among the test cubes of `selectionP`, `Q_t` among those in `B(P_t″)^{∼-1}`
(L33668–33669), the failed bond-cube test cubes among those in `Ω_t^{∼-1}` (L33732–33734), and
its outcome `Ξ_t` is admissible (L33790–33791) for the exploration of the step; the outcomes of
the later steps are empty, and so is `P₀` at `k = 0` (the empty history, L33826). -/
def IsHistory (k : ℕ) (h : D.HistoryRecord x N K) : Prop :=
  (k = 0 → h.bare = ∅) ∧
  (∀ j, k ≤ j → h.outcome j = ∅) ∧
  ∀ j < k,
    (h.outcome j).failedP ⊆ D.selectionP x N K h j ∧
    (h.outcome j).failedQ ⊆ partitionCellsIn (D.densityCube x (towerSize D.L N K) (j + 1))
      (D.coarseCell x (towerSize D.L N K) (j + 1)) (cubeInterior 1 (D.gaugeRegion x N K h j)) ∧
    (h.outcome j).failedR ⊆ partitionCellsIn (D.densityCube x (towerSize D.L N K) (j + 1))
      (D.coarseCell x (towerSize D.L N K) (j + 1)) (cubeInterior 1 (D.historyDomain x N K h j)) ∧
    IsAdmissibleOutcome (D.stepCollar x N K j (D.historyRegions x N K h j).1)
      (D.stepRim x N K j (D.historyRegions x N K h j).1)
      (D.stepHit x N K j (D.historyRegions x N K h j).1)
      (D.historyRegions x N K h j).1 (D.testHull x N K j (h.outcome j).failedR)
      (h.outcome j).bonds (h.outcome j).rims

/-- **The empty history** at `k = 0` (L33825–33826). -/
theorem isHistory_zero_iff (h : D.HistoryRecord x N K) :
    D.IsHistory x N K 0 h ↔ h.bare = ∅ ∧ ∀ j, h.outcome j = ∅ := by
  simp [IsHistory]

/-- **Witness**: the empty record is the history of depth `0`. -/
theorem isHistory_zero_empty :
    D.IsHistory x N K 0 ⟨∅, fun _ ↦ ∅⟩ :=
  (D.isHistory_zero_iff x N K _).2 ⟨rfl, fun _ ↦ rfl⟩

/-! ### The label -/

/-- **The strip** `S_t^pr = 𝔖 ∪ R` of step `k + 1` (II-4-27, L33720, L33799), as a set of sites of
the bare torus: `𝔖 = Ω_t ∖ Ω_t^{∼-1}` and the failed union `R` of the bond-cube test cubes. -/
noncomputable def historyStrip (h : D.HistoryRecord x N K) (k : ℕ) : Set (ι → ZMod (towerSize D.L N K)) :=
  D.coarseCell x (towerSize D.L N K) (k + 1) ⁻¹'
      (D.historyDomain x N K h k \ cubeInterior 1 (D.historyDomain x N K h k)) ∪
    D.densityCube x (towerSize D.L N K) (k + 1) ⁻¹' (h.outcome k).failedR

/-- **The label** `𝒮(h) = (Ω_j, Λ_j, S_j^pr)_{j ≤ k}` of a history (L33826–33827): at the index
`j < k`, the regions of step `j + 1` and its strip on the bare torus. -/
noncomputable def historyLabel (h : D.HistoryRecord x N K) (k : ℕ) (j : Fin k) :
    Set (D.HistoryCell x N K ((j : ℕ) + 1)) × Set (D.HistoryCell x N K ((j : ℕ) + 1)) ×
      Set (ι → ZMod (towerSize D.L N K)) :=
  (D.historyDomain x N K h j, D.historyRest x N K h j, D.historyStrip x N K h j)

/-! ### The created cells -/

/-- **The step of a history** at `t = k + 1`: the projection of its outcome (`outcomeStep`) for the
small-field complement `Ω_tᶜ` of the history. -/
noncomputable def historyStep (h : D.HistoryRecord x N K) (k : ℕ) :
    HistoryStep (D.HistoryCell x N K (k + 1)) :=
  D.outcomeStep x N K k (D.historyRegions x N K h k).1 (h.outcome k)

/-- **The created cells of a step** `𝒲^∧_t` (YM3_main.tex L59989–59995, L60877–60882): the
carrier's creation region `P′ ∪ Q′ ∪ R′ ∪ ⋃_{n<n_*} A_n` of the step (`creationSet`,
`creationRegion`), with `P₀′` added at `t = 1`; `⋃_{n<n_*} A_n = 𝖪(I_t) ∪ 𝖱_t^lo`
(`createdCells_eq`). -/
noncomputable def createdCells (h : D.HistoryRecord x N K) :
    (k : ℕ) → Set (D.HistoryCell x N K (k + 1))
  | 0 => creationSet (D.historyStep x N K h 0).hullP (D.historyStep x N K h 0).hullQ
      (D.historyStep x N K h 0).hullR (D.historyStep x N K h 0).tested
      (D.historyStep x N K h 0).stop ∪ D.bareHull x N K h.bare
  | k + 1 => creationSet (D.historyStep x N K h (k + 1)).hullP (D.historyStep x N K h (k + 1)).hullQ
      (D.historyStep x N K h (k + 1)).hullR (D.historyStep x N K h (k + 1)).tested
      (D.historyStep x N K h (k + 1)).stop

/-- **The number of created cells** `n_t^cr(h) = #W_t`, `W_t = [𝒲^∧_t(h)]_t` (YM3_main.tex
L60877–60882), at `t = k + 1`. -/
noncomputable def createdCount (h : D.HistoryRecord x N K) (k : ℕ) : ℕ :=
  (D.createdCells x N K h k).ncard

/-- **The found cubes of an admissible step** `⋃_{n<n_*} A_n = 𝖪(I_t) ∪ 𝖱_t^lo` (II-4-11,
L33786–33791). -/
theorem iUnion_historyStep_tested [NeZero D.L] [NeZero N] (h : D.HistoryRecord x N K) (k : ℕ)
    [NeZero (cubeCount (towerSize D.L N K) (D.M * D.cellLength x (k + 1)) D.L (k + 1))]
    (hadm : IsAdmissibleOutcome (D.stepCollar x N K k (D.historyRegions x N K h k).1)
      (D.stepRim x N K k (D.historyRegions x N K h k).1)
      (D.stepHit x N K k (D.historyRegions x N K h k).1) (D.historyRegions x N K h k).1
      (D.testHull x N K k (h.outcome k).failedR) (h.outcome k).bonds (h.outcome k).rims) :
    ⋃ m < (D.historyStep x N K h k).stop, (D.historyStep x N K h k).tested m =
      D.stepHit x N K k (D.historyRegions x N K h k).1 (h.outcome k).bonds ∪
        (h.outcome k).rims := by
  change ⋃ m < explorationStop _ _ _ _ _ _ _, foundCubes _ _ _ _ _ _ _ m = _
  rw [iUnion_foundCubes (D.stepCollar x N K k (D.historyRegions x N K h k).1)
      (D.stepRim x N K k (D.historyRegions x N K h k).1)
      (D.stepHit x N K k (D.historyRegions x N K h k).1) _ _ _ _ (rel := fun b c ↦
      c ∈ cubeInterior 1 (D.historyRegions x N K h k).1ᶜ ∧
        ∃ y ∈ linkEnds b, D.levelCell x N K k y = c) (fun I ↦ rfl),
    explorationBonds_eq_of_isAdmissibleOutcome _ _ _ _ _ hadm,
    explorationRims_eq_of_isAdmissibleOutcome _ _ _ _ _ hadm]

/-- **The created cells of the first step as printed** (L59989–59995):
`𝒲^∧_1 = P_1′ ∪ Q_1′ ∪ R_1′ ∪ 𝖪(I_1) ∪ 𝖱_1^lo ∪ P_0′` for an admissible outcome. -/
theorem createdCells_zero_eq [NeZero D.L] [NeZero N] (h : D.HistoryRecord x N K)
    [NeZero (cubeCount (towerSize D.L N K) (D.M * D.cellLength x 1) D.L 1)]
    (hadm : IsAdmissibleOutcome (D.stepCollar x N K 0 (D.historyRegions x N K h 0).1)
      (D.stepRim x N K 0 (D.historyRegions x N K h 0).1)
      (D.stepHit x N K 0 (D.historyRegions x N K h 0).1) (D.historyRegions x N K h 0).1
      (D.testHull x N K 0 (h.outcome 0).failedR) (h.outcome 0).bonds (h.outcome 0).rims) :
    D.createdCells x N K h 0 = D.testHull x N K 0 (h.outcome 0).failedP ∪
      D.testHull x N K 0 (h.outcome 0).failedQ ∪ D.testHull x N K 0 (h.outcome 0).failedR ∪
      (D.stepHit x N K 0 (D.historyRegions x N K h 0).1 (h.outcome 0).bonds ∪ (h.outcome 0).rims) ∪
      D.bareHull x N K h.bare := by
  rw [createdCells, creationSet_eq, D.iUnion_historyStep_tested x N K h 0 hadm]
  rfl

/-- **The created cells of a later step as printed** (L59989–59995):
`𝒲^∧_t = P_t′ ∪ Q_t′ ∪ R_t′ ∪ 𝖪(I_t) ∪ 𝖱_t^lo` for an admissible outcome. -/
theorem createdCells_succ_eq [NeZero D.L] [NeZero N] (h : D.HistoryRecord x N K) (k : ℕ)
    [NeZero (cubeCount (towerSize D.L N K) (D.M * D.cellLength x (k + 2)) D.L (k + 2))]
    (hadm : IsAdmissibleOutcome (D.stepCollar x N K (k + 1) (D.historyRegions x N K h (k + 1)).1)
      (D.stepRim x N K (k + 1) (D.historyRegions x N K h (k + 1)).1)
      (D.stepHit x N K (k + 1) (D.historyRegions x N K h (k + 1)).1)
      (D.historyRegions x N K h (k + 1)).1 (D.testHull x N K (k + 1) (h.outcome (k + 1)).failedR)
      (h.outcome (k + 1)).bonds (h.outcome (k + 1)).rims) :
    D.createdCells x N K h (k + 1) = D.testHull x N K (k + 1) (h.outcome (k + 1)).failedP ∪
      D.testHull x N K (k + 1) (h.outcome (k + 1)).failedQ ∪
      D.testHull x N K (k + 1) (h.outcome (k + 1)).failedR ∪
      (D.stepHit x N K (k + 1) (D.historyRegions x N K h (k + 1)).1 (h.outcome (k + 1)).bonds ∪
        (h.outcome (k + 1)).rims) := by
  rw [createdCells, creationSet_eq, D.iUnion_historyStep_tested x N K h (k + 1) hadm]
  rfl

/-! ### Finitely many histories -/

/-- **There are finitely many histories** (YM3_main.tex L33825: "There are finitely many
histories, including the empty history at `k = 0`"), whenever the partitions of the levels
`j ≤ k` have cubes (the standing assumption eq:history-standing, L33561–33564, gives them). -/
theorem finite_setOf_isHistory [NeZero D.L] [NeZero N] (k : ℕ)
    (hcube : ∀ j ≤ k, NeZero (cubeCount (towerSize D.L N K) (D.L * D.M₂ * D.cellLength x j) D.L j))
    (hcell : ∀ j ≤ k, NeZero (cubeCount (towerSize D.L N K) (D.M * D.cellLength x j) D.L j)) :
    {h : D.HistoryRecord x N K | D.IsHistory x N K k h}.Finite := by
  have : NeZero (cubeCount (towerSize D.L N K) (D.L * D.M₂ * D.cellLength x 0) D.L 0) :=
    hcube 0 (Nat.zero_le k)
  have hfin : ∀ j : Fin k, Finite (StepOutcome (D.HistoryCube x N K (j + 1))
      (D.HistoryCell x N K (j + 1)) (D.HistoryBond N K j)) := fun j ↦ by
    have := hcube (j + 1) j.2
    have := hcell (j + 1) j.2
    infer_instance
  let φ : D.HistoryRecord x N K → Set (D.HistoryCube x N K 0) ×
      ((j : Fin k) → StepOutcome (D.HistoryCube x N K (j + 1)) (D.HistoryCell x N K (j + 1))
        (D.HistoryBond N K j)) := fun h ↦ (h.bare, fun j ↦ h.outcome j)
  refine Set.Finite.of_finite_image (f := φ) (Set.toFinite _) fun h hh h' hh' e ↦ ?_
  simp only [φ, Prod.mk.injEq] at e
  refine HistoryRecord.ext e.1 (funext fun j ↦ ?_)
  rcases lt_or_ge j k with hj | hj
  · exact congrFun e.2 ⟨j, hj⟩
  · rw [hh.2.1 j hj, hh'.2.1 j hj]

end ConstructionData

end LatticeGauge.LargeField
