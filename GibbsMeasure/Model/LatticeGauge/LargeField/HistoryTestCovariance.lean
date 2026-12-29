/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryNormalization
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMeanContinuous

/-!
# Covariance of the history weights under the residual gauges of a step

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-tests-proof, L33937–33953 ("We also need
covariance of the tests"): a gauge `v` at level `n`, extended to the bare lattice constantly on the
order-`n` blocks, restricts at level `t ≤ n` to a gauge `s_t` constant on the level-`(t+1)` blocks;
"The earlier gauge factors are invariant as well, since their contour means are conjugated by a
common block value" (L33951–33952). At the residual gauges of step `n + 1` (`residualGauge`):

* `towerIndex_towerLift_of_le`, `towerIndex_castSite_succ`: the level-`b` block of the finest lift
  of a site of level `a ≥ b` is its level-`b` block, and the level-`t` block of a site of the fine
  torus of a step is that of its coarse block (`towerIndex_towerIndex`,
  `towerIndex_succ_eq_towerIndex_torusBlockIndex`).
* `residualGauge_comp_towerLift_comp_castSite`: the restriction of a residual gauge of step
  `j + 1` to the fine torus of an earlier step `i + 1 ≤ j` is constant on the blocks of that step.
* `stepGaugeFactor_blockField_gaugeTransform_residualGauge`,
  `historyGaugeFactor_gaugeTransform_residualGauge`: **the earlier gauge factors are invariant**
  (L33951–33952; `gaugeFactor_gaugeTransform_comp_torusBlockIndex`), under the I-3-37 instance at
  `ω_M` (`hT`).
* `historyWeight_gaugeTransform_residualGauge`: the weight `𝔴_{h′} = 𝟏_{h′} 𝔊_{h′}` of a depth-`j`
  record is invariant under the residual gauges of step `j + 1` once its event is — the premise
  `hE`, the covariance of the outcome tests of the steps `t ≤ j` ("All outcome tests of step
  `t ≤ n` are therefore invariant", L33950), owed (Divergences YM3-HIST-GEOMETRY).
* `sum_historyComplexMeasure_eq_of_historyEvent`: (II-5-73) reduced to the invariance of the
  history events under the residual gauges and the domain check;
  `sum_historyComplexMeasure_eq_of_historyEvent_fin_two`: the same at the source's `SU(2)`, `d ≤ 3`,
  with the I-3-37 instance at `ω_M` and the Borel property of the one-step maps proved
  (`isLieMeanThreshold_meanThreshold_fin_two`, `ConstructionData.measurable_stepMean`).
-/

@[expose] public section

open Finset MeasureTheory

namespace LatticeGauge.LargeField

/-! ### Blocks of lifted and cast sites -/

section Tower

variable {ι : Type*} {L N : ℕ} [NeZero L] [NeZero N]

/-- **The level-`b` block of the finest lift of a site of level `a ≥ b`** is the level-`b` block
of the site (`towerIndex_towerIndex`, `towerIndex_towerLift`). -/
theorem towerIndex_towerLift_of_le {K a b : ℕ} (hba : b ≤ a) (ha : a ≤ K)
    (c : ι → ZMod (towerSize L N a)) :
    towerIndex L N K b (towerLift L N K a c) = towerIndex L N a b c := by
  rw [← LargeField.towerIndex_towerIndex hba ha, towerIndex_towerLift ha]

/-- **The level-`t` block of a site of the fine torus of a step** (`(ℤ/L·towerSize m)^ι`, read at
the level `a = m + 1` through `castSite`) is the level-`t` block of its coarse block, `t ≤ m`
(`towerIndex_succ_eq_towerIndex_torusBlockIndex`). -/
theorem towerIndex_castSite_succ {m a t : ℕ} (ha : a = m + 1) (ht : t ≤ m)
    (y : ι → ZMod (L * towerSize L N m)) :
    towerIndex L N a t (castSite ι (L * towerSize L N m) (towerSize L N a) y) =
      towerIndex L N m t (torusBlockIndex L (towerSize L N m) y) := by
  subst ha
  exact (congrArg (towerIndex L N (m + 1) t)
    (castSite_self (ι := ι) (towerSize L N (m + 1)) y)).trans
      (towerIndex_succ_eq_towerIndex_torusBlockIndex ht y)

end Tower

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **A residual gauge reads a bare site only through its level-`j` block.** -/
theorem residualGauge_eq_of_towerIndex_eq (j : ℕ)
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) {z z' : BareSite ι D.L N K}
    (h : towerIndex D.L N K (K - j) z = towerIndex D.L N K (K - j) z') :
    D.residualGauge N K j P v z = D.residualGauge N K j P v z' := by
  unfold residualGauge
  simp only [h]

/-- **The residual gauge of step `j + 1`, restricted to the fine torus of an earlier step
`i + 1 ≤ j`, is constant on the blocks of that step** (YM3_main.tex L33938–33944: "For a test of
step `t ≤ n`, `s_k` is constant on every block centered at level `t`"): it is the residual gauge at
the finest lift of the block. -/
theorem residualGauge_comp_towerLift_comp_castSite {i j : ℕ} (hij : i < j) (hj : j < K)
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) :
    (D.residualGauge N K j P v ∘ towerLift D.L N K (K - i)) ∘
        castSite ι (D.L * towerSize D.L N (K - (i + 1))) (towerSize D.L N (K - i)) =
      (D.residualGauge N K j P v ∘ towerLift D.L N K (K - (i + 1))) ∘
        torusBlockIndex D.L (towerSize D.L N (K - (i + 1))) := by
  funext y
  simp only [Function.comp_apply]
  refine D.residualGauge_eq_of_towerIndex_eq N K j P v ?_
  rw [towerIndex_towerLift_of_le (by omega) (by omega),
    towerIndex_towerLift_of_le (by omega) (by omega),
    towerIndex_castSite_succ (by omega) (by omega)]

/-- **The earlier gauge factors are invariant under the residual gauges** (YM3_main.tex
L33951–33952: "The earlier gauge factors are invariant as well, since their contour means are
conjugated by a common block value"): for `i < j`, `𝔊_i(V_i; S)` is unchanged by the residual
gauges of step `j + 1` — `V_i` transforms by a gauge constant on the blocks of step `i + 1`
(`blockField_gaugeTransform`, `stepField_gaugeTransform`,
`residualGauge_comp_towerLift_comp_castSite`), which leaves the gauge factor unchanged
(`gaugeFactor_gaugeTransform_comp_torusBlockIndex`); under the I-3-37 instance at `ω_M` (`hT`). -/
theorem stepGaugeFactor_blockField_gaugeTransform_residualGauge
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {i j : ℕ} (hij : i < j) (hj : j < K)
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) (S : Finset (ι → ZMod (towerSize D.L N (K - (i + 1)))))
    (U : LevelField ι n D.L N K) :
    D.stepGaugeFactor x N K i (D.blockField N K i (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (D.residualGauge N K j P v) U)) S =
      D.stepGaugeFactor x N K i (D.blockField N K i U) S := by
  unfold stepGaugeFactor
  rw [D.blockField_gaugeTransform N K hT, stepField_gaugeTransform (by omega),
    D.residualGauge_comp_towerLift_comp_castSite N K hij hj,
    gaugeFactor_gaugeTransform_comp_torusBlockIndex]

/-- **The gauge factor of a depth-`j` record is invariant under the residual gauges of step
`j + 1`** (YM3_main.tex L33951–33952; `stepGaugeFactor_blockField_gaugeTransform_residualGauge` at
every step `i < j`), under the I-3-37 instance at `ω_M` (`hT`). -/
theorem historyGaugeFactor_gaugeTransform_residualGauge
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {j : ℕ} (hj : j < K)
    (h' : D.HistoryRecord x N K) (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K) :
    D.historyGaugeFactor x N K h' j (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (D.residualGauge N K j P v) U) =
      D.historyGaugeFactor x N K h' j U :=
  Finset.prod_congr rfl fun _ hi ↦
    D.stepGaugeFactor_blockField_gaugeTransform_residualGauge x N K hT (Finset.mem_range.1 hi) hj
      P v _ U

/-- **The weight of a depth-`j` record is invariant under the residual gauges of step `j + 1` once
its event is** (YM3_main.tex L33950–33952): `𝔴_{h′} = 𝟏_{h′} 𝔊_{h′}`, the gauge factor is invariant
(`historyGaugeFactor_gaugeTransform_residualGauge`); the invariance of the event `𝟏_{h′}` (the
covariance of the outcome tests of the steps `t ≤ j`, L33937–33950) is the premise `hE`. -/
theorem historyWeight_gaugeTransform_residualGauge
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {j : ℕ} (hj : j < K)
    (h' : D.HistoryRecord x N K) (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K)
    (hE : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (D.residualGauge N K j P v) U ∈ D.historyEvent x N K h' j ↔
      U ∈ D.historyEvent x N K h' j) :
    D.historyWeight x N K h' j (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (D.residualGauge N K j P v) U) =
      D.historyWeight x N K h' j U := by
  classical
  unfold historyWeight
  rw [D.historyGaugeFactor_gaugeTransform_residualGauge x N K hT hj h' P v U]
  by_cases hU : U ∈ D.historyEvent x N K h' j
  · simp only [Set.indicator_of_mem hU, Set.indicator_of_mem (hE.2 hU), Pi.one_apply]
  · simp only [Set.indicator_of_notMem hU, Set.indicator_of_notMem (mt hE.1 hU)]

open Classical in
/-- **(II-5-73), reduced to the covariance of the history events and the domain check**
(YM3_main.tex (II-5-73), L33857–33866, and its proof L34095–34136): `sum_historyComplexMeasure_eq`
with (β) narrowed to its open part — the event `𝟏_{h′}` of every `h′ ∈ ℋ_j` is invariant under the
residual gauges of step `j + 1` (`hE`; "All outcome tests of step `t ≤ n` are therefore invariant",
L33937–33950); the invariance of the earlier gauge factors is proved
(`historyGaugeFactor_gaugeTransform_residualGauge`). Owed: `hE` and the domain check `hdom`
(L34082–34093, II-5-41 + I-3-37), Divergences YM3-HIST-GEOMETRY; `hT`, `hA` are discharged at two
colours and `d ≤ 3`. -/
theorem sum_historyComplexMeasure_eq_of_historyEvent (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (hA : ∀ i, Measurable (stepMean D N i))
    {k : ℕ} (hk : k ≤ K) (hx : ∀ i < k, 1 < x i)
    (hn : ∀ i < k, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K)
    (hfin : ∀ j ≤ k, {h : D.HistoryRecord x N K | D.IsHistory x N K j h}.Finite)
    (hE : ∀ j < k, ∀ h' : D.HistoryRecord x N K, D.IsHistory x N K j h' →
      ∀ (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
        (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
          Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K),
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (D.residualGauge N K j P v) U ∈ D.historyEvent x N K h' j ↔
        U ∈ D.historyEvent x N K h' j)
    (hdom : ∀ j < k, ∀ h : D.HistoryRecord x N K, D.IsHistory x N K (j + 1) h →
      ∀ U ∈ D.historyEvent x N K h j, U ∈ D.plaquettePartEvent x N K (h.stepPart j) j →
      ∀ y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) (D.gaugeSites x N K h j),
        HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
          (stepField D.L N K j (D.blockField N K j U)) y))
    (ς : LevelField ι n D.L N K → ℂ) (hςm : Measurable ς) (hςb : ∃ C, ∀ U, ‖ς U‖ ≤ C)
    (hςu : ∀ (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n D.L N K),
      ς (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ς U) :
    ∑ h ∈ (hfin k le_rfl).toFinset, D.historyComplexMeasure x N K h k ς =
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar n).withDensityᵥ ς).map (D.blockField N K k) :=
  D.sum_historyComplexMeasure_eq x N K hD hT hA hk hx hn hfin
    (fun j hj h' hh' P v U ↦ D.historyWeight_gaugeTransform_residualGauge x N K hT (by omega) h'
      P v U (hE j hj h' hh' P v U))
    hdom ς hςm hςb hςu

end ConstructionData

namespace ConstructionData

open Classical in
/-- **(II-5-73) at `SU(2)`, `d ≤ 3`, reduced to the covariance of the history events and the domain
check** (YM3_main.tex (II-5-73), L33857–33866; `G = SU(2)`, L463): the reduction
`sum_historyComplexMeasure_eq_of_historyEvent` with the I-3-37 instance at `ω_M`
(`isLieMeanThreshold_meanThreshold_fin_two`) and the Borel property of the one-step maps
(`ConstructionData.measurable_stepMean`, I-3-55) discharged. Owed: `hE` (the covariance of the
outcome tests, L33937–33950) and `hdom` (the domain check, L34082–34093: II-5-41 through I-10-97 and
I-10-101, whose constant `c_2^SO` also carries the source's hypothesis `ε_j ≤ c_2^SO`), Divergences
YM3-HIST-GEOMETRY. -/
theorem sum_historyComplexMeasure_eq_of_historyEvent_fin_two {ι : Type*} [Fintype ι]
    [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L]
    [NeZero N] (hd : Fintype.card ι ≤ 3) (hD : D.HistoryAdmission) {k : ℕ} (hk : k ≤ K)
    (hx : ∀ i < k, 1 < x i)
    (hn : ∀ i < k, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K)
    (hfin : ∀ j ≤ k, {h : D.HistoryRecord x N K | D.IsHistory x N K j h}.Finite)
    (hE : ∀ j < k, ∀ h' : D.HistoryRecord x N K, D.IsHistory x N K j h' →
      ∀ (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
        (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
          Matrix.specialUnitaryGroup (Fin 2) ℂ) (U : LevelField ι (Fin 2) D.L N K),
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (D.residualGauge N K j P v) U ∈ D.historyEvent x N K h' j ↔
        U ∈ D.historyEvent x N K h' j)
    (hdom : ∀ j < k, ∀ h : D.HistoryRecord x N K, D.IsHistory x N K (j + 1) h →
      ∀ U ∈ D.historyEvent x N K h j, U ∈ D.plaquettePartEvent x N K (h.stepPart j) j →
      ∀ y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) (D.gaugeSites x N K h j),
        HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
          (stepField D.L N K j (D.blockField N K j U)) y))
    (ς : LevelField ι (Fin 2) D.L N K → ℂ) (hςm : Measurable ς) (hςb : ∃ C, ∀ U, ‖ς U‖ ≤ C)
    (hςu : ∀ (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (U : LevelField ι (Fin 2) D.L N K),
      ς (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ς U) :
    ∑ h ∈ (hfin k le_rfl).toFinset, D.historyComplexMeasure x N K h k ς =
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar (Fin 2)).withDensityᵥ ς).map (D.blockField N K k) :=
  D.sum_historyComplexMeasure_eq_of_historyEvent x N K hD
    (isLieMeanThreshold_meanThreshold_fin_two hd) (D.measurable_stepMean N hd) hk hx hn hfin hE
    hdom ς hςm hςb hςu

end ConstructionData

end LatticeGauge.LargeField
