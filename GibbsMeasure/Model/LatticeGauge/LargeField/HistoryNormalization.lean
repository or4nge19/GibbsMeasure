/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryCovariance

/-!
# Gauge normalization on the selected histories: (II-5-65) and the induction of (II-5-73)

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-measure-proof (L34005–34136): the one-step
identity `∑_{h : h|_{t-1} = h′} τ_h[ς] = 𝐓 τ_{h′}[ς]` from the plaquette parts and the Haar/Fubini
step (II-5-65), and (II-5-73) `∑_{h ∈ ℋ_k} τ_h[ς] = (ℳ^k)_*(ς dU)` by induction over the steps.
The objects and most proofs are SPEC-YM3 r18's (lgt `HistoryDecomposition.lean`), moved to their
home with the covariance premise named as the source's I-3-37 instance at `ω_M` (`hT`).

* `HistoryRecord.restrict h j` = `h|_j` (L34131) and `isHistory_restrict`: `h ∈ ℋ_k ⇒ h|_j ∈ ℋ_j`.
* `blockField_succ`, `map_blockField_succ`: `ℳ^{j+1} = ℳ ∘ ℳ^j`, hence `(ℳ^{j+1})_* = 𝐓_* ∘ (ℳ^j)_*`
  (the `𝐓` of L34132); `blockField_zero` (`ℳ^0 = id`), `historyWeight_zero` (`𝔴_∅ = 1`),
  `setOf_isHistory_zero` (`ℋ_0 = {∅}`), `sum_historyComplexMeasure_zero` (`τ_∅[ς] = ς dU`, L34134).
* `sum_historyComplexMeasure_eq_of_step`: **(II-5-73) by induction over the steps** (L34134–34135)
  from the one-step identity at every step.
* The plaquette parts (L34097–34099): `HistoryRecord.stepPart h j` (the record of `P₀`, the earlier
  outcomes and the failed `P`-cubes of step `j + 1`), `plaquettePartEvent` (`𝟏_t^P(𝗉)`),
  `plaquettePartWeight` (`e_𝗉 = 𝔴_{h′} 𝟏_t^P(𝗉)`), `residualGauge` (`v` on `B(P″) ∖ P″` at level
  `t - 1`, the identity elsewhere, extended constantly on the order-`(t-1)` bare blocks through the
  carrier's `towerIndex`, L34106–34108).
* `blockField_succ_residualGauge` ("`V_t` is unchanged"), `stepField_blockField_residualGauge`
  ("`V_{t-1}` transforms by `v`"), `integral_stepGaugeFactor_residualGauge` (the bracket is one,
  I-3-71), `integral_stepGaugeFactor_mul_eq`: **(II-5-65) at the carrier's objects** (L34110–34126),
  from the carrier's Mathlib-level `MeasureTheory.integral_smul_eq_of_integral_comp_eq_one`
  (`GibbsMeasure/Mathlib/MeasureTheory/Integral/Prod.lean`) at `g = 𝔊` where `F ≠ 0`, `g = 1` where
  `F = 0`; no bound on `F` is needed.
* `sum_historyWeight_eq_sum_plaquettePartWeight`: **(α), PROVED** (L34097–34103, L34131): the
  outcome sum at a fixed plaquette part and the partition of one, from Prop II-5-46's uniqueness
  (`existsUnique_isHistory_mem_historyEvent`).
* `gaugeTransform_mem_plaquettePartEvent_iff`: **the plaquette part of step `t` is invariant**
  under its residual gauges (L33952–33953: "it depends only on `V_{n+1}` (and on `V_0` through
  conjugation when `n = 0`)").
* `sum_historyComplexMeasure_of_plaquetteParts` (the one-step identity reduced to (α), (β) and the
  domain check), `sum_historyComplexMeasure_restrict_eq` (the same with (α) discharged), and
  `sum_historyComplexMeasure_eq`: **a reduction of (II-5-73)** to (β) the invariance of `e_𝗉` under
  the residual gauges (L34109–34110; the covariance of the tests, L33937–33953) and the domain check
  (L34082–34093, II-5-41 + I-3-37), both owed (Divergences YM3-HIST-GEOMETRY), at the I-3-37
  instance at `ω_M` (`hT`) and Borel one-step maps (`hA`, I-3-55; both discharged at two colours and
  `d ≤ 3`: `isLieMeanThreshold_meanThreshold_fin_two`, `ConstructionData.measurable_stepMean`).
-/

@[expose] public section

open Finset MeasureTheory

namespace LatticeGauge.LargeField

/-! ### Averages through equal levels -/

/-- The averages of a finest field on two equal levels are heterogeneously equal. -/
theorem heq_finestAverage {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] {L N K i i' : ℕ} (h : i = i') (U : LevelField ι n L N K)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    HEq (fun b ↦ finestAverage L N i U b A) (fun b ↦ finestAverage L N i' U b A) := by
  subst h
  rfl

/-- The cast between the fields of two equal levels is Borel. -/
theorem measurable_cast_levelField {ι n : Type*} [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L N a b : ℕ} (h : a = b) :
    Measurable (cast (congrArg (LevelField ι n L N) h)) := by
  subst h
  exact measurable_id

/-- A `0`-fold average through a cast, by any one-step maps, is the field. -/
theorem levelAverage_cast_apply_of_eq_zero {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L N K j : ℕ} (hj : j = 0)
    (e : LevelField ι n L N K = LevelField ι n L N (K + j))
    (U : LevelField ι n L N K)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (A : (i : ℕ) → LevelField ι n L N (i + 1) → LevelField ι n L N i) :
    levelAverage L N K j (cast e U) b A = U b := by
  subst hj
  rfl

/-- **A selector reads its field only through its tests**: two fields passing the same tests lie
in the same selector events. -/
theorem mem_selectorEvent_congr {Ω T : Type*} {pass : T → Set Ω} {ω ω' : Ω}
    (h : ∀ q, ω ∈ pass q ↔ ω' ∈ pass q) (Q P : Set T) :
    ω ∈ selectorEvent pass Q P ↔ ω' ∈ selectorEvent pass Q P := by
  simp only [selectorEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, h]

namespace ConstructionData

/-! ### The restriction of a history to its first steps -/

section Restrict

variable {ι n : Type*}

/-- **The history through step `j`** `h|_j` (YM3_main.tex L34131: `h|_{t-1} = h′`): the same `P₀`
and the outcomes of the steps `1, …, j`, the later outcomes empty; at `j = 0` the empty history
(`ℋ_0 = {∅}`, L33825–33826). -/
def HistoryRecord.restrict {D : ConstructionData ι n} {x : ℕ → ℝ} {N K : ℕ}
    (h : D.HistoryRecord x N K) (j : ℕ) : D.HistoryRecord x N K :=
  ⟨if j = 0 then ∅ else h.bare, fun i ↦ if i < j then h.outcome i else ∅⟩

theorem HistoryRecord.restrict_bare {D : ConstructionData ι n} {x : ℕ → ℝ} {N K : ℕ}
    (h : D.HistoryRecord x N K) {j : ℕ} (hj : j ≠ 0) : (h.restrict j).bare = h.bare :=
  ite_eq_right hj

theorem HistoryRecord.restrict_outcome_of_lt {D : ConstructionData ι n} {x : ℕ → ℝ}
    {N K : ℕ} (h : D.HistoryRecord x N K) {j i : ℕ} (hi : i < j) :
    (h.restrict j).outcome i = h.outcome i :=
  ite_eq_left hi

theorem HistoryRecord.restrict_outcome_of_le {D : ConstructionData ι n} {x : ℕ → ℝ}
    {N K : ℕ} (h : D.HistoryRecord x N K) {j i : ℕ} (hi : j ≤ i) :
    (h.restrict j).outcome i = ∅ :=
  ite_eq_right (not_lt.2 hi)

/-- **The restriction to depth `0` is the empty history.** -/
theorem HistoryRecord.restrict_zero {D : ConstructionData ι n} {x : ℕ → ℝ} {N K : ℕ}
    (h : D.HistoryRecord x N K) : h.restrict 0 = ⟨∅, fun _ ↦ ∅⟩ := by
  unfold HistoryRecord.restrict
  simp

/-- **The plaquette part of a history at step `j + 1`** (YM3_main.tex L34097–34099: "For fixed `h′`
and plaquette part `𝗉`"): the record with the same `P₀`, the outcomes of the steps `1, …, j`,
the failed `P`-cubes of step `j + 1` and no other failed test; at `j = 0` it carries the failed
bare cubes `P₀` (the bare tests belong to the first step, L33672–33675). -/
def HistoryRecord.stepPart {D : ConstructionData ι n} {x : ℕ → ℝ} {N K : ℕ}
    (h : D.HistoryRecord x N K) (j : ℕ) : D.HistoryRecord x N K :=
  ⟨h.bare, fun i ↦ if i < j then h.outcome i
    else if i = j then ⟨(h.outcome i).failedP, ∅, ∅, ∅, ∅⟩ else ∅⟩

theorem HistoryRecord.stepPart_outcome_of_lt {D : ConstructionData ι n} {x : ℕ → ℝ}
    {N K : ℕ} (h : D.HistoryRecord x N K) {i j : ℕ} (hi : i < j) :
    (h.stepPart j).outcome i = h.outcome i :=
  ite_eq_left hi

theorem HistoryRecord.stepPart_failedP {D : ConstructionData ι n} {x : ℕ → ℝ}
    {N K : ℕ} (h : D.HistoryRecord x N K) (j : ℕ) :
    ((h.stepPart j).outcome j).failedP = (h.outcome j).failedP := by
  simp [HistoryRecord.stepPart]

end Restrict

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The restriction of a history is a history** (L34131–34133): `h ∈ ℋ_k ⇒ h|_j ∈ ℋ_j` for
`j ≤ k`, since every region, selection domain and test of a step reads only `P₀` and the outcomes
through that step (`historyRegions_congr`, `selectionP_congr`, `gaugeRegion_congr`). -/
theorem isHistory_restrict {k j : ℕ} {h : D.HistoryRecord x N K} (hh : D.IsHistory x N K k h)
    (hj : j ≤ k) : D.IsHistory x N K j (h.restrict j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h.restrict_zero]
    exact D.isHistory_zero_empty x N K
  · have hb : (h.restrict j).bare = h.bare := h.restrict_bare hj0.ne'
    refine ⟨fun h0 ↦ absurd h0 hj0.ne', fun i hi ↦ h.restrict_outcome_of_le hi, fun i hi ↦ ?_⟩
    obtain ⟨hP, hQ, hR, hA⟩ := hh.2.2 i (lt_of_lt_of_le hi hj)
    have hoi : ∀ i' < i, (h.restrict j).outcome i' = h.outcome i' := fun i' hi' ↦
      h.restrict_outcome_of_lt (hi'.trans hi)
    have hreg : D.historyRegions x N K (h.restrict j) i = D.historyRegions x N K h i :=
      D.historyRegions_congr hb i fun i' hi' ↦ h.restrict_outcome_of_lt (lt_of_le_of_lt hi' hi)
    have hd : D.historyDomain x N K (h.restrict j) i = D.historyDomain x N K h i := by
      unfold historyDomain
      rw [hreg]
    rw [h.restrict_outcome_of_lt hi, D.selectionP_congr hb hoi,
      D.gaugeRegion_congr hb hoi (by rw [h.restrict_outcome_of_lt hi]), hd, hreg]
    exact ⟨hP, hQ, hR, hA⟩

/-! ### `ℳ^{j+1} = ℳ ∘ ℳ^j`, the base and the induction of (II-5-73) -/

omit [NeZero D.L] [NeZero N] in
/-- **The block fields are consistent along the tower**: `ℳ^{j+1} U = ℳ(ℳ^j U)`, the last step by
the one-step map `stepMean` of the level `K - (j + 1)` (`finestAverage_succ`), for `j + 1 ≤ K`. -/
theorem blockField_succ {j : ℕ} (hj : j + 1 ≤ K) (U : LevelField ι n D.L N K) :
    D.blockField N K (j + 1) U = stepMean D N (K - (j + 1))
      (cast (congrArg (LevelField ι n D.L N) (by omega : K - j = K - (j + 1) + 1))
        (D.blockField N K j U)) := by
  have h := finestAverage_succ (L := D.L) (N := N) (K := K) (n := n)
    (i := K - (j + 1)) (by omega) U (stepMean D N)
  unfold blockField
  rw [h]
  congr 1
  exact (cast_eq_iff_heq.2 (heq_finestAverage (by omega) U _)).symm

omit [NeZero D.L] [NeZero N] in
/-- **`(ℳ^{j+1})_* = 𝐓_* ∘ (ℳ^j)_*`** on complex measures (the `𝐓` of YM3_main.tex L34132), for
Borel one-step maps and `j + 1 ≤ K`: `blockField_succ` and `VectorMeasure.map_apply`. -/
theorem map_blockField_succ (hA : ∀ i, Measurable (stepMean D N i)) {j : ℕ} (hj : j + 1 ≤ K)
    (ν : VectorMeasure (LevelField ι n D.L N K) ℂ) :
    ν.map (D.blockField N K (j + 1)) =
      (ν.map (D.blockField N K j)).map
        (fun V ↦ stepMean D N (K - (j + 1))
          (cast (congrArg (LevelField ι n D.L N) (by omega : K - j = K - (j + 1) + 1)) V)) := by
  have hT : Measurable (fun V : LevelField ι n D.L N (K - j) ↦
      stepMean D N (K - (j + 1))
        (cast (congrArg (LevelField ι n D.L N) (by omega : K - j = K - (j + 1) + 1)) V)) :=
    (hA _).comp (measurable_cast_levelField (by omega))
  refine VectorMeasure.ext fun s hs ↦ ?_
  rw [VectorMeasure.map_apply _ (D.measurable_blockField N K hA (j + 1)) hs,
    VectorMeasure.map_apply _ hT hs,
    VectorMeasure.map_apply _ (D.measurable_blockField N K hA j) (hT hs)]
  congr 1
  ext U
  simp only [Set.mem_preimage, D.blockField_succ N K hj U]

omit [NeZero D.L] [NeZero N] in
/-- **The block field of level `0` is the bare field** (`V_0 = ℳ^0 U = U`, L33831). -/
theorem blockField_zero (U : LevelField ι n D.L N K) : D.blockField N K 0 U = U := by
  funext b
  unfold blockField finestAverage
  rw [dite_eq_left (Nat.sub_le K 0)]
  exact levelAverage_cast_apply_of_eq_zero (Nat.sub_self K) _ U b _

/-- **The weight of a history at depth `0` is one** (`𝔴_h = 𝟏_h 𝔊_h`, an empty product of steps). -/
theorem historyWeight_zero (h : D.HistoryRecord x N K) (U : LevelField ι n D.L N K) :
    D.historyWeight x N K h 0 U = 1 := by
  rw [historyWeight, historyEvent, historyGaugeFactor]
  simp

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **`ℋ_0 = {∅}`** (L33825–33826: "including the empty history at `k = 0`",
`isHistory_zero_iff`). -/
theorem setOf_isHistory_zero :
    {h : D.HistoryRecord x N K | D.IsHistory x N K 0 h} = {⟨∅, fun _ ↦ ∅⟩} := by
  ext h
  rw [Set.mem_ofPred_eq, D.isHistory_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hb, ho⟩ ↦ HistoryRecord.ext hb (funext ho), fun e ↦ e ▸ ⟨rfl, fun _ ↦ rfl⟩⟩

/-- **The base of the induction of (II-5-73)** (YM3_main.tex L34134: "Starting with
`τ_∅[ς] = ς dU`"): at depth `0`, `ℋ_0 = {∅}`, `𝔴_∅ = 1`, so
`∑_{h ∈ ℋ_0} τ_h[ς] = (ℳ^0)_*(ς dU)`. -/
theorem sum_historyComplexMeasure_zero (ς : LevelField ι n D.L N K → ℂ)
    (hfin : {h : D.HistoryRecord x N K | D.IsHistory x N K 0 h}.Finite) :
    ∑ h ∈ hfin.toFinset, D.historyComplexMeasure x N K h 0 ς =
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar n).withDensityᵥ ς).map (D.blockField N K 0) := by
  have htoF : hfin.toFinset = {⟨∅, fun _ ↦ ∅⟩} :=
    Finset.coe_injective (by
      rw [Set.Finite.coe_toFinset, D.setOf_isHistory_zero x N K, Finset.coe_singleton])
  rw [htoF, Finset.sum_singleton, historyComplexMeasure]
  congr 2
  funext U
  rw [D.historyWeight_zero, Complex.ofReal_one, one_mul]

open Classical in
/-- **(II-5-73) by induction over the steps** (YM3_main.tex L34131–34135: "Summing (II-5-65) over
the plaquette parts and using their partition of one yields `∑_{h : h|_{t-1} = h′} τ_h[ς] =
𝐓 τ_{h′}[ς]`. Starting with `τ_∅[ς] = ς dU` proves (II-5-73) by induction"): if at every step
`t = j + 1 ≤ k` and every `h′ ∈ ℋ_j` the history measures of the extensions of `h′` sum to the
push-forward `(ℳ^t)_*(𝔴_{h′} ς dU)` (the one-step identity,
`sum_historyComplexMeasure_restrict_eq`), then `∑_{h ∈ ℋ_k} τ_h[ς] = (ℳ^k)_*(ς dU)` — for Borel
one-step maps (I-3-55), every `ς`, `k ≤ K`. -/
theorem sum_historyComplexMeasure_eq_of_step (hA : ∀ i, Measurable (stepMean D N i))
    (ς : LevelField ι n D.L N K → ℂ) {k : ℕ} (hk : k ≤ K)
    (hfin : ∀ j ≤ k, {h : D.HistoryRecord x N K | D.IsHistory x N K j h}.Finite)
    (hstep : ∀ (j : ℕ) (hj : j < k) (h' : D.HistoryRecord x N K), D.IsHistory x N K j h' →
      ∑ h ∈ {h ∈ (hfin (j + 1) hj).toFinset | h.restrict j = h'},
        D.historyComplexMeasure x N K h (j + 1) ς =
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
          specialUnitaryHaar n).withDensityᵥ
        fun U ↦ (D.historyWeight x N K h' j U : ℂ) * ς U).map (D.blockField N K (j + 1))) :
    ∑ h ∈ (hfin k le_rfl).toFinset, D.historyComplexMeasure x N K h k ς =
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar n).withDensityᵥ ς).map (D.blockField N K k) := by
  induction k with
  | zero => exact D.sum_historyComplexMeasure_zero x N K ς _
  | succ k ih =>
    have hmaps : ∀ h ∈ (hfin (k + 1) le_rfl).toFinset,
        h.restrict k ∈ (hfin k (Nat.le_succ k)).toFinset := fun h hh ↦
      (hfin k (Nat.le_succ k)).mem_toFinset.2
        (D.isHistory_restrict x N K ((hfin (k + 1) le_rfl).mem_toFinset.1 hh) (Nat.le_succ k))
    have h1 : ∑ h' ∈ (hfin k (Nat.le_succ k)).toFinset,
        ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
            specialUnitaryHaar n).withDensityᵥ
          fun U ↦ (D.historyWeight x N K h' k U : ℂ) * ς U).map (D.blockField N K (k + 1)) =
        (∑ h' ∈ (hfin k (Nat.le_succ k)).toFinset, D.historyComplexMeasure x N K h' k ς).map
          (fun V ↦ stepMean D N (K - (k + 1))
            (cast (congrArg (LevelField ι n D.L N) (by omega : K - k = K - (k + 1) + 1)) V)) := by
      have hsum := map_sum (VectorMeasure.mapGm (M := ℂ) (fun V : LevelField ι n D.L N (K - k) ↦
          stepMean D N (K - (k + 1))
            (cast (congrArg (LevelField ι n D.L N) (by omega : K - k = K - (k + 1) + 1)) V)))
        (fun h' ↦ D.historyComplexMeasure x N K h' k ς) (hfin k (Nat.le_succ k)).toFinset
      simp only [VectorMeasure.mapGm_apply] at hsum
      rw [hsum]
      exact Finset.sum_congr rfl fun h' _ ↦ D.map_blockField_succ N K hA hk _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl fun h' hh' ↦
      hstep k (Nat.lt_succ_self k) h' ((hfin k (Nat.le_succ k)).mem_toFinset.1 hh'), h1,
      ih (by omega) (fun j hj ↦ hfin j (by omega)) (fun j hj h' hh' ↦ hstep j (by omega) h' hh'),
      ← D.map_blockField_succ N K hA hk]

/-! ### The plaquette parts and the residual gauges of a step -/

/-- **The event of a plaquette part** `𝟏_t^P(𝗉)` at step `t = j + 1` (YM3_main.tex L33656–33658;
at `t = 1` with the bare selector of `P₀`, L33672–33675): the first two factors of the outcome
event `𝟏_t(𝗈_t)` (`outcomeEvent`). -/
noncomputable def plaquettePartEvent (p : D.HistoryRecord x N K) (j : ℕ) : Set (LevelField ι n D.L N K) :=
  selectorEvent (D.testPPass x N K j) (D.selectionP x N K p j) (p.outcome j).failedP ∩
    (if j = 0 then selectorEvent (D.barePass x N K) Set.univ p.bare else Set.univ)

open Classical in
/-- **The weight of a plaquette part** `e_𝗉 = 𝔴_{h′} 𝟏_t^P(𝗉)` (YM3_main.tex L34098–34099), at the
bare field. -/
noncomputable def plaquettePartWeight (h' p : D.HistoryRecord x N K) (j : ℕ)
    (U : LevelField ι n D.L N K) : ℝ :=
  D.historyWeight x N K h' j U * (D.plaquettePartEvent x N K p j).indicator 1 U

/-- **The residual gauge transformation of step `t = j + 1`** (YM3_main.tex L34106–34108: "Let `v`
vary independently on `B(P″) ∖ P″` at level `t - 1` and be the identity elsewhere. Extend it
constantly on the order-`(t - 1)` bare blocks"): `v` at the noncentral sites of the blocks of
`P″` (`noncentralSites`, the sites of `V_j` read on the fine torus of the step), `1` at the
other sites of `V_j`, read at the level-`j` block of every bare site (`towerIndex`). -/
noncomputable def residualGauge (j : ℕ)
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) (z : BareSite ι D.L N K) :
    Matrix.specialUnitaryGroup n ℂ :=
  if hz : castSite ι (towerSize D.L N (K - j)) (D.L * towerSize D.L N (K - (j + 1)))
      (towerIndex D.L N K (K - j) z) ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) P
  then v ⟨_, hz⟩ else 1

/-- **The residual gauge restricted to the sites of `V_j`** is `v` extended by `1`, read through
`castSite` (`towerIndex_towerLift`). -/
theorem residualGauge_comp_towerLift (j : ℕ)
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) :
    D.residualGauge N K j P v ∘ towerLift D.L N K (K - j) =
      (fun w ↦ if hw : w ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) P then v ⟨w, hw⟩
        else 1) ∘
        castSite ι (towerSize D.L N (K - j)) (D.L * towerSize D.L N (K - (j + 1))) := by
  funext w
  simp only [Function.comp_apply, residualGauge, towerIndex_towerLift (Nat.sub_le K j)]

/-- **The residual gauge is the identity at the sites of `V_{j+1}`** (YM3_main.tex L34108: "Its
restriction to level `t` is the identity"): the finest lift of a site `w` of level `j + 1` lies
in the block of the centre of `w` at level `j` (`towerLift_succ_torusBlockCenter`), which is not a
noncentral site (`torusBlockCenter_notMem_noncentralSites`). -/
theorem residualGauge_comp_towerLift_succ {j : ℕ} (hj : j < K)
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) :
    D.residualGauge N K j P v ∘ towerLift D.L N K (K - (j + 1)) = 1 := by
  funext w
  have h1 : towerLift D.L N K (K - (j + 1)) w =
      towerLift D.L N K (K - (j + 1) + 1)
        (torusBlockCenter D.L (towerSize D.L N (K - (j + 1))) w) :=
    (towerLift_succ_torusBlockCenter (by omega) w).symm
  have h2 : towerIndex D.L N K (K - j) (towerLift D.L N K (K - (j + 1) + 1)
      (torusBlockCenter D.L (towerSize D.L N (K - (j + 1))) w)) =
      castSite ι (towerSize D.L N (K - (j + 1) + 1)) (towerSize D.L N (K - j))
        (torusBlockCenter D.L (towerSize D.L N (K - (j + 1))) w) :=
    towerIndex_towerLift_of_eq (by omega) (by omega) _
  have h3 : castSite ι (towerSize D.L N (K - j)) (D.L * towerSize D.L N (K - (j + 1)))
      (castSite ι (towerSize D.L N (K - (j + 1) + 1)) (towerSize D.L N (K - j))
        (torusBlockCenter D.L (towerSize D.L N (K - (j + 1))) w)) =
      torusBlockCenter D.L (towerSize D.L N (K - (j + 1))) w :=
    castSite_castSite (by rw [show K - j = K - (j + 1) + 1 by omega]; rfl) _
  have h4 : torusBlockCenter D.L (towerSize D.L N (K - (j + 1))) w ∉
      noncentralSites D.L (towerSize D.L N (K - (j + 1))) P := by
    have := torusBlockCenter_notMem_noncentralSites (L := D.L)
      (N := towerSize D.L N (K - (j + 1))) P (torusBlockCenter D.L _ w)
    rwa [torusBlockIndex_torusBlockCenter] at this
  simp only [Function.comp_apply, residualGauge, h1, h2, h3, Pi.one_apply]
  exact dite_eq_right h4

/-- **`V_{j+1}` is unchanged by the residual gauge transformations** (YM3_main.tex L34108–34109:
"Consequently `V_t` is unchanged"): the covariance of the block fields under the I-3-37 instance
at `ω_M` (`blockField_gaugeTransform`) and `residualGauge_comp_towerLift_succ`. -/
theorem blockField_succ_residualGauge (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L))
    {j : ℕ} (hj : j < K) (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K) :
    D.blockField N K (j + 1) (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (D.residualGauge N K j P v) U) = D.blockField N K (j + 1) U := by
  rw [D.blockField_gaugeTransform N K hT, D.residualGauge_comp_towerLift_succ N K hj,
    gaugeTransform_one]

/-- **`V_j` transforms by `v`** (YM3_main.tex L34109: "`V_{t-1}` transforms by `v`"): read on the
fine torus of the step, the block field of the residually transformed bare field is the block
field transformed by `v` extended by `1` — the gauge of `integral_gaugeFactor_gaugeTransform`
(I-3-71), under the I-3-37 instance at `ω_M` (`hT`). -/
theorem stepField_blockField_residualGauge (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L))
    {j : ℕ} (hj : j < K) (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K) :
    stepField D.L N K j (D.blockField N K j
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (D.residualGauge N K j P v) U)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun w ↦ if hw : w ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) P then v ⟨w, hw⟩
          else 1)
        (stepField D.L N K j (D.blockField N K j U)) := by
  rw [D.blockField_gaugeTransform N K hT, stepField_gaugeTransform hj,
    D.residualGauge_comp_towerLift N K]
  congr 1
  funext w
  simp only [Function.comp_apply]
  rw [castSite_castSite (towerSize_sub_eq_mul D.L N hj).symm]

/-- **The residual gauge orbit map is jointly Borel**: `(v, U) ↦ U^{u(v)}`. -/
theorem measurable_gaugeTransform_residualGauge (j : ℕ)
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1))))) :
    Measurable (Function.uncurry fun (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
        Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K) ↦
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (D.residualGauge N K j P v) U) := by
  have hg : ∀ z, Measurable fun q : (noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) × LevelField ι n D.L N K ↦
        D.residualGauge N K j P q.1 z := fun z ↦ by
    unfold residualGauge
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact measurable_const
  refine measurable_pi_iff.2 fun l ↦ ?_
  simp only [Function.uncurry_def, gaugeTransform_apply]
  exact ((hg _).mul ((measurable_pi_apply l).comp measurable_snd)).mul (hg _).inv

/-- **The orbit average of the gauge factor is one** (YM3_main.tex L34122–34124: "Where `e_𝗉 ≠ 0`,
the domain check just proved permits (I-3-71), which makes the bracket one"): if all the means
`V_j(y, x)` of `𝔊_j(V_j; P″)` exist at `U`, then `∫ 𝔊_j(V_j(U^{u(v)}); P″) dv = 1`
(`stepField_blockField_residualGauge`, `integral_gaugeFactor_gaugeTransform`), for `x_j > 0`,
`ε_j > 0`, under the I-3-37 instance at `ω_M` (`hT`). -/
theorem integral_stepGaugeFactor_residualGauge
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {j : ℕ} (hj : j < K)
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1))))) (hx : 0 < x j)
    (hε : 0 < smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹) (U : LevelField ι n D.L N K)
    (hW : ∀ y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) P,
      HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
        (stepField D.L N K j (D.blockField N K j U)) y)) :
    ∫ v, D.stepGaugeFactor x N K j (D.blockField N K j
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (D.residualGauge N K j P v) U)) P
      ∂(Measure.pi fun _ : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P ↦
        specialUnitaryHaar n) = 1 := by
  simp only [stepGaugeFactor, D.stepField_blockField_residualGauge N K hT hj]
  exact integral_gaugeFactor_gaugeTransform D.L _ _ P hx hε hW

/-- **The gauge factor of a step is Borel in the bare field** (`measurable_gaugeFactor` at the
block field read on the fine torus of the step). -/
theorem measurable_stepGaugeFactor_blockField (hA : ∀ i, Measurable (stepMean D N i))
    {j : ℕ} (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1))))) :
    Measurable fun U ↦ D.stepGaugeFactor x N K j (D.blockField N K j U) P := by
  unfold stepGaugeFactor
  exact (measurable_gaugeFactor _ _ _).comp ((Measurable.of_eval fun _ ↦
    measurable_pi_apply _).comp (D.measurable_blockField N K hA j))

/-- **The gauge factor of a step is nonnegative** (`gaugeFactor_nonneg`). -/
theorem stepGaugeFactor_nonneg (j : ℕ) (V : LevelField ι n D.L N (K - j))
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1))))) :
    0 ≤ D.stepGaugeFactor x N K j V P := by
  unfold stepGaugeFactor
  exact gaugeFactor_nonneg _ _ _ _ (gaugeFixingNormalizer_specialUnitaryHaar_nonneg _ _)

/-- **The gauge factor of a step is bounded** at `x_j > 0`: `0 ≤ 𝔊_j ≤ 𝗓^{-#(B(P″) ∖ P″)}`
(`gaugeFactor_nonneg`, `gaugeFactor_le`). -/
theorem exists_abs_stepGaugeFactor_le {j : ℕ}
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1))))) (hx : 0 < x j) :
    ∃ C, ∀ V, |D.stepGaugeFactor x N K j V P| ≤ C :=
  ⟨(gaugeFixingNormalizer (x j)⁻¹ (smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹)
      (specialUnitaryHaar n))⁻¹ ^ (noncentralSites D.L (towerSize D.L N (K - (j + 1))) P).card,
    fun V ↦ by
      rw [abs_of_nonneg (D.stepGaugeFactor_nonneg x N K j V P)]
      unfold stepGaugeFactor
      exact gaugeFactor_le _ _ hx _⟩

/-- **(II-5-65) at the carrier's objects** (YM3_main.tex L34110–34126: "For every bounded Borel
function `F` on `𝒱_t`, Haar invariance on the bare bonds and Fubini's theorem now give …"): for a
Borel `F` on the bare fields invariant under the residual gauge transformations of `P″`, with
every mean `V_j(y, x)` of `𝔊_j(V_j; P″)` defined wherever `F ≠ 0`,
`∫ 𝔊_j(V_j; P″) F dU = ∫ F dU`. Proof as printed: the carrier's Mathlib-level
`integral_smul_eq_of_integral_comp_eq_one` at `T v U = U^{u(v)}` (measure preserving:
`measurePreserving_gaugeTransform`; jointly Borel) and `g = 𝔊_j(V_j; P″)` where `F ≠ 0`, `g = 1`
where `F = 0` (the integrand vanishes there), whose orbit average is one
(`integral_stepGaugeFactor_residualGauge`, I-3-71) — for Borel one-step maps (I-3-55), the
I-3-37 instance at `ω_M` (`hT`), `x_j > 0` and `ε_j > 0`. No bound on `F` is needed. -/
theorem integral_stepGaugeFactor_mul_eq (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L))
    (hA : ∀ i, Measurable (stepMean D N i)) {j : ℕ} (hj : j < K)
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1))))) (hx : 0 < x j)
    (hε : 0 < smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹)
    {F : LevelField ι n D.L N K → ℂ} (hF : Measurable F)
    (hFu : ∀ (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
        Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K),
      F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (D.residualGauge N K j P v) U) = F U)
    (hdom : ∀ U, F U ≠ 0 → ∀ y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) P,
      HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
        (stepField D.L N K j (D.blockField N K j U)) y)) :
    ∫ U, (D.stepGaugeFactor x N K j (D.blockField N K j U) P : ℂ) * F U
      ∂(Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦ specialUnitaryHaar n) =
    ∫ U, F U ∂(Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦ specialUnitaryHaar n) := by
  classical
  obtain ⟨g, hgdef⟩ : ∃ g : LevelField ι n D.L N K → ℝ, g = fun U ↦
      if F U = 0 then 1 else D.stepGaugeFactor x N K j (D.blockField N K j U) P := ⟨_, rfl⟩
  have hgF : ∀ U, (D.stepGaugeFactor x N K j (D.blockField N K j U) P : ℂ) * F U = g U • F U :=
    fun U ↦ by
      by_cases h : F U = 0
      · simp [h]
      · simp [hgdef, h, Complex.real_smul]
  have hgm : Measurable g := by
    rw [hgdef]
    exact Measurable.ite (hF (measurableSet_singleton 0)) measurable_const
      (D.measurable_stepGaugeFactor_blockField x N K hA P)
  have hg₀ : ∀ U, 0 ≤ g U := fun U ↦ by
    by_cases h : F U = 0
    · simp [hgdef, h]
    · simp only [hgdef, h, ↓reduceIte]
      exact D.stepGaugeFactor_nonneg x N K j _ P
  have hg₁ : ∀ U, ∫ v, g (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (D.residualGauge N K j P v) U)
      ∂(Measure.pi fun _ : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P ↦
        specialUnitaryHaar n) = 1 := fun U ↦ by
    by_cases h : F U = 0
    · simp [hgdef, hFu, h]
    · simp only [hgdef, hFu, h, ↓reduceIte]
      exact D.integral_stepGaugeFactor_residualGauge x N K hT hj P hx hε U (hdom U h)
  calc ∫ U, (D.stepGaugeFactor x N K j (D.blockField N K j U) P : ℂ) * F U
        ∂(Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦ specialUnitaryHaar n) =
      ∫ U, g U • F U
        ∂(Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦ specialUnitaryHaar n) :=
        integral_congr_ae (ae_of_all _ hgF)
    _ = _ := integral_smul_eq_of_integral_comp_eq_one
        (ν := Measure.pi fun _ : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P ↦
          specialUnitaryHaar n)
        (D.measurable_gaugeTransform_residualGauge N K j P)
        (fun v ↦ measurePreserving_gaugeTransform LatticeLink.site _ (specialUnitaryHaar n) _)
        hF.aestronglyMeasurable hgm hg₀ hFu hg₁

/-- **The history weights are bounded** at positive couplings (`0 ≤ 𝔴_h ≤ 𝔊_h`,
`historyGaugeFactor_le`). -/
theorem exists_abs_historyWeight_le (h : D.HistoryRecord x N K) (k : ℕ)
    (hx : ∀ i < k, 0 < x i) : ∃ C, ∀ U, |D.historyWeight x N K h k U| ≤ C :=
  ⟨_, fun U ↦ by
    obtain ⟨h0, h1⟩ := D.historyWeight_nonneg_and_le x N K h k U
    rw [abs_of_nonneg h0]
    exact h1.trans (D.historyGaugeFactor_le x N K h k hx U)⟩

/-- **The weight of a plaquette part is Borel** at Borel one-step maps (`measurable_historyWeight`,
the `P`-tests and the bare tests are Borel). -/
theorem measurable_plaquettePartWeight (hA : ∀ i, Measurable (stepMean D N i))
    (h' p : D.HistoryRecord x N K) (j : ℕ) : Measurable (D.plaquettePartWeight x N K h' p j) := by
  classical
  have := countable_zmod (cubeCount (towerSize D.L N K) (D.L * D.M₂ * D.cellLength x 0) D.L 0)
  have := countable_zmod
    (cubeCount (towerSize D.L N K) (D.L * D.M₂ * D.cellLength x (j + 1)) D.L (j + 1))
  have := countable_zmod
    (cubeCount (towerSize D.L N K) (D.M * D.cellLength x (j + 1)) D.L (j + 1))
  have hE : MeasurableSet (D.plaquettePartEvent x N K p j) := by
    unfold plaquettePartEvent
    refine (measurableSet_selectorEvent (D.measurableSet_testPPass N K hA x j) _ _).inter ?_
    split_ifs
    · exact measurableSet_selectorEvent (D.measurableSet_barePass N K hA x) _ _
    · exact MeasurableSet.univ
  exact (D.measurable_historyWeight N K hA x h' j).mul (measurable_one.indicator hE)

/-- **The weight of a plaquette part is bounded** by that of the history (`0 ≤ 𝟏 ≤ 1`). -/
theorem abs_plaquettePartWeight_le (h' p : D.HistoryRecord x N K) (j : ℕ)
    (U : LevelField ι n D.L N K) :
    |D.plaquettePartWeight x N K h' p j U| ≤ |D.historyWeight x N K h' j U| := by
  classical
  unfold plaquettePartWeight
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  by_cases hU : U ∈ D.plaquettePartEvent x N K p j
  · simp [Set.indicator_of_mem hU]
  · simp [Set.indicator_of_notMem hU]

/-! ### The plaquette part is invariant under its residual gauges -/

/-- **The bare density tests are gauge invariant** (YM3_main.tex L33948, L33953: "plaquette norms
are unchanged"; the plaquette part depends "on `V_0` through conjugation when `n = 0`"): `χ_0(□)`
reads the plaquettes of `V_0 = U` in `□^∼` (`blockField_zero`, `maxCurvature_gaugeTransform`). -/
theorem gaugeTransform_mem_barePass_iff
    (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K)
    (q : D.HistoryCube x N K 0) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
        D.barePass x N K q ↔ U ∈ D.barePass x N K q := by
  have e : ∀ V : LevelField ι n D.L N K, (fun b : LatticeLink (BareSite ι D.L N K) ι ↦
      (V : LevelField ι n D.L N (K - 0))
        (castLink (towerSize D.L N K) (towerSize D.L N (K - 0)) b)) = V :=
    fun V ↦ funext fun b ↦ congrArg V (castLink_self _ b)
  unfold barePass densityPass
  rw [ite_eq_left rfl]
  simp only [Set.mem_ofPred_eq]
  rw [D.blockField_zero, D.blockField_zero,
    e (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U), e U,
    D.maxCurvature_gaugeTransform]

/-- **The plaquette part of step `t = j + 1` is invariant under its residual gauges** (YM3_main.tex
L33952–33953: "The plaquette part of step `n+1` is invariant: it depends only on `V_{n+1}` (and on
`V_0` through conjugation when `n = 0`)"): the `P`-tests read `V_{j+1}`, unchanged
(`blockField_succ_residualGauge`), and the bare tests are gauge invariant
(`gaugeTransform_mem_barePass_iff`); under the I-3-37 instance at `ω_M` (`hT`). -/
theorem gaugeTransform_mem_plaquettePartEvent_iff
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {j : ℕ} (hj : j < K)
    (p : D.HistoryRecord x N K) (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (D.residualGauge N K j P v) U ∈ D.plaquettePartEvent x N K p j ↔
      U ∈ D.plaquettePartEvent x N K p j := by
  have hP : ∀ q, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (D.residualGauge N K j P v) U ∈ D.testPPass x N K j q ↔ U ∈ D.testPPass x N K j q :=
    fun q ↦ by simp only [testPPass, Set.mem_ofPred_eq, D.blockField_succ_residualGauge N K hT hj]
  have hB : ∀ q, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (D.residualGauge N K j P v) U ∈ D.barePass x N K q ↔ U ∈ D.barePass x N K q :=
    fun q ↦ D.gaugeTransform_mem_barePass_iff x N K _ U q
  unfold plaquettePartEvent
  simp only [Set.mem_inter_iff, mem_selectorEvent_congr hP]
  split_ifs
  · rw [mem_selectorEvent_congr hB]
  · simp only [Set.mem_univ]

/-- **The weight of a plaquette part is invariant once that of the history is** (YM3_main.tex
L34109–34110: "the covariance proved above leaves `e_𝗉` unchanged"): `e_𝗉 = 𝔴_{h′} 𝟏_t^P(𝗉)` and the
second factor is invariant (`gaugeTransform_mem_plaquettePartEvent_iff`). The invariance of
`𝔴_{h′}` (the covariance of the tests of the steps `≤ j` and of the earlier gauge factors,
L33937–33953) is the premise `hw`. -/
theorem plaquettePartWeight_gaugeTransform_residualGauge
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {j : ℕ} (hj : j < K)
    (h' p : D.HistoryRecord x N K) (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K)
    (hw : D.historyWeight x N K h' j (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (D.residualGauge N K j P v) U) =
        D.historyWeight x N K h' j U) :
    D.plaquettePartWeight x N K h' p j (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (D.residualGauge N K j P v) U) =
      D.plaquettePartWeight x N K h' p j U := by
  classical
  unfold plaquettePartWeight
  rw [hw]
  by_cases hU : U ∈ D.plaquettePartEvent x N K p j
  · simp only [Set.indicator_of_mem hU, Set.indicator_of_mem
      ((D.gaugeTransform_mem_plaquettePartEvent_iff x N K hT hj p P v U).2 hU), Pi.one_apply]
  · simp only [Set.indicator_of_notMem hU, Set.indicator_of_notMem
      (mt (D.gaugeTransform_mem_plaquettePartEvent_iff x N K hT hj p P v U).1 hU)]

/-! ### (α): the outcome sum at a fixed plaquette part and the partition of one -/

variable {x N K} in
/-- **The outcome event of a step reads the record only through `P₀` and its outcomes through
that step** (the selectors, the gauge region, the domains and the exploration of step `j + 1`). -/
theorem outcomeEvent_congr {h h' : D.HistoryRecord x N K} (hb : h.bare = h'.bare) {j : ℕ}
    (ho : ∀ i ≤ j, h.outcome i = h'.outcome i) :
    D.outcomeEvent x N K h j = D.outcomeEvent x N K h' j := by
  have hreg := D.historyRegions_congr hb j ho
  have hdom : ∀ m ≤ j, D.historyDomain x N K h m = D.historyDomain x N K h' m := fun m hm ↦ by
    unfold historyDomain
    rw [D.historyRegions_congr hb m fun i hi ↦ ho i (hi.trans hm)]
  have hsel := D.selectionP_congr hb (j := j) fun i hi ↦ ho i hi.le
  have hgauge := D.gaugeRegion_congr hb (j := j) (fun i hi ↦ ho i hi.le) (by rw [ho j le_rfl])
  have hj := ho j le_rfl
  unfold outcomeEvent unexploredBonds
  rw [hsel, hgauge, hb, hj, hreg, D.cubeBondPass_congr hdom, D.bondPass_congr hdom,
    D.rimPass_congr hdom, hdom j le_rfl]

variable {x N K} in
/-- **The history event of a record reads only `P₀` and its outcomes before the depth.** -/
theorem historyEvent_congr {h h' : D.HistoryRecord x N K} (hb : h.bare = h'.bare) {k : ℕ}
    (ho : ∀ i < k, h.outcome i = h'.outcome i) :
    D.historyEvent x N K h k = D.historyEvent x N K h' k := by
  unfold historyEvent
  refine Set.iInter₂_congr fun j hj ↦ ?_
  exact D.outcomeEvent_congr hb fun i hi ↦ ho i (lt_of_le_of_lt hi (Finset.mem_range.1 hj))

omit [Fintype n] [DecidableEq n] in
variable {x N K} in
/-- **The gauge-fixed sites of a step read only `P₀`, the earlier outcomes and its failed
`P`-cubes.** -/
theorem gaugeSites_congr {h h' : D.HistoryRecord x N K} (hb : h.bare = h'.bare) {j : ℕ}
    (ho : ∀ i < j, h.outcome i = h'.outcome i)
    (hP : (h.outcome j).failedP = (h'.outcome j).failedP) :
    D.gaugeSites x N K h j = D.gaugeSites x N K h' j := by
  unfold gaugeSites
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.gaugeRegion_congr hb ho hP]

variable {x N K} in
/-- **The gauge factor of a record reads only `P₀` and its outcomes before the depth.** -/
theorem historyGaugeFactor_congr {h h' : D.HistoryRecord x N K} (hb : h.bare = h'.bare) {k : ℕ}
    (ho : ∀ i < k, h.outcome i = h'.outcome i) (U : LevelField ι n D.L N K) :
    D.historyGaugeFactor x N K h k U = D.historyGaugeFactor x N K h' k U := by
  unfold historyGaugeFactor
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjk := Finset.mem_range.1 hj
  rw [D.gaugeSites_congr hb (fun i hi ↦ ho i (hi.trans hjk)) (by rw [ho j hjk])]

/-- **`𝟏_h = 𝟏_{h|_k} 𝟏_{k+1}(𝗈_{k+1})`** (II-5-14, L33831–33833). -/
theorem historyEvent_succ (h : D.HistoryRecord x N K) (k : ℕ) :
    D.historyEvent x N K h (k + 1) = D.historyEvent x N K h k ∩ D.outcomeEvent x N K h k := by
  unfold historyEvent
  rw [Finset.range_add_one, Finset.set_biInter_insert, Set.inter_comm]

/-- **`𝔊_h = 𝔊_{h|_k} 𝔊_k(V_k; P_{k+1}″)`** (II-5-14, L33834–33837). -/
theorem historyGaugeFactor_succ (h : D.HistoryRecord x N K) (k : ℕ)
    (U : LevelField ι n D.L N K) :
    D.historyGaugeFactor x N K h (k + 1) U =
      D.historyGaugeFactor x N K h k U *
        D.stepGaugeFactor x N K k (D.blockField N K k U) (D.gaugeSites x N K h k) :=
  Finset.prod_range_succ _ _

/-- **The event of a history through step `j` is that of its restriction** `h|_j`. -/
theorem historyEvent_restrict (h : D.HistoryRecord x N K) (j : ℕ) :
    D.historyEvent x N K (h.restrict j) j = D.historyEvent x N K h j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [historyEvent]
  · exact D.historyEvent_congr (h.restrict_bare hj.ne') fun i hi ↦ h.restrict_outcome_of_lt hi

/-- **The gauge factor of a history through step `j` is that of its restriction** `h|_j`. -/
theorem historyGaugeFactor_restrict (h : D.HistoryRecord x N K) (j : ℕ)
    (U : LevelField ι n D.L N K) :
    D.historyGaugeFactor x N K (h.restrict j) j U = D.historyGaugeFactor x N K h j U := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [historyGaugeFactor]
  · exact D.historyGaugeFactor_congr (h.restrict_bare hj.ne')
      (fun i hi ↦ h.restrict_outcome_of_lt hi) U

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- The plaquette part has the selection domain of the history. -/
theorem selectionP_stepPart (h : D.HistoryRecord x N K) (j : ℕ) :
    D.selectionP x N K (h.stepPart j) j = D.selectionP x N K h j :=
  D.selectionP_congr (h := h.stepPart j) (h' := h) rfl fun _ hi ↦ h.stepPart_outcome_of_lt hi

omit [Fintype n] [DecidableEq n] in
/-- The plaquette part has the gauge-fixed sites of the history (`P_t″(𝗉)`). -/
theorem gaugeSites_stepPart (h : D.HistoryRecord x N K) (j : ℕ) :
    D.gaugeSites x N K (h.stepPart j) j = D.gaugeSites x N K h j :=
  D.gaugeSites_congr (h := h.stepPart j) (h' := h) rfl (fun _ hi ↦ h.stepPart_outcome_of_lt hi)
    (h.stepPart_failedP j)

/-- **The outcome event of a step lies in the event of its plaquette part** (`𝟏_t(𝗈_t) ≤
𝟏_t^P(𝗉(𝗈_t))`: the `P`-selector and, at the first step, the bare selector are two of its
factors). -/
theorem outcomeEvent_subset_plaquettePartEvent (h : D.HistoryRecord x N K) (j : ℕ) :
    D.outcomeEvent x N K h j ⊆ D.plaquettePartEvent x N K (h.stepPart j) j := by
  intro U hU
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := hU
  unfold plaquettePartEvent
  rw [D.selectionP_stepPart x N K, h.stepPart_failedP j]
  exact ⟨h1, h2⟩

/-- **A field determines the plaquette part** (the selectors determine `P_t` and, at the first
step, `P₀`: `eq_setOf_of_mem_selectorEvent`): two histories of depth `j + 1` with the same `P₀`
(for `j ≠ 0`) and the same outcomes before step `j + 1` whose plaquette-part events contain the
same field have the same plaquette part. -/
theorem stepPart_eq_of_mem_plaquettePartEvent {j : ℕ} {h₁ h₂ : D.HistoryRecord x N K}
    (hh₁ : D.IsHistory x N K (j + 1) h₁) (hh₂ : D.IsHistory x N K (j + 1) h₂)
    (hb : j ≠ 0 → h₁.bare = h₂.bare) (ho : ∀ i < j, h₁.outcome i = h₂.outcome i)
    {U : LevelField ι n D.L N K} (hU₁ : U ∈ D.plaquettePartEvent x N K (h₁.stepPart j) j)
    (hU₂ : U ∈ D.plaquettePartEvent x N K (h₂.stepPart j) j) :
    h₁.stepPart j = h₂.stepPart j := by
  have hb' : h₁.bare = h₂.bare := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have e (g : D.HistoryRecord x N K)
          (hg : U ∈ D.plaquettePartEvent x N K (g.stepPart 0) 0) :
          g.bare = {q | q ∈ Set.univ ∧ U ∉ D.barePass x N K q} := by
        have hB := hg.2
        rw [ite_eq_left rfl] at hB
        exact eq_setOf_of_mem_selectorEvent (Set.subset_univ _) hB
      rw [e h₁ hU₁, e h₂ hU₂]
    · exact hb hj.ne'
  have hsel : D.selectionP x N K h₁ j = D.selectionP x N K h₂ j :=
    D.selectionP_congr hb' ho
  have hsub : ∀ g : D.HistoryRecord x N K, D.IsHistory x N K (j + 1) g →
      ((g.stepPart j).outcome j).failedP ⊆ D.selectionP x N K (g.stepPart j) j := fun g hg ↦ by
    rw [g.stepPart_failedP j, D.selectionP_stepPart x N K]
    exact (hg.2.2 j (Nat.lt_succ_self j)).1
  have e₁ := eq_setOf_of_mem_selectorEvent (hsub h₁ hh₁) hU₁.1
  have e₂ := eq_setOf_of_mem_selectorEvent (hsub h₂ hh₂) hU₂.1
  rw [D.selectionP_stepPart x N K] at e₁ e₂
  rw [hsel] at e₁
  have hP : (h₁.outcome j).failedP = (h₂.outcome j).failedP := by
    rw [← h₁.stepPart_failedP j, ← h₂.stepPart_failedP j, e₁, e₂]
  refine HistoryRecord.ext hb' (funext fun i ↦ ?_)
  rcases lt_trichotomy i j with hi | rfl | hi
  · rw [h₁.stepPart_outcome_of_lt hi, h₂.stepPart_outcome_of_lt hi, ho i hi]
  · simp only [HistoryRecord.stepPart, lt_irrefl, ↓reduceIte, hP]
  · simp only [HistoryRecord.stepPart, lt_asymm hi, hi.ne', ↓reduceIte]

open Classical in
/-- **(α) of the proof of (II-5-73), PROVED** (YM3_main.tex L34097–34103, "Summing the `Q` and
fluctuation outcomes gives `∑_{𝗈_t : 𝗉(𝗈_t) = 𝗉} 𝔴_{(h′, 𝗈_t)} = e_𝗉 𝔊_{t-1}(V_{t-1}; P″)`", and
"their partition of one", L34131): for `h′ ∈ ℋ_j`, the extensions `S = {h ∈ ℋ_{j+1} : h|_j = h′}`
and their plaquette parts, `∑_{h ∈ S} 𝔴_h = ∑_𝗉 e_𝗉 𝔊_j(V_j; P_{j+1}″(𝗉))` and `∑_𝗉 e_𝗉 = 𝔴_{h′}` at
every bare field — at the admitted constants, `x_0, …, x_j > 1` and the cells of `𝒫_1, …, 𝒫_{j+1}`
tiling the bare torus. A field `U` with `𝔴_{h′}(U) ≠ 0` passes exactly one history `h₀` of depth
`j + 1` (Prop II-5-46, `existsUnique_isHistory_mem_historyEvent`), `h₀|_j = h′` by the uniqueness at
depth `j`, every extension passed by `U` is `h₀`, and every plaquette part whose event contains
`U` is that of `h₀` (`stepPart_eq_of_mem_plaquettePartEvent`). -/
theorem sum_historyWeight_eq_sum_plaquettePartWeight (hD : D.HistoryAdmission) {j : ℕ}
    (hj : j < K) (hx : ∀ i < j + 1, 1 < x i)
    (hn : ∀ i < j + 1, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K)
    {h' : D.HistoryRecord x N K} (hh' : D.IsHistory x N K j h')
    (hfin : {h : D.HistoryRecord x N K | D.IsHistory x N K (j + 1) h}.Finite)
    (U : LevelField ι n D.L N K) :
    (∑ h ∈ {h ∈ hfin.toFinset | h.restrict j = h'}, D.historyWeight x N K h (j + 1) U =
      ∑ p ∈ {h ∈ hfin.toFinset | h.restrict j = h'}.image (·.stepPart j),
        D.plaquettePartWeight x N K h' p j U *
          D.stepGaugeFactor x N K j (D.blockField N K j U) (D.gaugeSites x N K p j)) ∧
    ∑ p ∈ {h ∈ hfin.toFinset | h.restrict j = h'}.image (·.stepPart j),
      D.plaquettePartWeight x N K h' p j U = D.historyWeight x N K h' j U := by
  have hS : ∀ h, h ∈ {h ∈ hfin.toFinset | h.restrict j = h'} ↔
      D.IsHistory x N K (j + 1) h ∧ h.restrict j = h' := fun h ↦ by
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  -- the weight of an extension
  have hw : ∀ h ∈ {h ∈ hfin.toFinset | h.restrict j = h'},
      D.historyWeight x N K h (j + 1) U = D.historyWeight x N K h' j U *
        (D.outcomeEvent x N K h j).indicator 1 U *
        D.stepGaugeFactor x N K j (D.blockField N K j U) (D.gaugeSites x N K (h.stepPart j) j) :=
    fun h hh ↦ by
      have hr := ((hS h).1 hh).2
      rw [historyWeight, historyWeight,
        D.historyEvent_succ, Set.inter_indicator_one, D.historyGaugeFactor_succ,
        D.gaugeSites_stepPart, ← hr, D.historyEvent_restrict, D.historyGaugeFactor_restrict]
      simp only [Pi.mul_apply]
      ring
  by_cases hU : U ∈ D.historyEvent x N K h' j
  swap
  · have h0 : D.historyWeight x N K h' j U = 0 := by
      simp [historyWeight, hU]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_congr rfl hw]
      simp [h0, plaquettePartWeight]
    · simp [plaquettePartWeight, h0]
  -- the passed history of depth `j + 1`
  obtain ⟨h₀, ⟨hh₀, hU₀⟩, huniq⟩ :=
    D.existsUnique_isHistory_mem_historyEvent x N K hD (k := j + 1) hj hx hn U
  rw [D.historyEvent_succ] at hU₀
  have hr : h₀.restrict j = h' :=
    (D.existsUnique_isHistory_mem_historyEvent x N K hD (k := j) hj.le
      (fun i hi ↦ hx i (by omega)) (fun i hi ↦ hn i (by omega)) U).unique
      ⟨D.isHistory_restrict x N K hh₀ (Nat.le_succ j), by
        rw [D.historyEvent_restrict]; exact hU₀.1⟩ ⟨hh', hU⟩
  have hmem₀ : h₀ ∈ {h ∈ hfin.toFinset | h.restrict j = h'} := (hS h₀).2 ⟨hh₀, hr⟩
  have hP₀ : U ∈ D.plaquettePartEvent x N K (h₀.stepPart j) j :=
    D.outcomeEvent_subset_plaquettePartEvent x N K h₀ j hU₀.2
  -- the data an extension shares with `h₀`
  have hshare : ∀ h ∈ {h ∈ hfin.toFinset | h.restrict j = h'},
      (j ≠ 0 → h.bare = h₀.bare) ∧ ∀ i < j, h.outcome i = h₀.outcome i := fun h hh ↦ by
    have hr' := ((hS h).1 hh).2
    refine ⟨fun hj0 ↦ ?_, fun i hi ↦ ?_⟩
    · rw [← h.restrict_bare hj0, hr', ← hr, h₀.restrict_bare hj0]
    · rw [← h.restrict_outcome_of_lt hi, hr', ← hr, h₀.restrict_outcome_of_lt hi]
  have hpart : ∀ h ∈ {h ∈ hfin.toFinset | h.restrict j = h'},
      U ∈ D.plaquettePartEvent x N K (h.stepPart j) j → h.stepPart j = h₀.stepPart j :=
    fun h hh hUh ↦ D.stepPart_eq_of_mem_plaquettePartEvent x N K ((hS h).1 hh).1 hh₀
      (hshare h hh).1 (hshare h hh).2 hUh hP₀
  have hext : ∀ h ∈ {h ∈ hfin.toFinset | h.restrict j = h'},
      U ∈ D.outcomeEvent x N K h j → h = h₀ := fun h hh hUo ↦ by
    refine huniq h ⟨((hS h).1 hh).1, ?_⟩
    rw [D.historyEvent_succ, ← D.historyEvent_restrict, ((hS h).1 hh).2]
    exact ⟨hU, hUo⟩
  have hmemP₀ : h₀.stepPart j ∈ {h ∈ hfin.toFinset | h.restrict j = h'}.image (·.stepPart j) :=
    Finset.mem_image_of_mem (fun h ↦ h.stepPart j) hmem₀
  have hone : ∑ p ∈ {h ∈ hfin.toFinset | h.restrict j = h'}.image (·.stepPart j),
      (D.plaquettePartEvent x N K p j).indicator (1 : LevelField ι n D.L N K → ℝ) U = 1 := by
    rw [Finset.sum_eq_single_of_mem (h₀.stepPart j) hmemP₀ fun p hp hne ↦ ?_,
      Set.indicator_of_mem hP₀, Pi.one_apply]
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hp
    exact Set.indicator_of_notMem (fun hUh ↦ hne (hpart h hh hUh)) _
  have hα' : ∑ p ∈ {h ∈ hfin.toFinset | h.restrict j = h'}.image (·.stepPart j),
      D.plaquettePartWeight x N K h' p j U = D.historyWeight x N K h' j U := by
    simp only [plaquettePartWeight]
    rw [← Finset.mul_sum, hone, mul_one]
  refine ⟨?_, hα'⟩
  rw [Finset.sum_congr rfl hw, Finset.sum_eq_single_of_mem h₀ hmem₀ ?_,
    Finset.sum_eq_single_of_mem (h₀.stepPart j) hmemP₀ ?_]
  · simp only [plaquettePartWeight, Set.indicator_of_mem hU₀.2, Set.indicator_of_mem hP₀,
      Pi.one_apply]
  · intro p hp hne
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hp
    simp only [plaquettePartWeight]
    rw [Set.indicator_of_notMem (fun hUh ↦ hne (hpart h hh hUh)), mul_zero, zero_mul]
  · intro h hh hne
    rw [Set.indicator_of_notMem (fun hUo ↦ hne (hext h hh hUo)), mul_zero, zero_mul]

/-- **The one-step identity of (II-5-73) from its plaquette parts** (YM3_main.tex L34095–34133,
proof of (II-5-73): "For fixed `h′` and plaquette part `𝗉` … Summing (II-5-65) over the
plaquette parts and using their partition of one yields `∑_{h : h|_{t-1} = h′} τ_h[ς] =
𝐓 τ_{h′}[ς]`"): for the extensions `S` of `h′` at step `t = j + 1` and a finite set `𝒫` of
plaquette parts with (α) `∑_{h ∈ S} 𝔴_h = ∑_𝗉 e_𝗉 𝔊_j(V_j; P″(𝗉))` (the `Q` and fluctuation
outcomes summed at a fixed plaquette part, L34100–34103) and `∑_𝗉 e_𝗉 = 𝔴_{h′}` (the partition of
one, L34131), (β) every `e_𝗉` invariant under the residual gauge transformations of `P″(𝗉)`
(L34109–34110: "the covariance proved above leaves `e_𝗉` unchanged"), and the domain check (every
mean of `𝔊_j(V_j; P″(𝗉))` exists where `e_𝗉 ≠ 0`, II-5-41 + I-3-37, L34082–34093): for every
bounded Borel gauge-invariant `ς`, `∑_{h ∈ S} τ_h[ς] = (ℳ^{j+1})_*(𝔴_{h′} ς dU)` — under the
I-3-37 instance at `ω_M` (`hT`), for Borel one-step maps (`hA`, I-3-55), positive couplings
`x_0, …, x_j` and `ε_j > 0`. Each plaquette part is (II-5-65) (`integral_stepGaugeFactor_mul_eq`)
at `F = 𝟏_s(V_{j+1}) e_𝗉 ς`, invariant since `V_{j+1}` is (`blockField_succ_residualGauge`). This
is a REDUCTION of the one-step identity to (α), (β) and the domain check; (α) is discharged in
`sum_historyComplexMeasure_restrict_eq`, (β) and the domain check are owed (Divergences
YM3-HIST-GEOMETRY). -/
theorem sum_historyComplexMeasure_of_plaquetteParts
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L))
    (hA : ∀ i, Measurable (stepMean D N i)) {j : ℕ} (hj : j < K)
    (hx : ∀ i ≤ j, 0 < x i) (hε : 0 < smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹)
    (h' : D.HistoryRecord x N K) (S PP : Finset (D.HistoryRecord x N K))
    (hα : ∀ U, ∑ h ∈ S, D.historyWeight x N K h (j + 1) U =
      ∑ p ∈ PP, D.plaquettePartWeight x N K h' p j U *
        D.stepGaugeFactor x N K j (D.blockField N K j U) (D.gaugeSites x N K p j))
    (hα' : ∀ U, ∑ p ∈ PP, D.plaquettePartWeight x N K h' p j U = D.historyWeight x N K h' j U)
    (hβ : ∀ p ∈ PP, ∀ (v : noncentralSites D.L (towerSize D.L N (K - (j + 1)))
        (D.gaugeSites x N K p j) → Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K),
      D.plaquettePartWeight x N K h' p j (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (D.residualGauge N K j (D.gaugeSites x N K p j) v)
          U) = D.plaquettePartWeight x N K h' p j U)
    (hdom : ∀ p ∈ PP, ∀ U, D.plaquettePartWeight x N K h' p j U ≠ 0 →
      ∀ y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) (D.gaugeSites x N K p j),
        HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
          (stepField D.L N K j (D.blockField N K j U)) y))
    (ς : LevelField ι n D.L N K → ℂ) (hςm : Measurable ς) (hςb : ∃ C, ∀ U, ‖ς U‖ ≤ C)
    (hςu : ∀ (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n D.L N K),
      ς (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ς U) :
    ∑ h ∈ S, D.historyComplexMeasure x N K h (j + 1) ς =
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
          specialUnitaryHaar n).withDensityᵥ
        fun U ↦ (D.historyWeight x N K h' j U : ℂ) * ς U).map (D.blockField N K (j + 1)) := by
  obtain ⟨Cς, hCς⟩ := hςb
  have hM := D.measurable_blockField N K hA (j + 1)
  have hint : ∀ f : LevelField ι n D.L N K → ℂ, Measurable f → (∃ C, ∀ U, ‖f U‖ ≤ C) →
      Integrable f (Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar n) := fun f hf ⟨C, hC⟩ ↦
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  -- the densities `f ς` of bounded Borel real `f`
  have hfς : ∀ f : LevelField ι n D.L N K → ℝ, Measurable f → (∃ C, ∀ U, |f U| ≤ C) →
      Measurable (fun U ↦ (f U : ℂ) * ς U) ∧ ∃ C, ∀ U, ‖(f U : ℂ) * ς U‖ ≤ C :=
    fun f hf ⟨C, hC⟩ ↦ ⟨(Complex.measurable_ofReal.comp hf).mul hςm, C * Cς, fun U ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hC U) (hCς U) (norm_nonneg _) ((abs_nonneg _).trans (hC U))⟩
  obtain ⟨Cw, hCw⟩ := D.exists_abs_historyWeight_le x N K h' j fun i hi ↦ hx i hi.le
  have he : ∀ p, Measurable (D.plaquettePartWeight x N K h' p j) ∧
      ∃ C, ∀ U, |D.plaquettePartWeight x N K h' p j U| ≤ C := fun p ↦
    ⟨D.measurable_plaquettePartWeight x N K hA h' p j, Cw, fun U ↦
      (D.abs_plaquettePartWeight_le x N K h' p j U).trans (hCw U)⟩
  refine VectorMeasure.ext fun s hs ↦ ?_
  have hMs := hM hs
  -- the left side: `∫_{ℳ^{j+1} ∈ s} (∑_h 𝔴_h) ς dU`
  have hL : ∀ h ∈ S, D.historyComplexMeasure x N K h (j + 1) ς s =
      ∫ U in D.blockField N K (j + 1) ⁻¹' s, (D.historyWeight x N K h (j + 1) U : ℂ) * ς U
        ∂(Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
          specialUnitaryHaar n) := fun h _ ↦ by
    have H := hfς _ (D.measurable_historyWeight N K hA x h (j + 1))
      (D.exists_abs_historyWeight_le x N K h (j + 1) fun i hi ↦ hx i (Nat.lt_succ_iff.1 hi))
    rw [historyComplexMeasure, VectorMeasure.map_apply _ hM hs,
      withDensityᵥ_apply (hint _ H.1 H.2) hMs]
  -- each plaquette part: (II-5-65) at `F = 𝟏_s(V_{j+1}) e_𝗉 ς`
  have hP : ∀ p ∈ PP,
      ∫ U in D.blockField N K (j + 1) ⁻¹' s,
          (D.stepGaugeFactor x N K j (D.blockField N K j U) (D.gaugeSites x N K p j) : ℂ) *
            ((D.plaquettePartWeight x N K h' p j U : ℂ) * ς U)
        ∂(Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
          specialUnitaryHaar n) =
      ∫ U in D.blockField N K (j + 1) ⁻¹' s, (D.plaquettePartWeight x N K h' p j U : ℂ) * ς U
        ∂(Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
          specialUnitaryHaar n) := fun p hp ↦ by
    have H := hfς _ (he p).1 (he p).2
    have hind : ∀ U, (D.blockField N K (j + 1) ⁻¹' s).indicator (fun U ↦
        (D.stepGaugeFactor x N K j (D.blockField N K j U) (D.gaugeSites x N K p j) : ℂ) *
          ((D.plaquettePartWeight x N K h' p j U : ℂ) * ς U)) U =
        (D.stepGaugeFactor x N K j (D.blockField N K j U) (D.gaugeSites x N K p j) : ℂ) *
          (D.blockField N K (j + 1) ⁻¹' s).indicator
            (fun U ↦ (D.plaquettePartWeight x N K h' p j U : ℂ) * ς U) U := fun U ↦ by
      by_cases hU : U ∈ D.blockField N K (j + 1) ⁻¹' s
      · simp only [Set.indicator_of_mem hU]
      · simp only [Set.indicator_of_notMem hU, mul_zero]
    rw [← integral_indicator hMs, ← integral_indicator hMs, integral_congr_ae (ae_of_all _ hind)]
    refine D.integral_stepGaugeFactor_mul_eq x N K hT hA hj _ (hx j le_rfl) hε
      (H.1.indicator hMs) (fun v U ↦ ?_) (fun U hU y hy ↦ ?_)
    · have hmem : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (D.residualGauge N K j (D.gaugeSites x N K p j) v) U ∈
              D.blockField N K (j + 1) ⁻¹' s ↔ U ∈ D.blockField N K (j + 1) ⁻¹' s := by
        rw [Set.mem_preimage, Set.mem_preimage, D.blockField_succ_residualGauge N K hT hj]
      by_cases hU : U ∈ D.blockField N K (j + 1) ⁻¹' s
      · rw [Set.indicator_of_mem (hmem.2 hU), Set.indicator_of_mem hU, hβ p hp, hςu]
      · rw [Set.indicator_of_notMem (mt hmem.1 hU), Set.indicator_of_notMem hU]
    · refine hdom p hp U (fun h0 ↦ hU ?_) y hy
      simp [Set.indicator, h0]
  have hS : ∀ h ∈ S, Integrable (fun U ↦ (D.historyWeight x N K h (j + 1) U : ℂ) * ς U)
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar n).restrict (D.blockField N K (j + 1) ⁻¹' s)) := fun h _ ↦ by
    have H := hfς _ (D.measurable_historyWeight N K hA x h (j + 1))
      (D.exists_abs_historyWeight_le x N K h (j + 1) fun i hi ↦ hx i (Nat.lt_succ_iff.1 hi))
    exact (hint _ H.1 H.2).restrict
  have hG : ∀ p ∈ PP, Integrable (fun U ↦
      (D.stepGaugeFactor x N K j (D.blockField N K j U) (D.gaugeSites x N K p j) : ℂ) *
        ((D.plaquettePartWeight x N K h' p j U : ℂ) * ς U))
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar n).restrict (D.blockField N K (j + 1) ⁻¹' s)) := fun p _ ↦ by
    have H := hfς _ (he p).1 (he p).2
    obtain ⟨CF, hCF⟩ := H.2
    obtain ⟨CG, hCG⟩ := D.exists_abs_stepGaugeFactor_le x N K (D.gaugeSites x N K p j)
      (hx j le_rfl)
    have hm : Measurable fun U ↦
        (D.stepGaugeFactor x N K j (D.blockField N K j U) (D.gaugeSites x N K p j) : ℂ) *
          ((D.plaquettePartWeight x N K h' p j U : ℂ) * ς U) :=
      (Complex.measurable_ofReal.comp (D.measurable_stepGaugeFactor_blockField x N K hA _)).mul H.1
    refine (hint _ hm ⟨CG * CF, fun U ↦ ?_⟩).restrict
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hCG (D.blockField N K j U)) (hCF U) (norm_nonneg _)
      ((abs_nonneg _).trans (hCG (D.blockField N K j U)))
  have he' : ∀ p ∈ PP, Integrable (fun U ↦ (D.plaquettePartWeight x N K h' p j U : ℂ) * ς U)
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar n).restrict (D.blockField N K (j + 1) ⁻¹' s)) := fun p _ ↦ by
    have H := hfς _ (he p).1 (he p).2
    exact (hint _ H.1 H.2).restrict
  have hpt : ∀ U, ∑ h ∈ S, (D.historyWeight x N K h (j + 1) U : ℂ) * ς U =
      ∑ p ∈ PP, (D.stepGaugeFactor x N K j (D.blockField N K j U) (D.gaugeSites x N K p j) : ℂ) *
        ((D.plaquettePartWeight x N K h' p j U : ℂ) * ς U) := fun U ↦ by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hα U, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    push_cast
    ring
  have hpt' : ∀ U, ∑ p ∈ PP, (D.plaquettePartWeight x N K h' p j U : ℂ) * ς U =
      (D.historyWeight x N K h' j U : ℂ) * ς U := fun U ↦ by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hα' U]
  have hR := hfς _ (D.measurable_historyWeight N K hA x h' j) ⟨Cw, hCw⟩
  rw [VectorMeasure.map_apply _ hM hs, withDensityᵥ_apply (hint _ hR.1 hR.2) hMs]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl hL, ← integral_finsetSum _ hS]
  simp only [hpt]
  rw [integral_finsetSum _ hG, Finset.sum_congr rfl hP, ← integral_finsetSum _ he']
  simp only [hpt']


/-- **The weight of a history through step `j` is that of its restriction** `h|_j`. -/
theorem historyWeight_restrict (h : D.HistoryRecord x N K) (j : ℕ)
    (U : LevelField ι n D.L N K) :
    D.historyWeight x N K (h.restrict j) j U = D.historyWeight x N K h j U := by
  rw [historyWeight, historyWeight, D.historyEvent_restrict, D.historyGaugeFactor_restrict]

/-- **The support of a plaquette-part weight** lies in the event of the history and in that of the
plaquette part (`e_𝗉 = 𝟏_{h′} 𝔊_{h′} 𝟏_t^P(𝗉)`). -/
theorem mem_of_plaquettePartWeight_ne_zero {h' p : D.HistoryRecord x N K} {j : ℕ}
    {U : LevelField ι n D.L N K} (hU : D.plaquettePartWeight x N K h' p j U ≠ 0) :
    U ∈ D.historyEvent x N K h' j ∧ U ∈ D.plaquettePartEvent x N K p j := by
  classical
  by_contra hc
  refine hU ?_
  unfold plaquettePartWeight historyWeight
  by_cases h1 : U ∈ D.historyEvent x N K h' j
  · simp [Set.indicator_of_notMem fun h2 ↦ hc ⟨h1, h2⟩]
  · simp [Set.indicator_of_notMem h1]

open Classical in
/-- **The one-step identity of (II-5-73) with (α) proved** (YM3_main.tex L34095–34133): for
`h′ ∈ ℋ_j`, the extensions `S = {h ∈ ℋ_{j+1} : h|_j = h′}` satisfy
`∑_{h ∈ S} τ_h[ς] = (ℳ^{j+1})_*(𝔴_{h′} ς dU)` for every bounded Borel gauge-invariant `ς` — at the
admitted constants, `x_0, …, x_j > 1`, the cells of `𝒫_1, …, 𝒫_{j+1}` tiling the bare torus, the
I-3-37 instance at `ω_M` (`hT`) and Borel one-step maps (`hA`, I-3-55), given the two owed inputs
of the source's proof: (β) `𝔴_{h′}` is invariant under the residual gauges of step `j + 1`
(`hβ`; L34109–34110 "the covariance proved above leaves `e_𝗉` unchanged", from the covariance of
the tests, L33937–33953 — the factor `𝟏_t^P(𝗉)` is proved invariant,
`gaugeTransform_mem_plaquettePartEvent_iff`), and the domain check (`hdom`; L34082–34093: on the
support of `𝟏_{h′} 𝟏_t^P(𝗉)` every mean `V_j(y, x)` of `𝔊_j(·; P_t″(𝗉))` exists, II-5-41 +
I-3-37). (α) is `sum_historyWeight_eq_sum_plaquettePartWeight`. A REDUCTION of the one-step
identity to (β) and the domain check (Divergences YM3-HIST-GEOMETRY). -/
theorem sum_historyComplexMeasure_restrict_eq (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (hA : ∀ i, Measurable (stepMean D N i))
    {j : ℕ} (hj : j < K) (hx : ∀ i < j + 1, 1 < x i)
    (hn : ∀ i < j + 1, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K)
    {h' : D.HistoryRecord x N K} (hh' : D.IsHistory x N K j h')
    (hfin : {h : D.HistoryRecord x N K | D.IsHistory x N K (j + 1) h}.Finite)
    (hβ : ∀ (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
      (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
        Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K),
      D.historyWeight x N K h' j (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (D.residualGauge N K j P v) U) =
        D.historyWeight x N K h' j U)
    (hdom : ∀ h ∈ {h ∈ hfin.toFinset | h.restrict j = h'}, ∀ U ∈ D.historyEvent x N K h j,
      U ∈ D.plaquettePartEvent x N K (h.stepPart j) j →
      ∀ y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) (D.gaugeSites x N K h j),
        HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
          (stepField D.L N K j (D.blockField N K j U)) y))
    (ς : LevelField ι n D.L N K → ℂ) (hςm : Measurable ς) (hςb : ∃ C, ∀ U, ‖ς U‖ ≤ C)
    (hςu : ∀ (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n D.L N K),
      ς (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ς U) :
    ∑ h ∈ {h ∈ hfin.toFinset | h.restrict j = h'}, D.historyComplexMeasure x N K h (j + 1) ς =
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
          specialUnitaryHaar n).withDensityᵥ
        fun U ↦ (D.historyWeight x N K h' j U : ℂ) * ς U).map (D.blockField N K (j + 1)) := by
  have hα := D.sum_historyWeight_eq_sum_plaquettePartWeight x N K hD hj hx hn hh' hfin
  have hxj : 1 < x j := hx j (Nat.lt_succ_self j)
  have hε : 0 < smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ :=
    smallFieldThreshold_pos hD.A₀_pos _ (inv_pos.2 (Real.sqrt_pos.2 (by linarith)))
      (inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).2 (by simpa using hxj)))
  refine D.sum_historyComplexMeasure_of_plaquetteParts x N K hT hA hj
    (fun i hi ↦ lt_trans zero_lt_one (hx i (Nat.lt_succ_of_le hi))) hε h' _ _
    (fun U ↦ (hα U).1) (fun U ↦ (hα U).2) ?_ ?_ ς hςm hςb hςu
  · intro p _ v U
    exact D.plaquettePartWeight_gaugeTransform_residualGauge x N K hT hj h' p _ v U (hβ _ v U)
  · intro p hp U hU y hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hU₁, hU₂⟩ := D.mem_of_plaquettePartWeight_ne_zero x N K hU
    have hr : h.restrict j = h' := (Finset.mem_filter.1 hh).2
    rw [← hr, D.historyEvent_restrict] at hU₁
    rw [D.gaugeSites_stepPart] at hy
    exact hdom h hh U hU₁ hU₂ y hy

open Classical in
/-- **(II-5-73), reduced to (β) and the domain check** (YM3_main.tex (II-5-73) and its proof,
L34095–34136): `∑_{h ∈ ℋ_k} τ_h[ς] = (ℳ^k)_*(ς dU)` for every bounded Borel gauge-invariant `ς`,
`k ≤ K` — at the admitted constants, `x_0, …, x_{k-1} > 1`, the cells of `𝒫_1, …, 𝒫_k` tiling
the bare torus, the I-3-37 instance at `ω_M` (`hT`) and Borel one-step maps (`hA`, I-3-55), given
at every step `t = j + 1 ≤ k` the two owed inputs of the source's proof: (β) the weight of every
`h′ ∈ ℋ_j` is invariant under the residual gauges of step `t` (`hβ`; L34109–34110, from the
covariance of the tests, L33937–33953), and the domain check (`hdom`; L34082–34093: on the support
of `𝟏_{h|_j} 𝟏_t^P(𝗉)` every mean of `𝔊_j(·; P_t″(𝗉))` exists, II-5-41 + I-3-37). The induction
(`sum_historyComplexMeasure_eq_of_step`), the one-step identity
(`sum_historyComplexMeasure_restrict_eq`), (α), (II-5-65), the invariance of `V_t` and of the
plaquette parts are proved. A REDUCTION of (II-5-73) to (β) and the domain check (Divergences
YM3-HIST-GEOMETRY); `hT` and `hA` are discharged at two colours and `d ≤ 3`
(`isLieMeanThreshold_meanThreshold_fin_two`, `ConstructionData.measurable_stepMean`). -/
theorem sum_historyComplexMeasure_eq (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (hA : ∀ i, Measurable (stepMean D N i))
    {k : ℕ} (hk : k ≤ K) (hx : ∀ i < k, 1 < x i)
    (hn : ∀ i < k, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K)
    (hfin : ∀ j ≤ k, {h : D.HistoryRecord x N K | D.IsHistory x N K j h}.Finite)
    (hβ : ∀ j < k, ∀ h' : D.HistoryRecord x N K, D.IsHistory x N K j h' →
      ∀ (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
        (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
          Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K),
      D.historyWeight x N K h' j (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (D.residualGauge N K j P v) U) =
        D.historyWeight x N K h' j U)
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
  D.sum_historyComplexMeasure_eq_of_step x N K hA ς hk hfin fun j hj h' hh' ↦
    D.sum_historyComplexMeasure_restrict_eq x N K hD hT hA (by omega)
      (fun i hi ↦ hx i (by omega)) (fun i hi ↦ hn i (by omega)) hh' (hfin (j + 1) hj)
      (hβ j hj h' hh')
      (fun h hh U hU₁ hU₂ y hy ↦ hdom j hj h
        ((hfin (j + 1) hj).mem_toFinset.1 (Finset.mem_filter.1 hh).1) U hU₁ hU₂ y hy)
      ς hςm hςb hςu

end ConstructionData

end LatticeGauge.LargeField
