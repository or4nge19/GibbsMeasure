/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryPartition
public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryBorel
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbitDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMeanGauge

/-!
# Gauge covariance of the block fields, the group means and the gauge factors

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-tests-proof (L33937–33953, "We also need
covariance of the tests") and the proof of (II-5-73) (L34106–34110): the covariance of the actual
averages, `ℳ^j(U^ṽ) = (ℳ^j U)^{s_j}` (L33940–33941), the invariance of the action and of the
plaquette norms, and the invariance of the earlier gauge factors under block-constant gauges.

* `isGroupMean_conj_iff`, `hasUniqueGroupMean_conj_iff`, `groupMean_conj`: the unique group mean
  (I-3-23, L896–903) is covariant under conjugation (the norms are conjugation invariant, the
  series logarithm is conjugated).
* `gaugeFactor_gaugeTransform_comp_torusBlockIndex`: a gauge constant on the blocks leaves the
  gauge factor `𝔊(V; P″; 𝗑, ε)` unchanged (L33951–33952: "The earlier gauge factors are invariant
  as well, since their contour means are conjugated by a common block value").
* `towerIndex_towerLift_of_eq`, `stepField_gaugeTransform`: the finest lift read at an equal level,
  and the gauge covariance of a level field read on the fine torus of a step (`castSite`).
* `ConstructionData.stepMean_gaugeTransform`: the one-step maps are gauge covariant (I-3-56 at
  `ω_M`) — the carrier's `lieMeanExtendedBlockAverageMap_gaugeTransform` under the premise
  `hT : IsLieMeanThreshold ι n L ω_M`, **the I-3-37 instance at `ω_M`**, discharged at two colours
  and `d ≤ 3` by `isLieMeanThreshold_meanThreshold_fin_two` (ExtendedBlockAverage/LieMeanThreshold).
  `blockField_gaugeTransform`: `ℳ^j(U^u) = (ℳ^j U)^{u ∘ towerLift}` (L33940–33941).
* `ConstructionData.wilsonAction_gaugeTransform`, `maxCurvature_gaugeTransform`: the action
  `A_K` (L62947) and the largest plaquette norm on a region (L33948: "plaquette norms are
  unchanged") are gauge invariant.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### Conjugation covariance of the unique group mean -/

section Mean

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- `(g a g⁻¹ : SU(n))` read in the matrices is `g a (star g)`. -/
theorem coe_mul_mul_inv_specialUnitary (g a : Matrix.specialUnitaryGroup n ℂ) :
    ((g * a * g⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      (g : Matrix n n ℂ) * a * star (g : Matrix n n ℂ) :=
  rfl

/-- **The series logarithm is covariant under conjugation by `SU(n)`**
(`NormedSpace.seriesLog_units_conj`). -/
theorem seriesLog_coe_mul_mul_star (g : Matrix.specialUnitaryGroup n ℂ) (a : Matrix n n ℂ) :
    NormedSpace.seriesLog ℂ ((g : Matrix n n ℂ) * a * star (g : Matrix n n ℂ)) =
      (g : Matrix n n ℂ) * NormedSpace.seriesLog ℂ a * star (g : Matrix n n ℂ) :=
  NormedSpace.seriesLog_units_conj ℂ (⟨g, star (g : Matrix n n ℂ),
    Matrix.mem_unitaryGroup_iff.1 (Matrix.specialUnitaryGroup_le_unitaryGroup g.2),
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)⟩ :
      (Matrix n n ℂ)ˣ) a

/-- **Conjugation moves a group mean** (YM3_main.tex I-3-23, L896–903): `W` is a group mean of `V`
iff `g W g⁻¹` is one of `(g V_i g⁻¹)_i` — the distances to `1` are conjugation invariant
(`norm_coe_specialUnitary_mul_mul_inv_sub_one`) and the logarithms are conjugated
(`seriesLog_coe_mul_mul_star`). -/
theorem isGroupMean_conj_iff {V : κ → Matrix.specialUnitaryGroup n ℂ}
    {W g : Matrix.specialUnitaryGroup n ℂ} :
    IsGroupMean (fun i ↦ g * V i * g⁻¹) (g * W * g⁻¹) ↔ IsGroupMean V W := by
  have e (i : κ) : g * V i * g⁻¹ * (g * W * g⁻¹)⁻¹ = g * (V i * W⁻¹) * g⁻¹ := by group
  have hsg : star (g : Matrix n n ℂ) * g = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have hsum : ∑ i, NormedSpace.seriesLog ℂ
      ((g * (V i * W⁻¹) * g⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      (g : Matrix n n ℂ) * (∑ i, NormedSpace.seriesLog ℂ
        ((V i * W⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) *
          star (g : Matrix n n ℂ) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ seriesLog_coe_mul_mul_star g _
  have hnorm (i : κ) :
      ‖((g * (V i * W⁻¹) * g⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ =
        ‖((V i * W⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ :=
    norm_coe_specialUnitary_mul_mul_inv_sub_one g _
  unfold IsGroupMean
  simp only [e, hnorm, hsum]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero, zero_mul]⟩
  have h' := congrArg (fun M ↦ star (g : Matrix n n ℂ) * M * g) h
  simp only [mul_zero, zero_mul] at h'
  rwa [← mul_assoc, ← mul_assoc, hsg, one_mul, mul_assoc, hsg, mul_one] at h'

/-- **Conjugation preserves the unique-mean domain `𝖤_n`.** -/
theorem hasUniqueGroupMean_conj_iff {V : κ → Matrix.specialUnitaryGroup n ℂ}
    (g : Matrix.specialUnitaryGroup n ℂ) :
    HasUniqueGroupMean (fun i ↦ g * V i * g⁻¹) ↔ HasUniqueGroupMean V := by
  constructor
  · rintro ⟨W, hW, hu⟩
    have e : g * (g⁻¹ * W * g) * g⁻¹ = W := by group
    refine ⟨g⁻¹ * W * g, isGroupMean_conj_iff.1 (by rw [e]; exact hW), fun W' hW' ↦ ?_⟩
    rw [← hu (g * W' * g⁻¹) (isGroupMean_conj_iff.2 hW')]
    group
  · rintro ⟨W, hW, hu⟩
    refine ⟨g * W * g⁻¹, isGroupMean_conj_iff.2 hW, fun W' hW' ↦ ?_⟩
    have e : g * (g⁻¹ * W' * g) * g⁻¹ = W' := by group
    have h' : IsGroupMean V (g⁻¹ * W' * g) := isGroupMean_conj_iff.1 (by rw [e]; exact hW')
    rw [← hu _ h']
    group

/-- **The unique group mean is conjugation covariant**: `Av((g V_i g⁻¹)_i) = g Av(V) g⁻¹` on
`𝖤_n`. -/
theorem groupMean_conj {V : κ → Matrix.specialUnitaryGroup n ℂ} (h : HasUniqueGroupMean V)
    (g : Matrix.specialUnitaryGroup n ℂ) :
    groupMean (fun i ↦ g * V i * g⁻¹) = g * groupMean V * g⁻¹ :=
  (eq_groupMean ((hasUniqueGroupMean_conj_iff g).2 h)
    (isGroupMean_conj_iff.2 (isGroupMean_groupMean h))).symm

end Mean

/-! ### The gauge factor under block-constant gauges -/

section Gauge

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **A block-constant gauge conjugates the contour transports** (YM3_main.tex L33951–33952:
"their contour means are conjugated by a common block value"): for `u = w ∘ torusBlockIndex`,
`blockContours (W^u) x = w(y) · blockContours W x · w(y)⁻¹`, `y` the block of `x` (the contours run
from the centre of that block to `x`). -/
theorem blockContours_gaugeTransform_comp_torusBlockIndex
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (w : (ι → ZMod N) → Matrix.specialUnitaryGroup n ℂ) (x : ι → ZMod (L * N)) :
    blockContours L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (w ∘ torusBlockIndex L N) W) x =
      fun Γ ↦ w (torusBlockIndex L N x) * blockContours L N W x Γ *
        (w (torusBlockIndex L N x))⁻¹ := by
  funext Γ
  simp only [blockContours]
  rw [pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily Γ.2, sum_zsmul_single_one,
    torusBlockCenter_torusBlockIndex_add_torusBlockOffset]
  simp only [Function.comp_apply, torusBlockIndex_torusBlockCenter]

/-- **The gauge-fixing function is conjugation invariant**: it reads its argument through
`‖g - 1‖` and `Re tr g` (CMP 109 (0.15)). -/
theorem gaugeFixing_mul_mul_inv (α ε : ℝ) (g a : Matrix.specialUnitaryGroup n ℂ) :
    gaugeFixing α ε ((g * a * g⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      gaugeFixing α ε (a : Matrix n n ℂ) := by
  have htr : ((g * a * g⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ).trace =
      (a : Matrix n n ℂ).trace := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_cycle, ← Submonoid.coe_mul,
      inv_mul_cancel, OneMemClass.coe_one, one_mul]
  simp only [gaugeFixing, Set.indicator_apply, Set.mem_ofPred_eq,
    norm_coe_specialUnitary_mul_mul_inv_sub_one, gaugeFixingWeight, htr]

/-- **Block-constant gauges leave the gauge factor unchanged** (YM3_main.tex L33951–33952): the
contour means are conjugated by the common block value
(`blockContours_gaugeTransform_comp_torusBlockIndex`, `groupMean_conj`), which preserves their
domain and the gauge-fixing function. -/
theorem gaugeFactor_gaugeTransform_comp_torusBlockIndex
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (P : Finset (ι → ZMod N)) (w : (ι → ZMod N) → Matrix.specialUnitaryGroup n ℂ) (xc ε : ℝ) :
    gaugeFactor L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (w ∘ torusBlockIndex L N) W) P xc ε = gaugeFactor L N W P xc ε := by
  classical
  unfold gaugeFactor
  simp only [blockContours_gaugeTransform_comp_torusBlockIndex, hasUniqueGroupMean_conj_iff]
  split_ifs with h
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    unfold contourVariable
    rw [blockContours_gaugeTransform_comp_torusBlockIndex, groupMean_conj (h x hx),
      gaugeFixing_mul_mul_inv]
  · rfl

end Gauge

/-! ### Lifts and step fields under gauge transformations -/

/-- **The site of level `b` under the finest lift of a site of level `a = b`** is the site itself
read at the level `b` (`towerIndex_towerLift` through `castSite`). -/
theorem towerIndex_towerLift_of_eq {ι : Type*} {L N K a b : ℕ} [NeZero L] [NeZero N]
    (h : a = b) (ha : a ≤ K) (c : ι → ZMod (towerSize L N a)) :
    towerIndex L N K b (towerLift L N K a c) =
      castSite ι (towerSize L N a) (towerSize L N b) c := by
  subst h
  rw [towerIndex_towerLift ha, castSite_self]

/-- **A level field read on the fine torus of a step is gauge covariant**: the step field of
`W^g` is the step field of `W` transformed by `g` read through `castSite`, for `k < K`
(`castSite_add_single`: the cast respects the targets of the links). -/
theorem stepField_gaugeTransform {ι n : Type*} [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L N K k : ℕ} [NeZero L] [NeZero N] (hk : k < K)
    (g : (ι → ZMod (towerSize L N (K - k))) → Matrix.specialUnitaryGroup n ℂ)
    (W : LevelField ι n L N (K - k)) :
    stepField L N K k
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g W) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (g ∘ castSite ι (L * towerSize L N (K - (k + 1))) (towerSize L N (K - k)))
        (stepField L N K k W) := by
  funext l
  simp only [stepField, gaugeTransform_apply, Function.comp_apply, castLink,
    LatticeLink.target]
  rw [castSite_add_single hk]

/-- **The trace of a unitary conjugate**: `tr(g V g⁻¹) = tr V` (the trace is cyclic). -/
theorem trace_coe_mul_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    (g V : unitary (Matrix n n ℂ)) :
    ((g * V * g⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ).trace = (V : Matrix n n ℂ).trace := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_cycle, ← Submonoid.coe_mul,
    inv_mul_cancel, Submonoid.coe_one, one_mul]

/-! ### Covariance of the block fields, the action and the plaquette norms -/

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **The one-step maps `𝓜` are gauge covariant** (YM3_main.tex I-3-56, L1150–1172; L33940–33941:
"The covariance of the actual averages, including their domains"): `𝓜(U^u) = (𝓜 U)^{u ∘ centre}`,
the carrier's `lieMeanExtendedBlockAverageMap_gaugeTransform` under the premise `hT`, **the
I-3-37 instance at `ω_M`** (`isLieMeanThreshold_meanThreshold_fin_two` at two colours and
`d ≤ 3`). -/
theorem stepMean_gaugeTransform (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (j : ℕ)
    (u : (ι → ZMod (towerSize D.L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n D.L N (j + 1)) :
    stepMean D N j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockCenter D.L (towerSize D.L N j)) (stepMean D N j U) :=
  lieMeanExtendedBlockAverageMap_gaugeTransform hT (towerSize D.L N j) u U

/-- **The block fields are gauge covariant** (YM3_main.tex L33940–33941:
`ℳ^j(U^ṽ) = (ℳ^j U)^{s_j}`): `ℳ^j(U^u) = (ℳ^j U)^{u ∘ towerLift}`, the restriction of `u` to the
level-`j` sites (their finest lifts), under the I-3-37 instance at `ω_M` (`hT`). -/
theorem blockField_gaugeTransform (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (j : ℕ)
    (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K) :
    D.blockField N K j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ towerLift D.L N K (K - j)) (D.blockField N K j U) :=
  finestAverage_gaugeTransform_of_covariant
    (fun j' u' U' ↦ D.stepMean_gaugeTransform N hT j' u' U') (Nat.sub_le K j) u U

/-- **The bare Wilson action is gauge invariant** (YM3_main.tex L62947: "Its gauge invariance and
the chosen curvature ceilings allow (II-5-73)"): each plaquette holonomy is conjugated by the
gauge at its corner (`plaquetteHolonomy_gaugeTransform`), and `a_p = 1 - Re tr U_p / n` is a
class function. -/
theorem wilsonAction_gaugeTransform (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n D.L N K) :
    D.wilsonAction N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      D.wilsonAction N K U := by
  unfold wilsonAction cutoffWilsonAction
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [toUnitaryLevelField_gaugeTransform, plaquetteHolonomy_gaugeTransform]
  congr 1
  unfold normalizedWilsonEnergy
  rw [trace_coe_mul_mul_inv]

/-- **The largest plaquette norm on a region is gauge invariant** (YM3_main.tex L33948:
"plaquette norms are unchanged"): each plaquette holonomy is conjugated at its base site
(`plaquetteHolonomy_gaugeTransform`), which keeps its distance to `1`. -/
theorem maxCurvature_gaugeTransform (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n D.L N K) (S : Finset (BareSite ι D.L N K)) :
    D.maxCurvature N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) S =
      D.maxCurvature N K U S := by
  classical
  unfold maxCurvature
  refine congrArg (fun t : NNReal ↦ (t : ℝ)) (Finset.sup_congr rfl fun p _ ↦ ?_)
  rw [plaquetteHolonomy_gaugeTransform]
  exact NNReal.eq (norm_coe_specialUnitary_mul_mul_inv_sub_one _ _)

end ConstructionData

end LatticeGauge.LargeField
