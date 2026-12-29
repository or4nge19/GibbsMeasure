/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RealStep

/-!
# Congruence on the tested domains of the Mayer integrals

The integrands of YM3_main.tex @5d883a6 (II-19-29/33, L35721–35728, L36355–36360)
read a potential of sort `Σ_v` only after its small-field test passes. Consequently the
activities and the cluster insertion depend only on those restricted values. Bond
derivatives read germs on the strict cutoff ball (II-20-115, L41569–41572).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

namespace LatticeGauge.LargeField

/-- Enlarging the region enlarges its incident nonpivot bonds (YM3 L35513–35516). -/
theorem nonpivotIncidentLinks_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L N K M k : ℕ} [NeZero L] [NeZero N] {Y Z : Region ι L N K M k} (h : Y ⊆ Z) :
    nonpivotIncidentLinks L N K M k Y ⊆ nonpivotIncidentLinks L N K M k Z := by
  have hp : domainPoints L N K M k Y ⊆ domainPoints L N K M k Z := by
    exact Set.image_mono (cubeSites_mono _ _ h)
  intro l hl
  simp only [nonpivotIncidentLinks, mem_filter, mem_univ, true_and] at hl ⊢
  exact ⟨hl.1.imp (fun hx ↦ hp hx) (fun hx ↦ hp hx), hl.2⟩

variable {ι n κ O J : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (D : ConstructionData ι n) [NeZero D.L]
    (N K k : ℕ) [NeZero N]

omit [DecidableEq κ] in
/-- The small-field test passes to a smaller region (II-19-29). -/
theorem smallTest_mono_region (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (𝔟 : ℝ≥0∞) (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (Z₀ : Region ι D.L N K D.M k) (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ)
    {Y Z : Region ι D.L N K D.M k} (h : Y ⊆ Z)
    (hB : SmallTest D N K k b 𝔟 t Z₀ B (nonpivotIncidentLinks D.L N K D.M k Z)) :
    SmallTest D N K k b 𝔟 t Z₀ B (nonpivotIncidentLinks D.L N K D.M k Y) :=
  fun l hl ↦ hB l (nonpivotIncidentLinks_mono h hl)

omit [DecidableEq κ] in
/-- A tested real field, restricted to a potential's coordinates and extended by zero,
has norm at most the cutoff. The maximum also covers empty coordinate spaces and
nonpositive cutoffs (YM3 L35650–35652, L35704–35706). -/
theorem norm_coordinateField_restrictCoord_le
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ)
    (Z₀ Y : Region ι D.L N K D.M k) (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ)
    (hB : SmallTest D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) Z₀ B
      (nonpivotIncidentLinks D.L N K D.M k Y)) :
    ‖coordinateField D N K k b Y (restrictCoord D N K k Z₀ Y B)‖ ≤ max 0 𝔟 := by
  apply (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2
  intro l
  by_cases hl : castLink _ _ l.1 ∈ nonpivotInnerLinks D.L N K D.M k Y
  · have ht := hB _ (nonpivotInnerLinks_subset Y hl)
    simp only [one_mul] at ht
    have hn : bondNorm D N K k b Z₀ B (castLink _ _ l.1) < 𝔟 :=
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _) |>.1 ht
    have he : ‖coordinateField D N K k b Y (restrictCoord D N K k Z₀ Y B) l‖ =
        bondNorm D N K k b Z₀ B (castLink _ _ l.1) := by
      simp [coordinateField, hl, restrictCoord, bondNorm]
    rw [he]
    exact hn.le.trans (le_max_right _ _)
  · simp [coordinateField, hl]

variable [Fintype O] [Fintype J]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]

/-- Mayer activities read potentials of sort `Σ_v` only inside any open field ball
containing the cutoff. No integrability assumption is needed for congruence of the total
integrals (II-19-29/30, L35721–35741). -/
theorem mayerActivity_congr_of_cutoff
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ)
    (hR : max 0 𝔟 < R) (valued : O → Prop) [DecidablePred valued]
    (V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (A : Region ι D.L N K D.M (k + 1))
    (hV : ∀ o Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ A →
      (valued o → ‖coordinateField D N K k b Y B‖ < R) → V o Y B = V' o Y B)
    (X : Region ι D.L N K D.M (k + 1)) :
    mayerActivity D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V G A X =
      mayerActivity D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V' G A X := by
  classical
  unfold mayerActivity
  refine sum_congr rfl fun i hi ↦ ?_
  have ha := ((mem_filter.1 hi).2.1 : MayerIndexAdmissible D N K k valued A i)
  apply congrArg (activityTerm D N K k G X _)
  funext B
  unfold mayerIntegrand mayerIntegrandOn
  split
  next h =>
    congr 1
    refine prod_congr rfl fun v hv ↦ ?_
    rw [hV v.2 v.1 _ (ha.2.1 v hv).1 (ha.2.1 v hv).2 (fun ho ↦ ?_)]
    have hY : v.1 ⊆ testedRegion valued i.1 := by
      intro q hq
      exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨hv, ho⟩, hq⟩
    exact (norm_coordinateField_restrictCoord_le D N K k b 𝔟 _ _ B
      (smallTest_mono_region D N K k b _ _ _ B hY h.1)).trans_lt hR
  next => rfl

/-- The inserted activity also reads its valued insertion only on the tested field
ball (II-19-33, L36343–36364). All origin sorts and both tests are retained. -/
theorem insertionActivity_congr_of_cutoff
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ)
    (hR : max 0 𝔟 < R) (valued : O → Prop) [DecidablePred valued]
    (V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (valuedW : Prop)
    (W W' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (A : Region ι D.L N K D.M (k + 1))
    (hV : ∀ o Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ A →
      (valued o → ‖coordinateField D N K k b Y B‖ < R) → V o Y B = V' o Y B)
    (hW : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ A →
      (valuedW → ‖coordinateField D N K k b Y B‖ < R) → W Y B = W' Y B)
    (X : Region ι D.L N K D.M (k + 1)) :
    insertionActivity D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V valuedW W G A X =
      insertionActivity D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V' valuedW W' G A X := by
  classical
  unfold insertionActivity
  refine sum_congr rfl fun i hi ↦ ?_
  have ha := ((mem_filter.1 hi).2.1 :
    InsertionIndexAdmissible D N K k valued valuedW A i)
  apply congrArg (activityTerm D N K k G X _)
  funext B
  unfold insertionIntegrand mayerIntegrandOn
  split
  next h =>
    congr 1
    apply congrArg₂ (fun a b : ℂ ↦ a * b)
    · refine prod_congr rfl fun v hv ↦ ?_
      rw [hV v.2 v.1 _ (ha.1 v hv).1 (ha.1 v hv).2 (fun ho ↦ ?_)]
      have hY : v.1 ⊆ insertionTestedRegion D N K k valued valuedW i := by
        intro q hq
        exact mem_union_left _ (mem_biUnion.2 ⟨v, mem_filter.2 ⟨hv, ho⟩, hq⟩)
      exact (norm_coordinateField_restrictCoord_le D N K k b 𝔟 _ _ B
        (smallTest_mono_region D N K k b _ _ _ B hY h.1)).trans_lt hR
    · apply hW _ _ ha.2.1 ha.2.2.1
      intro hw
      have hY : i.2 ⊆ insertionTestedRegion D N K k valued valuedW i := by
        simp only [insertionTestedRegion, ite_eq_left hw]
        exact subset_union_right
      exact (norm_coordinateField_restrictCoord_le D N K k b 𝔟 _ _ B
        (smallTest_mono_region D N K k b _ _ _ B hY h.1)).trans_lt hR
  next => rfl

/-- The full cluster insertion is unchanged by altering valued potentials and insertions
outside an open ball containing the cutoff (II-19-34, L36366–36375). This applies also to
the totalized cluster sums: no convergence is inferred or required for equality. -/
theorem localInsertion_congr_of_cutoff
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ)
    (hR : max 0 𝔟 < R) (valued : O → Prop) [DecidablePred valued]
    (V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (valuedW : Prop)
    (W W' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (A : Region ι D.L N K D.M (k + 1))
    (hV : ∀ o Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ A →
      (valued o → ‖coordinateField D N K k b Y B‖ < R) → V o Y B = V' o Y B)
    (hW : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ A →
      (valuedW → ‖coordinateField D N K k b Y B‖ < R) → W Y B = W' Y B)
    (X : Region ι D.L N K D.M (k + 1)) :
    localInsertion D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V valuedW W G A X =
      localInsertion D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V' valuedW W' G A X := by
  have h1 := funext (mayerActivity_congr_of_cutoff D N K k b 𝔟 R hR valued V V' G A hV)
  have h2 := funext
    (insertionActivity_congr_of_cutoff D N K k b 𝔟 R hR valued V V' valuedW W W' G A hV hW)
  unfold localInsertion
  rw [h1, h2]

omit [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]
  [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] in
/-- A diagonal field interpolation is scalar multiplication (YM3 L36929–36930). -/
theorem scaleCoord_const (Y : Region ι D.L N K D.M k) (v : ℝ)
    (B : NonpivotCoord κ D N K k Y → ℂ) :
    scaleCoord D N K k Y (fun _ ↦ v) B = (v : ℂ) • B := rfl

omit [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]
  [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] in
/-- Bond interpolation is continuous in all its real parameters (YM3 L36929–36930). -/
theorem continuous_scaleCoord (Y : Region ι D.L N K D.M k)
    (B : NonpivotCoord κ D N K k Y → ℂ) :
    Continuous (fun v ↦ scaleCoord D N K k Y v B) := by
  unfold scaleCoord
  fun_prop

omit [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [DecidableEq κ] in
/-- Equality on a strict field ball gives equality of the interpolated bond derivatives
at every diagonal parameter of absolute value at most one. The open margin supplies
the whole derivative germ; no differentiability premise is necessary (L36941–36946). -/
theorem bondDerivative_scaleCoord_congr_of_ball
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (R : ℝ)
    (V V' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (Y : Region ι D.L N K D.M k)
    (hV : ∀ B, ‖coordinateField D N K k b Y B‖ < R → V Y B = V' Y B)
    (v : ℝ) (hv : |v| ≤ 1)
    (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)
    (B : NonpivotCoord κ D N K k Y → ℂ)
    (hB : ‖coordinateField D N K k b Y B‖ < R) :
    bondDerivative D N K k (fun w Y B ↦ V Y (scaleCoord D N K k Y w B)) v c Y B =
      bondDerivative D N K k (fun w Y B ↦ V' Y (scaleCoord D N K k Y w B)) v c Y B := by
  have hn : ‖coordinateField D N K k b Y
      (scaleCoord D N K k Y (Function.update (fun _ ↦ v) c v) B)‖ < R := by
    rw [Function.update_eq_self, scaleCoord_const, map_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans_lt hB
  have hc : ContinuousAt (fun s : ℝ ↦ coordinateField D N K k b Y
      (scaleCoord D N K k Y (Function.update (fun _ ↦ v) c s) B)) v :=
    ((coordinateField D N K k b Y).continuous.comp
      ((continuous_scaleCoord D N K k Y B).comp
        (continuous_const.update c continuous_id))).continuousAt
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hc.norm.eventually (gt_mem_nhds hn)] with s hs
  exact hV _ hs

/-- The interaction path integral depends on the fourth potential only on an open ball
containing the cutoff. This includes all interpolation parameters, the insertion and
its bond derivative, with the actual small-field and large-field tests (II-20-115). -/
theorem interactionPathTerm_congr_fourth_of_cutoff
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ)
    (hR : max 0 𝔟 < R) (τ : ℂ)
    (Vq VJ VG VA V V' :
      (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (G : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J)
    (X : Region ι D.L N K D.M (k + 1))
    (hV : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X →
      ‖coordinateField D N K k b Y B‖ < R → V Y B = V' Y B)
    (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) :
    interactionPathTerm D N K k b (ENNReal.ofReal 𝔟) τ Vq VJ VG VA V G X c =
      interactionPathTerm D N K k b (ENNReal.ofReal 𝔟) τ Vq VJ VG VA V' G X c := by
  unfold interactionPathTerm
  apply intervalIntegral.integral_congr
  intro v hv
  have hv1 : |v| ≤ 1 := by
    rw [Set.uIcc_of_le zero_le_one] at hv
    exact abs_le.2 ⟨by linarith [hv.1], hv.2⟩
  apply localInsertion_congr_of_cutoff D N K k b 𝔟 R hR
  · intro o Y B hY hYX hB
    cases o with
    | quadratic => rfl
    | interaction => rfl
    | fourth =>
      apply hV Y _ hY hYX
      rw [scaleCoord_const, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hv1).trans_lt (hB trivial)
  · intro Y B hY hYX hB
    congr 1
    exact bondDerivative_scaleCoord_congr_of_ball D N K k b R V V' Y
      (fun B hB ↦ hV Y B hY hYX hB) v hv1 c B
      (hB trivial)

end LatticeGauge.LargeField
