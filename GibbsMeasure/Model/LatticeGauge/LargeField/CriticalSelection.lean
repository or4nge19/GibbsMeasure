/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepCritical
public import GibbsMeasure.Model.LatticeGauge.BlockAverageKernel
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.UnitaryPolish
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.Polish.Graph
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.BorelSpace.FiberInf

/-!
# A Borel choice of the critical configurations

`IsStepCritical` asks for a critical configuration `crit W` of every coarse field `W` that has a
minimal configuration, with no measurability. On `A = {exp (i X) : ‖X‖ < δ}` the choice is unique
and Borel (`eventually_isStepCritical_zero`). This file treats the coarse fields off `A` at the
first step (J2 off `A`, research note RS12 leaf J2). Uniqueness of the minimal orbit already
gives a Borel choice there; no measurable selection theorem (Kuratowski–Ryll-Nardzewski, not in
Mathlib) is needed.

* `measurableSet_setOf_isMinimalConfiguration`: the pairs `(W, U)` with `U` a minimal
  configuration of `W` form a Borel set. The minimum value
  `m(W) = inf {S U : U ∈ R, M U = W}` is Borel (`measurable_iInf_inter_preimage_singleton`, its
  sublevel sets are continuous images of σ-compact sets), and `U` is minimal iff `U ∈ R`,
  `M U = W` and `S U ≤ m(W)`.
* `IsContourGauged`, `eventually_measurableSet_setOf_isContourGauged`: the fields in the contour
  gauge form a Borel set; the contour gauge keeps minimality
  (`isMinimalConfiguration_contourGaugeFix`).
* `exists_measurable_critical_of_subsingleton`: if the minimal configurations of each
  `W` in the contour gauge are at most one, there is a Borel `crit₀` choosing one for every `W`
  that has a minimal configuration (`MeasurableSet.exists_measurable_eq_of_injOn_fst`, the Borel
  graph theorem).
* `eventually_subsingleton_of_orbit_unique`: this is the case when the minimal configurations of
  `W` form one orbit of the gauge transformations equal to `1` at the block centres, the
  uniqueness clause of CMP 102b (1985) Theorem 1 at `k = 0`, p. 279.
* `eventually_exists_measurable_isStepCritical_zero_of_orbit_unique`: hence, under that clause
  for every coarse field, `IsStepCritical` at `k = 0` has a Borel solution.

**Every level** (J2 at `k ≥ 1`, the part not using the uniqueness clause). For any measurable map
`M` continuous on an open admissible set `R` of a compact perfectly normal space,
the minimal-configuration pairs are Borel
(`measurableSet_setOf_isMinimalConfiguration_of_continuousOn`), and uniqueness in a Borel gauge
gives a Borel choice (`exists_measurable_isMinimalConfiguration_of_subsingleton`). At level
`m + 1 + k` the map is `M ∘ M^k`; its continuity on the small-field set (the iterated averages
stay in the domains of the block averages) and the uniqueness (CMP 102b Theorem 1 on the tower)
are the remaining inputs.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-! ### The minimal configurations form a Borel set -/

/-- **The pairs (coarse field, minimal configuration) form a Borel set**, for an open admissible
set `R` inside the domain of the block average and a continuous action `S`. -/
theorem measurableSet_setOf_isMinimalConfiguration
    {R : Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)} (hR : IsOpen R)
    (hRD : R ⊆ torusSpecialUnitaryBlockAverageDomain L N)
    {S : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ}
    (hS : Continuous S) :
    MeasurableSet {p : (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) |
      IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R p.1 p.2} := by
  set m := fun W : LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ ↦
    ⨅ x ∈ R ∩ torusSpecialUnitaryBlockAverageMap L N ⁻¹' {W}, (S x : EReal) with hm_def
  have hm : Measurable m := measurable_iInf_inter_preimage_singleton hR
    (continuousOn_torusSpecialUnitaryBlockAverageMap.mono hRD) hS
  have hset : {p : (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) |
      IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R p.1 p.2} =
      Prod.snd ⁻¹' R ∩ {p | totalBlockAverageMap ι n L N p.2 = p.1} ∩
        {p | (S p.2 : EReal) ≤ m p.1} := by
    ext ⟨W, U⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, IsMinimalConfiguration, hm_def,
      le_iInf_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hUR, hUM, hmin⟩
      exact ⟨⟨hUR, (totalBlockAverageMap_of_mem (hRD hUR)).trans hUM⟩,
        fun x ⟨hxR, hxM⟩ ↦ EReal.coe_le_coe_iff.2 (hmin x hxR hxM)⟩
    · rintro ⟨⟨hUR, hT⟩, hle⟩
      exact ⟨hUR, (totalBlockAverageMap_of_mem (hRD hUR)).symm.trans hT,
        fun U' hU' hM' ↦ EReal.coe_le_coe_iff.1 (hle U' ⟨hU', hM'⟩)⟩
  rw [hset]
  refine ((measurable_snd hR.measurableSet).inter ?_).inter ?_
  · exact measurableSet_eq_fun ((measurable_totalBlockAverageMap).comp measurable_snd)
      measurable_fst
  · exact measurableSet_le ((measurable_coe_real_ereal.comp hS.measurable).comp measurable_snd)
      (hm.comp measurable_fst)

omit [NeZero L] [NeZero N] in
/-- **The small-field set lies in the domain of the block average** when
`((d + 1) L)² ε₀ η² < 1`. -/
theorem toUnitaryField_preimage_smallFieldSet_subset {ε₀ η : ℝ} (hε₀ : 0 < ε₀) (hη : 0 < η)
    (hεL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (ε₀ * η ^ 2) < 1) :
    toUnitaryField (ι := ι) (n := n) (L := L) (N := N) ⁻¹'
        smallFieldSet (Pi.single · (1 : ZMod (L * N))) (Matrix.tracelessPartCLM n) ε₀ η ⊆
      torusSpecialUnitaryBlockAverageDomain (ι := ι) (n := n) L N := by
  intro U hU
  have h1 : toUnitaryField U ∈ smallPlaquetteSet (A := Matrix n n ℂ)
      (Pi.single · (1 : ZMod (L * N))) (ε₀ * η ^ 2) :=
    smallFieldSet_subset_smallPlaquetteSet _ _ hU
  exact smallPlaquetteSet_subset_torusBlockAverageDomain (by positivity) hεL h1

/-- The small-field set of special unitary fields is open. -/
theorem isOpen_toUnitaryField_preimage_smallFieldSet (ε₀ η : ℝ) :
    IsOpen (toUnitaryField (ι := ι) (n := n) (L := L) (N := N) ⁻¹'
      smallFieldSet (Pi.single · (1 : ZMod (L * N))) (Matrix.tracelessPartCLM n) ε₀ η) :=
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  (isOpen_smallFieldSet (X := ι → ZMod (L * N)) (A := Matrix n n ℂ) _ _).preimage
    (continuous_toUnitaryField (ι := ι) (n := n) (L := L) (N := N))

/-- **The contour gauge keeps minimality** on the small-field set: it keeps the small-field set,
the block average and the Wilson action. -/
theorem isMinimalConfiguration_contourGaugeFix {ε₀ η r ε : ℝ}
    {W : LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
        (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField V))
      (torusSpecialUnitaryBlockAverageMap L N)
      (toUnitaryField (ι := ι) (n := n) (L := L) (N := N) ⁻¹'
        smallFieldSet (Pi.single · (1 : ZMod (L * N))) (Matrix.tracelessPartCLM n) ε₀ η) W U) :
    IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
        (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField V))
      (torusSpecialUnitaryBlockAverageMap L N)
      (toUnitaryField (ι := ι) (n := n) (L := L) (N := N) ⁻¹'
        smallFieldSet (Pi.single · (1 : ZMod (L * N))) (Matrix.tracelessPartCLM n) ε₀ η) W
      (contourGaugeFix L N r ε U) := by
  obtain ⟨hUR, hUM, hUmin⟩ := hU
  refine ⟨?_, ?_, fun U' hU' hM' ↦ ?_⟩
  · rw [Set.mem_preimage, contourGaugeFix, toUnitaryField_gaugeTransform]
    exact (gaugeTransform_mem_smallFieldSet_iff Matrix.tracelessPartCLM_unitary_conj _ _).2 hUR
  · rw [torusSpecialUnitaryBlockAverageMap_contourGaugeFix]
    exact hUM
  · beta_reduce
    rw [plaquetteAction_contourGaugeFix]
    exact hUmin U' hU' hM'

variable (L N) in
/-- **The contour gauge** (CMP 109 (2.3), `G = 0`): every averaged contour variable off the block
centres is `1`. -/
def IsContourGauged (r ε : ℝ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) : Prop :=
  ∀ x ∉ Set.range (torusBlockCenter L N), specialUnitaryContourBarycenter r ε U
    (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1

/-- **The fields in the contour gauge form a Borel set**, for all small `r`, `ε`. -/
theorem eventually_measurableSet_setOf_isContourGauged :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MeasurableSet {U | IsContourGauged (ι := ι) (n := n) L N r ε U} := by
  filter_upwards [eventually_measurable_specialUnitaryContourBarycenter (ι := ι) (n := n)
    (L := L) (N := N) (Finset.univ.image (torusBlockOffset L N))] with r hr
  filter_upwards [hr] with ε hε
  have h : {U | IsContourGauged (ι := ι) (n := n) L N r ε U} =
      ⋂ x, {U | x ∉ Set.range (torusBlockCenter L N) → specialUnitaryContourBarycenter r ε U
        (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1} := by
    ext U
    simp [IsContourGauged]
  rw [h]
  refine MeasurableSet.iInter fun x ↦ ?_
  by_cases hx : x ∈ Set.range (torusBlockCenter L N)
  · simp [hx]
  · simp only [hx, not_false_eq_true, forall_const]
    exact hε _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _ (measurableSet_singleton 1)

/-- **The contour gauge of every field is in the contour gauge**, for all small `r`, `ε`. -/
theorem eventually_isContourGauged_contourGaugeFix :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ U, IsContourGauged (ι := ι) (n := n) L N r ε (contourGaugeFix L N r ε U) :=
  eventually_contourBarycenter_contourGaugeFix

/-! ### A Borel choice under uniqueness -/

/-- **A Borel choice of the minimal configurations under uniqueness in the contour gauge**: for an
open admissible set `R` inside the domain of the block average, a continuous action `S`, and
tolerances `r`, `ε` for which the contour gauge is Borel and fixes every field, and keeps
minimality, if the minimal configurations of every coarse field in the contour gauge are at most
one, a Borel map chooses one for every coarse field that has a minimal configuration. -/
theorem exists_measurable_critical_of_subsingleton
    {R : Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)} (hR : IsOpen R)
    (hRD : R ⊆ torusSpecialUnitaryBlockAverageDomain L N)
    {S : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ}
    (hS : Continuous S) {r ε : ℝ}
    (hcm : MeasurableSet {U | IsContourGauged (ι := ι) (n := n) L N r ε U})
    (hc : ∀ U, IsContourGauged (ι := ι) (n := n) L N r ε (contourGaugeFix L N r ε U))
    (hfix : ∀ W U, IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R W U →
      IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R W
        (contourGaugeFix L N r ε U))
    (huniq : ∀ W, {U | IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R W U ∧
      IsContourGauged L N r ε U}.Subsingleton) :
    ∃ crit₀ : (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) →
        LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
      Measurable crit₀ ∧
      ∀ W, (∃ U, IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R W U) →
        IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R W (crit₀ W) ∧
        IsContourGauged L N r ε (crit₀ W) := by
  have hs := (measurableSet_setOf_isMinimalConfiguration hR hRD hS).inter (measurable_snd hcm)
  obtain ⟨-, f, hf, hfs⟩ := hs.exists_measurable_eq_of_injOn_fst
    fun p hp q hq hpq ↦ Prod.ext hpq (huniq q.1 ⟨hpq ▸ hp.1, hp.2⟩ hq)
  refine ⟨f, hf, fun W ⟨U₀, hU₀⟩ ↦ ?_⟩
  have hmem : (W, contourGaugeFix L N r ε U₀) ∈ {p : (LatticeLink (ι → ZMod N) ι →
        Matrix.specialUnitaryGroup n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) |
      IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R p.1 p.2} ∩
      Prod.snd ⁻¹' {U | IsContourGauged L N r ε U} := ⟨hfix W U₀ hU₀, hc U₀⟩
  rw [hfs _ hmem]
  exact hmem

/-- **Orbit uniqueness gives uniqueness in the contour gauge**, for all small `r`, `ε`: if the
fields satisfying `P` form one orbit of the gauge transformations equal to `1` at the block
centres (for minimal configurations, the uniqueness clause of CMP 102b Theorem 1), at most one of
them is in the contour gauge. -/
theorem eventually_subsingleton_of_orbit_unique :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ P : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → Prop,
        (∀ U U', P U → P U' → ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
          (∀ z, u (torusBlockCenter L N z) = 1) ∧
            U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) →
        {U | P U ∧ IsContourGauged (ι := ι) (n := n) L N r ε U}.Subsingleton := by
  filter_upwards [eventually_eq_contourGaugeFix (ι := ι) (n := n) (L := L) (N := N)] with r hr
  filter_upwards [hr] with ε heq P horbit U hU U' hU'
  obtain ⟨u, hu1, rfl⟩ := horbit U U' hU.1 hU'.1
  have hU0 : U = contourGaugeFix L N r ε U := by
    have h := heq U 1 (fun _ ↦ rfl) (by rw [gaugeTransform_one]; exact hU.2)
    rwa [gaugeTransform_one] at h
  rw [heq U u hu1 hU'.2, ← hU0]

/-! ### The first step -/

/-- **A Borel critical configuration of the first step from orbit uniqueness** (J2 off `A` at
`k = 0`): for `0 < ε₀` and `((d + 1) L)² ε₀ L⁻² < 1`, for all small `r`, `ε`, if the minimal
configurations of every coarse field of level `m` form one orbit of the gauge transformations equal
to `1` at the block centres (the uniqueness clause of CMP 102b Theorem 1 at `k = 0`), then
`IsStepCritical` at `k = 0` has a Borel solution. -/
theorem eventually_exists_measurable_isStepCritical_zero_of_orbit_unique [Nonempty n]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hεL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (ε₀ * levelSpacing L 1 ^ 2) < 1) (m : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (W : LevelField ι n L N m) (U U' : LevelField ι n L N (m + 1 + 0)),
        IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) 0 U)) (levelSmallFieldSet L N ε₀ (0 + 1)) W U →
        IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) 0 U)) (levelSmallFieldSet L N ε₀ (0 + 1)) W U' →
        ∃ u : (ι → ZMod (towerSize L N (m + 1))) → Matrix.specialUnitaryGroup n ℂ,
          (∀ z, u (torusBlockCenter L (towerSize L N m) z) = 1) ∧
          U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) →
      ∃ crit : LevelField ι n L N m → LevelField ι n L N (m + 1), Measurable crit ∧
        IsStepCritical L N r ε ε₀ m 0 crit := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  have hRD := toUnitaryField_preimage_smallFieldSet_subset (ι := ι) (n := n) (L := L)
    (N := towerSize L N m) hε₀ hη hεL
  have hR := isOpen_toUnitaryField_preimage_smallFieldSet (ι := ι) (n := n) (L := L)
    (N := towerSize L N m) ε₀ (levelSpacing L 1)
  filter_upwards [eventually_measurableSet_setOf_isContourGauged (ι := ι) (n := n) (L := L)
      (N := towerSize L N m),
    eventually_isContourGauged_contourGaugeFix (ι := ι) (n := n) (L := L) (N := towerSize L N m),
    eventually_subsingleton_of_orbit_unique (ι := ι) (n := n) (L := L) (N := towerSize L N m)]
    with r h1 h2 h3
  filter_upwards [h1, h2, h3] with ε hcm hc hsub horbit
  obtain ⟨crit₀, hmeas, hcrit⟩ := exists_measurable_critical_of_subsingleton hR hRD
    continuous_plaquetteAction_toUnitaryField hcm hc
    (fun W U hU ↦ isMinimalConfiguration_contourGaugeFix hU)
    fun W ↦ hsub _ fun U U' hU hU' ↦ horbit W U U'
      ((isMinimalConfiguration_levelAverage_zero_iff _ _).2 hU)
      ((isMinimalConfiguration_levelAverage_zero_iff _ _).2 hU')
  refine ⟨crit₀, hmeas, fun W ⟨U, hU⟩ ↦ ?_⟩
  obtain ⟨hmin, hgauge⟩ := hcrit W ⟨U, (isMinimalConfiguration_levelAverage_zero_iff _ _).1 hU⟩
  exact ⟨crit₀ W, (isMinimalConfiguration_levelAverage_zero_iff _ _).2 hmin, rfl, hgauge⟩

/-! ### The generic form, for every level -/

section Generic

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [PerfectlyNormalSpace X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] [MeasurableEq Y]

/-- **The pairs (coarse field, minimal configuration) form a Borel set** for any measurable map
`M` continuous on an open admissible set `R` of a compact perfectly normal space and a continuous
action `S`. At the level `m + 1 + k` of the tower this is the case of `M = M ∘ M^k`
(`levelAverage`), once `M ∘ M^k` is continuous on the small-field set: this part of the Borel
choice of the critical configurations of `IsStepCritical` at `k ≥ 1` does not use the uniqueness
clause of CMP 102b Theorem 1. -/
theorem measurableSet_setOf_isMinimalConfiguration_of_continuousOn {R : Set X} (hR : IsOpen R)
    {M : X → Y} (hM : ContinuousOn M R) (hMm : Measurable M) {S : X → ℝ} (hS : Continuous S) :
    MeasurableSet {p : Y × X | IsMinimalConfiguration S M R p.1 p.2} := by
  set m := fun W : Y ↦ ⨅ x ∈ R ∩ M ⁻¹' {W}, (S x : EReal) with hm_def
  have hm : Measurable m := measurable_iInf_inter_preimage_singleton hR hM hS
  have hset : {p : Y × X | IsMinimalConfiguration S M R p.1 p.2} =
      Prod.snd ⁻¹' R ∩ {p | M p.2 = p.1} ∩ {p | (S p.2 : EReal) ≤ m p.1} := by
    ext ⟨W, U⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, IsMinimalConfiguration, hm_def,
      le_iInf_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hUR, hUM, hmin⟩
      exact ⟨⟨hUR, hUM⟩, fun x ⟨hxR, hxM⟩ ↦ EReal.coe_le_coe_iff.2 (hmin x hxR hxM)⟩
    · rintro ⟨⟨hUR, hT⟩, hle⟩
      exact ⟨hUR, hT, fun U' hU' hM' ↦ EReal.coe_le_coe_iff.1 (hle U' ⟨hU', hM'⟩)⟩
  rw [hset]
  refine ((measurable_snd hR.measurableSet).inter ?_).inter ?_
  · exact measurableSet_eq_fun (hMm.comp measurable_snd) measurable_fst
  · exact measurableSet_le ((measurable_coe_real_ereal.comp hS.measurable).comp measurable_snd)
      (hm.comp measurable_fst)

/-- **A Borel choice of minimal configurations from uniqueness in a Borel gauge** (the generic form
of `exists_measurable_critical_of_subsingleton`, for every level): if a Borel gauge condition `G`
is reached from every minimal configuration by a map `fix` keeping minimality, and singles out at
most one minimal configuration of each `W`, a Borel map chooses one for every `W` that has a
minimal configuration. -/
theorem exists_measurable_isMinimalConfiguration_of_subsingleton [StandardBorelSpace Y]
    [StandardBorelSpace X] [Nonempty X] {R : Set X} (hR : IsOpen R) {M : X → Y}
    (hM : ContinuousOn M R) (hMm : Measurable M) {S : X → ℝ} (hS : Continuous S)
    {G : Set X} (hG : MeasurableSet G) (fix : X → X) (hfixG : ∀ U, fix U ∈ G)
    (hfix : ∀ W U, IsMinimalConfiguration S M R W U → IsMinimalConfiguration S M R W (fix U))
    (huniq : ∀ W, {U | IsMinimalConfiguration S M R W U ∧ U ∈ G}.Subsingleton) :
    ∃ crit : Y → X, Measurable crit ∧
      ∀ W, (∃ U, IsMinimalConfiguration S M R W U) →
        IsMinimalConfiguration S M R W (crit W) ∧ crit W ∈ G := by
  have hs := (measurableSet_setOf_isMinimalConfiguration_of_continuousOn hR hM hMm hS).inter
    (measurable_snd hG)
  obtain ⟨-, f, hf, hfs⟩ := hs.exists_measurable_eq_of_injOn_fst
    fun p hp q hq hpq ↦ Prod.ext hpq (huniq q.1 ⟨hpq ▸ hp.1, hp.2⟩ hq)
  refine ⟨f, hf, fun W ⟨U₀, hU₀⟩ ↦ ?_⟩
  have hmem : (W, fix U₀) ∈ {p : Y × X | IsMinimalConfiguration S M R p.1 p.2} ∩
      Prod.snd ⁻¹' G := ⟨hfix W U₀ hU₀, hfixG U₀⟩
  rw [hfs _ hmem]
  exact hmem

end Generic

end LatticeGauge.LargeField
