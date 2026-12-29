/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.BlockAverageKernel
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.UnitaryPolish
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.Polish.Graph
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.BorelSpace.FiberInf

/-!
# A Borel choice of the critical configurations

`IsDomainStepCritical` asks for a critical configuration `crit Φ` of every mixed data `Φ` that has
a minimal configuration, with no measurability; on the whole torus (`Ω_j = T`) the mixed data are
the coarse field `W` of level `m` (`levelMixedField`, inverted by the coordinate projection
`mixedLevelField`). On `A = {exp (i X) : ‖X‖ < δ}` the choice is unique and Borel
(`exists_domainStepCritical_univ_zero`). This file treats the coarse fields off `A` at the
first step (J2 off `A`, research note RS12 leaf J2). Uniqueness of the minimal orbit already
gives a Borel choice there; no measurable selection theorem (Kuratowski–Ryll-Nardzewski, not in
Mathlib) is needed.

* `measurableSet_setOf_isMinimalConfiguration`: the pairs `(W, U)` with `U` a minimal
  configuration of `W` form a Borel set. The minimum value
  `m(W) = inf {S U : U ∈ R, M U = W}` is Borel (`measurable_iInf_inter_preimage_singleton`, its
  sublevel sets are continuous images of σ-compact sets), and `U` is minimal iff `U ∈ R`,
  `M U = W` and `S U ≤ m(W)`.
* `IsContourGauged`, `measurableSet_setOf_isContourGauged`: the fields in the contour
  gauge form a Borel set; the contour gauge keeps minimality
  (`isMinimalConfiguration_contourGaugeFix`).
* `exists_measurable_critical_of_subsingleton`: if the minimal configurations of each
  `W` in the contour gauge are at most one, there is a Borel `crit₀` choosing one for every `W`
  that has a minimal configuration (`MeasurableSet.exists_measurable_eq_of_injOn_fst`, the Borel
  graph theorem).
* `subsingleton_of_orbit_unique`: this is the case when the fields with a property `P` form
  one orbit of the gauge transformations equal to `1` at the block centres (for the minimal
  configurations of a coarse field with the curvature bound (7), the form of the uniqueness
  clause of CMP 102b (1985) Theorem 1, p. 279, at `k = 0`).
* `exists_measurable_isDomainStepCritical_zero_of_orbit_unique`: hence, if that clause holds
  for the coarse fields of an open set `E`, the critical-configuration clause of
  `IsDomainStepCritical` on `Ω_j = T` at the finest level `m + 1` has a Borel solution on the
  data of `E` (the Borel choice read through `mixedLevelField`). This is a REDUCTION: CMP 102b
  asserts the clause only on the data with (7) at `ε₁ ≤ a₁`, for `B₃ε₁ ≤ ε₀ ≤ a₀`. On the coarse
  fields with (7) the clause is `orbit_unique_univ` (`…LargeField.CriticalWindow`).
* `isMinimalConfiguration_inter_preimage_iff`: the restriction to the data of `E` is the
  restriction of the admissible set to `R ∩ M⁻¹' E`.

**Every level** (J2 at `k ≥ 1`, the part not using the uniqueness clause). For any map `M`
continuous on an open admissible set `R` of a compact perfectly normal space,
the minimal-configuration pairs are Borel
(`measurableSet_setOf_isMinimalConfiguration_of_continuousOn`), and uniqueness in a Borel gauge
gives a Borel choice (`exists_measurable_isMinimalConfiguration_of_subsingleton`); a covariant
frame measurable on an invariant domain is such a gauge, the complete gauge fixing
`U ↦ act (frame U) U` (`exists_measurable_isMinimalConfiguration_of_frame`; with the orbit
uniqueness on an open set of data only, `exists_measurable_isMinimalConfiguration_of_frame_of_mem`).
At level `m + 1 + k` the map is `M ∘ M^k`; its continuity on the small-field set (the iterated
averages stay in the domains of the block averages) is in `…LargeField.LevelDomain`, and the
uniqueness (CMP 102b Theorem 1 on the tower, on the data with (7) only) is `orbit_unique_univ`.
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

/-- **The contour gauge keeps minimality** on a gauge invariant class `R` (the space (6) of CMP
102b on the torus, `norm_plaquetteDivergence_gaugeTransform`; the small-field set of CMP 109,
`gaugeTransform_mem_smallFieldSet_iff`): it keeps the class, the block average and the Wilson
action. -/
theorem isMinimalConfiguration_contourGaugeFix
    {R : Set (LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ))}
    (hRg : ∀ (u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ)) U,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈ R ↔ U ∈ R)
    {W : LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
        (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField V))
      (torusSpecialUnitaryBlockAverageMap L N) (toUnitaryField ⁻¹' R) W U) :
    IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
        (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField V))
      (torusSpecialUnitaryBlockAverageMap L N) (toUnitaryField ⁻¹' R) W
      (contourGaugeFix L N U) := by
  obtain ⟨hUR, hUM, hUmin⟩ := hU
  refine ⟨?_, ?_, fun U' hU' hM' ↦ ?_⟩
  · rw [Set.mem_preimage, contourGaugeFix, toUnitaryField_gaugeTransform]
    exact (hRg _ _).2 hUR
  · rw [torusSpecialUnitaryBlockAverageMap_contourGaugeFix]
    exact hUM
  · beta_reduce
    rw [plaquetteAction_contourGaugeFix]
    exact hUmin U' hU' hM'

variable (L N) in
/-- **The contour gauge** (CMP 109 (2.3), `G = 0`): every averaged contour variable off the block
centres is `1`. -/
def IsContourGauged
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) : Prop :=
  ∀ x ∉ Set.range (torusBlockCenter L N), specialUnitaryContourLieMean U
    (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1

/-- **The fields in the contour gauge form a Borel set**, on every torus
(`measurable_specialUnitaryContourLieMean`). -/
theorem measurableSet_setOf_isContourGauged :
    ∀ (N : ℕ) [NeZero N],
      MeasurableSet {U | IsContourGauged (ι := ι) (n := n) L N U} := by
  intro N _
  have h : {U | IsContourGauged (ι := ι) (n := n) L N U} =
      ⋂ x, {U | x ∉ Set.range (torusBlockCenter L N) → specialUnitaryContourLieMean U
        (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1} := by
    ext U
    simp [IsContourGauged]
  rw [h]
  refine MeasurableSet.iInter fun x ↦ ?_
  by_cases hx : x ∈ Set.range (torusBlockCenter L N)
  · simp [hx]
  · simp only [hx, not_false_eq_true, forall_const]
    exact measurable_specialUnitaryContourLieMean _ _ (measurableSet_singleton 1)

/-- **The contour gauge of every field is in the contour gauge**, on every torus. -/
theorem isContourGauged_contourGaugeFix :
    ∀ (N : ℕ) [NeZero N],
      ∀ U, IsContourGauged (ι := ι) (n := n) L N (contourGaugeFix L N U) :=
  fun _ _ U _ hx ↦ specialUnitaryContourLieMean_contourGaugeFix U hx

/-! ### A Borel choice under uniqueness -/

/-- **Restricting the data restricts the admissible set**: the minimal configurations of `W` in
`R ∩ M⁻¹' E` are those in `R` if `W ∈ E`, and there are none if `W ∉ E`. -/
theorem isMinimalConfiguration_inter_preimage_iff {C Y : Type*} {S : C → ℝ} {M : C → Y}
    {R : Set C} {E : Set Y} {W : Y} {U : C} :
    IsMinimalConfiguration S M (R ∩ M ⁻¹' E) W U ↔ W ∈ E ∧ IsMinimalConfiguration S M R W U := by
  constructor
  · rintro ⟨⟨hR, hE⟩, hM, hmin⟩
    have hE' : M U ∈ E := hE
    refine ⟨hM ▸ hE', hR, hM, fun U' hU' hM' ↦ hmin U' ⟨hU', ?_⟩ hM'⟩
    change M U' ∈ E
    rw [hM', ← hM]
    exact hE'
  · rintro ⟨hW, hR, hM, hmin⟩
    refine ⟨⟨hR, ?_⟩, hM, fun U' hU' hM' ↦ hmin U' hU'.1 hM'⟩
    change M U ∈ E
    rw [hM]
    exact hW

/-- **A Borel choice of the minimal configurations under uniqueness in the contour gauge**: for an
open admissible set `R` inside the domain of the block average and a continuous action `S`, the
contour gauge being Borel, fixing every field and keeping minimality, if the minimal configurations
of every coarse field in the contour gauge are at most one, a Borel map chooses one for every coarse
field that has a minimal configuration. -/
theorem exists_measurable_critical_of_subsingleton
    {R : Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)} (hR : IsOpen R)
    (hRD : R ⊆ torusSpecialUnitaryBlockAverageDomain L N)
    {S : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ}
    (hS : Continuous S)
    (hcm : MeasurableSet {U | IsContourGauged (ι := ι) (n := n) L N U})
    (hc : ∀ U, IsContourGauged (ι := ι) (n := n) L N (contourGaugeFix L N U))
    (hfix : ∀ W U, IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R W U →
      IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R W
        (contourGaugeFix L N U))
    (huniq : ∀ W, {U | IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R W U ∧
      IsContourGauged L N U}.Subsingleton) :
    ∃ crit₀ : (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) →
        LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
      Measurable crit₀ ∧
      ∀ W, (∃ U, IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R W U) →
        IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R W (crit₀ W) ∧
        IsContourGauged L N (crit₀ W) := by
  have hs := (measurableSet_setOf_isMinimalConfiguration hR hRD hS).inter (measurable_snd hcm)
  obtain ⟨-, f, hf, hfs⟩ := hs.exists_measurable_eq_of_injOn_fst
    fun p hp q hq hpq ↦ Prod.ext hpq (huniq q.1 ⟨hpq ▸ hp.1, hp.2⟩ hq)
  refine ⟨f, hf, fun W ⟨U₀, hU₀⟩ ↦ ?_⟩
  have hmem : (W, contourGaugeFix L N U₀) ∈ {p : (LatticeLink (ι → ZMod N) ι →
        Matrix.specialUnitaryGroup n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) |
      IsMinimalConfiguration S (torusSpecialUnitaryBlockAverageMap L N) R p.1 p.2} ∩
      Prod.snd ⁻¹' {U | IsContourGauged L N U} := ⟨hfix W U₀ hU₀, hc U₀⟩
  rw [hfs _ hmem]
  exact hmem

/-- **Orbit uniqueness gives uniqueness in the contour gauge**, on every torus: if the fields
satisfying `P` form one orbit of the gauge transformations equal to `1` at the block centres (for
the minimal configurations of a coarse field with the curvature bound (7), the form of the
uniqueness clause of CMP 102b Theorem 1), at most one of them is in the contour gauge. -/
theorem subsingleton_of_orbit_unique :
    ∀ (N : ℕ) [NeZero N],
      ∀ P : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → Prop,
        (∀ U U', P U → P U' → ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
          (∀ z, u (torusBlockCenter L N z) = 1) ∧
            U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) →
        {U | P U ∧ IsContourGauged (ι := ι) (n := n) L N U}.Subsingleton := by
  intro N _ P horbit U hU U' hU'
  have heq := eq_contourGaugeFix (ι := ι) (n := n) (L := L) (N := N)
  obtain ⟨u, hu1, rfl⟩ := horbit U U' hU.1 hU'.1
  have hU0 : U = contourGaugeFix L N U := by
    have h := heq U 1 (fun _ ↦ rfl) (by rw [gaugeTransform_one]; exact hU.2)
    rwa [gaugeTransform_one] at h
  rw [heq U u hu1 hU'.2, ← hU0]

/-! ### The first step -/

/-- **A Borel critical configuration of the first step from orbit uniqueness on a set of data**
(J2 off `A` at `k = 0`; a REDUCTION of the D2 clause of CMP 102b Theorem 1 at `k = 0`, NOT the
source statement): uniformly in the torus, `ε₀` and the level, for `0 < ε₀` and
`((d + 1) L)² ε₀ L⁻² < 1`: if the minimal configurations of every coarse field of level `m` in an
open set `E` form one orbit of the gauge transformations equal to `1` at the block centres, the
critical-configuration clause of `IsDomainStepCritical` on the whole torus (`Ω_j = T`, in the form
of `isDomainStepCritical_univ_iff`) at the finest level `m + 1` has a Borel solution on the data
of `E`: the Borel choice of the coarse fields read through the coordinate projection
`mixedLevelField`. CMP 102b asserts the clause only on the data with (7) at `ε₁ ≤ a₁`, for
`B₃ε₁ ≤ ε₀ ≤ a₀` (on the coarse fields with (7): `orbit_unique_univ`,
`…LargeField.CriticalWindow`); off `E` the source asserts no uniqueness. -/
theorem exists_measurable_isDomainStepCritical_zero_of_orbit_unique [Nonempty n] :
    ∀ (N : ℕ) [NeZero N] (ε₀ : ℝ), 0 < ε₀ →
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (ε₀ * levelSpacing L 1 ^ 2) < 1 → ∀ m : ℕ,
      ∀ E : Set (LevelField ι n L N m), IsOpen E →
      (∀ W ∈ E, ∀ U U' : LevelField ι n L N (m + 1 + 0),
        IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) 0 U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (0 + 1) Set.univ).preimage
              toUnitaryLevelField) W U →
        IsMinimalConfiguration levelWilsonAction
          (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
            (levelAverage L N (m + 1) 0 U)) ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
              (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (0 + 1) Set.univ).preimage
              toUnitaryLevelField) W U' →
        ∃ u : (ι → ZMod (towerSize L N (m + 1))) → Matrix.specialUnitaryGroup n ℂ,
          (∀ z, u (torusBlockCenter L (towerSize L N m) z) = 1) ∧
          U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) →
      ∃ crit : MixedField ι n L N (m + 1 + 0)
          (truncatedDomains (fun _ ↦ Finset.univ) (m + 1 + 0 - m)) → LevelField ι n L N (m + 1),
        Measurable crit ∧ ∀ W ∈ E,
          (∃ U, IsMinimalConfiguration levelWilsonAction
            (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
              (levelAverage L N (m + 1) 0 U)) ((domainRegularSet (Pi.single · 1)
                (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
                (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (0 + 1) Set.univ).preimage
                toUnitaryLevelField) W U) →
          ∃ U, IsMinimalConfiguration levelWilsonAction
            (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
              (levelAverage L N (m + 1) 0 U)) ((domainRegularSet (Pi.single · 1)
                (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
                (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) (0 + 1) Set.univ).preimage
                toUnitaryLevelField) W U ∧
            (fun b ↦ levelAverage L N (m + 1) 0 U b) = crit (levelMixedField L N m W) ∧
            ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
              levelContourVariable L N m (crit (levelMixedField L N m W)) x = 1 := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  intro N _ ε₀ hε₀ hεL m E hE horbit
  have hcm := measurableSet_setOf_isContourGauged (ι := ι) (n := n) (L := L)
  have hc := isContourGauged_contourGaugeFix (ι := ι) (n := n) (L := L)
  have hsub := subsingleton_of_orbit_unique (ι := ι) (n := n) (L := L)
  set R : Set (LatticeLink (ι → ZMod (towerSize L N (m + 1 + 0))) ι →
      unitary (Matrix n n ℂ)) := domainRegularSet (Pi.single · 1)
    (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
    (fun _ ↦ Finset.univ) (0 + 1) Set.univ with hR_def
  have hRD : toUnitaryField (ι := ι) (n := n) (L := L) (N := towerSize L N m) ⁻¹' R ⊆
      torusSpecialUnitaryBlockAverageDomain L (towerSize L N m) := fun U hU ↦
    smallPlaquetteSet_subset_torusBlockAverageDomain (by positivity) hεL
      (domainRegularSet_univ_subset_smallPlaquetteSet _ _ L ε₀ (0 + 1) hU)
  have hR : IsOpen (toUnitaryField (ι := ι) (n := n) (L := L) (N := towerSize L N m) ⁻¹' R) :=
    (isOpen_domainRegularSet _ (continuous_plaquetteDivergence _ 1) _ _ _ _ _ _).preimage
      (continuous_toUnitaryField (ι := ι) (n := n) (L := L) (N := towerSize L N m))
  have hRg (u : (ι → ZMod (towerSize L N (m + 1 + 0))) → unitary (Matrix n n ℂ)) U :
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈ R ↔ U ∈ R :=
    gaugeTransform_mem_domainRegularSet_iff _ (norm_plaquetteDivergence_gaugeTransform _ 1) u U
  specialize hcm (towerSize L N m)
  specialize hc (towerSize L N m)
  specialize hsub (towerSize L N m)
  have hR' := (continuousOn_torusSpecialUnitaryBlockAverageMap.mono hRD).isOpen_inter_preimage
    hR hE
  obtain ⟨crit₀, hmeas, hcrit⟩ := exists_measurable_critical_of_subsingleton hR'
    (Set.inter_subset_left.trans hRD) continuous_plaquetteAction_toUnitaryField hcm hc
    (fun W U hU ↦ isMinimalConfiguration_inter_preimage_iff.2
      ⟨(isMinimalConfiguration_inter_preimage_iff.1 hU).1,
        isMinimalConfiguration_contourGaugeFix hRg (isMinimalConfiguration_inter_preimage_iff.1
          hU).2⟩)
    fun W ↦ hsub _ fun U U' hU hU' ↦ horbit W (isMinimalConfiguration_inter_preimage_iff.1 hU).1
      U U' ((isMinimalConfiguration_levelAverage_zero_iff _ _).2
        (isMinimalConfiguration_inter_preimage_iff.1 hU).2)
      ((isMinimalConfiguration_levelAverage_zero_iff _ _).2
        (isMinimalConfiguration_inter_preimage_iff.1 hU').2)
  refine ⟨crit₀ ∘ mixedLevelField (K := m + 1 + 0) L N (by omega),
    hmeas.comp (measurable_mixedLevelField _), fun W hW ⟨U, hU⟩ ↦ ?_⟩
  obtain ⟨hmin, hgauge⟩ := hcrit W ⟨U, isMinimalConfiguration_inter_preimage_iff.2
    ⟨hW, (isMinimalConfiguration_levelAverage_zero_iff _ _).1 hU⟩⟩
  have e := congrArg crit₀ (mixedLevelField_levelMixedField (K := m + 1 + 0) (L := L) (N := N)
    (by omega) W)
  exact ⟨crit₀ W, (isMinimalConfiguration_levelAverage_zero_iff _ _).2
      (isMinimalConfiguration_inter_preimage_iff.1 hmin).2, e.symm,
    fun x hx ↦ (congrArg (fun V : LevelField ι n L N (m + 1) ↦
      levelContourVariable L N m V x = 1) e).mpr (hgauge x hx)⟩

/-! ### The generic form, for every level -/

section Generic

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [PerfectlyNormalSpace X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] [MeasurableEq Y]

/-- **The pairs (coarse field, minimal configuration) form a Borel set** for any map `M`
continuous on an open admissible set `R` of a compact perfectly normal space and a continuous
action `S` (off `R` the map is not read, and need not be measurable). At the level `m + 1 + k` of
the tower this is the case of `M = M ∘ M^k` (`levelAverage`), once `M ∘ M^k` is continuous on the
small-field set (`preimage_smallFieldSet_subset_domain_and_continuousOn`): this part of the Borel
choice of the critical configurations (`IsDomainStepCritical` at `Ω_j = T`) at `k ≥ 1` does not
use the uniqueness clause of CMP 102b Theorem 1. -/
theorem measurableSet_setOf_isMinimalConfiguration_of_continuousOn {R : Set X} (hR : IsOpen R)
    {M : X → Y} (hM : ContinuousOn M R) {S : X → ℝ} (hS : Continuous S) :
    MeasurableSet {p : Y × X | IsMinimalConfiguration S M R p.1 p.2} := by
  classical
  rcases R.eq_empty_or_nonempty with hR0 | ⟨U₀, -⟩
  · convert MeasurableSet.empty using 1
    ext p
    simp [IsMinimalConfiguration, hR0]
  -- a measurable extension of `M` off `R`
  set M' : X → Y := R.piecewise M fun _ ↦ M U₀ with hM'_def
  have hM'm : Measurable M' := hM.measurable_piecewise continuousOn_const hR.measurableSet
  have hMM' : ∀ U ∈ R, M' U = M U := fun U hU ↦ Set.piecewise_eq_of_mem _ _ _ hU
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
  have hset' : Prod.snd ⁻¹' R ∩ {p : Y × X | M p.2 = p.1} =
      Prod.snd ⁻¹' R ∩ {p : Y × X | M' p.2 = p.1} := by
    ext ⟨W, U⟩
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨hU, h⟩ ↦ ⟨hU, (hMM' U hU).trans h⟩, fun ⟨hU, h⟩ ↦ ⟨hU, (hMM' U hU).symm.trans h⟩⟩
  rw [hset, hset']
  refine ((measurable_snd hR.measurableSet).inter ?_).inter ?_
  · exact measurableSet_eq_fun (hM'm.comp measurable_snd) measurable_fst
  · exact measurableSet_le ((measurable_coe_real_ereal.comp hS.measurable).comp measurable_snd)
      (hm.comp measurable_fst)

/-- **A Borel choice of minimal configurations from uniqueness in a Borel gauge** (the generic form
of `exists_measurable_critical_of_subsingleton`, for every level): if a Borel gauge condition `G`
is reached from every minimal configuration by a map `fix` keeping minimality, and singles out at
most one minimal configuration of each `W`, a Borel map chooses one for every `W` that has a
minimal configuration. -/
theorem exists_measurable_isMinimalConfiguration_of_subsingleton [StandardBorelSpace Y]
    [StandardBorelSpace X] [Nonempty X] {R : Set X} (hR : IsOpen R) {M : X → Y}
    (hM : ContinuousOn M R) {S : X → ℝ} (hS : Continuous S)
    {G : Set X} (hG : MeasurableSet G) (fix : X → X) (hfixG : ∀ U, fix U ∈ G)
    (hfix : ∀ W U, IsMinimalConfiguration S M R W U → IsMinimalConfiguration S M R W (fix U))
    (huniq : ∀ W, {U | IsMinimalConfiguration S M R W U ∧ U ∈ G}.Subsingleton) :
    ∃ crit : Y → X, Measurable crit ∧
      ∀ W, (∃ U, IsMinimalConfiguration S M R W U) →
        IsMinimalConfiguration S M R W (crit W) ∧ crit W ∈ G := by
  have hs := (measurableSet_setOf_isMinimalConfiguration_of_continuousOn hR hM hS).inter
    (measurable_snd hG)
  obtain ⟨-, f, hf, hfs⟩ := hs.exists_measurable_eq_of_injOn_fst
    fun p hp q hq hpq ↦ Prod.ext hpq (huniq q.1 ⟨hpq ▸ hp.1, hp.2⟩ hq)
  refine ⟨f, hf, fun W ⟨U₀, hU₀⟩ ↦ ?_⟩
  have hmem : (W, fix U₀) ∈ {p : Y × X | IsMinimalConfiguration S M R p.1 p.2} ∩
      Prod.snd ⁻¹' G := ⟨hfix W U₀ hU₀, hfixG U₀⟩
  rw [hfs _ hmem]
  exact hmem

/-- **A Borel choice of minimal configurations from a covariant frame** (route (a) of J2 at every
level, without a gauge object). Let the residual gauges `𝒢` act on the fields by `act`, with
`act 1 = id`, keep the admissible set, and keep the action and the constraint on it, and let them
move every minimal configuration of `W` to every other one (orbit uniqueness, the clause of
CMP 102b Theorem 1). If a frame `frame : X → 𝒢` is covariant, `frame (act g U) = frame U * g⁻¹`,
and measurable on a measurable invariant set `D ⊇ R`, then a Borel map with values in `R` chooses
a minimal configuration with frame `1` for every `W` that has one: `U ↦ act (frame U) U` is the
complete gauge fixing, its gauge `{frame = 1}` is Borel, and it meets each orbit once. -/
theorem exists_measurable_isMinimalConfiguration_of_frame [StandardBorelSpace Y]
    [StandardBorelSpace X] {R : Set X} (hR : IsOpen R) {U₀ : X} (hU₀ : U₀ ∈ R) {M : X → Y}
    (hM : ContinuousOn M R) {S : X → ℝ} (hS : Continuous S)
    {𝒢 : Type*} [Group 𝒢] [MeasurableSpace 𝒢] [MeasurableSingletonClass 𝒢]
    (act : 𝒢 → X → X) (hact1 : ∀ U, act 1 U = U)
    (hRact : ∀ g U, act g U ∈ R ↔ U ∈ R)
    (hSact : ∀ g U, U ∈ R → S (act g U) = S U) (hMact : ∀ g U, U ∈ R → M (act g U) = M U)
    (horbit : ∀ W U U', IsMinimalConfiguration S M R W U → IsMinimalConfiguration S M R W U' →
      ∃ g, U' = act g U)
    (frame : X → 𝒢) (hcov : ∀ g U, frame (act g U) = frame U * g⁻¹)
    {D : Set X} (hD : MeasurableSet D) (hRD : R ⊆ D) (hDact : ∀ g U, act g U ∈ D ↔ U ∈ D)
    (hframe : Measurable (D.domRestrict frame)) :
    ∃ crit : Y → X, Measurable crit ∧ (∀ W, crit W ∈ R) ∧
      ∀ W, (∃ U, IsMinimalConfiguration S M R W U) →
        IsMinimalConfiguration S M R W (crit W) ∧ frame (crit W) = 1 := by
  classical
  have : Nonempty X := ⟨U₀⟩
  set G : Set X := {U | U ∈ D ∧ frame U = 1} with hG_def
  have hGm : MeasurableSet G := by
    have h := hD.subtype_image (hframe (measurableSet_singleton (1 : 𝒢)))
    convert h using 1
    ext U
    constructor
    · rintro ⟨hU, h1⟩
      exact ⟨⟨U, hU⟩, h1, rfl⟩
    · rintro ⟨⟨V, hV⟩, h1, rfl⟩
      exact ⟨hV, h1⟩
  have hfixmin : ∀ W U, IsMinimalConfiguration S M R W U →
      IsMinimalConfiguration S M R W (act (frame U) U) := fun W U ⟨hUR, hUM, hmin⟩ ↦
    ⟨(hRact _ _).2 hUR, (hMact _ _ hUR).trans hUM, fun U' hU' hM' ↦
      (hSact _ _ hUR).trans_le (hmin U' hU' hM')⟩
  have hfixG : ∀ W U, IsMinimalConfiguration S M R W U → act (frame U) U ∈ G :=
    fun W U hU ↦ ⟨(hDact _ _).2 (hRD hU.1), by rw [hcov, mul_inv_cancel]⟩
  have huniq : ∀ W, {U | IsMinimalConfiguration S M R W U ∧ U ∈ G}.Subsingleton := by
    rintro W U ⟨hU, -, hU1⟩ U' ⟨hU', -, hU'1⟩
    obtain ⟨g, rfl⟩ := horbit W U U' hU hU'
    rw [hcov, hU1, one_mul, inv_eq_one] at hU'1
    rw [hU'1, hact1]
  have hs := (measurableSet_setOf_isMinimalConfiguration_of_continuousOn hR hM hS).inter
    (measurable_snd hGm)
  obtain ⟨hdom, f, hf, hfs⟩ := hs.exists_measurable_eq_of_injOn_fst
    fun p hp q hq hpq ↦ Prod.ext hpq (huniq q.1 ⟨hpq ▸ hp.1, hp.2⟩ hq)
  set dom := Prod.fst '' ({p : Y × X | IsMinimalConfiguration S M R p.1 p.2} ∩ Prod.snd ⁻¹' G)
  have hfdom : ∀ W ∈ dom, IsMinimalConfiguration S M R W (f W) ∧ f W ∈ G := by
    rintro W ⟨p, hp, rfl⟩
    rw [hfs p hp]
    exact hp
  refine ⟨dom.piecewise f fun _ ↦ U₀, hf.piecewise hdom measurable_const, fun W ↦ ?_,
    fun W ⟨U₁, hU₁⟩ ↦ ?_⟩
  · by_cases hW : W ∈ dom
    · rw [Set.piecewise_eq_of_mem _ _ _ hW]
      exact (hfdom W hW).1.1
    · rw [Set.piecewise_eq_of_notMem _ _ _ hW]
      exact hU₀
  · have hW : W ∈ dom := ⟨(W, act (frame U₁) U₁), ⟨hfixmin W U₁ hU₁, hfixG W U₁ hU₁⟩, rfl⟩
    rw [Set.piecewise_eq_of_mem _ _ _ hW]
    exact ⟨(hfdom W hW).1, (hfdom W hW).2.2⟩

/-- **A Borel choice of minimal configurations on a set of data from a covariant frame**
(`exists_measurable_isMinimalConfiguration_of_frame` with the orbit uniqueness required only on
an open set `E` of data, the form of the uniqueness clause of CMP 102b Theorem 1, which holds on
the data with the curvature bound (7) only): a Borel map with values in `R` chooses a minimal
configuration with frame `1` for every `W ∈ E` that has one. The admissible set is restricted to
`R ∩ M⁻¹' E` (`isMinimalConfiguration_inter_preimage_iff`), open since `M` is continuous on
`R`. -/
theorem exists_measurable_isMinimalConfiguration_of_frame_of_mem [StandardBorelSpace Y]
    [StandardBorelSpace X] {R : Set X} (hR : IsOpen R) {U₀ : X} (hU₀ : U₀ ∈ R) {M : X → Y}
    (hM : ContinuousOn M R) {S : X → ℝ} (hS : Continuous S) {E : Set Y} (hE : IsOpen E)
    {𝒢 : Type*} [Group 𝒢] [MeasurableSpace 𝒢] [MeasurableSingletonClass 𝒢]
    (act : 𝒢 → X → X) (hact1 : ∀ U, act 1 U = U)
    (hRact : ∀ g U, act g U ∈ R ↔ U ∈ R)
    (hSact : ∀ g U, U ∈ R → S (act g U) = S U) (hMact : ∀ g U, U ∈ R → M (act g U) = M U)
    (horbit : ∀ W ∈ E, ∀ U U', IsMinimalConfiguration S M R W U →
      IsMinimalConfiguration S M R W U' → ∃ g, U' = act g U)
    (frame : X → 𝒢) (hcov : ∀ g U, frame (act g U) = frame U * g⁻¹)
    {D : Set X} (hD : MeasurableSet D) (hRD : R ⊆ D) (hDact : ∀ g U, act g U ∈ D ↔ U ∈ D)
    (hframe : Measurable (D.domRestrict frame)) :
    ∃ crit : Y → X, Measurable crit ∧ (∀ W, crit W ∈ R) ∧
      ∀ W ∈ E, (∃ U, IsMinimalConfiguration S M R W U) →
        IsMinimalConfiguration S M R W (crit W) ∧ frame (crit W) = 1 := by
  rcases (R ∩ M ⁻¹' E).eq_empty_or_nonempty with h0 | ⟨U₁, hU₁⟩
  · refine ⟨fun _ ↦ U₀, measurable_const, fun _ ↦ hU₀, fun W hW ⟨U, hU⟩ ↦ ?_⟩
    have h := (isMinimalConfiguration_inter_preimage_iff.2 ⟨hW, hU⟩).1
    rw [h0] at h
    exact absurd h (Set.notMem_empty U)
  have hRact' : ∀ g U, act g U ∈ R ∩ M ⁻¹' E ↔ U ∈ R ∩ M ⁻¹' E := fun g U ↦ by
    refine ⟨fun h ↦ ⟨(hRact g U).1 h.1, ?_⟩, fun h ↦ ⟨(hRact g U).2 h.1, ?_⟩⟩
    · have h2 : M (act g U) ∈ E := h.2
      change M U ∈ E
      rwa [hMact g U ((hRact g U).1 h.1)] at h2
    · change M (act g U) ∈ E
      rw [hMact g U h.1]
      exact h.2
  obtain ⟨crit, hm, hcR, hc⟩ := exists_measurable_isMinimalConfiguration_of_frame
    (hM.isOpen_inter_preimage hR hE) hU₁ (hM.mono Set.inter_subset_left) hS act hact1 hRact'
    (fun g U h ↦ hSact g U h.1) (fun g U h ↦ hMact g U h.1)
    (fun W U U' hU hU' ↦ horbit W (isMinimalConfiguration_inter_preimage_iff.1 hU).1 U U'
      (isMinimalConfiguration_inter_preimage_iff.1 hU).2
      (isMinimalConfiguration_inter_preimage_iff.1 hU').2)
    frame hcov hD (Set.inter_subset_left.trans hRD) hDact hframe
  refine ⟨crit, hm, fun W ↦ (hcR W).1, fun W hW ⟨U, hU⟩ ↦ ?_⟩
  obtain ⟨hmin, h1⟩ := hc W ⟨U, isMinimalConfiguration_inter_preimage_iff.2 ⟨hW, hU⟩⟩
  exact ⟨(isMinimalConfiguration_inter_preimage_iff.1 hmin).2, h1⟩

end Generic

end LatticeGauge.LargeField
