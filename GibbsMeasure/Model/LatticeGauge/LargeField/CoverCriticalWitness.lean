/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverComparison
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverEnergy
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverSupport
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverTangent
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverVariationalFixed
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverMinimumWitness

/-!
# A nonflat critical orbit on a proper cover

Doubling both periods gives a four-sheeted cover. Arbitrarily small curved SU(2) data
have a global minimiser there.
Every critical field in the same strict window belongs to its rooted gauge orbit.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Abelian Multiscale

local notation "h₂₄" => (show (2 : ℕ) ∣ 4 by decide)
local notation "hX" => isDomainSequence_univ (ι := Fin 2) (L := 2) (N := 2) 1 1 12
local notation "Ω₂" =>
  truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))) 1
local notation "π₂₄" => torusReduce (Fin 2) (towerSize_dvd_towerSize (L := 2) h₂₄ 1)
local notation "Ω₄" => (fun j ↦ univ.filter (π₂₄ · ∈ Ω₂ j))
local notation "hΩ₂" => isDomainSequence_truncatedDomains hX 1
local notation "D₂" => plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1

/-- With the same cut-one data, regularity counts zero and one have the same
unique critical orbit in arbitrarily small windows. -/
theorem exists_minimal_critical_unique_pullbackMixedField_curved {r : ℝ} (hr : 0 < r) :
    ∃ ε ∈ Set.Ioo 0 r, ∃ Φ : MixedField (Fin 2) (Fin 2) 2 2 1 Ω₂,
      MixedCurvatureSmall Ω₂ ε Φ ∧
      mixedHolonomy Ω₂ Φ 0 ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      let Ψ := pullbackMixedField h₂₄ hΩ₂ Φ
      ∃ U : LevelField (Fin 2) (Fin 2) 2 4 1, (∃ p, plaquetteHolonomy (Pi.single · 1) U p ≠ 1) ∧
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω₄) Set.univ Ψ U ∧
        ∃ e ∈ Set.Ioo 0 r, ∀ j ≤ 1,
        let R := (domainRegularSet (Pi.single · 1) D₂ 2 (fun _ ↦ e) (fun _ ↦ e)
          Ω₄ j Set.univ).preimage toUnitaryLevelField
        let J := fun (W : LevelField (Fin 2) (Fin 2) 2 4 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ)
        IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω₄) R Ψ U ∧
        ∀ V, IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω₄) R Ψ V →
          ∃ u : (Fin 2 → ZMod (towerSize 2 4 1)) → specialUnitaryGroup (Fin 2) ℂ,
            (∀ i ≤ 1, ∀ z ∈ levelSites 2 4 1 Ω₄ i, u (towerLift 2 4 1 i z) = 1) ∧
            V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  obtain ⟨a₀, a₁, B, -, ha₁, hB, heq, H⟩ :=
    exists_minimal_critical_unique_pullbackMixedField_fixed
      (ι := Fin 2) (n := Fin 2) (L := 2) le_rfl 4 1
  obtain ⟨-, ε, hε, Φ, hΦ, hcurved, -, -⟩ :=
    exists_minimal_critical_pullbackMixedField_curved (lt_min (lt_min hr ha₁) (div_pos hr hB))
  obtain ⟨hεr, hεa⟩ := lt_min_iff.mp (lt_min_iff.mp hε.2).1
  have he : B * ε < r := (mul_comm _ _).trans_lt ((lt_div_iff₀ hB).mp (lt_min_iff.mp hε.2).2)
  have he₀ := (mul_le_mul_of_nonneg_left hεa.le hB.le).trans_eq heq
  obtain ⟨U, hU, hw⟩ := H h₂₄ hX rfl (by norm_num) (by norm_num) 1 le_rfl ε hε.1 hεa.le Φ hΦ
  refine ⟨ε, ⟨hε.1, hεr⟩, Φ, hΦ, hcurved, U, ?_, hU, B * ε, ⟨mul_pos hB hε.1, he⟩, ?_⟩
  · by_contra! hflat
    exact hcurved (mixedHolonomy_eq_one_of_flat_pullbackMixedField h₂₄ hΩ₂
      (by simp [truncatedDomains]) (by norm_num) (Φ := Φ) hflat hU.2.1 0 _
      ((isMixedPlaquette_truncatedDomains_univ_iff (K := 1) (by decide : 0 ≤ 1) 0 _).2 rfl))
  · intro j hj
    exact ⟨(hw j hj _ le_rfl).2.1, (hw j hj _ le_rfl).2.2 he₀⟩

end LatticeGauge.LargeField

/-! ### Axiom guards -/

open LatticeGauge.LargeField

/-- info:
'HasStrictFDerivAt.exists_injOn_prodMk_of_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasStrictFDerivAt.exists_injOn_prodMk_of_injective

/-- info:
'HasStrictFDerivAt.exists_injOn_of_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasStrictFDerivAt.exists_injOn_of_injective

/-- info:
'HasDerivAt.eq_zero_of_norm_sq_le_of_hasDerivAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasDerivAt.eq_zero_of_norm_sq_le_of_hasDerivAt

/-- info:
'ContDiffAt.exists_injOn_fderiv_of_quadratic_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContDiffAt.exists_injOn_fderiv_of_quadratic_bound

/-- info:
'ContDiffAt.exists_implicit_chart_of_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContDiffAt.exists_implicit_chart_of_surjective

/-- info:
'Set.InjOn.exists_mem_nhdsSet_inter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Set.InjOn.exists_mem_nhdsSet_inter

/-- info:
'LowerSemicontinuousOn.exists_gt_injOn_inter_sublevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LowerSemicontinuousOn.exists_gt_injOn_inter_sublevel

/-- info:
'Continuous.exists_gt_injOn_inter_sublevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Continuous.exists_gt_injOn_inter_sublevel

/-- info:
'LatticeGauge.exists_unique_critical_of_prod_chart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_unique_critical_of_prod_chart

/-- info:
'LatticeGauge.exists_unique_critical_of_submersion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_unique_critical_of_submersion

/-- info:
'LatticeGauge.exists_contDiff_pathHolonomy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_contDiff_pathHolonomy

/-- info:
'LatticeGauge.gaugeTransform_baseFrame_of_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.gaugeTransform_baseFrame_of_eq_one

/-- info:
'LatticeGauge.exists_contDiff_gaugeTransform_baseFrame'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_contDiff_gaugeTransform_baseFrame

/-- info:
'LatticeGauge.LargeField.exists_norm_plaquetteHolonomy_finestAverage_le_spacing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_plaquetteHolonomy_finestAverage_le_spacing

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_norm_sub_le_of_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_gaugeTransform_norm_sub_le_of_flat

/-- info:
'Matrix.specialUnitaryGroup.exists_injOn_tracelessPart_seriesLog_star_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.exists_injOn_tracelessPart_seriesLog_star_mul

/-- info:
'Matrix.specialUnitaryGroup.analyticAt_tracelessPart_seriesLog_pi'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.analyticAt_tracelessPart_seriesLog_pi

/-- info:
'Matrix.specialUnitaryGroup.injective_fderiv_coe_expTracelessPart_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.injective_fderiv_coe_expTracelessPart_mul

/-- info:
'LatticeGauge.LargeField.contDiffAt_domainWilsonAction_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.contDiffAt_domainWilsonAction_comp

/-- info:
'LatticeGauge.LargeField.exists_unique_critical_near_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_unique_critical_near_flat

/-- info:
'LatticeGauge.LargeField.exists_norm_sub_sq_le_levelWilsonAction_of_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_sub_sq_le_levelWilsonAction_of_flat

/-- info:
'LatticeGauge.LargeField.exists_injOn_mixedData_critical_of_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_injOn_mixedData_critical_of_flat

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_eq_of_critical_of_levelWilsonAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_gaugeTransform_eq_of_critical_of_levelWilsonAction

/-- info:
'LatticeGauge.LargeField.exists_isMinimalConfiguration_of_critical_of_levelWilsonAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isMinimalConfiguration_of_critical_of_levelWilsonAction

/-- info:
'LatticeGauge.LargeField.levelWilsonAction_le_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.levelWilsonAction_le_of_mem_domainRegularSet

/-- info:
'LatticeGauge.LargeField.exists_isMinimalConfiguration_of_critical_fixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isMinimalConfiguration_of_critical_fixed

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_eq_of_critical_fixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_gaugeTransform_eq_of_critical_fixed

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_unique_pullbackMixedField_fixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_unique_pullbackMixedField_fixed

/-- info:
'LatticeGauge.exists_isMinimalConfiguration_of_descent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_isMinimalConfiguration_of_descent

/-- info:
'LatticeGauge.exists_hasDerivAt_of_not_isCriticalConfiguration'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_hasDerivAt_of_not_isCriticalConfiguration

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_unique_of_descent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_unique_of_descent

/-- info:
'LatticeGauge.LargeField.exists_mixedData_eq_of_mem_closure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_mixedData_eq_of_mem_closure

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_unique_pullbackMixedField_of_descent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_unique_pullbackMixedField_of_descent

/-- info:
'LatticeGauge.LargeField.exists_descent_of_mixedCurvatureSmall_fixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_descent_of_mixedCurvatureSmall_fixed

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_unique_pullbackMixedField_curved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_unique_pullbackMixedField_curved

/-- info:
'LatticeGauge.LargeField.exists_descent_of_levelWilsonAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_descent_of_levelWilsonAction

/-- info:
'LatticeGauge.LargeField.exists_descent_of_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_descent_of_flat

/-- info:
'HasDerivWithinAt.eventually_mem_interior_of_add_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasDerivWithinAt.eventually_mem_interior_of_add_mem

/-- info:
'HasDerivWithinAt.eventually_norm_lt_of_norm_add_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasDerivWithinAt.eventually_norm_lt_of_norm_add_lt

/-- info:
'LatticeGauge.contDiffAt_plaquetteDivergence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.contDiffAt_plaquetteDivergence

/-- info:
'LatticeGauge.LargeField.exists_hasDerivAt_mixedData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_hasDerivAt_mixedData

/-- info:
'LatticeGauge.LargeField.exists_descent_of_linear'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_descent_of_linear

/-- info:
'LatticeGauge.LargeField.exists_isCriticalConfiguration_iff_fderiv_mixedData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isCriticalConfiguration_iff_fderiv_mixedData

/-- info:
'LatticeGauge.LargeField.exists_mem_ker_fderiv_of_not_isCriticalConfiguration'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_mem_ker_fderiv_of_not_isCriticalConfiguration

/-- info:
'LatticeGauge.exists_gaugeTransform_comp_torusReduce_of_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_gaugeTransform_comp_torusReduce_of_add

/-- info:
'LatticeGauge.LargeField.exists_descent_of_mixedCurvatureSmall_cover'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_descent_of_mixedCurvatureSmall_cover

/-- info:
'LatticeGauge.LargeField.exists_mixedData_eq_of_gaugeTransform_comp_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_mixedData_eq_of_gaugeTransform_comp_add

/-- info:
'LatticeGauge.LargeField.exists_norm_plaquetteHolonomy_finestAverage_le_of_cone_spacing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_plaquetteHolonomy_finestAverage_le_of_cone_spacing

/-- info:
'LatticeGauge.LargeField.exists_isPlaquetteBoundOver_finestAverage_of_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isPlaquetteBoundOver_finestAverage_of_subset

/-- info:
'LatticeGauge.LargeField.exists_isDomainRelativeAxial_norm_finestAverage_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isDomainRelativeAxial_norm_finestAverage_sub_le

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_norm_sub_le_of_mixedData_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeTransform_norm_sub_le_of_mixedData_eq

/-- info:
'LatticeGauge.LargeField.exists_expTracelessPart_mul_eq_gaugeTransform_of_mixedData_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_expTracelessPart_mul_eq_gaugeTransform_of_mixedData_eq

/-- info:
'LatticeGauge.LargeField.exists_norm_plaquetteHolonomy_sub_one_lt_of_mixedCurvatureSmall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_plaquetteHolonomy_sub_one_lt_of_mixedCurvatureSmall

/-- info:
'LatticeGauge.IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_le_of_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_le_of_cone

/-- info:
'Matrix.specialUnitaryGroup.exists_expTracelessPart_mul_eq_of_norm_sub_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.exists_expTracelessPart_mul_eq_of_norm_sub_lt

/-- info:
'Submodule.disjoint_iff_exists_dual_of_isOpen'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.disjoint_iff_exists_dual_of_isOpen

/-- info:
'LatticeGauge.LargeField.exists_descent_iff_isMinOn_and_eq_of_isDomainRelativeAxial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_descent_iff_isMinOn_and_eq_of_isDomainRelativeAxial

/-- info:
'LatticeGauge.LargeField.sum_norm_sub_one_sq_le_of_sum_normalizedWilsonEnergy_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_norm_sub_one_sq_le_of_sum_normalizedWilsonEnergy_le

/-- info:
'LatticeGauge.LargeField.exists_descent_of_sum_norm_plaquetteHolonomy_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_descent_of_sum_norm_plaquetteHolonomy_sq

/-- info:
'LatticeGauge.LargeField.exists_descent_of_card_not_isMixedPlaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_descent_of_card_not_isMixedPlaquette

/-- info:
'LatticeGauge.LargeField.exists_dual_of_isMinOn_mixedData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_dual_of_isMinOn_mixedData

/-- info:
'LatticeGauge.LargeField.exists_descent_of_sum_norm_plaquetteHolonomy_sq_le_spacing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_descent_of_sum_norm_plaquetteHolonomy_sq_le_spacing
