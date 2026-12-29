/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverFluxWindow

/-!
# Failure of a common critical window over all colour sizes

The mixed datum is the pullback of the identity datum from the base torus.
For every positive depth and outer radius, at every sufficiently large rank,
no gauge orbit contains all critical fields. This holds even on proper covers.
-/

@[expose] public section

open Finset Matrix Matrix.specialUnitaryGroup NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator Real

namespace LatticeGauge.LargeField

open Abelian

/-- At fixed period and positive depth, the window for uniqueness cannot be
chosen before the colour type. Neither a smaller data tolerance nor a larger
geometric separation helps for this flat datum. -/
theorem eventually_not_unique_critical_pullbackMixedField
    {ι : Type*} [Fintype ι] [LinearOrder ι] {μ ν : ι} (hμν : μ < ν)
    {L K : ℕ} [NeZero L] (hL : 2 ≤ L) (hK : 1 ≤ K) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧
      ∀ (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n], Fintype.card n = m →
      ∀ {N P : ℕ} [NeZero N] [NeZero P] (hNP : N ∣ P) (M : ℕ) (ϱ : ℝ),
      let Ω := truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) K
      let Φ := fun i b ↦ mixedData Ω (1 : LevelField ι n L N K) i b
      let Ω' := fun j ↦ univ.filter
        (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · ∈ Ω j)
      let Ψ := pullbackMixedField hNP
        (isDomainSequence_truncatedDomains (isDomainSequence_univ K M ϱ) K) Φ
      let R := (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ a) (fun _ ↦ a)
        Ω' K Set.univ).preimage toUnitaryLevelField
      let J := fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ)
      (∀ ε > 0, MixedCurvatureSmall Ω ε Φ) ∧
      ¬ ∃ U : LevelField ι n L P K, ∀ V, IsCriticalConfiguration J
          (domainWilsonAction Set.univ) (mixedData Ω') R Ψ V →
        ∃ u : (ι → ZMod (towerSize L P K)) → specialUnitaryGroup n ℂ,
          V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  let t := fun m : ℕ ↦ 2 * π / m
  have ht : Tendsto t atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hs := levelSpacing_pos (NeZero.pos L) K
  have hp : ∀ᶠ m in atTop, 4 * t m < a * levelSpacing L K ^ 2 :=
    (ht.const_mul 4).eventually (gt_mem_nhds (by rw [mul_zero]; positivity))
  have hl : ∀ᶠ m in atTop, (Fintype.card ι : ℝ) * (2 * (4 * t m)) < a * levelSpacing L K ^ 3 :=
    (((ht.const_mul 4).const_mul 2).const_mul (Fintype.card ι : ℝ)).eventually
      (gt_mem_nhds (by simp only [mul_zero]; positivity))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds (by positivity : 0 < π / 3)),
    hp, hl] with m hm hangle hp' hl'
  refine ⟨hm, ?_⟩
  intro n _ _ _ hn N P _ _ hNP M ϱ Ω Φ Ω' Ψ R J
  obtain ⟨g, hg, hd, htr⟩ := exists_scalar_trace_seriesLog (n := n) (by rw [hn]; exact hangle)
  have hg1 : g ≠ 1 := by
    rintro rfl
    rw [OneMemClass.coe_one, seriesLog_one, trace_zero] at htr
    exact (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) htr.symm
  rw [hn] at hd
  obtain ⟨U, hu, hc, -⟩ := exists_isCriticalConfiguration_mixedData_one_of_scalar
    (N := P) hL hK hμν hg hg1 hd hp' hl'
  constructor
  · exact fun _ hε ↦ mixedCurvatureSmall_mixedData_one Ω hε
  · have hΨ : mixedData Ω' (1 : LevelField ι n L P K) = Ψ :=
      mixedData_comp_torusReduce_eq_pullbackMixedField hNP
        (isDomainSequence_truncatedDomains (isDomainSequence_univ K M ϱ) K)
        (1 : LevelField ι n L N K)
    have hΩ : Ω' = truncatedDomains
        (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L P K)))) K := by
      unfold Ω' Ω
      rw [← truncatedDomains_filter_torusReduce hNP]
      simp
    have hc' : IsCriticalConfiguration J (domainWilsonAction Set.univ)
        (mixedData Ω') R Ψ U := by
      rw [← hΨ]
      unfold R
      rw [hΩ, domainRegularSet_truncatedDomains_self]
      exact hc
    have hf : ∀ p, plaquetteHolonomy (Pi.single · 1) (1 : LevelField ι n L P K) p = 1 :=
      fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]
    have h1 := (isMinimalConfiguration_of_plaquetteHolonomy_eq_one hf hΨ K ha).2
    rintro ⟨W, hw⟩
    obtain ⟨u, hu'⟩ := hw U hc'
    obtain ⟨v, hv⟩ := hw 1 h1
    have h0 := levelWilsonAction_eq_zero_of_forall hf
    rw [domainWilsonAction_univ, hu', levelWilsonAction_gaugeTransform] at hu
    rw [hv, levelWilsonAction_gaugeTransform] at h0
    exact hu.ne h0.symm

end LatticeGauge.LargeField

/-! ### Axiom guards -/

open LatticeGauge.LargeField

/-- info:
'Matrix.specialUnitaryGroup.trace_seriesLog_eq_of_joinedIn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.trace_seriesLog_eq_of_joinedIn

/-- info:
'Matrix.specialUnitaryGroup.joinedIn_expTracelessPart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.joinedIn_expTracelessPart

/-- info:
'Matrix.norm_tracelessPart_le_two_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_tracelessPart_le_two_mul

/-- info:
'Matrix.specialUnitaryGroup.joinedIn_one_of_trace_argSelfAdjoint_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.joinedIn_one_of_trace_argSelfAdjoint_eq_zero

/-- info:
'Matrix.specialUnitaryGroup.exists_scalar_trace_seriesLog'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.exists_scalar_trace_seriesLog

/-- info:
'Matrix.specialUnitaryGroup.hasDerivAt_trace_of_scalar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.hasDerivAt_trace_of_scalar

/-- info:
'LatticeGauge.exists_smul_one_pathHolonomy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_smul_one_pathHolonomy

/-- info:
'LatticeGauge.torusSpecialUnitaryBlockAverageMap_of_scalar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusSpecialUnitaryBlockAverageMap_of_scalar

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_domainWilsonAction_of_scalar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.isCriticalConfiguration_domainWilsonAction_of_scalar

/-- info:
'JoinedIn.trans_unitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JoinedIn.trans_unitary

/-- info:
'JoinedIn.mul_unitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JoinedIn.mul_unitary

/-- info:
'JoinedIn.inv_unitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JoinedIn.inv_unitary

/-- info:
'JoinedIn.refl_unitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JoinedIn.refl_unitary

/-- info:
'LatticeGauge.joinedIn_pathHolonomy_rectangle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.joinedIn_pathHolonomy_rectangle

/-- info:
'LatticeGauge.joinedIn_plaquetteHolonomy_of_joinedIn_pathHolonomy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.joinedIn_plaquetteHolonomy_of_joinedIn_pathHolonomy

/-- info:
'LatticeGauge.torusSpecialUnitaryBlockAverageMap_ite_zero_of_scalar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusSpecialUnitaryBlockAverageMap_ite_zero_of_scalar

/-- info:
'LatticeGauge.LargeField.gaugeBlockLift_ite_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.gaugeBlockLift_ite_mem_domainRegularSet

/-- info:
'LatticeGauge.LargeField.exists_isCriticalConfiguration_mixedData_one_of_scalar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isCriticalConfiguration_mixedData_one_of_scalar

/-- info:
'LatticeGauge.joinedIn_torusSpecialUnitaryBlockAverageMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.joinedIn_torusSpecialUnitaryBlockAverageMap

/-- info:
'LatticeGauge.joinedIn_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.joinedIn_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap

/-- info:
'LatticeGauge.LargeField.trace_seriesLog_plaquetteHolonomy_finestAverage_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.trace_seriesLog_plaquetteHolonomy_finestAverage_eq_zero

/-- info:
'LatticeGauge.LargeField.exists_mixedCurvatureSmall_not_exists_of_trace_seriesLog'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_mixedCurvatureSmall_not_exists_of_trace_seriesLog

/-- info:
'LatticeGauge.LargeField.exists_not_descent_of_scalar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_not_descent_of_scalar

/-- info:
'LatticeGauge.LargeField.eventually_not_descent_of_large_card'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.eventually_not_descent_of_large_card

/-- info:
'LatticeGauge.LargeField.eventually_not_unique_critical_pullbackMixedField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.eventually_not_unique_critical_pullbackMixedField

/-- info:
'LatticeGauge.joinedIn_expTracelessPart_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.joinedIn_expTracelessPart_mul

/-- info:
'LatticeGauge.joinedIn_one_toUnitary_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.joinedIn_one_toUnitary_iff

/-- info:
'selfAdjoint.norm_expUnitary_sub_one_lt_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selfAdjoint.norm_expUnitary_sub_one_lt_one

/-- info:
'Matrix.trace_seriesLog_smul_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.trace_seriesLog_smul_one
