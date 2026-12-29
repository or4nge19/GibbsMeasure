/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverFlat
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverLiftProfile
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedDomainMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCube

/-!
# Cover minima and critical lifts at positive depth

The same curved SU(2) field minimises on one proper cover and lifts as a critical point
to a second proper cover with the regularity count stopped before a nonempty layer.
-/

@[expose] public section

open Finset Matrix Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Abelian Multiscale

local notation "h₂₄" => (show (2 : ℕ) ∣ 4 by decide)
local notation "h₄₈" => (show (4 : ℕ) ∣ 8 by decide)
local notation "hX" => isDomainSequence_univ (ι := Fin 2) (L := 2) (N := 2) 1 1 12
local notation "Ω₂" =>
  truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))) 1
local notation "π₂₄" => torusReduce (Fin 2) (towerSize_dvd_towerSize (L := 2) h₂₄ 1)
local notation "π₄₈" => torusReduce (Fin 2) (towerSize_dvd_towerSize (L := 2) h₄₈ 1)
local notation "Ω₄" => (fun j ↦ univ.filter (π₂₄ · ∈ Ω₂ j))
local notation "hΩ₂" => isDomainSequence_truncatedDomains hX 1
local notation "hΩ₄" => IsDomainSequence.filter_torusReduce h₂₄ hΩ₂
local notation "D₂" => plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1

/-- Arbitrarily small nonzero mixed curvature, a nonflat global minimiser on the first
cover and its critical lift to the second. The lifted data still read the coarse bonds. -/
theorem exists_minimal_critical_pullbackMixedField_curved {r : ℝ} (hr : 0 < r) :
    Ω₄ 1 = univ ∧
    ∃ ε ∈ Set.Ioo 0 r, ∃ Φ : MixedField (Fin 2) (Fin 2) 2 2 1 Ω₂,
      MixedCurvatureSmall Ω₂ ε Φ ∧
      mixedHolonomy Ω₂ Φ 0 ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      (∃ W : LevelField (Fin 2) (Fin 2) 2 2 1,
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω₂) Set.univ Φ W ∧
        ∀ {P : ℕ} [NeZero P] (hP : 2 ∣ P),
          let π := torusReduce (Fin 2) (towerSize_dvd_towerSize (L := 2) hP 1)
          IsCriticalConfiguration
            (fun (Z : LevelField (Fin 2) (Fin 2) 2 P 1) l ↦ (Z l : Matrix (Fin 2) (Fin 2) ℂ))
            (domainWilsonAction Set.univ) (mixedData (fun j ↦ univ.filter (π · ∈ Ω₂ j)))
            Set.univ (pullbackMixedField hP hΩ₂ Φ) (fun l ↦ W ⟨π l.site, l.dir⟩)) ∧
      let Ψ := pullbackMixedField h₂₄ hΩ₂ Φ
      ∃ U : LevelField (Fin 2) (Fin 2) 2 4 1, (∃ p, plaquetteHolonomy (Pi.single · 1) U p ≠ 1) ∧
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω₄) Set.univ Ψ U ∧
        ∃ e ∈ Set.Ioo 0 r,
        IsCriticalConfiguration
          (fun (W : LevelField (Fin 2) (Fin 2) 2 4 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
          (domainWilsonAction Set.univ) (mixedData Ω₄)
          ((domainRegularSet (Pi.single · 1) D₂ 2 (fun _ ↦ e) (fun _ ↦ e) Ω₄ 0 Set.univ).preimage
            toUnitaryLevelField) Ψ U ∧
        IsCriticalConfiguration
          (fun (W : LevelField (Fin 2) (Fin 2) 2 8 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
          (domainWilsonAction Set.univ) (mixedData (fun j ↦ univ.filter (π₄₈ · ∈ Ω₄ j)))
          ((domainRegularSet (Pi.single · 1) D₂ 2 (fun _ ↦ e) (fun _ ↦ e)
            (fun j ↦ univ.filter (π₄₈ · ∈ Ω₄ j)) 0 Set.univ).preimage toUnitaryLevelField)
          (pullbackMixedField h₄₈ hΩ₄ Ψ) (fun l ↦ U ⟨π₄₈ l.site, l.dir⟩) := by
  obtain ⟨a, ha, H⟩ := exists_minimal_critical_pullbackMixedField
    (ι := Fin 2) (n := Fin 2) (L := 2) le_rfl
  obtain ⟨B, hB, H⟩ := H (P := 4) 1
  obtain ⟨c, hc, G⟩ := exists_isCriticalConfiguration_comp_torusReduce_of_le
    (ι := Fin 2) (n := Fin 2) (L := 2) le_rfl
  let s := c * levelSpacing 2 1 ^ 2
  have hs : 0 < s := mul_pos hc (pow_pos (levelSpacing_pos (by decide) 1) 2)
  obtain ⟨a₀, ha₀, F⟩ := exists_minimal_critical_comp_torusReduce
    (ι := Fin 2) (n := Fin 2) (L := 2) le_rfl
  obtain ⟨B₀, hB₀, F⟩ := F (N := 2) 1
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min (lt_min hr (div_pos ha₀ hB₀)) (div_pos (lt_min hr (lt_min ha hs)) hB))
  have hεr := (lt_min_iff.mp (lt_min_iff.mp hε').1).1
  have hεa : B₀ * ε ≤ a₀ := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hB₀).1 (lt_min_iff.mp (lt_min_iff.mp hε').1).2).le
  let e := B * ε
  have he := mul_pos hB hε
  have he' : e < min r (min a s) := by
    rw [show e = ε * B from mul_comm _ _]
    exact (lt_div_iff₀ hB).1 (lt_min_iff.mp hε').2
  obtain ⟨her, hea, hes⟩ := (show e < r ∧ e < a ∧ e < s by simpa [lt_min_iff] using he')
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min Real.pi_pos hε)
  let V : LevelField (Fin 2) (Fin 2) 2 2 0 :=
    Pi.mulSingle ⟨0, 0⟩ (expI (diagonalSub 0 1 t))
  let Φ := levelMixedField (K := 1) 2 2 0 V
  have ht₀ := (abs_of_pos ht).trans_lt ht'
  have hQ : 2 ≤ towerSize 2 2 0 := le_rfl
  have hΦ : MixedCurvatureSmall Ω₂ ε Φ :=
    (mixedCurvatureSmall_levelMixedField_iff (K := 1) (by decide : 0 ≤ 1) ε V).2 fun p ↦
      (norm_plaquetteHolonomy_single_diagonalSub_sub_one_le hQ (0 : Fin 2) 1 0 t p).trans_lt
        (lt_min_iff.mp ht₀).2
  have hcurved : mixedHolonomy Ω₂ Φ 0 ⟨0, 0, 1, by decide⟩ ≠ 1 := by
    have h := mixedHolonomy_levelMixedField (K := 1) (by decide : 0 ≤ 1) V
      ⟨0, 0, 1, by decide⟩
    refine ne_of_eq_of_ne h ?_
    unfold V
    rw [plaquetteHolonomy_mulSingle_base (Pi.single · 1) (by decide : (0 : Fin 2) < 1)
      (pi_single_ne_zero hQ 1)]
    exact expI_diagonalSub_ne_one (by decide) (abs_pos.mpr ht.ne') (lt_min_iff.mp ht₀).1
  obtain ⟨W, hW, hw⟩ := F hX rfl (by norm_num) (by norm_num) 1 le_rfl ε hε hεa Φ hΦ
  refine ⟨by simp [truncatedDomains], ε, ⟨hε, hεr⟩, Φ, hΦ, hcurved,
    ⟨W, hW, by intro P _ hP; exact (hw hP).1⟩, ?_⟩
  intro Ψ
  obtain ⟨U, hU, hwin⟩ := H h₂₄ hX rfl (by norm_num) (by norm_num) 1 le_rfl ε hε hea.le Φ hΦ
  refine ⟨U, ?_, hU, e, ⟨he, her⟩, ?_⟩
  · by_contra! hflat
    exact hcurved (mixedHolonomy_eq_one_of_flat_pullbackMixedField h₂₄ hΩ₂
      (by simp [truncatedDomains]) (by norm_num) (Φ := Φ) hflat hU.2.1 0 _
      ((isMixedPlaquette_truncatedDomains_univ_iff (K := 1) (by decide : 0 ≤ 1) 0 _).2 rfl))
  · let R := (domainRegularSet (Pi.single · 1) D₂ 2 (fun _ ↦ e) (fun _ ↦ e)
      Ω₄ 0 Set.univ).preimage (toUnitaryLevelField (L := 2) (N := 4) (m := 1))
    have hm : IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω₄) R Ψ U :=
      ⟨domainRegularSet_subset_of_le (by decide : 1 ≤ 2) he.le (by decide : 0 ≤ 1)
        (fun _ ↦ Subset.rfl) Set.Subset.rfl (hwin e le_rfl).1.1, hU.2.1,
        fun W _ hW ↦ hU.2.2 W trivial hW⟩
    obtain ⟨S, hS, hSU⟩ := exists_differentiable_domainWilsonAction
      (ι := Fin 2) (n := Fin 2) (L := 2) (N := 4) (m := 1) Set.univ
    have hc := hm.isCriticalConfiguration hSU hS.differentiableAt
    exact ⟨hc, G h₄₈ hΩ₄ (by norm_num) 0 1 (fun x ↦ layer_le _ _ _) Ψ e hes.le U hc⟩

/-- A constant nonidentity coarse field is flat. The proper cover has a flat realisation,
and in any window every minimum has the same rooted orbit. -/
theorem exists_minimal_critical_pullbackMixedField_flat_witness :
    ∃ Φ : MixedField (Fin 2) (Fin 2) 2 2 1 Ω₂,
      (∀ b, Φ 0 b ≠ 1) ∧ (∀ i p, IsMixedPlaquette Ω₂ i p → mixedHolonomy Ω₂ Φ i p = 1) ∧
      let Ψ := pullbackMixedField h₂₄ hΩ₂ Φ
      ∃ U : LevelField (Fin 2) (Fin 2) 2 4 1,
        (∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) ∧
        ∀ e > 0, let R := (domainRegularSet (Pi.single · 1) D₂ 2 (fun _ ↦ e) (fun _ ↦ e)
          Ω₄ 1 Set.univ).preimage toUnitaryLevelField
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω₄) R Ψ U ∧
        ∀ V, IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω₄) R Ψ V →
          ∃ u : (Fin 2 → ZMod (towerSize 2 4 1)) → specialUnitaryGroup (Fin 2) ℂ,
            (∀ i ≤ 1, ∀ z ∈ levelSites 2 4 1 Ω₄ i, u (towerLift 2 4 1 i z) = 1) ∧
            V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  let g := expI (diagonalSub (0 : Fin 2) 1 1)
  have hg : g ≠ 1 :=
    expI_diagonalSub_ne_one (by decide) (by norm_num) (by rw [abs_one]; linarith [Real.pi_gt_three])
  let W : LevelField (Fin 2) (Fin 2) 2 2 0 := fun _ ↦ g
  let Φ := levelMixedField (K := 1) 2 2 0 W
  have hf : ∀ i p, IsMixedPlaquette Ω₂ i p → mixedHolonomy Ω₂ Φ i p = 1 := by
    rintro ⟨i, hi⟩ p hp
    obtain rfl : i = 0 :=
      (isMixedPlaquette_truncatedDomains_univ_iff (K := 1) (by decide : 0 ≤ 1) _ p).1 hp
    refine (mixedHolonomy_levelMixedField (K := 1) (by decide : 0 ≤ 1) W p).trans ?_
    simp [W, plaquetteHolonomy, squareHolonomy]
  obtain ⟨U, hU, H⟩ := exists_minimal_critical_pullbackMixedField_flat le_rfl h₂₄ hX rfl
    (by norm_num) (by norm_num) (k := 1) le_rfl (Φ := Φ) hf
  refine ⟨Φ, ?_, hf, U, hU, fun e he ↦ ⟨(H 1 e he).1, (H 1 e he).2.2⟩⟩
  intro b
  simpa [Φ, W, levelMixedField] using hg

/-- On the circle the rooted orbit contains every field with the prescribed data, even
for an arbitrary SU(2) element on the one coarse loop. -/
theorem exists_minimal_critical_unique_pullbackMixedField_witness
    (g : specialUnitaryGroup (Fin 2) ℂ) :
    let Ω := truncatedDomains (fun _ ↦ (univ : Finset (Fin 1 → ZMod (towerSize 2 1 1)))) 1
    let hΩ := isDomainSequence_truncatedDomains
      (isDomainSequence_univ (ι := Fin 1) (L := 2) (N := 1) 1 1 10) 1
    let Ω' := fun j ↦ univ.filter (torusReduce (Fin 1)
      (towerSize_dvd_towerSize (L := 2) (one_dvd 2) 1) · ∈ Ω j)
    let Ψ := pullbackMixedField (one_dvd 2) hΩ (fun _ _ ↦ g)
    ∃ U : LevelField (Fin 1) (Fin 2) 2 2 1,
      IsCriticalConfiguration
        (fun (W : LevelField (Fin 1) (Fin 2) 2 2 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
        (domainWilsonAction Set.univ) (mixedData Ω')
        ((domainRegularSet (Pi.single · 1) D₂ 2 (fun _ ↦ 1) (fun _ ↦ 1) Ω' 1 Set.univ).preimage
          toUnitaryLevelField) Ψ U ∧
      ∀ V, mixedData Ω' V = Ψ →
        ∃ u : (Fin 1 → ZMod (towerSize 2 2 1)) → specialUnitaryGroup (Fin 2) ℂ,
          (∀ i ≤ 1, ∀ z ∈ levelSites 2 2 1 Ω' i, u (towerLift 2 2 1 i z) = 1) ∧
          V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  intro Ω hΩ Ω' Ψ
  obtain ⟨U, hU, H⟩ := exists_minimal_critical_unique_pullbackMixedField_of_subsingleton
    (n := Fin 2) (one_dvd 2) (isDomainSequence_univ (ι := Fin 1) (L := 2) (N := 1) 1 1 10)
    rfl (by norm_num) (k := 1) le_rfl fun _ _ ↦ g
  exact ⟨U, (hU 1 1 one_pos).2, H⟩

end LatticeGauge.LargeField

/-! ### Axiom guards -/

open LatticeGauge.LargeField

/-- info:
'Matrix.specialUnitaryGroup.continuousAt_of_comp_expTracelessPart_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.continuousAt_of_comp_expTracelessPart_mul

/-- info:
'LatticeGauge.LargeField.exists_continuousAt_mixedData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_continuousAt_mixedData

/-- info:
'LatticeGauge.exists_isMinimalConfiguration_of_sublevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_isMinimalConfiguration_of_sublevel

/-- info:
'LatticeGauge.LargeField.exists_isMinimalConfiguration_closure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isMinimalConfiguration_closure

/-- info:
'LatticeGauge.LargeField.exists_levelWilsonAction_le_of_mixedCurvatureSmall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_levelWilsonAction_le_of_mixedCurvatureSmall

/-- info:
'LatticeGauge.LargeField.mem_domainRegularSet_of_levelWilsonAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_domainRegularSet_of_levelWilsonAction

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_of_levelWilsonAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_of_levelWilsonAction

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_of_mixedCurvatureSmall_fixed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_of_mixedCurvatureSmall_fixed

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_pullbackMixedField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_pullbackMixedField

/-- info:
'LatticeGauge.LargeField.plaquetteHolonomy_finestAverage_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.plaquetteHolonomy_finestAverage_eq_one

/-- info:
'LatticeGauge.LargeField.isPlaquetteBoundOver_finestAverage_of_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.isPlaquetteBoundOver_finestAverage_of_flat

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_eq_of_mixedData_eq_of_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_gaugeTransform_eq_of_mixedData_eq_of_flat

/-- info:
'LatticeGauge.LargeField.mixedHolonomy_eq_one_of_flat_pullbackMixedField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mixedHolonomy_eq_one_of_flat_pullbackMixedField

/-- info:
'LatticeGauge.LargeField.isMinimalConfiguration_of_plaquetteHolonomy_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.isMinimalConfiguration_of_plaquetteHolonomy_eq_one

/-- info:
'LatticeGauge.LargeField.exists_flat_pullbackMixedField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_flat_pullbackMixedField

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_pullbackMixedField_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_pullbackMixedField_flat

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_unique_pullbackMixedField_of_subsingleton'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_minimal_critical_unique_pullbackMixedField_of_subsingleton

/-- info:
'LatticeGauge.plaquetteLayer_le_plaquetteLayer_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteLayer_le_plaquetteLayer_add

/-- info:
'LatticeGauge.LargeField.exists_isCriticalConfiguration_comp_torusReduce_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isCriticalConfiguration_comp_torusReduce_of_le

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_comp_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_comp_torusReduce

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_pullbackMixedField_curved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_pullbackMixedField_curved

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_pullbackMixedField_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_pullbackMixedField_flat_witness

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_unique_pullbackMixedField_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_minimal_critical_unique_pullbackMixedField_witness
