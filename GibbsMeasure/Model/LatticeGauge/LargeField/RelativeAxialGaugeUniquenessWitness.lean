/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RelativeAxialGaugeUniqueness
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.FrozenExterior
public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Model.LatticeGauge.RegularGlue

/-!
# A curved joint witness of the relative averaged axial gauge from small plaquettes

`LargeField.exists_unique_isDomainRelativeAxial_curved_witness`: on the
torus `(ℤ/3)²` of depth `1` with the whole torus as domain, the plaquette premises of
`LargeField.exists_unique_isDomainRelativeAxial_of_isPlaquetteBoundOver` hold together at a curved
`SU(2)` background `U₀` and the flat field `U = 1`; both conclusions are drawn there, the
uniqueness as the equality of the gauges.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **A curved joint witness of `exists_unique_isDomainRelativeAxial_of_isPlaquetteBoundOver`.**
Exercises: (i) premise satisfiability: at the `c` the theorem gives for `r`, the two plaquette
premises hold together on `(ℤ/3)²`, depth `1`, all domains the torus, for a background `U₀` with
every plaquette within `c` of `1` and the flat `U = 1`; the smallness premise is regime-dependent
and is met by choosing `U₀` after `c`. (iii) `U₀` is curved: its plaquette at the origin is not
`1`, in the same statement. Not claimed: that the gauge `u` is nontrivial. -/
theorem exists_unique_isDomainRelativeAxial_curved_witness :
    ∃ ρ > 0, ∀ r > 0, ∃ U₀ U : LevelField (Fin 2) (Fin 2) 3 1 1,
      plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      (∃ u : (Fin 2 → ZMod (towerSize 3 1 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
        (∀ i ≤ 1, ∀ z ∈ levelSites 3 1 1 (fun _ ↦ Finset.univ) i,
          u (towerLift 3 1 1 i z) = 1) ∧
        mixedData (fun _ ↦ Finset.univ)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          mixedData (fun _ ↦ Finset.univ) U ∧
        IsDomainRelativeAxial r (fun _ ↦ Finset.univ) U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) ∧
      ∀ u u' : (Fin 2 → ZMod (towerSize 3 1 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
        (∀ i ≤ 1, ∀ z ∈ levelSites 3 1 1 (fun _ ↦ Finset.univ) i,
          u (towerLift 3 1 1 i z) = 1) →
        (∀ i ≤ 1, ∀ z ∈ levelSites 3 1 1 (fun _ ↦ Finset.univ) i,
          u' (towerLift 3 1 1 i z) = 1) →
        IsDomainRelativeAxial ρ (fun _ ↦ Finset.univ) U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) →
        IsDomainRelativeAxial ρ (fun _ ↦ Finset.univ) U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u' U) →
        u = u' := by
  obtain ⟨ρ, hρ, H⟩ :=
    exists_unique_isDomainRelativeAxial_of_isPlaquetteBoundOver (Fin 2) (ι := Fin 2) (L := 3)
  refine ⟨ρ, hρ, fun r hr ↦ ?_⟩
  obtain ⟨c, hc, Hc⟩ := H r hr
  obtain ⟨U₀, hp, hne⟩ :=
    Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin 2) (M := towerSize 3 1 1) (by decide) (μ₀ := (0 : Fin 2)) (ν₀ := 1) (by decide)
    (L := 1) (k := 0) (le_refl 1) (fun _ ↦ ∅) (κ₀ := c) hc
  have hU (p : LatticePlaquette (Fin 2 → ZMod (towerSize 3 1 1)) (Fin 2)) :
      ‖((plaquetteHolonomy (Pi.single · 1) (Matrix.specialUnitaryGroup.toUnitary ∘ U₀) p :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ c := by
    rw [← map_plaquetteHolonomy]
    exact (hp p).trans (div_le_self hc.le
      (one_le_pow₀ (Multiscale.one_le_layerScale (le_refl 1) _)))
  have hd₀ : ∀ m < 1, IsPlaquetteBoundOver 3 (towerSize 3 1 m)
      ↑(domainCoarseSites (fun _ ↦ (Finset.univ : Finset (Fin 2 → ZMod (towerSize 3 1 1)))) m)
      c (toUnitaryLevelField (finestAverage 3 1 (m + 1) U₀)) := by
    intro m hm
    obtain rfl : m = 0 := by omega
    simp only [finestAverage_self]
    exact isPlaquetteBoundOver_of_forall hU
  have hd₁ : ∀ m < 1, IsPlaquetteBoundOver 3 (towerSize 3 1 m)
      ↑(domainCoarseSites (fun _ ↦ (Finset.univ : Finset (Fin 2 → ZMod (towerSize 3 1 1)))) m)
      c (toUnitaryLevelField
        (finestAverage 3 1 (m + 1) (1 : LevelField (Fin 2) (Fin 2) 3 1 1))) := by
    intro m hm
    obtain rfl : m = 0 := by omega
    have h1 (p : LatticePlaquette (Fin 2 → ZMod (towerSize 3 1 1)) (Fin 2)) :
        ‖((plaquetteHolonomy (Pi.single · 1) (1 : LatticeLink (Fin 2 → ZMod (towerSize 3 1 1))
          (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ)) p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ c := by
      simpa [plaquetteHolonomy, squareHolonomy] using hc.le
    simp only [finestAverage_one, toUnitaryLevelField_one]
    exact isPlaquetteBoundOver_of_forall h1
  obtain ⟨hex, huq⟩ := Hc 1 1 1 0 (fun _ ↦ Finset.univ) (isDomainSequence_univ 1 1 0) U₀ 1 hd₀ hd₁
  exact ⟨U₀, 1, hne, hex, fun u u' hu hu' ha ha' ↦
    funext fun x ↦ huq u u' hu hu' ha ha' x (Finset.mem_univ x)⟩

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_unique_isDomainRelativeAxial_curved_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_unique_isDomainRelativeAxial_curved_witness
