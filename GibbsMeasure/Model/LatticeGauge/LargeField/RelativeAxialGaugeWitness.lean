/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RelativeAxialGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.FrozenExterior
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Model.LatticeGauge.RegularGlue
public import GibbsMeasure.Model.LatticeGauge.BackgroundField

/-!
# A curved joint witness of the relative averaged axial gauge

`LargeField.exists_isDomainRelativeAxial_curved_witness`: at every tolerance `r`, on the torus
`(ℤ/3)²` of depth `1` with the whole torus as domain, the premises of
`LargeField.exists_isDomainRelativeAxial` hold together at a curved `SU(2)` background `U₀` and the
flat field `U = 1`, and its conclusion is drawn there.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **A curved joint witness of `exists_isDomainRelativeAxial`.** Exercises: (i) premise
satisfiability: at the `δ` the theorem gives for `r`, the two diameter premises hold together on
`(ℤ/3)²`, depth `1`, all domains the torus, for a background `U₀` with every plaquette within
`δ / 72` of `1` (diameter at most `36 δ / 72` by `norm_pathHolonomy_sub_le_of_mem_contourFamily`)
and the flat `U = 1`; the smallness premise is regime-dependent and is met by choosing `U₀` after
`δ`. (iii) `U₀` is curved: its plaquette at the origin is not `1`, in the same statement. Not
claimed: that the gauge `u` is nontrivial. -/
theorem exists_isDomainRelativeAxial_curved_witness {r : ℝ} (hr : 0 < r) :
    ∃ U₀ U : LevelField (Fin 2) (Fin 2) 3 1 1,
      plaquetteHolonomy (Pi.single · 1) U₀ ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      ∃ u : (Fin 2 → ZMod (towerSize 3 1 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
        (∀ i ≤ 1, ∀ z ∈ levelSites 3 1 1 (fun _ ↦ Finset.univ) i,
          u (towerLift 3 1 1 i z) = 1) ∧
        mixedData (fun _ ↦ Finset.univ)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          mixedData (fun _ ↦ Finset.univ) U ∧
        IsDomainRelativeAxial r (fun _ ↦ Finset.univ) U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) := by
  obtain ⟨δ, hδ, H⟩ := exists_isDomainRelativeAxial (Fin 2) (ι := Fin 2) (L := 3) r hr
  obtain ⟨U₀, hp, hne⟩ :=
    Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin 2) (M := towerSize 3 1 1) (by decide) (μ₀ := (0 : Fin 2)) (ν₀ := 1) (by decide)
    (L := 1) (k := 0) (le_refl 1) (fun _ ↦ ∅) (κ₀ := δ / 72) (by positivity)
  refine ⟨U₀, 1, hne, ?_⟩
  have h36 : (((Fintype.card (Fin 2) * 3 : ℕ) : ℝ)) ^ 2 * (δ / 72) < δ := by
    have h : (((Fintype.card (Fin 2) * 3 : ℕ) : ℝ)) ^ 2 = 36 := by norm_num
    rw [h]
    linarith
  have hd₀ : ∀ m < 1, ∀ x : Fin 2 → ZMod (3 * towerSize 3 1 m),
      torusBlockIndex 3 (towerSize 3 1 m) x ∈
        domainCoarseSites (fun _ ↦ (Finset.univ : Finset (Fin 2 → ZMod (towerSize 3 1 1)))) m →
      ∀ Γ₁ ∈ contourFamily (torusBlockOffset 3 (towerSize 3 1 m) x),
      ∀ Γ₂ ∈ contourFamily (torusBlockOffset 3 (towerSize 3 1 m) x),
        ‖((pathHolonomy (Pi.single · 1) (finestAverage 3 1 (m + 1) U₀)
            (torusBlockCenter 3 (towerSize 3 1 m) (torusBlockIndex 3 (towerSize 3 1 m) x)) Γ₁ :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) -
        ((pathHolonomy (Pi.single · 1) (finestAverage 3 1 (m + 1) U₀)
            (torusBlockCenter 3 (towerSize 3 1 m) (torusBlockIndex 3 (towerSize 3 1 m) x)) Γ₂ :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖ < δ := by
    intro m hm x _ Γ₁ h₁ Γ₂ h₂
    obtain rfl : m = 0 := by omega
    have hU (p : LatticePlaquette (Fin 2 → ZMod (towerSize 3 1 1)) (Fin 2)) :
        ‖((plaquetteHolonomy (Pi.single · 1) (Matrix.specialUnitaryGroup.toUnitary ∘ U₀) p :
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ δ / 72 := by
      rw [← map_plaquetteHolonomy]
      exact (hp p).trans (div_le_self (by positivity)
        (one_le_pow₀ (Multiscale.one_le_layerScale (le_refl 1) _)))
    have hs := norm_pathHolonomy_sub_le_of_mem_contourFamily hU (by positivity)
      (torusBlockOffset_mem_blockOffsets x) h₁ h₂
      (torusBlockCenter 3 (towerSize 3 1 0) (torusBlockIndex 3 (towerSize 3 1 0) x))
    have e₁ := map_pathHolonomy (e := (Pi.single · 1)) U₀
      Matrix.specialUnitaryGroup.toUnitary
      (torusBlockCenter 3 (towerSize 3 1 0) (torusBlockIndex 3 (towerSize 3 1 0) x)) Γ₁
    have e₂ := map_pathHolonomy (e := (Pi.single · 1)) U₀
      Matrix.specialUnitaryGroup.toUnitary
      (torusBlockCenter 3 (towerSize 3 1 0) (torusBlockIndex 3 (towerSize 3 1 0) x)) Γ₂
    simp only [finestAverage_self]
    exact ((congrArg₂ (fun a b : unitary (Matrix (Fin 2) (Fin 2) ℂ) ↦
      ‖(a : Matrix (Fin 2) (Fin 2) ℂ) - b‖) e₁ e₂).trans_le hs).trans_lt h36
  have hd₁ : ∀ m < 1, ∀ x : Fin 2 → ZMod (3 * towerSize 3 1 m),
      torusBlockIndex 3 (towerSize 3 1 m) x ∈
        domainCoarseSites (fun _ ↦ (Finset.univ : Finset (Fin 2 → ZMod (towerSize 3 1 1)))) m →
      ∀ Γ₁ ∈ contourFamily (torusBlockOffset 3 (towerSize 3 1 m) x),
      ∀ Γ₂ ∈ contourFamily (torusBlockOffset 3 (towerSize 3 1 m) x),
        ‖((pathHolonomy (Pi.single · 1)
            (finestAverage 3 1 (m + 1) (1 : LevelField (Fin 2) (Fin 2) 3 1 1))
            (torusBlockCenter 3 (towerSize 3 1 m) (torusBlockIndex 3 (towerSize 3 1 m) x)) Γ₁ :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) -
        ((pathHolonomy (Pi.single · 1)
            (finestAverage 3 1 (m + 1) (1 : LevelField (Fin 2) (Fin 2) 3 1 1))
            (torusBlockCenter 3 (towerSize 3 1 m) (torusBlockIndex 3 (towerSize 3 1 m) x)) Γ₂ :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖ < δ := by
    intro m hm x _ Γ₁ _ Γ₂ _
    obtain rfl : m = 0 := by omega
    have e (Γ : List (Fin 2 × Bool)) : pathHolonomy (Pi.single · 1)
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 3 1 1)) (Fin 2) →
          Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (torusBlockCenter 3 (towerSize 3 1 0) (torusBlockIndex 3 (towerSize 3 1 0) x)) Γ = 1 :=
      pathHolonomy_one _ _ _
    simp only [finestAverage_one]
    exact (congrArg₂ (fun a b : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      ‖(a : Matrix (Fin 2) (Fin 2) ℂ) - b‖) (e Γ₁) (e Γ₂)).trans_lt (by simpa using hδ)
  obtain ⟨u, h1, h2, h3⟩ := H 1 1 1 0 (fun _ ↦ Finset.univ) (isDomainSequence_univ 1 1 0) U₀ 1
    hd₀ hd₁
  exact ⟨u, h1, h2, h3⟩

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_isDomainRelativeAxial_curved_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isDomainRelativeAxial_curved_witness
