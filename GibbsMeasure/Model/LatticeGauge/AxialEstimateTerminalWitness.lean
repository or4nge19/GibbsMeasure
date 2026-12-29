/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimateRelativeMean
public import GibbsMeasure.Model.LatticeGauge.LargeField.RelativeAxialGaugeSupport

/-!
# A terminal instance with a nonzero internal-link error

A gauge supported at a noncentral site in the second block changes both the crossing
link and an internal link. It fixes the two coarse centres and the entire first block.
The background is the constant central SU(2) field with value minus the identity.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **A flat field has its plaquettes over every set of blocks within any `δ ≥ 0` of `1`.** -/
theorem isPlaquetteBoundOver_of_plaquetteHolonomy_eq_one {ι A : Type*} [LinearOrder ι]
    [CStarAlgebra A] {L M : ℕ} {S : Set (ι → ZMod M)} {δ : ℝ}
    {U : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    (h : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) (hδ : 0 ≤ δ) :
    IsPlaquetteBoundOver L M S δ U :=
  isPlaquetteBoundOver_of_forall fun q ↦ by
    rw [h q, OneMemClass.coe_one, sub_self, norm_zero]
    exact hδ

/-- Exercises: (iii) all premises of the terminal sliced-to-retained estimate on the
same nonidentity SU(2) fields and distinct blocks, with a nonzero internal-link error.
The curvature tolerance is positive. Its upper bound is the regime-dependent `hn`
condition; the fields themselves are flat. The coarse discrepancy is exactly zero.
No slice condition is required in the terminal block. -/
theorem exists_nontrivial_barycentric_and_internal_terminal
    {δ : ℝ} (hδ : 0 < δ) (hn : 648 * δ < 2) :
    ∃ (W₀ W : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) →
        Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (x : Fin 2 → ZMod (3 * 3)) (μ : Fin 2),
      W₀ ≠ 1 ∧ W ≠ 1 ∧ W ≠ W₀ ∧
      torusBlockIndex 3 3 x ≠ torusBlockIndex 3 3 (x + Pi.single μ 1) ∧
      x ∉ Set.range (torusBlockCenter 3 3) ∧
      (1 / 8 : ℝ) ≤ 1 / 4 ∧ (0 : ℝ) ≤ 2 ∧ 0 ≤ δ ∧
      (x ∉ Set.range (torusBlockCenter 3 3) →
        NormedSpace.IsExpBarycenter (1 / 8 : ℝ)
          (fun Γ : contourFamily (torusBlockOffset 3 3 x) ↦
            ((relativeContourVariable (L := 3) (N := 3) W₀ W x Γ :
              unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) 1) ∧
      (∀ l : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2),
        torusBlockIndex 3 3 l.site = torusBlockIndex 3 3 (x + Pi.single μ 1) →
        torusBlockIndex 3 3 (l.target (Pi.single · 1)) =
          torusBlockIndex 3 3 (x + Pi.single μ 1) →
        ‖(W l : Matrix (Fin 2) (Fin 2) ℂ) - W₀ l‖ ≤ 2) ∧
      (∃ l : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2),
        torusBlockIndex 3 3 l.site = torusBlockIndex 3 3 (x + Pi.single μ 1) ∧
        torusBlockIndex 3 3 (l.target (Pi.single · 1)) =
          torusBlockIndex 3 3 (x + Pi.single μ 1) ∧
        0 < ‖(W l : Matrix (Fin 2) (Fin 2) ℂ) - W₀ l‖) ∧
      IsPlaquetteBoundOver 3 3
        {torusBlockIndex 3 3 x, torusBlockIndex 3 3 x + Pi.single μ 1}
        δ (toUnitaryField (L := 3) (N := 3) W₀) ∧
      IsPlaquetteBoundOver 3 3
        {torusBlockIndex 3 3 x, torusBlockIndex 3 3 x + Pi.single μ 1}
        δ (toUnitaryField (L := 3) (N := 3) W) ∧
      (Fintype.card (Fin 2) : ℝ) *
        (((2 * (Fintype.card (Fin 2) + 1) * 3 : ℕ) : ℝ) ^ 2 * δ) < 2 ∧
      ‖(torusSpecialUnitaryBlockAverageMap 3 3 W ⟨torusBlockIndex 3 3 x, μ⟩ :
          Matrix (Fin 2) (Fin 2) ℂ) -
        torusSpecialUnitaryBlockAverageMap 3 3 W₀ ⟨torusBlockIndex 3 3 x, μ⟩‖ ≤ 0 ∧
      0 < ‖(W ⟨x, μ⟩ : Matrix (Fin 2) (Fin 2) ℂ) - W₀ ⟨x, μ⟩‖ ∧
      ‖(W ⟨x, μ⟩ : Matrix (Fin 2) (Fin 2) ℂ) - W₀ ⟨x, μ⟩‖ ≤
        (3 + Fintype.card (Fin 2) * 3 : ℕ) * (2 : ℝ) +
          256 * (Fintype.card (Fin 2) + 1 : ℝ) ^ 3 * (3 : ℝ) ^ 3 * δ := by
  have hmem : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    exact ⟨by simp, by simp [Matrix.det_neg]⟩
  let g : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨-1, hmem⟩
  have hg : g ≠ 1 := by
    intro he
    have he00 := congrArg (fun a : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      (a : Matrix (Fin 2) (Fin 2) ℂ) 0 0) he
    norm_num [g] at he00
  let x : Fin 2 → ZMod (3 * 3) := ![2, 1]
  let p : Fin 2 → ZMod (3 * 3) := ![3, 1]
  let u := fun y : Fin 2 → ZMod (3 * 3) ↦ if y = p then g else 1
  let W₀ := fun _ : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2) ↦ g
  let W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W₀
  have hcross : W ⟨x, 0⟩ ≠ W₀ ⟨x, 0⟩ := by
    have hx : x ≠ p := by decide
    have ht : x + Pi.single 0 1 = p := by decide
    simpa [W, gaugeTransform_apply, u, W₀, LatticeLink.target, hx, ht] using hg.symm
  have hintpos : W ⟨p, 0⟩ ≠ W₀ ⟨p, 0⟩ := by
    have ht : p + Pi.single 0 1 ≠ p := by decide
    simpa [W, gaugeTransform_apply, u, W₀, LatticeLink.target, ht] using hg
  have hax : x ∉ Set.range (torusBlockCenter 3 3) →
      NormedSpace.IsExpBarycenter (1 / 8 : ℝ)
        (fun Γ : contourFamily (torusBlockOffset 3 3 x) ↦
          ((relativeContourVariable (L := 3) (N := 3) W₀ W x Γ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) 1 := by
    intro _
    have hc : torusBlockCenter 3 3 (torusBlockIndex 3 3 x) ≠ p := by decide
    have hx : x ≠ p := by decide
    exact LargeField.isExpBarycenter_relativeContourVariable_gaugeTransform_of_eq_one
      (L := 3) (N := 3) (by norm_num) W₀ u x
      (by simp only [u, ite_eq_right hx]) (by simp only [u, ite_eq_right hc])
  have hp₀ : IsPlaquetteBoundOver (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 3 3
      ({torusBlockIndex 3 3 x, torusBlockIndex 3 3 x + Pi.single (0 : Fin 2) 1} :
        Set (Fin 2 → ZMod 3)) δ (toUnitaryField (L := 3) (N := 3) W₀) := by
    refine isPlaquetteBoundOver_of_plaquetteHolonomy_eq_one (fun q ↦ ?_) hδ.le
    change Matrix.specialUnitaryGroup.toUnitary g * Matrix.specialUnitaryGroup.toUnitary g *
      (Matrix.specialUnitaryGroup.toUnitary g)⁻¹ * (Matrix.specialUnitaryGroup.toUnitary g)⁻¹ = 1
    group
  have hp := hp₀.gaugeTransform u
  have hM : ‖(torusSpecialUnitaryBlockAverageMap 3 3 W ⟨torusBlockIndex 3 3 x, 0⟩ :
      Matrix (Fin 2) (Fin 2) ℂ) -
      torusSpecialUnitaryBlockAverageMap 3 3 W₀ ⟨torusBlockIndex 3 3 x, 0⟩‖ ≤ 0 := by
    have hc : torusBlockCenter 3 3 (torusBlockIndex 3 3 x) ≠ p := by decide
    have ht : torusBlockCenter 3 3 (torusBlockIndex 3 3 x + Pi.single 0 1) ≠ p := by decide
    dsimp only [W]
    rw [torusSpecialUnitaryBlockAverageMap_gaugeTransform, gaugeTransform_apply]
    simp [Function.comp_apply, LatticeLink.target, u, hc, ht]
  have hsmall : (Fintype.card (Fin 2) : ℝ) *
      (((2 * (Fintype.card (Fin 2) + 1) * 3 : ℕ) : ℝ) ^ 2 * δ) < 2 := by
    norm_num only [Fintype.card_fin, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
    nlinarith only [hn]
  have hint : ∀ l : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2),
      torusBlockIndex 3 3 l.site = torusBlockIndex 3 3 (x + Pi.single 0 1) →
      torusBlockIndex 3 3 (l.target (Pi.single · 1)) =
        torusBlockIndex 3 3 (x + Pi.single 0 1) →
      ‖(W l : Matrix (Fin 2) (Fin 2) ℂ) - W₀ l‖ ≤ 2 :=
    fun l _ _ ↦ LargeField.norm_coe_sub_coe_le_two _ _
  refine ⟨W₀, W, x, 0, ?_, ?_, ?_, by decide, ?_, by norm_num, by norm_num,
    hδ.le, hax, hint, ?_, hp₀, hp, hsmall, hM, ?_, ?_⟩
  · intro he
    exact hg (congrFun he ⟨0, 0⟩)
  · intro he
    have he0 := congrFun he (⟨0, 0⟩ : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2))
    have h₀ : (0 : Fin 2 → ZMod (3 * 3)) ≠ p := by decide
    have h₁ : (Pi.single (0 : Fin 2) 1 : Fin 2 → ZMod (3 * 3)) ≠ p := by decide
    exact hg (by simpa [W, gaugeTransform_apply, u, W₀, LatticeLink.target, h₀, h₁] using he0)
  · intro he
    exact hcross (congrFun he ⟨x, 0⟩)
  · rintro ⟨z, hz⟩
    have ho := congrArg (torusBlockOffset 3 3) hz
    rw [torusBlockOffset_torusBlockCenter] at ho
    have hne : torusBlockOffset 3 3 x ≠ 0 := by decide
    exact hne ho.symm
  · refine ⟨⟨p, 0⟩, by decide, by decide, ?_⟩
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hintpos))
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hcross))
  · simpa only [zero_add, Nat.cast_ofNat] using
      norm_sub_le_of_barycentric_and_internal_of_blocks
      (L := 3) (N := 3)
      (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 2) hδ.le
      x 0 hax hint hp₀ hp hsmall hM

end LatticeGauge

/-- info:
'LatticeGauge.exists_nontrivial_barycentric_and_internal_terminal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_nontrivial_barycentric_and_internal_terminal

/-- info:
'LatticeGauge.isPlaquetteBoundOver_of_plaquetteHolonomy_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isPlaquetteBoundOver_of_plaquetteHolonomy_eq_one
