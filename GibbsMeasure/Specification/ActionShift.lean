/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Prereqs.ActionShift
public import GibbsMeasure.Specification.Ergodicity

/-!
# The shift group of an action on the sites

For an additive group `G` acting on the sites `S`, the shifts `θ_j = actionShift E j`
(`GibbsMeasure.Prereqs.ActionShift`) form the subgroup `actionShiftGroup G S E` of Georgii's group
`T` (5.1), the range of the homomorphism `j ↦ θ_j` (`actionShiftHom`); its invariant σ-field is the
carrier's `invariantEvents` (Georgii (14.2)), described by
`measurableSet_invariantEvents_actionShiftGroup_iff`. The carrier's shift group is the instance
`G = Sᵃᵒᵖ`, the right translations (`shiftGroup_eq_actionShiftGroup_op`), and, for commutative `S`,
the instance `G = S` (`shiftGroup_eq_actionShiftGroup`).
-/

@[expose] public section

namespace MeasureTheory.GibbsMeasure

variable {G S E : Type*} [MeasurableSpace E] [AddGroup G] [AddAction G S]

variable (G S E) in
/-- The homomorphism `j ↦ θ_j` from (the multiplicative copy of) `G` into Georgii's group `T`. -/
def actionShiftHom : Multiplicative G →* Transformation S E where
  toFun j := actionShift E j.toAdd
  map_one' :=
    Transformation.ext (Equiv.ext fun i ↦ zero_vadd G i) (funext fun _ ↦ MeasurableEquiv.ext rfl)
  map_mul' j k := actionShift_add j.toAdd k.toAdd

variable (G S E) in
/-- **The shift group of an action** (Georgii (5.2)(1), the sites acted on by `G`): the subgroup
of the shifts `θ_j`, `j ∈ G`, of Georgii's group `T`. -/
def actionShiftGroup : Subgroup (Transformation S E) :=
  (actionShiftHom G S E).range

@[simp] lemma mem_actionShiftGroup {τ : Transformation S E} :
    τ ∈ actionShiftGroup G S E ↔ ∃ j : G, actionShift E j = τ :=
  ⟨fun ⟨j, h⟩ ↦ ⟨j.toAdd, h⟩, fun ⟨j, h⟩ ↦ ⟨Multiplicative.ofAdd j, h⟩⟩

lemma actionShift_mem_actionShiftGroup (j : G) : actionShift E j ∈ actionShiftGroup G S E :=
  mem_actionShiftGroup.2 ⟨j, rfl⟩

/-- **Georgii (14.2) for the shifts of an action**: an event is invariant iff it is a measurable
set fixed by every shift `θ_j`. -/
lemma measurableSet_invariantEvents_actionShiftGroup_iff {A : Set (S → E)} :
    MeasurableSet[invariantEvents (actionShiftGroup G S E)] A ↔
      MeasurableSet A ∧ ∀ j : G, (actionShift E j).toFun ⁻¹' A = A := by
  refine ⟨fun h ↦ ⟨h.1, fun j ↦ h.2 ⟨_, actionShift_mem_actionShiftGroup j⟩⟩,
    fun h ↦ ⟨h.1, ?_⟩⟩
  rintro ⟨τ, hτ⟩
  obtain ⟨j, rfl⟩ := mem_actionShiftGroup.1 hτ
  exact h.2 j

/-- **One shift group.** The carrier's shift group is the shift group of the right translation
action, `G = Sᵃᵒᵖ`. -/
lemma shiftGroup_eq_actionShiftGroup_op {S : Type*} [AddGroup S] :
    shiftGroup S E = actionShiftGroup Sᵃᵒᵖ S E := by
  ext τ
  rw [mem_shiftGroup, mem_actionShiftGroup]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨AddOpposite.op j, (shift_eq_actionShift_op j).symm.trans h⟩,
    fun ⟨j, h⟩ ↦ ⟨j.unop, (shift_eq_actionShift_op j.unop).trans h⟩⟩

/-- On a commutative group of sites the carrier's shift group is the shift group of the
translation action of the sites on themselves. -/
lemma shiftGroup_eq_actionShiftGroup {S : Type*} [AddCommGroup S] :
    shiftGroup S E = actionShiftGroup S S E := by
  ext τ
  rw [mem_shiftGroup, mem_actionShiftGroup]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j, (shift_eq_actionShift j).symm.trans h⟩,
    fun ⟨j, h⟩ ↦ ⟨j, (shift_eq_actionShift j).trans h⟩⟩

end MeasureTheory.GibbsMeasure
