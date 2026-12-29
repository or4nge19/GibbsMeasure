/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Prereqs.Transformation

/-!
# The shifts of an action on the sites

Georgii's shift (5.2)(1) is stated on the sites `ℤᵈ`, and the carrier's `shift` takes an additive
group of sites. The bonds of a lattice gauge field carry no group structure, but `ℤᵈ` acts on them
by translation. For an additive group `G` acting on the sites `S`, `actionShift E j` is the
transformation `θ_j : ω ↦ (ω_{-j +ᵥ i})_i` of Georgii's group `T` (5.1). The carrier's shift is the
instance `G = Sᵃᵒᵖ`, the right translations (`shift_eq_actionShift_op`), and, for commutative `S`,
the instance `G = S` (`shift_eq_actionShift`). The shift group of the action is
`actionShiftGroup` (`GibbsMeasure.Specification.ActionShift`).
-/

@[expose] public section

namespace MeasureTheory.GibbsMeasure

variable {G S E : Type*} [MeasurableSpace E] [AddGroup G] [AddAction G S]

variable (E) in
/-- **Georgii (5.2)(1) for an action on the sites.** The shift `θ_j : ω ↦ (ω_{-j +ᵥ i})_i` of an
additive group `G` acting on the sites. -/
def actionShift (j : G) : Transformation S E where
  sites := AddAction.toPerm j
  spin _ := MeasurableEquiv.refl E

@[simp] lemma actionShift_toFun_apply (j : G) (ω : S → E) (i : S) :
    (actionShift E j).toFun ω i = ω (-j +ᵥ i) := rfl

/-- `θ_{j + k} = θ_j θ_k` in Georgii's group `T`. -/
lemma actionShift_add (j k : G) :
    actionShift E (j + k) = (actionShift E j * actionShift E k : Transformation S E) :=
  Transformation.ext (Equiv.ext fun i ↦ add_vadd j k i) (funext fun _ ↦ MeasurableEquiv.ext rfl)

/-- The carrier's shift `θ_j : ω ↦ (ω_{i - j})_i` is the shift of the right translation action of
`Sᵃᵒᵖ` on an additive group of sites. -/
lemma shift_eq_actionShift_op {S : Type*} [AddGroup S] (j : S) :
    shift E j = (actionShift E (AddOpposite.op j) : Transformation S E) :=
  Transformation.ext (Equiv.ext fun _ ↦ rfl) rfl

/-- On a commutative group of sites the carrier's shift is the shift of the translation action. -/
lemma shift_eq_actionShift {S : Type*} [AddCommGroup S] (j : S) :
    shift E j = (actionShift E j : Transformation S E) :=
  Transformation.ext (Equiv.ext fun i ↦ add_comm i j) rfl

end MeasureTheory.GibbsMeasure
