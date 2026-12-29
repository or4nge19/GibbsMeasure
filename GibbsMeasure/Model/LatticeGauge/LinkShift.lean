/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ActionShift
public import GibbsMeasure.Model.LatticeGauge.PlaquetteEnergy

/-!
# The translations of the bonds and their invariant events

An additive group `X` of sites acts on the bonds `LatticeLink X ι` by translating the base site,
`v +ᵥ ⟨x, μ⟩ = ⟨v + x, μ⟩`. On the gauge fields of `ℤᵈ` the shift group of this action
(`MeasureTheory.GibbsMeasure.actionShiftGroup`) is the group of the lattice translations: the
translation `linkShift v` is the shift `θ_{-v}` (`actionShift_neg_toFun_eq_linkShift`), and the
invariant σ-field `𝓘` of the bond translations (the carrier's `invariantEvents`, Georgii (14.2))
consists of the measurable sets fixed by every `linkShift v`
(`measurableSet_invariantEvents_linkShift_iff`).
-/

@[expose] public section

namespace LatticeGauge

open MeasureTheory MeasureTheory.GibbsMeasure

/-- The translations of the base site act on the bonds: `v +ᵥ ⟨x, μ⟩ = ⟨v + x, μ⟩`. -/
instance {X ι : Type*} [AddMonoid X] : AddAction X (LatticeLink X ι) where
  vadd v l := ⟨v + l.site, l.dir⟩
  zero_vadd l := congrArg (LatticeLink.mk · l.dir) (zero_add l.site)
  add_vadd v w l := congrArg (LatticeLink.mk · l.dir) (add_assoc v w l.site)

@[simp] lemma LatticeLink.vadd_site {X ι : Type*} [AddMonoid X] (v : X) (l : LatticeLink X ι) :
    (v +ᵥ l).site = v + l.site := rfl

@[simp] lemma LatticeLink.vadd_dir {X ι : Type*} [AddMonoid X] (v : X) (l : LatticeLink X ι) :
    (v +ᵥ l).dir = l.dir := rfl

variable {d : ℕ} {G : Type*} [MeasurableSpace G]

/-- The translation `linkShift v` of a gauge field on `ℤᵈ` is the shift `θ_{-v}` of the
translation action on the bonds. -/
theorem actionShift_neg_toFun_eq_linkShift (v : Fin d → ℤ) :
    (actionShift G (-v) : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G).toFun =
      linkShift v := by
  funext U l
  change U ⟨-(-v) + l.site, l.dir⟩ = U ⟨l.site + v, l.dir⟩
  rw [neg_neg, add_comm]

/-- **The invariant σ-field of the lattice translations** (Georgii (14.2) for the shift group of
the translations of the bonds of `ℤᵈ`): an event is invariant iff it is measurable and fixed by
every `linkShift v`. -/
theorem measurableSet_invariantEvents_linkShift_iff
    {A : Set (LatticeLink (Fin d → ℤ) (Fin d) → G)} :
    MeasurableSet[invariantEvents
        (actionShiftGroup (Fin d → ℤ) (LatticeLink (Fin d → ℤ) (Fin d)) G)] A ↔
      MeasurableSet A ∧ ∀ v : Fin d → ℤ, linkShift v ⁻¹' A = A := by
  rw [measurableSet_invariantEvents_actionShiftGroup_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h j ↦ ?_⟩
  · rw [← actionShift_neg_toFun_eq_linkShift]
    exact h (-v)
  · rw [← neg_neg j, actionShift_neg_toFun_eq_linkShift]
    exact h (-j)

end LatticeGauge
