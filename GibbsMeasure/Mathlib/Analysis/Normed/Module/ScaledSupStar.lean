/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSup
public import Mathlib.Analysis.Complex.Basic

/-!
# The adjoint on a scaled supremum space

On fields with values in a normed space with a conjugate-linear star, the fieldwise adjoint
`a ↦ a⋆` of `ScaledSup S` is real-linear; when it does not increase the norm it is a real
continuous linear isometry, conjugate-linear and involutive (`ScaledSup.exists_starCLM`).
-/

@[expose] public section

namespace ScaledSup

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [StarAddMonoid V] [StarModule ℂ V]

/-- **The fieldwise adjoint as a real continuous linear map** of a scaled supremum space whose
norm it does not increase: an isometric, conjugate-linear involution. -/
theorem exists_starCLM {S : ScaledSupData ℂ ι κ V}
    (hS : ∀ a : ScaledSup S, ‖ofFun S (star (toFun a))‖ ≤ ‖a‖) :
    ∃ σ : ScaledSup S →L[ℝ] ScaledSup S, (∀ a, σ a = ofFun S (star (toFun a))) ∧
      (∀ a, ‖σ a‖ = ‖a‖) ∧ (∀ (c : ℂ) a, σ (c • a) = starRingEnd ℂ c • σ a) ∧
      Function.Involutive σ := by
  let σl : ScaledSup S →ₗ[ℝ] ScaledSup S :=
    { toFun := fun a ↦ ofFun S (star (toFun a))
      map_add' := fun a a' ↦ by
        rw [toFun_add, star_add]
        rfl
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, toFun_smul, star_smul,
          Complex.star_def, Complex.conj_ofReal]
        rfl }
  have hσl : ∀ a, σl a = ofFun S (star (toFun a)) := fun _ ↦ rfl
  have hinv : ∀ a, σl (σl a) = a := fun a ↦ by
    rw [hσl, hσl, toFun_ofFun, star_star, ofFun_toFun]
  have hn : ∀ a, ‖σl a‖ = ‖a‖ := fun a ↦ by
    refine le_antisymm (hS a) ?_
    have h := hS (σl a)
    rwa [← hσl, hinv] at h
  refine ⟨σl.mkContinuous 1 fun a ↦ by rw [one_mul]; exact (hn a).le, fun _ ↦ rfl, hn,
    fun c a ↦ ?_, hinv⟩
  change ofFun S (star (toFun (c • a))) = starRingEnd ℂ c • ofFun S (star (toFun a))
  rw [toFun_smul, star_smul, ← starRingEnd_apply]
  rfl

/-- info:
'ScaledSup.exists_starCLM'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_starCLM

end ScaledSup
