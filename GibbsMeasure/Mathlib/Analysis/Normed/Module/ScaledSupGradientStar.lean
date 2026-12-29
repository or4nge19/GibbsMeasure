/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupGradient
public import Mathlib.Analysis.Complex.Basic

/-!
# The dual gradient of a conjugate functional

* `ScaledSup.toFun_dualGradient_eq_star_of_apply_single`
-/

@[expose] public section

open Finset

variable {ι κ κ' η V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [StarAddMonoid V]
  [StarModule ℂ V]

namespace ScaledSup

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] [Fintype η] [FiniteDimensional ℂ V]

/-- Along self-adjoint `e k`, if `g (δ_i e_k) = conj (f (δ_i e_k))`, then `∇g = (∇f)⋆`. -/
theorem toFun_dualGradient_eq_star_of_apply_single (S : ScaledSupData ℂ ι κ V)
    (T : ScaledSupData ℂ ι κ' V) {e : η → V} (he : ∀ k, star (e k) = e k)
    {f g : ScaledSup S →L[ℂ] ℂ}
    (hfg : ∀ i k, g (ofFun S (Pi.single i (e k))) =
      starRingEnd ℂ (f (ofFun S (Pi.single i (e k))))) :
    toFun (dualGradient S T e g) = star (toFun (dualGradient S T e f)) := by
  funext i
  rw [toFun_dualGradient, Pi.star_apply, toFun_dualGradient, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_smul, he, hfg]
  rfl

end ScaledSup

/-- info:
'ScaledSup.toFun_dualGradient_eq_star_of_apply_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScaledSup.toFun_dualGradient_eq_star_of_apply_single
