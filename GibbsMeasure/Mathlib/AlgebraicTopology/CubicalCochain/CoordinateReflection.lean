/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.CoordinateReflection

/-!
# Oriented cochains at coordinate mirrors

The existing cochain pullback at a coordinate mirror reverses the normal links
and fixes the orientation of tangential links. A reversed link is based one
step before the reflected site. The statements hold at every mirror offset.
-/

@[expose] public section

open AffineSignedPerm CubicalCell

namespace CubicalCochain

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]

/-- The coordinate mirror pulls back a link with its orientation sign and base point. -/
theorem pullback_mirrorReflection_single_linkEquiv (μ : ι) (c : ℤ)
    (A : CubicalCell (ι → ℤ) ι 1 → R) (x : ι → ℤ) (i : ι) :
    let g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    pullback (fun x ↦ g • x) (Equiv.refl ι) (fun i ↦ if i = μ then -1 else 1)
        (fun i ↦ Pi.single i 1) 1 A (linkEquiv (x, i)) =
      (if i = μ then -1 else 1 : R) *
        A (linkEquiv (g • x - (if i = μ then Pi.single μ 1 else 0), i)) := by
  intro g
  rw [pullback_apply]
  simp only [linkEquiv_apply, Set.powersetCard.val_ofCard, orientation,
    Finset.prod_singleton, lt_self_iff_false, false_and, ite_false, mul_one,
    Finset.sum_filter, Finset.sum_singleton, Equiv.refl_apply]
  split_ifs <;> simp_all <;> congr 2

end CubicalCochain

namespace AffineSignedPerm

variable {n : ℕ}

/-- A spatial coordinate mirror commutes with adjoining the time coordinate. -/
theorem mirrorReflection_single_smul_cons (μ : Fin n) (c t : ℤ) (y : Fin n → ℤ) :
    mirrorReflection (Pi.single μ.succ 1) (by simp [dotProduct, Pi.single_apply]) c •
        (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) t y) =
      Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) t
        (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c • y) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [mirrorReflection_single_smul_apply, Ne.symm (Fin.succ_ne_zero μ)]
  · simp [mirrorReflection_single_smul_apply]

end AffineSignedPerm
