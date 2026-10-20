/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic

/-!
# Faces and the support of the cubical coboundary

`CubicalCell.face` removes one direction, at either endpoint of its unit interval.
The coboundary is the signed sum over these faces. Consequently a nonzero incidence
coefficient comes from a face, even when the lattice of sites is infinite.
-/

@[expose] public section

namespace CubicalCell

variable {X ι : Type*} [Add X] [DecidableEq ι] {k : ℕ}

/-- The lower (`false`) or upper (`true`) face perpendicular to `j`. -/
def face (e : ι → X) (c : CubicalCell X ι (k + 1))
    (j : (c.dirs : Finset ι)) (upper : Bool) : CubicalCell X ι k :=
  ⟨if upper then c.site + e j else c.site,
    Set.powersetCard.ofCard (s := (c.dirs : Finset ι).erase j) (by
      rw [Finset.card_erase_of_mem j.2, Set.powersetCard.card_eq, Nat.add_sub_cancel])⟩

@[simp]
theorem face_site (e : ι → X) (c : CubicalCell X ι (k + 1))
    (j : (c.dirs : Finset ι)) (upper : Bool) :
    (c.face e j upper).site = if upper then c.site + e j else c.site :=
  rfl

@[simp]
theorem face_dirs (e : ι → X) (c : CubicalCell X ι (k + 1))
    (j : (c.dirs : Finset ι)) (upper : Bool) :
    ((c.face e j upper).dirs : Finset ι) = (c.dirs : Finset ι).erase j :=
  rfl

end CubicalCell

namespace CubicalCochain

open Finset

variable {X ι R : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [CommRing R]
  {e : ι → X} {k : ℕ}

/-- The signed boundary formula, evaluated on the actual faces of a cell. -/
theorem coboundary_eq_sum_faces (u : CubicalCell X ι k → R)
    (c : CubicalCell X ι (k + 1)) :
    coboundary e k u c = ∑ j : (c.dirs : Finset ι),
      (-1 : R) ^ #{i ∈ (c.dirs : Finset ι) | i < (j : ι)} *
        (u (c.face e j true) - u (c.face e j false)) := by
  rw [coboundary_apply, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro j hj
  have hcard : #((c.dirs : Finset ι).erase j) = k := by
    rw [card_erase_of_mem j.2, Set.powersetCard.card_eq, Nat.add_sub_cancel]
  simp [extend_apply_of_card_eq _ _ hcard, CubicalCell.face]

/-- Vanishing on the faces implies vanishing of the coboundary at their parent cell. -/
theorem coboundary_eq_zero_of_forall_face_eq_zero {u : CubicalCell X ι k → R}
    {c : CubicalCell X ι (k + 1)} (h : ∀ j b, u (c.face e j b) = 0) :
    coboundary e k u c = 0 := by
  rw [coboundary_eq_sum_faces]
  simp [h]

/-- A nonzero incidence coefficient is supported on a face; sites need not be finite. -/
theorem exists_face_of_coboundary_single_ne_zero [DecidableEq X]
    {c : CubicalCell X ι (k + 1)} {v : CubicalCell X ι k}
    (h : coboundary e k (Pi.single v 1 : CubicalCell X ι k → R) c ≠ 0) :
    ∃ j b, c.face e j b = v := by
  contrapose! h
  apply coboundary_eq_zero_of_forall_face_eq_zero (u := (Pi.single v 1 : _ → R))
  intro j b
  simp [(h j b).symm]

end CubicalCochain
