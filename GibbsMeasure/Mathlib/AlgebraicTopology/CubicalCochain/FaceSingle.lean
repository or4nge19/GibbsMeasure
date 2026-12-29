/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Face

/-!
# The coboundary of the indicator of a lower face

For a cell `c` and a direction `j₀` of `c` with `e j₀ ≠ 0`, the coboundary of the indicator of
the lower face of `c` perpendicular to `j₀` takes at `c` the value `-(-1)^{#{i ∈ c.dirs | i < j₀}}`
(`CubicalCochain.coboundary_single_face_false`): the other faces of `c` span other directions,
and the upper face perpendicular to `j₀` sits at another site. In particular the coboundary of a
cochain is not identically zero as soon as a cell has a direction with `e j₀ ≠ 0`.
-/

@[expose] public section

namespace CubicalCochain

open Finset

variable {X ι R : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι] [Finite ι]
  [CommRing R] {e : ι → X} {k : ℕ}

/-- **The coboundary of the indicator of a lower face, at its cell**: if `e j₀ ≠ 0`, then
`d 1_{c.face j₀ false} (c) = -(-1)^{#{i ∈ c.dirs | i < j₀}}`. -/
theorem coboundary_single_face_false (c : CubicalCell X ι (k + 1))
    (j₀ : (c.dirs : Finset ι)) (hne : e j₀ ≠ 0) :
    coboundary e k (Pi.single (c.face e j₀ false) (1 : R)) c =
      -(-1 : R) ^ #{i ∈ (c.dirs : Finset ι) | i < (j₀ : ι)} := by
  have := Fintype.ofFinite ι
  have hup : c.face e j₀ true ≠ c.face e j₀ false := fun h ↦ hne (by
    have h' := congrArg CubicalCell.site h
    simpa using h')
  have hdirs (j : (c.dirs : Finset ι)) (hj : j ≠ j₀) (b b' : Bool) :
      c.face e j b ≠ c.face e j₀ b' := fun h ↦ by
    have h' := congrArg (fun d : CubicalCell X ι k ↦ (d.dirs : Finset ι)) h
    simp only [CubicalCell.face_dirs] at h'
    have hm : (j₀ : ι) ∈ (c.dirs : Finset ι).erase j :=
      mem_erase.2 ⟨fun hjj ↦ hj (Subtype.ext hjj.symm), j₀.2⟩
    rw [h'] at hm
    exact (mem_erase.1 hm).1 rfl
  rw [coboundary_eq_sum_faces, Fintype.sum_eq_single j₀ fun j hj ↦ by
    rw [Pi.single_eq_of_ne (hdirs j hj true false), Pi.single_eq_of_ne (hdirs j hj false false),
      sub_zero, mul_zero]]
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hup]
  ring

/-- If a cell has a direction `j₀` with `e j₀ ≠ 0`, the coboundary is not identically zero. -/
theorem coboundary_single_face_false_ne_zero (c : CubicalCell X ι (k + 1))
    (j₀ : (c.dirs : Finset ι)) (hne : e j₀ ≠ 0) [Nontrivial R] :
    coboundary e k (Pi.single (c.face e j₀ false) (1 : R)) c ≠ 0 := by
  rw [coboundary_single_face_false c j₀ hne]
  exact neg_ne_zero.2 (isUnit_one.neg.pow _).ne_zero

end CubicalCochain
