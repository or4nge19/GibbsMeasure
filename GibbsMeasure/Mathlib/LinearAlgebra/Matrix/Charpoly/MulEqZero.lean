/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Characteristic polynomials of matrices with vanishing product

If `A * B = 0`, then `(X - A)(X - B) = X (X - (A + B))`, so
`charpoly A * charpoly B = X ^ n * charpoly (A + B)`
(`Matrix.charpoly_mul_charpoly_of_mul_eq_zero`). For the Hodge Laplacian
`d* d + d d*` of a cochain complex (`d d = 0`) this splits the spectrum of the Laplacian into
those of `d* d` and of `d d*`.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

theorem charpoly_mul_charpoly_of_mul_eq_zero {A B : Matrix n n R} (hAB : A * B = 0) :
    A.charpoly * B.charpoly = X ^ Fintype.card n * (A + B).charpoly := by
  have h : charmatrix A * charmatrix B = scalar n (X : R[X]) * charmatrix (A + B) := by
    simp only [charmatrix, RingHom.mapMatrix_apply]
    have hAB' : A.map C * B.map C = 0 := by
      rw [← Matrix.map_mul, hAB, Matrix.map_zero _ (map_zero C)]
    have hcomm : A.map C * scalar n (X : R[X]) = scalar n X * A.map C :=
      (scalar_commute (X : R[X]) (fun _ ↦ Commute.all _ _) _).symm
    rw [sub_mul, mul_sub, mul_sub, hAB', hcomm, Matrix.map_add C (map_add C), mul_sub, mul_add]
    abel
  rw [charpoly, charpoly, ← det_mul, h, det_mul, scalar_apply, det_diagonal, Finset.prod_const,
    Finset.card_univ, charpoly]

end Matrix
