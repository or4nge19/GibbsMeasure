/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer

/-!
# The resolvent identity for constrained minimisers

Let `H = G Qᴴ (Q G Qᴴ)⁻¹` be the constrained minimiser of `G = T⁻¹` (`Matrix.constrainedMinimizer`)
and `H'` that of `G' = (T + E)⁻¹`, for one constraint `Q`. Then
`𝔊 = (1 - H Q) G = G - G Qᴴ (Q G Qᴴ)⁻¹ Q G` (the Green operator of the constrained problem,
`Matrix.one_sub_constrainedMinimizer_mul_mul`) gives

  `H' - H = -(𝔊 E H')`, equivalently `(1 + 𝔊 E) H' = H`,

the second resolvent identity transported to the constrained minimisers: a perturbation `E` of
the quadratic form changes the minimiser through the constrained Green operator of the
unperturbed form only.

* `Matrix.constrainedMinimizer_sub_constrainedMinimizer_of_mul_eq_one`: the identity for right
  inverses `T G = 1`, `(T + E) G' = 1`;
* `Matrix.one_add_mul_constrainedMinimizer_of_mul_eq_one`: the fixed-point form
  `(1 + 𝔊 E) H' = H`;
* `Matrix.constrainedMinimizer_inv_add_sub_constrainedMinimizer_inv`: the identity at the
  nonsingular inverses `G = T⁻¹`, `G' = (T + E)⁻¹`.
* `Matrix.one_sub_constrainedMinimizer_inv_mul_inv_eq_sub`: the resolvent identity of the
  constrained Green operators `K_T = (1 - H_T Q) T⁻¹`: `K_{T'} = K_T - K_T (T' - T) K_{T'}`
  (with `Matrix.inv_mul_one_sub_constrainedMinimizer_mul_mul`,
  `T K_T = 1 - Qᴴ (Q T⁻¹ Qᴴ)⁻¹ Q T⁻¹`).

Use: for a propagator written as a Neumann series `G = Σ G₀ (E G₀)ⁿ` around a principal
operator `G₀`, these identities make the minimiser `H = G Qᴴ (Q G Qᴴ)⁻¹` equal to
`(1 + 𝔊₀ E)⁻¹ H₀`, a Neumann series in `𝔊₀ E` once a norm of `𝔊₀ E` is below `1`. The constraint
`Q` is the same on both sides; a change of `Q` with the background is not covered.

These matrix identities are kept beside the positive constrained Green operator
(`Submodule.constrainedGreen_add_apply_add`) because they assume no positivity: they hold for
complex, non-Hermitian forms (complex backgrounds), where the `Submodule` route does not apply.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing K]
  [StarRing K]

/-- **The resolvent identity for constrained minimisers**: if `T G = 1`, `(T + E) G' = 1` and both
Schur complements `Q G Qᴴ`, `Q G' Qᴴ` are invertible, the constrained minimisers
`H = G Qᴴ (Q G Qᴴ)⁻¹`, `H' = G' Qᴴ (Q G' Qᴴ)⁻¹` satisfy `H' - H = -((1 - H Q) G E H')`.
Witness of the hypotheses with `E ≠ 0`: the `example` below (one site, `T = E = 1`). -/
theorem constrainedMinimizer_sub_constrainedMinimizer_of_mul_eq_one {T E G G' : Matrix ι ι K}
    {Q : Matrix κ ι K} (hG : T * G = 1) (hG' : (T + E) * G' = 1)
    (hS : IsUnit (Q * G * Qᴴ).det) (hS' : IsUnit (Q * G' * Qᴴ).det) :
    constrainedMinimizer G' Q - constrainedMinimizer G Q =
      -((1 - constrainedMinimizer G Q * Q) * G * E * constrainedMinimizer G' Q) := by
  have h1 : G * T = 1 := mul_eq_one_comm.1 hG
  have h2 : Q * constrainedMinimizer G' Q = 1 := mul_constrainedMinimizer hS'
  have h3 : constrainedMinimizer G Q * (Q * G * Qᴴ) = G * Qᴴ := by
    rw [constrainedMinimizer, nonsing_inv_mul_cancel_right _ _ hS]
  have e2 : G * (T + E) * constrainedMinimizer G' Q = G * Qᴴ * (Q * G' * Qᴴ)⁻¹ := by
    simp only [constrainedMinimizer, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T + E) G', hG', Matrix.one_mul]
  have e3 : G * T * constrainedMinimizer G' Q = constrainedMinimizer G' Q := by
    rw [h1, Matrix.one_mul]
  have h4 : G * E * constrainedMinimizer G' Q =
      G * Qᴴ * (Q * G' * Qᴴ)⁻¹ - constrainedMinimizer G' Q := by
    calc G * E * constrainedMinimizer G' Q =
          G * (T + E) * constrainedMinimizer G' Q - G * T * constrainedMinimizer G' Q := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub, add_sub_cancel_left]
      _ = G * Qᴴ * (Q * G' * Qᴴ)⁻¹ - constrainedMinimizer G' Q := by rw [e2, e3]
  have h5 : constrainedMinimizer G Q * Q * (G * E * constrainedMinimizer G' Q) =
      G * Qᴴ * (Q * G' * Qᴴ)⁻¹ - constrainedMinimizer G Q := by
    rw [h4, Matrix.mul_sub]
    congr 1
    · calc constrainedMinimizer G Q * Q * (G * Qᴴ * (Q * G' * Qᴴ)⁻¹) =
            constrainedMinimizer G Q * (Q * G * Qᴴ) * (Q * G' * Qᴴ)⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = G * Qᴴ * (Q * G' * Qᴴ)⁻¹ := by rw [h3]
    · rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have hmain : (1 - constrainedMinimizer G Q * Q) * G * E * constrainedMinimizer G' Q =
      G * E * constrainedMinimizer G' Q -
        constrainedMinimizer G Q * Q * (G * E * constrainedMinimizer G' Q) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [hmain, h5, h4]
  abel

/-- **The fixed-point form of the resolvent identity**: `(1 + 𝔊 E) H' = H`, `𝔊 = (1 - H Q) G`
the constrained Green operator of `T` (under the hypotheses of
`constrainedMinimizer_sub_constrainedMinimizer_of_mul_eq_one`; the same witness). -/
theorem one_add_mul_constrainedMinimizer_of_mul_eq_one {T E G G' : Matrix ι ι K}
    {Q : Matrix κ ι K} (hG : T * G = 1) (hG' : (T + E) * G' = 1)
    (hS : IsUnit (Q * G * Qᴴ).det) (hS' : IsUnit (Q * G' * Qᴴ).det) :
    (1 + (1 - constrainedMinimizer G Q * Q) * G * E) * constrainedMinimizer G' Q =
      constrainedMinimizer G Q := by
  have h := eq_neg_iff_add_eq_zero.1
    (constrainedMinimizer_sub_constrainedMinimizer_of_mul_eq_one hG hG' hS hS')
  rw [Matrix.add_mul, Matrix.one_mul]
  calc constrainedMinimizer G' Q +
        (1 - constrainedMinimizer G Q * Q) * G * E * constrainedMinimizer G' Q =
      (constrainedMinimizer G' Q - constrainedMinimizer G Q +
        (1 - constrainedMinimizer G Q * Q) * G * E * constrainedMinimizer G' Q) +
          constrainedMinimizer G Q := by abel
    _ = constrainedMinimizer G Q := by rw [h, zero_add]

/-- **The resolvent identity for constrained minimisers at the nonsingular inverses**:
`H(T + E) - H(T) = -((1 - H(T) Q) T⁻¹ E H(T + E))`, `H(M) = M⁻¹ Qᴴ (Q M⁻¹ Qᴴ)⁻¹` the constrained
minimiser of `M⁻¹`, when `T`, `T + E` and both Schur complements are invertible (the form of the
carrier's variational operators, e.g. `Multiscale.flatVariationalH`; the same witness). -/
theorem constrainedMinimizer_inv_add_sub_constrainedMinimizer_inv {T E : Matrix ι ι K}
    {Q : Matrix κ ι K} (hT : IsUnit T.det) (hTE : IsUnit (T + E).det)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hS' : IsUnit (Q * (T + E)⁻¹ * Qᴴ).det) :
    constrainedMinimizer (T + E)⁻¹ Q - constrainedMinimizer T⁻¹ Q =
      -((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * E * constrainedMinimizer (T + E)⁻¹ Q) :=
  constrainedMinimizer_sub_constrainedMinimizer_of_mul_eq_one (Matrix.mul_nonsing_inv _ hT)
    (Matrix.mul_nonsing_inv _ hTE) hS hS'

/-- The hypotheses of `constrainedMinimizer_sub_constrainedMinimizer_of_mul_eq_one` hold with a
nonzero perturbation: one site, `T = E = G = Q = 1`, `G' = (1 + 1)⁻¹`. -/
example : ∃ T E G G' Q : Matrix Unit Unit ℝ, E ≠ 0 ∧ T * G = 1 ∧ (T + E) * G' = 1 ∧
    IsUnit (Q * G * Qᴴ).det ∧ IsUnit (Q * G' * Qᴴ).det := by
  have h2 : IsUnit (1 + 1 : Matrix Unit Unit ℝ).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq]
    norm_num
  refine ⟨1, 1, 1, (1 + 1)⁻¹, 1, one_ne_zero, Matrix.mul_one 1, Matrix.mul_nonsing_inv _ h2,
    ?_, ?_⟩
  · rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.det_one]
    exact isUnit_one
  · rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    exact Matrix.isUnit_nonsing_inv_det _ h2

/-- `G⁻¹ ((1 - H Q) G) = 1 - Qᴴ (Q G Qᴴ)⁻¹ Q G` for an invertible `G`, `H` the constrained
minimiser of `G` and `Q`. -/
theorem inv_mul_one_sub_constrainedMinimizer_mul_mul {G : Matrix ι ι K} (Q : Matrix κ ι K)
    (hG : IsUnit G.det) :
    G⁻¹ * ((1 - constrainedMinimizer G Q * Q) * G) = 1 - Qᴴ * (Q * G * Qᴴ)⁻¹ * Q * G := by
  rw [one_sub_constrainedMinimizer_mul_mul, Matrix.mul_sub, nonsing_inv_mul _ hG]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G⁻¹ G, nonsing_inv_mul _ hG, Matrix.one_mul]

/-- **The resolvent identity of constrained Green operators**: for `K_T = (1 - H_T Q) T⁻¹`
(`H_T` the constrained minimiser of `T⁻¹`) and invertible `T`, `T'`, `Q T⁻¹ Qᴴ`, `Q T'⁻¹ Qᴴ`,
`K_{T'} = K_T - K_T (T' - T) K_{T'}`. From the identity of the minimisers
(`constrainedMinimizer_inv_add_sub_constrainedMinimizer_inv` at `E = T' - T`) and the second
resolvent identity `T'⁻¹ = T⁻¹ - T⁻¹ (T' - T) T'⁻¹`. -/
theorem one_sub_constrainedMinimizer_inv_mul_inv_eq_sub {T T' : Matrix ι ι K} (Q : Matrix κ ι K)
    (hT : IsUnit T.det) (hT' : IsUnit T'.det) (hS : IsUnit (Q * T⁻¹ * Qᴴ).det)
    (hS' : IsUnit (Q * T'⁻¹ * Qᴴ).det) :
    (1 - constrainedMinimizer T'⁻¹ Q * Q) * T'⁻¹ =
      (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ -
        (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (T' - T) *
          ((1 - constrainedMinimizer T'⁻¹ Q * Q) * T'⁻¹) := by
  have hTE : T + (T' - T) = T' := add_sub_cancel T T'
  have hH := constrainedMinimizer_inv_add_sub_constrainedMinimizer_inv (E := T' - T) (Q := Q) hT
    (by rw [hTE]; exact hT') hS (by rw [hTE]; exact hS')
  rw [hTE] at hH
  have h1 : T⁻¹ * T = 1 := nonsing_inv_mul _ hT
  have h2 : T' * T'⁻¹ = 1 := mul_nonsing_inv _ hT'
  have hres : T'⁻¹ = T⁻¹ - T⁻¹ * (T' - T) * T'⁻¹ := by
    calc T'⁻¹ = T⁻¹ * T * T'⁻¹ := by rw [h1, Matrix.one_mul]
      _ = T⁻¹ - T⁻¹ * (T' - T) * T'⁻¹ + (T⁻¹ * T' * T'⁻¹ - T⁻¹) := by noncomm_ring
      _ = T⁻¹ - T⁻¹ * (T' - T) * T'⁻¹ := by
          rw [Matrix.mul_assoc T⁻¹ T' T'⁻¹, h2, Matrix.mul_one, sub_self, add_zero]
  have hA : constrainedMinimizer T'⁻¹ Q * Q - constrainedMinimizer T⁻¹ Q * Q =
      -((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (T' - T) *
        (constrainedMinimizer T'⁻¹ Q * Q)) := by
    rw [← Matrix.sub_mul, hH, Matrix.neg_mul]
    simp only [Matrix.mul_assoc]
  set A := constrainedMinimizer T⁻¹ Q * Q
  set A' := constrainedMinimizer T'⁻¹ Q * Q
  set G := T⁻¹
  set G' := T'⁻¹
  set D := T' - T
  have key : (1 - A) * G' = (1 - A) * G - (1 - A) * G * D * G' := by
    conv_lhs => rw [hres]
    noncomm_ring
  calc (1 - A') * G' = (1 - A) * G' - (A' - A) * G' := by noncomm_ring
    _ = (1 - A) * G - (1 - A) * G * D * G' + (1 - A) * G * D * A' * G' := by
        rw [key, hA]
        noncomm_ring
    _ = (1 - A) * G - (1 - A) * G * D * ((1 - A') * G') := by noncomm_ring

/-- info:
'Matrix.constrainedMinimizer_sub_constrainedMinimizer_of_mul_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constrainedMinimizer_sub_constrainedMinimizer_of_mul_eq_one

/-- info:
'Matrix.one_add_mul_constrainedMinimizer_of_mul_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_add_mul_constrainedMinimizer_of_mul_eq_one

/-- info:
'Matrix.constrainedMinimizer_inv_add_sub_constrainedMinimizer_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constrainedMinimizer_inv_add_sub_constrainedMinimizer_inv

/-- info:
'Matrix.inv_mul_one_sub_constrainedMinimizer_mul_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_mul_one_sub_constrainedMinimizer_mul_mul

/-- info:
'Matrix.one_sub_constrainedMinimizer_inv_mul_inv_eq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_sub_constrainedMinimizer_inv_mul_inv_eq_sub

end Matrix
