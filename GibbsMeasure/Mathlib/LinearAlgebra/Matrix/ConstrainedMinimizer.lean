/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Star.Real

/-!
# The minimiser of a quadratic form under a linear constraint

For a matrix `G : Matrix ι ι K` and a constraint matrix `Q : Matrix κ ι K` with `Q G Qᵀ`
invertible, `Matrix.constrainedMinimizer G Q` is the matrix
```
H = G Qᵀ (Q G Qᵀ)⁻¹ : Matrix ι κ K.
```
Two readings of `H`, both used below:

* **Variational.** If `G = M⁻¹` for a positive definite `M`, then `b ↦ H b` is the unique
  minimiser of the quadratic form `x ↦ x ⬝ᵥ M *ᵥ x` on the affine subspace `{x | Q x = b}`, and
  the minimum is `b ⬝ᵥ (Q G Qᵀ)⁻¹ *ᵥ b`: the quadratic form `(Q G Qᵀ)⁻¹` is the *effective form*
  of `M` on the constraint values.
* **Probabilistic.** If `G` is the covariance of a centred random vector `X`, then `H` is the
  regression of `X` on `Q X` (the Kalman gain): `X - H Q X` is uncorrelated with `Q X`.

Both come from the same algebra. `P = H Q` is an idempotent with `Q P = Q` whose complement
`1 - H Q` has range `ker Q`; `P` is the orthogonal projection onto the `M`-orthogonal complement
of `ker Q` in the metric `M = G⁻¹` (`Matrix.transpose_constrainedMinimizer_mul_inv_mul_one_sub`).

## Main definitions

* `Matrix.constrainedMinimizer G Q = G * Qᵀ * (Q * G * Qᵀ)⁻¹`.

## Main statements

Algebra over a commutative ring, assuming `IsUnit (Q * G * Qᵀ).det` and, where stated, `G`
symmetric and invertible:

* `Matrix.mul_constrainedMinimizer`: `Q H = 1`.
* `Matrix.isIdempotentElem_constrainedMinimizer_mul`, `Matrix.mul_one_sub_constrainedMinimizer_mul`,
  `Matrix.one_sub_constrainedMinimizer_mul_mul_constrainedMinimizer`: `H Q` is idempotent,
  `Q (1 - H Q) = 0`, `(1 - H Q) H = 0`.
* `Matrix.transpose_constrainedMinimizer`: `Hᵀ = (Q G Qᵀ)⁻¹ Q G` for `G` symmetric.
* `Matrix.one_sub_constrainedMinimizer_mul_mul`: `(1 - H Q) G = G - G Qᵀ (Q G Qᵀ)⁻¹ Q G`, and
  `Matrix.mul_mul_transpose_one_sub_constrainedMinimizer_mul`: `Q G (1 - H Q)ᵀ = 0`.
* `Matrix.one_sub_constrainedMinimizer_mul_mul_mul_transpose_one_sub`:
  `(1 - H Q) G (1 - H Q)ᵀ = (1 - H Q) G`, the residual covariance.
* `Matrix.constrainedMinimizer_mul_mul_transpose_add`: the covariance decomposition
  `G = H (Q G Qᵀ) Hᵀ + (1 - H Q) G (1 - H Q)ᵀ`.
* `Matrix.transpose_constrainedMinimizer_mul_inv_mul_constrainedMinimizer`: `Hᵀ G⁻¹ H =
  (Q G Qᵀ)⁻¹`; `Matrix.transpose_constrainedMinimizer_mul_inv_mul_one_sub`: `Hᵀ G⁻¹ (1 - H Q) = 0`;
  `Matrix.transpose_mul_inv_mul_add_transpose_mul_inv_mul`: the Pythagorean splitting
  `G⁻¹ = Qᵀ (Q G Qᵀ)⁻¹ Q + (1 - H Q)ᵀ G⁻¹ (1 - H Q)`, and its quadratic-form version
  `Matrix.dotProduct_mulVec_inv_eq_add`.
* `Matrix.eq_constrainedMinimizer_of_mul_eq_one`: `H` is the only `X` with `Q X = 1` and
  `G⁻¹ X = Qᵀ Y` (the Lagrange condition).
* `Matrix.inv_add_smul_mul_transpose_eq`: the push-through identity
  `(M + a QᵀQ)⁻¹ Qᵀ = M⁻¹ Qᵀ (1 + a Q M⁻¹ Qᵀ)⁻¹`;
  `Matrix.inv_mul_inv_add_smul_mul_transpose_eq`: `(Q (M + a QᵀQ)⁻¹ Qᵀ)⁻¹ = (Q M⁻¹ Qᵀ)⁻¹ + a`;
  `Matrix.constrainedMinimizer_inv_add_smul`: adding `a QᵀQ` to the form does not move the
  minimiser (`Matrix.constrainedMinimizer_inv_eq_inv_add_smul_mul` writes it through
  `(M + a QᵀQ)⁻¹`). So a form `M` that is only positive on `ker Q` has the minimiser of any
  invertible `M + a QᵀQ`, and its effective form is `(Q (M + a QᵀQ)⁻¹ Qᵀ)⁻¹ - a`.

Order, over `ℝ`, for `M` positive definite and `Q` with linearly independent rows
(`Function.Injective Q.vecMul`, i.e. `x ↦ Q x` surjective):

* `Matrix.PosDef.mul_mul_transpose_same`: `Q G Qᵀ` is positive definite for `G` positive definite;
  `Matrix.PosDef.isUnit_det_mul_inv_mul_transpose`: so `Q M⁻¹ Qᵀ` is invertible.
* `Matrix.PosDef.dotProduct_mulVec_eq_add`: on `{x | Q x = b}`,
  `x ⬝ᵥ M *ᵥ x = b ⬝ᵥ (Q M⁻¹ Qᵀ)⁻¹ *ᵥ b + (x - H b) ⬝ᵥ M *ᵥ (x - H b)`.
* `Matrix.PosDef.isLeast_dotProduct_mulVec_image`: `b ⬝ᵥ (Q M⁻¹ Qᵀ)⁻¹ *ᵥ b` is the least value of
  `x ⬝ᵥ M *ᵥ x` on `{x | Q x = b}`, attained at `H b`;
  `Matrix.PosDef.dotProduct_mulVec_eq_iff`: only there.
* `Matrix.PosDef.posSemidef_inv_smul_one_sub`: if `M - a QᵀQ` is positive semidefinite with
  `a > 0`, then `Q M⁻¹ Qᵀ ≤ a⁻¹` in the positive semidefinite order.

## Implementation notes

`G` rather than `M` is the primary argument: the algebraic identities and the probabilistic
reading do not need `G` to be invertible, and the Green's function `G` is what is given in the
applications (lattice propagators, covariances). The constraint is surjective exactly when
`Q G Qᵀ` is invertible for one (equivalently every) positive definite `G`.

Mathlib has the Woodbury identity (`Matrix.add_mul_mul_inv_eq_sub`), the Weinstein–Aronszajn
identity (`Matrix.det_one_add_mul_comm`) and the Schur complement lemmas
(`Mathlib.LinearAlgebra.Matrix.SchurComplement`); it has no constrained minimiser, regression
matrix, oblique projection `1 - H Q`, or push-through identity. Searched: Mathlib at the pin
(`constrained`, `Lagrange`, `minimizer`, `push_through`, `pseudoinverse`, `Kalman`), open Mathlib
PRs ("constrained minim", "Schur complement", "Kalman"), the GibbsMeasure carrier, and
balaban-lean `Balaban/Gaussian/{Schur,BlockSpin}.lean` (the soft-constraint block-spin
operators `a - a² Q (A + a QᵀQ)⁻¹ Qᵀ` and their Woodbury form; no hard constraint).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

section CommRing

variable [CommRing K]

/-- The **constrained minimiser** `H = G Qᵀ (Q G Qᵀ)⁻¹`. For `G = M⁻¹` with `M` positive
definite, `b ↦ H b` minimises `x ↦ x ⬝ᵥ M *ᵥ x` on `{x | Q x = b}`
(`Matrix.PosDef.isLeast_dotProduct_mulVec_image`); for a covariance `G`, `H` is the regression
of a random vector on its image under `Q`. -/
noncomputable def constrainedMinimizer (G : Matrix ι ι K) (Q : Matrix κ ι K) : Matrix ι κ K :=
  G * Qᵀ * (Q * G * Qᵀ)⁻¹

variable {G : Matrix ι ι K} {Q : Matrix κ ι K}

/-- `Q H = 1`: the constrained minimiser is a right inverse of the constraint. -/
theorem mul_constrainedMinimizer (hS : IsUnit (Q * G * Qᵀ).det) :
    Q * constrainedMinimizer G Q = 1 := by
  rw [constrainedMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hS]

/-- `Q (H b) = b`. -/
theorem mulVec_constrainedMinimizer_mulVec (hS : IsUnit (Q * G * Qᵀ).det) (b : κ → K) :
    Q *ᵥ (constrainedMinimizer G Q *ᵥ b) = b := by
  rw [mulVec_mulVec, mul_constrainedMinimizer hS, one_mulVec]

/-- `H Q` is idempotent. -/
theorem isIdempotentElem_constrainedMinimizer_mul (hS : IsUnit (Q * G * Qᵀ).det) :
    IsIdempotentElem (constrainedMinimizer G Q * Q) := by
  rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc Q, mul_constrainedMinimizer hS,
    Matrix.one_mul]

variable [DecidableEq ι]

/-- `Q (1 - H Q) = 0`: the complementary projection takes values in `ker Q`. -/
theorem mul_one_sub_constrainedMinimizer_mul (hS : IsUnit (Q * G * Qᵀ).det) :
    Q * (1 - constrainedMinimizer G Q * Q) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_constrainedMinimizer hS,
    Matrix.one_mul, sub_self]

/-- `(1 - H Q) H = 0`. -/
theorem one_sub_constrainedMinimizer_mul_mul_constrainedMinimizer
    (hS : IsUnit (Q * G * Qᵀ).det) :
    (1 - constrainedMinimizer G Q * Q) * constrainedMinimizer G Q = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, mul_constrainedMinimizer hS,
    Matrix.mul_one, sub_self]

/-- `(1 - H Q) G = G - G Qᵀ (Q G Qᵀ)⁻¹ Q G`: the covariance of the residual of the regression
on `Q X`, or the Green's function of the constrained problem. -/
theorem one_sub_constrainedMinimizer_mul_mul :
    (1 - constrainedMinimizer G Q * Q) * G = G - G * Qᵀ * (Q * G * Qᵀ)⁻¹ * Q * G := by
  rw [Matrix.sub_mul, Matrix.one_mul, constrainedMinimizer]

/-- `(1 - H Q) G Qᵀ = 0`. -/
theorem one_sub_constrainedMinimizer_mul_mul_mul_transpose (hS : IsUnit (Q * G * Qᵀ).det) :
    (1 - constrainedMinimizer G Q * Q) * G * Qᵀ = 0 := by
  rw [one_sub_constrainedMinimizer_mul_mul, Matrix.sub_mul, sub_eq_zero,
    Matrix.mul_assoc (G * Qᵀ * (Q * G * Qᵀ)⁻¹) Q G,
    Matrix.mul_assoc (G * Qᵀ * (Q * G * Qᵀ)⁻¹) (Q * G) Qᵀ, nonsing_inv_mul_cancel_right _ _ hS]

omit [DecidableEq ι] in
/-- For `G` symmetric, `Hᵀ = (Q G Qᵀ)⁻¹ Q G`. -/
theorem transpose_constrainedMinimizer (hG : G.IsSymm) :
    (constrainedMinimizer G Q)ᵀ = (Q * G * Qᵀ)⁻¹ * Q * G := by
  have hS : (Q * G * Qᵀ)ᵀ = Q * G * Qᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hG.eq, Matrix.mul_assoc]
  rw [constrainedMinimizer, transpose_mul, transpose_mul, transpose_nonsing_inv, hS,
    transpose_transpose, hG.eq, ← Matrix.mul_assoc]

/-- For `G` symmetric, `Q G (1 - H Q)ᵀ = 0`: `Q X` and the residual `X - H Q X` are
uncorrelated when `X` has covariance `G`. -/
theorem mul_mul_transpose_one_sub_constrainedMinimizer_mul (hG : G.IsSymm)
    (hS : IsUnit (Q * G * Qᵀ).det) :
    Q * G * (1 - constrainedMinimizer G Q * Q)ᵀ = 0 := by
  have h := congrArg transpose (one_sub_constrainedMinimizer_mul_mul_mul_transpose hS)
  rwa [transpose_mul, transpose_mul, transpose_transpose, hG.eq, transpose_zero,
    ← Matrix.mul_assoc] at h

/-- For `G` symmetric, `(1 - H Q) G (1 - H Q)ᵀ = (1 - H Q) G = G - G Qᵀ (Q G Qᵀ)⁻¹ Q G`: the
covariance of the residual `X - H Q X` for `X` of covariance `G`. -/
theorem one_sub_constrainedMinimizer_mul_mul_mul_transpose_one_sub
    (hS : IsUnit (Q * G * Qᵀ).det) :
    (1 - constrainedMinimizer G Q * Q) * G * (1 - constrainedMinimizer G Q * Q)ᵀ =
      (1 - constrainedMinimizer G Q * Q) * G := by
  rw [transpose_sub, transpose_one, transpose_mul, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc _ Qᵀ, one_sub_constrainedMinimizer_mul_mul_mul_transpose hS,
    Matrix.zero_mul, sub_zero]

/-- **The covariance decomposition.** For `G` symmetric,
`G = H (Q G Qᵀ) Hᵀ + (1 - H Q) G (1 - H Q)ᵀ`; the two summands are the covariances of
`H Q X` and of the residual `X - H Q X` for `X` of covariance `G`. -/
theorem constrainedMinimizer_mul_mul_transpose_add (hG : G.IsSymm)
    (hS : IsUnit (Q * G * Qᵀ).det) :
    constrainedMinimizer G Q * (Q * G * Qᵀ) * (constrainedMinimizer G Q)ᵀ +
      (1 - constrainedMinimizer G Q * Q) * G * (1 - constrainedMinimizer G Q * Q)ᵀ = G := by
  have h2 : constrainedMinimizer G Q * (Q * G * Qᵀ) * (constrainedMinimizer G Q)ᵀ =
      G * Qᵀ * (Q * G * Qᵀ)⁻¹ * Q * G := by
    rw [transpose_constrainedMinimizer hG, constrainedMinimizer,
      nonsing_inv_mul_cancel_right _ _ hS]
    simp only [Matrix.mul_assoc]
  rw [one_sub_constrainedMinimizer_mul_mul_mul_transpose_one_sub hS, h2,
    one_sub_constrainedMinimizer_mul_mul]
  abel

/-- `Hᵀ G⁻¹ H = (Q G Qᵀ)⁻¹`: the value of the form `G⁻¹` at the minimiser is the effective form
`(Q G Qᵀ)⁻¹`. -/
theorem transpose_constrainedMinimizer_mul_inv_mul_constrainedMinimizer (hG : G.IsSymm)
    (hGu : IsUnit G.det) (hS : IsUnit (Q * G * Qᵀ).det) :
    (constrainedMinimizer G Q)ᵀ * G⁻¹ * constrainedMinimizer G Q = (Q * G * Qᵀ)⁻¹ := by
  rw [transpose_constrainedMinimizer hG, mul_nonsing_inv_cancel_right _ _ hGu, Matrix.mul_assoc,
    mul_constrainedMinimizer hS, Matrix.mul_one]

/-- `Hᵀ G⁻¹ (1 - H Q) = 0`: the range of `H` is `G⁻¹`-orthogonal to `ker Q`, so `H Q` is the
`G⁻¹`-orthogonal projection along `ker Q`. -/
theorem transpose_constrainedMinimizer_mul_inv_mul_one_sub (hG : G.IsSymm)
    (hGu : IsUnit G.det) (hS : IsUnit (Q * G * Qᵀ).det) :
    (constrainedMinimizer G Q)ᵀ * G⁻¹ * (1 - constrainedMinimizer G Q * Q) = 0 := by
  rw [transpose_constrainedMinimizer hG, mul_nonsing_inv_cancel_right _ _ hGu, Matrix.mul_assoc,
    mul_one_sub_constrainedMinimizer_mul hS, Matrix.mul_zero]

/-- `(H Q)ᵀ G⁻¹ = G⁻¹ (H Q)`: `H Q` is self-adjoint for the inner product `G⁻¹`. -/
theorem transpose_constrainedMinimizer_mul_mul_inv (hG : G.IsSymm) (hGu : IsUnit G.det) :
    (constrainedMinimizer G Q * Q)ᵀ * G⁻¹ = G⁻¹ * (constrainedMinimizer G Q * Q) := by
  rw [transpose_mul, Matrix.mul_assoc, transpose_constrainedMinimizer hG,
    mul_nonsing_inv_cancel_right _ _ hGu, constrainedMinimizer,
    Matrix.mul_assoc (G * Qᵀ), Matrix.mul_assoc G, nonsing_inv_mul_cancel_left _ _ hGu,
    Matrix.mul_assoc]

/-- **The Pythagorean splitting of the form `G⁻¹`.**
`G⁻¹ = Qᵀ (Q G Qᵀ)⁻¹ Q + (1 - H Q)ᵀ G⁻¹ (1 - H Q)`. -/
theorem transpose_mul_inv_mul_add_transpose_mul_inv_mul (hG : G.IsSymm) (hGu : IsUnit G.det)
    (hS : IsUnit (Q * G * Qᵀ).det) :
    Qᵀ * (Q * G * Qᵀ)⁻¹ * Q +
      (1 - constrainedMinimizer G Q * Q)ᵀ * G⁻¹ * (1 - constrainedMinimizer G Q * Q) = G⁻¹ := by
  set H := constrainedMinimizer G Q
  set P := H * Q
  have hP : Pᵀ * G⁻¹ * P = Qᵀ * (Q * G * Qᵀ)⁻¹ * Q := by
    rw [transpose_mul, show Qᵀ * Hᵀ * G⁻¹ * (H * Q) = Qᵀ * (Hᵀ * G⁻¹ * H) * Q by
      simp only [Matrix.mul_assoc], transpose_constrainedMinimizer_mul_inv_mul_constrainedMinimizer
      hG hGu hS]
  have hX : Pᵀ * G⁻¹ * (1 - P) = 0 := by
    rw [transpose_mul, show Qᵀ * Hᵀ * G⁻¹ * (1 - P) = Qᵀ * (Hᵀ * G⁻¹ * (1 - H * Q)) by
      simp only [P, Matrix.mul_assoc], transpose_constrainedMinimizer_mul_inv_mul_one_sub hG hGu
      hS, Matrix.mul_zero]
  have hX' : (1 - P)ᵀ * G⁻¹ * P = 0 := by
    have h := congrArg transpose hX
    rwa [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, hG.eq,
      transpose_zero, ← Matrix.mul_assoc] at h
  calc Qᵀ * (Q * G * Qᵀ)⁻¹ * Q + (1 - P)ᵀ * G⁻¹ * (1 - P)
      = Pᵀ * G⁻¹ * P + Pᵀ * G⁻¹ * (1 - P) + (1 - P)ᵀ * G⁻¹ * P + (1 - P)ᵀ * G⁻¹ * (1 - P) := by
        rw [hP, hX, hX', add_zero, add_zero]
    _ = (P + (1 - P))ᵀ * G⁻¹ * (P + (1 - P)) := by
        rw [transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        abel
    _ = G⁻¹ := by rw [add_sub_cancel, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- **The Pythagorean splitting of the quadratic form `G⁻¹`.** For every `x`,
`x ⬝ᵥ G⁻¹ x = (Q x) ⬝ᵥ (Q G Qᵀ)⁻¹ (Q x) + (x - H Q x) ⬝ᵥ G⁻¹ (x - H Q x)`. On the constraint set
`Q x = b` the first summand is the constant `b ⬝ᵥ (Q G Qᵀ)⁻¹ b`. -/
theorem dotProduct_mulVec_inv_eq_add (hG : G.IsSymm) (hGu : IsUnit G.det)
    (hS : IsUnit (Q * G * Qᵀ).det) (x : ι → K) :
    x ⬝ᵥ G⁻¹ *ᵥ x = (Q *ᵥ x) ⬝ᵥ (Q * G * Qᵀ)⁻¹ *ᵥ (Q *ᵥ x) +
      (x - constrainedMinimizer G Q *ᵥ (Q *ᵥ x)) ⬝ᵥ
        G⁻¹ *ᵥ (x - constrainedMinimizer G Q *ᵥ (Q *ᵥ x)) := by
  have hres : x - constrainedMinimizer G Q *ᵥ (Q *ᵥ x) =
      (1 - constrainedMinimizer G Q * Q) *ᵥ x := by
    rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have hκ (A : Matrix κ ι K) (B : Matrix κ κ K) (y : ι → K) :
      (A *ᵥ y) ⬝ᵥ B *ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ * B * A) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose]
  have hι (A : Matrix ι ι K) (B : Matrix ι ι K) (y : ι → K) :
      (A *ᵥ y) ⬝ᵥ B *ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ * B * A) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose]
  rw [hres, hκ, hι, ← dotProduct_add, ← add_mulVec,
    transpose_mul_inv_mul_add_transpose_mul_inv_mul hG hGu hS]

/-- **Uniqueness of the constrained minimiser** (the Lagrange condition). If `Q X = 1` and
`G⁻¹ X = Qᵀ Y` for some multiplier `Y`, then `X = H`. -/
theorem eq_constrainedMinimizer_of_mul_eq_one (hGu : IsUnit G.det)
    {X : Matrix ι κ K} {Y : Matrix κ κ K} (hQX : Q * X = 1) (hX : G⁻¹ * X = Qᵀ * Y) :
    X = constrainedMinimizer G Q := by
  have hX' : X = G * Qᵀ * Y := by
    rw [Matrix.mul_assoc, ← hX, mul_nonsing_inv_cancel_left _ _ hGu]
  rw [hX', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at hQX
  rw [hX', constrainedMinimizer, inv_eq_right_inv hQX]

/-- **The push-through identity** `(M + a QᵀQ)⁻¹ Qᵀ = M⁻¹ Qᵀ (1 + a Q M⁻¹ Qᵀ)⁻¹`. Applying `Q`
gives `Q (M + a QᵀQ)⁻¹ Qᵀ = Q M⁻¹ Qᵀ (1 + a Q M⁻¹ Qᵀ)⁻¹`, i.e. `a⁻¹ (φ - 1) φ⁻¹` with
`φ = 1 + a Q M⁻¹ Qᵀ`. -/
theorem inv_add_smul_mul_transpose_eq {M : Matrix ι ι K} (a : K) (hM : IsUnit M.det)
    (hM' : IsUnit (M + a • (Qᵀ * Q)).det) (hφ : IsUnit (1 + a • (Q * M⁻¹ * Qᵀ)).det) :
    (M + a • (Qᵀ * Q))⁻¹ * Qᵀ = M⁻¹ * Qᵀ * (1 + a • (Q * M⁻¹ * Qᵀ))⁻¹ := by
  have h : (M + a • (Qᵀ * Q)) * (M⁻¹ * Qᵀ) = Qᵀ * (1 + a • (Q * M⁻¹ * Qᵀ)) := by
    rw [Matrix.add_mul, mul_nonsing_inv_cancel_left _ _ hM, Matrix.mul_add, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  calc (M + a • (Qᵀ * Q))⁻¹ * Qᵀ
      = (M + a • (Qᵀ * Q))⁻¹ * (Qᵀ * (1 + a • (Q * M⁻¹ * Qᵀ))) *
          (1 + a • (Q * M⁻¹ * Qᵀ))⁻¹ := by
        rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hφ]
    _ = M⁻¹ * Qᵀ * (1 + a • (Q * M⁻¹ * Qᵀ))⁻¹ := by
        rw [← h, nonsing_inv_mul_cancel_left _ _ hM']

/-- The minimiser of the form `M + a QᵀQ` is `M⁻¹ Qᵀ (Q M⁻¹ Qᵀ)⁻¹` written through
`(M + a QᵀQ)⁻¹`: `H = (M + a QᵀQ)⁻¹ Qᵀ ((Q M⁻¹ Qᵀ)⁻¹ + a)`. -/
theorem constrainedMinimizer_inv_eq_inv_add_smul_mul {M : Matrix ι ι K} (a : K)
    (hM : IsUnit M.det) (hS : IsUnit (Q * M⁻¹ * Qᵀ).det) (hM' : IsUnit (M + a • (Qᵀ * Q)).det) :
    constrainedMinimizer M⁻¹ Q =
      (M + a • (Qᵀ * Q))⁻¹ * (Qᵀ * ((Q * M⁻¹ * Qᵀ)⁻¹ + a • 1)) := by
  have hMH : M * constrainedMinimizer M⁻¹ Q = Qᵀ * (Q * M⁻¹ * Qᵀ)⁻¹ := by
    rw [constrainedMinimizer]
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ hM]
  have hM'H : (M + a • (Qᵀ * Q)) * constrainedMinimizer M⁻¹ Q =
      Qᵀ * ((Q * M⁻¹ * Qᵀ)⁻¹ + a • 1) := by
    rw [Matrix.add_mul, hMH, Matrix.smul_mul, Matrix.mul_assoc Qᵀ Q,
      mul_constrainedMinimizer hS, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [← hM'H, nonsing_inv_mul_cancel_left _ _ hM']

/-- **Adding `a QᵀQ` shifts the effective form by `a`:**
`(Q (M + a QᵀQ)⁻¹ Qᵀ)⁻¹ = (Q M⁻¹ Qᵀ)⁻¹ + a`. On `{Q x = b}` the two forms differ by the
constant `a (b ⬝ᵥ b)`. -/
theorem inv_mul_inv_add_smul_mul_transpose_eq {M : Matrix ι ι K} (a : K) (hM : IsUnit M.det)
    (hS : IsUnit (Q * M⁻¹ * Qᵀ).det) (hM' : IsUnit (M + a • (Qᵀ * Q)).det) :
    (Q * (M + a • (Qᵀ * Q))⁻¹ * Qᵀ)⁻¹ = (Q * M⁻¹ * Qᵀ)⁻¹ + a • 1 := by
  refine inv_eq_right_inv ?_
  have h := mul_constrainedMinimizer hS
  rw [constrainedMinimizer_inv_eq_inv_add_smul_mul a hM hS hM'] at h
  simpa only [Matrix.mul_assoc] using h

/-- **Adding `a QᵀQ` to the form does not move the constrained minimiser.** -/
theorem constrainedMinimizer_inv_add_smul {M : Matrix ι ι K} (a : K) (hM : IsUnit M.det)
    (hS : IsUnit (Q * M⁻¹ * Qᵀ).det) (hM' : IsUnit (M + a • (Qᵀ * Q)).det) :
    constrainedMinimizer (M + a • (Qᵀ * Q))⁻¹ Q = constrainedMinimizer M⁻¹ Q := by
  rw [constrainedMinimizer_inv_eq_inv_add_smul_mul a hM hS hM']
  conv_lhs => rw [constrainedMinimizer]
  rw [inv_mul_inv_add_smul_mul_transpose_eq a hM hS hM', Matrix.mul_assoc]

end CommRing

section Real

variable {G M : Matrix ι ι ℝ} {Q : Matrix κ ι ℝ}

omit [DecidableEq κ] in
/-- If `G` is positive definite and `Q` has linearly independent rows, `Q G Qᵀ` is positive
definite. -/
theorem PosDef.mul_mul_transpose_same (hG : G.PosDef) (hQ : Function.Injective Q.vecMul) :
    (Q * G * Qᵀ).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hG.mul_mul_conjTranspose_same hQ

variable [DecidableEq ι]

/-- `Q M⁻¹ Qᵀ` is invertible for `M` positive definite and `Q` with linearly independent rows. -/
theorem PosDef.isUnit_det_mul_inv_mul_transpose (hM : M.PosDef)
    (hQ : Function.Injective Q.vecMul) : IsUnit (Q * M⁻¹ * Qᵀ).det :=
  ((hM.inv.mul_mul_transpose_same hQ).det_pos).ne'.isUnit

omit [DecidableEq κ] in
/-- The inverse of a real positive definite matrix is symmetric. -/
theorem PosDef.isSymm_inv (hM : M.PosDef) : M⁻¹.IsSymm := by
  have hMt : Mᵀ = M := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.isHermitian
  change M⁻¹ᵀ = M⁻¹
  rw [transpose_nonsing_inv, hMt]

/-- On `{x | Q x = b}`, `x ⬝ᵥ M x = b ⬝ᵥ (Q M⁻¹ Qᵀ)⁻¹ b + (x - H b) ⬝ᵥ M (x - H b)` with
`H = constrainedMinimizer M⁻¹ Q`. -/
theorem PosDef.dotProduct_mulVec_eq_add (hM : M.PosDef) (hQ : Function.Injective Q.vecMul)
    {b : κ → ℝ} {x : ι → ℝ} (hx : Q *ᵥ x = b) :
    x ⬝ᵥ M *ᵥ x = b ⬝ᵥ (Q * M⁻¹ * Qᵀ)⁻¹ *ᵥ b +
      (x - constrainedMinimizer M⁻¹ Q *ᵥ b) ⬝ᵥ M *ᵥ (x - constrainedMinimizer M⁻¹ Q *ᵥ b) := by
  have hMu : IsUnit M.det := hM.det_pos.ne'.isUnit
  have h := dotProduct_mulVec_inv_eq_add hM.isSymm_inv (isUnit_nonsing_inv_det _ hMu)
    (hM.isUnit_det_mul_inv_mul_transpose hQ) x
  rwa [nonsing_inv_nonsing_inv _ hMu, hx] at h

/-- **The constrained minimum.** For `M` positive definite and `Q` with linearly independent
rows, the least value of `x ⬝ᵥ M *ᵥ x` on `{x | Q x = b}` is `b ⬝ᵥ (Q M⁻¹ Qᵀ)⁻¹ *ᵥ b`, attained
at `constrainedMinimizer M⁻¹ Q *ᵥ b`. -/
theorem PosDef.isLeast_dotProduct_mulVec_image (hM : M.PosDef)
    (hQ : Function.Injective Q.vecMul) (b : κ → ℝ) :
    IsLeast ((fun x ↦ x ⬝ᵥ M *ᵥ x) '' {x | Q *ᵥ x = b}) (b ⬝ᵥ (Q * M⁻¹ * Qᵀ)⁻¹ *ᵥ b) := by
  have hb : Q *ᵥ (constrainedMinimizer M⁻¹ Q *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_transpose hQ) b
  refine ⟨⟨constrainedMinimizer M⁻¹ Q *ᵥ b, hb, ?_⟩, ?_⟩
  · dsimp only
    rw [hM.dotProduct_mulVec_eq_add hQ hb, sub_self, zero_dotProduct, add_zero]
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hM.dotProduct_mulVec_eq_add hQ hx, le_add_iff_nonneg_right]
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg (x - constrainedMinimizer M⁻¹ Q *ᵥ b)

/-- **Uniqueness of the constrained minimiser.** On `{x | Q x = b}`, the value
`b ⬝ᵥ (Q M⁻¹ Qᵀ)⁻¹ *ᵥ b` is attained only at `constrainedMinimizer M⁻¹ Q *ᵥ b`. -/
theorem PosDef.dotProduct_mulVec_eq_iff (hM : M.PosDef) (hQ : Function.Injective Q.vecMul)
    {b : κ → ℝ} {x : ι → ℝ} (hx : Q *ᵥ x = b) :
    x ⬝ᵥ M *ᵥ x = b ⬝ᵥ (Q * M⁻¹ * Qᵀ)⁻¹ *ᵥ b ↔ x = constrainedMinimizer M⁻¹ Q *ᵥ b := by
  rw [hM.dotProduct_mulVec_eq_add hQ hx, add_eq_left]
  constructor
  · intro h
    by_contra hne
    have := hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at this
    exact this.ne' h
  · intro h
    simp [h]

/-- **The constrained covariance is bounded by the inverse coupling.** If `M - a QᵀQ` is positive
semidefinite with `a > 0` (for instance `M = M₀ + a QᵀQ` with `M₀ ≥ 0`), then `Q M⁻¹ Qᵀ ≤ a⁻¹` in
the positive semidefinite order. -/
theorem PosDef.posSemidef_inv_smul_one_sub (hM : M.PosDef) {a : ℝ} (ha : 0 < a)
    (h : (M - a • (Qᵀ * Q)).PosSemidef) :
    (a⁻¹ • (1 : Matrix κ κ ℝ) - Q * M⁻¹ * Qᵀ).PosSemidef := by
  have hMu : IsUnit M.det := hM.det_pos.ne'.isUnit
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun b ↦ ?_
  · refine IsHermitian.sub ?_ ?_
    · simp [IsHermitian]
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
        transpose_transpose, hM.isSymm_inv.eq, ← Matrix.mul_assoc]
  simp only [star_trivial]
  set x := M⁻¹ *ᵥ (Qᵀ *ᵥ b)
  set y := Q *ᵥ x
  have hMx : M *ᵥ x = Qᵀ *ᵥ b := by rw [mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec]
  have hSb : (Q * M⁻¹ * Qᵀ) *ᵥ b = y := by rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hxMx : x ⬝ᵥ M *ᵥ x = y ⬝ᵥ b := by
    rw [hMx, dotProduct_mulVec, vecMul_transpose]
  have hkey : a * (y ⬝ᵥ y) ≤ y ⬝ᵥ b := by
    have h0 := h.dotProduct_mulVec_nonneg x
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      smul_eq_mul, hxMx] at h0
    rw [← mulVec_mulVec, dotProduct_mulVec x Qᵀ, vecMul_transpose] at h0
    linarith
  have hsq : 0 ≤ (b - a • y) ⬝ᵥ (b - a • y) := by
    simpa using dotProduct_star_self_nonneg (b - a • y)
  have hexp : (b - a • y) ⬝ᵥ (b - a • y) = b ⬝ᵥ b - 2 * a * (y ⬝ᵥ b) + a ^ 2 * (y ⬝ᵥ y) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm b y]
    ring
  rw [sub_mulVec, smul_mulVec, one_mulVec, hSb, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_comm b y]
  rw [hexp] at hsq
  have ha' : 0 < a⁻¹ := inv_pos.mpr ha
  have : 0 ≤ a⁻¹ * (b ⬝ᵥ b - 2 * a * (y ⬝ᵥ b) + a ^ 2 * (y ⬝ᵥ y)) := mul_nonneg ha'.le hsq
  have hexp2 : a⁻¹ * (b ⬝ᵥ b - 2 * a * (y ⬝ᵥ b) + a ^ 2 * (y ⬝ᵥ y)) =
      a⁻¹ * (b ⬝ᵥ b) - 2 * (y ⬝ᵥ b) + a * (y ⬝ᵥ y) := by
    field_simp
  linarith

end Real

end Matrix
