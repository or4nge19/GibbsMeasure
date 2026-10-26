/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Star.Real
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PosDef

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
  `a > 0`, then `Q M⁻¹ Qᵀ ≤ a⁻¹` in the positive semidefinite order;
  `Matrix.PosDef.posSemidef_inv_sub_inv`: inversion is antitone on positive definite matrices.

Degenerate forms `‖D x‖²` with `ker D ∩ ker T = 0` and `T` with independent rows:

* `Matrix.effectiveForm D T = (T (Dᵀ D + Tᵀ T)⁻¹ Tᵀ)⁻¹ - 1`, the same with any `a > 0` in place
  of `1` (`Matrix.effectiveForm_eq_inv_sub_smul`).
* `Matrix.dotProduct_mulVec_self_eq_add`: the Pythagorean splitting on `{T x = b}`;
  `Matrix.isLeast_dotProduct_mulVec_effectiveForm`: `bᵀ (effectiveForm D T) b` is the least
  value of `‖D x‖²` on `{T x = b}`, attained only at the minimiser
  (`Matrix.dotProduct_mulVec_self_eq_iff`, `Matrix.dotProduct_mulVec_effectiveForm`).
* `Matrix.effectiveForm_mul`: **the tower property**
  `effectiveForm D (S T) = effectiveForm (D H) S`, `H` the minimiser for `T`: constraining in
  two steps is constraining once.

Gauge-fixed forms `M = Dᵀ D + Fᵀ F + a Qᵀ Q`, `a > 0`, positive definite, with every value of the
gauge-fixing map `F` attained by a gauge direction `v ∈ ker D ∩ ker Q`:

* `Matrix.mul_inv_mul_transpose_eq_zero`: `F M⁻¹ Qᵀ = 0`, so the minimiser is in the gauge
  (`Matrix.mul_constrainedMinimizer_gaugeFixed`).
* `Matrix.isLeast_dotProduct_mulVec_gaugeFixed`: the least value of `‖D x‖²` on `{Q x = b}` is
  `bᵀ ((Q M⁻¹ Qᵀ)⁻¹ - a) b`, attained at `M⁻¹ Qᵀ (Q M⁻¹ Qᵀ)⁻¹ b`.
* `Matrix.gaugeFixed_projection`: `x ↦ x - M⁻¹ Fᵀ F x - H Q x` is the `M`-orthogonal projection
  onto `ker Q ∩ ker F`.
* `Matrix.posSemidef_inv_smul_one_sub_gaugeFixed`,
  `Matrix.PosDef.posSemidef_mul_inv_mul_transpose_sub`,
  `Matrix.mul_inv_add_smul_mul_transpose_eq_smul`: `Q M₀⁻¹ Qᵀ ≤ Q M⁻¹ Qᵀ ≤ a⁻¹` for `M ≤ M₀`, and
  `Q (Δ + a QᵀQ)⁻¹ Qᵀ = a⁻¹ (1 - φ⁻¹)`, `φ = 1 + a Q Δ⁻¹ Qᵀ`.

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
operators `a - a² Q (A + a QᵀQ)⁻¹ Qᵀ` and their Woodbury form; no hard constraint). For the
degenerate and gauge-fixed sections: Mathlib at the pin (`effectiveForm`, `gauge fixing`,
`Faddeev`: no match) and open Mathlib PRs ("Schur complement quadratic", "constrained minimum
quadratic form": none relevant).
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

/-- **The form applied to its constrained minimiser**: `M H = Qᵀ (Q M⁻¹ Qᵀ)⁻¹` for
`H = constrainedMinimizer M⁻¹ Q`. -/
theorem mul_constrainedMinimizer_inv {M : Matrix ι ι K} (hM : IsUnit M.det) :
    M * constrainedMinimizer M⁻¹ Q = Qᵀ * (Q * M⁻¹ * Qᵀ)⁻¹ := by
  rw [constrainedMinimizer]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ hM]

/-- **A part of the form on the constrained minimiser** (T. Bałaban, CMP 102 (1985), 277, (87),
(137); the research note RS6 (4.11)): if `M = Δ + K + a QᵀQ` and the gauge-fixing part vanishes
on the minimiser, `K H = 0`, then `Δ H = Qᵀ (Q M⁻¹ Qᵀ)⁻¹ - a Qᵀ`. So `Δ H` is the coarse kernel
`(Q M⁻¹ Qᵀ)⁻¹` read back by `Qᵀ`: it needs no estimate of `Δ` applied to `M⁻¹`. -/
theorem mul_constrainedMinimizer_inv_eq_of_eq_add {Δ Kg M : Matrix ι ι K} (a : K)
    (hM : IsUnit M.det) (hS : IsUnit (Q * M⁻¹ * Qᵀ).det) (hMeq : M = Δ + Kg + a • (Qᵀ * Q))
    (hK : Kg * constrainedMinimizer M⁻¹ Q = 0) :
    Δ * constrainedMinimizer M⁻¹ Q = Qᵀ * (Q * M⁻¹ * Qᵀ)⁻¹ - a • Qᵀ := by
  have e : Δ = M - Kg - a • (Qᵀ * Q) := by rw [hMeq]; abel
  rw [e, Matrix.sub_mul, Matrix.sub_mul, hK, sub_zero, mul_constrainedMinimizer_inv hM,
    Matrix.smul_mul, Matrix.mul_assoc Qᵀ Q, mul_constrainedMinimizer hS, Matrix.mul_one]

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

/-- **Inversion is antitone on positive definite matrices**: if `B - A` is positive semidefinite,
so is `A⁻¹ - B⁻¹`. Both quadratic forms are suprema of `y ↦ 2 xᵀy - yᵀ M y`
(`Matrix.PosDef.two_mul_dotProduct_sub_dotProduct_mulVec_le`). -/
theorem PosDef.posSemidef_inv_sub_inv {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub]
    rw [hA.isSymm_inv.eq, hB.isSymm_inv.eq]
  · simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    have h₁ := hA.two_mul_dotProduct_sub_dotProduct_mulVec_le x (B⁻¹ *ᵥ x)
    have h₂ := hB.two_mul_dotProduct_sub_dotProduct_mulVec_inv x
    have h₃ := hAB.dotProduct_mulVec_nonneg (B⁻¹ *ᵥ x)
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at h₃
    linarith

end Real

section Degenerate

/-! ### Degenerate forms `‖D x‖²`

The form `x ↦ ‖D x‖²` may vanish on a subspace (gauge directions). If `ker D ∩ ker T = 0` it is
positive definite on every fibre `{x | T x = b}`, and the constrained minimisation reduces to the
positive definite case through `Dᵀ D + a Tᵀ T`, `a > 0`, which agrees with `Dᵀ D + a ‖b‖²` on
the fibre. -/

variable {π ρ : Type*} [Fintype π] [Fintype ρ] [DecidableEq ρ] [DecidableEq ι]
  {D : Matrix π ι ℝ} {T : Matrix κ ι ℝ}

omit [DecidableEq κ] [DecidableEq ι] in
/-- `xᵀ (Dᵀ D + a Tᵀ T) x = ‖D x‖² + a ‖T x‖²`. -/
theorem dotProduct_transpose_mul_add_smul_transpose_mul_mulVec (a : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (Dᵀ * D + a • (Tᵀ * T)) *ᵥ x = (D *ᵥ x) ⬝ᵥ (D *ᵥ x) + a * ((T *ᵥ x) ⬝ᵥ (T *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec x Dᵀ, dotProduct_mulVec x Tᵀ, vecMul_transpose,
    vecMul_transpose]

omit [DecidableEq κ] [DecidableEq ι] in
/-- If `ker D ∩ ker T = 0` and `a > 0`, then `Dᵀ D + a Tᵀ T` is positive definite. -/
theorem posDef_transpose_mul_add_smul_transpose_mul
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) {a : ℝ} (ha : 0 < a) :
    (Dᵀ * D + a • (Tᵀ * T)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul,
      transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]
  · rw [star_trivial, dotProduct_transpose_mul_add_smul_transpose_mul_mulVec]
    have hD : 0 ≤ (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by simpa using dotProduct_star_self_nonneg (D *ᵥ x)
    have hT : 0 ≤ (T *ᵥ x) ⬝ᵥ (T *ᵥ x) := by simpa using dotProduct_star_self_nonneg (T *ᵥ x)
    by_contra hle
    have hD0 : (D *ᵥ x) ⬝ᵥ (D *ᵥ x) = 0 := by nlinarith
    have hT0 : (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = 0 := by nlinarith
    exact hx (hDT x (dotProduct_self_eq_zero.mp hD0) (dotProduct_self_eq_zero.mp hT0))

/-- **The effective form of the degenerate form `‖D x‖²` on the values of `T`**:
`(T (Dᵀ D + Tᵀ T)⁻¹ Tᵀ)⁻¹ - 1`. If `ker D ∩ ker T = 0` and `T` has independent rows, then
`b ⬝ᵥ effectiveForm D T *ᵥ b` is the least value of `‖D x‖²` on `{x | T x = b}`
(`Matrix.isLeast_dotProduct_mulVec_effectiveForm`), attained only at
`constrainedMinimizer (Dᵀ D + Tᵀ T)⁻¹ T *ᵥ b`; any `a > 0` in place of `1` gives the same form
(`Matrix.effectiveForm_eq_inv_sub_smul`). -/
noncomputable def effectiveForm (D : Matrix π ι ℝ) (T : Matrix κ ι ℝ) : Matrix κ κ ℝ :=
  (T * (Dᵀ * D + Tᵀ * T)⁻¹ * Tᵀ)⁻¹ - 1

omit [DecidableEq κ] [DecidableEq ι] in
/-- If `ker D ∩ ker T = 0`, then `Dᵀ D + Tᵀ T` is positive definite. -/
theorem posDef_transpose_mul_add_transpose_mul (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) :
    (Dᵀ * D + Tᵀ * T).PosDef := by
  simpa using posDef_transpose_mul_add_smul_transpose_mul hDT one_pos

/-- **The effective form does not depend on the auxiliary coupling**: for every `a > 0`,
`effectiveForm D T = (T (Dᵀ D + a Tᵀ T)⁻¹ Tᵀ)⁻¹ - a`. -/
theorem effectiveForm_eq_inv_sub_smul (hT : Function.Injective T.vecMul)
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) {a : ℝ} (ha : 0 < a) :
    effectiveForm D T = (T * (Dᵀ * D + a • (Tᵀ * T))⁻¹ * Tᵀ)⁻¹ - a • 1 := by
  have hM := posDef_transpose_mul_add_transpose_mul hDT
  have hMa := posDef_transpose_mul_add_smul_transpose_mul hDT ha
  have hsum : Dᵀ * D + Tᵀ * T + (a - 1) • (Tᵀ * T) = Dᵀ * D + a • (Tᵀ * T) := by
    rw [sub_smul, one_smul]; abel
  have hshift := inv_mul_inv_add_smul_mul_transpose_eq (Q := T) (a - 1) hM.det_pos.ne'.isUnit
    (hM.isUnit_det_mul_inv_mul_transpose hT) (by rw [hsum]; exact hMa.det_pos.ne'.isUnit)
  rw [hsum] at hshift
  rw [effectiveForm, hshift, sub_smul, one_smul]
  abel

/-- **The Pythagorean splitting of a degenerate form on a fibre.** If `ker D ∩ ker T = 0`, `T`
has independent rows and `T x = b`, then `‖D x‖² = bᵀ E b + ‖D (x - H b)‖²` with
`E = effectiveForm D T` and `H = constrainedMinimizer (Dᵀ D + Tᵀ T)⁻¹ T`. -/
theorem dotProduct_mulVec_self_eq_add (hT : Function.Injective T.vecMul)
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) {b : κ → ℝ} {x : ι → ℝ} (hx : T *ᵥ x = b) :
    (D *ᵥ x) ⬝ᵥ (D *ᵥ x) = b ⬝ᵥ effectiveForm D T *ᵥ b +
      (D *ᵥ (x - constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b)) ⬝ᵥ
        (D *ᵥ (x - constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b)) := by
  have hM := posDef_transpose_mul_add_transpose_mul hDT
  have h := hM.dotProduct_mulVec_eq_add hT hx
  have hHb : T *ᵥ (constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_transpose hT) b
  have hform := dotProduct_transpose_mul_add_smul_transpose_mul_mulVec (D := D) (T := T) 1
  simp only [one_smul, one_mul] at hform
  rw [hform, hform, mulVec_sub T, hx, hHb, sub_self, zero_dotProduct, add_zero] at h
  rw [effectiveForm, sub_mulVec, one_mulVec, dotProduct_sub]
  linarith

/-- **The constrained minimum of a degenerate form.** If `ker D ∩ ker T = 0` and `T` has
independent rows, the least value of `‖D x‖²` on `{x | T x = b}` is `bᵀ (effectiveForm D T) b`. -/
theorem isLeast_dotProduct_mulVec_effectiveForm (hT : Function.Injective T.vecMul)
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) (b : κ → ℝ) :
    IsLeast ((fun x ↦ (D *ᵥ x) ⬝ᵥ (D *ᵥ x)) '' {x | T *ᵥ x = b})
      (b ⬝ᵥ effectiveForm D T *ᵥ b) := by
  have hM := posDef_transpose_mul_add_transpose_mul hDT
  have hHb : T *ᵥ (constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_transpose hT) b
  refine ⟨⟨_, hHb, ?_⟩, ?_⟩
  · dsimp only
    rw [dotProduct_mulVec_self_eq_add hT hDT hHb, sub_self, mulVec_zero, zero_dotProduct,
      add_zero]
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [dotProduct_mulVec_self_eq_add hT hDT hx, le_add_iff_nonneg_right]
    simpa using dotProduct_star_self_nonneg (D *ᵥ (x - constrainedMinimizer
      (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b))

/-- On `{x | T x = b}` the value `bᵀ (effectiveForm D T) b` is attained only at the minimiser. -/
theorem dotProduct_mulVec_self_eq_iff (hT : Function.Injective T.vecMul)
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) {b : κ → ℝ} {x : ι → ℝ} (hx : T *ᵥ x = b) :
    (D *ᵥ x) ⬝ᵥ (D *ᵥ x) = b ⬝ᵥ effectiveForm D T *ᵥ b ↔
      x = constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b := by
  have hM := posDef_transpose_mul_add_transpose_mul hDT
  have hHb : T *ᵥ (constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_transpose hT) b
  rw [dotProduct_mulVec_self_eq_add hT hDT hx, add_eq_left, dotProduct_self_eq_zero]
  constructor
  · intro h
    rw [← sub_eq_zero]
    exact hDT _ h (by rw [mulVec_sub, hx, hHb, sub_self])
  · intro h
    rw [h, sub_self, mulVec_zero]

/-- The effective form is the value of `‖D ·‖²` at the minimiser:
`bᵀ (effectiveForm D T) b = ‖D (H b)‖²`. -/
theorem dotProduct_mulVec_effectiveForm (hT : Function.Injective T.vecMul)
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) (b : κ → ℝ) :
    b ⬝ᵥ effectiveForm D T *ᵥ b =
      (D *ᵥ (constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b)) ⬝ᵥ
        (D *ᵥ (constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b)) := by
  have hM := posDef_transpose_mul_add_transpose_mul hDT
  have hHb : T *ᵥ (constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_transpose hT) b
  exact ((dotProduct_mulVec_self_eq_iff hT hDT hHb).mpr rfl).symm

/-- The effective form is symmetric. -/
theorem isSymm_effectiveForm : (effectiveForm D T).IsSymm := by
  rw [IsSymm, effectiveForm, transpose_sub, transpose_one, transpose_nonsing_inv, transpose_mul,
    transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_add, transpose_mul,
    transpose_mul, transpose_transpose, transpose_transpose, Matrix.mul_assoc]

omit [DecidableEq κ] [DecidableEq ι] in
/-- **Symmetric matrices are determined by their quadratic forms.** -/
theorem IsSymm.ext_of_dotProduct_mulVec {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x, x ⬝ᵥ A *ᵥ x = x ⬝ᵥ B *ᵥ x) : A = B := by
  classical
  have hpol : ∀ (C : Matrix ι ι ℝ), C.IsSymm → ∀ x y,
      4 * (x ⬝ᵥ C *ᵥ y) = (x + y) ⬝ᵥ C *ᵥ (x + y) - (x - y) ⬝ᵥ C *ᵥ (x - y) := by
    intro C hC x y
    have hxy : y ⬝ᵥ C *ᵥ x = x ⬝ᵥ C *ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hC.eq, dotProduct_comm]
    simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
      dotProduct_sub, hxy]
    ring
  ext i j
  have := hpol A hA (Pi.single i 1) (Pi.single j 1)
  rw [h, h, ← hpol B hB] at this
  simpa [mulVec, dotProduct, Pi.single_apply] using this

/-- **The tower property of effective forms.** Minimising `‖D x‖²` on `{x | S (T x) = c}` is
minimising first on the fibres of `T` and then the effective form over `{b | S b = c}`:
`effectiveForm D (S T) = effectiveForm (D H) S` with `H = constrainedMinimizer (Dᵀ D + Tᵀ T)⁻¹ T`,
provided `T`, `S` have independent rows and `ker D ∩ ker (S T) = 0`. -/
theorem effectiveForm_mul (hT : Function.Injective T.vecMul) {S : Matrix ρ κ ℝ}
    (hS : Function.Injective S.vecMul)
    (hDST : ∀ x, D *ᵥ x = 0 → (S * T) *ᵥ x = 0 → x = 0) :
    effectiveForm D (S * T) =
      effectiveForm (D * constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T) S := by
  set H := constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T
  have hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0 := fun x h₁ h₂ ↦
    hDST x h₁ (by rw [← mulVec_mulVec, h₂, mulVec_zero])
  have hM := posDef_transpose_mul_add_transpose_mul hDT
  have hTH : ∀ b, T *ᵥ (H *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_transpose hT)
  have hST : Function.Injective (S * T).vecMul := by
    intro u v huv
    simp only [← vecMul_vecMul] at huv
    exact hS (hT huv)
  have hDHS : ∀ b, (D * H) *ᵥ b = 0 → S *ᵥ b = 0 → b = 0 := fun b h₁ h₂ ↦ by
    have hx := hDST (H *ᵥ b) (by rwa [mulVec_mulVec]) (by rw [← mulVec_mulVec, hTH, h₂])
    rw [← hTH b, hx, mulVec_zero]
  refine IsSymm.ext_of_dotProduct_mulVec isSymm_effectiveForm isSymm_effectiveForm fun c ↦ ?_
  have h₁ := isLeast_dotProduct_mulVec_effectiveForm hST hDST c
  have h₂ := isLeast_dotProduct_mulVec_effectiveForm hS hDHS c
  refine le_antisymm (h₁.2 ?_) ?_
  · obtain ⟨b, hb, hval⟩ := h₂.1
    refine ⟨H *ᵥ b, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq] at hb ⊢
      rw [← mulVec_mulVec, hTH, hb]
    · dsimp only at hval ⊢
      rw [← hval, mulVec_mulVec]
  · obtain ⟨x, hx, hval⟩ := h₁.1
    simp only [Set.mem_ofPred_eq] at hx
    dsimp only at hval
    have hTx : S *ᵥ (T *ᵥ x) = c := by rwa [mulVec_mulVec]
    have hpyth := dotProduct_mulVec_self_eq_add hT hDT (x := x) rfl
    rw [dotProduct_mulVec_effectiveForm hT hDT] at hpyth
    have hnn : 0 ≤ (D *ᵥ (x - H *ᵥ (T *ᵥ x))) ⬝ᵥ (D *ᵥ (x - H *ᵥ (T *ᵥ x))) := by
      simpa using dotProduct_star_self_nonneg (D *ᵥ (x - H *ᵥ (T *ᵥ x)))
    calc c ⬝ᵥ effectiveForm (D * H) S *ᵥ c
        ≤ ((D * H) *ᵥ (T *ᵥ x)) ⬝ᵥ ((D * H) *ᵥ (T *ᵥ x)) := h₂.2 ⟨T *ᵥ x, hTx, rfl⟩
      _ ≤ (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by
        rw [← mulVec_mulVec]
        linarith
      _ = c ⬝ᵥ effectiveForm D (S * T) *ᵥ c := hval

end Degenerate

section GaugeFixed

/-! ### Gauge-fixed forms

Let `‖D x‖²` be a degenerate form, `Q` a constraint and `F` a *gauge-fixing map* such that every
value of `F` is the value of a *gauge direction*, `v ∈ ker D ∩ ker Q`:
`hF : ∀ x, ∃ v, D v = 0 ∧ Q v = 0 ∧ F v = F x`. For `a > 0` the gauge-fixed form is
`M = Dᵀ D + Fᵀ F + a Qᵀ Q`; when it is positive definite, `G = M⁻¹` is the propagator. Then the
minimiser `H b = G Qᵀ (Q G Qᵀ)⁻¹ b` of `x ⬝ᵥ M x` on `{Q x = b}` lies in the gauge `F x = 0`, and
it minimises the degenerate form `‖D x‖²` on `{Q x = b}`, with minimum `bᵀ ((Q G Qᵀ)⁻¹ - a) b`:
the gauge-fixed problem computes the effective form of the degenerate one. -/

variable {π ρ : Type*} [Fintype π] [Fintype ρ] [DecidableEq ι] {D : Matrix π ι ℝ}
  {F : Matrix ρ ι ℝ} {Q : Matrix κ ι ℝ} {a : ℝ}

omit [DecidableEq κ] [DecidableEq ι] in
/-- `uᵀ (Dᵀ D + Fᵀ F + a Qᵀ Q) w = (D u) ⬝ (D w) + (F u) ⬝ (F w) + a (Q u) ⬝ (Q w)`. -/
theorem dotProduct_gaugeFixed_mulVec (u w : ι → ℝ) :
    u ⬝ᵥ (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)) *ᵥ w =
      (D *ᵥ u) ⬝ᵥ (D *ᵥ w) + (F *ᵥ u) ⬝ᵥ (F *ᵥ w) + a * ((Q *ᵥ u) ⬝ᵥ (Q *ᵥ w)) := by
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Dᵀ,
    dotProduct_mulVec u Fᵀ, dotProduct_mulVec u Qᵀ, vecMul_transpose, vecMul_transpose,
    vecMul_transpose]

omit [DecidableEq κ] in
/-- A gauge direction is recovered from its gauge-fixing value: `v = M⁻¹ Fᵀ F v` for
`v ∈ ker D ∩ ker Q`. -/
theorem eq_inv_mulVec_transpose_mulVec (hM : (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)).PosDef)
    {v : ι → ℝ} (hDv : D *ᵥ v = 0) (hQv : Q *ᵥ v = 0) :
    v = (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ *ᵥ (Fᵀ *ᵥ (F *ᵥ v)) := by
  have hMu : IsUnit (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)).det := hM.det_pos.ne'.isUnit
  have hMv : (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)) *ᵥ v = Fᵀ *ᵥ (F *ᵥ v) := by
    rw [add_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hDv, hQv, mulVec_zero, mulVec_zero, smul_zero, zero_add, add_zero]
  rw [← hMv, mulVec_mulVec, nonsing_inv_mul _ hMu, one_mulVec]

omit [DecidableEq κ] in
/-- **The propagator does not leave the gauge** (CMP 95 (1.95), `R ∂* G Q* = 0`): if every value
of `F` is attained by a gauge direction, then `F M⁻¹ Qᵀ = 0`. The stationarity of the minimiser
against the gauge directions in `ker Q` gives `F x ⊥ F v` for all of them. -/
theorem mul_inv_mul_transpose_eq_zero (hM : (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)).PosDef)
    (hF : ∀ x, ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ F *ᵥ v = F *ᵥ x) :
    F * (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ * Qᵀ = 0 := by
  classical
  set M := Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)
  have hMu : IsUnit M.det := hM.det_pos.ne'.isUnit
  have key : ∀ c, F *ᵥ (M⁻¹ *ᵥ (Qᵀ *ᵥ c)) = 0 := fun c ↦ by
    set x := M⁻¹ *ᵥ (Qᵀ *ᵥ c)
    obtain ⟨v, hDv, hQv, hFv⟩ := hF x
    have hMx : M *ᵥ x = Qᵀ *ᵥ c := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec]
    have h := dotProduct_gaugeFixed_mulVec (D := D) (F := F) (Q := Q) (a := a) v x
    rw [hMx, hDv, hQv, zero_dotProduct, zero_dotProduct, mul_zero, zero_add, add_zero,
      dotProduct_mulVec, vecMul_transpose, hQv, zero_dotProduct, hFv] at h
    exact dotProduct_self_eq_zero.1 h.symm
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one] at this
  simpa [← Matrix.mul_assoc] using this

/-- The minimiser lies in the gauge: `F H = 0` for `H = constrainedMinimizer M⁻¹ Q`. -/
theorem mul_constrainedMinimizer_gaugeFixed (hM : (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)).PosDef)
    (hF : ∀ x, ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ F *ᵥ v = F *ᵥ x) :
    F * constrainedMinimizer (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ Q = 0 := by
  rw [constrainedMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_inv_mul_transpose_eq_zero hM hF, Matrix.zero_mul]

/-- **The gauge-fixed minimiser solves the degenerate problem** (CMP 95 (1.47), (1.103)). If
`M = Dᵀ D + Fᵀ F + a Qᵀ Q` is positive definite, `a > 0`, `Q` has independent rows and every
value of `F` is attained by a gauge direction, then the least value of `‖D x‖²` on `{Q x = b}`
is `bᵀ ((Q M⁻¹ Qᵀ)⁻¹ - a) b`, attained at `H b = M⁻¹ Qᵀ (Q M⁻¹ Qᵀ)⁻¹ b`, and `F (H b) = 0`. -/
theorem isLeast_dotProduct_mulVec_gaugeFixed (hM : (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)).PosDef)
    (hQ : Function.Injective Q.vecMul)
    (hF : ∀ x, ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ F *ᵥ v = F *ᵥ x) (b : κ → ℝ) :
    IsLeast ((fun x ↦ (D *ᵥ x) ⬝ᵥ (D *ᵥ x)) '' {x | Q *ᵥ x = b})
      (b ⬝ᵥ ((Q * (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ * Qᵀ)⁻¹ - a • 1) *ᵥ b) := by
  set M := Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)
  set H := constrainedMinimizer M⁻¹ Q
  have h := hM.isLeast_dotProduct_mulVec_image hQ b
  have hb : Q *ᵥ (H *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_transpose hQ) b
  have hFH : F *ᵥ (H *ᵥ b) = 0 := by
    rw [mulVec_mulVec, mul_constrainedMinimizer_gaugeFixed hM hF, zero_mulVec]
  have hval : b ⬝ᵥ ((Q * M⁻¹ * Qᵀ)⁻¹ - a • 1) *ᵥ b =
      b ⬝ᵥ (Q * M⁻¹ * Qᵀ)⁻¹ *ᵥ b - a * (b ⬝ᵥ b) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hval]
  refine ⟨⟨H *ᵥ b, hb, ?_⟩, ?_⟩
  · dsimp only
    have h₁ := dotProduct_gaugeFixed_mulVec (D := D) (F := F) (Q := Q) (a := a)
      (H *ᵥ b) (H *ᵥ b)
    have h₂ := (hM.dotProduct_mulVec_eq_iff hQ hb).2 rfl
    rw [hFH, hb, zero_dotProduct, add_zero] at h₁
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    obtain ⟨v, hDv, hQv, hFv⟩ := hF x
    have hx' : Q *ᵥ (x - v) = b := by rw [mulVec_sub, hx, hQv, sub_zero]
    have h₁ := h.2 ⟨x - v, hx', rfl⟩
    dsimp only at h₁
    have h₂ := dotProduct_gaugeFixed_mulVec (D := D) (F := F) (Q := Q) (a := a) (x - v) (x - v)
    rw [mulVec_sub D, hDv, sub_zero, mulVec_sub F, hFv, sub_self, zero_dotProduct, add_zero,
      hx'] at h₂
    linarith

/-- **The orthogonal projection onto the gauge-fixed kernel** (CMP 95 (1.104)–(1.107)):
`P x = x - M⁻¹ Fᵀ F x - H Q x` satisfies `Q (P x) = 0`, `F (P x) = 0`, and `x - P x` is
`M`-orthogonal to every `y` with `Q y = 0`, `F y = 0`. -/
theorem gaugeFixed_projection (hM : (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)).PosDef)
    (hQ : Function.Injective Q.vecMul)
    (hF : ∀ x, ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ F *ᵥ v = F *ᵥ x) (x : ι → ℝ) :
    Q *ᵥ (x - (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ *ᵥ (Fᵀ *ᵥ (F *ᵥ x)) -
        constrainedMinimizer (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ Q *ᵥ (Q *ᵥ x)) = 0 ∧
      F *ᵥ (x - (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ *ᵥ (Fᵀ *ᵥ (F *ᵥ x)) -
        constrainedMinimizer (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ Q *ᵥ (Q *ᵥ x)) = 0 ∧
      ∀ y, Q *ᵥ y = 0 → F *ᵥ y = 0 → y ⬝ᵥ (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)) *ᵥ
        ((Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ *ᵥ (Fᵀ *ᵥ (F *ᵥ x)) +
          constrainedMinimizer (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ Q *ᵥ (Q *ᵥ x)) = 0 := by
  set M := Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)
  set H := constrainedMinimizer M⁻¹ Q
  have hMu : IsUnit M.det := hM.det_pos.ne'.isUnit
  obtain ⟨v, hDv, hQv, hFv⟩ := hF x
  have hv : M⁻¹ *ᵥ (Fᵀ *ᵥ (F *ᵥ x)) = v := by
    rw [← hFv]; exact (eq_inv_mulVec_transpose_mulVec hM hDv hQv).symm
  have hQH : Q *ᵥ (H *ᵥ (Q *ᵥ x)) = Q *ᵥ x :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_transpose hQ) _
  have hFH : F *ᵥ (H *ᵥ (Q *ᵥ x)) = 0 := by
    rw [mulVec_mulVec, mul_constrainedMinimizer_gaugeFixed hM hF, zero_mulVec]
  refine ⟨?_, ?_, fun y hQy hFy ↦ ?_⟩
  · rw [hv, mulVec_sub, mulVec_sub, hQv, hQH, sub_zero, sub_self]
  · rw [hv, mulVec_sub, mulVec_sub, hFv, hFH, sub_self, sub_zero]
  · have hMH : M *ᵥ (H *ᵥ (Q *ᵥ x)) = Qᵀ *ᵥ ((Q * M⁻¹ * Qᵀ)⁻¹ *ᵥ (Q *ᵥ x)) := by
      simp only [H, constrainedMinimizer, mulVec_mulVec, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hMu, Matrix.one_mul]
    rw [mulVec_add, hMH, mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec, dotProduct_add,
      dotProduct_mulVec y Fᵀ, vecMul_transpose, hFy, zero_dotProduct, dotProduct_mulVec y Qᵀ,
      vecMul_transpose, hQy, zero_dotProduct, add_zero]

/-- **The gauge-fixed propagator is bounded by the inverse coupling** (CMP 95 (1.100), upper
bound): `Q M⁻¹ Qᵀ ≤ a⁻¹`. -/
theorem posSemidef_inv_smul_one_sub_gaugeFixed (hM : (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)).PosDef)
    (ha : 0 < a) :
    (a⁻¹ • (1 : Matrix κ κ ℝ) - Q * (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ * Qᵀ).PosSemidef := by
  refine hM.posSemidef_inv_smul_one_sub ha ?_
  rw [add_sub_cancel_right]
  exact (posSemidef_conjTranspose_mul_self D).add (posSemidef_conjTranspose_mul_self F)

omit [Fintype κ] [DecidableEq κ] in variable [Finite κ] in
/-- **The gauge-fixed propagator dominates every larger form's** (CMP 95 (1.100), lower bound):
if `M₀ - M` is positive semidefinite, then `Q M⁻¹ Qᵀ ≥ Q M₀⁻¹ Qᵀ`. With
`M₀ = Δ + a Qᵀ Q`, `Q M₀⁻¹ Qᵀ = a⁻¹ (1 - φ⁻¹)`, `φ = 1 + a Q Δ⁻¹ Qᵀ`
(`Matrix.mul_inv_add_smul_mul_transpose_eq_smul`). -/
theorem PosDef.posSemidef_mul_inv_mul_transpose_sub {M M₀ : Matrix ι ι ℝ} (hM : M.PosDef)
    (hM₀ : M₀.PosDef) (h : (M₀ - M).PosSemidef) (Q : Matrix κ ι ℝ) :
    (Q * M⁻¹ * Qᵀ - Q * M₀⁻¹ * Qᵀ).PosSemidef := by
  have := (hM.posSemidef_inv_sub_inv hM₀ h).mul_mul_conjTranspose_same Q
  rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at this

/-- **The push-through form of `Q (Δ + a Qᵀ Q)⁻¹ Qᵀ`** (CMP 95 (1.76), (1.100)):
`Q (Δ + a Qᵀ Q)⁻¹ Qᵀ = a⁻¹ (1 - φ⁻¹)` with `φ = 1 + a Q Δ⁻¹ Qᵀ`. -/
theorem mul_inv_add_smul_mul_transpose_eq_smul {Δ : Matrix ι ι ℝ} (hΔ : IsUnit Δ.det)
    (hΔ' : IsUnit (Δ + a • (Qᵀ * Q)).det) (hφ : IsUnit (1 + a • (Q * Δ⁻¹ * Qᵀ)).det)
    (ha : a ≠ 0) :
    Q * (Δ + a • (Qᵀ * Q))⁻¹ * Qᵀ = a⁻¹ • (1 - (1 + a • (Q * Δ⁻¹ * Qᵀ))⁻¹) := by
  rw [Matrix.mul_assoc, inv_add_smul_mul_transpose_eq a hΔ hΔ' hφ, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  set φ := 1 + a • (Q * Δ⁻¹ * Qᵀ)
  have hφ' : Q * Δ⁻¹ * Qᵀ = a⁻¹ • (φ - 1) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [hφ', Matrix.smul_mul, Matrix.sub_mul, mul_nonsing_inv _ hφ, Matrix.one_mul]

end GaugeFixed

end Matrix
