/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Star.Real
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GramProjectionWeight
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order

/-!
# The minimiser of a quadratic form under a linear constraint

For a matrix `G : Matrix ι ι K` and a constraint matrix `Q : Matrix κ ι K` with `Q G Qᴴ`
invertible, `Matrix.constrainedMinimizer G Q` is the matrix
```
H = G Qᴴ (Q G Qᴴ)⁻¹ : Matrix ι κ K.
```
Two readings of `H`, both used below:

* **Variational.** If `G = M⁻¹` for a positive definite `M`, then `b ↦ H b` is the unique
  minimiser of the quadratic form `x ↦ star x ⬝ᵥ M *ᵥ x` on the affine subspace `{x | Q x = b}`, and
  the minimum is `bᴴ (Q G Qᴴ)⁻¹ *ᵥ b`: the quadratic form `(Q G Qᴴ)⁻¹` is the *effective form*
  of `M` on the constraint values.
* **Probabilistic.** If `G` is the covariance of a centred random vector `X`, then `H` is the
  regression of `X` on `Q X` (the Kalman gain): `X - H Q X` is uncorrelated with `Q X`.

Both come from the same algebra. `P = H Q` is an idempotent with `Q P = Q` whose complement
`1 - H Q` has range `ker Q`; `P` is the orthogonal projection onto the `M`-orthogonal complement
of `ker Q` in the metric `M = G⁻¹`
(`Matrix.conjTranspose_constrainedMinimizer_mul_inv_mul_one_sub`).

## Main definitions

* `Matrix.constrainedMinimizer G Q = G * Qᴴ * (Q * G * Qᴴ)⁻¹`.

## Main statements

Algebra over a commutative star ring, assuming `IsUnit (Q * G * Qᴴ).det` and, where stated, `G`
Hermitian and invertible:

* `Matrix.mul_constrainedMinimizer`: `Q H = 1`.
* `Matrix.isIdempotentElem_constrainedMinimizer_mul`, `Matrix.mul_one_sub_constrainedMinimizer_mul`,
  `Matrix.one_sub_constrainedMinimizer_mul_mul_constrainedMinimizer`: `H Q` is idempotent,
  `Q (1 - H Q) = 0`, `(1 - H Q) H = 0`.
* `Matrix.conjTranspose_constrainedMinimizer`: `Hᴴ = (Q G Qᴴ)⁻¹ Q G` for `G` Hermitian.
* `Matrix.one_sub_constrainedMinimizer_mul_mul`: `(1 - H Q) G = G - G Qᴴ (Q G Qᴴ)⁻¹ Q G`, and
  `Matrix.mul_mul_conjTranspose_one_sub_constrainedMinimizer_mul`: `Q G (1 - H Q)ᴴ = 0`.
* `Matrix.one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose_one_sub`:
  `(1 - H Q) G (1 - H Q)ᴴ = (1 - H Q) G`, the residual covariance.
* `Matrix.constrainedMinimizer_mul_mul_conjTranspose_add`: the covariance decomposition
  `G = H (Q G Qᴴ) Hᴴ + (1 - H Q) G (1 - H Q)ᴴ`.
* `Matrix.conjTranspose_constrainedMinimizer_mul_inv_mul_constrainedMinimizer`: `Hᴴ G⁻¹ H =
  (Q G Qᴴ)⁻¹`; `Matrix.conjTranspose_constrainedMinimizer_mul_inv_mul_one_sub`: `Hᴴ G⁻¹ (1 - H Q)
    = 0`;
  `Matrix.conjTranspose_mul_inv_mul_add_conjTranspose_mul_inv_mul`: the Pythagorean splitting
  `G⁻¹ = Qᴴ (Q G Qᴴ)⁻¹ Q + (1 - H Q)ᴴ G⁻¹ (1 - H Q)`, and its quadratic-form version
  `Matrix.dotProduct_mulVec_inv_eq_add`.
* `Matrix.eq_constrainedMinimizer_of_mul_eq_one`: `H` is the only `X` with `Q X = 1` and
  `G⁻¹ X = Qᴴ Y` (the Lagrange condition).
* `Matrix.inv_add_smul_mul_conjTranspose_eq_mul_inv`: the push-through identity
  `(M + a QᴴQ)⁻¹ Qᴴ = M⁻¹ Qᴴ (1 + a Q M⁻¹ Qᴴ)⁻¹`;
  `Matrix.inv_mul_inv_add_smul_mul_conjTranspose_eq`: `(Q (M + a QᴴQ)⁻¹ Qᴴ)⁻¹ = (Q M⁻¹ Qᴴ)⁻¹ + a`;
  `Matrix.constrainedMinimizer_inv_add_smul`: adding `a QᴴQ` to the form does not move the
  minimiser (`Matrix.constrainedMinimizer_inv_eq_inv_add_smul_mul` writes it through
  `(M + a QᴴQ)⁻¹`). So a form `M` that is only positive on `ker Q` has the minimiser of any
  invertible `M + a QᴴQ`, and its effective form is `(Q (M + a QᴴQ)⁻¹ Qᴴ)⁻¹ - a`.

Order, over an `RCLike` field, for `M` positive definite and `Q` with linearly independent rows
(`Function.Injective Q.vecMul`, i.e. `x ↦ Q x` surjective):

* `Matrix.PosDef.mul_mul_conjTranspose_same`: `Q G Qᴴ` is positive definite for `G` positive
  definite;
  `Matrix.PosDef.isUnit_det_mul_inv_mul_conjTranspose`: so `Q M⁻¹ Qᴴ` is invertible.
* `Matrix.PosDef.dotProduct_mulVec_eq_add`: on `{x | Q x = b}`,
  `xᴴ M x = bᴴ (Q M⁻¹ Qᴴ)⁻¹ b + (x - H b)ᴴ M (x - H b)`.
* `Matrix.PosDef.isLeast_dotProduct_mulVec_image`: `bᴴ (Q M⁻¹ Qᴴ)⁻¹ *ᵥ b` is the least value of
  `star x ⬝ᵥ M *ᵥ x` on `{x | Q x = b}`, attained at `H b`;
  `Matrix.PosDef.dotProduct_mulVec_eq_iff`: only there.
* `Matrix.PosDef.posSemidef_inv_smul_one_sub`: if `M - a QᴴQ` is positive semidefinite with
  `a > 0`, then `Q M⁻¹ Qᴴ ≤ a⁻¹` in the positive semidefinite order;
  `Matrix.PosDef.posSemidef_inv_sub_inv`: inversion is antitone on positive definite matrices.

Degenerate forms `‖D x‖²` with `ker D ∩ ker T = 0` and `T` with independent rows:

* `Matrix.effectiveForm D T = (T (Dᴴ D + Tᴴ T)⁻¹ Tᴴ)⁻¹ - 1`, the same with any `a > 0` in place
  of `1` (`Matrix.effectiveForm_eq_inv_sub_smul`).
* `Matrix.dotProduct_mulVec_self_eq_add`: the Pythagorean splitting on `{T x = b}`;
  `Matrix.isLeast_dotProduct_mulVec_effectiveForm`: `bᴴ (effectiveForm D T) b` is the least
  value of `‖D x‖²` on `{T x = b}`, attained only at the minimiser
  (`Matrix.dotProduct_mulVec_self_eq_iff`, `Matrix.dotProduct_mulVec_effectiveForm`).
* `Matrix.effectiveForm_mul`: **the tower property**
  `effectiveForm D (S T) = effectiveForm (D H) S`, `H` the minimiser for `T`: constraining in
  two steps is constraining once.

Gauge-fixed forms `M = Dᴴ D + Fᴴ F + a Qᴴ Q`, `a > 0`, positive definite, with every value of the
gauge-fixing map `F` attained by a gauge direction `v ∈ ker D ∩ ker Q`:

* `Matrix.mul_inv_mul_conjTranspose_eq_zero`: `F M⁻¹ Qᴴ = 0`, so the minimiser is in the gauge
  (`Matrix.mul_constrainedMinimizer_gaugeFixed`).
* `Matrix.isLeast_dotProduct_mulVec_gaugeFixed`: the least value of `‖D x‖²` on `{Q x = b}` is
  `bᴴ ((Q M⁻¹ Qᴴ)⁻¹ - a) b`, attained at `M⁻¹ Qᴴ (Q M⁻¹ Qᴴ)⁻¹ b`.
* `Matrix.gaugeFixed_projection`: `x ↦ x - M⁻¹ Fᴴ F x - H Q x` is the `M`-orthogonal projection
  onto `ker Q ∩ ker F`.
* `Matrix.posSemidef_inv_smul_one_sub_gaugeFixed`,
  `Matrix.PosDef.posSemidef_mul_inv_mul_conjTranspose_sub`,
  `Matrix.mul_inv_add_smul_mul_conjTranspose_eq_smul`: `Q M₀⁻¹ Qᴴ ≤ Q M⁻¹ Qᴴ ≤ a⁻¹` for `M ≤ M₀`,
  and `Q (Δ + a QᴴQ)⁻¹ Qᴴ = a⁻¹ (1 - φ⁻¹)`, `φ = 1 + a Q Δ⁻¹ Qᴴ`.

## Implementation notes

`G` rather than `M` is the primary argument: the algebraic identities and the probabilistic
reading do not need `G` to be invertible, and the Green's function `G` is what is given in the
applications (lattice propagators, covariances). The constraint is surjective exactly when
`Q G Qᴴ` is invertible for one (equivalently every) positive definite `G`.

The push-through formula below is a corollary of the carrier's resolvent identity in
`GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GramProjectionWeight`.

Mathlib has the Woodbury identity (`Matrix.add_mul_mul_inv_eq_sub`), the Weinstein–Aronszajn
identity (`Matrix.det_one_add_mul_comm`) and the Schur complement lemmas
(`Mathlib.LinearAlgebra.Matrix.SchurComplement`); it has no constrained minimiser, regression
matrix, oblique projection `1 - H Q`, or push-through identity. Searched: Mathlib at the pin
(`constrained`, `Lagrange`, `minimizer`, `push_through`, `pseudoinverse`, `Kalman`), open Mathlib
PRs ("constrained minim", "Schur complement", "Kalman"), the GibbsMeasure carrier, and
balaban-lean `Balaban/Gaussian/{Schur,BlockSpin}.lean` (the soft-constraint block-spin
operators `a - a² Q (A + a QᴴQ)⁻¹ Qᴴ` and their Woodbury form; no hard constraint). For the
degenerate and gauge-fixed sections: Mathlib at the pin (`effectiveForm`, `gauge fixing`,
`Faddeev`: no match) and open Mathlib PRs ("Schur complement quadratic", "constrained minimum
quadratic form": none relevant).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

section CommRing

variable [CommRing K] [StarRing K]

/-- The **constrained minimiser** `H = G Qᴴ (Q G Qᴴ)⁻¹`. For `G = M⁻¹` with `M` positive
definite, `b ↦ H b` minimises `x ↦ star x ⬝ᵥ M *ᵥ x` on `{x | Q x = b}`
(`Matrix.PosDef.isLeast_dotProduct_mulVec_image`); for a covariance `G`, `H` is the regression
of a random vector on its image under `Q`. -/
noncomputable def constrainedMinimizer (G : Matrix ι ι K) (Q : Matrix κ ι K) : Matrix ι κ K :=
  G * Qᴴ * (Q * G * Qᴴ)⁻¹

/-- Over a ring with trivial star, the Hermitian formula is the transpose formula. -/
@[simp]
theorem constrainedMinimizer_eq_transpose [TrivialStar K]
    (G : Matrix ι ι K) (Q : Matrix κ ι K) :
    constrainedMinimizer G Q = G * Qᵀ * (Q * G * Qᵀ)⁻¹ := by
  simp only [constrainedMinimizer, conjTranspose_eq_transpose_of_trivial]

variable {G : Matrix ι ι K} {Q : Matrix κ ι K}

/-- `Q H = 1`: the constrained minimiser is a right inverse of the constraint. -/
theorem mul_constrainedMinimizer (hS : IsUnit (Q * G * Qᴴ).det) :
    Q * constrainedMinimizer G Q = 1 := by
  rw [constrainedMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hS]

/-- `Q (H b) = b`. -/
theorem mulVec_constrainedMinimizer_mulVec (hS : IsUnit (Q * G * Qᴴ).det) (b : κ → K) :
    Q *ᵥ (constrainedMinimizer G Q *ᵥ b) = b := by
  rw [mulVec_mulVec, mul_constrainedMinimizer hS, one_mulVec]

/-- `H Q` is idempotent. -/
theorem isIdempotentElem_constrainedMinimizer_mul (hS : IsUnit (Q * G * Qᴴ).det) :
    IsIdempotentElem (constrainedMinimizer G Q * Q) := by
  rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc Q, mul_constrainedMinimizer hS,
    Matrix.one_mul]

variable [DecidableEq ι]

/-- `Q (1 - H Q) = 0`: the complementary projection takes values in `ker Q`. -/
theorem mul_one_sub_constrainedMinimizer_mul (hS : IsUnit (Q * G * Qᴴ).det) :
    Q * (1 - constrainedMinimizer G Q * Q) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_constrainedMinimizer hS,
    Matrix.one_mul, sub_self]

/-- `(1 - H Q) H = 0`. -/
theorem one_sub_constrainedMinimizer_mul_mul_constrainedMinimizer
    (hS : IsUnit (Q * G * Qᴴ).det) :
    (1 - constrainedMinimizer G Q * Q) * constrainedMinimizer G Q = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, mul_constrainedMinimizer hS,
    Matrix.mul_one, sub_self]

/-- `(1 - H Q) G = G - G Qᴴ (Q G Qᴴ)⁻¹ Q G`: the covariance of the residual of the regression
on `Q X`, or the Green's function of the constrained problem. -/
theorem one_sub_constrainedMinimizer_mul_mul :
    (1 - constrainedMinimizer G Q * Q) * G = G - G * Qᴴ * (Q * G * Qᴴ)⁻¹ * Q * G := by
  rw [Matrix.sub_mul, Matrix.one_mul, constrainedMinimizer]

/-- `(1 - H Q) G Qᴴ = 0`. -/
theorem one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose (hS : IsUnit (Q * G * Qᴴ).det) :
    (1 - constrainedMinimizer G Q * Q) * G * Qᴴ = 0 := by
  rw [one_sub_constrainedMinimizer_mul_mul, Matrix.sub_mul, sub_eq_zero,
    Matrix.mul_assoc (G * Qᴴ * (Q * G * Qᴴ)⁻¹) Q G,
    Matrix.mul_assoc (G * Qᴴ * (Q * G * Qᴴ)⁻¹) (Q * G) Qᴴ, nonsing_inv_mul_cancel_right _ _ hS]

omit [DecidableEq ι] in
/-- For `G` Hermitian, `Hᴴ = (Q G Qᴴ)⁻¹ Q G`. -/
theorem conjTranspose_constrainedMinimizer (hG : G.IsHermitian) :
    (constrainedMinimizer G Q)ᴴ = (Q * G * Qᴴ)⁻¹ * Q * G := by
  have hS : (Q * G * Qᴴ)ᴴ = Q * G * Qᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hG.eq, Matrix.mul_assoc]
  rw [constrainedMinimizer, conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, hS,
    conjTranspose_conjTranspose, hG.eq, ← Matrix.mul_assoc]

/-- For `G` Hermitian, `Q G (1 - H Q)ᴴ = 0`: `Q X` and the residual `X - H Q X` are
uncorrelated when `X` has covariance `G`. -/
theorem mul_mul_conjTranspose_one_sub_constrainedMinimizer_mul (hG : G.IsHermitian)
    (hS : IsUnit (Q * G * Qᴴ).det) :
    Q * G * (1 - constrainedMinimizer G Q * Q)ᴴ = 0 := by
  have h := congrArg conjTranspose (one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose hS)
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hG.eq, conjTranspose_zero,
    ← Matrix.mul_assoc] at h

/-- For `G` Hermitian, `(1 - H Q) G (1 - H Q)ᴴ = (1 - H Q) G = G - G Qᴴ (Q G Qᴴ)⁻¹ Q G`: the
covariance of the residual `X - H Q X` for `X` of covariance `G`. -/
theorem one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose_one_sub
    (hS : IsUnit (Q * G * Qᴴ).det) :
    (1 - constrainedMinimizer G Q * Q) * G * (1 - constrainedMinimizer G Q * Q)ᴴ =
      (1 - constrainedMinimizer G Q * Q) * G := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc _ Qᴴ, one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose hS,
    Matrix.zero_mul, sub_zero]

/-- **The covariance decomposition.** For `G` Hermitian,
`G = H (Q G Qᴴ) Hᴴ + (1 - H Q) G (1 - H Q)ᴴ`; the two summands are the covariances of
`H Q X` and of the residual `X - H Q X` for `X` of covariance `G`. -/
theorem constrainedMinimizer_mul_mul_conjTranspose_add (hG : G.IsHermitian)
    (hS : IsUnit (Q * G * Qᴴ).det) :
    constrainedMinimizer G Q * (Q * G * Qᴴ) * (constrainedMinimizer G Q)ᴴ +
      (1 - constrainedMinimizer G Q * Q) * G * (1 - constrainedMinimizer G Q * Q)ᴴ = G := by
  have h2 : constrainedMinimizer G Q * (Q * G * Qᴴ) * (constrainedMinimizer G Q)ᴴ =
      G * Qᴴ * (Q * G * Qᴴ)⁻¹ * Q * G := by
    rw [conjTranspose_constrainedMinimizer hG, constrainedMinimizer,
      nonsing_inv_mul_cancel_right _ _ hS]
    simp only [Matrix.mul_assoc]
  rw [one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose_one_sub hS, h2,
    one_sub_constrainedMinimizer_mul_mul]
  abel

/-- `Hᴴ G⁻¹ H = (Q G Qᴴ)⁻¹`: the value of the form `G⁻¹` at the minimiser is the effective form
`(Q G Qᴴ)⁻¹`. -/
theorem conjTranspose_constrainedMinimizer_mul_inv_mul_constrainedMinimizer (hG : G.IsHermitian)
    (hGu : IsUnit G.det) (hS : IsUnit (Q * G * Qᴴ).det) :
    (constrainedMinimizer G Q)ᴴ * G⁻¹ * constrainedMinimizer G Q = (Q * G * Qᴴ)⁻¹ := by
  rw [conjTranspose_constrainedMinimizer hG, mul_nonsing_inv_cancel_right _ _ hGu, Matrix.mul_assoc,
    mul_constrainedMinimizer hS, Matrix.mul_one]

/-- `Hᴴ G⁻¹ (1 - H Q) = 0`: the range of `H` is `G⁻¹`-orthogonal to `ker Q`, so `H Q` is the
`G⁻¹`-orthogonal projection along `ker Q`. -/
theorem conjTranspose_constrainedMinimizer_mul_inv_mul_one_sub (hG : G.IsHermitian)
    (hGu : IsUnit G.det) (hS : IsUnit (Q * G * Qᴴ).det) :
    (constrainedMinimizer G Q)ᴴ * G⁻¹ * (1 - constrainedMinimizer G Q * Q) = 0 := by
  rw [conjTranspose_constrainedMinimizer hG, mul_nonsing_inv_cancel_right _ _ hGu, Matrix.mul_assoc,
    mul_one_sub_constrainedMinimizer_mul hS, Matrix.mul_zero]

/-- `(H Q)ᴴ G⁻¹ = G⁻¹ (H Q)`: `H Q` is self-adjoint for the inner product `G⁻¹`. -/
theorem conjTranspose_constrainedMinimizer_mul_mul_inv (hG : G.IsHermitian) (hGu : IsUnit G.det) :
    (constrainedMinimizer G Q * Q)ᴴ * G⁻¹ = G⁻¹ * (constrainedMinimizer G Q * Q) := by
  rw [conjTranspose_mul, Matrix.mul_assoc, conjTranspose_constrainedMinimizer hG,
    mul_nonsing_inv_cancel_right _ _ hGu, constrainedMinimizer,
    Matrix.mul_assoc (G * Qᴴ), Matrix.mul_assoc G, nonsing_inv_mul_cancel_left _ _ hGu,
    Matrix.mul_assoc]

/-- **The Pythagorean splitting of the form `G⁻¹`.**
`G⁻¹ = Qᴴ (Q G Qᴴ)⁻¹ Q + (1 - H Q)ᴴ G⁻¹ (1 - H Q)`. -/
theorem conjTranspose_mul_inv_mul_add_conjTranspose_mul_inv_mul (hG : G.IsHermitian) (hGu : IsUnit
    G.det)
    (hS : IsUnit (Q * G * Qᴴ).det) :
    Qᴴ * (Q * G * Qᴴ)⁻¹ * Q +
      (1 - constrainedMinimizer G Q * Q)ᴴ * G⁻¹ * (1 - constrainedMinimizer G Q * Q) = G⁻¹ := by
  set H := constrainedMinimizer G Q
  set P := H * Q
  have hP : Pᴴ * G⁻¹ * P = Qᴴ * (Q * G * Qᴴ)⁻¹ * Q := by
    rw [conjTranspose_mul, show Qᴴ * Hᴴ * G⁻¹ * (H * Q) = Qᴴ * (Hᴴ * G⁻¹ * H) * Q by
      simp only [Matrix.mul_assoc],
        conjTranspose_constrainedMinimizer_mul_inv_mul_constrainedMinimizer
      hG hGu hS]
  have hX : Pᴴ * G⁻¹ * (1 - P) = 0 := by
    rw [conjTranspose_mul, show Qᴴ * Hᴴ * G⁻¹ * (1 - P) = Qᴴ * (Hᴴ * G⁻¹ * (1 - H * Q)) by
      simp only [P, Matrix.mul_assoc], conjTranspose_constrainedMinimizer_mul_inv_mul_one_sub hG hGu
      hS, Matrix.mul_zero]
  have hX' : (1 - P)ᴴ * G⁻¹ * P = 0 := by
    have h := congrArg conjTranspose hX
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, hG.eq,
      conjTranspose_zero, ← Matrix.mul_assoc] at h
  calc Qᴴ * (Q * G * Qᴴ)⁻¹ * Q + (1 - P)ᴴ * G⁻¹ * (1 - P)
      = Pᴴ * G⁻¹ * P + Pᴴ * G⁻¹ * (1 - P) + (1 - P)ᴴ * G⁻¹ * P + (1 - P)ᴴ * G⁻¹ * (1 - P) := by
        rw [hP, hX, hX', add_zero, add_zero]
    _ = (P + (1 - P))ᴴ * G⁻¹ * (P + (1 - P)) := by
        rw [conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        abel
    _ = G⁻¹ := by rw [add_sub_cancel, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **The Pythagorean splitting of the quadratic form `G⁻¹`.** For every `x`,
`xᴴ G⁻¹ x = (Q x)ᴴ (Q G Qᴴ)⁻¹ (Q x) + (x - H Q x)ᴴ G⁻¹ (x - H Q x)`. On the constraint set
`Q x = b` the first summand is the constant `bᴴ (Q G Qᴴ)⁻¹ b`. -/
theorem dotProduct_mulVec_inv_eq_add (hG : G.IsHermitian) (hGu : IsUnit G.det)
    (hS : IsUnit (Q * G * Qᴴ).det) (x : ι → K) :
    star x ⬝ᵥ G⁻¹ *ᵥ x = star (Q *ᵥ x) ⬝ᵥ (Q * G * Qᴴ)⁻¹ *ᵥ (Q *ᵥ x) +
      star (x - constrainedMinimizer G Q *ᵥ (Q *ᵥ x)) ⬝ᵥ
        G⁻¹ *ᵥ (x - constrainedMinimizer G Q *ᵥ (Q *ᵥ x)) := by
  have hres : x - constrainedMinimizer G Q *ᵥ (Q *ᵥ x) =
      (1 - constrainedMinimizer G Q * Q) *ᵥ x := by
    rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have hκ (A : Matrix κ ι K) (B : Matrix κ κ K) (y : ι → K) :
      star (A *ᵥ y) ⬝ᵥ B *ᵥ (A *ᵥ y) = star y ⬝ᵥ (Aᴴ * B * A) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star y), vecMul_conjTranspose,
      star_star]
  have hι (A : Matrix ι ι K) (B : Matrix ι ι K) (y : ι → K) :
      star (A *ᵥ y) ⬝ᵥ B *ᵥ (A *ᵥ y) = star y ⬝ᵥ (Aᴴ * B * A) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star y), vecMul_conjTranspose,
      star_star]
  rw [hres, hκ, hι, ← dotProduct_add, ← add_mulVec,
    conjTranspose_mul_inv_mul_add_conjTranspose_mul_inv_mul hG hGu hS]

/-- **Uniqueness of the constrained minimiser** (the Lagrange condition). If `Q X = 1` and
`G⁻¹ X = Qᴴ Y` for some multiplier `Y`, then `X = H`. -/
theorem eq_constrainedMinimizer_of_mul_eq_one (hGu : IsUnit G.det)
    {X : Matrix ι κ K} {Y : Matrix κ κ K} (hQX : Q * X = 1) (hX : G⁻¹ * X = Qᴴ * Y) :
    X = constrainedMinimizer G Q := by
  have hX' : X = G * Qᴴ * Y := by
    rw [Matrix.mul_assoc, ← hX, mul_nonsing_inv_cancel_left _ _ hGu]
  rw [hX', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at hQX
  rw [hX', constrainedMinimizer, inv_eq_right_inv hQX]

/-- **The push-through identity** `(M + a QᴴQ)⁻¹ Qᴴ = M⁻¹ Qᴴ (1 + a Q M⁻¹ Qᴴ)⁻¹`. Applying `Q`
gives `Q (M + a QᴴQ)⁻¹ Qᴴ = Q M⁻¹ Qᴴ (1 + a Q M⁻¹ Qᴴ)⁻¹`, i.e. `a⁻¹ (φ - 1) φ⁻¹` with
`φ = 1 + a Q M⁻¹ Qᴴ`. -/
theorem inv_add_smul_mul_conjTranspose_eq_mul_inv {M : Matrix ι ι K} (a : K) (hM : IsUnit M.det)
    (hM' : IsUnit (M + a • (Qᴴ * Q)).det) (hφ : IsUnit (1 + a • (Q * M⁻¹ * Qᴴ)).det) :
    (M + a • (Qᴴ * Q))⁻¹ * Qᴴ = M⁻¹ * Qᴴ * (1 + a • (Q * M⁻¹ * Qᴴ))⁻¹ := by
  have h := inv_add_smul_mul_conjTranspose_eq M Q (a := 0) (b := a)
    (by simpa only [zero_smul, add_zero] using hM) hM'
  simp only [zero_smul, add_zero, sub_zero] at h
  rw [h, Matrix.mul_assoc, mul_nonsing_inv _ hφ, Matrix.mul_one]

/-- The minimiser of the form `M + a QᴴQ` is `M⁻¹ Qᴴ (Q M⁻¹ Qᴴ)⁻¹` written through
`(M + a QᴴQ)⁻¹`: `H = (M + a QᴴQ)⁻¹ Qᴴ ((Q M⁻¹ Qᴴ)⁻¹ + a)`. -/
theorem constrainedMinimizer_inv_eq_inv_add_smul_mul {M : Matrix ι ι K} (a : K)
    (hM : IsUnit M.det) (hS : IsUnit (Q * M⁻¹ * Qᴴ).det) (hM' : IsUnit (M + a • (Qᴴ * Q)).det) :
    constrainedMinimizer M⁻¹ Q =
      (M + a • (Qᴴ * Q))⁻¹ * (Qᴴ * ((Q * M⁻¹ * Qᴴ)⁻¹ + a • 1)) := by
  have hMH : M * constrainedMinimizer M⁻¹ Q = Qᴴ * (Q * M⁻¹ * Qᴴ)⁻¹ := by
    rw [constrainedMinimizer]
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ hM]
  have hM'H : (M + a • (Qᴴ * Q)) * constrainedMinimizer M⁻¹ Q =
      Qᴴ * ((Q * M⁻¹ * Qᴴ)⁻¹ + a • 1) := by
    rw [Matrix.add_mul, hMH, Matrix.smul_mul, Matrix.mul_assoc Qᴴ Q,
      mul_constrainedMinimizer hS, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [← hM'H, nonsing_inv_mul_cancel_left _ _ hM']

/-- **Adding `a QᴴQ` shifts the effective form by `a`:**
`(Q (M + a QᴴQ)⁻¹ Qᴴ)⁻¹ = (Q M⁻¹ Qᴴ)⁻¹ + a`. On `{Q x = b}` the two forms differ by the
constant `a (star b ⬝ᵥ b)`. -/
theorem inv_mul_inv_add_smul_mul_conjTranspose_eq {M : Matrix ι ι K} (a : K) (hM : IsUnit M.det)
    (hS : IsUnit (Q * M⁻¹ * Qᴴ).det) (hM' : IsUnit (M + a • (Qᴴ * Q)).det) :
    (Q * (M + a • (Qᴴ * Q))⁻¹ * Qᴴ)⁻¹ = (Q * M⁻¹ * Qᴴ)⁻¹ + a • 1 := by
  refine inv_eq_right_inv ?_
  have h := mul_constrainedMinimizer hS
  rw [constrainedMinimizer_inv_eq_inv_add_smul_mul a hM hS hM'] at h
  simpa only [Matrix.mul_assoc] using h

/-- **Adding `a QᴴQ` to the form does not move the constrained minimiser.** -/
theorem constrainedMinimizer_inv_add_smul {M : Matrix ι ι K} (a : K) (hM : IsUnit M.det)
    (hS : IsUnit (Q * M⁻¹ * Qᴴ).det) (hM' : IsUnit (M + a • (Qᴴ * Q)).det) :
    constrainedMinimizer (M + a • (Qᴴ * Q))⁻¹ Q = constrainedMinimizer M⁻¹ Q := by
  rw [constrainedMinimizer_inv_eq_inv_add_smul_mul a hM hS hM']
  conv_lhs => rw [constrainedMinimizer]
  rw [inv_mul_inv_add_smul_mul_conjTranspose_eq a hM hS hM', Matrix.mul_assoc]

/-- **The form applied to its constrained minimiser**: `M H = Qᴴ (Q M⁻¹ Qᴴ)⁻¹` for
`H = constrainedMinimizer M⁻¹ Q`. -/
theorem mul_constrainedMinimizer_inv {M : Matrix ι ι K} (hM : IsUnit M.det) :
    M * constrainedMinimizer M⁻¹ Q = Qᴴ * (Q * M⁻¹ * Qᴴ)⁻¹ := by
  rw [constrainedMinimizer]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ hM]

/-- **A part of the form on the constrained minimiser** (T. Bałaban, CMP 102 (1985), 277, (87),
(137); the research note RS6 (4.11)): if `M = Δ + K + Qᴴ W Q` and the gauge-fixing part vanishes
on the minimiser, `K H = 0`, `H = M⁻¹ Qᴴ (Q M⁻¹ Qᴴ)⁻¹`, then `Δ H = Qᴴ ((Q M⁻¹ Qᴴ)⁻¹ - W)`; for a
scalar weight `W = a • 1` this is `Qᴴ (Q M⁻¹ Qᴴ)⁻¹ - a Qᴴ`. So `Δ H` is the coarse kernel
`(Q M⁻¹ Qᴴ)⁻¹ - W` read back by `Qᴴ`: it needs no estimate of `Δ` applied to `M⁻¹`. -/
theorem mul_constrainedMinimizer_inv_eq_of_eq_add {Δ Kg M : Matrix ι ι K} {W : Matrix κ κ K}
    (hM : IsUnit M.det) (hS : IsUnit (Q * M⁻¹ * Qᴴ).det) (hMeq : M = Δ + Kg + Qᴴ * W * Q)
    (hK : Kg * constrainedMinimizer M⁻¹ Q = 0) :
    Δ * constrainedMinimizer M⁻¹ Q = Qᴴ * ((Q * M⁻¹ * Qᴴ)⁻¹ - W) := by
  have e : Δ = M - Kg - Qᴴ * W * Q := by rw [hMeq]; abel
  rw [e, Matrix.sub_mul, Matrix.sub_mul, hK, sub_zero, mul_constrainedMinimizer_inv hM,
    Matrix.mul_assoc (Qᴴ * W) Q, mul_constrainedMinimizer hS, Matrix.mul_one, Matrix.mul_sub]

variable {π : Type*} [Fintype π] in
/-- **The effective form of the degenerate form `‖D x‖²` on the values of `T`**:
`(T (Dᴴ D + Tᴴ T)⁻¹ Tᴴ)⁻¹ - 1`. If `ker D ∩ ker T = 0` and `T` has independent rows, then
`star b ⬝ᵥ effectiveForm D T *ᵥ b` is the least value of `‖D x‖²` on `{x | T x = b}`
(`Matrix.isLeast_dotProduct_mulVec_effectiveForm`), attained only at
`constrainedMinimizer (Dᴴ D + Tᴴ T)⁻¹ T *ᵥ b`; any `a > 0` in place of `1` gives the same form
(`Matrix.effectiveForm_eq_inv_sub_smul`). -/
noncomputable def effectiveForm (D : Matrix π ι K) (T : Matrix κ ι K) : Matrix κ κ K :=
  (T * (Dᴴ * D + Tᴴ * T)⁻¹ * Tᴴ)⁻¹ - 1

section TrivialStar

variable [TrivialStar K]

/-- The transpose specialisation over a ring with trivial star. -/
theorem one_sub_constrainedMinimizer_mul_mul_mul_transpose (hS : IsUnit (Q * G * Qᵀ).det) :
    (1 - constrainedMinimizer G Q * Q) * G * Qᵀ = 0 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose (Q := Q) (G := G)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hS))

omit [DecidableEq ι] in
/-- The transpose specialisation over a ring with trivial star. -/
theorem transpose_constrainedMinimizer (hG : G.IsSymm) :
    (constrainedMinimizer G Q)ᵀ = (Q * G * Qᵀ)⁻¹ * Q * G := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (conjTranspose_constrainedMinimizer (Q := Q) (G := G)
      (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.eq))

/-- The transpose specialisation over a ring with trivial star. -/
theorem mul_mul_transpose_one_sub_constrainedMinimizer_mul (hG : G.IsSymm)
    (hS : IsUnit (Q * G * Qᵀ).det) :
    Q * G * (1 - constrainedMinimizer G Q * Q)ᵀ = 0 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (mul_mul_conjTranspose_one_sub_constrainedMinimizer_mul (Q := Q) (G := G)
      (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.eq)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hS))

/-- The transpose specialisation over a ring with trivial star. -/
theorem one_sub_constrainedMinimizer_mul_mul_mul_transpose_one_sub
    (hS : IsUnit (Q * G * Qᵀ).det) :
    (1 - constrainedMinimizer G Q * Q) * G * (1 - constrainedMinimizer G Q * Q)ᵀ =
      (1 - constrainedMinimizer G Q * Q) * G := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose_one_sub (Q := Q) (G := G)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hS))

/-- The transpose specialisation over a ring with trivial star. -/
theorem constrainedMinimizer_mul_mul_transpose_add (hG : G.IsSymm)
    (hS : IsUnit (Q * G * Qᵀ).det) :
    constrainedMinimizer G Q * (Q * G * Qᵀ) * (constrainedMinimizer G Q)ᵀ +
      (1 - constrainedMinimizer G Q * Q) * G * (1 - constrainedMinimizer G Q * Q)ᵀ = G := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (constrainedMinimizer_mul_mul_conjTranspose_add (Q := Q) (G := G)
      (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.eq)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hS))

/-- The transpose specialisation over a ring with trivial star. -/
theorem transpose_constrainedMinimizer_mul_inv_mul_constrainedMinimizer (hG : G.IsSymm)
    (hGu : IsUnit G.det) (hS : IsUnit (Q * G * Qᵀ).det) :
    (constrainedMinimizer G Q)ᵀ * G⁻¹ * constrainedMinimizer G Q = (Q * G * Qᵀ)⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (conjTranspose_constrainedMinimizer_mul_inv_mul_constrainedMinimizer (Q := Q) (G := G)
      (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.eq)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hGu)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hS))

/-- The transpose specialisation over a ring with trivial star. -/
theorem transpose_constrainedMinimizer_mul_inv_mul_one_sub (hG : G.IsSymm)
    (hGu : IsUnit G.det) (hS : IsUnit (Q * G * Qᵀ).det) :
    (constrainedMinimizer G Q)ᵀ * G⁻¹ * (1 - constrainedMinimizer G Q * Q) = 0 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (conjTranspose_constrainedMinimizer_mul_inv_mul_one_sub (Q := Q) (G := G)
      (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.eq)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hGu)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hS))

/-- The transpose specialisation over a ring with trivial star. -/
theorem transpose_constrainedMinimizer_mul_mul_inv (hG : G.IsSymm) (hGu : IsUnit G.det) :
    (constrainedMinimizer G Q * Q)ᵀ * G⁻¹ = G⁻¹ * (constrainedMinimizer G Q * Q) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (conjTranspose_constrainedMinimizer_mul_mul_inv (Q := Q) (G := G)
      (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.eq)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hGu))

/-- The transpose specialisation over a ring with trivial star. -/
theorem transpose_mul_inv_mul_add_transpose_mul_inv_mul (hG : G.IsSymm) (hGu : IsUnit G.det)
    (hS : IsUnit (Q * G * Qᵀ).det) :
    Qᵀ * (Q * G * Qᵀ)⁻¹ * Q +
      (1 - constrainedMinimizer G Q * Q)ᵀ * G⁻¹ * (1 - constrainedMinimizer G Q * Q) = G⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (conjTranspose_mul_inv_mul_add_conjTranspose_mul_inv_mul (Q := Q) (G := G)
      (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.eq)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hGu)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hS))

/-- The transpose specialisation over a ring with trivial star. -/
theorem inv_add_smul_mul_transpose_eq {M : Matrix ι ι K} (a : K) (hM : IsUnit M.det)
    (hM' : IsUnit (M + a • (Qᵀ * Q)).det) (hφ : IsUnit (1 + a • (Q * M⁻¹ * Qᵀ)).det) :
    (M + a • (Qᵀ * Q))⁻¹ * Qᵀ = M⁻¹ * Qᵀ * (1 + a • (Q * M⁻¹ * Qᵀ))⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (inv_add_smul_mul_conjTranspose_eq_mul_inv (Q := Q) (M := M)
      a
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hM)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hM')
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hφ))

/-- The transpose specialisation over a ring with trivial star. -/
theorem inv_mul_inv_add_smul_mul_transpose_eq {M : Matrix ι ι K} (a : K) (hM : IsUnit M.det)
    (hS : IsUnit (Q * M⁻¹ * Qᵀ).det) (hM' : IsUnit (M + a • (Qᵀ * Q)).det) :
    (Q * (M + a • (Qᵀ * Q))⁻¹ * Qᵀ)⁻¹ = (Q * M⁻¹ * Qᵀ)⁻¹ + a • 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (inv_mul_inv_add_smul_mul_conjTranspose_eq (Q := Q) (M := M)
      a
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hM)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hS)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hM'))

end TrivialStar

end CommRing

section RCLike

variable [RCLike K]

variable {G M : Matrix ι ι K} {Q : Matrix κ ι K}

variable [DecidableEq ι]

/-- A Hermitian positive definite covariance gives an invertible coarse covariance. -/
theorem PosDef.isUnit_det_mul_inv_mul_conjTranspose (hM : M.PosDef)
    (hQ : Function.Injective Q.vecMul) : IsUnit (Q * M⁻¹ * Qᴴ).det :=
  (hM.inv.mul_mul_conjTranspose_same hQ).isUnit.map detMonoidHom

/-- On `{x | Q x = b}`, `xᴴ M x = bᴴ (Q M⁻¹ Qᴴ)⁻¹ b + (x - H b)ᴴ M (x - H b)` with
`H = constrainedMinimizer M⁻¹ Q`. -/
theorem PosDef.dotProduct_mulVec_eq_add (hM : M.PosDef) (hQ : Function.Injective Q.vecMul)
    {b : κ → K} {x : ι → K} (hx : Q *ᵥ x = b) :
    star x ⬝ᵥ M *ᵥ x = star b ⬝ᵥ (Q * M⁻¹ * Qᴴ)⁻¹ *ᵥ b +
      star (x - constrainedMinimizer M⁻¹ Q *ᵥ b) ⬝ᵥ M *ᵥ (x - constrainedMinimizer M⁻¹ Q *ᵥ b) := by
  have hMu : IsUnit M.det := (hM.isUnit.map detMonoidHom)
  have h := dotProduct_mulVec_inv_eq_add hM.inv.isHermitian (isUnit_nonsing_inv_det _ hMu)
    (hM.isUnit_det_mul_inv_mul_conjTranspose hQ) x
  rwa [nonsing_inv_nonsing_inv _ hMu, hx] at h

/-- **The constrained minimum.** For `M` positive definite and `Q` with linearly independent
rows, the least value of `star x ⬝ᵥ M *ᵥ x` on `{x | Q x = b}` is `bᴴ (Q M⁻¹ Qᴴ)⁻¹ *ᵥ b`, attained
at `constrainedMinimizer M⁻¹ Q *ᵥ b`. -/
theorem PosDef.isLeast_dotProduct_mulVec_image (hM : M.PosDef)
    (hQ : Function.Injective Q.vecMul) (b : κ → K) :
    IsLeast ((fun x ↦ star x ⬝ᵥ M *ᵥ x) '' {x | Q *ᵥ x = b}) (star b ⬝ᵥ (Q * M⁻¹ * Qᴴ)⁻¹ *ᵥ b) := by
  have hb : Q *ᵥ (constrainedMinimizer M⁻¹ Q *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_conjTranspose hQ) b
  refine ⟨⟨constrainedMinimizer M⁻¹ Q *ᵥ b, hb, ?_⟩, ?_⟩
  · dsimp only
    rw [hM.dotProduct_mulVec_eq_add hQ hb, sub_self, star_zero, zero_dotProduct, add_zero]
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hM.dotProduct_mulVec_eq_add hQ hx, le_add_iff_nonneg_right]
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg (x - constrainedMinimizer M⁻¹ Q *ᵥ b)

/-- **Uniqueness of the constrained minimiser.** On `{x | Q x = b}`, the value
`bᴴ (Q M⁻¹ Qᴴ)⁻¹ *ᵥ b` is attained only at `constrainedMinimizer M⁻¹ Q *ᵥ b`. -/
theorem PosDef.dotProduct_mulVec_eq_iff (hM : M.PosDef) (hQ : Function.Injective Q.vecMul)
    {b : κ → K} {x : ι → K} (hx : Q *ᵥ x = b) :
    star x ⬝ᵥ M *ᵥ x = star b ⬝ᵥ (Q * M⁻¹ * Qᴴ)⁻¹ *ᵥ b ↔ x = constrainedMinimizer M⁻¹ Q *ᵥ b := by
  rw [hM.dotProduct_mulVec_eq_add hQ hx, add_eq_left]
  constructor
  · intro h
    by_contra hne
    have := hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    exact this.ne' h
  · intro h
    simp [h]

/-- **The constrained covariance is bounded by the inverse coupling.** If `M - a QᴴQ` is positive
semidefinite with `a > 0` (for instance `M = M₀ + a QᴴQ` with `M₀ ≥ 0`), then `Q M⁻¹ Qᴴ ≤ a⁻¹` in
the positive semidefinite order. -/
theorem PosDef.posSemidef_inv_smul_one_sub (hM : M.PosDef) {a : K} (ha : 0 < a)
    (h : (M - a • (Qᴴ * Q)).PosSemidef) :
    (a⁻¹ • (1 : Matrix κ κ K) - Q * M⁻¹ * Qᴴ).PosSemidef := by
  have hMu : IsUnit M.det := (hM.isUnit.map detMonoidHom)
  have haStar : star a = a := (IsSelfAdjoint.of_nonneg ha.le).star_eq
  have hS : (Q * M⁻¹ * Qᴴ).IsHermitian :=
    isHermitian_mul_mul_conjTranspose Q hM.inv.isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun b ↦ ?_
  · have hId : (a⁻¹ • (1 : Matrix κ κ K)).IsHermitian := by
      simp [IsHermitian, haStar]
    exact hId.sub hS
  set x := M⁻¹ *ᵥ (Qᴴ *ᵥ b)
  set y := Q *ᵥ x
  have hMx : M *ᵥ x = Qᴴ *ᵥ b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec]
  have hSb : (Q * M⁻¹ * Qᴴ) *ᵥ b = y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hyb : star y ⬝ᵥ b = star b ⬝ᵥ y := by
    calc star y ⬝ᵥ b = star (star b ⬝ᵥ y) := star_dotProduct _ _
      _ = star b ⬝ᵥ y := by
        rw [← hSb]
        exact hS.star_dotProduct_mulVec_comm b b
  have hxMx : star x ⬝ᵥ M *ᵥ x = star y ⬝ᵥ b := by
    rw [hMx, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  have hkey : a * (star y ⬝ᵥ y) ≤ star y ⬝ᵥ b := by
    have h0 := h.dotProduct_mulVec_nonneg x
    simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      smul_eq_mul, hxMx] at h0
    rw [← mulVec_mulVec, dotProduct_mulVec (star x) Qᴴ,
      vecMul_conjTranspose, star_star] at h0
    exact sub_nonneg.mp h0
  have hsq := dotProduct_star_self_nonneg (b - a • y)
  have hexp : star (b - a • y) ⬝ᵥ (b - a • y) =
      star b ⬝ᵥ b - 2 * a * (star y ⬝ᵥ b) + a ^ 2 * (star y ⬝ᵥ y) := by
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, haStar, ← hyb]
    ring
  rw [hexp] at hsq
  have htotal := add_nonneg (mul_nonneg (inv_pos.mpr ha).le hsq) (sub_nonneg.mpr hkey)
  rw [sub_mulVec, smul_mulVec, one_mulVec, hSb, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, ← hyb]
  convert htotal using 1
  field_simp
  ring

/-- **Inversion is antitone on positive definite matrices**: if `B - A` is positive semidefinite,
so is `A⁻¹ - B⁻¹`. The difference is the sum of the congruences of `A` by `A⁻¹ - B⁻¹` and of
`B - A` by `B⁻¹`. -/
theorem PosDef.posSemidef_inv_sub_inv {A B : Matrix ι ι K} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have h := (hA.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹)).add
    (hAB.conjTranspose_mul_mul_same B⁻¹)
  convert h using 1
  simp only [conjTranspose_sub, hA.inv.isHermitian.eq, hB.inv.isHermitian.eq,
    Matrix.sub_mul, Matrix.mul_sub,
    mul_nonsing_inv_cancel_right _ _ (hA.isUnit.map detMonoidHom),
    nonsing_inv_mul _ (hB.isUnit.map detMonoidHom)]
  simp only [nonsing_inv_mul _ (hA.isUnit.map detMonoidHom), Matrix.one_mul]
  abel

end RCLike

section Degenerate

variable [RCLike K]

/-! ### Degenerate forms `‖D x‖²`

The form `x ↦ ‖D x‖²` may vanish on a subspace (gauge directions). If `ker D ∩ ker T = 0` it is
positive definite on every fibre `{x | T x = b}`, and the constrained minimisation reduces to the
positive definite case through `Dᴴ D + a Tᴴ T`, `a > 0`, which agrees with `Dᴴ D + a ‖b‖²` on
the fibre. -/

variable {π ρ : Type*} [Fintype π] [Fintype ρ] [DecidableEq ρ] [DecidableEq ι]
  {D : Matrix π ι K} {T : Matrix κ ι K}

omit [DecidableEq κ] [DecidableEq ι] in
/-- `xᴴ (Dᴴ D + a Tᴴ T) x = ‖D x‖² + a ‖T x‖²`. -/
theorem dotProduct_conjTranspose_mul_add_smul_conjTranspose_mul_mulVec (a : K) (x : ι → K) :
    star x ⬝ᵥ (Dᴴ * D + a • (Tᴴ * T)) *ᵥ x = star (D *ᵥ x) ⬝ᵥ (D *ᵥ x) + a * (star (T *ᵥ x) ⬝ᵥ (T
      *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec (star x) Dᴴ, dotProduct_mulVec (star x) Tᴴ,
      vecMul_conjTranspose,
    vecMul_conjTranspose, star_star]

omit [DecidableEq κ] [DecidableEq ι] in
/-- If `ker D ∩ ker T = 0` and `a > 0`, then `Dᴴ D + a Tᴴ T` is positive definite. -/
theorem posDef_conjTranspose_mul_add_smul_conjTranspose_mul
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) {a : K} (ha : 0 < a) :
    (Dᴴ * D + a • (Tᴴ * T)).PosDef := by
  have haStar : star a = a := (IsSelfAdjoint.of_nonneg ha.le).star_eq
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · simp only [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_conjTranspose, haStar]
  · rw [dotProduct_conjTranspose_mul_add_smul_conjTranspose_mul_mulVec]
    have hD := dotProduct_star_self_nonneg (D *ᵥ x)
    have hT := dotProduct_star_self_nonneg (T *ᵥ x)
    refine lt_of_le_of_ne (add_nonneg hD (mul_nonneg ha.le hT)) fun hzero ↦ ?_
    have h0 := (add_eq_zero_iff_of_nonneg hD (mul_nonneg ha.le hT)).mp hzero.symm
    exact hx (hDT x (dotProduct_star_self_eq_zero.mp h0.1)
      (dotProduct_star_self_eq_zero.mp ((mul_eq_zero.mp h0.2).resolve_left ha.ne')))

omit [DecidableEq κ] [DecidableEq ι] in
/-- If `ker D ∩ ker T = 0`, then `Dᴴ D + Tᴴ T` is positive definite. -/
theorem posDef_conjTranspose_mul_add_conjTranspose_mul (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x =
    0) :
    (Dᴴ * D + Tᴴ * T).PosDef := by
  simpa using posDef_conjTranspose_mul_add_smul_conjTranspose_mul hDT one_pos

/-- **The effective form does not depend on the auxiliary coupling**: for every `a > 0`,
`effectiveForm D T = (T (Dᴴ D + a Tᴴ T)⁻¹ Tᴴ)⁻¹ - a`. -/
theorem effectiveForm_eq_inv_sub_smul (hT : Function.Injective T.vecMul)
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) {a : K} (ha : 0 < a) :
    effectiveForm D T = (T * (Dᴴ * D + a • (Tᴴ * T))⁻¹ * Tᴴ)⁻¹ - a • 1 := by
  have hM := posDef_conjTranspose_mul_add_conjTranspose_mul hDT
  have hMa := posDef_conjTranspose_mul_add_smul_conjTranspose_mul hDT ha
  have hsum : Dᴴ * D + Tᴴ * T + (a - 1) • (Tᴴ * T) = Dᴴ * D + a • (Tᴴ * T) := by
    rw [sub_smul, one_smul]; abel
  have hshift := inv_mul_inv_add_smul_mul_conjTranspose_eq (Q := T) (a - 1) (hM.isUnit.map
    detMonoidHom)
    (hM.isUnit_det_mul_inv_mul_conjTranspose hT) (by rw [hsum]; exact (hMa.isUnit.map detMonoidHom))
  rw [hsum] at hshift
  rw [effectiveForm, hshift, sub_smul, one_smul]
  abel

/-- **The Pythagorean splitting of a degenerate form on a fibre.** If `ker D ∩ ker T = 0`, `T`
has independent rows and `T x = b`, then `‖D x‖² = bᴴ E b + ‖D (x - H b)‖²` with
`E = effectiveForm D T` and `H = constrainedMinimizer (Dᴴ D + Tᴴ T)⁻¹ T`. -/
theorem dotProduct_mulVec_self_eq_add (hT : Function.Injective T.vecMul)
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) {b : κ → K} {x : ι → K} (hx : T *ᵥ x = b) :
    star (D *ᵥ x) ⬝ᵥ (D *ᵥ x) = star b ⬝ᵥ effectiveForm D T *ᵥ b +
      star (D *ᵥ (x - constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T *ᵥ b)) ⬝ᵥ
        (D *ᵥ (x - constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T *ᵥ b)) := by
  have hM := posDef_conjTranspose_mul_add_conjTranspose_mul hDT
  have h := hM.dotProduct_mulVec_eq_add hT hx
  have hHb : T *ᵥ (constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_conjTranspose hT) b
  have hform := dotProduct_conjTranspose_mul_add_smul_conjTranspose_mul_mulVec (D := D) (T := T) 1
  simp only [one_smul, one_mul] at hform
  rw [hform, hform, mulVec_sub T, hx, hHb, sub_self, star_zero, zero_dotProduct, add_zero] at h
  rw [effectiveForm, sub_mulVec, one_mulVec, dotProduct_sub]
  linear_combination h

/-- **The constrained minimum of a degenerate form.** If `ker D ∩ ker T = 0` and `T` has
independent rows, the least value of `‖D x‖²` on `{x | T x = b}` is `bᴴ (effectiveForm D T) b`. -/
theorem isLeast_dotProduct_mulVec_effectiveForm (hT : Function.Injective T.vecMul)
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) (b : κ → K) :
    IsLeast ((fun x ↦ star (D *ᵥ x) ⬝ᵥ (D *ᵥ x)) '' {x | T *ᵥ x = b})
      (star b ⬝ᵥ effectiveForm D T *ᵥ b) := by
  have hM := posDef_conjTranspose_mul_add_conjTranspose_mul hDT
  have hHb : T *ᵥ (constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_conjTranspose hT) b
  refine ⟨⟨_, hHb, ?_⟩, ?_⟩
  · dsimp only
    rw [dotProduct_mulVec_self_eq_add hT hDT hHb, sub_self, mulVec_zero, star_zero, zero_dotProduct,
      add_zero]
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [dotProduct_mulVec_self_eq_add hT hDT hx, le_add_iff_nonneg_right]
    exact dotProduct_star_self_nonneg (D *ᵥ (x - constrainedMinimizer
      (Dᴴ * D + Tᴴ * T)⁻¹ T *ᵥ b))

/-- On `{x | T x = b}` the value `bᴴ (effectiveForm D T) b` is attained only at the minimiser. -/
theorem dotProduct_mulVec_self_eq_iff (hT : Function.Injective T.vecMul)
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) {b : κ → K} {x : ι → K} (hx : T *ᵥ x = b) :
    star (D *ᵥ x) ⬝ᵥ (D *ᵥ x) = star b ⬝ᵥ effectiveForm D T *ᵥ b ↔
      x = constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T *ᵥ b := by
  have hM := posDef_conjTranspose_mul_add_conjTranspose_mul hDT
  have hHb : T *ᵥ (constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_conjTranspose hT) b
  rw [dotProduct_mulVec_self_eq_add hT hDT hx, add_eq_left, dotProduct_star_self_eq_zero]
  constructor
  · intro h
    rw [← sub_eq_zero]
    exact hDT _ h (by rw [mulVec_sub, hx, hHb, sub_self])
  · intro h
    rw [h, sub_self, mulVec_zero]

/-- The effective form is the value of `‖D ·‖²` at the minimiser:
`bᴴ (effectiveForm D T) b = ‖D (H b)‖²`. -/
theorem dotProduct_mulVec_effectiveForm (hT : Function.Injective T.vecMul)
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) (b : κ → K) :
    star b ⬝ᵥ effectiveForm D T *ᵥ b =
      star (D *ᵥ (constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T *ᵥ b)) ⬝ᵥ
        (D *ᵥ (constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T *ᵥ b)) := by
  have hM := posDef_conjTranspose_mul_add_conjTranspose_mul hDT
  have hHb : T *ᵥ (constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_conjTranspose hT) b
  exact ((dotProduct_mulVec_self_eq_iff hT hDT hHb).mpr rfl).symm

/-- The effective form is Hermitian. -/
theorem isHermitian_effectiveForm : (effectiveForm D T).IsHermitian := by
  rw [IsHermitian, effectiveForm, conjTranspose_sub, conjTranspose_one, conjTranspose_nonsing_inv,
    conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, conjTranspose_add,
      conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq κ] [DecidableEq ι] in
open scoped MatrixOrder in
/-- Hermitian matrices are determined by their quadratic forms. -/
theorem IsHermitian.ext_of_dotProduct_mulVec {A B : Matrix ι ι K}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ x, star x ⬝ᵥ A *ᵥ x = star x ⬝ᵥ B *ᵥ x) : A = B := by
  apply le_antisymm
  · exact PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) fun x ↦ by
      simp only [sub_mulVec, dotProduct_sub, h, sub_self, le_refl]
  · exact PosSemidef.of_dotProduct_mulVec_nonneg (hA.sub hB) fun x ↦ by
      simp only [sub_mulVec, dotProduct_sub, h, sub_self, le_refl]

/-- **The tower property of effective forms.** Minimising `‖D x‖²` on `{x | S (T x) = c}` is
minimising first on the fibres of `T` and then the effective form over `{b | S b = c}`:
`effectiveForm D (S T) = effectiveForm (D H) S` with `H = constrainedMinimizer (Dᴴ D + Tᴴ T)⁻¹ T`,
provided `T`, `S` have independent rows and `ker D ∩ ker (S T) = 0`. -/
theorem effectiveForm_mul (hT : Function.Injective T.vecMul) {S : Matrix ρ κ K}
    (hS : Function.Injective S.vecMul)
    (hDST : ∀ x, D *ᵥ x = 0 → (S * T) *ᵥ x = 0 → x = 0) :
    effectiveForm D (S * T) =
      effectiveForm (D * constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T) S := by
  set H := constrainedMinimizer (Dᴴ * D + Tᴴ * T)⁻¹ T
  have hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0 := fun x h₁ h₂ ↦
    hDST x h₁ (by rw [← mulVec_mulVec, h₂, mulVec_zero])
  have hM := posDef_conjTranspose_mul_add_conjTranspose_mul hDT
  have hTH : ∀ b, T *ᵥ (H *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_conjTranspose hT)
  have hST : Function.Injective (S * T).vecMul := by
    intro u v huv
    simp only [← vecMul_vecMul] at huv
    exact hS (hT huv)
  have hDHS : ∀ b, (D * H) *ᵥ b = 0 → S *ᵥ b = 0 → b = 0 := fun b h₁ h₂ ↦ by
    have hx := hDST (H *ᵥ b) (by rwa [mulVec_mulVec]) (by rw [← mulVec_mulVec, hTH, h₂])
    rw [← hTH b, hx, mulVec_zero]
  refine IsHermitian.ext_of_dotProduct_mulVec isHermitian_effectiveForm isHermitian_effectiveForm
    fun c ↦ ?_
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
    have hnn : 0 ≤ star (D *ᵥ (x - H *ᵥ (T *ᵥ x))) ⬝ᵥ (D *ᵥ (x - H *ᵥ (T *ᵥ x))) := by
      exact dotProduct_star_self_nonneg (D *ᵥ (x - H *ᵥ (T *ᵥ x)))
    calc star c ⬝ᵥ effectiveForm (D * H) S *ᵥ c
        ≤ star ((D * H) *ᵥ (T *ᵥ x)) ⬝ᵥ ((D * H) *ᵥ (T *ᵥ x)) := h₂.2 ⟨T *ᵥ x, hTx, rfl⟩
      _ ≤ star (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by
        rw [← mulVec_mulVec]
        exact (le_add_of_nonneg_right hnn).trans_eq hpyth.symm
      _ = star c ⬝ᵥ effectiveForm D (S * T) *ᵥ c := hval

end Degenerate

section GaugeFixed

variable [RCLike K]

/-! ### Gauge-fixed forms

Let `‖D x‖²` be a degenerate form, `Q` a constraint and `F` a *gauge-fixing map* such that every
value of `F` is the value of a *gauge direction*, `v ∈ ker D ∩ ker Q`:
`hF : ∀ x, ∃ v, D v = 0 ∧ Q v = 0 ∧ F v = F x`. For `a > 0` the gauge-fixed form is
`M = Dᴴ D + Fᴴ F + a Qᴴ Q`; when it is positive definite, `G = M⁻¹` is the propagator. Then the
minimiser `H b = G Qᴴ (Q G Qᴴ)⁻¹ b` of `xᴴ M x` on `{Q x = b}` lies in the gauge `F x = 0`, and
it minimises the degenerate form `‖D x‖²` on `{Q x = b}`, with minimum `bᴴ ((Q G Qᴴ)⁻¹ - a) b`:
the gauge-fixed problem computes the effective form of the degenerate one. -/

variable {π ρ : Type*} [Fintype π] [Fintype ρ] [DecidableEq ι] {D : Matrix π ι K}
  {F : Matrix ρ ι K} {Q : Matrix κ ι K} {a : K}

omit [DecidableEq κ] [DecidableEq ι] in
/-- `uᴴ (Dᴴ D + Fᴴ F + a Qᴴ Q) w = (D u) ⬝ (D w) + (F u) ⬝ (F w) + a (Q u) ⬝ (Q w)`. -/
theorem dotProduct_gaugeFixed_mulVec (u w : ι → K) :
    star u ⬝ᵥ (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)) *ᵥ w =
      star (D *ᵥ u) ⬝ᵥ (D *ᵥ w) + star (F *ᵥ u) ⬝ᵥ (F *ᵥ w) + a * (star (Q *ᵥ u) ⬝ᵥ (Q *ᵥ w)) := by
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u) Dᴴ,
    dotProduct_mulVec (star u) Fᴴ, dotProduct_mulVec (star u) Qᴴ, vecMul_conjTranspose,
      vecMul_conjTranspose,
    vecMul_conjTranspose, star_star]

omit [DecidableEq κ] in
/-- A gauge direction is recovered from its gauge-fixing value: `v = M⁻¹ Fᴴ F v` for
`v ∈ ker D ∩ ker Q`. -/
theorem eq_inv_mulVec_conjTranspose_mulVec (hM : (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)).PosDef)
    {v : ι → K} (hDv : D *ᵥ v = 0) (hQv : Q *ᵥ v = 0) :
    v = (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ *ᵥ (Fᴴ *ᵥ (F *ᵥ v)) := by
  have hMu : IsUnit (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)).det := (hM.isUnit.map detMonoidHom)
  have hMv : (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)) *ᵥ v = Fᴴ *ᵥ (F *ᵥ v) := by
    rw [add_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hDv, hQv, mulVec_zero, mulVec_zero, smul_zero, zero_add, add_zero]
  rw [← hMv, mulVec_mulVec, nonsing_inv_mul _ hMu, one_mulVec]

omit [DecidableEq κ] in
/-- **The propagator does not leave the gauge** (CMP 95 (1.95), `R ∂* G Q* = 0`): if every value
of `F` is attained by a gauge direction, then `F M⁻¹ Qᴴ = 0`. The stationarity of the minimiser
against the gauge directions in `ker Q` gives `F x ⊥ F v` for all of them. -/
theorem mul_inv_mul_conjTranspose_eq_zero (hM : (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)).PosDef)
    (hF : ∀ x, ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ F *ᵥ v = F *ᵥ x) :
    F * (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ * Qᴴ = 0 := by
  classical
  set M := Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)
  have hMu : IsUnit M.det := (hM.isUnit.map detMonoidHom)
  have key : ∀ c, F *ᵥ (M⁻¹ *ᵥ (Qᴴ *ᵥ c)) = 0 := fun c ↦ by
    set x := M⁻¹ *ᵥ (Qᴴ *ᵥ c)
    obtain ⟨v, hDv, hQv, hFv⟩ := hF x
    have hMx : M *ᵥ x = Qᴴ *ᵥ c := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec]
    have h := dotProduct_gaugeFixed_mulVec (D := D) (F := F) (Q := Q) (a := a) v x
    rw [hMx, hDv, hQv] at h
    simp only [star_zero, zero_dotProduct, mul_zero, zero_add, add_zero] at h
    rw [dotProduct_mulVec (star v), vecMul_conjTranspose, star_star, hQv,
      star_zero, zero_dotProduct, hFv] at h
    exact dotProduct_star_self_eq_zero.1 h.symm
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one] at this
  simpa [← Matrix.mul_assoc] using this

/-- The minimiser lies in the gauge: `F H = 0` for `H = constrainedMinimizer M⁻¹ Q`. -/
theorem mul_constrainedMinimizer_gaugeFixed (hM : (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)).PosDef)
    (hF : ∀ x, ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ F *ᵥ v = F *ᵥ x) :
    F * constrainedMinimizer (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ Q = 0 := by
  rw [constrainedMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_inv_mul_conjTranspose_eq_zero hM hF, Matrix.zero_mul]

/-- **The gauge-fixed minimiser solves the degenerate problem** (CMP 95 (1.47), (1.103)). If
`M = Dᴴ D + Fᴴ F + a Qᴴ Q` is positive definite, `a > 0`, `Q` has independent rows and every
value of `F` is attained by a gauge direction, then the least value of `‖D x‖²` on `{Q x = b}`
is `bᴴ ((Q M⁻¹ Qᴴ)⁻¹ - a) b`, attained at `H b = M⁻¹ Qᴴ (Q M⁻¹ Qᴴ)⁻¹ b`, and `F (H b) = 0`. -/
theorem isLeast_dotProduct_mulVec_gaugeFixed (hM : (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)).PosDef)
    (hQ : Function.Injective Q.vecMul)
    (hF : ∀ x, ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ F *ᵥ v = F *ᵥ x) (b : κ → K) :
    IsLeast ((fun x ↦ star (D *ᵥ x) ⬝ᵥ (D *ᵥ x)) '' {x | Q *ᵥ x = b})
      (star b ⬝ᵥ ((Q * (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ * Qᴴ)⁻¹ - a • 1) *ᵥ b) := by
  set M := Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)
  set H := constrainedMinimizer M⁻¹ Q
  have h := hM.isLeast_dotProduct_mulVec_image hQ b
  have hb : Q *ᵥ (H *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_conjTranspose hQ) b
  have hFH : F *ᵥ (H *ᵥ b) = 0 := by
    rw [mulVec_mulVec, mul_constrainedMinimizer_gaugeFixed hM hF, zero_mulVec]
  have hval : star b ⬝ᵥ ((Q * M⁻¹ * Qᴴ)⁻¹ - a • 1) *ᵥ b =
      star b ⬝ᵥ (Q * M⁻¹ * Qᴴ)⁻¹ *ᵥ b - a * (star b ⬝ᵥ b) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hval]
  refine ⟨⟨H *ᵥ b, hb, ?_⟩, ?_⟩
  · dsimp only
    have h₁ := dotProduct_gaugeFixed_mulVec (D := D) (F := F) (Q := Q) (a := a)
      (H *ᵥ b) (H *ᵥ b)
    have h₂ := (hM.dotProduct_mulVec_eq_iff hQ hb).2 rfl
    rw [hFH, hb, star_zero, zero_dotProduct, add_zero] at h₁
    exact (eq_sub_iff_add_eq).2 (h₁.symm.trans h₂)
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    obtain ⟨v, hDv, hQv, hFv⟩ := hF x
    have hx' : Q *ᵥ (x - v) = b := by rw [mulVec_sub, hx, hQv, sub_zero]
    have h₁ := h.2 ⟨x - v, hx', rfl⟩
    dsimp only at h₁
    have h₂ := dotProduct_gaugeFixed_mulVec (D := D) (F := F) (Q := Q) (a := a) (x - v) (x - v)
    rw [mulVec_sub D, hDv, sub_zero, mulVec_sub F, hFv, sub_self, star_zero, zero_dotProduct,
      add_zero,
      hx'] at h₂
    exact (sub_le_iff_le_add).2 (h₁.trans_eq h₂)

/-- **The orthogonal projection onto the gauge-fixed kernel** (CMP 95 (1.104)–(1.107)):
`P x = x - M⁻¹ Fᴴ F x - H Q x` satisfies `Q (P x) = 0`, `F (P x) = 0`, and `x - P x` is
`M`-orthogonal to every `y` with `Q y = 0`, `F y = 0`. -/
theorem gaugeFixed_projection (hM : (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)).PosDef)
    (hQ : Function.Injective Q.vecMul)
    (hF : ∀ x, ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ F *ᵥ v = F *ᵥ x) (x : ι → K) :
    Q *ᵥ (x - (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ *ᵥ (Fᴴ *ᵥ (F *ᵥ x)) -
        constrainedMinimizer (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ Q *ᵥ (Q *ᵥ x)) = 0 ∧
      F *ᵥ (x - (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ *ᵥ (Fᴴ *ᵥ (F *ᵥ x)) -
        constrainedMinimizer (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ Q *ᵥ (Q *ᵥ x)) = 0 ∧
      ∀ y, Q *ᵥ y = 0 → F *ᵥ y = 0 → star y ⬝ᵥ (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)) *ᵥ
        ((Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ *ᵥ (Fᴴ *ᵥ (F *ᵥ x)) +
          constrainedMinimizer (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ Q *ᵥ (Q *ᵥ x)) = 0 := by
  set M := Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)
  set H := constrainedMinimizer M⁻¹ Q
  have hMu : IsUnit M.det := (hM.isUnit.map detMonoidHom)
  obtain ⟨v, hDv, hQv, hFv⟩ := hF x
  have hv : M⁻¹ *ᵥ (Fᴴ *ᵥ (F *ᵥ x)) = v := by
    rw [← hFv]; exact (eq_inv_mulVec_conjTranspose_mulVec hM hDv hQv).symm
  have hQH : Q *ᵥ (H *ᵥ (Q *ᵥ x)) = Q *ᵥ x :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_conjTranspose hQ) _
  have hFH : F *ᵥ (H *ᵥ (Q *ᵥ x)) = 0 := by
    rw [mulVec_mulVec, mul_constrainedMinimizer_gaugeFixed hM hF, zero_mulVec]
  refine ⟨?_, ?_, fun y hQy hFy ↦ ?_⟩
  · rw [hv, mulVec_sub, mulVec_sub, hQv, hQH, sub_zero, sub_self]
  · rw [hv, mulVec_sub, mulVec_sub, hFv, hFH, sub_self, sub_zero]
  · have hMH : M *ᵥ (H *ᵥ (Q *ᵥ x)) = Qᴴ *ᵥ ((Q * M⁻¹ * Qᴴ)⁻¹ *ᵥ (Q *ᵥ x)) := by
      simp only [H, constrainedMinimizer, mulVec_mulVec, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hMu, Matrix.one_mul]
    rw [mulVec_add, hMH, mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec, dotProduct_add,
      dotProduct_mulVec (star y) Fᴴ, vecMul_conjTranspose, star_star, hFy, star_zero,
        zero_dotProduct, dotProduct_mulVec (star y) Qᴴ,
      vecMul_conjTranspose, star_star, hQy, star_zero, zero_dotProduct, add_zero]

/-- **The gauge-fixed propagator is bounded by the inverse coupling** (CMP 95 (1.100), upper
bound): `Q M⁻¹ Qᴴ ≤ a⁻¹`. -/
theorem posSemidef_inv_smul_one_sub_gaugeFixed (hM : (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q)).PosDef)
    (ha : 0 < a) :
    (a⁻¹ • (1 : Matrix κ κ K) - Q * (Dᴴ * D + Fᴴ * F + a • (Qᴴ * Q))⁻¹ * Qᴴ).PosSemidef := by
  refine hM.posSemidef_inv_smul_one_sub ha ?_
  rw [add_sub_cancel_right]
  exact (posSemidef_conjTranspose_mul_self D).add (posSemidef_conjTranspose_mul_self F)

omit [Fintype κ] [DecidableEq κ] in variable [Finite κ] in
/-- **The gauge-fixed propagator dominates every larger form's** (CMP 95 (1.100), lower bound):
if `M₀ - M` is positive semidefinite, then `Q M⁻¹ Qᴴ ≥ Q M₀⁻¹ Qᴴ`. With
`M₀ = Δ + a Qᴴ Q`, `Q M₀⁻¹ Qᴴ = a⁻¹ (1 - φ⁻¹)`, `φ = 1 + a Q Δ⁻¹ Qᴴ`
(`Matrix.mul_inv_add_smul_mul_conjTranspose_eq_smul`). -/
theorem PosDef.posSemidef_mul_inv_mul_conjTranspose_sub {M M₀ : Matrix ι ι K} (hM : M.PosDef)
    (hM₀ : M₀.PosDef) (h : (M₀ - M).PosSemidef) (Q : Matrix κ ι K) :
    (Q * M⁻¹ * Qᴴ - Q * M₀⁻¹ * Qᴴ).PosSemidef := by
  have := (hM.posSemidef_inv_sub_inv hM₀ h).mul_mul_conjTranspose_same Q
  rwa [Matrix.mul_sub, Matrix.sub_mul] at this

/-- **The push-through form of `Q (Δ + a Qᴴ Q)⁻¹ Qᴴ`** (CMP 95 (1.76), (1.100)):
`Q (Δ + a Qᴴ Q)⁻¹ Qᴴ = a⁻¹ (1 - φ⁻¹)` with `φ = 1 + a Q Δ⁻¹ Qᴴ`. -/
theorem mul_inv_add_smul_mul_conjTranspose_eq_smul {Δ : Matrix ι ι K} (hΔ : IsUnit Δ.det)
    (hΔ' : IsUnit (Δ + a • (Qᴴ * Q)).det) (hφ : IsUnit (1 + a • (Q * Δ⁻¹ * Qᴴ)).det)
    (ha : a ≠ 0) :
    Q * (Δ + a • (Qᴴ * Q))⁻¹ * Qᴴ = a⁻¹ • (1 - (1 + a • (Q * Δ⁻¹ * Qᴴ))⁻¹) := by
  rw [Matrix.mul_assoc, inv_add_smul_mul_conjTranspose_eq_mul_inv a hΔ hΔ' hφ, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  set φ := 1 + a • (Q * Δ⁻¹ * Qᴴ)
  have hφ' : Q * Δ⁻¹ * Qᴴ = a⁻¹ • (φ - 1) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [hφ', Matrix.smul_mul, Matrix.sub_mul, mul_nonsing_inv _ hφ, Matrix.one_mul]

end GaugeFixed

section RealSpecialisations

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
    (hQ : Function.Injective Q.vecMul) : IsUnit (Q * M⁻¹ * Qᵀ).det := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hM.isUnit_det_mul_inv_mul_conjTranspose hQ

omit [DecidableEq κ] in
/-- The inverse of a real positive definite matrix is symmetric. -/
theorem PosDef.isSymm_inv (hM : M.PosDef) : M⁻¹.IsSymm := by
  change M⁻¹ᵀ = M⁻¹
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hM.inv.isHermitian

variable {π ρ : Type*} [Fintype π] [Fintype ρ]
  {D : Matrix π ι ℝ} {T : Matrix κ ι ℝ}
  {F : Matrix ρ ι ℝ} {a : ℝ}

omit [DecidableEq κ] [DecidableEq ι] in
/-- The real transpose specialisation. -/
theorem dotProduct_transpose_mul_add_smul_transpose_mul_mulVec (a : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (Dᵀ * D + a • (Tᵀ * T)) *ᵥ x = (D *ᵥ x) ⬝ᵥ (D *ᵥ x) + a * ((T *ᵥ x) ⬝ᵥ (T *ᵥ x)) := by
  simpa only [conjTranspose_eq_transpose_of_trivial, star_trivial] using
    (dotProduct_conjTranspose_mul_add_smul_conjTranspose_mul_mulVec a x)

omit [DecidableEq κ] [DecidableEq ι] in
/-- The real transpose specialisation. -/
theorem posDef_transpose_mul_add_smul_transpose_mul
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) {a : ℝ} (ha : 0 < a) :
    (Dᵀ * D + a • (Tᵀ * T)).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, star_trivial] using
    (posDef_conjTranspose_mul_add_smul_conjTranspose_mul hDT ha)

omit [DecidableEq κ] [DecidableEq ι] in
/-- The real transpose specialisation. -/
theorem posDef_transpose_mul_add_transpose_mul (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) :
    (Dᵀ * D + Tᵀ * T).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, star_trivial] using
    (posDef_conjTranspose_mul_add_conjTranspose_mul hDT)

/-- The real transpose specialisation. -/
theorem isSymm_effectiveForm : (effectiveForm D T).IsSymm := by
  change (effectiveForm D T)ᵀ = effectiveForm D T
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact isHermitian_effectiveForm

omit [DecidableEq κ] [DecidableEq ι] in
/-- The real transpose specialisation. -/
theorem IsSymm.ext_of_dotProduct_mulVec {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x, x ⬝ᵥ A *ᵥ x = x ⬝ᵥ B *ᵥ x) : A = B := by
  exact IsHermitian.ext_of_dotProduct_mulVec
    (by simpa [IsHermitian] using hA.eq) (by simpa [IsHermitian] using hB.eq) h

omit [DecidableEq κ] in
/-- The real transpose specialisation. -/
theorem eq_inv_mulVec_transpose_mulVec (hM : (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)).PosDef)
    {v : ι → ℝ} (hDv : D *ᵥ v = 0) (hQv : Q *ᵥ v = 0) :
    v = (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ *ᵥ (Fᵀ *ᵥ (F *ᵥ v)) := by
  simpa only [conjTranspose_eq_transpose_of_trivial, star_trivial] using
    (eq_inv_mulVec_conjTranspose_mulVec hM hDv hQv)

omit [DecidableEq κ] in
/-- The real transpose specialisation. -/
theorem mul_inv_mul_transpose_eq_zero (hM : (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q)).PosDef)
    (hF : ∀ x, ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ F *ᵥ v = F *ᵥ x) :
    F * (Dᵀ * D + Fᵀ * F + a • (Qᵀ * Q))⁻¹ * Qᵀ = 0 := by
  simpa only [conjTranspose_eq_transpose_of_trivial, star_trivial] using
    (mul_inv_mul_conjTranspose_eq_zero hM hF)

omit [Fintype κ] [DecidableEq κ] in variable [Finite κ] in
/-- The real transpose specialisation. -/
theorem PosDef.posSemidef_mul_inv_mul_transpose_sub {M M₀ : Matrix ι ι ℝ} (hM : M.PosDef)
    (hM₀ : M₀.PosDef) (h : (M₀ - M).PosSemidef) (Q : Matrix κ ι ℝ) :
    (Q * M⁻¹ * Qᵀ - Q * M₀⁻¹ * Qᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, star_trivial] using
    (PosDef.posSemidef_mul_inv_mul_conjTranspose_sub hM hM₀ h Q)

/-- The real transpose specialisation. -/
theorem mul_inv_add_smul_mul_transpose_eq_smul {Δ : Matrix ι ι ℝ} (hΔ : IsUnit Δ.det)
    (hΔ' : IsUnit (Δ + a • (Qᵀ * Q)).det) (hφ : IsUnit (1 + a • (Q * Δ⁻¹ * Qᵀ)).det)
    (ha : a ≠ 0) :
    Q * (Δ + a • (Qᵀ * Q))⁻¹ * Qᵀ = a⁻¹ • (1 - (1 + a • (Q * Δ⁻¹ * Qᵀ))⁻¹) := by
  simpa only [conjTranspose_eq_transpose_of_trivial, star_trivial] using
    (mul_inv_add_smul_mul_conjTranspose_eq_smul hΔ hΔ' hφ ha)

end RealSpecialisations

end Matrix
