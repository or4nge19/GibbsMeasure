/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreenLandau
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.ConstrainedGreenPullback

/-!
# Two constraints eliminated in turn, and the Ward identity with a defect

For an invertible `T : Matrix ι ι 𝕜`, a constraint `Q : Matrix κ ι 𝕜` with `Q T⁻¹ Qᴴ` invertible
and the constrained Green operator `K = (1 - H Q) T⁻¹` of `T` on `ker Q`
(`H = Matrix.constrainedMinimizer T⁻¹ Q`), a second constraint `B : Matrix σ ι 𝕜` is eliminated
by its Schur complement `B K Bᴴ`, which need not be invertible: for every `N` with
`(B K Bᴴ) N B = B`,

* `Matrix.constrainedGreen_ker_inf_ker_eq_sub`: `K - K Bᴴ N B K` is the constrained Green operator
  (`Submodule.constrainedGreen`) of `T` on `ker Q ∩ ker B`;
* `Matrix.mul_constrainedMinimizer_sub_eq_one`, `Matrix.mul_constrainedMinimizer_sub_eq_zero`,
  `Matrix.real_inner_toEuclideanLin_mul_constrainedMinimizer_sub_eq_zero`: `H - K Bᴴ N B H` meets
  both constraints and is orthogonal to `ker Q ∩ ker B` for `T`.

**The Ward identity with a defect.** Let `T = F + Bᴴ B + Qᴴ W Q` and let `A : Matrix ι σ 𝕜` satisfy
`B A = R`, `Q A = 0`, `R B = B`, `Rᴴ = R`. Then `T A = F A + Bᴴ`
(`Matrix.add_conjTranspose_mul_add_mul_mul_eq`): the columns of `A` are annihilated by the form
`F` up to the defect `F A`. Consequently `K Bᴴ = A - K (F A)`, `B K Bᴴ = R - Θ` with
`Θ = Aᴴ (F A) - (F A)ᴴ K (F A)`, and `B H = -((F A)ᴴ H)`; for every `N` with `(R - Θ) N = R`,

* `Matrix.constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect`: the constrained Green operator of
  `F` on `ker Q ∩ ker B` is `K - (A - K (F A)) N (Aᴴ - (F A)ᴴ K)`;
* `Matrix.mul_constrainedMinimizer_add_of_wardDefect`: `H + (A - K (F A)) N (F A)ᴴ H` meets both
  constraints and is orthogonal to `ker Q ∩ ker B` for `F`;
* `Matrix.PosDef.exists_mul_mul_conjTranspose_mul_eq`,
  `Matrix.PosDef.exists_sub_mul_eq_of_wardDefect`: for `T` positive definite such an `N` exists,
  with no smallness of `Θ`;
* `Matrix.constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect_witness`: every hypothesis at once with
  a nonzero defect, a nonzero correction `K (F A)` and `Θ ≠ 0`.

At `F A = 0` (an exact Ward identity) `Θ = 0`, `N = R` is admissible (`R R = R` follows from
`B A = R` and `R B = B`) and the operator is `K - A R Aᴴ`.

**The pulled form.** With `Π = 1 - A B` the pulled form `T_π = Πᴴ F Π + Bᴴ B + Qᴴ W Q` is
`Πᴴ T Π + Bᴴ B` (`Matrix.conjTranspose_mul_mul_add_eq_of_mul_eq`), so

* `Matrix.PosDef.conjTranspose_mul_mul_add_of_mul_eq`: `T_π` is positive definite with `T`;
* `Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect`: its effective form on the range of
  `Qᴴ` is `(Q T_π⁻¹ Qᴴ)⁻¹ = (Q T⁻¹ Qᴴ)⁻¹ + Hᴴ (F A) N (F A)ᴴ H` (the doubly constrained minimiser
  `H + (A - K (F A)) N (F A)ᴴ H` solves `T_π M = Qᴴ Λ`,
  `Matrix.mul_constrainedMinimizer_inv_add_eq_of_wardDefect`);
* `Matrix.inv_conjTranspose_mul_mul_add_eq_of_wardDefect`: for `A R = A` and every `N₀` with
  `(R - Θ₀) N₀ = R`, `Θ₀ = Aᴴ (F A) - (F A)ᴴ T⁻¹ (F A)`, its inverse is
  `T⁻¹ - (A - T⁻¹ (F A)) N₀ (Aᴴ - (F A)ᴴ T⁻¹) + A Aᴴ`;
* `Matrix.PosDef.exists_mul_inv_mul_conjTranspose_mul_eq`,
  `Matrix.PosDef.exists_sub_mul_eq_of_wardDefect_inv`: for `T` positive definite such an `N₀`
  exists, with no smallness of `Θ₀`: `B T⁻¹ Bᴴ = R - Θ₀` is invertible on the range of `R`;
  `Matrix.PosDef.exists_sub_mul_eq_of_wardDefect_inv_witness`: every hypothesis at once with
  `R ≠ 1`, `Θ₀ ≠ 0` and `R - Θ₀` singular;
* `Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect_witness`: every hypothesis of the
  three at once, with a nonzero defect, a nonzero correction of the effective form and `Θ₀ ≠ 0`.

**The Landau pullback.** For Landau data `(D, Q', a', g, R)` (`(Dᴴ D + Q'ᴴ a' Q') g = 1`,
`Q' g R = 0`, `R` a Hermitian projection) and a constraint `Q` killing the gauge directions of
`ker Q'`, `A = D g R` and `B = R Dᴴ` satisfy the hypotheses above, with `A B = D g R Dᴴ` and
`Bᴴ B = D R Dᴴ`: the gauge-fixed pulled-back form `Πᴴ F Π + D R Dᴴ + Qᴴ W Q`,
`Π = 1 - D g R Dᴴ` (`Matrix.pullbackGaugeForm_mul_eq`), is the pulled form. For
`T = F + D R Dᴴ + Qᴴ W Q` positive definite and `P = D g R`:

* `Matrix.PosDef.pullbackGaugeForm_of_landau`: the pulled-back form is positive definite;
* `Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau`: some `N₀` has `(R - Θ₀) N₀ = R`, and for
  every such `N₀` the inverse is `T⁻¹ - (P - T⁻¹ (F P)) N₀ (Pᴴ - (F P)ᴴ T⁻¹) + P Pᴴ`;
* `Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau`: for `Q T⁻¹ Qᴴ`
  invertible, some `N` has `(R - Θ) N = R`, and for every such `N` the effective form is
  `(Q T⁻¹ Qᴴ)⁻¹ + Hᴴ (F P) N (F P)ᴴ H`;
* `Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau_witness`: every hypothesis of the three at
  once, with `R ≠ 1`, `Q' ≠ 0`, `F P ≠ 0`, `Θ₀ ≠ 0`, `R - Θ₀` singular and a nonzero correction
  of the effective form.
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexOrder

namespace Matrix

variable {ι σ κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype κ]
  [DecidableEq κ] [RCLike 𝕜]

omit [DecidableEq σ] in
/-- **A second constraint eliminated by its Schur complement**: for `T` invertible,
`Q T⁻¹ Qᴴ` invertible, `K = (1 - H Q) T⁻¹` the constrained Green operator of `T` on `ker Q`
(`H = constrainedMinimizer T⁻¹ Q`, `Matrix.PosDef.constrainedGreen_ker_eq`) and any `N` with
`(B K Bᴴ) N B = B`, the constrained Green operator of `T` on `ker Q ∩ ker B` (positive there) is
`K - K Bᴴ N B K`. The Schur complement `B K Bᴴ` need not be invertible: `N` only inverts it on the
range of `B`. -/
theorem constrainedGreen_ker_inf_ker_eq_sub {T : Matrix ι ι 𝕜} (hT : IsUnit T.det)
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {N : Matrix σ σ 𝕜}
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det)
    (hN : B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * Bᴴ * N * B = B)
    (hpos : (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker (B.toEuclideanLin.restrictScalars ℝ)).IsPosOn
        (T.toEuclideanLin.restrictScalars ℝ)) (f : EuclideanSpace 𝕜 ι) :
    ((LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker (B.toEuclideanLin.restrictScalars ℝ)).constrainedGreen
        (T.toEuclideanLin.restrictScalars ℝ) hpos f : EuclideanSpace 𝕜 ι) =
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ -
        (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N * B *
          ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹)).toEuclideanLin f := by
  set K := (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ with hK
  have hTK : T * K = 1 - Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) := by
    have h := inv_mul_one_sub_constrainedMinimizer_mul_mul Q (isUnit_nonsing_inv_det T hT)
    rw [nonsing_inv_nonsing_inv T hT] at h
    rw [hK]
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  have hQK : Q * K = 0 := by
    rw [hK, ← Matrix.mul_assoc, mul_one_sub_constrainedMinimizer_mul hS, Matrix.zero_mul]
  have hQ : Q * (K - K * Bᴴ * N * B * K) = 0 := by
    rw [Matrix.mul_sub, hQK]
    simp only [← Matrix.mul_assoc, hQK, Matrix.zero_mul, sub_zero]
  have hB : B * (K - K * Bᴴ * N * B * K) = 0 := by
    have e : B * (K * Bᴴ * N * B * K) = B * K * Bᴴ * N * B * K := by
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, e, hN, sub_self]
  have hTg : T * (K - K * Bᴴ * N * B * K) = 1 -
      Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹ - (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹ * Bᴴ * N * B * K) -
        Bᴴ * (N * B * K) := by
    have e : T * (K * Bᴴ * N * B * K) = T * K * Bᴴ * N * B * K := by
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, e, hTK]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    abel
  refine Submodule.constrainedGreen_eq hpos ?_ fun x hx ↦ ?_
  · refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, ← LinearMap.comp_apply,
        ← toLpLin_mul 2 2 2, hQ, map_zero, LinearMap.zero_apply]
    · rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, ← LinearMap.comp_apply,
        ← toLpLin_mul 2 2 2, hB, map_zero, LinearMap.zero_apply]
  · have hxQ : Q.toEuclideanLin x = 0 := (Submodule.mem_inf.1 hx).1
    have hxB : B.toEuclideanLin x = 0 := (Submodule.mem_inf.1 hx).2
    rw [LinearMap.restrictScalars_apply, ← LinearMap.comp_apply, ← toLpLin_mul 2 2 2, hTg]
    simp only [map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right]
    rw [real_inner_toEuclideanLin_conjTranspose_mul_eq_zero Q _ hxQ,
      real_inner_toEuclideanLin_conjTranspose_mul_eq_zero B _ hxB, sub_zero, sub_zero]

omit [DecidableEq σ] in
/-- **The doubly constrained minimiser meets the first constraint**:
`Q (H - K Bᴴ N B H) = 1` for `Q T⁻¹ Qᴴ` invertible, since `Q K = 0`. -/
theorem mul_constrainedMinimizer_sub_eq_one {T : Matrix ι ι 𝕜} {Q : Matrix κ ι 𝕜}
    (B : Matrix σ ι 𝕜) (N : Matrix σ σ 𝕜) (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) :
    Q * (constrainedMinimizer T⁻¹ Q - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N * B *
      constrainedMinimizer T⁻¹ Q) = 1 := by
  have e : Q * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N * B *
      constrainedMinimizer T⁻¹ Q) = Q * (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N *
        B * constrainedMinimizer T⁻¹ Q := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, mul_constrainedMinimizer hS, e, mul_one_sub_constrainedMinimizer_mul hS]
  simp only [Matrix.zero_mul, sub_zero]

omit [DecidableEq σ] in
/-- **The doubly constrained minimiser meets the second constraint**:
`B (H - K Bᴴ N B H) = 0` whenever `(B K Bᴴ) N B = B`. -/
theorem mul_constrainedMinimizer_sub_eq_zero {T : Matrix ι ι 𝕜} {Q : Matrix κ ι 𝕜}
    {B : Matrix σ ι 𝕜} {N : Matrix σ σ 𝕜}
    (hN : B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * Bᴴ * N * B = B) :
    B * (constrainedMinimizer T⁻¹ Q - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N * B *
      constrainedMinimizer T⁻¹ Q) = 0 := by
  have e : B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N * B *
      constrainedMinimizer T⁻¹ Q) = B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * Bᴴ * N *
        B * constrainedMinimizer T⁻¹ Q := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, e, hN, sub_self]

omit [DecidableEq σ] in
/-- **The doubly constrained minimiser is orthogonal to the tangent space for `T`**: for `T`
invertible and `x ∈ ker Q ∩ ker B`, `⟪x, T (H - K Bᴴ N B H) β⟫ = 0`, since
`T (H - K Bᴴ N B H) = Qᴴ ((Q T⁻¹ Qᴴ)⁻¹ + X Bᴴ N B H) - Bᴴ (N B H)`, `X = (Q T⁻¹ Qᴴ)⁻¹ Q T⁻¹`. -/
theorem real_inner_toEuclideanLin_mul_constrainedMinimizer_sub_eq_zero {T : Matrix ι ι 𝕜}
    (hT : IsUnit T.det) {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} (N : Matrix σ σ 𝕜)
    {x : EuclideanSpace 𝕜 ι} (hxQ : Q.toEuclideanLin x = 0) (hxB : B.toEuclideanLin x = 0)
    (β : EuclideanSpace 𝕜 κ) :
    ⟪x, (T * (constrainedMinimizer T⁻¹ Q - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N *
      B * constrainedMinimizer T⁻¹ Q)).toEuclideanLin β⟫_ℝ = 0 := by
  have hTK : T * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) =
      1 - Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) := by
    have h := inv_mul_one_sub_constrainedMinimizer_mul_mul Q (isUnit_nonsing_inv_det T hT)
    rw [nonsing_inv_nonsing_inv T hT] at h
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  have hTH : T * constrainedMinimizer T⁻¹ Q = Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ := by
    rw [constrainedMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hT,
      Matrix.one_mul]
  have hTM : T * (constrainedMinimizer T⁻¹ Q - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ *
      N * B * constrainedMinimizer T⁻¹ Q) = Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ + (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹ *
        Bᴴ * N * B * constrainedMinimizer T⁻¹ Q) - Bᴴ * (N * B * constrainedMinimizer T⁻¹ Q) := by
    have e : T * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N * B *
        constrainedMinimizer T⁻¹ Q) = T * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * Bᴴ * N *
          B * constrainedMinimizer T⁻¹ Q := by
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, e, hTK, hTH]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [hTM]
  simp only [map_sub, LinearMap.sub_apply, inner_sub_right]
  rw [real_inner_toEuclideanLin_conjTranspose_mul_eq_zero Q _ hxQ,
    real_inner_toEuclideanLin_conjTranspose_mul_eq_zero B _ hxB, sub_zero]

omit [DecidableEq ι] [DecidableEq σ] [DecidableEq κ] in
/-- **The Ward identity of the penalised form, with a defect**: if `B A = R`, `Q A = 0`,
`R B = B` and `Rᴴ = R`, then `(F + Bᴴ B + Qᴴ W Q) A = F A + Bᴴ`; the defect is `F A`. -/
theorem add_conjTranspose_mul_add_mul_mul_eq {F : Matrix ι ι 𝕜} {B : Matrix σ ι 𝕜}
    {Q : Matrix κ ι 𝕜} (W : Matrix κ κ 𝕜) {A : Matrix ι σ 𝕜} {R : Matrix σ σ 𝕜}
    (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B) (hRh : Rᴴ = R) :
    (F + Bᴴ * B + Qᴴ * W * Q) * A = F * A + Bᴴ := by
  have hBR : Bᴴ * R = Bᴴ := by
    have h := congrArg conjTranspose hRB
    rwa [conjTranspose_mul, hRh] at h
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc Bᴴ, hBA, hBR, Matrix.mul_assoc (Qᴴ * W),
    hQA, Matrix.mul_zero, add_zero]

omit [DecidableEq σ] in
/-- **The constrained Green matrix of a Hermitian matrix is Hermitian**:
`((1 - H Q) T⁻¹)ᴴ = (1 - H Q) T⁻¹` for `Tᴴ = T`, `H = constrainedMinimizer T⁻¹ Q`. -/
theorem conjTranspose_one_sub_constrainedMinimizer_mul_inv {T : Matrix ι ι 𝕜} (hTh : Tᴴ = T)
    (Q : Matrix κ ι 𝕜) :
    ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹)ᴴ = (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ := by
  rw [one_sub_constrainedMinimizer_mul_mul]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_nonsing_inv, hTh, Matrix.mul_assoc]

omit [Fintype σ] [DecidableEq σ] in
/-- **The Ward identity carried to `ker Q`**: for `T` invertible, `Q A = 0` and
`T A = F A + Bᴴ`, `K Bᴴ = A - K (F A)`, `K = (1 - H Q) T⁻¹` (`K T = 1 - H Q` and `H Q A = 0`). -/
theorem one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub {T F : Matrix ι ι 𝕜}
    (hT : IsUnit T.det) {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {A : Matrix ι σ 𝕜}
    (hQA : Q * A = 0) (hTA : T * A = F * A + Bᴴ) :
    (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ =
      A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A) := by
  have hB : Bᴴ = T * A - F * A := by rw [hTA, add_sub_cancel_left]
  have hKTA : (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (T * A) = A := by
    have e : (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (T * A) =
        (1 - constrainedMinimizer T⁻¹ Q * Q) * (T⁻¹ * T) * A := by
      simp only [Matrix.mul_assoc]
    rw [e, nonsing_inv_mul _ hT, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      hQA, Matrix.mul_zero, sub_zero]
  rw [hB, Matrix.mul_sub, hKTA]

omit [Fintype σ] [DecidableEq σ] in
/-- **The Schur complement of the second constraint**: for `T` invertible and Hermitian,
`Q A = 0` and `T A = F A + Bᴴ`, `B K Bᴴ = B A - Θ` with `Θ = Aᴴ (F A) - (F A)ᴴ K (F A)`. -/
theorem mul_one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub {T F : Matrix ι ι 𝕜}
    (hT : IsUnit T.det) (hTh : Tᴴ = T) {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜}
    {A : Matrix ι σ 𝕜} (hQA : Q * A = 0) (hTA : T * A = F * A + Bᴴ) :
    B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * Bᴴ = B * A -
      (Aᴴ * (F * A) - (F * A)ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * (F * A)) := by
  have h1 := one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub hT hQA hTA
  have hK := conjTranspose_one_sub_constrainedMinimizer_mul_inv hTh Q
  have h2 : B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) =
      Aᴴ - (F * A)ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) := by
    have h := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, hK, conjTranspose_sub,
      conjTranspose_mul, hK] at h
  have e : B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * Bᴴ =
      B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ) := Matrix.mul_assoc _ _ _
  rw [e, h1, Matrix.mul_sub, ← Matrix.mul_assoc B _ (F * A), h2, Matrix.sub_mul]

omit [Fintype σ] [DecidableEq σ] in
/-- **The second constraint on the first minimiser**: for `T` invertible and Hermitian,
`Q A = 0` and `T A = F A + Bᴴ`, `B H = -((F A)ᴴ H)`, since `B = Aᴴ T - (F A)ᴴ` and
`Aᴴ T H = (Q A)ᴴ (Q T⁻¹ Qᴴ)⁻¹ = 0`. -/
theorem mul_constrainedMinimizer_inv_eq_neg {T F : Matrix ι ι 𝕜} (hT : IsUnit T.det)
    (hTh : Tᴴ = T) {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {A : Matrix ι σ 𝕜} (hQA : Q * A = 0)
    (hTA : T * A = F * A + Bᴴ) :
    B * constrainedMinimizer T⁻¹ Q = -((F * A)ᴴ * constrainedMinimizer T⁻¹ Q) := by
  have hB : B = Aᴴ * T - (F * A)ᴴ := by
    have h := congrArg conjTranspose hTA
    rw [conjTranspose_mul, hTh, conjTranspose_add, conjTranspose_conjTranspose] at h
    exact eq_sub_of_add_eq' h.symm
  have hTH : T * constrainedMinimizer T⁻¹ Q = Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ := by
    rw [constrainedMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hT,
      Matrix.one_mul]
  have hAQ : Aᴴ * Qᴴ = 0 := by rw [← conjTranspose_mul, hQA, conjTranspose_zero]
  have e : Aᴴ * T * constrainedMinimizer T⁻¹ Q = Aᴴ * Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ := by
    simp only [Matrix.mul_assoc, hTH]
  rw [hB, Matrix.sub_mul, e, hAQ, Matrix.zero_mul, zero_sub]

omit [DecidableEq σ] [DecidableEq κ] in
/-- **On `ker Q ∩ ker B` the penalised form acts as `F`**:
`(F + Bᴴ B + Qᴴ W Q) y = F y` for `Q y = 0` and `B y = 0`. -/
theorem toEuclideanLin_add_conjTranspose_mul_add_apply_of_mem {F : Matrix ι ι 𝕜}
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} (W : Matrix κ κ 𝕜) {y : EuclideanSpace 𝕜 ι}
    (hyQ : Q.toEuclideanLin y = 0) (hyB : B.toEuclideanLin y = 0) :
    (F + Bᴴ * B + Qᴴ * W * Q).toEuclideanLin y = F.toEuclideanLin y := by
  classical
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, toLpLin_mul 2 2 2 Bᴴ B,
    LinearMap.comp_apply, hyB, map_zero, toLpLin_mul 2 2 2 (Qᴴ * W) Q, LinearMap.comp_apply, hyQ,
    map_zero, add_zero, add_zero]

omit [DecidableEq σ] [DecidableEq κ] in
/-- **Positivity of `F` on `ker Q ∩ ker B`** from the positive definiteness of
`T = F + Bᴴ B + Qᴴ W Q`. -/
theorem PosDef.isPosOn_ker_inf_ker_of_eq_add {T F : Matrix ι ι 𝕜} (hT : T.PosDef)
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜}
    (hTF : T = F + Bᴴ * B + Qᴴ * W * Q) :
    (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker (B.toEuclideanLin.restrictScalars ℝ)).IsPosOn
        (F.toEuclideanLin.restrictScalars ℝ) := by
  intro y hy hy0
  have h := hT.isPosOn_toEuclideanLin (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
    LinearMap.ker (B.toEuclideanLin.restrictScalars ℝ)) y hy hy0
  rwa [LinearMap.restrictScalars_apply, hTF,
    toEuclideanLin_add_conjTranspose_mul_add_apply_of_mem W (Submodule.mem_inf.1 hy).1
      (Submodule.mem_inf.1 hy).2] at h

omit [DecidableEq σ] in
/-- **The constrained Green operator of a form under two constraints, with the Ward defect**:
let `T = F + Bᴴ B + Qᴴ W Q` be positive definite, `Q T⁻¹ Qᴴ` invertible, and `A` with `B A = R`,
`Q A = 0`, `R B = B`, `Rᴴ = R`; put `K = (1 - H Q) T⁻¹`, `H = constrainedMinimizer T⁻¹ Q`,
`Θ = Aᴴ (F A) - (F A)ᴴ K (F A)`. For every `N` with `(R - Θ) N = R` the constrained Green
operator of `F` on `ker Q ∩ ker B` is `K - (A - K (F A)) N (Aᴴ - (F A)ᴴ K)`. It is that of `T`
(the two forms agree there), `constrainedGreen_ker_inf_ker_eq_sub` gives `K - K Bᴴ N B K`, and
`K Bᴴ = A - K (F A)`, `B K Bᴴ = R - Θ`. Such an `N` exists
(`Matrix.PosDef.exists_sub_mul_eq_of_wardDefect`); at `F A = 0`, `Θ = 0` and `N = R` is one. -/
theorem constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect {T F : Matrix ι ι 𝕜} (hT : T.PosDef)
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜}
    {R N : Matrix σ σ 𝕜} (hTF : T = F + Bᴴ * B + Qᴴ * W * Q)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R)
    (hN : (R - (Aᴴ * (F * A) - (F * A)ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) *
      (F * A))) * N = R)
    (hpos : (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker (B.toEuclideanLin.restrictScalars ℝ)).IsPosOn
        (F.toEuclideanLin.restrictScalars ℝ)) (f : EuclideanSpace 𝕜 ι) :
    ((LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker (B.toEuclideanLin.restrictScalars ℝ)).constrainedGreen
        (F.toEuclideanLin.restrictScalars ℝ) hpos f : EuclideanSpace 𝕜 ι) =
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ -
        (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N *
          (Aᴴ - (F * A)ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹))).toEuclideanLin f := by
  have hTu : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hT.isUnit
  have hTh : Tᴴ = T := hT.isHermitian.eq
  have hTA : T * A = F * A + Bᴴ := by
    rw [hTF]
    exact add_conjTranspose_mul_add_mul_mul_eq W hBA hQA hRB hRh
  have h1 := one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub hTu hQA hTA
  have hK := conjTranspose_one_sub_constrainedMinimizer_mul_inv hTh Q
  have h2 : B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) =
      Aᴴ - (F * A)ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) := by
    have h := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, hK, conjTranspose_sub,
      conjTranspose_mul, hK] at h
  have hN' : B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * Bᴴ * N * B = B := by
    rw [mul_one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub hTu hTh hQA hTA, hBA,
      hN, hRB]
  have hposT := hT.isPosOn_toEuclideanLin (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
    LinearMap.ker (B.toEuclideanLin.restrictScalars ℝ))
  have e : (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N * B *
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) =
      (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N *
        (B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹)) := by
    simp only [Matrix.mul_assoc]
  rw [Submodule.constrainedGreen_eq_of_inner_eq hpos hposT (fun x _ y hy ↦ by
      rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, hTF,
        toEuclideanLin_add_conjTranspose_mul_add_apply_of_mem W (Submodule.mem_inf.1 hy).1
          (Submodule.mem_inf.1 hy).2]) f,
    constrainedGreen_ker_inf_ker_eq_sub hTu hS hN' hposT f, e, h1, h2]

omit [DecidableEq σ] in
/-- **The doubly constrained minimiser of a form, with the Ward defect**: under the hypotheses of
`constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect` (with `T` invertible and Hermitian),
`M = H + (A - K (F A)) N (F A)ᴴ H` satisfies `Q M = 1`, `B M = 0` and `⟪x, F M β⟫ = 0` for every
`x ∈ ker Q ∩ ker B`: it is `H - K Bᴴ N B H`, since `K Bᴴ = A - K (F A)` and `B H = -((F A)ᴴ H)`. -/
theorem mul_constrainedMinimizer_add_of_wardDefect {T F : Matrix ι ι 𝕜} (hT : IsUnit T.det)
    (hTh : Tᴴ = T) {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜}
    {R N : Matrix σ σ 𝕜} (hTF : T = F + Bᴴ * B + Qᴴ * W * Q)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R)
    (hN : (R - (Aᴴ * (F * A) - (F * A)ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) *
      (F * A))) * N = R) :
    Q * (constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
      (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q) = 1 ∧
    B * (constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
      (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q) = 0 ∧
    ∀ x : EuclideanSpace 𝕜 ι, Q.toEuclideanLin x = 0 → B.toEuclideanLin x = 0 →
      ∀ β : EuclideanSpace 𝕜 κ, ⟪x, (F * (constrainedMinimizer T⁻¹ Q +
        (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ *
          constrainedMinimizer T⁻¹ Q)).toEuclideanLin β⟫_ℝ = 0 := by
  have hTA : T * A = F * A + Bᴴ := by
    rw [hTF]
    exact add_conjTranspose_mul_add_mul_mul_eq W hBA hQA hRB hRh
  have h1 := one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub hT hQA hTA
  have hBH := mul_constrainedMinimizer_inv_eq_neg hT hTh hQA hTA
  have hN' : B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * Bᴴ * N * B = B := by
    rw [mul_one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub hT hTh hQA hTA, hBA,
      hN, hRB]
  have hM : constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
      (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q = constrainedMinimizer T⁻¹ Q -
        (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N * B * constrainedMinimizer T⁻¹ Q := by
    have e : (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N * B *
        constrainedMinimizer T⁻¹ Q = (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N *
          (B * constrainedMinimizer T⁻¹ Q) := by
      simp only [Matrix.mul_assoc]
    rw [e, h1, hBH, Matrix.mul_neg, sub_neg_eq_add]
    simp only [Matrix.mul_assoc]
  have hQM := mul_constrainedMinimizer_sub_eq_one B N (T := T) hS
  have hBM := mul_constrainedMinimizer_sub_eq_zero hN'
  rw [hM]
  refine ⟨hQM, hBM, fun x hxQ hxB β ↦ ?_⟩
  have hF : F = T - Bᴴ * B - Qᴴ * W * Q := by
    rw [hTF]
    abel
  have hFM : F * (constrainedMinimizer T⁻¹ Q - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ *
      N * B * constrainedMinimizer T⁻¹ Q) = T * (constrainedMinimizer T⁻¹ Q -
        (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * Bᴴ * N * B * constrainedMinimizer T⁻¹ Q) -
          Qᴴ * W := by
    rw [hF, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc Bᴴ, Matrix.mul_assoc (Qᴴ * W), hBM,
      hQM, Matrix.mul_zero, sub_zero, Matrix.mul_one]
  rw [hFM, map_sub, LinearMap.sub_apply, inner_sub_right,
    real_inner_toEuclideanLin_mul_constrainedMinimizer_sub_eq_zero hT N hxQ hxB β,
    real_inner_toEuclideanLin_conjTranspose_mul_eq_zero Q W hxQ β, sub_zero]

omit [DecidableEq σ] in
/-- **The Schur complement of the second constraint is invertible on the range of `R`**: for `T`
positive definite, `Q T⁻¹ Qᴴ` invertible, `B A = R`, `Q A = 0`, `R B = B` and `Rᴴ = R`, some `N`
has `(B K Bᴴ) N = R`; one is `(B K Bᴴ + (1 - R))⁻¹ R`. The kernel of `B K Bᴴ` lies in that of
`R`: with `u = Bᴴ v`, `⟪v, B K Bᴴ v⟫ = ⟪K u, T K u⟫` (`K T K = K`), so `K u = 0`, `u` lies in the
range of `Qᴴ` (`T K = 1 - Qᴴ X`), and `‖R v‖² = ⟪v, B A v⟫ = ⟪u, A v⟫ = 0` as `Q A = 0`. No
smallness is used. -/
theorem PosDef.exists_mul_mul_conjTranspose_mul_eq {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {A : Matrix ι σ 𝕜} {R : Matrix σ σ 𝕜}
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R) :
    ∃ N : Matrix σ σ 𝕜, B * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * Bᴴ * N = R := by
  classical
  have hTu : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hT.isUnit
  have hTh : Tᴴ = T := hT.isHermitian.eq
  have hKh := conjTranspose_one_sub_constrainedMinimizer_mul_inv hTh Q
  have hidem : (1 - constrainedMinimizer T⁻¹ Q * Q) * (1 - constrainedMinimizer T⁻¹ Q * Q) =
      1 - constrainedMinimizer T⁻¹ Q * Q :=
    (isIdempotentElem_constrainedMinimizer_mul hS).one_sub.eq
  have hKTK : (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * T *
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) =
        (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ := by
    have e : (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * T *
        ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) = (1 - constrainedMinimizer T⁻¹ Q * Q) *
          (T⁻¹ * T) * (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [e, nonsing_inv_mul _ hTu, Matrix.mul_one, hidem]
  have hTK : T * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) =
      1 - Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹) := by
    have h := inv_mul_one_sub_constrainedMinimizer_mul_mul Q (isUnit_nonsing_inv_det T hTu)
    rw [nonsing_inv_nonsing_inv T hTu] at h
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  generalize (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ = K at hKh hKTK hTK ⊢
  generalize (Q * T⁻¹ * Qᴴ)⁻¹ * Q * T⁻¹ = X at hTK
  have hRR : R * R = R := by
    calc R * R = R * (B * A) := by rw [hBA]
      _ = R * B * A := (Matrix.mul_assoc _ _ _).symm
      _ = R := by rw [hRB, hBA]
  have hRS : R * (B * K * Bᴴ) = B * K * Bᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRB]
  have hkey : ∀ v : σ → 𝕜, (B * K * Bᴴ) *ᵥ v = 0 → R *ᵥ v = 0 := by
    intro v hv
    obtain ⟨u, hu⟩ : ∃ u, Bᴴ *ᵥ v = u := ⟨_, rfl⟩
    have h0 : star u ⬝ᵥ (K *ᵥ u) = 0 := by
      have h2 : star v ⬝ᵥ ((B * K * Bᴴ) *ᵥ v) = star u ⬝ᵥ (K *ᵥ u) := by
        rw [← hu, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) B, star_mulVec,
          conjTranspose_conjTranspose]
      rw [← h2, hv, dotProduct_zero]
    have hKu : K *ᵥ u = 0 := by
      by_contra hne
      have hpos := hT.dotProduct_mulVec_pos hne
      have h3 : star (K *ᵥ u) ⬝ᵥ (T *ᵥ (K *ᵥ u)) = star u ⬝ᵥ (K *ᵥ u) := by
        calc star (K *ᵥ u) ⬝ᵥ (T *ᵥ (K *ᵥ u)) = star u ⬝ᵥ (Kᴴ *ᵥ (T *ᵥ (K *ᵥ u))) := by
              rw [dotProduct_mulVec (star u) Kᴴ, star_mulVec]
          _ = star u ⬝ᵥ ((K * T * K) *ᵥ u) := by
              rw [hKh]
              simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = star u ⬝ᵥ (K *ᵥ u) := by rw [hKTK]
      rw [h3, h0] at hpos
      exact lt_irrefl _ hpos
    have hQu : u = Qᴴ *ᵥ (X *ᵥ u) := by
      have h4 : T *ᵥ (K *ᵥ u) = 0 := by rw [hKu, mulVec_zero]
      rw [mulVec_mulVec, hTK, sub_mulVec, one_mulVec, ← mulVec_mulVec] at h4
      exact sub_eq_zero.1 h4
    have hRv : star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = 0 := by
      have e1 : star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = star v ⬝ᵥ ((B * A) *ᵥ v) := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hRh, hRR, hBA]
      have e2 : star v ⬝ᵥ ((B * A) *ᵥ v) = star u ⬝ᵥ (A *ᵥ v) := by
        rw [← mulVec_mulVec, dotProduct_mulVec (star v) B, ← hu, star_mulVec,
          conjTranspose_conjTranspose]
      have e3 : star u ⬝ᵥ (A *ᵥ v) = 0 := by
        rw [hQu, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
          hQA, zero_mulVec, dotProduct_zero]
      rw [e1, e2, e3]
    exact dotProduct_star_self_eq_zero.1 hRv
  have hinj : Function.Injective (B * K * Bᴴ + (1 - R)).mulVec := by
    intro x y hxy
    have hz : (B * K * Bᴴ + (1 - R)) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have hSz : (B * K * Bᴴ) *ᵥ (x - y) = 0 := by
      have h6 := congrArg (R *ᵥ ·) hz
      simp only [mulVec_mulVec, Matrix.mul_add, hRS, Matrix.mul_sub, Matrix.mul_one, hRR,
        sub_self, add_zero, mulVec_zero] at h6
      exact h6
    have hz' : x - y = R *ᵥ (x - y) := by
      rw [add_mulVec, hSz, zero_add, sub_mulVec, one_mulVec] at hz
      exact sub_eq_zero.1 hz
    rw [← sub_eq_zero, hz', hkey _ hSz]
  have hM : IsUnit (B * K * Bᴴ + (1 - R)).det :=
    (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 hinj)
  have hRM : R * (B * K * Bᴴ + (1 - R)) = B * K * Bᴴ := by
    rw [Matrix.mul_add, hRS, Matrix.mul_sub, Matrix.mul_one, hRR, sub_self, add_zero]
  refine ⟨(B * K * Bᴴ + (1 - R))⁻¹ * R, ?_⟩
  calc B * K * Bᴴ * ((B * K * Bᴴ + (1 - R))⁻¹ * R)
      = R * (B * K * Bᴴ + (1 - R)) * ((B * K * Bᴴ + (1 - R))⁻¹ * R) := by rw [hRM]
    _ = R * ((B * K * Bᴴ + (1 - R)) * (B * K * Bᴴ + (1 - R))⁻¹) * R := by
        simp only [Matrix.mul_assoc]
    _ = R := by rw [mul_nonsing_inv _ hM, Matrix.mul_one, hRR]

omit [DecidableEq σ] in
/-- **The inverse of `R - Θ` on the range of `R` exists**: under the hypotheses of
`constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect` without `N`, some `N` has `(R - Θ) N = R`
(`Matrix.PosDef.exists_mul_mul_conjTranspose_mul_eq` and `B K Bᴴ = R - Θ`). -/
theorem PosDef.exists_sub_mul_eq_of_wardDefect {T F : Matrix ι ι 𝕜} (hT : T.PosDef)
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜}
    {R : Matrix σ σ 𝕜} (hTF : T = F + Bᴴ * B + Qᴴ * W * Q)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R) :
    ∃ N : Matrix σ σ 𝕜, (R - (Aᴴ * (F * A) - (F * A)ᴴ *
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * (F * A))) * N = R := by
  have hTu : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hT.isUnit
  have hTA : T * A = F * A + Bᴴ := by
    rw [hTF]
    exact add_conjTranspose_mul_add_mul_mul_eq W hBA hQA hRB hRh
  obtain ⟨N, hN⟩ := hT.exists_mul_mul_conjTranspose_mul_eq hS hBA hQA hRB hRh
  refine ⟨N, ?_⟩
  rwa [mul_one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub hTu hT.isHermitian.eq hQA
    hTA, hBA] at hN

/-- **Joint witness of the hypotheses of `constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect` and
`mul_constrainedMinimizer_add_of_wardDefect`** on `ℝ³` with one constraint and one gauge row:
`Q = (1 0 0)`, `B = (0 0 1)`, `A = e₃`, `R = W = 1`, `F = (2 0 0; 0 2 1; 0 1 0)`, so that
`T = F + Bᴴ B + Qᴴ Q = (3 0 0; 0 2 1; 0 1 1)` is positive definite, `Q T⁻¹ Qᴴ = 1/3` and
`N = 1/2` solves `(R - Θ) N = R` (`Θ = -1`; computed in the proof); the positivity of `F` on
`ker Q ∩ ker B` follows by `Matrix.PosDef.isPosOn_ker_inf_ker_of_eq_add`.

Exercises: (i) premise satisfiability of both theorems (every hypothesis holds jointly here); (iii)
non-degeneracy, stated in the same example: the Ward defect `F A` is not `0`, its correction
`K (F A)` is not `0`, and `Θ` is not `0` (so `N` is not `R`). Not (ii). -/
theorem constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect_witness :
    let Q : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]
    let B : Matrix (Fin 1) (Fin 3) ℝ := !![0, 0, 1]
    let A : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
    let F : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, 2, 1; 0, 1, 0]
    let T : Matrix (Fin 3) (Fin 3) ℝ := F + Bᴴ * B + Qᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q
    let K : Matrix (Fin 3) (Fin 3) ℝ := (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹
    T.PosDef ∧ IsUnit (Q * T⁻¹ * Qᴴ).det ∧ B * A = 1 ∧ Q * A = 0 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * B = B ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴴ = 1 ∧
      (1 - (Aᴴ * (F * A) - (F * A)ᴴ * K * (F * A))) * !![1 / 2] = 1 ∧
      F * A ≠ 0 ∧ K * (F * A) ≠ 0 ∧ Aᴴ * (F * A) - (F * A)ᴴ * K * (F * A) ≠ 0 := by
  intro Q B A F T K
  have hT : T = !![3, 0, 0; 0, 2, 1; 0, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, F, B, Q, Matrix.mul_apply]
  have hTi : (!![3, 0, 0; 0, 2, 1; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![1 / 3, 0, 0; 0, 1, -1; 0, -1, 2] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hTinv : T⁻¹ = !![1 / 3, 0, 0; 0, 1, -1; 0, -1, 2] := by
    rw [hT]
    exact Matrix.inv_eq_right_inv hTi
  have hS : Q * T⁻¹ * Qᴴ = !![1 / 3] := by
    rw [hTinv]
    ext i j
    fin_cases i
    fin_cases j
    simp [Q, Matrix.mul_apply, Fin.sum_univ_succ]
  have hSi : (!![1 / 3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hH : constrainedMinimizer T⁻¹ Q = !![1; 0; 0] := by
    rw [constrainedMinimizer, hS, hSi, hTinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
        vecHead, vecTail, Function.swap]
  have hK : K = !![0, 0, 0; 0, 1, -1; 0, -1, 2] := by
    change (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ = _
    rw [hH, hTinv, Matrix.one_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_succ]
  have hFA : F * A = !![0; 1; 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, A, Matrix.mul_apply, Fin.sum_univ_succ]
  have hTheta : Aᴴ * (F * A) - (F * A)ᴴ * K * (F * A) = !![-1] := by
    rw [hFA, hK]
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨?_, ?_, ?_, ?_, Matrix.one_mul B, Matrix.conjTranspose_one, ?_, ?_, ?_, ?_⟩
  · rw [hT]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
    have hx2 := dotProduct_star_self_pos_iff.2 hx
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hx2 ⊢
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (2 * x 2 + 3 * x 1)]
  · rw [hS, Matrix.det_fin_one_of]
    exact isUnit_iff_ne_zero.2 (by norm_num)
  · ext i j
    fin_cases i
    fin_cases j
    simp [B, A, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i
    fin_cases j
    simp [Q, A, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hTheta]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
    norm_num
  · rw [hFA]
    intro h
    have h10 := congrFun (congrFun h 1) 0
    simp at h10
  · rw [hK, hFA]
    intro h
    have h10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ] at h10
  · rw [hTheta]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00

omit [DecidableEq σ] [DecidableEq κ] in
/-- **The pulled form is the pull-back of the penalised form plus the second penalty**: for
`Π = 1 - A B` with `B A = R`, `Q A = 0` and `R B = B`, `B Π = 0` and `Q Π = Q`, so
`Πᴴ F Π + Bᴴ B + Qᴴ W Q = Πᴴ (F + Bᴴ B + Qᴴ W Q) Π + Bᴴ B`. -/
theorem conjTranspose_mul_mul_add_eq_of_mul_eq {F : Matrix ι ι 𝕜} {B : Matrix σ ι 𝕜}
    {Q : Matrix κ ι 𝕜} (W : Matrix κ κ 𝕜) {A : Matrix ι σ 𝕜} {R : Matrix σ σ 𝕜}
    (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B) :
    (1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q =
      (1 - A * B)ᴴ * (F + Bᴴ * B + Qᴴ * W * Q) * (1 - A * B) + Bᴴ * B := by
  have hBP : B * (1 - A * B) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hBA, hRB, sub_self]
  have hQP : Q * (1 - A * B) = Q := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQA, Matrix.zero_mul, sub_zero]
  have hPQ : (1 - A * B)ᴴ * Qᴴ = Qᴴ := by
    rw [← conjTranspose_mul, hQP]
  have e1 : (1 - A * B)ᴴ * (Bᴴ * B) * (1 - A * B) = 0 := by
    calc (1 - A * B)ᴴ * (Bᴴ * B) * (1 - A * B) = (1 - A * B)ᴴ * Bᴴ * (B * (1 - A * B)) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hBP, Matrix.mul_zero]
  have e2 : (1 - A * B)ᴴ * (Qᴴ * W * Q) * (1 - A * B) = Qᴴ * W * Q := by
    calc (1 - A * B)ᴴ * (Qᴴ * W * Q) * (1 - A * B) =
          (1 - A * B)ᴴ * Qᴴ * W * (Q * (1 - A * B)) := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * W * Q := by rw [hPQ, hQP]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, add_zero]
  abel

omit [DecidableEq σ] [DecidableEq κ] in
/-- **The pulled penalised form is positive definite**: for `T = F + Bᴴ B + Qᴴ W Q` positive
definite, `B A = R`, `Q A = 0` and `R B = B`, the form `Πᴴ F Π + Bᴴ B + Qᴴ W Q` with
`Π = 1 - A B` is positive definite. It is `Πᴴ T Π + Bᴴ B`
(`Matrix.conjTranspose_mul_mul_add_eq_of_mul_eq`), whose value at `x` is
`⟪Π x, T Π x⟫ + ‖B x‖²`; both vanish only if `Π x = 0` and `B x = 0`, and then
`x = Π x + A B x = 0`. -/
theorem PosDef.conjTranspose_mul_mul_add_of_mul_eq {T F : Matrix ι ι 𝕜} (hT : T.PosDef)
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜}
    {R : Matrix σ σ 𝕜} (hTF : T = F + Bᴴ * B + Qᴴ * W * Q) (hBA : B * A = R) (hQA : Q * A = 0)
    (hRB : R * B = B) :
    ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q).PosDef := by
  rw [conjTranspose_mul_mul_add_eq_of_mul_eq W hBA hQA hRB, ← hTF]
  refine PosDef.of_dotProduct_mulVec_pos
    ((isHermitian_conjTranspose_mul_mul _ hT.isHermitian).add
      (isHermitian_conjTranspose_mul_self B)) fun x hx ↦ ?_
  have key : star x ⬝ᵥ (((1 - A * B)ᴴ * T * (1 - A * B) + Bᴴ * B) *ᵥ x) =
      star ((1 - A * B) *ᵥ x) ⬝ᵥ (T *ᵥ ((1 - A * B) *ᵥ x)) + star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    simp only [add_mulVec, dotProduct_add, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec]
  rw [key]
  by_cases hP : (1 - A * B) *ᵥ x = 0
  · have hBx : B *ᵥ x ≠ 0 := by
      intro hB
      apply hx
      have h := hP
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hB, mulVec_zero, sub_zero] at h
      exact h
    rw [hP, star_zero, zero_dotProduct, zero_add]
    exact dotProduct_star_self_pos_iff.2 hBx
  · exact add_pos_of_pos_of_nonneg (hT.dotProduct_mulVec_pos hP) (dotProduct_star_self_nonneg _)

omit [DecidableEq σ] [DecidableEq κ] in
/-- **The inverse of the pulled penalised form**: let `T = F + Bᴴ B + Qᴴ W Q` be invertible and
Hermitian, `B A = R`, `Q A = 0`, `R B = B`, `Rᴴ = R` and `A R = A`; put `G = T⁻¹`, `Π = 1 - A B`
and `Θ₀ = Aᴴ (F A) - (F A)ᴴ G (F A)`. For every `N₀` with `(R - Θ₀) N₀ = R` the pulled form
`Πᴴ F Π + Bᴴ B + Qᴴ W Q` has the inverse `G - (A - G (F A)) N₀ (Aᴴ - (F A)ᴴ G) + A Aᴴ`. Proof: the
form is `Πᴴ T Π + Bᴴ B` (`Matrix.conjTranspose_mul_mul_add_eq_of_mul_eq`); `G Bᴴ = A - G (F A)` and
`B G Bᴴ = R - Θ₀` by the Ward identity with a defect, so `Y = G - G Bᴴ N₀ B G` has `B Y = 0` and
`T Y = 1 - Bᴴ N₀ B G`; with `Π A = 0`, `Πᴴ Bᴴ = 0` and `Bᴴ R = Bᴴ` the product with `Y + A Aᴴ` is
`Πᴴ + Bᴴ Aᴴ = 1`. At `F A = 0`, `N₀ = R` is admissible and the inverse is `G`. -/
theorem inv_conjTranspose_mul_mul_add_eq_of_wardDefect {T F : Matrix ι ι 𝕜} (hT : IsUnit T.det)
    (hTh : Tᴴ = T) {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜}
    {R N : Matrix σ σ 𝕜} (hTF : T = F + Bᴴ * B + Qᴴ * W * Q) (hBA : B * A = R)
    (hQA : Q * A = 0) (hRB : R * B = B) (hRh : Rᴴ = R) (hAR : A * R = A)
    (hN : (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) * N = R) :
    ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ =
      T⁻¹ - (A - T⁻¹ * (F * A)) * N * (Aᴴ - (F * A)ᴴ * T⁻¹) + A * Aᴴ := by
  have hTA : T * A = F * A + Bᴴ := by
    rw [hTF]
    exact add_conjTranspose_mul_add_mul_mul_eq W hBA hQA hRB hRh
  have hGB : T⁻¹ * Bᴴ = A - T⁻¹ * (F * A) := by
    have hB : Bᴴ = T * A - F * A := by rw [hTA, add_sub_cancel_left]
    rw [hB, Matrix.mul_sub, ← Matrix.mul_assoc, nonsing_inv_mul _ hT, Matrix.one_mul]
  have hBG : B * T⁻¹ = Aᴴ - (F * A)ᴴ * T⁻¹ := by
    have h := congrArg conjTranspose hGB
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hTh,
      conjTranspose_sub, conjTranspose_mul, conjTranspose_nonsing_inv, hTh] at h
  have hBGB : B * T⁻¹ * Bᴴ = R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A)) := by
    rw [Matrix.mul_assoc, hGB, Matrix.mul_sub, hBA, ← Matrix.mul_assoc, hBG, Matrix.sub_mul]
  have hBY : B * (T⁻¹ - T⁻¹ * Bᴴ * N * B * T⁻¹) = 0 := by
    have e : B * (T⁻¹ * Bᴴ * N * B * T⁻¹) = B * T⁻¹ * Bᴴ * N * (B * T⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, e, hBGB, hN, ← Matrix.mul_assoc, hRB, sub_self]
  have hPA : (1 - A * B) * A = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hBA, hAR, sub_self]
  have hBP : B * (1 - A * B) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hBA, hRB, sub_self]
  have hPB : (1 - A * B)ᴴ * Bᴴ = 0 := by
    rw [← conjTranspose_mul, hBP, conjTranspose_zero]
  have hBR : Bᴴ * R = Bᴴ := by
    have h := congrArg conjTranspose hRB
    rwa [conjTranspose_mul, hRh] at h
  have hPY : (1 - A * B) * (T⁻¹ - T⁻¹ * Bᴴ * N * B * T⁻¹) = T⁻¹ - T⁻¹ * Bᴴ * N * B * T⁻¹ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc A B, hBY, Matrix.mul_zero, sub_zero]
  have hTY : T * (T⁻¹ - T⁻¹ * Bᴴ * N * B * T⁻¹) = 1 - Bᴴ * N * B * T⁻¹ := by
    rw [Matrix.mul_sub, mul_nonsing_inv _ hT]
    congr 1
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hT, Matrix.one_mul]
  have hX : T⁻¹ - (A - T⁻¹ * (F * A)) * N * (Aᴴ - (F * A)ᴴ * T⁻¹) + A * Aᴴ =
      T⁻¹ - T⁻¹ * Bᴴ * N * B * T⁻¹ + A * Aᴴ := by
    rw [← hGB, ← hBG]
    simp only [Matrix.mul_assoc]
  have t1 : (1 - A * B)ᴴ * T * (1 - A * B) * (T⁻¹ - T⁻¹ * Bᴴ * N * B * T⁻¹) =
      (1 - A * B)ᴴ := by
    have e : (1 - A * B)ᴴ * (Bᴴ * N * B * T⁻¹) = (1 - A * B)ᴴ * Bᴴ * (N * B * T⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (1 - A * B), hPY, Matrix.mul_assoc, hTY, Matrix.mul_sub,
      Matrix.mul_one, e, hPB, Matrix.zero_mul, sub_zero]
  have t2 : (1 - A * B)ᴴ * T * (1 - A * B) * (A * Aᴴ) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (1 - A * B) A, hPA, Matrix.mul_zero,
      Matrix.zero_mul]
  have t3 : Bᴴ * B * (T⁻¹ - T⁻¹ * Bᴴ * N * B * T⁻¹) = 0 := by
    rw [Matrix.mul_assoc, hBY, Matrix.mul_zero]
  have t4 : Bᴴ * B * (A * Aᴴ) = Bᴴ * Aᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ B A, hBA, hBR]
  rw [hX]
  refine Matrix.inv_eq_right_inv ?_
  rw [conjTranspose_mul_mul_add_eq_of_mul_eq W hBA hQA hRB, ← hTF, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, t1, t2, t3, t4, add_zero, zero_add, conjTranspose_sub,
    conjTranspose_one, conjTranspose_mul, sub_add_cancel]

omit [DecidableEq σ] in
/-- **The Schur complement of a constraint for a positive definite form is invertible on the
range of `R`**: for `T` positive definite, `B A = R`, `R B = B` and `Rᴴ = R`, some `N` has
`(B T⁻¹ Bᴴ) N = R`; one is `(B T⁻¹ Bᴴ + (1 - R))⁻¹ R`. The kernel of `B T⁻¹ Bᴴ` lies in that of
`R`: `⟪v, B T⁻¹ Bᴴ v⟫ = ⟪Bᴴ v, T⁻¹ Bᴴ v⟫` vanishes only at `Bᴴ v = 0`, as `T⁻¹` is positive
definite, and then `‖R v‖² = ⟪v, B A v⟫ = ⟪Bᴴ v, A v⟫ = 0`. No smallness is used. This is
`Matrix.PosDef.exists_mul_mul_conjTranspose_mul_eq` without the first constraint. -/
theorem PosDef.exists_mul_inv_mul_conjTranspose_mul_eq {T : Matrix ι ι 𝕜} (hT : T.PosDef)
    {B : Matrix σ ι 𝕜} {A : Matrix ι σ 𝕜} {R : Matrix σ σ 𝕜} (hBA : B * A = R)
    (hRB : R * B = B) (hRh : Rᴴ = R) :
    ∃ N : Matrix σ σ 𝕜, B * T⁻¹ * Bᴴ * N = R := by
  classical
  have hG : T⁻¹.PosDef := hT.inv
  generalize T⁻¹ = G at hG ⊢
  have hRR : R * R = R := by
    calc R * R = R * (B * A) := by rw [hBA]
      _ = R * B * A := (Matrix.mul_assoc _ _ _).symm
      _ = R := by rw [hRB, hBA]
  have hRS : R * (B * G * Bᴴ) = B * G * Bᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRB]
  have hkey : ∀ v : σ → 𝕜, (B * G * Bᴴ) *ᵥ v = 0 → R *ᵥ v = 0 := by
    intro v hv
    obtain ⟨u, hu⟩ : ∃ u, Bᴴ *ᵥ v = u := ⟨_, rfl⟩
    have hu0 : u = 0 := by
      by_contra hne
      have hpos := hG.dotProduct_mulVec_pos hne
      have h2 : star v ⬝ᵥ ((B * G * Bᴴ) *ᵥ v) = star u ⬝ᵥ (G *ᵥ u) := by
        rw [← hu, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) B, star_mulVec,
          conjTranspose_conjTranspose]
      rw [← h2, hv, dotProduct_zero] at hpos
      exact lt_irrefl _ hpos
    have hRv : star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = 0 := by
      have e1 : star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = star v ⬝ᵥ ((B * A) *ᵥ v) := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hRh, hRR, hBA]
      have e2 : star v ⬝ᵥ ((B * A) *ᵥ v) = star u ⬝ᵥ (A *ᵥ v) := by
        rw [← mulVec_mulVec, dotProduct_mulVec (star v) B, ← hu, star_mulVec,
          conjTranspose_conjTranspose]
      rw [e1, e2, hu0, star_zero, zero_dotProduct]
    exact dotProduct_star_self_eq_zero.1 hRv
  have hinj : Function.Injective (B * G * Bᴴ + (1 - R)).mulVec := by
    intro x y hxy
    have hz : (B * G * Bᴴ + (1 - R)) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have hSz : (B * G * Bᴴ) *ᵥ (x - y) = 0 := by
      have h6 := congrArg (R *ᵥ ·) hz
      simp only [mulVec_mulVec, Matrix.mul_add, hRS, Matrix.mul_sub, Matrix.mul_one, hRR,
        sub_self, add_zero, mulVec_zero] at h6
      exact h6
    have hz' : x - y = R *ᵥ (x - y) := by
      rw [add_mulVec, hSz, zero_add, sub_mulVec, one_mulVec] at hz
      exact sub_eq_zero.1 hz
    rw [← sub_eq_zero, hz', hkey _ hSz]
  have hM : IsUnit (B * G * Bᴴ + (1 - R)).det :=
    (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 hinj)
  have hRM : R * (B * G * Bᴴ + (1 - R)) = B * G * Bᴴ := by
    rw [Matrix.mul_add, hRS, Matrix.mul_sub, Matrix.mul_one, hRR, sub_self, add_zero]
  refine ⟨(B * G * Bᴴ + (1 - R))⁻¹ * R, ?_⟩
  calc B * G * Bᴴ * ((B * G * Bᴴ + (1 - R))⁻¹ * R)
      = R * (B * G * Bᴴ + (1 - R)) * ((B * G * Bᴴ + (1 - R))⁻¹ * R) := by rw [hRM]
    _ = R * ((B * G * Bᴴ + (1 - R)) * (B * G * Bᴴ + (1 - R))⁻¹) * R := by
        simp only [Matrix.mul_assoc]
    _ = R := by rw [mul_nonsing_inv _ hM, Matrix.mul_one, hRR]

omit [DecidableEq σ] [DecidableEq κ] in
/-- **The inverse of `R - Θ₀` on the range of `R` exists**: for `T = F + Bᴴ B + Qᴴ W Q` positive
definite, `B A = R`, `Q A = 0`, `R B = B` and `Rᴴ = R`, some `N₀` has `(R - Θ₀) N₀ = R`, where
`Θ₀ = Aᴴ (F A) - (F A)ᴴ T⁻¹ (F A)`: by the Ward identity with a defect, `T A = F A + Bᴴ`, so
`B T⁻¹ Bᴴ = R - Θ₀`, and `Matrix.PosDef.exists_mul_inv_mul_conjTranspose_mul_eq` applies. No
smallness of `Θ₀` is used. It is the `N₀` of
`Matrix.inv_conjTranspose_mul_mul_add_eq_of_wardDefect`. -/
theorem PosDef.exists_sub_mul_eq_of_wardDefect_inv {T F : Matrix ι ι 𝕜} (hT : T.PosDef)
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜}
    {R : Matrix σ σ 𝕜} (hTF : T = F + Bᴴ * B + Qᴴ * W * Q) (hBA : B * A = R) (hQA : Q * A = 0)
    (hRB : R * B = B) (hRh : Rᴴ = R) :
    ∃ N : Matrix σ σ 𝕜, (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) * N = R := by
  have hTu : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hT.isUnit
  have hTh : Tᴴ = T := hT.isHermitian.eq
  have hTA : T * A = F * A + Bᴴ := by
    rw [hTF]
    exact add_conjTranspose_mul_add_mul_mul_eq W hBA hQA hRB hRh
  have hGB : T⁻¹ * Bᴴ = A - T⁻¹ * (F * A) := by
    have hB : Bᴴ = T * A - F * A := by rw [hTA, add_sub_cancel_left]
    rw [hB, Matrix.mul_sub, ← Matrix.mul_assoc, nonsing_inv_mul _ hTu, Matrix.one_mul]
  have hBG : B * T⁻¹ = Aᴴ - (F * A)ᴴ * T⁻¹ := by
    have h := congrArg Matrix.conjTranspose hGB
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hTh,
      conjTranspose_sub, conjTranspose_mul, conjTranspose_nonsing_inv, hTh] at h
  have hBGB : B * T⁻¹ * Bᴴ = R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A)) := by
    rw [Matrix.mul_assoc, hGB, Matrix.mul_sub, hBA, ← Matrix.mul_assoc, hBG, Matrix.sub_mul]
  obtain ⟨N, hN⟩ := hT.exists_mul_inv_mul_conjTranspose_mul_eq hBA hRB hRh
  exact ⟨N, by rw [← hBGB]; exact hN⟩

omit [DecidableEq σ] in
/-- **The penalised form at the doubly constrained minimiser**: for `T = F + Bᴴ B + Qᴴ W Q`
invertible and Hermitian, `B A = R`, `Q A = 0`, `R B = B`, `Rᴴ = R`,
`H = constrainedMinimizer T⁻¹ Q`, `K = (1 - H Q) T⁻¹` and any `N`, the matrix
`M = H + (A - K (F A)) N (F A)ᴴ H` has `T M = Qᴴ Λ + Bᴴ N (F A)ᴴ H` with
`Λ = (Q T⁻¹ Qᴴ)⁻¹ + Hᴴ (F A) N (F A)ᴴ H`: `T H = Qᴴ (Q T⁻¹ Qᴴ)⁻¹`, `T K = 1 - Qᴴ Hᴴ` and
`T A = F A + Bᴴ`, so `T (A - K (F A)) = Bᴴ + Qᴴ Hᴴ (F A)`. -/
theorem mul_constrainedMinimizer_inv_add_eq_of_wardDefect {T F : Matrix ι ι 𝕜}
    (hT : IsUnit T.det) (hTh : Tᴴ = T) {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜}
    {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜} {R : Matrix σ σ 𝕜} (N : Matrix σ σ 𝕜)
    (hTF : T = F + Bᴴ * B + Qᴴ * W * Q) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R) :
    T * (constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
      (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q) =
      Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ + (constrainedMinimizer T⁻¹ Q)ᴴ * (F * A) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q) + Bᴴ * (N * ((F * A)ᴴ * constrainedMinimizer T⁻¹ Q)) := by
  have hTA : T * A = F * A + Bᴴ := by
    rw [hTF]
    exact add_conjTranspose_mul_add_mul_mul_eq W hBA hQA hRB hRh
  have hTH : T * constrainedMinimizer T⁻¹ Q = Qᴴ * (Q * T⁻¹ * Qᴴ)⁻¹ := by
    rw [constrainedMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hT,
      Matrix.one_mul]
  have hGh : (T⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_nonsing_inv, hTh]
  have hTK : T * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) =
      1 - Qᴴ * (constrainedMinimizer T⁻¹ Q)ᴴ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, mul_nonsing_inv _ hT,
      conjTranspose_constrainedMinimizer hGh]
    congr 1
    simp only [← Matrix.mul_assoc, hTH]
  have hTAK : T * (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) =
      Bᴴ + Qᴴ * ((constrainedMinimizer T⁻¹ Q)ᴴ * (F * A)) := by
    rw [Matrix.mul_sub, hTA, ← Matrix.mul_assoc, hTK, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc Qᴴ]
    abel
  have e : T * ((A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ *
      constrainedMinimizer T⁻¹ Q) = T * (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
        (F * A)) * (N * ((F * A)ᴴ * constrainedMinimizer T⁻¹ Q)) := by
    simp only [Matrix.mul_assoc]
  have e2 : Qᴴ * ((constrainedMinimizer T⁻¹ Q)ᴴ * (F * A)) *
      (N * ((F * A)ᴴ * constrainedMinimizer T⁻¹ Q)) = Qᴴ * ((constrainedMinimizer T⁻¹ Q)ᴴ *
        (F * A) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, hTH, e, hTAK, Matrix.add_mul, e2, Matrix.mul_add]
  abel

omit [DecidableEq σ] in
/-- **The effective coarse form of the pulled penalised form** (the identity of the inverse
Schur complements): let `T = F + Bᴴ B + Qᴴ W Q` be positive definite, `Q T⁻¹ Qᴴ` invertible,
`B A = R`, `Q A = 0`, `R B = B` and `Rᴴ = R`; put `H = constrainedMinimizer T⁻¹ Q`,
`K = (1 - H Q) T⁻¹`, `Θ = Aᴴ (F A) - (F A)ᴴ K (F A)` and `Π = 1 - A B`. For every `N` with
`(R - Θ) N = R`, the pulled form `T_π = Πᴴ F Π + Bᴴ B + Qᴴ W Q` (positive definite,
`Matrix.PosDef.conjTranspose_mul_mul_add_of_mul_eq`) has
`(Q T_π⁻¹ Qᴴ)⁻¹ = (Q T⁻¹ Qᴴ)⁻¹ + Hᴴ (F A) N (F A)ᴴ H`. Proof: the doubly constrained minimiser
`M = H + (A - K (F A)) N (F A)ᴴ H` has `Q M = 1` and `B M = 0`
(`Matrix.mul_constrainedMinimizer_add_of_wardDefect`), hence `Π M = M`, and
`T M = Qᴴ Λ + Bᴴ N (F A)ᴴ H` (`Matrix.mul_constrainedMinimizer_inv_add_eq_of_wardDefect`); with
`T_π = Πᴴ T Π + Bᴴ B`, `Πᴴ Qᴴ = Qᴴ` and `Πᴴ Bᴴ = 0` this gives `T_π M = Qᴴ Λ`, so `M = T_π⁻¹ Qᴴ Λ`
and `Q T_π⁻¹ Qᴴ Λ = Q M = 1`. At `F A = 0` the two effective forms agree. -/
theorem inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect {T F : Matrix ι ι 𝕜} (hT : T.PosDef)
    {Q : Matrix κ ι 𝕜} {B : Matrix σ ι 𝕜} {W : Matrix κ κ 𝕜} {A : Matrix ι σ 𝕜}
    {R N : Matrix σ σ 𝕜} (hTF : T = F + Bᴴ * B + Qᴴ * W * Q)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) (hBA : B * A = R) (hQA : Q * A = 0) (hRB : R * B = B)
    (hRh : Rᴴ = R)
    (hN : (R - (Aᴴ * (F * A) - (F * A)ᴴ * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) *
      (F * A))) * N = R) :
    (Q * ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ * Qᴴ)⁻¹ =
      (Q * T⁻¹ * Qᴴ)⁻¹ + (constrainedMinimizer T⁻¹ Q)ᴴ * (F * A) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q := by
  have hTu : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hT.isUnit
  have hTh : Tᴴ = T := hT.isHermitian.eq
  have hπu : IsUnit ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q).det :=
    (isUnit_iff_isUnit_det _).1 (hT.conjTranspose_mul_mul_add_of_mul_eq hTF hBA hQA hRB).isUnit
  obtain ⟨hQM, hBM, -⟩ :=
    mul_constrainedMinimizer_add_of_wardDefect hTu hTh hTF hS hBA hQA hRB hRh hN
  have hBP : B * (1 - A * B) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hBA, hRB, sub_self]
  have hQP : Q * (1 - A * B) = Q := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQA, Matrix.zero_mul, sub_zero]
  have hPB : (1 - A * B)ᴴ * Bᴴ = 0 := by
    rw [← conjTranspose_mul, hBP, conjTranspose_zero]
  have hPQ : (1 - A * B)ᴴ * Qᴴ = Qᴴ := by
    rw [← conjTranspose_mul, hQP]
  have hPM : (1 - A * B) * (constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) *
      T⁻¹ * (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q) =
      constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
        (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc A B, hBM, Matrix.mul_zero, sub_zero]
  have a1 : (1 - A * B)ᴴ * T * (1 - A * B) * (constrainedMinimizer T⁻¹ Q +
      (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q) =
      (1 - A * B)ᴴ * (T * (constrainedMinimizer T⁻¹ Q +
        (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ *
          constrainedMinimizer T⁻¹ Q)) := by
    rw [Matrix.mul_assoc _ (1 - A * B), hPM, Matrix.mul_assoc]
  have a2 : Bᴴ * B * (constrainedMinimizer T⁻¹ Q +
      (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q) = 0 := by
    rw [Matrix.mul_assoc, hBM, Matrix.mul_zero]
  have a3 : (1 - A * B)ᴴ * (T * (constrainedMinimizer T⁻¹ Q +
      (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ * (F * A)) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q)) =
      Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ + (constrainedMinimizer T⁻¹ Q)ᴴ * (F * A) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q) := by
    rw [mul_constrainedMinimizer_inv_add_eq_of_wardDefect hTu hTh N hTF hBA hQA hRB hRh,
      Matrix.mul_add, ← Matrix.mul_assoc (1 - A * B)ᴴ Qᴴ, hPQ, ← Matrix.mul_assoc (1 - A * B)ᴴ Bᴴ,
      hPB, Matrix.zero_mul, add_zero]
  have hπM : ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q) *
      (constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
        (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q) =
      Qᴴ * ((Q * T⁻¹ * Qᴴ)⁻¹ + (constrainedMinimizer T⁻¹ Q)ᴴ * (F * A) * N * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q) := by
    rw [conjTranspose_mul_mul_add_eq_of_mul_eq W hBA hQA hRB, ← hTF, Matrix.add_mul, a1, a2,
      add_zero, a3]
  refine Matrix.inv_eq_right_inv ?_
  calc Q * ((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ * Qᴴ *
        ((Q * T⁻¹ * Qᴴ)⁻¹ + (constrainedMinimizer T⁻¹ Q)ᴴ * (F * A) * N * (F * A)ᴴ *
          constrainedMinimizer T⁻¹ Q)
      = Q * (((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q)⁻¹ *
        (((1 - A * B)ᴴ * F * (1 - A * B) + Bᴴ * B + Qᴴ * W * Q) *
          (constrainedMinimizer T⁻¹ Q + (A - (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ *
            (F * A)) * N * (F * A)ᴴ * constrainedMinimizer T⁻¹ Q))) := by
        rw [hπM]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [← Matrix.mul_assoc _ _ (constrainedMinimizer T⁻¹ Q + _),
        nonsing_inv_mul _ hπu, Matrix.one_mul, hQM]

/-- **Joint witness of the hypotheses of
`Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect`,
`Matrix.inv_conjTranspose_mul_mul_add_eq_of_wardDefect` and
`Matrix.PosDef.conjTranspose_mul_mul_add_of_mul_eq`** on `ℝ³` with one constraint and one gauge
row: `Q = (1 0 0)`, `B = (0 0 1)`, `A = e₃`, `R = W = 1`, `F = (2 0 1; 0 2 0; 1 0 0)`. Then
`T = F + Bᴴ B + Qᴴ Q = (3 0 1; 0 2 0; 1 0 1)` is positive definite,
`T⁻¹ = (1/2 0 -1/2; 0 1/2 0; -1/2 0 3/2)`, `Q T⁻¹ Qᴴ = 1/2`, `H = (1, 0, -1)ᵀ`, `F A = e₁`,
`K (F A) = 0` and `Θ = 0`, so `N = 1`; `Θ₀ = -1/2`, so `N₀ = 2/3` (computed in the proof). The
pulled form is `diag(3, 2, 1)`: `(Q T_π⁻¹ Qᴴ)⁻¹ = 3 = 2 + 1`, and its inverse
`diag(1/3, 1/2, 1)` is the right side of the second identity.

Exercises: (i) premise satisfiability of the three theorems (every hypothesis holds jointly here,
`A R = A` included); (iii) non-degeneracy, stated in the same example: the Ward defect `F A` is not
`0`, the correction `Hᴴ (F A) N (F A)ᴴ H` of the effective form is not `0` (so the effective forms
of `T` and of the pulled form differ), and `Θ₀` is not `0` (so `N₀` is not `R`). Not (ii). -/
theorem inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect_witness :
    let Q : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]
    let B : Matrix (Fin 1) (Fin 3) ℝ := !![0, 0, 1]
    let A : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
    let F : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 2, 0; 1, 0, 0]
    let T : Matrix (Fin 3) (Fin 3) ℝ := F + Bᴴ * B + Qᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q
    let K : Matrix (Fin 3) (Fin 3) ℝ := (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹
    T.PosDef ∧ IsUnit (Q * T⁻¹ * Qᴴ).det ∧ B * A = 1 ∧ Q * A = 0 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * B = B ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴴ = 1 ∧
      A * (1 : Matrix (Fin 1) (Fin 1) ℝ) = A ∧
      (1 - (Aᴴ * (F * A) - (F * A)ᴴ * K * (F * A))) * (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (1 - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) * !![2 / 3] = 1 ∧
      F * A ≠ 0 ∧
      (constrainedMinimizer T⁻¹ Q)ᴴ * (F * A) * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (F * A)ᴴ *
        constrainedMinimizer T⁻¹ Q ≠ 0 ∧
      Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A) ≠ 0 := by
  intro Q B A F T K
  have hT : T = !![3, 0, 1; 0, 2, 0; 1, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, F, B, Q, Matrix.mul_apply]
  have hTi : (!![3, 0, 1; 0, 2, 0; 1, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![1 / 2, 0, -1 / 2; 0, 1 / 2, 0; -1 / 2, 0, 3 / 2] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hTinv : T⁻¹ = !![1 / 2, 0, -1 / 2; 0, 1 / 2, 0; -1 / 2, 0, 3 / 2] := by
    rw [hT]
    exact Matrix.inv_eq_right_inv hTi
  have hS : Q * T⁻¹ * Qᴴ = !![1 / 2] := by
    rw [hTinv]
    ext i j
    fin_cases i
    fin_cases j
    simp [Q, Matrix.mul_apply, Fin.sum_univ_succ]
  have hSi : (!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hH : constrainedMinimizer T⁻¹ Q = !![1; 0; -1] := by
    rw [constrainedMinimizer, hS, hSi, hTinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
        vecHead, vecTail, Function.swap]
  have hK : K = !![0, 0, 0; 0, 1 / 2, 0; 0, 0, 1] := by
    change (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ = _
    rw [hH, hTinv, Matrix.one_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hFA : F * A = !![1; 0; 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, A, Matrix.mul_apply, Fin.sum_univ_succ]
  have hTheta : Aᴴ * (F * A) - (F * A)ᴴ * K * (F * A) = 0 := by
    rw [hFA, hK]
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_succ]
  have hTheta0 : Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A) = !![-1 / 2] := by
    rw [hFA, hTinv]
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_succ]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, Matrix.one_mul B, Matrix.conjTranspose_one, Matrix.mul_one A, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hT]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
    have hx2 := dotProduct_star_self_pos_iff.2 hx
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hx2 ⊢
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 2)]
  · rw [hS, Matrix.det_fin_one_of]
    exact isUnit_iff_ne_zero.2 (by norm_num)
  · ext i j
    fin_cases i
    fin_cases j
    simp [B, A, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i
    fin_cases j
    simp [Q, A, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hTheta, sub_zero, Matrix.mul_one]
  · rw [hTheta0]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
    norm_num
  · rw [hFA]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  · rw [hH, hFA]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ] at h00
  · rw [hTheta0]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00

/-- **Joint witness of the hypotheses of `Matrix.PosDef.exists_sub_mul_eq_of_wardDefect_inv`,
`Matrix.PosDef.exists_mul_inv_mul_conjTranspose_mul_eq` and
`Matrix.inv_conjTranspose_mul_mul_add_eq_of_wardDefect`** on `ℝ³` with one constraint and a
gauge condition whose projection is not `1`: `Q = (1 0 0)`, `B = (0 0 1; 0 0 0)`,
`A = (0 0; 0 0; 1 0)`, `R = diag(1, 0)`, `W = 1`, `F = (2 0 1; 0 2 0; 1 0 0)`. Then
`T = F + Bᴴ B + Qᴴ Q = (3 0 1; 0 2 0; 1 0 1)` is positive definite,
`T⁻¹ = (1/2 0 -1/2; 0 1/2 0; -1/2 0 3/2)`, `F A = (1 0; 0 0; 0 0)`, `Θ₀ = diag(-1/2, 0)`, and
`R - Θ₀ = diag(3/2, 0)` is singular; `N₀ = diag(2/3, 0)`.

Exercises: (i) premise satisfiability (every hypothesis of the three theorems holds jointly here,
`A R = A` included, and `N₀` is checked); (iii) non-degeneracy, stated in the same example:
`R ≠ 1`, `Θ₀ ≠ 0` and `det (R - Θ₀) = 0`, so `N₀` exists on the range of `R` only and is not an
inverse of `R - Θ₀`. Not (ii). -/
theorem PosDef.exists_sub_mul_eq_of_wardDefect_inv_witness :
    let Q : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]
    let B : Matrix (Fin 2) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0]
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 0, 0; 1, 0]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let F : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 2, 0; 1, 0, 0]
    let T : Matrix (Fin 3) (Fin 3) ℝ := F + Bᴴ * B + Qᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q
    T.PosDef ∧ B * A = R ∧ Q * A = 0 ∧ R * B = B ∧ Rᴴ = R ∧ A * R = A ∧
      (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))) * !![2 / 3, 0; 0, 0] = R ∧
      R ≠ 1 ∧ Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A) ≠ 0 ∧
      (R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A))).det = 0 := by
  intro Q B A R F T
  have hT : T = !![3, 0, 1; 0, 2, 0; 1, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, F, B, Q, Matrix.mul_apply, Fin.sum_univ_succ]
  have hTi : (!![3, 0, 1; 0, 2, 0; 1, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![1 / 2, 0, -1 / 2; 0, 1 / 2, 0; -1 / 2, 0, 3 / 2] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hTinv : T⁻¹ = !![1 / 2, 0, -1 / 2; 0, 1 / 2, 0; -1 / 2, 0, 3 / 2] := by
    rw [hT]
    exact Matrix.inv_eq_right_inv hTi
  have hFA : F * A = !![1, 0; 0, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, A, Matrix.mul_apply, Fin.sum_univ_succ]
  have hTheta0 : Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A) = !![-1 / 2, 0; 0, 0] := by
    rw [hFA, hTinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_succ]
  have hRT : R - (Aᴴ * (F * A) - (F * A)ᴴ * T⁻¹ * (F * A)) = !![3 / 2, 0; 0, 0] := by
    rw [hTheta0]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
    have hx2 := dotProduct_star_self_pos_iff.2 hx
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hx2 ⊢
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 2)]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, A, R, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i
    fin_cases j <;> simp [Q, A, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [R, B, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [R]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, R, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hRT]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [R] at h11
  · rw [hTheta0]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  · rw [hRT, Matrix.det_fin_two_of]
    norm_num

/-! ### The Landau pullback -/

omit [DecidableEq κ] in
/-- **The gauge-fixed pulled-back form is positive definite with the penalised form**: for the
Landau data `(D, Q', a', g, R)` (`(Dᴴ D + Q'ᴴ a' Q') g = 1`, `Q' g R = 0`, `R` a Hermitian
projection), a constraint `Q` killing the gauge directions of `ker Q'` and
`T = F + D R Dᴴ + Qᴴ W Q` positive definite, the form `Πᴴ F Π + D R Dᴴ + Qᴴ W Q` with the Landau
pullback `Π = 1 - D g R Dᴴ` is positive definite: it is the pulled form of
`Matrix.PosDef.conjTranspose_mul_mul_add_of_mul_eq` at `A = D g R`, `B = R Dᴴ`, for which
`B A = R`, `Q A = 0`, `R B = B`, `A B = D g R Dᴴ` and `Bᴴ B = D R Dᴴ`. -/
theorem PosDef.pullbackGaugeForm_of_landau {ς : Type*} [Fintype ς] {D : Matrix ι σ 𝕜}
    {Q' : Matrix ς σ 𝕜} {a' : Matrix ς ς 𝕜} {g R : Matrix σ σ 𝕜} {Q : Matrix κ ι 𝕜}
    (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0) (hRR : R * R = R)
    (hRh : Rᴴ = R) (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0) {F : Matrix ι ι 𝕜}
    {W : Matrix κ κ 𝕜} (hT : (F + D * R * Dᴴ + Qᴴ * W * Q).PosDef) :
    ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ + Qᴴ * W * Q).PosDef := by
  have hBA : R * Dᴴ * (D * g * R) = R := by
    have e : R * Dᴴ * (D * g * R) = R * (Dᴴ * D * g * R) := by simp only [Matrix.mul_assoc]
    rw [e, conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, hRR]
  have hQA : Q * (D * g * R) = 0 := mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD
  have hRB : R * (R * Dᴴ) = R * Dᴴ := by rw [← Matrix.mul_assoc, hRR]
  have hAB : D * g * R * (R * Dᴴ) = D * g * R * Dᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (D * g) R R, hRR]
  have hBB : (R * Dᴴ)ᴴ * (R * Dᴴ) = D * R * Dᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRh, ← Matrix.mul_assoc,
      Matrix.mul_assoc D R R, hRR]
  have hTF : F + D * R * Dᴴ + Qᴴ * W * Q = F + (R * Dᴴ)ᴴ * (R * Dᴴ) + Qᴴ * W * Q := by rw [hBB]
  have h := hT.conjTranspose_mul_mul_add_of_mul_eq hTF hBA hQA hRB
  rwa [hAB, hBB] at h

omit [DecidableEq κ] in
/-- **The inverse of the gauge-fixed pulled-back form**: for the Landau data `(D, Q', a', g, R)`
(`(Dᴴ D + Q'ᴴ a' Q') g = 1`, `Q' g R = 0`, `R` a Hermitian projection), a constraint `Q` killing
the gauge directions of `ker Q'`, `T = F + D R Dᴴ + Qᴴ W Q` positive definite, `P = D g R` and
`Θ₀ = Pᴴ (F P) - (F P)ᴴ T⁻¹ (F P)`: some `N₀` has `(R - Θ₀) N₀ = R`, and for every such `N₀` the
form `Πᴴ F Π + D R Dᴴ + Qᴴ W Q`, `Π = 1 - D g R Dᴴ`, has the inverse
`T⁻¹ - (P - T⁻¹ (F P)) N₀ (Pᴴ - (F P)ᴴ T⁻¹) + P Pᴴ`. These are
`Matrix.PosDef.exists_sub_mul_eq_of_wardDefect_inv` and
`Matrix.inv_conjTranspose_mul_mul_add_eq_of_wardDefect` at `A = P`, `B = R Dᴴ`, for which
`B A = R`, `Q A = 0`, `R B = B`, `A R = A`, `A B = D g R Dᴴ` and `Bᴴ B = D R Dᴴ`. No smallness of
`Θ₀` is used. -/
theorem PosDef.inv_pullbackGaugeForm_eq_of_landau {ς : Type*} [Fintype ς] {D : Matrix ι σ 𝕜}
    {Q' : Matrix ς σ 𝕜} {a' : Matrix ς ς 𝕜} {g R : Matrix σ σ 𝕜} {Q : Matrix κ ι 𝕜}
    (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0) (hRR : R * R = R)
    (hRh : Rᴴ = R) (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0) {F T : Matrix ι ι 𝕜}
    {W : Matrix κ κ 𝕜} (hTF : T = F + D * R * Dᴴ + Qᴴ * W * Q) (hT : T.PosDef) :
    (∃ N : Matrix σ σ 𝕜, (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ * T⁻¹ *
      (F * (D * g * R)))) * N = R) ∧
    ∀ N : Matrix σ σ 𝕜, (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ * T⁻¹ *
      (F * (D * g * R)))) * N = R →
      ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ =
        T⁻¹ - (D * g * R - T⁻¹ * (F * (D * g * R))) * N *
          ((D * g * R)ᴴ - (F * (D * g * R))ᴴ * T⁻¹) + D * g * R * (D * g * R)ᴴ := by
  have hBA : R * Dᴴ * (D * g * R) = R := by
    have e : R * Dᴴ * (D * g * R) = R * (Dᴴ * D * g * R) := by simp only [Matrix.mul_assoc]
    rw [e, conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, hRR]
  have hQA : Q * (D * g * R) = 0 := mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD
  have hRB : R * (R * Dᴴ) = R * Dᴴ := by rw [← Matrix.mul_assoc, hRR]
  have hAB : D * g * R * (R * Dᴴ) = D * g * R * Dᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (D * g) R R, hRR]
  have hBB : (R * Dᴴ)ᴴ * (R * Dᴴ) = D * R * Dᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRh, ← Matrix.mul_assoc,
      Matrix.mul_assoc D R R, hRR]
  have hTF' : T = F + (R * Dᴴ)ᴴ * (R * Dᴴ) + Qᴴ * W * Q := by rw [hBB]; exact hTF
  have hAR : D * g * R * R = D * g * R := by rw [Matrix.mul_assoc, hRR]
  refine ⟨hT.exists_sub_mul_eq_of_wardDefect_inv hTF' hBA hQA hRB hRh, fun N hN ↦ ?_⟩
  have h := inv_conjTranspose_mul_mul_add_eq_of_wardDefect
    ((isUnit_iff_isUnit_det T).1 hT.isUnit) hT.isHermitian.eq hTF' hBA hQA hRB hRh hAR hN
  rwa [hAB, hBB] at h

/-- **The effective coarse form of the gauge-fixed pulled-back form**: for the Landau data
`(D, Q', a', g, R)` (`(Dᴴ D + Q'ᴴ a' Q') g = 1`, `Q' g R = 0`, `R` a Hermitian projection), a
constraint `Q` killing the gauge directions of `ker Q'`, `T = F + D R Dᴴ + Qᴴ W Q` positive
definite, `Q T⁻¹ Qᴴ` invertible, `P = D g R`, `H = constrainedMinimizer T⁻¹ Q`,
`K = (1 - H Q) T⁻¹` and `Θ = Pᴴ (F P) - (F P)ᴴ K (F P)`: some `N` has `(R - Θ) N = R`, and for
every such `N` the form `T_F = Πᴴ F Π + D R Dᴴ + Qᴴ W Q`, `Π = 1 - D g R Dᴴ`, has
`(Q T_F⁻¹ Qᴴ)⁻¹ = (Q T⁻¹ Qᴴ)⁻¹ + Hᴴ (F P) N (F P)ᴴ H`. These are
`Matrix.PosDef.exists_sub_mul_eq_of_wardDefect` and
`Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect` at `A = P`, `B = R Dᴴ`. -/
theorem PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau {ς : Type*}
    [Fintype ς] {D : Matrix ι σ 𝕜} {Q' : Matrix ς σ 𝕜} {a' : Matrix ς ς 𝕜} {g R : Matrix σ σ 𝕜}
    {Q : Matrix κ ι 𝕜} (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0)
    (hRR : R * R = R) (hRh : Rᴴ = R) (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0)
    {F T : Matrix ι ι 𝕜} {W : Matrix κ κ 𝕜} (hTF : T = F + D * R * Dᴴ + Qᴴ * W * Q)
    (hT : T.PosDef) (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) :
    (∃ N : Matrix σ σ 𝕜, (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ *
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * (F * (D * g * R)))) * N = R) ∧
    ∀ N : Matrix σ σ 𝕜, (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ *
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * (F * (D * g * R)))) * N = R →
      (Q * ((1 - D * g * R * Dᴴ)ᴴ * F * (1 - D * g * R * Dᴴ) + D * R * Dᴴ + Qᴴ * W * Q)⁻¹ *
          Qᴴ)⁻¹ =
        (Q * T⁻¹ * Qᴴ)⁻¹ + (constrainedMinimizer T⁻¹ Q)ᴴ * (F * (D * g * R)) * N *
          (F * (D * g * R))ᴴ * constrainedMinimizer T⁻¹ Q := by
  have hBA : R * Dᴴ * (D * g * R) = R := by
    have e : R * Dᴴ * (D * g * R) = R * (Dᴴ * D * g * R) := by simp only [Matrix.mul_assoc]
    rw [e, conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, hRR]
  have hQA : Q * (D * g * R) = 0 := mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD
  have hRB : R * (R * Dᴴ) = R * Dᴴ := by rw [← Matrix.mul_assoc, hRR]
  have hAB : D * g * R * (R * Dᴴ) = D * g * R * Dᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (D * g) R R, hRR]
  have hBB : (R * Dᴴ)ᴴ * (R * Dᴴ) = D * R * Dᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRh, ← Matrix.mul_assoc,
      Matrix.mul_assoc D R R, hRR]
  have hTF' : T = F + (R * Dᴴ)ᴴ * (R * Dᴴ) + Qᴴ * W * Q := by rw [hBB]; exact hTF
  refine ⟨hT.exists_sub_mul_eq_of_wardDefect hTF' hS hBA hQA hRB hRh, fun N hN ↦ ?_⟩
  have h := inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect hT hTF' hS hBA hQA hRB hRh hN
  rwa [hAB, hBB] at h

/-- **Joint witness of the hypotheses of `Matrix.PosDef.pullbackGaugeForm_of_landau`,
`Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau` and
`Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau`**: two gauge sites
joined by one link and two further links, `D = (-1 1; 0 0; 0 0)`, `Q'` the mean of the sites,
`a' = 1`, `g = (Dᴴ D + Q'ᴴ Q')⁻¹ = (5/4 3/4; 3/4 5/4)`, `R = (1 -1; -1 1)/2`, the bond constraint
`Q = (0 1 0)`, `W = 1` and the form `F = (1 1 0; 1 2 1; 0 1 2)`, which couples the gauge link to
the constrained one. Then `T = F + D R Dᴴ + Qᴴ Q = (3 1 0; 1 3 1; 0 1 2)`, `P = D g R` has the
single row `(-1/2, 1/2)` on the gauge link, `Θ₀ = (3/13) R`, `N₀ = (13/10) R`, `Θ = R / 3`,
`N = (3/2) R`, and the correction of the effective form is `1/3`.

Exercises: (i) premise satisfiability (every hypothesis of the three theorems holds jointly, `N₀`
and `N` checked); (iii) non-degeneracy, stated in the same example: `R ≠ 1`, `Q' ≠ 0`, the Ward
defect `F P` is not `0`, `Θ₀ ≠ 0` with `R - Θ₀` singular (so `N₀` is not an inverse), and the
correction `Hᴴ (F P) N (F P)ᴴ H` of the effective form is not `0`. Not (ii). -/
theorem PosDef.inv_pullbackGaugeForm_eq_of_landau_witness :
    let D : Matrix (Fin 3) (Fin 2) ℝ := !![-1, 1; 0, 0; 0, 0]
    let Q' : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, 1 / 2]
    let g : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 3 / 4; 3 / 4, 5 / 4]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -1 / 2; -1 / 2, 1 / 2]
    let Q : Matrix (Fin 1) (Fin 3) ℝ := !![0, 1, 0]
    let F : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 2, 1; 0, 1, 2]
    let T : Matrix (Fin 3) (Fin 3) ℝ := F + D * R * Dᴴ + Qᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q
    (Dᴴ * D + Q'ᴴ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Q') * g = 1 ∧ Q' * g * R = 0 ∧
      R * R = R ∧ Rᴴ = R ∧ (∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0) ∧ T.PosDef ∧
      IsUnit (Q * T⁻¹ * Qᴴ).det ∧
      (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ * T⁻¹ * (F * (D * g * R)))) *
        ((13 / 10 : ℝ) • R) = R ∧
      (R - ((D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ *
        ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * (F * (D * g * R)))) *
          ((3 / 2 : ℝ) • R) = R ∧
      R ≠ 1 ∧ Q' ≠ 0 ∧ F * (D * g * R) ≠ 0 ∧
      (D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ * T⁻¹ * (F * (D * g * R)) ≠ 0 ∧
      (R - ((D * g * R)ᴴ * (F * (D * g * R)) -
        (F * (D * g * R))ᴴ * T⁻¹ * (F * (D * g * R)))).det = 0 ∧
      (constrainedMinimizer T⁻¹ Q)ᴴ * (F * (D * g * R)) * ((3 / 2 : ℝ) • R) *
        (F * (D * g * R))ᴴ * constrainedMinimizer T⁻¹ Q ≠ 0 := by
  intro D Q' g R Q F T
  have hP : D * g * R = !![-1 / 2, 1 / 2; 0, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, g, R, Matrix.mul_apply, Fin.sum_univ_succ]
  have hT : T = !![3, 1, 0; 1, 3, 1; 0, 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T, F, D, R, Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct,
        Matrix.vecHead, Matrix.vecTail]
  have hTi : (!![3, 1, 0; 1, 3, 1; 0, 1, 2] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![5 / 13, -2 / 13, 1 / 13; -2 / 13, 6 / 13, -3 / 13; 1 / 13, -3 / 13, 8 / 13] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  have hTinv : T⁻¹ =
      !![5 / 13, -2 / 13, 1 / 13; -2 / 13, 6 / 13, -3 / 13; 1 / 13, -3 / 13, 8 / 13] := by
    rw [hT]
    exact Matrix.inv_eq_right_inv hTi
  have hS : Q * T⁻¹ * Qᴴ = !![6 / 13] := by
    rw [hTinv]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ]
  have hSi : (!![6 / 13] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![13 / 6] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    norm_num
  have hH : constrainedMinimizer T⁻¹ Q = !![-1 / 3; 1; -1 / 2] := by
    rw [constrainedMinimizer, hS, hSi, hTinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
        vecHead, vecTail, Function.swap]
  have hK : (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ = !![1 / 3, 0, 0; 0, 0, 0; 0, 0, 1 / 2] := by
    rw [hH, hTinv, Matrix.one_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ]
  have hFP : F * (D * g * R) = !![-1 / 2, 1 / 2; -1 / 2, 1 / 2; 0, 0] := by
    rw [hP]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F, Matrix.mul_apply, Fin.sum_univ_succ]
  have hTheta0 : (D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ * T⁻¹ * (F * (D * g * R)) =
      !![3 / 26, -3 / 26; -3 / 26, 3 / 26] := by
    rw [hFP, hP, hTinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  have hTheta : (D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ *
      ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) * (F * (D * g * R)) =
        !![1 / 6, -1 / 6; -1 / 6, 1 / 6] := by
    rw [hK, hFP, hP]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  have hRT : R - ((D * g * R)ᴴ * (F * (D * g * R)) -
      (F * (D * g * R))ᴴ * T⁻¹ * (F * (D * g * R))) = !![5 / 13, -5 / 13; -5 / 13, 5 / 13] := by
    rw [hTheta0]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, Q', g, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i
    fin_cases j <;> norm_num [Q', g, R, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R]
  · intro v _
    have hQD : Q * D = 0 := by
      ext i j
      fin_cases i
      fin_cases j <;> simp [Q, D, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [Matrix.mulVec_mulVec, hQD, Matrix.zero_mulVec]
  · rw [hT]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
    have hx2 := dotProduct_star_self_pos_iff.2 hx
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hx2 ⊢
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0), sq_nonneg (x 1),
      sq_nonneg (x 2)]
  · rw [hS, Matrix.det_fin_one_of]
    exact isUnit_iff_ne_zero.2 (by norm_num)
  · rw [hRT]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hTheta]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [R] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [Q'] at h00
  · rw [hFP]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  · rw [hTheta0]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  · rw [hRT, Matrix.det_fin_two_of]
    norm_num
  · rw [hH, hFP]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [R, Matrix.mul_apply, Fin.sum_univ_succ] at h00

end Matrix

/-- info:
'Matrix.constrainedGreen_ker_inf_ker_eq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.constrainedGreen_ker_inf_ker_eq_sub

/-- info:
'Matrix.mul_constrainedMinimizer_sub_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_constrainedMinimizer_sub_eq_one

/-- info:
'Matrix.mul_constrainedMinimizer_sub_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_constrainedMinimizer_sub_eq_zero

/-- info:
'Matrix.real_inner_toEuclideanLin_mul_constrainedMinimizer_sub_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.real_inner_toEuclideanLin_mul_constrainedMinimizer_sub_eq_zero

/-- info:
'Matrix.add_conjTranspose_mul_add_mul_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.add_conjTranspose_mul_add_mul_mul_eq

/-- info:
'Matrix.conjTranspose_one_sub_constrainedMinimizer_mul_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.conjTranspose_one_sub_constrainedMinimizer_mul_inv

/-- info:
'Matrix.one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub

/-- info:
'Matrix.mul_one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_one_sub_constrainedMinimizer_mul_inv_mul_conjTranspose_eq_sub

/-- info:
'Matrix.mul_constrainedMinimizer_inv_eq_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_constrainedMinimizer_inv_eq_neg

/-- info:
'Matrix.toEuclideanLin_add_conjTranspose_mul_add_apply_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.toEuclideanLin_add_conjTranspose_mul_add_apply_of_mem

/-- info:
'Matrix.PosDef.isPosOn_ker_inf_ker_of_eq_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.isPosOn_ker_inf_ker_of_eq_add

/-- info:
'Matrix.constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect

/-- info:
'Matrix.mul_constrainedMinimizer_add_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_constrainedMinimizer_add_of_wardDefect

/-- info:
'Matrix.PosDef.exists_mul_mul_conjTranspose_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.exists_mul_mul_conjTranspose_mul_eq

/-- info:
'Matrix.PosDef.exists_sub_mul_eq_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.exists_sub_mul_eq_of_wardDefect

/-- info:
'Matrix.constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect_witness

/-- info:
'Matrix.conjTranspose_mul_mul_add_eq_of_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.conjTranspose_mul_mul_add_eq_of_mul_eq

/-- info:
'Matrix.PosDef.conjTranspose_mul_mul_add_of_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.conjTranspose_mul_mul_add_of_mul_eq

/-- info:
'Matrix.inv_conjTranspose_mul_mul_add_eq_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_conjTranspose_mul_mul_add_eq_of_wardDefect

/-- info:
'Matrix.mul_constrainedMinimizer_inv_add_eq_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_constrainedMinimizer_inv_add_eq_of_wardDefect

/-- info:
'Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect

/-- info:
'Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect_witness

/-- info:
'Matrix.PosDef.exists_mul_inv_mul_conjTranspose_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.exists_mul_inv_mul_conjTranspose_mul_eq

/-- info:
'Matrix.PosDef.exists_sub_mul_eq_of_wardDefect_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.exists_sub_mul_eq_of_wardDefect_inv

/-- info:
'Matrix.PosDef.exists_sub_mul_eq_of_wardDefect_inv_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.exists_sub_mul_eq_of_wardDefect_inv_witness

/-- info:
'Matrix.PosDef.pullbackGaugeForm_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.pullbackGaugeForm_of_landau

/-- info:
'Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau

/-- info:
'Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau

/-- info:
'Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau_witness
