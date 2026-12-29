/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Gram projections of matrices

For a matrix `X` with `Xᴴ X` invertible, `X (Xᴴ X)⁻¹ Xᴴ` is the orthogonal projection onto the
range of `X` (`Matrix.isStarProjection_mul_inv_mul_conjTranspose`): a star projection that fixes
the columns of `X` (`Matrix.mul_inv_mul_conjTranspose_mul_self`) and kills exactly the kernel of
`Xᴴ` (`Matrix.mul_inv_mul_conjTranspose_mulVec_eq_zero_iff`). Two star projections that fix each
other's ranges are equal (`Matrix.eq_of_isStarProjection_of_mul_eq`), and a star projection gives
the nearest point of its range (`Matrix.re_star_sub_dotProduct_sub_le`); it does not increase the
norm (`Matrix.sum_norm_sq_mulVec_le_of_isStarProjection`).

**Constrained ranges.** If `B = Δ + Aᴴ W A` is invertible, then `A B⁻¹ f = 0` iff `f = Δ λ` for
some `λ` with `A λ = 0` (`Matrix.mulVec_inv_mulVec_eq_zero_iff`). With `B` Hermitian and
`X = B⁻¹ Aᴴ`, the complementary projection `1 - X (Xᴴ X)⁻¹ Xᴴ` is therefore the orthogonal
projection onto `Δ (ker A)`: this is the form `R = I - G' Q'* (Q' G'² Q'*)⁻¹ Q' G'` of the Landau
projection of T. Bałaban, CMP 99 (1985), 389, (3.21)–(3.25), with `G' = B⁻¹`
(`Matrix.one_sub_mul_inv_mul_conjTranspose_mulVec_eq_self_iff`).
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

omit [DecidableEq n] in
/-- **The Gram projection is a star projection**: `X (Xᴴ X)⁻¹ Xᴴ` is self-adjoint and
idempotent if `Xᴴ X` is invertible. -/
theorem isStarProjection_mul_inv_mul_conjTranspose {X : Matrix n m 𝕜} (hX : IsUnit (Xᴴ * X)) :
    IsStarProjection (X * (Xᴴ * X)⁻¹ * Xᴴ) := by
  have hd : IsUnit (Xᴴ * X).det := (isUnit_iff_isUnit_det _).1 hX
  refine ⟨?_, ?_⟩
  · change X * (Xᴴ * X)⁻¹ * Xᴴ * (X * (Xᴴ * X)⁻¹ * Xᴴ) = X * (Xᴴ * X)⁻¹ * Xᴴ
    calc X * (Xᴴ * X)⁻¹ * Xᴴ * (X * (Xᴴ * X)⁻¹ * Xᴴ)
        = X * ((Xᴴ * X)⁻¹ * (Xᴴ * X)) * (Xᴴ * X)⁻¹ * Xᴴ := by simp only [Matrix.mul_assoc]
      _ = X * (Xᴴ * X)⁻¹ * Xᴴ := by rw [nonsing_inv_mul _ hd, Matrix.mul_one]
  · rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_nonsing_inv, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- The Gram projection fixes the columns of `X`. -/
theorem mul_inv_mul_conjTranspose_mul_self {X : Matrix n m 𝕜} (hX : IsUnit (Xᴴ * X)) :
    X * (Xᴴ * X)⁻¹ * Xᴴ * X = X := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hX),
    Matrix.mul_one]

/-- A square invertible matrix has full range, so its Gram projection is the identity.
This also covers the zero-dimensional space. -/
theorem mul_inv_mul_conjTranspose_eq_one_of_isUnit {X : Matrix n n 𝕜}
    (hX : IsUnit X) : X * (Xᴴ * X)⁻¹ * Xᴴ = 1 := by
  have hGram : IsUnit (Xᴴ * X) :=
    (PosDef.conjTranspose_mul_self X (mulVec_injective_of_isUnit hX)).isUnit
  have h := congrArg (fun M : Matrix n n 𝕜 ↦ M * X⁻¹)
    (mul_inv_mul_conjTranspose_mul_self hGram)
  have hcancel : X * X⁻¹ = 1 := mul_nonsing_inv X ((isUnit_iff_isUnit_det _).1 hX)
  simpa only [Matrix.mul_assoc, hcancel, Matrix.mul_one] using h

omit [DecidableEq n] in
/-- `Xᴴ` is unchanged by the Gram projection. -/
theorem conjTranspose_mul_mul_inv_mul_conjTranspose {X : Matrix n m 𝕜}
    (hX : IsUnit (Xᴴ * X)) : Xᴴ * (X * (Xᴴ * X)⁻¹ * Xᴴ) = Xᴴ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hX),
    Matrix.one_mul]

omit [DecidableEq n] in
/-- **The kernel of the Gram projection is the kernel of `Xᴴ`.** -/
theorem mul_inv_mul_conjTranspose_mulVec_eq_zero_iff {X : Matrix n m 𝕜}
    (hX : IsUnit (Xᴴ * X)) (f : n → 𝕜) :
    (X * (Xᴴ * X)⁻¹ * Xᴴ) *ᵥ f = 0 ↔ Xᴴ *ᵥ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← conjTranspose_mul_mul_inv_mul_conjTranspose hX, ← mulVec_mulVec, h, mulVec_zero]
  · rw [← mulVec_mulVec, h, mulVec_zero]

omit [DecidableEq m] [DecidableEq n] [Fintype m] in
/-- **Two star projections fixing each other's ranges are equal**: if `P' P = P` and
`P P' = P'`, then `P = P'`. -/
theorem eq_of_isStarProjection_of_mul_eq {P P' : Matrix n n 𝕜} (hP : IsStarProjection P)
    (hP' : IsStarProjection P') (h₁ : P' * P = P) (h₂ : P * P' = P') : P = P' := by
  have e₁ : star P = P := hP.isSelfAdjoint
  have e₂ : star P' = P' := hP'.isSelfAdjoint
  calc P = star P := e₁.symm
    _ = star (P' * P) := by rw [h₁]
    _ = star P * star P' := star_mul _ _
    _ = P * P' := by rw [e₁, e₂]
    _ = P' := h₂

omit [DecidableEq m] [DecidableEq n] in
/-- A map intertwines orthogonal projections if it and its adjoint preserve their ranges.
The map need not be an isometry or injective. -/
theorem mul_eq_of_isStarProjection_of_maps_fixed {P : Matrix n n 𝕜}
    {Q : Matrix m m 𝕜} {J : Matrix n m 𝕜} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q)
    (hJ : ∀ v, Q *ᵥ v = v → P *ᵥ (J *ᵥ v) = J *ᵥ v)
    (hJH : ∀ v, P *ᵥ v = v → Q *ᵥ (Jᴴ *ᵥ v) = Jᴴ *ᵥ v) :
    P * J = J * Q := by
  have h₁ : P * J * Q = J * Q := by
    apply Matrix.ext_iff_mulVec.2
    intro v
    simp only [← mulVec_mulVec]
    exact hJ _ (by rw [mulVec_mulVec, hQ.isIdempotentElem])
  have h₂ : Q * Jᴴ * P = Jᴴ * P := by
    apply Matrix.ext_iff_mulVec.2
    intro v
    simp only [← mulVec_mulVec]
    exact hJH _ (by rw [mulVec_mulVec, hP.isIdempotentElem])
  have hPH : Pᴴ = P := hP.isSelfAdjoint
  have hQH : Qᴴ = Q := hQ.isSelfAdjoint
  have h₃ := congrArg conjTranspose h₂
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hPH, hQH] at h₃
  exact h₃.symm.trans ((Matrix.mul_assoc _ _ _).symm.trans h₁)

omit [DecidableEq m] [DecidableEq n] in
/-- Orthogonal projections onto constrained images commute with a map when the operators
and the constraints intertwine in both adjoint directions. This includes finite covers;
no choice of an inverse formula for the projections is needed. -/
theorem mul_eq_of_isStarProjection_of_image_ker {r s : Type*} [Fintype r] [Fintype s]
    {P Δ : Matrix n n 𝕜} {Q δ : Matrix m m 𝕜} {A : Matrix r n 𝕜} {B : Matrix s m 𝕜}
    {J : Matrix n m 𝕜} {H : Matrix r s 𝕜}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hfixP : ∀ v, P *ᵥ v = v ↔ ∃ w, A *ᵥ w = 0 ∧ Δ *ᵥ w = v)
    (hfixQ : ∀ v, Q *ᵥ v = v ↔ ∃ w, B *ᵥ w = 0 ∧ δ *ᵥ w = v)
    (hΔ : Δ * J = J * δ) (hΔH : δ * Jᴴ = Jᴴ * Δ)
    (hA : A * J = H * B) (hAH : B * Jᴴ = Hᴴ * A) :
    P * J = J * Q := by
  apply mul_eq_of_isStarProjection_of_maps_fixed hP hQ
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := (hfixQ v).1 hv
    apply (hfixP _).2
    refine ⟨J *ᵥ w, ?_, ?_⟩
    · rw [mulVec_mulVec, hA, ← mulVec_mulVec, hw, mulVec_zero]
    · rw [mulVec_mulVec, hΔ, ← mulVec_mulVec]
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := (hfixP v).1 hv
    apply (hfixQ _).2
    refine ⟨Jᴴ *ᵥ w, ?_, ?_⟩
    · rw [mulVec_mulVec, hAH, ← mulVec_mulVec, hw, mulVec_zero]
    · rw [mulVec_mulVec, hΔH, ← mulVec_mulVec]

omit [DecidableEq n] in
/-- An isometric embedding transports an orthogonal projection exactly when it
identifies its fixed vectors. No inverse of a compressed operator is involved. -/
theorem eq_mul_mul_conjTranspose_of_isStarProjection {P : Matrix n n 𝕜}
    {Q : Matrix m m 𝕜} {J : Matrix n m 𝕜} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hJ : Jᴴ * J = 1)
    (hfix : ∀ v, P *ᵥ v = v ↔ ∃ w, Q *ᵥ w = w ∧ J *ᵥ w = v) :
    P = J * Q * Jᴴ := by
  classical
  have hQQ : Q * Q = Q := hQ.isIdempotentElem
  have hQH : Qᴴ = Q := hQ.isSelfAdjoint
  have hE : IsStarProjection (J * Q * Jᴴ) := by
    constructor
    · change J * Q * Jᴴ * (J * Q * Jᴴ) = J * Q * Jᴴ
      calc
        _ = J * Q * (Jᴴ * J) * Q * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = J * Q * Jᴴ := by rw [hJ, Matrix.mul_one, Matrix.mul_assoc J, hQQ]
    · change (J * Q * Jᴴ)ᴴ = J * Q * Jᴴ
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hQH, Matrix.mul_assoc]
  apply eq_of_isStarProjection_of_mul_eq hP hE
  · apply Matrix.ext_iff_mulVec.2
    intro v
    rw [← mulVec_mulVec]
    obtain ⟨w, hw, hv⟩ := (hfix (P *ᵥ v)).1 (by
      rw [mulVec_mulVec, hP.isIdempotentElem])
    rw [← hv]
    simp only [← mulVec_mulVec]
    rw [mulVec_mulVec w Jᴴ J, hJ, one_mulVec, hw]
  · apply Matrix.ext_iff_mulVec.2
    intro v
    rw [← mulVec_mulVec]
    apply (hfix _).2
    refine ⟨Q *ᵥ (Jᴴ *ᵥ v), ?_, ?_⟩
    · rw [mulVec_mulVec, hQQ]
    · simp only [← mulVec_mulVec]

omit [DecidableEq m] [DecidableEq n] [Fintype m] in
/-- **A star projection gives the nearest point of its range**: if `R v = v`, then
`‖f - R f‖² ≤ ‖f - v‖²`. -/
theorem re_star_sub_dotProduct_sub_le {R : Matrix n n 𝕜} (hR : IsStarProjection R)
    {v : n → 𝕜} (hv : R *ᵥ v = v) (f : n → 𝕜) :
    RCLike.re (star (f - R *ᵥ f) ⬝ᵥ (f - R *ᵥ f)) ≤ RCLike.re (star (f - v) ⬝ᵥ (f - v)) := by
  have hRR : R * R = R := hR.isIdempotentElem
  have hRs : Rᴴ = R := by rw [← star_eq_conjTranspose]; exact hR.isSelfAdjoint
  set u := f - R *ᵥ f
  set w := R *ᵥ (f - v)
  have hw : R *ᵥ f - v = w := by simp only [w, mulVec_sub, hv]
  have hfv : f - v = u + w := by rw [← hw]; simp only [u]; abel
  -- `u ⊥ w`
  have hRu : R *ᵥ u = 0 := by
    simp only [u, mulVec_sub, mulVec_mulVec, hRR, sub_self]
  have huw : star u ⬝ᵥ w = 0 := by
    simp only [w]
    rw [dotProduct_mulVec, ← hRs, ← star_mulVec, hRu, star_zero, zero_dotProduct]
  have hwu : star w ⬝ᵥ u = 0 := by
    have : star (star w ⬝ᵥ u) = star u ⬝ᵥ w := by rw [star_dotProduct, star_star]
    rw [huw, star_eq_zero] at this
    exact this
  rw [hfv, star_add, add_dotProduct, dotProduct_add, dotProduct_add, huw, hwu, add_zero,
    zero_add, map_add, le_add_iff_nonneg_right]
  exact (RCLike.nonneg_iff.1 (dotProduct_star_self_nonneg w)).1

omit [DecidableEq n] in
/-- **A star projection does not increase the norm**: `‖R w‖² = Re ⟨w, R w⟩ ≤ ‖w‖²`. -/
theorem sum_norm_sq_mulVec_le_of_isStarProjection {R : Matrix n n 𝕜} (hR : IsStarProjection R)
    (w : n → 𝕜) : ∑ x, ‖(R *ᵥ w) x‖ ^ 2 ≤ ∑ x, ‖w x‖ ^ 2 := by
  classical
  have key : ∀ P : Matrix n n 𝕜, IsStarProjection P →
      RCLike.re (star w ⬝ᵥ (P *ᵥ w)) = ∑ x, ‖(P *ᵥ w) x‖ ^ 2 := fun P hP ↦ by
    have hP' : P = Pᴴ * P := by
      rw [show Pᴴ = P from hP.isSelfAdjoint, hP.isIdempotentElem.eq]
    conv_lhs => rw [hP', ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    exact re_star_dotProduct_self _
  have h1 := key R hR
  have h2 := key (1 - R) hR.one_sub
  have h3 : RCLike.re (star w ⬝ᵥ w) = ∑ x, ‖w x‖ ^ 2 := re_star_dotProduct_self w
  rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub] at h2
  have h4 : 0 ≤ ∑ x, ‖(w - R *ᵥ w) x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

omit [DecidableEq m] in
/-- **The constrained range**: if `B = Δ + Aᴴ W A` is invertible, then `A B⁻¹ f = 0` iff
`f = Δ λ` for some `λ` with `A λ = 0`. -/
theorem mulVec_inv_mulVec_eq_zero_iff {Δ : Matrix n n 𝕜} {A : Matrix m n 𝕜} {W : Matrix m m 𝕜}
    (hB : IsUnit (Δ + Aᴴ * W * A)) (f : n → 𝕜) :
    A *ᵥ ((Δ + Aᴴ * W * A)⁻¹ *ᵥ f) = 0 ↔ ∃ l, A *ᵥ l = 0 ∧ Δ *ᵥ l = f := by
  have hd : IsUnit (Δ + Aᴴ * W * A).det := (isUnit_iff_isUnit_det _).1 hB
  have hBl : ∀ l, A *ᵥ l = 0 → (Δ + Aᴴ * W * A) *ᵥ l = Δ *ᵥ l := fun l hl ↦ by
    rw [add_mulVec, ← mulVec_mulVec, hl, mulVec_zero, add_zero]
  refine ⟨fun h ↦ ⟨_, h, ?_⟩, fun ⟨l, hl, hf⟩ ↦ ?_⟩
  · rw [← hBl _ h, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  · have e : (Δ + Aᴴ * W * A)⁻¹ *ᵥ ((Δ + Aᴴ * W * A) *ᵥ l) = l := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
    rw [← hf, ← hBl l hl, e, hl]

/-- **The Landau projection of a constrained operator** (T. Bałaban, CMP 99 (1985), 389,
(3.21)–(3.25)). Let `B = Δ + Aᴴ W A` be Hermitian and invertible, `X = B⁻¹ Aᴴ`, and `Xᴴ X`
invertible. Then `R = 1 - X (Xᴴ X)⁻¹ Xᴴ` is a star projection, and `R f = f` iff `f = Δ λ` for
some `λ` with `A λ = 0`: `R` is the orthogonal projection onto `Δ (ker A)`. -/
theorem one_sub_mul_inv_mul_conjTranspose_mulVec_eq_self_iff {Δ : Matrix n n 𝕜}
    {A : Matrix m n 𝕜} {W : Matrix m m 𝕜} (hH : Matrix.IsHermitian (Δ + Aᴴ * W * A))
    (hB : IsUnit (Δ + Aᴴ * W * A))
    (hX : IsUnit (((Δ + Aᴴ * W * A)⁻¹ * Aᴴ)ᴴ * ((Δ + Aᴴ * W * A)⁻¹ * Aᴴ))) (f : n → 𝕜) :
    (1 - (Δ + Aᴴ * W * A)⁻¹ * Aᴴ *
        (((Δ + Aᴴ * W * A)⁻¹ * Aᴴ)ᴴ * ((Δ + Aᴴ * W * A)⁻¹ * Aᴴ))⁻¹ *
        ((Δ + Aᴴ * W * A)⁻¹ * Aᴴ)ᴴ) *ᵥ f = f ↔ ∃ l, A *ᵥ l = 0 ∧ Δ *ᵥ l = f := by
  set B := Δ + Aᴴ * W * A
  set X := B⁻¹ * Aᴴ
  have hXH : Xᴴ = A * B⁻¹ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hH.inv.eq]
  rw [sub_mulVec, one_mulVec, sub_eq_self, mul_inv_mul_conjTranspose_mulVec_eq_zero_iff hX, hXH,
    ← mulVec_mulVec]
  exact mulVec_inv_mulVec_eq_zero_iff hB f

end Matrix
