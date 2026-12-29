/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.ConstrainedGreen
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The form-orthogonal projection onto a subspace and the projected Euler–Lagrange equation

For a symmetric operator `T` whose form is positive on a subspace `K` of a finite-dimensional
real inner product space, `𝔓 = 𝔊 ∘ T` (`𝔊 = Submodule.constrainedGreen`) is the projection onto
`K` orthogonal for the form of `T`: it fixes `K` (`Submodule.constrainedGreen_apply_self`) and
`x - 𝔓 x` is `T`-orthogonal to `K` (`Submodule.inner_apply_constrainedGreen` at `T x`). For an
operator `Δ` equal to `T` on `K` and `A ∈ K`, the equations `⟪δ, J + Δ A + v⟫ = 0` for `δ ∈ K` are
the projected equation `𝔓† J + Δ A + 𝔓† v = 0` and the fixed-point equation `A + 𝔊 J + 𝔊 v = 0`.

* `Submodule.comp_constrainedGreen_comp_eq_adjoint_comp`: `T 𝔓 = 𝔓† T`.
* `Submodule.forall_inner_add_eq_zero_iff_adjoint_add_eq_zero`: the projected equation.
* `Submodule.mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero`: the
  fixed-point equation, whose solutions lie in `K`;
* `Submodule.eq_sub_constrainedGreen_apply_of_sub_mem`: `x - 𝔓 x` is the only `T`-orthogonal `y`
  with `x - y ∈ K`;
* `Matrix.mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero`: the same for
  `T₁ = Δ₁ + D R Dᴴ + Qᴴ W Q` on `K = ker Q ∩ ker (R Dᴴ)`, where `T₁ = Δ₁`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Submodule ℝ E} {T : E →ₗ[ℝ] E}

/-- `⟪x, T (𝔓 y)⟫ = ⟪𝔓 x, T y⟫` for `𝔓 = 𝔊 ∘ T` and symmetric `T`. -/
theorem inner_apply_constrainedGreen_apply_comm (hT : T.IsSymmetric) (hpos : K.IsPosOn T)
    (x y : E) :
    ⟪x, T (K.constrainedGreen T hpos (T y))⟫_ℝ = ⟪(K.constrainedGreen T hpos (T x) : E), T y⟫_ℝ :=
  calc ⟪x, T (K.constrainedGreen T hpos (T y))⟫_ℝ
      = ⟪T x, (K.constrainedGreen T hpos (T y) : E)⟫_ℝ := (hT _ _).symm
    _ = ⟪(K.constrainedGreen T hpos (T y) : E), T x⟫_ℝ := real_inner_comm _ _
    _ = ⟪(K.constrainedGreen T hpos (T y) : E), T (K.constrainedGreen T hpos (T x))⟫_ℝ :=
        (inner_apply_constrainedGreen hpos (K.constrainedGreen T hpos (T y)).2 (T x)).symm
    _ = ⟪T (K.constrainedGreen T hpos (T y)), (K.constrainedGreen T hpos (T x) : E)⟫_ℝ :=
        (hT _ _).symm
    _ = ⟪(K.constrainedGreen T hpos (T x) : E), T (K.constrainedGreen T hpos (T y))⟫_ℝ :=
        real_inner_comm _ _
    _ = ⟪(K.constrainedGreen T hpos (T x) : E), T y⟫_ℝ :=
        inner_apply_constrainedGreen hpos (K.constrainedGreen T hpos (T x)).2 (T y)

/-- **`T 𝔓 = 𝔓† T`** for the form-orthogonal projection `𝔓 = 𝔊 ∘ T` onto `K`. -/
theorem comp_constrainedGreen_comp_eq_adjoint_comp (hT : T.IsSymmetric) (hpos : K.IsPosOn T) :
    T ∘ₗ (K.subtype ∘ₗ K.constrainedGreen T hpos ∘ₗ T) =
      LinearMap.adjoint (K.subtype ∘ₗ K.constrainedGreen T hpos ∘ₗ T) ∘ₗ T := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, Submodule.subtype_apply]
  exact inner_apply_constrainedGreen_apply_comm hT hpos x y

/-- **The projected Euler–Lagrange equation**: for `Δ = T` on `K` and `A ∈ K`, the equations
`⟪δ, J⟫ + ⟪δ, Δ A⟫ + ⟪δ, v⟫ = 0` for every `δ ∈ K` are `𝔓† J + Δ A + 𝔓† v = 0`, `𝔓 = 𝔊 ∘ T`. -/
theorem forall_inner_add_eq_zero_iff_adjoint_add_eq_zero (hT : T.IsSymmetric)
    (hpos : K.IsPosOn T) {Δ : E →ₗ[ℝ] E} (hΔ : ∀ h ∈ K, T h = Δ h) {A : E} (hA : A ∈ K)
    (J v : E) :
    (∀ δ ∈ K, ⟪δ, J⟫_ℝ + ⟪δ, Δ A⟫_ℝ + ⟪δ, v⟫_ℝ = 0) ↔
      LinearMap.adjoint (K.subtype ∘ₗ K.constrainedGreen T hpos ∘ₗ T) J + Δ A +
        LinearMap.adjoint (K.subtype ∘ₗ K.constrainedGreen T hpos ∘ₗ T) v = 0 := by
  have hPA : (K.constrainedGreen T hpos (T A) : E) = A := constrainedGreen_apply_self hpos hA
  have key : ∀ x : E, ⟪x, LinearMap.adjoint (K.subtype ∘ₗ K.constrainedGreen T hpos ∘ₗ T) J +
      Δ A + LinearMap.adjoint (K.subtype ∘ₗ K.constrainedGreen T hpos ∘ₗ T) v⟫_ℝ =
      ⟪(K.constrainedGreen T hpos (T x) : E), J⟫_ℝ +
        ⟪(K.constrainedGreen T hpos (T x) : E), Δ A⟫_ℝ +
        ⟪(K.constrainedGreen T hpos (T x) : E), v⟫_ℝ := by
    intro x
    have h1 := inner_apply_constrainedGreen_apply_comm hT hpos x A
    rw [hPA, hΔ A hA] at h1
    simp only [inner_add_right, LinearMap.adjoint_inner_right, LinearMap.comp_apply,
      Submodule.subtype_apply, h1]
  constructor
  · intro h
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [key, inner_zero_right]
    exact h _ (K.constrainedGreen T hpos (T x)).2
  · intro h δ hδ
    have h0 := key δ
    rw [h, inner_zero_right, constrainedGreen_apply_self hpos hδ] at h0
    exact h0.symm

/-- **The Euler–Lagrange equations on `K` as a fixed-point equation**: for `Δ = T` on `K`,
`A ∈ K` with `⟪δ, J⟫ + ⟪δ, Δ A⟫ + ⟪δ, v⟫ = 0` for every `δ ∈ K` iff `A + 𝔊 J + 𝔊 v = 0`. -/
theorem mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero
    (hpos : K.IsPosOn T) {Δ : E →ₗ[ℝ] E} (hΔ : ∀ h ∈ K, T h = Δ h) (A J v : E) :
    (A ∈ K ∧ ∀ δ ∈ K, ⟪δ, J⟫_ℝ + ⟪δ, Δ A⟫_ℝ + ⟪δ, v⟫_ℝ = 0) ↔
      A + K.constrainedGreen T hpos J + K.constrainedGreen T hpos v = 0 := by
  constructor
  · rintro ⟨hA, h⟩
    have hG : (K.constrainedGreen T hpos (-(J + v)) : E) = A := by
      refine constrainedGreen_eq hpos hA fun x hx ↦ ?_
      have hx' := h x hx
      rw [hΔ A hA, inner_neg_right, inner_add_right]
      linarith
    rw [← hG, map_neg, map_add, Submodule.coe_neg, Submodule.coe_add]
    abel
  · intro h
    have hA : A = (K.constrainedGreen T hpos (-(J + v)) : E) := by
      rw [map_neg, map_add, Submodule.coe_neg, Submodule.coe_add]
      exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact h)
    have hAK : A ∈ K := by
      rw [hA]
      exact (K.constrainedGreen T hpos (-(J + v))).2
    refine ⟨hAK, fun δ hδ ↦ ?_⟩
    have h1 := inner_apply_constrainedGreen hpos hδ (-(J + v))
    rw [← hA, hΔ A hAK, inner_neg_right, inner_add_right] at h1
    linarith

/-- **Witness of the projected Euler–Lagrange equations** on `ℂ` as a real inner product space:
`K = ℝ` (the kernel of `Im`), `T = 1`, `Δ = 1 + Im(·) i`, equal to `T` on `K` only, `A = 1`,
`J = -1 + i ∉ K`, `v = 0`: the premises and the equations on `K` hold, hence
`A + 𝔊 J + 𝔊 v = 0`. Exercises: (iii) NON-DEGENERACY: `K` proper, `Δ ≠ T`, `A ≠ 0`, `J ∉ K`. -/
theorem exists_mem_and_forall_inner_add_eq_zero_witness :
    ∃ (hpos : (LinearMap.ker Complex.imLm).IsPosOn (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
      (Δ : ℂ →ₗ[ℝ] ℂ) (A J : ℂ),
      (∀ h ∈ LinearMap.ker Complex.imLm, (LinearMap.id : ℂ →ₗ[ℝ] ℂ) h = Δ h) ∧
      Δ ≠ LinearMap.id ∧ A ∈ LinearMap.ker Complex.imLm ∧ A ≠ 0 ∧
      J ∉ LinearMap.ker Complex.imLm ∧
      (∀ δ ∈ LinearMap.ker Complex.imLm, ⟪δ, J⟫_ℝ + ⟪δ, Δ A⟫_ℝ + ⟪δ, (0 : ℂ)⟫_ℝ = 0) ∧
      A + (LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos J +
        (LinearMap.ker Complex.imLm).constrainedGreen LinearMap.id hpos 0 = 0 := by
  have hpos : (LinearMap.ker Complex.imLm).IsPosOn (LinearMap.id : ℂ →ₗ[ℝ] ℂ) :=
    fun h _ hh ↦ by simpa only [LinearMap.id_apply] using real_inner_self_pos.2 hh
  have hΔ : ∀ h ∈ LinearMap.ker Complex.imLm, (LinearMap.id : ℂ →ₗ[ℝ] ℂ) h =
      (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ) h := by
    intro h hh
    rw [LinearMap.mem_ker, Complex.imLm_coe] at hh
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.imLm_coe, hh, zero_smul,
      add_zero]
  have hA : (1 : ℂ) ∈ LinearMap.ker Complex.imLm := by
    rw [LinearMap.mem_ker, Complex.imLm_coe, Complex.one_im]
  have heq : ∀ δ ∈ LinearMap.ker Complex.imLm, ⟪δ, -1 + Complex.I⟫_ℝ +
      ⟪δ, (LinearMap.id + Complex.imLm.smulRight Complex.I : ℂ →ₗ[ℝ] ℂ) 1⟫_ℝ +
        ⟪δ, (0 : ℂ)⟫_ℝ = 0 := by
    intro δ hδ
    rw [LinearMap.mem_ker, Complex.imLm_coe] at hδ
    rw [← hΔ 1 hA, LinearMap.id_apply, inner_zero_right, Complex.inner, Complex.inner]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im, hδ]
    ring
  refine ⟨hpos, LinearMap.id + Complex.imLm.smulRight Complex.I, 1, -1 + Complex.I, hΔ, ?_, hA,
    one_ne_zero, ?_, heq,
    (mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero hpos hΔ 1
      (-1 + Complex.I) 0).1 ⟨hA, heq⟩⟩
  · intro h
    have h1 := LinearMap.congr_fun h Complex.I
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.imLm_coe, Complex.I_im,
      one_smul, LinearMap.id_apply] at h1
    have h2 : Complex.I = 0 := by linear_combination h1
    exact Complex.I_ne_zero h2
  · rw [LinearMap.mem_ker, Complex.imLm_coe]
    simp

/-- `x - 𝔊 (T x)` is `T`-orthogonal to `K`: `⟪δ, T (x - 𝔓 x)⟫ = 0` for `δ ∈ K`, `𝔓 = 𝔊 ∘ T`. -/
theorem inner_apply_sub_constrainedGreen_apply_eq_zero (hpos : K.IsPosOn T) {δ : E} (hδ : δ ∈ K)
    (x : E) : ⟪δ, T (x - K.constrainedGreen T hpos (T x))⟫_ℝ = 0 := by
  rw [map_sub, inner_sub_right, inner_apply_constrainedGreen hpos hδ, sub_self]

/-- **Uniqueness of the `T`-orthogonal part**: if `x - y ∈ K` and `⟪δ, T y⟫ = 0` for every
`δ ∈ K`, then `y = x - 𝔊 (T x)`. -/
theorem eq_sub_constrainedGreen_apply_of_sub_mem (hpos : K.IsPosOn T) {x y : E} (hxy : x - y ∈ K)
    (hy : ∀ δ ∈ K, ⟪δ, T y⟫_ℝ = 0) : y = x - K.constrainedGreen T hpos (T x) := by
  have h : (K.constrainedGreen T hpos (T x) : E) = x - y :=
    constrainedGreen_eq hpos hxy fun δ hδ ↦ by rw [map_sub, inner_sub_right, hy δ hδ, sub_zero]
  rw [h, sub_sub_cancel]

/-- For symmetric `T` and `Δ` equal on `K`, `x - 𝔊 (T x)` is also `Δ`-orthogonal to `K`. -/
theorem inner_apply_sub_constrainedGreen_apply_eq_zero_of_eqOn (hT : T.IsSymmetric)
    {Δ : E →ₗ[ℝ] E} (hΔs : Δ.IsSymmetric) (hpos : K.IsPosOn T) (hΔ : ∀ h ∈ K, T h = Δ h)
    {δ : E} (hδ : δ ∈ K) (x : E) :
    ⟪δ, Δ (x - K.constrainedGreen T hpos (T x))⟫_ℝ = 0 := by
  rw [← hΔs δ, ← hΔ δ hδ, hT δ]
  exact inner_apply_sub_constrainedGreen_apply_eq_zero hpos hδ x

end Submodule

namespace Matrix

open scoped Matrix

variable {ι σ κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype κ] [RCLike 𝕜]

/-- **The Euler–Lagrange equations on `ker Q ∩ ker (R Dᴴ)` for `T₁ = Δ₁ + D R Dᴴ + Qᴴ W Q`**:
`T₁ = Δ₁` on `K = ker Q ∩ ker (R Dᴴ)`, so for `T₁` positive on `K`, `A ∈ K` with
`⟪δ, J⟫ + ⟪δ, Δ₁ A⟫ + ⟪δ, v⟫ = 0` for every `δ ∈ K` iff `A + 𝔊 J + 𝔊 v = 0`. -/
theorem mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero
    (Δ₁ : Matrix ι ι 𝕜) (D : Matrix ι σ 𝕜) (R : Matrix σ σ 𝕜) (Q : Matrix κ ι 𝕜)
    (W : Matrix κ κ 𝕜)
    (hpos : (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ)).IsPosOn
        ((Δ₁ + D * R * Dᴴ + Qᴴ * W * Q).toEuclideanLin.restrictScalars ℝ))
    (A J v : EuclideanSpace 𝕜 ι) :
    (A ∈ LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
        LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ) ∧
      ∀ δ ∈ LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
          LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ),
        ⟪δ, J⟫_ℝ + ⟪δ, Δ₁.toEuclideanLin A⟫_ℝ + ⟪δ, v⟫_ℝ = 0) ↔
      A + (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
          LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ)).constrainedGreen
            ((Δ₁ + D * R * Dᴴ + Qᴴ * W * Q).toEuclideanLin.restrictScalars ℝ) hpos J +
        (LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
          LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ)).constrainedGreen
            ((Δ₁ + D * R * Dᴴ + Qᴴ * W * Q).toEuclideanLin.restrictScalars ℝ) hpos v = 0 := by
  classical
  refine Submodule.mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero hpos
    (Δ := Δ₁.toEuclideanLin.restrictScalars ℝ) (fun h hh ↦ ?_) A J v
  have hQ : Q.toEuclideanLin h = 0 := (Submodule.mem_inf.1 hh).1
  have hB : (R * Dᴴ).toEuclideanLin h = 0 := (Submodule.mem_inf.1 hh).2
  have e1 : (D * R * Dᴴ).toEuclideanLin h = 0 := by
    rw [Matrix.mul_assoc, toLpLin_mul 2 2 2, LinearMap.comp_apply, hB, map_zero]
  have e2 : (Qᴴ * W * Q).toEuclideanLin h = 0 := by
    rw [toLpLin_mul 2 2 2, LinearMap.comp_apply, hQ, map_zero]
  simp only [LinearMap.restrictScalars_apply, map_add, LinearMap.add_apply, e1, e2, add_zero]

end Matrix

/-- info:
'Submodule.inner_apply_constrainedGreen_apply_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.inner_apply_constrainedGreen_apply_comm

/-- info:
'Submodule.comp_constrainedGreen_comp_eq_adjoint_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.comp_constrainedGreen_comp_eq_adjoint_comp

/-- info:
'Submodule.forall_inner_add_eq_zero_iff_adjoint_add_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.forall_inner_add_eq_zero_iff_adjoint_add_eq_zero

/-- info:
'Submodule.mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero

/-- info:
'Submodule.exists_mem_and_forall_inner_add_eq_zero_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.exists_mem_and_forall_inner_add_eq_zero_witness

/-- info:
'Matrix.mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mem_and_forall_inner_add_eq_zero_iff_add_constrainedGreen_add_eq_zero

/-- info:
'Submodule.inner_apply_sub_constrainedGreen_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.inner_apply_sub_constrainedGreen_apply_eq_zero

/-- info:
'Submodule.eq_sub_constrainedGreen_apply_of_sub_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.eq_sub_constrainedGreen_apply_of_sub_mem

/-- info:
'Submodule.inner_apply_sub_constrainedGreen_apply_eq_zero_of_eqOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.inner_apply_sub_constrainedGreen_apply_eq_zero_of_eqOn
