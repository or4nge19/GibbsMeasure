/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGlobal
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Weitzenbock

/-!
# Covariant `1`-forms on a lattice: transported shifts, curl and the Weitzenböck formula

On a lattice `X` (an additive group with unit steps `e : ι → X`) with a unitary gauge field `U` on
`ℂ^κ`, a `1`-form is a family `A : ι → X × κ → ℂ` of colour fields, `A μ` the components on the
links of direction `μ`. The **transported shift** `S_ν` (`transportShift`) moves a field one step:
`(S_ν v)(x) = U(x, ν) v(x + e ν)` (`euclideanField_transportShift_mulVec`), with adjoint
`(S_νᴴ v)(x) = U(x - e ν, ν)⋆ v(x - e ν)` (`euclideanField_conjTranspose_transportShift_mulVec`);
the covariant difference is `∇_ν = S_ν - 1`. The covariant curl and divergence of `1`-forms are
`(d A)_{μν} = ∇_μ A_ν - ∇_ν A_μ` and `∇⋆ A = ∑_μ ∇_μᴴ A_μ`.

**The commutators are the plaquette defects** (`euclideanField_commutator_mulVec`,
`norm_plaquetteDefect_le`): `([S_ν, S_μᴴ] v)(x) = Ξ(x; μ, ν) v(x + e ν - e μ)`, with
`Ξ(x; μ, ν) = U(y, μ)⋆ (U(∂p) - 1) U(y, ν)`, `y = x - e μ` and `p` the plaquette at `y` spanned by
`μ` then `ν`; so `‖Ξ‖ ≤ ‖U(∂p) - 1‖`. With the Weitzenböck identity
(`Matrix.weitzenbock_mulVec`) this gives **the lattice Weitzenböck formula**
(`oneFormWeitzenbock`): `½ dᴴ d + ∇ ∇⋆ = ⊕_μ ∇⋆∇ + 𝒦` on `1`-forms, where `∇⋆∇ = ∑_ν ∇_νᴴ ∇_ν`
is the covariant Laplacian of each component and `(𝒦 A)_ν = ∑_μ [S_ν, S_μᴴ] A_μ` is of order
zero with coefficients the plaquette defects (`norm_euclideanField_curvatureTerm_le`).

This is the step of T. Bałaban, CMP 95 (1984), (1.132)–(1.133) and CMP 99 (1985), 389, Sect. C,
that reduces the gauge-field operators `Δ + D D⋆ + Q⋆ a Q` to the covariant Laplacian of the
components, i.e. to the scalar operators `G'(U)` of `LatticeGauge.Multiscale.MultiscaleGauge`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} {X : Type*} [AddCommGroup X] {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### Coordinates of the adjoint -/

section Adjoint

variable [DecidableEq κ]

/-- **The coordinates of the adjoint**: `(T⋆ w) i = ∑_j conj ((T e_i) j) w j`. -/
theorem star_apply_eq_sum (T : 𝔼 →L[ℂ] 𝔼) (w : 𝔼) (i : κ) :
    (star T w) i = ∑ j, star ((T (EuclideanSpace.single i 1)) j) * w j := by
  have h1 : (star T w) i = inner ℂ (EuclideanSpace.single i (1 : ℂ)) (star T w) := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [h1, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    PiLp.inner_apply]
  simp [RCLike.inner_apply, mul_comm]

end Adjoint

/-! ### Transported shifts -/

section Shift

variable [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The transported shift** in the direction `ν`: `(S_ν v)(x) = U(x, ν) v(x + e ν)`. -/
noncomputable def transportShift (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (ν : ι) : Matrix (X × κ) (X × κ) ℂ :=
  of fun r s ↦ if s.1 = r.1 + e ν then
    ((U ⟨r.1, ν⟩ : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single s.2 1)) r.2 else 0


theorem euclideanField_transportShift_mulVec (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (ν : ι) (v : X × κ → ℂ) (x : X) :
    euclideanField (transportShift e U ν *ᵥ v) x =
      (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (x + e ν)) := by
  ext i
  simp only [euclideanField, PiLp.toLp_apply]
  rw [apply_eq_sum_apply_single]
  simp only [mulVec, dotProduct, transportShift, of_apply, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type, sum_eq_single (x + e ν) (fun y _ hy ↦ by simp [hy]) (by simp)]
  simp

theorem euclideanField_conjTranspose_transportShift_mulVec (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (ν : ι) (v : X × κ → ℂ) (x : X) :
    euclideanField ((transportShift e U ν)ᴴ *ᵥ v) x =
      star (U ⟨x - e ν, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (x - e ν)) := by
  ext i
  simp only [euclideanField, PiLp.toLp_apply]
  rw [star_apply_eq_sum]
  simp only [mulVec, dotProduct, conjTranspose_apply, transportShift, of_apply]
  rw [Fintype.sum_prod_type, sum_eq_single (x - e ν) (fun y _ hy ↦ by
    refine sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff.2 fun h ↦ absurd (by rw [h]; abel) hy]
    simp) (by simp)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ite_eq_left_iff.2 fun h ↦ absurd (sub_add_cancel x (e ν)).symm h]

/-- The covariant difference is the transported shift minus the identity. -/
theorem covariantDiffMatrix_mulVec_eq (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (ν : ι) (v : X × κ → ℂ) (x : X) (i : κ) :
    (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) ((x, ν), i) =
      ((transportShift e U ν - 1) *ᵥ v) (x, i) := by
  rw [covariantDiffMatrix_mulVec, ite_eq_left_iff.2 fun h ↦ absurd trivial h, sub_mulVec,
    one_mulVec, Pi.sub_apply]
  have := congrArg (fun w : 𝔼 ↦ w i) (euclideanField_transportShift_mulVec e U ν v x)
  simp only [euclideanField, PiLp.toLp_apply] at this
  simp only [PiLp.sub_apply, euclideanField]
  rw [this]

end Shift

/-! ### The commutators are the plaquette defects -/

section Commutator


/-- **The plaquette defect**
`Ξ(x; μ, ν) = U(x, ν) U(x + e ν - e μ, μ)⋆ - U(x - e μ, μ)⋆ U(x - e μ, ν)` of the commutator
`[S_ν, S_μᴴ]` at `x`. -/
noncomputable def plaquetteDefect (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (x : X) (μ ν : ι) : 𝔼 →L[ℂ] 𝔼 :=
  (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) * star (U ⟨x + e ν - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) -
    star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) * (U ⟨x - e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼)

section Fields

variable [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The commutator of two transported shifts**:
`([S_ν, S_μᴴ] v)(x) = Ξ(x; μ, ν) v(x + e ν - e μ)`. -/
theorem euclideanField_commutator_mulVec (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (μ ν : ι) (v : X × κ → ℂ) (x : X) :
    euclideanField ((transportShift e U ν * (transportShift e U μ)ᴴ -
        (transportShift e U μ)ᴴ * transportShift e U ν) *ᵥ v) x =
      plaquetteDefect e U x μ ν (euclideanField v (x + e ν - e μ)) := by
  have h1 : euclideanField ((transportShift e U ν * (transportShift e U μ)ᴴ) *ᵥ v) x =
      (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (star (U ⟨x + e ν - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        (euclideanField v (x + e ν - e μ))) := by
    rw [← mulVec_mulVec, euclideanField_transportShift_mulVec,
      euclideanField_conjTranspose_transportShift_mulVec]
  have h2 : euclideanField (((transportShift e U μ)ᴴ * transportShift e U ν) *ᵥ v) x =
      star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x - e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼)
        (euclideanField v (x + e ν - e μ))) := by
    rw [← mulVec_mulVec, euclideanField_conjTranspose_transportShift_mulVec,
      euclideanField_transportShift_mulVec]
    congr 3
    abel
  have hsub : ∀ w w' : X × κ → ℂ, euclideanField (w - w') x =
      euclideanField w x - euclideanField w' x := fun w w' ↦ by
    ext i
    simp [euclideanField]
  rw [sub_mulVec, hsub, h1, h2, plaquetteDefect]
  rfl

end Fields

/-- **The plaquette defect is the holonomy defect**: `Ξ(x; μ, ν) = U(y, μ)⋆ (U(∂p) - 1) U(y, ν)`,
`y = x - e μ`, `p` the square at `y` spanned by `μ` then `ν`; hence
`‖Ξ(x; μ, ν)‖ ≤ ‖U(∂p) - 1‖`. -/
theorem norm_plaquetteDefect_le (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (x : X) (μ ν : ι) :
    ‖plaquetteDefect e U x μ ν‖ ≤
      ‖((squareHolonomy e U (x - e μ) μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
        1‖ := by
  set y := x - e μ
  have hx : x = y + e μ := by simp [y]
  have hxν : x + e ν - e μ = y + e ν := by rw [hx]; abel
  set a : 𝔼 →L[ℂ] 𝔼 := (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼)
  set b : 𝔼 →L[ℂ] 𝔼 := (U ⟨y + e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼)
  set c : 𝔼 →L[ℂ] 𝔼 := (U ⟨y + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼)
  set f : 𝔼 →L[ℂ] 𝔼 := (U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼)
  have ha : star a * a = 1 := Unitary.star_mul_self_of_mem (U ⟨y, μ⟩).2
  have hf : star f * f = 1 := Unitary.star_mul_self_of_mem (U ⟨y, ν⟩).2
  have hH : ((squareHolonomy e U y μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) =
      a * b * star c * star f := by
    simp only [squareHolonomy, ← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star]
    rfl
  have hΞ : plaquetteDefect e U x μ ν =
      star a * (((squareHolonomy e U y μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1) *
        f := by
    rw [hH, plaquetteDefect, hxν, hx, add_sub_cancel_right]
    calc b * star c - star a * f = (star a * a) * b * star c * (star f * f) - star a * f := by
          rw [ha, hf, one_mul, mul_one]
      _ = star a * (a * b * star c * star f - 1) * f := by
          rw [mul_sub, sub_mul, mul_one]
          simp only [mul_assoc]
  rw [hΞ, mul_assoc]
  have hsa : star a = ((star (U ⟨y, μ⟩) : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) :=
    (Unitary.coe_star).symm
  rw [hsa, CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary]

end Commutator

/-! ### The Weitzenböck formula on covariant `1`-forms -/

section OneForm

variable [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- The covariant differences `∇_ν = S_ν - 1`. -/
noncomputable abbrev covariantStep (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (ν : ι) : Matrix (X × κ) (X × κ) ℂ :=
  transportShift e U ν - 1

omit [Fintype ι] in
/-- The covariant differences at `U = 1` are the plain differences. -/
theorem covariantStep_one_mulVec (e : ι → X) (w : X × κ → ℂ) (μ : ι) (x : X) (j : κ) :
    (covariantStep e (1 : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) μ *ᵥ w) (x, j) =
      w (x + e μ, j) - w (x, j) := by
  have h := congrArg (fun z : 𝔼 ↦ z j) (euclideanField_transportShift_mulVec e
    (1 : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) μ w x)
  have h1 : (((1 : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) ⟨x, μ⟩ :
      unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) = 1 := rfl
  rw [h1, one_apply_eq_self] at h
  simp only [covariantStep, sub_mulVec, one_mulVec, Pi.sub_apply]
  exact (congrArg (· - w (x, j)) h).trans rfl


omit [Fintype ι] [Fintype X] in
/-- The entries of the covariant difference are those of `∇_μ = S_μ - 1`. -/
theorem covariantDiffMatrix_apply_eq (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (x : X) (μ : ι) (i : κ) (r : X × κ) :
    covariantDiffMatrix e (fun _ _ ↦ True) U ((x, μ), i) r = covariantStep e U μ (x, i) r := by
  simp only [covariantDiffMatrix, of_apply, ite_true, covariantStep, Matrix.sub_apply,
    transportShift, Matrix.one_apply]
  congr 1
  exact if_congr eq_comm rfl rfl

/-- **The covariant Laplacian is the sum over the directions**: `Dᴴ D = ∑_μ ∇_μᴴ ∇_μ`. -/
theorem conjTranspose_covariantDiffMatrix_mul_self (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) :
    (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U =
      ∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ := by
  ext r s
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [covariantDiffMatrix_apply_eq]

/-- **The curvature term** `(𝒦 A)_ν = ∑_μ [S_ν, S_μᴴ] A_μ` of the Weitzenböck formula. -/
noncomputable def curvatureTerm (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (A : ι → X × κ → ℂ) (ν : ι) : X × κ → ℂ :=
  ∑ μ, (transportShift e U ν * (transportShift e U μ)ᴴ -
    (transportShift e U μ)ᴴ * transportShift e U ν) *ᵥ A μ

/-- **The lattice Weitzenböck formula**: `½ dᴴ d A + ∇ ∇⋆ A = ⊕_μ ∇⋆∇ A + 𝒦 A`, componentwise:
`∑_μ ∇_μᴴ (∇_μ A_ν - ∇_ν A_μ) + ∇_ν ∑_μ ∇_μᴴ A_μ = (∑_μ ∇_μᴴ ∇_μ) A_ν + (𝒦 A)_ν`. -/
theorem oneFormWeitzenbock (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (A : ι → X × κ → ℂ) (ν : ι) :
    ∑ μ, (covariantStep e U μ)ᴴ *ᵥ (covariantStep e U μ *ᵥ A ν - covariantStep e U ν *ᵥ A μ) +
        covariantStep e U ν *ᵥ ∑ μ, (covariantStep e U μ)ᴴ *ᵥ A μ =
      (∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ A ν + curvatureTerm e U A ν := by
  rw [weitzenbock_mulVec, curvatureTerm]
  congr 1
  refine sum_congr rfl fun μ _ ↦ ?_
  congr 1
  simp only [covariantStep, conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, one_mul,
    mul_one]
  abel

/-- **The curvature term is of order zero**:
`‖(𝒦 A)_ν(x)‖ ≤ ∑_μ ‖U(∂p_{x,μ,ν}) - 1‖ ‖A_μ(x + e ν - e μ)‖`. -/
theorem norm_euclideanField_curvatureTerm_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (A : ι → X × κ → ℂ) (ν : ι) (x : X) :
    ‖euclideanField (curvatureTerm e U A ν) x‖ ≤
      ∑ μ, ‖((squareHolonomy e U (x - e μ) μ ν : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) - 1‖ * ‖euclideanField (A μ) (x + e ν - e μ)‖ := by
  have hsum : euclideanField (curvatureTerm e U A ν) x =
      ∑ μ, plaquetteDefect e U x μ ν (euclideanField (A μ) (x + e ν - e μ)) := by
    rw [curvatureTerm]
    ext i
    simp only [euclideanField, PiLp.toLp_apply, Finset.sum_apply, WithLp.ofLp_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    have := congrArg (fun w : 𝔼 ↦ w i) (euclideanField_commutator_mulVec e U μ ν (A μ) x)
    simpa [euclideanField] using this
  rw [hsum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun μ _ ↦ ?_)
  exact ((plaquetteDefect e U x μ ν).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_plaquetteDefect_le e U x μ ν) (norm_nonneg _))

end OneForm

end LatticeGauge.Multiscale
