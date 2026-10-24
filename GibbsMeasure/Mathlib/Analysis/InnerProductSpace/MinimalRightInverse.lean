/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The minimal right inverse of a surjective map between inner product spaces

For `Q : E →L G` between complete inner product spaces, the **minimal right inverse** is
`h = Q† (Q Q†)⁻¹` (`ContinuousLinearMap.minimalRightInverse`). If `Q` is surjective and `G` is
finite-dimensional:

* `ContinuousLinearMap.comp_minimalRightInverse`: `Q h = 1`;
* `ContinuousLinearMap.inner_minimalRightInverse_apply_eq_zero`: the range of `h` is orthogonal to
  `ker Q`;
* `ContinuousLinearMap.norm_minimalRightInverse_apply_le`: `‖h y‖ ≤ ‖g y‖` for every right
  inverse `g` (Pythagoras: `g y - h y ∈ ker Q`), so a norm bound on any right inverse bounds `h`;
* `ContinuousLinearMap.eq_minimalRightInverse`: `h` is the only right inverse with range
  orthogonal to `ker Q`;
* `ContinuousLinearMap.minimalRightInverse_comp_eq`: **equivariance**: if `Q' R = ρ Q` for
  linear isometry equivalences `R`, `ρ`, then `h' ρ = R h`.

This is the canonical right inverse `h_W = Q_W† (Q_W Q_W†)⁻¹` of the averaging constraint in the
research note RS10 (8.5)–(8.5a): it is chosen without coordinates, it is covariant under the gauge
action, and it inherits the bound of any right inverse.

Searched (pin `d13f23b7`): `pseudoInverse`, `moorePenrose`: no Moore–Penrose inverse of
operators.
-/

@[expose] public section

open InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- **The minimal right inverse** `Q† (Q Q†)⁻¹` of `Q`. -/
noncomputable def minimalRightInverse (Q : E →L[𝕜] G) : G →L[𝕜] E :=
  adjoint Q ∘L Ring.inverse (Q ∘L adjoint Q)

variable {Q : E →L[𝕜] G}

/-- For surjective `Q`, `Q Q†` is injective. -/
theorem injective_comp_adjoint (hQ : Function.Surjective Q) :
    Function.Injective (Q ∘L adjoint Q) := by
  refine (injective_iff_map_eq_zero (Q ∘L adjoint Q)).2 fun y hy ↦ ?_
  have h1 : ⟪adjoint Q y, adjoint Q y⟫ = 0 := by
    rw [adjoint_inner_left]
    have : (Q ∘L adjoint Q) y = 0 := hy
    rw [comp_apply] at this
    rw [this, inner_zero_right]
  have h2 : adjoint Q y = 0 := inner_self_eq_zero.1 h1
  obtain ⟨x, rfl⟩ := hQ y
  have h3 : ⟪Q x, Q x⟫ = 0 := by
    rw [← adjoint_inner_right, h2, inner_zero_right]
  exact inner_self_eq_zero.1 h3

/-- For surjective `Q` with finite-dimensional target, `Q Q†` is a unit. -/
theorem isUnit_comp_adjoint [FiniteDimensional 𝕜 G] (hQ : Function.Surjective Q) :
    IsUnit (Q ∘L adjoint Q) := by
  have hinj := injective_comp_adjoint hQ
  have hsurj : Function.Surjective (Q ∘L adjoint Q) :=
    (LinearMap.injective_iff_surjective (f := (Q ∘L adjoint Q : G →ₗ[𝕜] G))).1 hinj
  set e := ContinuousLinearEquiv.ofBijective (Q ∘L adjoint Q)
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
  refine ⟨⟨Q ∘L adjoint Q, (e.symm : G →L[𝕜] G), ?_, ?_⟩, rfl⟩
  · ext y
    change (Q ∘L adjoint Q) (e.symm y) = y
    exact ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ y
  · ext y
    change e.symm ((Q ∘L adjoint Q) y) = y
    exact ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ y

/-- **`h` is a right inverse**: `Q h = 1` for surjective `Q`. -/
theorem comp_minimalRightInverse [FiniteDimensional 𝕜 G] (hQ : Function.Surjective Q) :
    Q ∘L minimalRightInverse Q = 1 := by
  rw [minimalRightInverse, ← comp_assoc]
  exact Ring.mul_inverse_cancel _ (isUnit_comp_adjoint hQ)

/-- **The range of `h` is orthogonal to `ker Q`.** -/
theorem inner_minimalRightInverse_apply_eq_zero (y : G) {x : E} (hx : Q x = 0) :
    ⟪minimalRightInverse Q y, x⟫ = 0 := by
  rw [minimalRightInverse, comp_apply, adjoint_inner_left, hx, inner_zero_right]

/-- **A right inverse with range orthogonal to `ker Q` is `h`.** -/
theorem eq_minimalRightInverse [FiniteDimensional 𝕜 G] {g : G →L[𝕜] E} (hg : Q ∘L g = 1)
    (hgo : ∀ y x, Q x = 0 → ⟪g y, x⟫ = 0) : g = minimalRightInverse Q := by
  have hQ : Function.Surjective Q := fun y ↦ ⟨g y, by simpa using congrArg (· y) hg⟩
  have hh := comp_minimalRightInverse hQ
  ext y
  set d := g y - minimalRightInverse Q y
  have hd : Q d = 0 := by
    have e1 := congrArg (· y) hg
    have e2 := congrArg (· y) hh
    simp only [comp_apply] at e1 e2
    simp [d, map_sub, e1, e2]
  have h0 : ⟪d, d⟫ = 0 := by
    have : ⟪d, d⟫ = ⟪g y, d⟫ - ⟪minimalRightInverse Q y, d⟫ := by
      simp only [d]
      rw [inner_sub_left]
    rw [this, hgo y d hd, inner_minimalRightInverse_apply_eq_zero y hd, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- **`h` has minimal norm**: `‖h y‖ ≤ ‖g y‖` for every right inverse `g` of `Q`. -/
theorem norm_minimalRightInverse_apply_le [FiniteDimensional 𝕜 G] {g : G →L[𝕜] E}
    (hg : Q ∘L g = 1) (y : G) : ‖minimalRightInverse Q y‖ ≤ ‖g y‖ := by
  have hQ : Function.Surjective Q := fun y ↦ ⟨g y, by simpa using congrArg (· y) hg⟩
  have hh := comp_minimalRightInverse hQ
  set d := g y - minimalRightInverse Q y
  have hd : Q d = 0 := by
    have e1 := congrArg (· y) hg
    have e2 := congrArg (· y) hh
    simp only [comp_apply] at e1 e2
    simp [d, map_sub, e1, e2]
  have hgy : g y = minimalRightInverse Q y + d := by simp [d]
  have horth : ⟪minimalRightInverse Q y, d⟫ = 0 := inner_minimalRightInverse_apply_eq_zero y hd
  have hsq : ‖g y‖ ^ 2 = ‖minimalRightInverse Q y‖ ^ 2 + ‖d‖ ^ 2 := by
    rw [hgy, @norm_add_sq 𝕜, horth]
    simp
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖d‖])

variable {E' G' : Type*} [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G'] [CompleteSpace G']

/-- **Equivariance of the minimal right inverse** (RS10 (8.5a)): if `Q' R = ρ Q` for linear
isometry equivalences `R : E ≃ E'`, `ρ : G ≃ G'`, then `h' ρ = R h`. -/
theorem minimalRightInverse_comp_eq [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 G']
    (hQ : Function.Surjective Q) {Q' : E' →L[𝕜] G'} (R : E ≃ₗᵢ[𝕜] E') (ρ : G ≃ₗᵢ[𝕜] G')
    (hR : ∀ x, Q' (R x) = ρ (Q x)) (y : G) :
    minimalRightInverse Q' (ρ y) = R (minimalRightInverse Q y) := by
  set g : G' →L[𝕜] E' := R.toLinearIsometry.toContinuousLinearMap ∘L minimalRightInverse Q ∘L
    ρ.symm.toLinearIsometry.toContinuousLinearMap
  have hgapp : ∀ y', g y' = R (minimalRightInverse Q (ρ.symm y')) := fun _ ↦ rfl
  have hh := comp_minimalRightInverse hQ
  have hg : Q' ∘L g = 1 := by
    ext y'
    rw [comp_apply, hgapp, hR, one_apply_eq_self]
    have := congrArg (· (ρ.symm y')) hh
    simp only [comp_apply, one_apply_eq_self] at this
    rw [this, LinearIsometryEquiv.apply_symm_apply]
  have hgo : ∀ y' x', Q' x' = 0 → ⟪g y', x'⟫ = 0 := by
    intro y' x' hx'
    have hx : Q (R.symm x') = 0 := by
      have := hR (R.symm x')
      rw [LinearIsometryEquiv.apply_symm_apply, hx'] at this
      exact ρ.map_eq_zero_iff.1 this.symm
    rw [hgapp, ← R.apply_symm_apply x', R.inner_map_map]
    exact inner_minimalRightInverse_apply_eq_zero _ hx
  have := congrArg (· (ρ y)) (eq_minimalRightInverse hg hgo)
  simp only [hgapp, LinearIsometryEquiv.symm_apply_apply] at this
  exact this.symm

end ContinuousLinearMap
