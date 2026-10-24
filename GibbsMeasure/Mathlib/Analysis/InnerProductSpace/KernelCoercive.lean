/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Group.CoerciveTransport
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coercivity on a perturbed constraint kernel

Let `F` be a finite-dimensional real inner product space, `Q₁, Q : F →L[ℝ] G` two surjective
constraints, `h` a right inverse of `Q` (`Q h = 1`), and `Δ₁, Δ` two operators on `F`. The
**kernel transport** `T x = x - h (Q x)` maps `ker Q₁` into `ker Q`
(`apply_sub_apply_rightInverse_eq_zero`), and on `ker Q₁` it moves points by at most
`θ ‖x‖`, `θ = ‖h‖ ‖Q - Q₁‖`. For `θ < 1` it is injective, hence, the kernels having the same
dimension, a bijection `ker Q₁ → ker Q` (`kerTransport`, `kerTransport_bijective`).

**Theorem** (`mul_norm_sq_le_inner_of_mem_ker_of_perturb`). If `⟪x, Δ₁ x⟫ ≥ γ ‖x‖²` on `ker Q₁`,
`θ < 1` and

  `‖Δ - Δ₁‖ (1 + θ)² + ‖Δ₁‖ θ (2 + θ) ≤ γ / 2`,

then `⟪z, Δ z⟫ ≥ γ / (2 (1 + θ)²) ‖z‖²` on `ker Q`. The transported comparison
`|⟪T x, Δ T x⟫ - ⟪x, Δ₁ x⟫| ≤ γ / 2 ‖x‖²` is the estimate (6.12) of the research note RS10, and
the conclusion is its coercivity (6.11) on the moving constraint space
(`mul_norm_sq_le_of_abs_comp_sub_le`). Comparing the forms on different kernels without the
transport would not suffice.

Intended home: `Mathlib/Analysis/InnerProductSpace/`.
-/

@[expose] public section

open scoped RealInnerProductSpace

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The transport `x ↦ x - h (Q x)` lands in `ker Q` when `Q h = 1`. -/
theorem apply_sub_apply_rightInverse_eq_zero (Q : F →L[ℝ] G) (h : G →L[ℝ] F)
    (hQh : ∀ g, Q (h g) = g) (x : F) : Q (x - h (Q x)) = 0 := by
  rw [map_sub, hQh, sub_self]

/-- **The kernel transport** `ker Q₁ → ker Q`, `x ↦ x - h (Q x)`. -/
noncomputable def kerTransport (Q₁ Q : F →L[ℝ] G) (h : G →L[ℝ] F) (hQh : ∀ g, Q (h g) = g) :
    LinearMap.ker (Q₁ : F →ₗ[ℝ] G) →ₗ[ℝ] LinearMap.ker (Q : F →ₗ[ℝ] G) where
  toFun x := ⟨(x : F) - h (Q x), apply_sub_apply_rightInverse_eq_zero Q h hQh x⟩
  map_add' x y := by
    ext
    simp only [Submodule.coe_add, map_add]
    abel
  map_smul' c x := by
    ext
    simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_sub]

theorem coe_kerTransport (Q₁ Q : F →L[ℝ] G) (h : G →L[ℝ] F) (hQh : ∀ g, Q (h g) = g)
    (x : LinearMap.ker (Q₁ : F →ₗ[ℝ] G)) :
    (kerTransport Q₁ Q h hQh x : F) = (x : F) - h (Q x) :=
  rfl

/-- The kernel transport moves points of `ker Q₁` by at most `‖h‖ ‖Q - Q₁‖ ‖x‖`. -/
theorem norm_kerTransport_sub_le (Q₁ Q : F →L[ℝ] G) (h : G →L[ℝ] F) (hQh : ∀ g, Q (h g) = g)
    (x : LinearMap.ker (Q₁ : F →ₗ[ℝ] G)) :
    ‖(kerTransport Q₁ Q h hQh x : F) - x‖ ≤ ‖h‖ * ‖Q - Q₁‖ * ‖(x : F)‖ := by
  have hx : Q₁ x = 0 := LinearMap.mem_ker.1 x.2
  have e : (kerTransport Q₁ Q h hQh x : F) - x = -h ((Q - Q₁) x) := by
    rw [coe_kerTransport, sub_apply, hx, sub_zero]
    abel
  rw [e, norm_neg]
  calc ‖h ((Q - Q₁) x)‖ ≤ ‖h‖ * ‖(Q - Q₁) x‖ := h.le_opNorm _
    _ ≤ ‖h‖ * (‖Q - Q₁‖ * ‖(x : F)‖) :=
        mul_le_mul_of_nonneg_left ((Q - Q₁).le_opNorm _) (norm_nonneg h)
    _ = ‖h‖ * ‖Q - Q₁‖ * ‖(x : F)‖ := by ring

variable [FiniteDimensional ℝ F]

/-- **The kernel transport is a bijection** `ker Q₁ → ker Q` when both constraints are onto and
`‖h‖ ‖Q - Q₁‖ < 1`. -/
theorem kerTransport_bijective (Q₁ Q : F →L[ℝ] G) (h : G →L[ℝ] F) (hQh : ∀ g, Q (h g) = g)
    (hQ₁ : Function.Surjective Q₁) (hθ : ‖h‖ * ‖Q - Q₁‖ < 1) :
    Function.Bijective (kerTransport Q₁ Q h hQh) := by
  have hQ : Function.Surjective Q := fun g ↦ ⟨h g, hQh g⟩
  have hinj : Function.Injective (kerTransport Q₁ Q h hQh) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 := norm_kerTransport_sub_le Q₁ Q h hQh x
    rw [hx, Submodule.coe_zero, zero_sub, norm_neg] at h1
    have h2 : ‖(x : F)‖ = 0 := by
      have := norm_nonneg (x : F)
      nlinarith
    exact Subtype.ext (by simpa using h2)
  have hrank : Module.finrank ℝ (LinearMap.ker (Q₁ : F →ₗ[ℝ] G)) =
      Module.finrank ℝ (LinearMap.ker (Q : F →ₗ[ℝ] G)) := by
    have e₁ := LinearMap.finrank_range_add_finrank_ker (Q₁ : F →ₗ[ℝ] G)
    have e₂ := LinearMap.finrank_range_add_finrank_ker (Q : F →ₗ[ℝ] G)
    rw [LinearMap.range_eq_top.2 hQ₁, finrank_top] at e₁
    rw [LinearMap.range_eq_top.2 hQ, finrank_top] at e₂
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩

/-- **Coercivity on a perturbed constraint kernel**: see the module documentation. -/
theorem mul_norm_sq_le_inner_of_mem_ker_of_perturb (Q₁ Q : F →L[ℝ] G) (h : G →L[ℝ] F)
    (hQh : ∀ g, Q (h g) = g) (hQ₁ : Function.Surjective Q₁) (Δ₁ Δ : F →L[ℝ] F) {γ θ : ℝ}
    (hγ : 0 ≤ γ) (hθ : ‖h‖ * ‖Q - Q₁‖ ≤ θ) (hθ1 : θ < 1)
    (hcoer : ∀ x, Q₁ x = 0 → γ * ‖x‖ ^ 2 ≤ ⟪x, Δ₁ x⟫)
    (hsmall : ‖Δ - Δ₁‖ * (1 + θ) ^ 2 + ‖Δ₁‖ * θ * (2 + θ) ≤ γ / 2) (z : F) (hz : Q z = 0) :
    γ / (2 * (1 + θ) ^ 2) * ‖z‖ ^ 2 ≤ ⟪z, Δ z⟫ := by
  have hθ0 : 0 ≤ θ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hθ
  set T := kerTransport Q₁ Q h hQh
  have hbij := kerTransport_bijective Q₁ Q h hQh hQ₁ (hθ.trans_lt hθ1)
  have hmove : ∀ x : LinearMap.ker (Q₁ : F →ₗ[ℝ] G), ‖(T x : F) - x‖ ≤ θ * ‖(x : F)‖ :=
    fun x ↦ (norm_kerTransport_sub_le Q₁ Q h hQh x).trans
      (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))
  have hTn : ∀ x : LinearMap.ker (Q₁ : F →ₗ[ℝ] G), ‖(T x : F)‖ ≤ (1 + θ) * ‖(x : F)‖ :=
    fun x ↦ by
      have h2 := hmove x
      calc ‖(T x : F)‖ ≤ ‖(x : F)‖ + ‖(T x : F) - x‖ := by
            have := norm_sub_norm_le (T x : F) (x : F)
            linarith
        _ ≤ (1 + θ) * ‖(x : F)‖ := by linarith
  -- the transported comparison (6.12)
  have hcomp : ∀ x : LinearMap.ker (Q₁ : F →ₗ[ℝ] G),
      |⟪(T x : F), Δ (T x : F)⟫ - ⟪(x : F), Δ₁ (x : F)⟫| ≤ γ / 2 * ‖(x : F)‖ ^ 2 := by
    intro x
    set y : F := (T x : F)
    set u : F := (x : F)
    have hyu := hmove x
    have hy := hTn x
    have e : ⟪y, Δ y⟫ - ⟪u, Δ₁ u⟫ = ⟪y, (Δ - Δ₁) y⟫ + ⟪y - u, Δ₁ y⟫ + ⟪u, Δ₁ (y - u)⟫ := by
      simp only [sub_apply, inner_sub_left, inner_sub_right, map_sub]
      ring
    rw [e]
    have hu := norm_nonneg u
    have t1 : |⟪y, (Δ - Δ₁) y⟫| ≤ ‖Δ - Δ₁‖ * ((1 + θ) * ‖u‖) ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖y‖ * ‖(Δ - Δ₁) y‖ ≤ ‖y‖ * (‖Δ - Δ₁‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left ((Δ - Δ₁).le_opNorm y) (norm_nonneg y)
        _ = ‖Δ - Δ₁‖ * ‖y‖ ^ 2 := by ring
        _ ≤ ‖Δ - Δ₁‖ * ((1 + θ) * ‖u‖) ^ 2 := by
            gcongr
    have t2 : |⟪y - u, Δ₁ y⟫| ≤ ‖Δ₁‖ * (θ * ‖u‖) * ((1 + θ) * ‖u‖) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖y - u‖ * ‖Δ₁ y‖ ≤ (θ * ‖u‖) * (‖Δ₁‖ * ((1 + θ) * ‖u‖)) := by
            gcongr
            exact (Δ₁.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = ‖Δ₁‖ * (θ * ‖u‖) * ((1 + θ) * ‖u‖) := by ring
    have t3 : |⟪u, Δ₁ (y - u)⟫| ≤ ‖Δ₁‖ * (θ * ‖u‖) * ‖u‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖u‖ * ‖Δ₁ (y - u)‖ ≤ ‖u‖ * (‖Δ₁‖ * (θ * ‖u‖)) := by
            gcongr
            exact (Δ₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hyu (norm_nonneg _))
        _ = ‖Δ₁‖ * (θ * ‖u‖) * ‖u‖ := by ring
    have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add t1 t2)) t3)
    refine hsum.trans ?_
    have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    calc ‖Δ - Δ₁‖ * ((1 + θ) * ‖u‖) ^ 2 + ‖Δ₁‖ * (θ * ‖u‖) * ((1 + θ) * ‖u‖) +
          ‖Δ₁‖ * (θ * ‖u‖) * ‖u‖
        = (‖Δ - Δ₁‖ * (1 + θ) ^ 2 + ‖Δ₁‖ * θ * (2 + θ)) * ‖u‖ ^ 2 := by ring
      _ ≤ γ / 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hsmall hu2
  -- transport the coercivity
  have h := mul_norm_sq_le_of_abs_comp_sub_le (E := LinearMap.ker (Q₁ : F →ₗ[ℝ] G))
    (F := LinearMap.ker (Q : F →ₗ[ℝ] G)) (q₁ := fun x ↦ ⟪(x : F), Δ₁ (x : F)⟫)
    (q := fun z ↦ ⟪(z : F), Δ (z : F)⟫) (T := T) hγ (by linarith) hbij.2 (fun x ↦ hTn x)
    (fun x ↦ hcoer x (LinearMap.mem_ker.1 x.2)) hcomp ⟨z, LinearMap.mem_ker.2 hz⟩
  exact h
