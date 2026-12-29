/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.ConstrainedGreen
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# The constrained Green operator of a perturbed form

Let `𝔊 = 𝔊_Δ` be the constrained Green operator of a form `Δ` positive on a subspace `K`
(`Submodule.constrainedGreen`), and `W` a perturbation with `Δ + W` still positive on `K`, with
Green operator `𝔊₁ = 𝔊_{Δ+W}`. This file proves the perturbation rule of the research note RS17,
round 3, §9.3, (9.8)–(9.9), on these objects.

* `Submodule.constrainedGreen_add_apply_add` ((9.9), the Neumann equation): `𝔊₁ f + 𝔊 (W (𝔊₁ f))
  = 𝔊 f`, i.e. `(1 + 𝔊 W|_K) 𝔊₁ = 𝔊`. The constrained inverse of the perturbed form is the
  Neumann solution: the operator built by the series is identified with the canonical constrained
  solution of the perturbed problem.
* `Submodule.seminorm_constrainedGreen_add_le` ((9.8)): for every seminorm `p` (a weighted norm)
  with `p (𝔊 (W g)) ≤ p g / 2` on `K`, `p (𝔊₁ f) ≤ 2 p (𝔊 f)`; with `p (𝔊 f) ≤ C q f` and
  `q (W g) ≤ e p g`, `C e ≤ 1/2` (`Submodule.seminorm_constrainedGreen_add_le_of_mul_le`),
  `p (𝔊₁ f) ≤ 2 C q f`.
* **The minimizing extension** `H₁ = H - 𝔊₁ W H`: for `h` with `⟪x, Δ h⟫ = 0` on `K` (a value of
  `H`), `h₁ = h - 𝔊₁ (W h)` has the same constraints (`h₁ - h ∈ K`,
  `Submodule.sub_constrainedGreen_add_sub_mem`), solves the perturbed constrained equation
  `⟪x, (Δ + W) h₁⟫ = 0` on `K` (`Submodule.inner_add_apply_sub_constrainedGreen_add_eq_zero`), is
  the unique such vector (`Submodule.eq_sub_constrainedGreen_add_of_inner_eq_zero`), and
  `p h₁ ≤ (1 + 2 C e) p h` (`Submodule.seminorm_sub_constrainedGreen_add_le`).

* **Positivity of the perturbed form** (`Submodule.isPosOn_add_of_coercive`): `γ ‖x‖² ≤ ⟪x, Δ x⟫`
  on `K` and `‖W x‖ ≤ ε ‖x‖` with `ε < γ` give `K.IsPosOn (Δ + W)`;
  `Submodule.constrainedGreen_congr` moves the Green operator along an equality of forms.

These are the algebra of T. Bałaban, CMP 99 (1985), 75, Prop. 5 (the operators `G′`, `H′` of the
perturbed background) on a fixed constraint space. The physical identification (that the actual
Hessian of the action at the background is `Δ + W` on the constraint space
`K = ker Q(U) ∩ ker R(U) D⋆(U)`, with `W` small in the weighted norms) is not proved here.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Submodule ℝ E} {Δ W : E →ₗ[ℝ] E}

/-- **The Neumann equation of the perturbed Green operator** (RS17 (9.9)):
`𝔊₁ f + 𝔊 (W (𝔊₁ f)) = 𝔊 f`, `𝔊₁` the constrained Green operator of `Δ + W`. -/
theorem constrainedGreen_add_apply_add (hpos : K.IsPosOn Δ) (hpos₁ : K.IsPosOn (Δ + W))
    (f : E) :
    (K.constrainedGreen (Δ + W) hpos₁ f : E) +
        K.constrainedGreen Δ hpos (W (K.constrainedGreen (Δ + W) hpos₁ f)) =
      K.constrainedGreen Δ hpos f := by
  set g : E := (K.constrainedGreen (Δ + W) hpos₁ f : E) with hg
  have hgK : g ∈ K := (K.constrainedGreen (Δ + W) hpos₁ f).2
  refine (constrainedGreen_eq hpos (K.add_mem hgK (K.constrainedGreen Δ hpos (W g)).2)
    fun x hx ↦ ?_).symm
  rw [map_add, inner_add_right, inner_apply_constrainedGreen hpos hx, ← inner_add_right,
    ← LinearMap.add_apply, hg, inner_apply_constrainedGreen hpos₁ hx]

/-- **The perturbed Green operator in every weighted norm** (RS17 (9.8)): if a seminorm `p` has
`p (𝔊 (W g)) ≤ p g / 2` on `K`, then `p (𝔊₁ f) ≤ 2 p (𝔊 f)`. -/
theorem seminorm_constrainedGreen_add_le (hpos : K.IsPosOn Δ) (hpos₁ : K.IsPosOn (Δ + W))
    (p : Seminorm ℝ E) (hW : ∀ g ∈ K, p (K.constrainedGreen Δ hpos (W g)) ≤ p g / 2) (f : E) :
    p (K.constrainedGreen (Δ + W) hpos₁ f) ≤ 2 * p (K.constrainedGreen Δ hpos f) := by
  set g : E := (K.constrainedGreen (Δ + W) hpos₁ f : E) with hg
  have hgK : g ∈ K := (K.constrainedGreen (Δ + W) hpos₁ f).2
  have heq : g = K.constrainedGreen Δ hpos f - K.constrainedGreen Δ hpos (W g) := by
    rw [← constrainedGreen_add_apply_add hpos hpos₁ f, ← hg, add_sub_cancel_right]
  have h1 : p g ≤ p (K.constrainedGreen Δ hpos f) + p g / 2 := by
    conv_lhs => rw [heq]
    exact (map_sub_le_add p _ _).trans (add_le_add le_rfl (hW g hgK))
  linarith

/-- **The perturbed Green operator with the constants of (9.8)**: `p (𝔊 f) ≤ C q f`,
`q (W g) ≤ e p g` and `C e ≤ 1/2` give `p (𝔊₁ f) ≤ 2 C q f`. -/
theorem seminorm_constrainedGreen_add_le_of_mul_le (hpos : K.IsPosOn Δ)
    (hpos₁ : K.IsPosOn (Δ + W)) (p q : Seminorm ℝ E) {C e : ℝ} (hC : 0 ≤ C)
    (hG : ∀ f, p (K.constrainedGreen Δ hpos f) ≤ C * q f) (hWe : ∀ g, q (W g) ≤ e * p g)
    (hCe : C * e ≤ 1 / 2) (f : E) :
    p (K.constrainedGreen (Δ + W) hpos₁ f) ≤ 2 * C * q f := by
  have hW : ∀ g ∈ K, p (K.constrainedGreen Δ hpos (W g)) ≤ p g / 2 := fun g _ ↦ by
    calc p (K.constrainedGreen Δ hpos (W g)) ≤ C * q (W g) := hG _
      _ ≤ C * (e * p g) := mul_le_mul_of_nonneg_left (hWe g) hC
      _ = (C * e) * p g := by ring
      _ ≤ 1 / 2 * p g := mul_le_mul_of_nonneg_right hCe (apply_nonneg p g)
      _ = p g / 2 := by ring
  calc p (K.constrainedGreen (Δ + W) hpos₁ f) ≤ 2 * p (K.constrainedGreen Δ hpos f) :=
        seminorm_constrainedGreen_add_le hpos hpos₁ p hW f
    _ ≤ 2 * (C * q f) := by gcongr; exact hG f
    _ = 2 * C * q f := by ring

omit [FiniteDimensional ℝ E] in
/-- **Positivity persists under a small perturbation**: `γ ‖x‖² ≤ ⟪x, Δ x⟫` on `K` and
`‖W x‖ ≤ ε ‖x‖` with `ε < γ` give `⟪x, (Δ + W) x⟫ ≥ (γ - ε) ‖x‖² > 0` on `K`. -/
theorem isPosOn_add_of_coercive {γ ε : ℝ} (hΔ : ∀ x ∈ K, γ * ‖x‖ ^ 2 ≤ ⟪x, Δ x⟫_ℝ)
    (hW : ∀ x, ‖W x‖ ≤ ε * ‖x‖) (hεγ : ε < γ) : K.IsPosOn (Δ + W) := by
  intro x hx hx0
  have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx0) 2
  have h1 : -(ε * ‖x‖ ^ 2) ≤ ⟪x, W x⟫_ℝ := by
    have h2 : ‖x‖ * ‖W x‖ ≤ ε * ‖x‖ ^ 2 := by
      calc ‖x‖ * ‖W x‖ ≤ ‖x‖ * (ε * ‖x‖) := mul_le_mul_of_nonneg_left (hW x) (norm_nonneg x)
        _ = ε * ‖x‖ ^ 2 := by ring
    linarith [neg_abs_le ⟪x, W x⟫_ℝ, abs_real_inner_le_norm x (W x)]
  rw [LinearMap.add_apply, inner_add_right]
  nlinarith [hΔ x hx]

/-- The constrained Green operator depends only on the form. -/
theorem constrainedGreen_congr {Δ' : E →ₗ[ℝ] E} (h : Δ = Δ') (hpos : K.IsPosOn Δ)
    (hpos' : K.IsPosOn Δ') : K.constrainedGreen Δ hpos = K.constrainedGreen Δ' hpos' := by
  subst h
  rfl

/-! ### The minimizing extension of the perturbed form -/

/-- **The perturbed extension has the same constraints**: `h₁ - h = -𝔊₁ (W h) ∈ K`. -/
theorem sub_constrainedGreen_add_sub_mem (hpos₁ : K.IsPosOn (Δ + W)) (h : E) :
    h - K.constrainedGreen (Δ + W) hpos₁ (W h) - h ∈ K := by
  rw [sub_sub_cancel_left]
  exact K.neg_mem (K.constrainedGreen (Δ + W) hpos₁ (W h)).2

/-- **The perturbed extension solves the perturbed constrained equation** (RS17 §9.3): if
`⟪x, Δ h⟫ = 0` on `K`, then `h₁ = h - 𝔊₁ (W h)` has `⟪x, (Δ + W) h₁⟫ = 0` on `K`. -/
theorem inner_add_apply_sub_constrainedGreen_add_eq_zero (hpos₁ : K.IsPosOn (Δ + W)) {h : E}
    (hh : ∀ x ∈ K, ⟪x, Δ h⟫_ℝ = 0) {x : E} (hx : x ∈ K) :
    ⟪x, (Δ + W) (h - K.constrainedGreen (Δ + W) hpos₁ (W h))⟫_ℝ = 0 := by
  rw [map_sub, inner_sub_right, inner_apply_constrainedGreen hpos₁ hx, LinearMap.add_apply,
    inner_add_right, hh x hx, zero_add, sub_self]

/-- **Uniqueness of the perturbed extension**: a vector `h'` with the constraints of `h`
(`h' - h ∈ K`) solving `⟪x, (Δ + W) h'⟫ = 0` on `K` is `h - 𝔊₁ (W h)`. -/
theorem eq_sub_constrainedGreen_add_of_inner_eq_zero (hpos₁ : K.IsPosOn (Δ + W)) {h h' : E}
    (hh : ∀ x ∈ K, ⟪x, Δ h⟫_ℝ = 0) (hK : h' - h ∈ K) (h0 : ∀ x ∈ K, ⟪x, (Δ + W) h'⟫_ℝ = 0) :
    h' = h - K.constrainedGreen (Δ + W) hpos₁ (W h) := by
  set d := h' - (h - K.constrainedGreen (Δ + W) hpos₁ (W h)) with hd
  have hdK : d ∈ K := by
    have : d = (h' - h) + K.constrainedGreen (Δ + W) hpos₁ (W h) := by rw [hd]; abel
    rw [this]
    exact K.add_mem hK (K.constrainedGreen (Δ + W) hpos₁ (W h)).2
  have hd0 : ⟪d, (Δ + W) d⟫_ℝ = 0 := by
    rw [hd, map_sub, inner_sub_right, h0 d hdK,
      inner_add_apply_sub_constrainedGreen_add_eq_zero hpos₁ hh hdK, sub_self]
  by_contra hne
  have := hpos₁ d hdK (sub_ne_zero.2 hne)
  linarith

/-- **The perturbed extension in every weighted norm** (RS17 (9.8)–(9.9)): with
`p (𝔊 f) ≤ C q f`, `q (W g) ≤ e p g` and `C e ≤ 1/2`, `p (h - 𝔊₁ (W h)) ≤ (1 + 2 C e) p h`. -/
theorem seminorm_sub_constrainedGreen_add_le (hpos : K.IsPosOn Δ) (hpos₁ : K.IsPosOn (Δ + W))
    (p q : Seminorm ℝ E) {C e : ℝ} (hC : 0 ≤ C)
    (hG : ∀ f, p (K.constrainedGreen Δ hpos f) ≤ C * q f) (hWe : ∀ g, q (W g) ≤ e * p g)
    (hCe : C * e ≤ 1 / 2) (h : E) :
    p (h - K.constrainedGreen (Δ + W) hpos₁ (W h)) ≤ (1 + 2 * C * e) * p h := by
  calc p (h - K.constrainedGreen (Δ + W) hpos₁ (W h))
      ≤ p h + p (K.constrainedGreen (Δ + W) hpos₁ (W h)) := map_sub_le_add p _ _
    _ ≤ p h + 2 * C * q (W h) := by
        gcongr
        exact seminorm_constrainedGreen_add_le_of_mul_le hpos hpos₁ p q hC hG hWe hCe _
    _ ≤ p h + 2 * C * (e * p h) := by
        gcongr
        exact hWe h
    _ = (1 + 2 * C * e) * p h := by ring

end Submodule
