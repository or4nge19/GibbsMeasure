/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoreMinimizer
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincareCombTree

/-!
# The box estimates (H), (J), (N) give the wide-chart hypotheses

Research note RS11 `solution.md` §4.1 states the physical box estimates of the large-field
operation in the fixed-exterior axial chart, `∇𝒜(b) = K b + f + N b`:

* **(H)** `⟨b, K b⟩ ≥ γ₀ ‖∂b‖² - e_H ‖b‖²`, the Poincaré inequality `‖b‖² ≤ d D⁵ ‖∂b‖²` on the
  slice, and `e_H d D⁵ ≤ γ₀ / 2`;
* **(J)** `‖f_i‖ ≤ 4 B₃² ε` for every coordinate;
* **(N)** `N b = P₀ H* G(H b)` with `‖H‖ ≤ C_H`, `‖H*‖ ≤ C_{H*}`, `‖P₀‖ ≤ C_P` (sup norms) and
  `G` Lipschitz with constant `4 C₄ r_A` on the sup ball of radius `r_A`.

This file proves the transfer algebra (RS8 (4.19), (4.22), (4.25)–(4.26); RS11 (4.6)): (H) gives
the coercivity `⟨b, K b⟩ ≥ γ₀ / (2 d D⁵) ‖b‖²` (`coercive_of_hessian_of_poincare`); (N) gives the
sup Lipschitz bound `‖N x - N y‖_∞ ≤ C_P C_{H*} 4 C₄ r_A C_H ‖x - y‖_∞` on the sup ball of radius
`r` when `C_H r ≤ r_A` (`norm_comp_sub_le_of_lipschitz`), which the conversion
`norm_sub_le_of_norm_ofLp_sub_le_of_card_le` turns into the square-sum bound with the factor
`8 D²`; (J) is the pointwise source bound. These are the hypotheses of the wide-chart theorem
`exists_coreCritical_of_coercive_of_norm_apply_le`.

**The Poincaré inequality of (H)** is CMP 122 (1989) 355, (1.8), on the axial slice of the box: the
comb-tree inequality `sum_norm_sq_le_of_combTree` (`BoxPoincareCombTree`, constant
`P = (d - 1) D² (D + 1)^{d - 2} ≤ d D^{d + 1}`). `coercive_of_hessian_of_combTree` composes it with
`coercive_of_hessian_of_poincare` for a coordinate map `Φ` of the slice onto the `1`-forms of a
rectangle vanishing on its comb tree, isometric for the square-sum norm of the links, and the
curl `D` isometric for the square-sum norm of the plaquettes.

**Owed (not assumed here):** the realization of (H), (J), (N) by the physical operators
`H_{1,k,Z}`, `J_{k,Z}`, `Δ_{1,Z}` and the full remainder of the fixed-exterior box
(`BoxHessianRealization`, `BoxCurrentRealization`, `BoxRemainderRealization`, RS11 §4.3), which
needs the box objects of CMP 122 (1989) 175, (1.73)–(1.77), not in the carrier.
-/

@[expose] public section

open Metric
open scoped RealInnerProductSpace

namespace LatticeGauge.LargeField

/-- **(H) gives the coercivity** (RS8 (4.19), RS11 (4.6)): from
`⟨b, K b⟩ ≥ γ₀ ‖∂b‖² - e_H ‖b‖²`, the Poincaré inequality `‖b‖² ≤ P ‖∂b‖²` and `e_H P ≤ γ₀ / 2`,
`⟨b, K b⟩ ≥ γ₀ / (2 P) ‖b‖²`. -/
theorem coercive_of_hessian_of_poincare {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SeminormedAddCommGroup F] {K : E →L[ℝ] E} {D : E → F}
    {γ₀ eH P : ℝ} (hγ₀ : 0 < γ₀) (hP : 0 < P)
    (hH : ∀ b, γ₀ * ‖D b‖ ^ 2 - eH * ‖b‖ ^ 2 ≤ ⟪b, K b⟫)
    (hpoinc : ∀ b, ‖b‖ ^ 2 ≤ P * ‖D b‖ ^ 2) (he : eH * P ≤ γ₀ / 2) (b : E) :
    γ₀ / (2 * P) * ‖b‖ ^ 2 ≤ ⟪b, K b⟫ := by
  have h1 : γ₀ / P * ‖b‖ ^ 2 ≤ γ₀ * ‖D b‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hP]
    nlinarith [hpoinc b]
  have h2 : eH * ‖b‖ ^ 2 ≤ γ₀ / (2 * P) * ‖b‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h3 : γ₀ / (2 * P) * ‖b‖ ^ 2 = γ₀ / P * ‖b‖ ^ 2 - γ₀ / (2 * P) * ‖b‖ ^ 2 := by
    field_simp
    ring
  linarith [hH b]

/-- **(H) and the comb-tree Poincaré inequality give the coercivity** (CMP 122 (1989) 355,
(1.7)–(1.8)): if `b ↦ Φ b` maps `E` onto `1`-forms of the rectangle `x ≤ D` of the box vanishing
on its comb tree, with `‖b‖² = ∑_links ‖Φ b‖²` and `‖D b‖² = ∑_plaquettes ‖curl Φ b‖²`, then (H)
`⟨b, K b⟩ ≥ γ₀ ‖D b‖² - e_H ‖b‖²` and `e_H P ≤ γ₀ / 2`, `P = (d - 1) D₀² (D₀ + 1)^{d - 2}`, give
`⟨b, K b⟩ ≥ γ₀ / (2 P) ‖b‖²`. -/
theorem coercive_of_hessian_of_combTree {ι E' E F : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}
    [NeZero n] [SeminormedAddCommGroup E'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] {K : E →L[ℝ] E} {D : E → F} (Φ : E → ι → (ι → Fin n) → E')
    {Dr : ι → ℕ} {D₀ : ℕ} (hD : ∀ κ, Dr κ ≤ D₀) (hDn : ∀ κ, Dr κ < n) (hD₀ : 1 ≤ D₀)
    (hd : 2 ≤ Fintype.card ι)
    (hΦ : ∀ b, ‖b‖ ^ 2 = ∑ μ, ∑ x ∈ rectLinks n Dr μ, ‖Φ b μ x‖ ^ 2)
    (hD' : ∀ b, ‖D b‖ ^ 2 = ∑ μ, ∑ ν ∈ Finset.univ.filter (· < μ),
      ∑ y ∈ rectPlaquettes n Dr ν μ, ‖boxCurl (Φ b) ν μ y‖ ^ 2)
    (htree : ∀ b μ, ∀ x ∈ rectLinks n Dr μ, (∀ κ < μ, (x κ : ℕ) = 0) → Φ b μ x = 0)
    {γ₀ eH : ℝ} (hγ₀ : 0 < γ₀) (hH : ∀ b, γ₀ * ‖D b‖ ^ 2 - eH * ‖b‖ ^ 2 ≤ ⟪b, K b⟫)
    (he : eH * ((Fintype.card ι - 1 : ℕ) * D₀ ^ 2 * (D₀ + 1) ^ (Fintype.card ι - 2) : ℕ) ≤
      γ₀ / 2) (b : E) :
    γ₀ / (2 * ((Fintype.card ι - 1 : ℕ) * D₀ ^ 2 * (D₀ + 1) ^ (Fintype.card ι - 2) : ℕ)) *
      ‖b‖ ^ 2 ≤ ⟪b, K b⟫ := by
  have hP : (0 : ℝ) <
      ((Fintype.card ι - 1 : ℕ) * D₀ ^ 2 * (D₀ + 1) ^ (Fintype.card ι - 2) : ℕ) := by
    have h1 : 1 ≤ Fintype.card ι - 1 := by omega
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)
  refine coercive_of_hessian_of_poincare hγ₀ hP hH (fun b ↦ ?_) he b
  rw [hΦ, hD']
  exact sum_norm_sq_le_of_combTree hD hDn (htree b)

/-- **(N) gives the Lipschitz bound** (RS8 (4.25)–(4.26)): for `N x = P (H* (G (H x)))` with `H`,
`H*`, `P` bounded by `C_H`, `C_{H*}`, `C_P`, `G` Lipschitz with constant `C_G` on the ball of
radius `r_A`, and `C_H r ≤ r_A`, `N` is Lipschitz with constant `C_P C_{H*} C_G C_H` on the ball
of radius `r`. -/
theorem norm_comp_sub_le_of_lipschitz {E₁ E₂ E₃ E₄ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [SeminormedAddCommGroup E₃] [SeminormedAddCommGroup E₄]
    {H : E₁ →+ E₂} {G : E₂ → E₃} {Hs : E₃ →+ E₄} {P : E₄ →+ E₄} {C_H C_Hs C_P C_G r r_A : ℝ}
    (hH : ∀ x, ‖H x‖ ≤ C_H * ‖x‖) (hHs : ∀ w, ‖Hs w‖ ≤ C_Hs * ‖w‖)
    (hP : ∀ z, ‖P z‖ ≤ C_P * ‖z‖) (hH0 : 0 ≤ C_H) (hHs0 : 0 ≤ C_Hs) (hP0 : 0 ≤ C_P)
    (hG : ∀ u v, ‖u‖ ≤ r_A → ‖v‖ ≤ r_A → ‖G u - G v‖ ≤ C_G * ‖u - v‖) (hG0 : 0 ≤ C_G)
    (hr : C_H * r ≤ r_A) {x y : E₁} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖P (Hs (G (H x))) - P (Hs (G (H y)))‖ ≤ C_P * C_Hs * C_G * C_H * ‖x - y‖ := by
  have hux : ‖H x‖ ≤ r_A := (hH x).trans ((mul_le_mul_of_nonneg_left hx hH0).trans hr)
  have huy : ‖H y‖ ≤ r_A := (hH y).trans ((mul_le_mul_of_nonneg_left hy hH0).trans hr)
  calc ‖P (Hs (G (H x))) - P (Hs (G (H y)))‖
      = ‖P (Hs (G (H x) - G (H y)))‖ := by rw [map_sub, map_sub]
    _ ≤ C_P * ‖Hs (G (H x) - G (H y))‖ := hP _
    _ ≤ C_P * (C_Hs * ‖G (H x) - G (H y)‖) := mul_le_mul_of_nonneg_left (hHs _) hP0
    _ ≤ C_P * (C_Hs * (C_G * ‖H x - H y‖)) := by
        gcongr
        exact hG _ _ hux huy
    _ ≤ C_P * (C_Hs * (C_G * (C_H * ‖x - y‖))) := by
        gcongr
        rw [← map_sub]
        exact hH _
    _ = C_P * C_Hs * C_G * C_H * ‖x - y‖ := by ring

end LatticeGauge.LargeField
