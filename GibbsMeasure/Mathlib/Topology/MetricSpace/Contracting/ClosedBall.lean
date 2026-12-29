/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Contraction

/-!
# Quadratic perturbations of an affine map and Lipschitz perturbations of the identity

Two quantitative consequences of Banach's fixed point theorem on a closed ball
(`exists_unique_fixedPoint_closedBall`) in a complete real normed space `E`.

* `exists_unique_fixedPoint_add_of_quadratic`: if `T : Y →L[ℝ] E` has `‖T‖ ≤ C₀` and `N : E → Y` is
  quadratically small on the closed balls of radius `0 < r ≤ r₀` about `0`,
  `‖N x‖ ≤ C (q + r) r` and `‖N x - N y‖ ≤ C (q + r) ‖x - y‖`, then for `‖x₀‖ ≤ C₀ q` and
  `0 < q ≤ min (r₀ / (4 C₀)) (1 / (4 C₀ C (1 + 4 C₀)))` the map `x ↦ x₀ + T (N x)` has exactly one
  fixed point in the closed ball of radius `4 C₀ q`, and it has norm at most `2 C₀ q`.
* `exists_unique_sub_eq_of_lipschitz`: if `‖P x‖ ≤ r / 4` and `P` is `1/2`-Lipschitz on the closed
  ball of radius `r`, then `x ↦ x - P x` takes every value `y` with `‖y‖ ≤ r / 2` at exactly one
  point of that ball, of norm at most `3 r / 4`; `injOn_sub_of_lipschitz`: it is injective there.

These are the corrected Banach contraction of research note rs28 (L2.10)–(L2.11) for the Landau
chart of T. Bałaban, CMP 99 (1985), 75, Theorem 2 (§D–E): the term `C r²` of `N` (the quadratic
pure-gauge term that the printed (1.85) omits, `LatticeGauge.not_exists_norm_linkChart_sub_le`,
corrected in `LatticeGauge.exists_norm_linkChart_remainder_le`) is kept, the ball is closed (hence
complete), and uniqueness holds on a ball of fixed radius. The estimates `N` must satisfy at the
native gauge averages are owed (rs28 §5, step 4).
-/

@[expose] public section

open Metric

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **A quadratic perturbation of an affine map has one small fixed point** (rs28 (L2.10)–(L2.11)):
if `‖T‖ ≤ C₀`, `N` satisfies `‖N x‖ ≤ C (q + r) r` and `‖N x - N y‖ ≤ C (q + r) ‖x - y‖` on the
closed balls of radius `0 < r ≤ r₀`, `‖x₀‖ ≤ C₀ q` and
`0 < q ≤ min (r₀ / (4 C₀)) (1 / (4 C₀ C (1 + 4 C₀)))`, then `x ↦ x₀ + T (N x)` has a fixed point of
norm at most `2 C₀ q`, the only one in the closed ball of radius `4 C₀ q`. -/
theorem exists_unique_fixedPoint_add_of_quadratic (T : Y →L[ℝ] E) (N : E → Y) (x₀ : E)
    {C₀ C r₀ q : ℝ} (hC₀ : 0 < C₀) (hT : ‖T‖ ≤ C₀) (hC : 0 < C) (hx₀ : ‖x₀‖ ≤ C₀ * q)
    (hN : ∀ r, 0 < r → r ≤ r₀ → ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖N x‖ ≤ C * (q + r) * r ∧ ‖N x - N y‖ ≤ C * (q + r) * ‖x - y‖)
    (hq : 0 < q) (hq₀ : q ≤ r₀ / (4 * C₀)) (hqC : q ≤ 1 / (4 * C₀ * C * (1 + 4 * C₀))) :
    ∃ x, ‖x‖ ≤ 2 * C₀ * q ∧ x₀ + T (N x) = x ∧
      ∀ y ∈ closedBall (0 : E) (4 * C₀ * q), x₀ + T (N y) = y → y = x := by
  set r := 4 * C₀ * q with hr
  have hr0 : 0 < r := by positivity
  have hrr₀ : r ≤ r₀ := by
    rw [le_div_iff₀ (by positivity)] at hq₀
    linarith
  have hκ : C₀ * (C * (q + r)) ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hqC
    have e : C₀ * (C * (q + r)) = q * (4 * C₀ * C * (1 + 4 * C₀)) / 4 := by rw [hr]; ring
    rw [e]
    linarith
  have hκ0 : 0 ≤ C₀ * (C * (q + r)) := by positivity
  have hbound : ∀ x ∈ closedBall (0 : E) r, ‖x₀ + T (N x)‖ ≤ 2 * C₀ * q := by
    intro x hx
    obtain ⟨h1, -⟩ := hN r hr0 hrr₀ x hx x hx
    have h2 : ‖T (N x)‖ ≤ C₀ * (C * (q + r) * r) :=
      (T.le_opNorm _).trans (mul_le_mul hT h1 (norm_nonneg _) hC₀.le)
    have h3 := mul_le_mul_of_nonneg_right hκ hr0.le
    have e : C₀ * (C * (q + r) * r) = C₀ * (C * (q + r)) * r := by ring
    rw [e] at h2
    refine (norm_add_le _ _).trans ?_
    linarith
  have hmaps : ∀ x ∈ closedBall (0 : E) r, x₀ + T (N x) ∈ closedBall (0 : E) r := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    refine (hbound x hx).trans ?_
    rw [hr]
    nlinarith
  have hlip : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖(x₀ + T (N x)) - (x₀ + T (N y))‖ ≤ 1 / 4 * ‖x - y‖ := by
    intro x hx y hy
    obtain ⟨-, h1⟩ := hN r hr0 hrr₀ x hx y hy
    rw [add_sub_add_left_eq_sub, ← map_sub]
    refine (T.le_opNorm _).trans ?_
    calc ‖T‖ * ‖N x - N y‖ ≤ C₀ * (C * (q + r) * ‖x - y‖) :=
          mul_le_mul hT h1 (norm_nonneg _) hC₀.le
      _ = C₀ * (C * (q + r)) * ‖x - y‖ := by ring
      _ ≤ 1 / 4 * ‖x - y‖ := mul_le_mul_of_nonneg_right hκ (norm_nonneg _)
  obtain ⟨x, hx, hfix, huniq, -⟩ := exists_unique_fixedPoint_closedBall hr0.le (by norm_num)
    (by norm_num) hmaps hlip
  refine ⟨x, ?_, hfix, huniq⟩
  rw [← hfix]
  exact hbound x hx

omit [NormedSpace ℝ E] in
/-- **A Lipschitz perturbation of the identity is a bijection near `0`** (rs28 §4.1, the coverage
of `λ ↦ λ - H′ D′(λ)`): if `‖P x‖ ≤ r / 4` and `‖P x - P y‖ ≤ ‖x - y‖ / 2` on the closed ball of
radius `r`, every `y` with `‖y‖ ≤ r / 2` is `x - P x` for exactly one `x` of that ball, and
`‖x‖ ≤ 3 r / 4`. -/
theorem exists_unique_sub_eq_of_lipschitz (P : E → E) {r : ℝ} (hr : 0 ≤ r)
    (hP : ∀ x ∈ closedBall (0 : E) r, ‖P x‖ ≤ r / 4)
    (hlip : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖P x - P y‖ ≤ 1 / 2 * ‖x - y‖)
    (y : E) (hy : ‖y‖ ≤ r / 2) :
    ∃ x, ‖x‖ ≤ 3 * r / 4 ∧ x - P x = y ∧
      ∀ x' ∈ closedBall (0 : E) r, x' - P x' = y → x' = x := by
  have hbound : ∀ x ∈ closedBall (0 : E) r, ‖y + P x‖ ≤ 3 * r / 4 := fun x hx ↦
    (norm_add_le _ _).trans (by linarith [hP x hx])
  have hmaps : ∀ x ∈ closedBall (0 : E) r, y + P x ∈ closedBall (0 : E) r := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]
    linarith [hbound x hx]
  have hlip' : ∀ x ∈ closedBall (0 : E) r, ∀ x' ∈ closedBall (0 : E) r,
      ‖(y + P x) - (y + P x')‖ ≤ 1 / 2 * ‖x - x'‖ := fun x hx x' hx' ↦ by
    rw [add_sub_add_left_eq_sub]
    exact hlip x hx x' hx'
  obtain ⟨x, hx, hfix, huniq, -⟩ := exists_unique_fixedPoint_closedBall hr (by norm_num)
    (by norm_num) hmaps hlip'
  refine ⟨x, ?_, ?_, fun x' hx' h ↦ huniq x' hx' ?_⟩
  · rw [← hfix]
    exact hbound x hx
  · rw [sub_eq_iff_eq_add]
    exact hfix.symm
  · rw [← h, sub_add_cancel]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- **A `1/2`-Lipschitz perturbation of the identity is injective** on the ball where `P` is
`1/2`-Lipschitz: `x - P x = x' - P x'` forces `‖x - x'‖ ≤ ‖x - x'‖ / 2`. -/
theorem injOn_sub_of_lipschitz (P : E → E) {s : Set E}
    (hlip : ∀ x ∈ s, ∀ y ∈ s, ‖P x - P y‖ ≤ 1 / 2 * ‖x - y‖) :
    Set.InjOn (fun x ↦ x - P x) s := by
  intro x hx x' hx' h
  have e : x - x' = P x - P x' := by
    have h' : x - P x = x' - P x' := h
    rw [sub_eq_sub_iff_sub_eq_sub] at h'
    rw [h']
  have h1 := hlip x hx x' hx'
  rw [← e] at h1
  have h2 : ‖x - x'‖ ≤ 0 := by linarith [norm_nonneg (x - x')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
