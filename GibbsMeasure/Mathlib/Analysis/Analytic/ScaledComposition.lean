/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Compositions of many maps with summable defects

Let `T j : E (j + 1) → E j`, `j < K`, be maps between normed spaces (the coarsening steps of a
tower, in scaled norms). Assume each is analytic on the ball of radius `r` and satisfies
`‖T j x‖ ≤ (1 + a j ‖x‖) ‖x‖` there. Then the composite `T 0 ∘ ⋯ ∘ T (K - 1)` (`composeSteps`)
behaves as follows (`analyticOnNhd_composeSteps`):
* it is analytic on the ball of radius `r e^{-r S} / 2`, where `S ≥ ∑_{j < K} a j`;
* it is bounded there by `‖composeSteps K x‖ ≤ e^{r S} ‖x‖`.

The radius and the constant depend on `K` only through `S`. So they are uniform in the number of
steps when the defects are summable.

This is the generic multiscale step behind constants uniform in `k` for `M^k`. In T. Bałaban's
scaled norms the defects decay geometrically in the level gap: for a field with
`|A| < B₁ (α₀ + α₁) (L^j η)⁻¹` on `Ω_j`, the contour logarithms of the `n`-th level are bounded by
`4 d B₁ (α₀ + α₁) L^{n + 1 - j}` (CMP 99 (1985), 75, (1.71)) and their sum by `16 d B₁ (α₀ + α₁)`
uniformly in `j` ((1.72)–(1.73)). Those bounds rest on the averaging operations of CMP 98
(1985), §C–§D ((105)–(108), (130)) and on the bounds (1.69) of Theorem 4; they are not proved
here.
-/

@[expose] public section

open Metric Finset

/-- The composite `T 0 ∘ T 1 ∘ ⋯ ∘ T (K - 1) : E K → E 0` of `K` steps. -/
def composeSteps {E : ℕ → Type*} (T : ∀ j, E (j + 1) → E j) : (K : ℕ) → E K → E 0
  | 0 => id
  | K + 1 => composeSteps T K ∘ T K

theorem composeSteps_succ {E : ℕ → Type*} (T : ∀ j, E (j + 1) → E j) (K : ℕ) (x : E (K + 1)) :
    composeSteps T (K + 1) x = composeSteps T K (T K x) :=
  rfl

variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)]

/-- **Compositions of many maps with summable defects**: analytic on a ball and linearly
bounded, with radius and constant depending on the number of steps only through `S`. -/
theorem analyticOnNhd_composeSteps (T : ∀ j, E (j + 1) → E j) {r : ℝ} (a : ℕ → ℝ) (hr : 0 < r)
    (ha : ∀ j, 0 ≤ a j) (hT : ∀ j, AnalyticOnNhd ℂ (T j) (ball 0 r))
    (hTb : ∀ j, ∀ x ∈ ball (0 : E (j + 1)) r, ‖T j x‖ ≤ (1 + a j * ‖x‖) * ‖x‖) :
    ∀ (K : ℕ) (S : ℝ), ∑ j ∈ range K, a j ≤ S →
      AnalyticOnNhd ℂ (composeSteps T K) (ball 0 (r * Real.exp (-(r * S)) / 2)) ∧
      ∀ x ∈ ball (0 : E K) (r * Real.exp (-(r * S)) / 2),
        ‖composeSteps T K x‖ ≤ Real.exp (r * S) * ‖x‖ := by
  intro K
  induction K with
  | zero =>
    intro S _
    refine ⟨analyticOnNhd_id, fun x _ ↦ ?_⟩
    have hS : 0 ≤ S := by simpa using ‹∑ j ∈ range 0, a j ≤ S›
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  | succ K ih =>
    intro S hS
    rw [Finset.sum_range_succ] at hS
    set S' := S - a K
    have hS' : ∑ j ∈ range K, a j ≤ S' := by simp only [S']; linarith
    obtain ⟨han, hb⟩ := ih S' hS'
    have hsum0 : 0 ≤ ∑ j ∈ range K, a j := Finset.sum_nonneg fun j _ ↦ ha j
    have hS'0 : 0 ≤ S' := hsum0.trans hS'
    -- the first step maps the small ball into the ball of the remaining steps
    have hρ : r * Real.exp (-(r * S)) / 2 ≤ r / 2 := by
      have : Real.exp (-(r * S)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ha K])
      nlinarith
    have hstep : ∀ x ∈ ball (0 : E (K + 1)) (r * Real.exp (-(r * S)) / 2),
        ‖T K x‖ ≤ Real.exp (r * a K) * ‖x‖ := fun x hx ↦ by
      have hx' : ‖x‖ < r * Real.exp (-(r * S)) / 2 := mem_ball_zero_iff.1 hx
      have hxr : x ∈ ball (0 : E (K + 1)) r := mem_ball_zero_iff.2 (by linarith)
      refine (hTb K x hxr).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h1 : 1 + a K * ‖x‖ ≤ 1 + a K * r :=
        by nlinarith [ha K, norm_nonneg x, mem_ball_zero_iff.1 hxr]
      refine h1.trans ?_
      have := Real.add_one_le_exp (r * a K)
      linarith [mul_comm (a K) r]
    have hmaps : Set.MapsTo (T K) (ball (0 : E (K + 1)) (r * Real.exp (-(r * S)) / 2))
        (ball 0 (r * Real.exp (-(r * S')) / 2)) := fun x hx ↦ by
      rw [mem_ball_zero_iff]
      have hx' : ‖x‖ < r * Real.exp (-(r * S)) / 2 := mem_ball_zero_iff.1 hx
      have he : Real.exp (r * a K) * (r * Real.exp (-(r * S)) / 2) =
          r * Real.exp (-(r * S')) / 2 := by
        have : Real.exp (r * a K) * Real.exp (-(r * S)) = Real.exp (-(r * S')) := by
          rw [← Real.exp_add]; congr 1; simp only [S']; ring
        rw [← this]; ring
      calc ‖T K x‖ ≤ Real.exp (r * a K) * ‖x‖ := hstep x hx
        _ < Real.exp (r * a K) * (r * Real.exp (-(r * S)) / 2) :=
          mul_lt_mul_of_pos_left hx' (Real.exp_pos _)
        _ = r * Real.exp (-(r * S')) / 2 := he
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hxr : x ∈ ball (0 : E (K + 1)) r :=
        ball_subset_ball (hρ.trans (by linarith)) hx
      exact (han _ (hmaps hx)).comp (hT K x hxr)
    · rw [composeSteps_succ]
      refine (hb _ (hmaps hx)).trans ?_
      calc Real.exp (r * S') * ‖T K x‖ ≤ Real.exp (r * S') * (Real.exp (r * a K) * ‖x‖) :=
            mul_le_mul_of_nonneg_left (hstep x hx) (Real.exp_pos _).le
        _ = Real.exp (r * S) * ‖x‖ := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; simp only [S']; ring
