/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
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

The same holds for the iterates from the finest level, `T j : E j → E (j + 1)`,
`G (j + 1) = T j ∘ G j` (`iterSteps`, `analyticOnNhd_iterSteps`): every `G j`, `j ≤ K`, is analytic
on the same ball and bounded by `e^{r S} ‖x‖`; so is the hierarchy `x ↦ (P j (G j x))_{0 < j ≤ K}`
read through maps of norm at most `1` (`analyticOnNhd_pi_iterSteps`), the constraint of the
averages of all levels on nested domains.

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

/-! ### Iterates from the finest level -/

/-- The iterates `G 0 = id`, `G (j + 1) = T j ∘ G j : E 0 → E j` of steps `T j : E j → E (j + 1)`:
the averages of all levels of a field of the finest level `0`. -/
def iterSteps {E : ℕ → Type*} (T : ∀ j, E j → E (j + 1)) : (j : ℕ) → E 0 → E j
  | 0 => id
  | j + 1 => T j ∘ iterSteps T j

theorem iterSteps_succ {E : ℕ → Type*} (T : ∀ j, E j → E (j + 1)) (j : ℕ) (x : E 0) :
    iterSteps T (j + 1) x = T j (iterSteps T j x) :=
  rfl

/-- **All iterates of steps with summable defects**: if `S ≥ ∑_{j < K} a j`, every iterate
`G j`, `j ≤ K`, is analytic on the ball of radius `r e^{-r S} / 2` and bounded there by
`‖G j x‖ ≤ e^{r ∑_{i < j} a i} ‖x‖ ≤ e^{r S} ‖x‖`. The radius and the constant depend on the
number of steps only through `S`. -/
theorem analyticOnNhd_iterSteps (T : ∀ j, E j → E (j + 1)) {r : ℝ} (a : ℕ → ℝ) (hr : 0 < r)
    (ha : ∀ j, 0 ≤ a j) (hT : ∀ j, AnalyticOnNhd ℂ (T j) (ball 0 r))
    (hTb : ∀ j, ∀ x ∈ ball (0 : E j) r, ‖T j x‖ ≤ (1 + a j * ‖x‖) * ‖x‖) {K : ℕ} {S : ℝ}
    (hS : ∑ j ∈ range K, a j ≤ S) :
    ∀ j ≤ K, AnalyticOnNhd ℂ (iterSteps T j) (ball 0 (r * Real.exp (-(r * S)) / 2)) ∧
      ∀ x ∈ ball (0 : E 0) (r * Real.exp (-(r * S)) / 2),
        ‖iterSteps T j x‖ ≤ Real.exp (r * ∑ i ∈ range j, a i) * ‖x‖ := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨analyticOnNhd_id, fun x _ ↦ ?_⟩
    simp [iterSteps]
  | succ j ih =>
    intro hj
    obtain ⟨han, hb⟩ := ih (by omega)
    have hSj : ∑ i ∈ range j, a i ≤ S :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun i _ _ ↦ ha i).trans hS
    have hy : ∀ x ∈ ball (0 : E 0) (r * Real.exp (-(r * S)) / 2),
        ‖iterSteps T j x‖ < r / 2 := fun x hx ↦ by
      have hx' := mem_ball_zero_iff.1 hx
      have he : Real.exp (r * ∑ i ∈ range j, a i) ≤ Real.exp (r * S) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hSj hr.le)
      calc ‖iterSteps T j x‖ ≤ Real.exp (r * ∑ i ∈ range j, a i) * ‖x‖ := hb x hx
        _ ≤ Real.exp (r * S) * ‖x‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
        _ < Real.exp (r * S) * (r * Real.exp (-(r * S)) / 2) :=
          mul_lt_mul_of_pos_left hx' (Real.exp_pos _)
        _ = r / 2 := by
          rw [show Real.exp (r * S) * (r * Real.exp (-(r * S)) / 2) =
            r * (Real.exp (r * S) * Real.exp (-(r * S))) / 2 by ring, ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, mul_one]
    have hyr : ∀ x ∈ ball (0 : E 0) (r * Real.exp (-(r * S)) / 2),
        iterSteps T j x ∈ ball (0 : E j) r := fun x hx ↦
      mem_ball_zero_iff.2 ((hy x hx).trans (by linarith))
    refine ⟨fun x hx ↦ (hT j _ (hyr x hx)).comp (han x hx), fun x hx ↦ ?_⟩
    rw [iterSteps_succ, Finset.sum_range_succ, mul_add, Real.exp_add]
    have hyx := hy x hx
    calc ‖T j (iterSteps T j x)‖
        ≤ (1 + a j * ‖iterSteps T j x‖) * ‖iterSteps T j x‖ := hTb j _ (hyr x hx)
      _ ≤ Real.exp (r * a j) * ‖iterSteps T j x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 : a j * ‖iterSteps T j x‖ ≤ r * a j := by
            nlinarith [ha j, norm_nonneg (iterSteps T j x)]
          linarith [Real.add_one_le_exp (r * a j)]
      _ ≤ Real.exp (r * a j) * (Real.exp (r * ∑ i ∈ range j, a i) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hb x hx) (Real.exp_pos _).le
      _ = Real.exp (r * ∑ i ∈ range j, a i) * Real.exp (r * a j) * ‖x‖ := by ring

/-- **The hierarchy of averages** (the constraint on nested domains): the levels `0 < j ≤ K`
read through maps `P j` of norm at most `1` (the restriction to the layer of the level),
`x ↦ (P j (G j x))_j`, is analytic on the ball of radius `r e^{-r S} / 2` and bounded there by
`e^{r S} ‖x‖`. -/
theorem analyticOnNhd_pi_iterSteps {C : ℕ → Type*} [∀ j, NormedAddCommGroup (C j)]
    [∀ j, NormedSpace ℂ (C j)] (T : ∀ j, E j → E (j + 1)) (P : ∀ j, E j →L[ℂ] C j)
    (hP : ∀ j, ‖P j‖ ≤ 1) {r : ℝ} (a : ℕ → ℝ) (hr : 0 < r) (ha : ∀ j, 0 ≤ a j)
    (hT : ∀ j, AnalyticOnNhd ℂ (T j) (ball 0 r))
    (hTb : ∀ j, ∀ x ∈ ball (0 : E j) r, ‖T j x‖ ≤ (1 + a j * ‖x‖) * ‖x‖) (K : ℕ) {S : ℝ}
    (hS : ∑ j ∈ range K, a j ≤ S) :
    AnalyticOnNhd ℂ (fun x (j : Fin K) ↦ P (j + 1) (iterSteps T (j + 1) x))
        (ball 0 (r * Real.exp (-(r * S)) / 2)) ∧
      ∀ x ∈ ball (0 : E 0) (r * Real.exp (-(r * S)) / 2),
        ‖fun j : Fin K ↦ P (j + 1) (iterSteps T (j + 1) x)‖ ≤ Real.exp (r * S) * ‖x‖ := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun j _ ↦ ha j).trans hS
  have hit := analyticOnNhd_iterSteps T a hr ha hT hTb hS
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine analyticAt_pi_iff.2 fun j ↦ ?_
    exact (P (j + 1)).analyticAt _ |>.comp ((hit (j + 1) (by omega)).1 x hx)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    have hj := (hit (j + 1) (by omega)).2 x hx
    have hsum : ∑ i ∈ range (j + 1), a i ≤ S :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun i _ _ ↦ ha i).trans hS
    calc ‖P (j + 1) (iterSteps T (j + 1) x)‖ ≤ ‖P (j + 1)‖ * ‖iterSteps T (j + 1) x‖ :=
          (P (j + 1)).le_opNorm _
      _ ≤ 1 * (Real.exp (r * ∑ i ∈ range (j + 1), a i) * ‖x‖) :=
          mul_le_mul (hP _) hj (norm_nonneg _) zero_le_one
      _ ≤ Real.exp (r * S) * ‖x‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum hr.le)) (norm_nonneg _)
