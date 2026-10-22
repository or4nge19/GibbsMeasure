/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder
public import GibbsMeasure.Mathlib.Analysis.Analytic.Contraction

/-!
# The linearising change of variables

T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, CMP 109 (1987),
§2 after (2.10), where it is called easy and is proved only by reference. A nonlinear constraint
`Q B + C(B) = W` has a linear map `Q`, a remainder `C` analytic of second order at `0`
(`C 0 = 0`, `C′(0) = 0`), and a right inverse `h` of `Q` (`Q h = 1`; Bałaban's `L Q̃ h = I`).
The substitution `B′ = B - h D(B)` makes it linear: `Q B′ + C(B′) = Q B`, where `D` solves
`D = C(B - h D)`. CMP 109 says exactly that `D̃(B) - C̃(B - h D̃(B)) = 0`.

**Theorem** (`exists_linearizingChange`). Suppose `C` is analytic on the ball of radius `ρ`, with
`‖C‖ ≤ M` there, and `‖h‖ ≤ η`. Let `K = 8 M / ρ²` and `b = min (ρ / 8) (1 / (4 K η + 1))`. Then
on the ball `‖B‖ < b` there is an analytic `D` with
* `D(B) = C(B - h D(B))`, so the substitution linearises the constraint;
* `‖D(B)‖ ≤ 2 K ‖B‖²` and `‖D(B) - C(B)‖ ≤ 4 K² η ‖B‖³`. In particular `D` and `C` agree to second
  order, Bałaban's `D̃^{(2)} = C̃^{(2)}`;
* `D(B)` is the only solution in the closed ball of radius `4 K b²`.

The constants depend only on `ρ`, `M`, `η` and not on the dimension. On a lattice in the sup norm,
with `C` the remainder of the averaged constraint, they are independent of the volume. The proof
is a contraction (`exists_analyticOnNhd_fixedPoint`) using the dimension-free second-order
remainder `norm_sub_sub_fderiv_zero_le`.
-/

@[expose] public section

open Metric

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **The linearising change of variables** (CMP 109 §2 after (2.10)), with explicit constants:
see the module documentation. -/
theorem exists_linearizingChange (Q : E →L[ℂ] Y) (h : Y →L[ℂ] E) (hQh : ∀ w, Q (h w) = w)
    {C : E → Y} {ρ M η : ℝ} (hρ : 0 < ρ) (hC : AnalyticOnNhd ℂ C (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : E) ρ, ‖C z‖ ≤ M) (hC0 : C 0 = 0) (hC1 : fderiv ℂ C 0 = 0)
    (hη : ‖h‖ ≤ η) :
    ∃ D : E → Y,
      AnalyticOnNhd ℂ D (ball 0 (min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * η + 1)))) ∧
      ∀ B ∈ ball (0 : E) (min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * η + 1))),
        D B = C (B - h (D B)) ∧ Q (B - h (D B)) + C (B - h (D B)) = Q B ∧
        ‖D B‖ ≤ 2 * (8 * M / ρ ^ 2) * ‖B‖ ^ 2 ∧
        ‖D B - C B‖ ≤ 4 * (8 * M / ρ ^ 2) ^ 2 * η * ‖B‖ ^ 3 ∧
        ∀ D' ∈ closedBall (0 : Y)
            (4 * (8 * M / ρ ^ 2) * min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * η + 1)) ^ 2),
          D' = C (B - h D') → D' = D B := by
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  set K := 8 * M / ρ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set b := min (ρ / 8) (1 / (4 * K * η + 1)) with hb
  have hb0 : 0 < b := lt_min (by positivity) (by positivity)
  have hbρ : b ≤ ρ / 8 := min_le_left _ _
  have hbη : 4 * K * η * b ≤ 1 := by
    have h1 : b ≤ 1 / (4 * K * η + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg (mul_nonneg hK0 hη0) hb0.le]
  set r := 4 * K * b ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hrη : η * r ≤ b := by
    have : η * r = (4 * K * η * b) * b := by rw [hr]; ring
    rw [this]
    nlinarith
  set θ := 2 * K * b * η with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 / 2 := by rw [hθ]; linarith
  -- the substitution stays in the ball of radius `2 b ≤ ρ / 4`
  have hsub : ∀ B ∈ ball (0 : E) b, ∀ D ∈ closedBall (0 : Y) r, ‖B - h D‖ ≤ 2 * b := by
    intro B hB D hD
    rw [mem_ball_zero_iff] at hB
    rw [mem_closedBall_zero_iff] at hD
    have : ‖h D‖ ≤ η * r := (h.le_opNorm D).trans (mul_le_mul hη hD (norm_nonneg _) hη0)
    calc ‖B - h D‖ ≤ ‖B‖ + ‖h D‖ := norm_sub_le _ _
      _ ≤ 2 * b := by linarith
  have h2b : 2 * b ≤ ρ / 4 := by linarith
  -- the remainder estimates
  have hrem : ∀ x y : E, ‖x‖ ≤ 2 * b → ‖y‖ ≤ 2 * b →
      ‖C x - C y‖ ≤ K * (2 * b) * ‖x - y‖ := fun x y hx hy ↦ by
    have := norm_sub_sub_fderiv_zero_le hρ hC hM h2b hx hy
    rwa [hC1, zero_apply, sub_zero] at this
  set T : Y × E → Y := fun p ↦ C (p.2 - h p.1) with hT
  have hTan : AnalyticOnNhd ℂ T (closedBall (0 : Y) r ×ˢ ball (0 : E) b) := by
    intro p hp
    have hlin : AnalyticAt ℂ (fun p : Y × E ↦ p.2 - h p.1) p :=
      ((ContinuousLinearMap.snd ℂ Y E) - h.comp (ContinuousLinearMap.fst ℂ Y E)).analyticAt p
    refine (hC _ ?_).comp hlin
    rw [mem_ball_zero_iff]
    exact (hsub p.2 hp.2 p.1 hp.1).trans_lt (by linarith)
  have hmaps : ∀ B ∈ ball (0 : E) b, ∀ D ∈ closedBall (0 : Y) r,
      T (D, B) ∈ closedBall (0 : Y) r := fun B hB D hD ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 := hrem (B - h D) 0 (hsub B hB D hD) (by rw [norm_zero]; positivity)
    rw [hC0, sub_zero, sub_zero] at h1
    calc ‖T (D, B)‖ ≤ K * (2 * b) * ‖B - h D‖ := h1
      _ ≤ K * (2 * b) * (2 * b) := by gcongr; exact hsub B hB D hD
      _ = r := by rw [hr]; ring
  have hlip : ∀ B ∈ ball (0 : E) b, ∀ D ∈ closedBall (0 : Y) r, ∀ D' ∈ closedBall (0 : Y) r,
      ‖T (D, B) - T (D', B)‖ ≤ θ * ‖D - D'‖ := fun B hB D hD D' hD' ↦ by
    have h1 := hrem (B - h D) (B - h D') (hsub B hB D hD) (hsub B hB D' hD')
    have e : B - h D - (B - h D') = h (D' - D) := by rw [map_sub]; abel
    rw [e] at h1
    have h2 : ‖h (D' - D)‖ ≤ η * ‖D - D'‖ := by
      rw [← norm_neg, ← map_neg, neg_sub]
      exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
    calc ‖T (D, B) - T (D', B)‖ ≤ K * (2 * b) * ‖h (D' - D)‖ := h1
      _ ≤ K * (2 * b) * (η * ‖D - D'‖) := by gcongr
      _ = θ * ‖D - D'‖ := by rw [hθ]; ring
  obtain ⟨D, hDfix, hDan, hDbd⟩ := exists_analyticOnNhd_fixedPoint (T := T) isOpen_ball hr0 hθ0
    (by linarith) hTan hmaps hlip
  refine ⟨D, hDan, fun B hB ↦ ?_⟩
  obtain ⟨hDr, hDeq, hDuniq⟩ := hDfix B hB
  have hBb : ‖B‖ < b := mem_ball_zero_iff.1 hB
  have hfix : D B = C (B - h (D B)) := hDeq.symm
  -- `‖D B‖ ≤ 2 K ‖B‖²`
  have hCB : ‖C B‖ ≤ K * ‖B‖ * ‖B‖ := by
    have := norm_sub_sub_fderiv_zero_le hρ hC hM (ρ := ‖B‖) (by linarith) le_rfl
      (by simp : ‖(0 : E)‖ ≤ ‖B‖) (x := B)
    rwa [hC0, hC1, zero_apply, sub_zero, sub_zero, sub_zero] at this
  have hDB : ‖D B‖ ≤ 2 * K * ‖B‖ ^ 2 := by
    have h1 := (hDbd B hB).2
    have e : T (0, B) = C B := by simp [hT]
    rw [e] at h1
    have h2 : ‖C B‖ / (1 - θ) ≤ 2 * ‖C B‖ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (C B)]
    nlinarith [norm_nonneg B]
  refine ⟨hfix, ?_, hDB, ?_, fun D' hD' hD'eq ↦ hDuniq D' hD' hD'eq.symm⟩
  · rw [map_sub, hQh, ← hfix]
    abel
  · -- `‖D B - C B‖ ≤ 4 K² η ‖B‖³`
    have hhD : ‖h (D B)‖ ≤ η * (2 * K * ‖B‖ ^ 2) :=
      (h.le_opNorm _).trans (mul_le_mul hη hDB (norm_nonneg _) hη0)
    have hsmall : η * (2 * K * ‖B‖ ^ 2) ≤ ‖B‖ := by
      have : 2 * K * η * ‖B‖ ≤ 1 := by nlinarith [norm_nonneg B, mul_nonneg hK0 hη0]
      nlinarith [norm_nonneg B]
    have hx : ‖B - h (D B)‖ ≤ 2 * ‖B‖ := by
      calc ‖B - h (D B)‖ ≤ ‖B‖ + ‖h (D B)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖B‖ := by linarith
    have h1 := norm_sub_sub_fderiv_zero_le hρ hC hM (ρ := 2 * ‖B‖) (by linarith) hx
      (by linarith [norm_nonneg B] : ‖B‖ ≤ 2 * ‖B‖)
    rw [hC1, zero_apply, sub_zero, sub_sub_cancel_left, norm_neg] at h1
    rw [hfix]
    calc ‖C (B - h (D B)) - C B‖ ≤ K * (2 * ‖B‖) * ‖h (D B)‖ := h1
      _ ≤ K * (2 * ‖B‖) * (η * (2 * K * ‖B‖ ^ 2)) := by gcongr
      _ = 4 * K ^ 2 * η * ‖B‖ ^ 3 := by ring
