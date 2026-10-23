/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder
public import GibbsMeasure.Mathlib.Analysis.Analytic.Contraction
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import GibbsMeasure.Mathlib.Analysis.Analytic.QuantitativeImplicit

/-!
# The linearising change of variables

A nonlinear constraint `Q B + C(B) = W` has a linear map `Q` with a right inverse `h` (`Q h = 1`;
Bałaban's `L Q̃ h = I` in CMP 109 §2, `Q′ H′ = 1` in CMP 99 (1985), 75, Sect. E) and a remainder
`C`. The substitution `B′ = B - h D(B)` makes it linear, `Q B′ + C(B′) = Q B`, where `D` solves
`D = C(B - h D)` (CMP 109 after (2.10); CMP 99, (1.113)–(1.117)). This file has one object, the
solution `D` of that fixed-point equation, and its estimates in three regimes.

**The contraction** (`exists_linearizingChange_of_lipschitz`, CMP 99 (1.118)–(1.125)). If `C` is
analytic, bounded by `r` and `κ`-Lipschitz on the ball of radius `ρ`, `‖h‖ ≤ η`, `κ η < 1` and
`β + η r ≤ ρ`, then for `‖B‖ < β` the solution with `‖D(B)‖ ≤ r` exists, is unique there and
analytic in `B`, with `‖D(B)‖ ≤ ‖C(B)‖ / (1 - κ η)` and `‖D(B) - C(B)‖ ≤ κ η ‖D(B)‖`.

**Bałaban's form** (`exists_linearizingChange_of_norm_le`, CMP 99 Sect. E). `C` bounded by `M` on
the ball of radius `ρ` with `8 M η ≤ ρ`: for `‖B‖ < ρ / 4`, `‖D(B)‖ ≤ M` (Lipschitz constant
`2 M / ρ` by the Cauchy estimate). With a perturbed linear part and the same `h`
(`exists_linearizingChange_of_norm_fderiv_sub_le`): `F(B - h D(B)) = Q B` when
`‖F′(0) - Q‖ ≤ δ`, `4 δ η ≤ 1`. The change is a bijection between neighbourhoods of `0`
(`sub_linearizingChange_bijOn`, the remark closing CMP 99 Sect. E).

**Second order** (`exists_linearizingChange`, CMP 109 §2). If `C 0 = 0`, `C′(0) = 0` and `‖C‖ ≤ M`
on the ball of radius `ρ`, let `K = 8 M / ρ²` and `b = min (ρ / 8) (1 / (4 K η + 1))`. On the
ball `‖B‖ < b`: `‖D(B)‖ ≤ 2 K ‖B‖²` and `‖D(B) - C(B)‖ ≤ 4 K² η ‖B‖³` (so `D̃^{(2)} = C̃^{(2)}`),
and `D(B)` is the only solution in the closed ball of radius `4 K b²`.

**Symmetries.** The solution is equivariant under isometric additive maps intertwining `h` and
`C` (a reality condition for the adjoint) and lies in every closed subspace preserved by `h` and
`C` (`fixedPoint_mem_of_mapsTo`, the iterates from `0`): clauses of
`exists_linearizingChange_of_lipschitz` and `exists_linearizingChange_of_norm_fderiv_sub_le`.

**The derivative** (`fderiv_linearizingChange`): `D′(B) = C′(B′) (1 - h D′(B))`, so
`(1 + C′(B′) h) D′(B) = C′(B′)`, `D′(B) = (1 + C′(B′) h)⁻¹ C′(B′)` when `‖C′(B′) h‖ < 1`
(`fderiv_linearizingChange_eq_inverse`), and bounds in auxiliary (weighted) norms
(`norm_map_fderiv_linearizingChange_le`; the lattice kernel decay is
`GibbsMeasure.Model.LatticeGauge.BackgroundField.LinearizingDecay`).

**The Jacobian** (`linearizingChange_jacobian`, `det_linearizingChange_jacobian`, CMP 109 (2.12)):
`(1 + h C′(B′)) (1 - h D′(B)) = 1`, and in finite dimension
`det (1 - h D′(B)) · det (1 + C′(B′) h) = 1`: the Jacobian term `Tr log (I - h δD̃/δB)` of (2.12) is
`-log det (I + C̃′(B′) h)`, a determinant on the coarse space.

**Invariant subspaces** (`exists_linearizingChange_of_proj`). If continuous projections `P`, `P′`
are such that `h` maps the range of `P′` into the range of `P` and `C` maps the range of `P` into
the range of `P′`, then for `B` in the range of `P` the solution `D(B)` is in the range of `P′`.

The constants depend only on `ρ`, `M`, `η` (and `δ`), not on the dimension: on a lattice in the
sup norm they are independent of the volume. The Lipschitz and second-order estimates are the
dimension-free Cauchy bounds `norm_sub_le_of_ball_zero` and `norm_sub_sub_fderiv_zero_le`.
-/

@[expose] public section

open Metric

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **The fixed point of a contraction lies in every closed set it preserves**: if `S` maps the
closed ball of radius `r` into itself and is a `θ`-contraction there, `θ < 1`, and `K` is closed,
contains `0` and is mapped into itself by `S` on the ball, then the fixed point of `S` in the ball
lies in `K` (the iterates from `0` stay in `K` and converge to it). -/
theorem fixedPoint_mem_of_mapsTo {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
    {S : Y → Y} {r θ : ℝ} (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmaps : ∀ ξ ∈ closedBall (0 : Y) r, S ξ ∈ closedBall (0 : Y) r)
    (hlip : ∀ ξ ∈ closedBall (0 : Y) r, ∀ ξ' ∈ closedBall (0 : Y) r,
      ‖S ξ - S ξ'‖ ≤ θ * ‖ξ - ξ'‖)
    {K : Set Y} (hK : IsClosed K) (h0 : (0 : Y) ∈ K)
    (hSK : ∀ ξ ∈ closedBall (0 : Y) r, ξ ∈ K → S ξ ∈ K)
    {ξ : Y} (hξ : ξ ∈ closedBall (0 : Y) r) (hfix : S ξ = ξ) : ξ ∈ K := by
  obtain ⟨ξ₀, hξ₀, hfix₀, huniq, hit⟩ := exists_unique_fixedPoint_closedBall hr hθ0 hθ1 hmaps hlip
  have e : ξ = ξ₀ := huniq ξ hξ hfix
  have hmem : ∀ n : ℕ, S^[n] 0 ∈ K := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hSK _ (hit n).1 ih
  have hlim : Filter.Tendsto (fun n : ℕ ↦ S^[n] 0) Filter.atTop (nhds ξ₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hit n).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const r
  rw [e]
  exact hK.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)

/-- **The linearising change of variables, the contraction** (T. Bałaban, CMP 99 (1985), 75,
(1.113)–(1.125)). Let `Q h = 1`, `‖h‖ ≤ η`, and let `C` be analytic on the ball of radius `ρ`,
bounded there by `r` and `κ`-Lipschitz, with `κ η < 1`. If `β + η r ≤ ρ`, then for `‖B‖ < β` the
equation `D = C(B - h D)` has a unique solution `D(B)` with `‖D(B)‖ ≤ r`; it is analytic in `B`,
the substitution `B′ = B - h D(B)` linearises the constraint, `Q B′ + C(B′) = Q B`, and
`‖D(B)‖ ≤ ‖C(B)‖ / (1 - κ η)`, `‖D(B) - C(B)‖ ≤ κ η ‖D(B)‖`. It is equivariant: for isometric
additive maps `σ_E`, `σ_Y` with `h σ_Y = σ_E h` and `C σ_E = σ_Y C` on the ball,
`D(σ_E B) = σ_Y D(B)` (a reality condition, for the adjoint). -/
theorem exists_linearizingChange_of_lipschitz (Q : E →L[ℂ] Y) (h : Y →L[ℂ] E)
    (hQh : ∀ w, Q (h w) = w) {C : E → Y} {ρ r κ η β : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hC : AnalyticOnNhd ℂ C (ball 0 ρ)) (hCr : ∀ z ∈ ball (0 : E) ρ, ‖C z‖ ≤ r)
    (hlip : ∀ x ∈ ball (0 : E) ρ, ∀ y ∈ ball (0 : E) ρ, ‖C x - C y‖ ≤ κ * ‖x - y‖)
    (hη : ‖h‖ ≤ η) (hκη : κ * η < 1) (hβ : β + η * r ≤ ρ) :
    ∃ D : E → Y, AnalyticOnNhd ℂ D (ball 0 β) ∧
      (∀ B ∈ ball (0 : E) β,
        D B = C (B - h (D B)) ∧ Q (B - h (D B)) + C (B - h (D B)) = Q B ∧ ‖D B‖ ≤ r ∧
        B - h (D B) ∈ ball (0 : E) ρ ∧
        ‖D B‖ ≤ ‖C B‖ / (1 - κ * η) ∧ ‖D B - C B‖ ≤ κ * η * ‖D B‖ ∧
        (∀ D' ∈ closedBall (0 : Y) r, D' = C (B - h D') → D' = D B)) ∧
      (∀ (σE : E →+ E) (σY : Y →+ Y), (∀ x, ‖σE x‖ = ‖x‖) → (∀ y, ‖σY y‖ = ‖y‖) →
        (∀ y, h (σY y) = σE (h y)) → (∀ z ∈ ball (0 : E) ρ, C (σE z) = σY (C z)) →
        ∀ B ∈ ball (0 : E) β, D (σE B) = σY (D B)) ∧
      ∀ (SE : Submodule ℂ E) (SY : Submodule ℂ Y), IsClosed (SY : Set Y) →
        (∀ y ∈ SY, h y ∈ SE) → (∀ z ∈ ball (0 : E) ρ, z ∈ SE → C z ∈ SY) →
        ∀ B ∈ ball (0 : E) β, B ∈ SE → D B ∈ SY := by
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  have hsub : ∀ B ∈ ball (0 : E) β, ∀ X ∈ closedBall (0 : Y) r, B - h X ∈ ball (0 : E) ρ := by
    intro B hB X hX
    rw [mem_ball_zero_iff] at hB ⊢
    rw [mem_closedBall_zero_iff] at hX
    have : ‖h X‖ ≤ η * r := (h.le_opNorm X).trans (mul_le_mul hη hX (norm_nonneg _) hη0)
    calc ‖B - h X‖ ≤ ‖B‖ + ‖h X‖ := norm_sub_le _ _
      _ < ρ := by linarith
  set T : Y × E → Y := fun p ↦ C (p.2 - h p.1) with hT
  have hTan : AnalyticOnNhd ℂ T (closedBall (0 : Y) r ×ˢ ball (0 : E) β) := by
    intro p hp
    have hlin : AnalyticAt ℂ (fun p : Y × E ↦ p.2 - h p.1) p :=
      ((ContinuousLinearMap.snd ℂ Y E) - h.comp (ContinuousLinearMap.fst ℂ Y E)).analyticAt p
    exact AnalyticAt.comp (g := C) (f := fun p : Y × E ↦ p.2 - h p.1)
      (hC _ (hsub p.2 hp.2 p.1 hp.1)) hlin
  have hmaps : ∀ B ∈ ball (0 : E) β, ∀ X ∈ closedBall (0 : Y) r,
      T (X, B) ∈ closedBall (0 : Y) r := fun B hB X hX ↦
    mem_closedBall_zero_iff.2 (hCr _ (hsub B hB X hX))
  have hlipT : ∀ B ∈ ball (0 : E) β, ∀ X ∈ closedBall (0 : Y) r, ∀ X' ∈ closedBall (0 : Y) r,
      ‖T (X, B) - T (X', B)‖ ≤ κ * η * ‖X - X'‖ := fun B hB X hX X' hX' ↦ by
    have h1 := hlip _ (hsub B hB X hX) _ (hsub B hB X' hX')
    have e : B - h X - (B - h X') = h (X' - X) := by rw [map_sub]; abel
    rw [e] at h1
    have h2 : ‖h (X' - X)‖ ≤ η * ‖X - X'‖ := by
      rw [← norm_neg, ← map_neg, neg_sub]
      exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
    calc ‖T (X, B) - T (X', B)‖ ≤ κ * ‖h (X' - X)‖ := h1
      _ ≤ κ * (η * ‖X - X'‖) := mul_le_mul_of_nonneg_left h2 hκ
      _ = κ * η * ‖X - X'‖ := by ring
  obtain ⟨D, hDfix, hDan, hDbd⟩ := exists_analyticOnNhd_fixedPoint (T := T) isOpen_ball hr
    (mul_nonneg hκ hη0) hκη hTan hmaps hlipT
  -- closed subspaces: the fixed point is the limit of iterates in the subspace
  have hS : ∀ (SE : Submodule ℂ E) (SY : Submodule ℂ Y), IsClosed (SY : Set Y) →
      (∀ y ∈ SY, h y ∈ SE) → (∀ z ∈ ball (0 : E) ρ, z ∈ SE → C z ∈ SY) →
      ∀ B ∈ ball (0 : E) β, B ∈ SE → D B ∈ SY := by
    intro SE SY hSY hhS hCS B hB hBS
    obtain ⟨hDr, hDeq, -⟩ := hDfix B hB
    exact fixedPoint_mem_of_mapsTo (S := fun X ↦ T (X, B)) hr (mul_nonneg hκ hη0) hκη
      (fun X hX ↦ hmaps B hB X hX) (fun X hX X' hX' ↦ hlipT B hB X hX X' hX') hSY SY.zero_mem
      (fun X hX hXS ↦ hCS _ (hsub B hB X hX) (SE.sub_mem hBS (hhS X hXS))) hDr hDeq
  refine ⟨D, hDan, fun B hB ↦ ?_, fun σE σY hσE hσY hσh hσC B hB ↦ ?_, hS⟩
  swap
  · -- equivariance, by uniqueness of the fixed point
    obtain ⟨hDr, hDeq, -⟩ := hDfix B hB
    have hB' : σE B ∈ ball (0 : E) β := by rwa [mem_ball_zero_iff, hσE, ← mem_ball_zero_iff]
    have hX : σY (D B) ∈ closedBall (0 : Y) r := by
      rwa [mem_closedBall_zero_iff, hσY, ← mem_closedBall_zero_iff]
    refine ((hDfix (σE B) hB').2.2 _ hX ?_).symm
    change C (σE B - h (σY (D B))) = σY (D B)
    have e : σE B - h (σY (D B)) = σE (B - h (D B)) := by rw [map_sub, hσh]
    rw [e, hσC _ (hsub B hB (D B) hDr)]
    exact congrArg σY hDeq
  obtain ⟨hDr, hDeq, hDuniq⟩ := hDfix B hB
  have hfix : D B = C (B - h (D B)) := hDeq.symm
  have hT0 : T (0, B) = C B := by simp [hT]
  refine ⟨hfix, ?_, mem_closedBall_zero_iff.1 hDr, hsub B hB (D B) hDr, ?_, ?_,
    fun D' hD' hD'eq ↦ hDuniq D' hD' hD'eq.symm⟩
  · rw [map_sub, hQh, ← hfix]
    abel
  · simpa [hT0] using (hDbd B hB).2
  · have h0 : (0 : Y) ∈ closedBall (0 : Y) r := mem_closedBall_self hr
    have := hlipT B hB (D B) hDr 0 h0
    have e : T (D B, B) = D B := hfix.symm
    rwa [hT0, sub_zero, e] at this

/-- **The linearising change of variables in Bałaban's form** (CMP 99 (1985), 75, Sect. E,
(1.117)–(1.121)): if `C` is analytic and bounded by `M` on the ball of radius `ρ`, `‖h‖ ≤ η`, and
`8 M η ≤ ρ`, then for `‖B‖ < ρ / 4` there is a unique `D(B)` with `‖D(B)‖ ≤ M` and
`D(B) = C(B - h D(B))`, analytic in `B`, and `Q (B - h D(B)) + C(B - h D(B)) = Q B`. The
Lipschitz constant `2 M / ρ` of `C` on the half ball is the Cauchy estimate. No condition on
`C(0)` or `C′(0)`: the remainder only has to be small against the radius. -/
theorem exists_linearizingChange_of_norm_le (Q : E →L[ℂ] Y) (h : Y →L[ℂ] E)
    (hQh : ∀ w, Q (h w) = w) {C : E → Y} {ρ M η : ℝ} (hρ : 0 < ρ)
    (hC : AnalyticOnNhd ℂ C (ball 0 ρ)) (hM : ∀ z ∈ ball (0 : E) ρ, ‖C z‖ ≤ M) (hη : ‖h‖ ≤ η)
    (hMη : 8 * M * η ≤ ρ) :
    ∃ D : E → Y, AnalyticOnNhd ℂ D (ball 0 (ρ / 4)) ∧
      ∀ B ∈ ball (0 : E) (ρ / 4),
        D B = C (B - h (D B)) ∧ Q (B - h (D B)) + C (B - h (D B)) = Q B ∧ ‖D B‖ ≤ M ∧
        ∀ D' ∈ closedBall (0 : Y) M, D' = C (B - h D') → D' = D B := by
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  have hlip : ∀ x ∈ ball (0 : E) (ρ / 2), ∀ y ∈ ball (0 : E) (ρ / 2),
      ‖C x - C y‖ ≤ 2 * M / ρ * ‖x - y‖ := fun x hx y hy ↦
    norm_sub_le_of_ball_zero hρ hC hM (mem_ball_zero_iff.1 hx).le (mem_ball_zero_iff.1 hy).le
  have hκη : 2 * M / ρ * η < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hρ]
    nlinarith
  have hβ : ρ / 4 + η * M ≤ ρ / 2 := by nlinarith
  obtain ⟨D, hDan, hD, -⟩ := exists_linearizingChange_of_lipschitz Q h hQh hM0 (by positivity)
    (hC.mono (ball_subset_ball (by linarith))) (fun z hz ↦ hM z (ball_subset_ball
      (by linarith) hz)) hlip hη hκη hβ
  exact ⟨D, hDan, fun B hB ↦ by
    obtain ⟨h₁, h₂, h₃, -, -, -, h₄⟩ := hD B hB
    exact ⟨h₁, h₂, h₃, h₄⟩⟩

/-- **The linearising change of variables** (CMP 109 §2 after (2.10)), with explicit constants:
see the module documentation. It is `exists_linearizingChange_of_lipschitz` on the ball of
radius `2 b`, where the remainder of second order is bounded by `4 K b²` and `2 K b`-Lipschitz. -/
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
  have h2b : 2 * b ≤ ρ / 4 := by linarith
  -- the remainder estimates on the ball of radius `2 b`
  have hrem : ∀ x y : E, ‖x‖ ≤ 2 * b → ‖y‖ ≤ 2 * b →
      ‖C x - C y‖ ≤ K * (2 * b) * ‖x - y‖ := fun x y hx hy ↦ by
    have := norm_sub_sub_fderiv_zero_le hρ hC hM h2b hx hy
    rwa [hC1, zero_apply, sub_zero] at this
  have hCb : ∀ z ∈ ball (0 : E) (2 * b), ‖C z‖ ≤ 4 * K * b ^ 2 := fun z hz ↦ by
    have hz' := (mem_ball_zero_iff.1 hz).le
    have h1 := hrem z 0 hz' (by rw [norm_zero]; positivity)
    rw [hC0, sub_zero, sub_zero] at h1
    calc ‖C z‖ ≤ K * (2 * b) * ‖z‖ := h1
      _ ≤ K * (2 * b) * (2 * b) := by gcongr
      _ = 4 * K * b ^ 2 := by ring
  have hκη : K * (2 * b) * η < 1 := by nlinarith
  have hβ : b + η * (4 * K * b ^ 2) ≤ 2 * b := by nlinarith
  obtain ⟨D, hDan, hD, -⟩ := exists_linearizingChange_of_lipschitz Q h hQh (r := 4 * K * b ^ 2)
    (by positivity) (by positivity) (hC.mono (ball_subset_ball (by linarith))) hCb
    (fun x hx y hy ↦ hrem x y (mem_ball_zero_iff.1 hx).le (mem_ball_zero_iff.1 hy).le) hη hκη hβ
  refine ⟨D, hDan, fun B hB ↦ ?_⟩
  obtain ⟨hfix, hlin, -, -, hDbd, -, huniq⟩ := hD B hB
  have hBb : ‖B‖ < b := mem_ball_zero_iff.1 hB
  have hCB : ‖C B‖ ≤ K * ‖B‖ * ‖B‖ := by
    have := norm_sub_sub_fderiv_zero_le hρ hC hM (ρ := ‖B‖) (by linarith) le_rfl
      (by simp : ‖(0 : E)‖ ≤ ‖B‖) (x := B)
    rwa [hC0, hC1, zero_apply, sub_zero, sub_zero, sub_zero] at this
  have hDB : ‖D B‖ ≤ 2 * K * ‖B‖ ^ 2 := by
    have hθ : K * (2 * b) * η ≤ 1 / 2 := by nlinarith
    have h2 : ‖C B‖ / (1 - K * (2 * b) * η) ≤ 2 * ‖C B‖ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (C B)]
    nlinarith [norm_nonneg B]
  refine ⟨hfix, hlin, hDB, ?_, fun D' hD' hD'eq ↦ huniq D' hD' hD'eq⟩
  -- `‖D B - C B‖ ≤ 4 K² η ‖B‖³`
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

/-- **The linearising change for a bounded constraint and a right inverse of its derivative**:
for `F` analytic and bounded by `M` on the ball of radius `ρ`, `F 0 = 0`, and a right inverse `h`
of `F′(0)` with `‖h‖ ≤ η`, `exists_linearizingChange` applies to `C = F - F′(0)` (bounded by
`3 M`, the Cauchy estimate giving `‖F′(0)‖ ≤ 2 M / ρ`): with `K = 24 M / ρ²`, for
`‖B‖ < min (ρ / 8) (1 / (4 K η + 1))`, `F(B - h D(B)) = F′(0) B` and `‖D(B)‖ ≤ 2 K ‖B‖²`. -/
theorem exists_linearizingChange_of_fderiv (h : Y →L[ℂ] E) {F : E → Y} {ρ M η : ℝ}
    (hρ : 0 < ρ) (hF : AnalyticOnNhd ℂ F (ball 0 ρ)) (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M)
    (hF0 : F 0 = 0) (hFh : ∀ w, fderiv ℂ F 0 (h w) = w) (hη : ‖h‖ ≤ η) :
    ∃ D : E → Y,
      AnalyticOnNhd ℂ D (ball 0 (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))) ∧
      ∀ B ∈ ball (0 : E) (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))),
        F (B - h (D B)) = fderiv ℂ F 0 B ∧ ‖D B‖ ≤ 2 * (24 * M / ρ ^ 2) * ‖B‖ ^ 2 := by
  set P := fderiv ℂ F 0 with hPdef
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hPn : ‖P‖ ≤ 2 * M / ρ :=
    norm_fderiv_le_of_ball_zero hρ hF.differentiableOn hM (by rw [norm_zero]; positivity)
  have hCan : AnalyticOnNhd ℂ (fun z ↦ F z - P z) (ball 0 ρ) := fun z hz ↦
    (hF z hz).sub (P.analyticAt z)
  have hCM : ∀ z ∈ ball (0 : E) ρ, ‖F z - P z‖ ≤ 3 * M := fun z hz ↦ by
    have h₁ : ‖P z‖ ≤ 2 * M := by
      calc ‖P z‖ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
        _ ≤ 2 * M / ρ * ρ := mul_le_mul hPn (mem_ball_zero_iff.1 hz).le (norm_nonneg _)
            (by positivity)
        _ = 2 * M := by field_simp
    calc ‖F z - P z‖ ≤ ‖F z‖ + ‖P z‖ := norm_sub_le _ _
      _ ≤ 3 * M := by linarith [hM z hz]
  have hC0 : (fun z ↦ F z - P z) 0 = 0 := by simp [hF0]
  have hC1 : fderiv ℂ (fun z ↦ F z - P z) 0 = 0 := by
    rw [fderiv_fun_sub (hF 0 (mem_ball_self hρ)).differentiableAt P.differentiableAt, P.fderiv,
      sub_self]
  obtain ⟨D, hDan, hD⟩ := exists_linearizingChange P h hFh hρ hCan hCM hC0 hC1 hη
  have e : 8 * (3 * M) / ρ ^ 2 = 24 * M / ρ ^ 2 := by ring
  rw [e] at hDan hD
  refine ⟨D, hDan, fun B hB ↦ ?_⟩
  obtain ⟨-, h₂, h₃, -⟩ := hD B hB
  exact ⟨by rw [← h₂]; abel, h₃⟩

/-- **The linearising change for a perturbed linear part, with the same right inverse**
(CMP 99 (1985), 75, Sect. E: there the nonlinear average of the gauge transformations has linear
part `Q′` only up to `O(α₃)`, and `H′` is kept). If `F` is analytic and bounded by `M` on the
ball of radius `ρ`, `F 0 = 0`, `‖F′(0) - Q‖ ≤ δ` with `4 δ η ≤ 1`, and `‖h‖ ≤ η`, then with
`K = 8 M / ρ²`, `s = min (ρ / 4) (1 / (4 K η + 1))`, for `‖B‖ < s / 2` there is `D(B)`, analytic,
with `F(B - h D(B)) = Q B`, `D(B) = (F - Q)(B - h D(B))`, `‖D(B)‖ ≤ 2 ‖F(B) - Q B‖` and
`‖B - h D(B)‖ < s`, unique in the closed ball of radius `(K s + δ) s`; for isometric additive
`σ_E`, `σ_Y` intertwining `h`, `F` (on the ball) and `Q`, `D(σ_E B) = σ_Y D(B)`. -/
theorem exists_linearizingChange_of_norm_fderiv_sub_le (Q : E →L[ℂ] Y) (h : Y →L[ℂ] E)
    (hQh : ∀ w, Q (h w) = w) {F : E → Y} {ρ M η δ : ℝ} (hρ : 0 < ρ)
    (hF : AnalyticOnNhd ℂ F (ball 0 ρ)) (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M) (hF0 : F 0 = 0)
    (hη : ‖h‖ ≤ η) (hδ : ‖fderiv ℂ F 0 - Q‖ ≤ δ) (hδη : 4 * δ * η ≤ 1) :
    ∃ D : E → Y, AnalyticOnNhd ℂ D
        (ball 0 (min (ρ / 4) (1 / (4 * (8 * M / ρ ^ 2) * η + 1)) / 2)) ∧
      (∀ B ∈ ball (0 : E) (min (ρ / 4) (1 / (4 * (8 * M / ρ ^ 2) * η + 1)) / 2),
        F (B - h (D B)) = Q B ∧ D B = F (B - h (D B)) - Q (B - h (D B)) ∧
        ‖D B‖ ≤ 2 * ‖F B - Q B‖ ∧
        B - h (D B) ∈ ball (0 : E) (min (ρ / 4) (1 / (4 * (8 * M / ρ ^ 2) * η + 1))) ∧
        (∀ D' ∈ closedBall (0 : Y) ((8 * M / ρ ^ 2 * min (ρ / 4)
            (1 / (4 * (8 * M / ρ ^ 2) * η + 1)) + δ) * min (ρ / 4)
            (1 / (4 * (8 * M / ρ ^ 2) * η + 1))),
          D' = F (B - h D') - Q (B - h D') → D' = D B)) ∧
      (∀ (σE : E →+ E) (σY : Y →+ Y), (∀ x, ‖σE x‖ = ‖x‖) → (∀ y, ‖σY y‖ = ‖y‖) →
        (∀ y, h (σY y) = σE (h y)) →
        (∀ z ∈ ball (0 : E) (min (ρ / 4) (1 / (4 * (8 * M / ρ ^ 2) * η + 1))),
          F (σE z) = σY (F z)) → (∀ z, Q (σE z) = σY (Q z)) →
        ∀ B ∈ ball (0 : E) (min (ρ / 4) (1 / (4 * (8 * M / ρ ^ 2) * η + 1)) / 2),
          D (σE B) = σY (D B)) ∧
      ∀ (SE : Submodule ℂ E) (SY : Submodule ℂ Y), IsClosed (SY : Set Y) →
        (∀ y ∈ SY, h y ∈ SE) →
        (∀ z ∈ ball (0 : E) (min (ρ / 4) (1 / (4 * (8 * M / ρ ^ 2) * η + 1))),
          z ∈ SE → F z ∈ SY) → (∀ z ∈ SE, Q z ∈ SY) →
        ∀ B ∈ ball (0 : E) (min (ρ / 4) (1 / (4 * (8 * M / ρ ^ 2) * η + 1)) / 2),
          B ∈ SE → D B ∈ SY := by
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  set K := 8 * M / ρ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set s := min (ρ / 4) (1 / (4 * K * η + 1)) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hsρ : s ≤ ρ / 4 := min_le_left _ _
  have hsη : 4 * K * η * s ≤ 1 := by
    have h1 : s ≤ 1 / (4 * K * η + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg (mul_nonneg hK0 hη0) hs0.le]
  set C : E → Y := fun z ↦ F z - Q z with hC
  have hCan : AnalyticOnNhd ℂ C (ball 0 s) := fun z hz ↦
    (hF z (ball_subset_ball (by linarith) hz)).sub (Q.analyticAt z)
  -- `C = (F - F′(0)) + (F′(0) - Q)`: Lipschitz with constant `K s + δ` on the ball of radius `s`
  have hlip : ∀ x ∈ ball (0 : E) s, ∀ y ∈ ball (0 : E) s,
      ‖C x - C y‖ ≤ (K * s + δ) * ‖x - y‖ := fun x hx y hy ↦ by
    have h1 := norm_sub_sub_fderiv_zero_le hρ hF hM hsρ (mem_ball_zero_iff.1 hx).le
      (mem_ball_zero_iff.1 hy).le
    have e : C x - C y = (F x - F y - fderiv ℂ F 0 (x - y)) + (fderiv ℂ F 0 - Q) (x - y) := by
      simp only [hC, sub_apply, map_sub]
      abel
    rw [e]
    calc ‖(F x - F y - fderiv ℂ F 0 (x - y)) + (fderiv ℂ F 0 - Q) (x - y)‖
        ≤ ‖F x - F y - fderiv ℂ F 0 (x - y)‖ + ‖(fderiv ℂ F 0 - Q) (x - y)‖ := norm_add_le _ _
      _ ≤ K * s * ‖x - y‖ + δ * ‖x - y‖ := add_le_add h1
          (((fderiv ℂ F 0 - Q).le_opNorm _).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _)))
      _ = (K * s + δ) * ‖x - y‖ := by ring
  have hCb : ∀ z ∈ ball (0 : E) s, ‖C z‖ ≤ (K * s + δ) * s := fun z hz ↦ by
    have h1 := hlip z hz 0 (mem_ball_self hs0)
    have hC0 : C 0 = 0 := by simp [hC, hF0]
    rw [hC0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le (by positivity))
  have hκη : (K * s + δ) * η < 1 := by nlinarith
  have hβ : s / 2 + η * ((K * s + δ) * s) ≤ s := by nlinarith
  obtain ⟨D, hDan, hD, hDσ, hDS⟩ := exists_linearizingChange_of_lipschitz Q h hQh
    (by positivity) (by positivity) hCan hCb hlip hη hκη hβ
  refine ⟨D, hDan, fun B hB ↦ ?_, fun σE σY hσE hσY hσh hσF hσQ ↦
    hDσ σE σY hσE hσY hσh fun z hz ↦ ?_, fun SE SY hSY hhS hFS hQS ↦
    hDS SE SY hSY hhS fun z hz hzS ↦ SY.sub_mem (hFS z hz hzS) (hQS z hzS)⟩
  swap
  · simp only [hC, hσF z hz, hσQ, map_sub]
  obtain ⟨hfix, hlin, -, hmem, hDbd, -, huniq⟩ := hD B hB
  refine ⟨?_, hfix, ?_, hmem, fun D' hD' hD'eq ↦ huniq D' hD' hD'eq⟩
  · have e := hlin
    simp only [hC] at e
    rw [← e]
    abel
  · have hθ : (K * s + δ) * η ≤ 1 / 2 := by nlinarith
    refine hDbd.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (C B)]

omit [CompleteSpace Y] in
/-- **The linearising change is a bijection near `0`** (CMP 99 (1985), 75, end of Sect. E: the
image of the ball contains a smaller ball, used for the uniqueness in Proposition 5). Let `D` be
analytic and bounded by `r` on the ball of radius `β`, and `‖h‖ ≤ η` with `4 η r ≤ β`. Then
`B ↦ B - h D(B)` is injective on the ball of radius `β / 2`, and every `B′` with
`‖B′‖ < β / 4` is `B - h D(B)` for some `‖B‖ < β / 2`. -/
theorem sub_linearizingChange_bijOn {D : E → Y} (h : Y →L[ℂ] E) {β r η : ℝ} (hβ : 0 < β)
    (hD : AnalyticOnNhd ℂ D (ball 0 β)) (hDr : ∀ z ∈ ball (0 : E) β, ‖D z‖ ≤ r)
    (hη : ‖h‖ ≤ η) (hηr : 4 * η * r ≤ β) [CompleteSpace E] :
    Set.InjOn (fun B ↦ B - h (D B)) (ball 0 (β / 2)) ∧
      ∀ B' ∈ ball (0 : E) (β / 4), ∃ B ∈ ball (0 : E) (β / 2), B - h (D B) = B' := by
  have hr0 : 0 ≤ r := nonneg_of_forall_mem_ball_zero hβ hDr
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  -- `h ∘ D` is `1/2`-Lipschitz on the half ball (Cauchy)
  have hlip : ∀ x ∈ closedBall (0 : E) (β / 2), ∀ y ∈ closedBall (0 : E) (β / 2),
      ‖h (D x) - h (D y)‖ ≤ 1 / 2 * ‖x - y‖ := fun x hx y hy ↦ by
    have h1 := norm_sub_le_of_ball_zero hβ hD hDr (mem_closedBall_zero_iff.1 hx)
      (mem_closedBall_zero_iff.1 hy)
    rw [← map_sub]
    calc ‖h (D x - D y)‖ ≤ η * ‖D x - D y‖ :=
          (h.le_opNorm _).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
      _ ≤ η * (2 * r / β * ‖x - y‖) := mul_le_mul_of_nonneg_left h1 hη0
      _ = (2 * η * r / β) * ‖x - y‖ := by ring
      _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right
          (by rw [div_le_iff₀ hβ]; linarith) (norm_nonneg _)
  refine ⟨fun x hx y hy hxy ↦ ?_, fun B' hB' ↦ ?_⟩
  · have hx' := mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hx).le
    have hy' := mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hy).le
    have e : x - y = h (D x) - h (D y) := sub_eq_sub_iff_sub_eq_sub.1 hxy
    have h1 := hlip x hx' y hy'
    rw [← e] at h1
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · -- the fixed point of `B ↦ B′ + h D(B)` on the closed ball of radius `β / 2 - ε`
    have hB'n : ‖B'‖ < β / 4 := mem_ball_zero_iff.1 hB'
    set ρ₁ := β / 4 + ‖B'‖ with hρ₁
    have hρ₁β : ρ₁ < β / 2 := by rw [hρ₁]; linarith
    have hmaps : Set.MapsTo (fun B ↦ B' + h (D B)) (closedBall (0 : E) ρ₁)
        (closedBall (0 : E) ρ₁) := fun B hB ↦ by
      rw [mem_closedBall_zero_iff] at hB ⊢
      have hBβ : B ∈ ball (0 : E) β := mem_ball_zero_iff.2 (by linarith)
      have : ‖h (D B)‖ ≤ η * r := (h.le_opNorm _).trans
        (mul_le_mul hη (hDr B hBβ) (norm_nonneg _) hη0)
      calc ‖B' + h (D B)‖ ≤ ‖B'‖ + ‖h (D B)‖ := norm_add_le _ _
        _ ≤ ρ₁ := by rw [hρ₁]; nlinarith
    have hcontr : ∀ x ∈ closedBall (0 : E) ρ₁, ∀ y ∈ closedBall (0 : E) ρ₁,
        ‖(B' + h (D x)) - (B' + h (D y))‖ ≤ 1 / 2 * ‖x - y‖ := fun x hx y hy ↦ by
      rw [add_sub_add_left_eq_sub]
      exact hlip x (closedBall_subset_closedBall hρ₁β.le hx) y
        (closedBall_subset_closedBall hρ₁β.le hy)
    obtain ⟨B, hB, hBfix, -, -⟩ := exists_unique_fixedPoint_closedBall
      (S := fun B ↦ B' + h (D B)) (r := ρ₁) (θ := 1 / 2) (by positivity) (by norm_num)
      (by norm_num) (fun ξ hξ ↦ hmaps hξ) hcontr
    have e : B' + h (D B) = B := hBfix
    exact ⟨B, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hB).trans_lt hρ₁β),
      (eq_sub_of_add_eq e).symm⟩

/-- **The linearising change on an invariant subspace.** Let `P` and `P′` be continuous
projections of `E` and `Y` (`‖P‖ ≤ p`, `‖P′‖ ≤ p′`) such that `h` maps the range of `P′` into the
range of `P` and `C` maps the range of `P` (in the ball) into the range of `P′`. Then
`exists_linearizingChange` for `P′ ∘ C ∘ P` (radius `ρ / (p + 1)`, bound `p′ M`) gives `D` with,
for `B` in the range of `P`: `D(B)` in the range of `P′`, `D(B) = C(B - h D(B))`, and the
substitution linearises the constraint. On matrix fields this keeps a traceless (`SU(n)`) field
traceless. -/
theorem exists_linearizingChange_of_proj (Q : E →L[ℂ] Y) (h : Y →L[ℂ] E) (hQh : ∀ w, Q (h w) = w)
    (P : E →L[ℂ] E) (P' : Y →L[ℂ] Y) (hP' : ∀ w, P' (P' w) = P' w)
    (hhP : ∀ w, P' w = w → P (h w) = h w) {C : E → Y} {ρ M η p p' : ℝ} (hρ : 0 < ρ)
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hC : AnalyticOnNhd ℂ C (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : E) ρ, ‖C z‖ ≤ M) (hC0 : C 0 = 0) (hC1 : fderiv ℂ C 0 = 0)
    (hCP : ∀ z ∈ ball (0 : E) ρ, P z = z → P' (C z) = C z) (hη : ‖h‖ ≤ η) (hPn : ‖P‖ ≤ p)
    (hP'n : ‖P'‖ ≤ p') :
    ∃ D : E → Y, AnalyticOnNhd ℂ D (ball 0 (min (ρ / (p + 1) / 8)
        (1 / (4 * (8 * (p' * M) / (ρ / (p + 1)) ^ 2) * η + 1)))) ∧
      ∀ B ∈ ball (0 : E) (min (ρ / (p + 1) / 8)
          (1 / (4 * (8 * (p' * M) / (ρ / (p + 1)) ^ 2) * η + 1))), P B = B →
        P' (D B) = D B ∧ D B = C (B - h (D B)) ∧ Q (B - h (D B)) + C (B - h (D B)) = Q B ∧
        ‖D B‖ ≤ 2 * (8 * (p' * M) / (ρ / (p + 1)) ^ 2) * ‖B‖ ^ 2 := by
  set ρ' := ρ / (p + 1) with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hPz : ∀ z ∈ ball (0 : E) ρ', P z ∈ ball (0 : E) ρ := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖P z‖ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
      _ ≤ p * ‖z‖ := mul_le_mul_of_nonneg_right hPn (norm_nonneg _)
      _ ≤ (p + 1) * ‖z‖ := by nlinarith [norm_nonneg z]
      _ < (p + 1) * ρ' := by gcongr
      _ = ρ := by rw [hρ']; field_simp
  set C' : E → Y := fun z ↦ P' (C (P z)) with hC'
  have hC'an : AnalyticOnNhd ℂ C' (ball 0 ρ') := fun z hz ↦
    (P'.analyticAt _).comp ((hC _ (hPz z hz)).comp (P.analyticAt z))
  have hC'M : ∀ z ∈ ball (0 : E) ρ', ‖C' z‖ ≤ p' * M := fun z hz ↦
    (P'.le_opNorm _).trans (mul_le_mul hP'n (hM _ (hPz z hz)) (norm_nonneg _) hp')
  have hC'0 : C' 0 = 0 := by simp [hC', hC0]
  have hC'1 : fderiv ℂ C' 0 = 0 := by
    have hd : HasFDerivAt C (fderiv ℂ C (P 0)) (P 0) :=
      (hC _ (hPz 0 (mem_ball_self hρ'0))).differentiableAt.hasFDerivAt
    have : fderiv ℂ C' 0 = P' ∘L (fderiv ℂ C (P 0) ∘L P) :=
      (P'.hasFDerivAt.comp 0 (hd.comp 0 P.hasFDerivAt)).fderiv
    rw [this, map_zero, hC1]
    ext
    simp
  obtain ⟨D, hDan, hD⟩ := exists_linearizingChange Q h hQh hρ'0 hC'an hC'M hC'0 hC'1 hη
  refine ⟨D, hDan, fun B hB hPB ↦ ?_⟩
  obtain ⟨h₁, -, h₃, -, -⟩ := hD B hB
  have hPD : P' (D B) = D B := by rw [h₁]; exact hP' _
  have hPx : P (B - h (D B)) = B - h (D B) := by rw [map_sub, hPB, hhP _ hPD]
  -- `B - h D(B)` stays in the ball of `C`
  set K := 8 * (p' * M) / ρ' ^ 2
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hC'M 0 (mem_ball_self hρ'0))
    positivity
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  have hBb : ‖B‖ < min (ρ' / 8) (1 / (4 * K * η + 1)) := mem_ball_zero_iff.1 hB
  have hBρ : ‖B‖ < ρ' / 8 := hBb.trans_le (min_le_left _ _)
  have hBη : 4 * K * η * ‖B‖ ≤ 1 := by
    have h1 : ‖B‖ ≤ 1 / (4 * K * η + 1) := hBb.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg B, mul_nonneg hK0 hη0]
  have hhD : ‖h (D B)‖ ≤ ‖B‖ := by
    calc ‖h (D B)‖ ≤ η * (2 * K * ‖B‖ ^ 2) :=
          (h.le_opNorm _).trans (mul_le_mul hη h₃ (norm_nonneg _) hη0)
      _ ≤ ‖B‖ := by nlinarith [norm_nonneg B]
  have hxρ : B - h (D B) ∈ ball (0 : E) ρ := by
    rw [mem_ball_zero_iff]
    calc ‖B - h (D B)‖ ≤ ‖B‖ + ‖h (D B)‖ := norm_sub_le _ _
      _ < ρ' := by linarith
      _ ≤ ρ := by
        rw [hρ', div_le_iff₀ (by positivity)]
        nlinarith
  have hfix : D B = C (B - h (D B)) := by
    have e : D B = P' (C (P (B - h (D B)))) := h₁
    rwa [hPx, hCP _ hxρ hPx] at e
  refine ⟨hPD, hfix, ?_, h₃⟩
  rw [map_sub, hQh, ← hfix]
  abel

/-! ### The derivative and the Jacobian, over any field -/

section Derivative

variable {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **The derivative of the linearising change** (chain rule on `D = C(B - h D)`): where the
fixed-point identity holds on an open set, `D′(B) = C′(B′) (1 - h D′(B))`, `B′ = B - h D(B)`. -/
theorem fderiv_linearizingChange (h : Y →L[𝕜] E) {C D : E → Y} {s : Set E} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ B ∈ s, D B = C (B - h (D B))) {B : E} (hB : B ∈ s)
    (hC : DifferentiableAt 𝕜 C (B - h (D B))) :
    fderiv 𝕜 D B = fderiv 𝕜 C (B - h (D B)) ∘L (1 - h ∘L fderiv 𝕜 D B) := by
  have hDB : DifferentiableAt 𝕜 D B := (hD B hB).differentiableAt (hs.mem_nhds hB)
  have hgd : HasFDerivAt (fun B ↦ B - h (D B)) (1 - h ∘L fderiv 𝕜 D B) B :=
    (hasFDerivAt_id B).sub (h.hasFDerivAt.comp B hDB.hasFDerivAt)
  have heq : D =ᶠ[nhds B] C ∘ fun B ↦ B - h (D B) := by
    filter_upwards [hs.mem_nhds hB] with B' hB'
    exact hfix B' hB'
  have := (hC.hasFDerivAt.comp B hgd).fderiv
  rwa [← heq.fderiv_eq] at this

/-- **The linearised fixed-point equation**: `(1 + C′(B′) h) D′(B) = C′(B′)`. -/
theorem one_add_comp_comp_fderiv_linearizingChange (h : Y →L[𝕜] E) {C D : E → Y} {s : Set E}
    (hs : IsOpen s) (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ B ∈ s, D B = C (B - h (D B)))
    {B : E} (hB : B ∈ s) (hC : DifferentiableAt 𝕜 C (B - h (D B))) :
    (1 + fderiv 𝕜 C (B - h (D B)) ∘L h) ∘L fderiv 𝕜 D B = fderiv 𝕜 C (B - h (D B)) := by
  have e := fderiv_linearizingChange h hs hD hfix hB hC
  ext1 v
  have hv : fderiv 𝕜 D B v = fderiv 𝕜 C (B - h (D B)) v -
      fderiv 𝕜 C (B - h (D B)) (h (fderiv 𝕜 D B v)) := by
    have := congrArg (fun T : E →L[𝕜] Y ↦ T v) e
    simpa using this
  simp only [ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self]
  exact (eq_sub_iff_add_eq.1 hv)

/-- **The derivative as a Neumann series**: if `‖C′(B′) h‖ < 1`, then
`D′(B) = (1 + C′(B′) h)⁻¹ C′(B′)`. -/
theorem fderiv_linearizingChange_eq_inverse [CompleteSpace Y] (h : Y →L[𝕜] E) {C D : E → Y}
    {s : Set E} (hs : IsOpen s) (hD : DifferentiableOn 𝕜 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) {B : E} (hB : B ∈ s)
    (hC : DifferentiableAt 𝕜 C (B - h (D B))) (hlt : ‖fderiv 𝕜 C (B - h (D B)) ∘L h‖ < 1) :
    fderiv 𝕜 D B = ↑(Units.oneSub (-(fderiv 𝕜 C (B - h (D B)) ∘L h))
      (by rwa [norm_neg]))⁻¹ ∘L fderiv 𝕜 C (B - h (D B)) := by
  set u := Units.oneSub (-(fderiv 𝕜 C (B - h (D B)) ∘L h)) (by rwa [norm_neg])
  have hu : (u : Y →L[𝕜] Y) = 1 + fderiv 𝕜 C (B - h (D B)) ∘L h := by
    rw [Units.val_oneSub, sub_neg_eq_add]
  have e := one_add_comp_comp_fderiv_linearizingChange h hs hD hfix hB hC
  rw [← hu] at e
  rw [← e, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, Units.inv_mul,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- **The derivative of the linearising change in auxiliary norms**: if additive maps `Φ`, `Ψ`
satisfy `‖Φ (C′(B′) z)‖ ≤ a ‖Ψ z‖`, `‖Ψ (h w)‖ ≤ t ‖Φ w‖` and `a t ≤ 1 / 2`, then
`‖Φ (D′(B) X)‖ ≤ 2 a ‖Ψ X‖` (`norm_sub_le_of_eq_inv_sub` on `D′(B) X = C′(B′) (X - h D′(B) X)`). -/
theorem norm_map_fderiv_linearizingChange_le {E' Y' : Type*} [SeminormedAddCommGroup E']
    [SeminormedAddCommGroup Y'] (h : Y →L[𝕜] E) {C D : E → Y} {s : Set E} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ B ∈ s, D B = C (B - h (D B))) {B : E} (hB : B ∈ s)
    (hC : DifferentiableAt 𝕜 C (B - h (D B))) (Φ : Y →+ Y') (Ψ : E →+ E') {a t : ℝ}
    (ha : 0 ≤ a) (hCΦ : ∀ z, ‖Φ (fderiv 𝕜 C (B - h (D B)) z)‖ ≤ a * ‖Ψ z‖)
    (hhΨ : ∀ w, ‖Ψ (h w)‖ ≤ t * ‖Φ w‖) (hat : a * t ≤ 1 / 2) (X : E) :
    ‖Φ (fderiv 𝕜 D B X)‖ ≤ 2 * a * ‖Ψ X‖ := by
  have e := fderiv_linearizingChange h hs hD hfix hB hC
  have h₁ : fderiv 𝕜 D B X =
      (fderiv 𝕜 C (B - h (D B))).toLinearMap.toAddMonoidHom (X - h (fderiv 𝕜 D B X)) := by
    have := congrArg (fun T : E →L[𝕜] Y ↦ T X) e
    simpa using this
  have h₂ : (0 : Y) =
      (fderiv 𝕜 C (B - h (D B))).toLinearMap.toAddMonoidHom ((0 : E) - h (0 : Y)) := by
    simp
  have key := norm_sub_le_of_eq_inv_sub (N := h) (Φ := Φ) (Ψ := Ψ) h₁ h₂ ha hCΦ
    (by simpa using hhΨ (fderiv 𝕜 D B X)) hat
  simpa using key

/-- **The Jacobian of the linearising change** (CMP 109 (2.12), the term
`Tr log (I - h δD̃/δB)`): where `D = C(B - h D)` holds on an open set, the derivative of
`B ↦ B - h D(B)` is inverted by `1 + h C′(B′)`, `B′ = B - h D(B)`:
`(1 + h C′(B′)) (1 - h D′(B)) = 1` (from `D′ = C′(B′) (1 - h D′)`). -/
theorem linearizingChange_jacobian (h : Y →L[𝕜] E) {C D : E → Y} {s : Set E} (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ B ∈ s, D B = C (B - h (D B))) {B : E} (hB : B ∈ s)
    (hC : DifferentiableAt 𝕜 C (B - h (D B))) :
    (1 + h ∘L fderiv 𝕜 C (B - h (D B))) ∘L (1 - h ∘L fderiv 𝕜 D B) = 1 := by
  have hD' := fderiv_linearizingChange h hs hD hfix hB hC
  ext1 v
  have hv : h (fderiv 𝕜 D B v) = h (fderiv 𝕜 C (B - h (D B)) (v - h (fderiv 𝕜 D B v))) := by
    have := congrArg (fun T : E →L[𝕜] Y ↦ h (T v)) hD'
    simpa using this
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, one_apply_eq_self, map_sub]
  rw [map_sub, map_sub, eq_sub_iff_add_eq] at hv
  rw [hv]
  abel

/-- **The Jacobian determinant of the linearising change** (CMP 109 (2.12)): in finite dimension,
`det (1 - h D′(B)) · det (1 + C′(B′) h) = 1`, the second determinant on the coarse space (the
Weinstein–Aronszajn identity `det (1 + h C′) = det (1 + C′ h)`). So
`Tr log (I - h δD̃/δB) = -log det (I + C̃′(B′) h)`, a determinant of a perturbation of `1` on the
coarse lattice. -/
theorem det_linearizingChange_jacobian [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 Y]
    (h : Y →L[𝕜] E) {C D : E → Y} {s : Set E} (hs : IsOpen s) (hD : DifferentiableOn 𝕜 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) {B : E} (hB : B ∈ s)
    (hC : DifferentiableAt 𝕜 C (B - h (D B))) :
    LinearMap.det ((1 - h ∘L fderiv 𝕜 D B : E →L[𝕜] E) : E →ₗ[𝕜] E) *
      LinearMap.det ((1 + fderiv 𝕜 C (B - h (D B)) ∘L h : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) = 1 := by
  set C' := fderiv 𝕜 C (B - h (D B))
  have hJ := linearizingChange_jacobian h hs hD hfix hB hC
  -- Weinstein–Aronszajn in bases
  have hWA : LinearMap.det ((1 + h ∘L C' : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      LinearMap.det ((1 + C' ∘L h : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) := by
    set bE := Module.finBasis 𝕜 E
    set bY := Module.finBasis 𝕜 Y
    rw [← LinearMap.det_toMatrix bE, ← LinearMap.det_toMatrix bY]
    have e₁ : LinearMap.toMatrix bE bE ((1 + h ∘L C' : E →L[𝕜] E) : E →ₗ[𝕜] E) =
        1 + LinearMap.toMatrix bY bE (h : Y →ₗ[𝕜] E) *
          LinearMap.toMatrix bE bY (C' : E →ₗ[𝕜] Y) := by
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id bE, ← map_add]
      rfl
    have e₂ : LinearMap.toMatrix bY bY ((1 + C' ∘L h : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) =
        1 + LinearMap.toMatrix bE bY (C' : E →ₗ[𝕜] Y) *
          LinearMap.toMatrix bY bE (h : Y →ₗ[𝕜] E) := by
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id bY, ← map_add]
      rfl
    rw [e₁, e₂, Matrix.det_one_add_mul_comm]
  have h1 : LinearMap.det (((1 + h ∘L C') ∘L (1 - h ∘L fderiv 𝕜 D B) : E →L[𝕜] E) :
      E →ₗ[𝕜] E) = 1 := by
    rw [hJ, ContinuousLinearMap.toLinearMap_one, map_one]
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h1
  rw [← hWA, mul_comm]
  exact h1

end Derivative
