/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Contraction
public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder

/-!
# A fixed point equation with a quadratic nonlinearity

For a bounded linear map `K : Y →L[ℂ] X`, a vector `j : X` and a map `W : X → Y` analytic on the
ball of radius `a` with `‖W z‖ ≤ C ‖z‖²` there, the equation

  `ξ = j - K (W (ξ + p))`

has, for every `p` with `‖p‖ < β`, a unique solution `ξ(p)` with `‖ξ(p)‖ ≤ ε`, analytic in `p`,
provided `2 (ε + β) < a`, `‖j‖ + ‖K‖ C (ε + β)² ≤ ε` and `4 ‖K‖ C (ε + β) ≤ 1/2`
(`exists_analyticOnNhd_eq_sub_comp_add`). The Lipschitz constant `4 C (ε + β)` of `W` on the
ball of radius `ε + β` is the Cauchy estimate on the ball of twice the radius
(`norm_sub_le_of_ball_zero`); the solution is the analytic fixed point of
`exists_analyticOnNhd_fixedPoint`. All constants are independent of the spaces: on lattice
field spaces with (scaled) supremum norms they are independent of the volume and of the depth.

This is the form of the variational equation of T. Bałaban, CMP 102 (1985), 277, (111)
(`j = -𝔊 J`, `K = 𝔊`, `W = δV/δA′`, `p = H₁ B`), Proposition 6, and of (175), (180).

Intended home: `Mathlib/Analysis/Analytic/`.
-/

@[expose] public section

open Metric Set

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- **A fixed point equation with a quadratic nonlinearity**: see the module documentation. -/
theorem exists_analyticOnNhd_eq_sub_comp_add (K : Y →L[ℂ] X) (j : X) {W : X → Y}
    {a C ε β : ℝ} (hε : 0 ≤ ε) (hβ : 0 < β) (hC : 0 ≤ C) (hW : AnalyticOnNhd ℂ W (ball 0 a))
    (hWb : ∀ z ∈ ball (0 : X) a, ‖W z‖ ≤ C * ‖z‖ ^ 2) (ha : 2 * (ε + β) < a)
    (hmaps : ‖j‖ + ‖K‖ * C * (ε + β) ^ 2 ≤ ε) (hlip : 4 * ‖K‖ * C * (ε + β) ≤ 1 / 2) :
    ∃ ξ : X → X, AnalyticOnNhd ℂ ξ (ball 0 β) ∧
      ∀ p ∈ ball (0 : X) β, ‖ξ p‖ ≤ ε ∧ ξ p = j - K (W (ξ p + p)) ∧
        ∀ ξ' : X, ‖ξ'‖ ≤ ε → ξ' = j - K (W (ξ' + p)) → ξ' = ξ p := by
  set R := 2 * (ε + β) with hR
  have hR0 : 0 < R := by positivity
  have hRa : R ≤ a := ha.le
  have hK := norm_nonneg K
  have hsum : ∀ ξ ∈ closedBall (0 : X) ε, ∀ p ∈ ball (0 : X) β, ‖ξ + p‖ ≤ ε + β := by
    intro ξ hξ p hp
    have h1 := mem_closedBall_zero_iff.1 hξ
    have h2 := (mem_ball_zero_iff.1 hp).le
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  -- the bound of `W` on the ball of radius `R`
  have hWR : ∀ z ∈ ball (0 : X) R, ‖W z‖ ≤ C * R ^ 2 := fun z hz ↦ by
    have hz' := (mem_ball_zero_iff.1 hz).le
    refine (hWb z (ball_subset_ball hRa hz)).trans ?_
    gcongr
  have hlipW : ∀ x y : X, ‖x‖ ≤ ε + β → ‖y‖ ≤ ε + β →
      ‖W x - W y‖ ≤ 4 * C * (ε + β) * ‖x - y‖ := fun x y hx hy ↦ by
    have h := norm_sub_le_of_ball_zero hR0 (hW.mono (ball_subset_ball hRa)) hWR
      (x := x) (y := y) (by rw [hR]; linarith) (by rw [hR]; linarith)
    calc ‖W x - W y‖ ≤ 2 * (C * R ^ 2) / R * ‖x - y‖ := h
      _ = 4 * C * (ε + β) * ‖x - y‖ := by
          rw [hR]; field_simp; ring
  -- the analyticity, the invariance of the ball and the contraction
  have hTan : AnalyticOnNhd ℂ (fun q : X × X ↦ j - K (W (q.1 + q.2)))
      (closedBall (0 : X) ε ×ˢ ball (0 : X) β) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_prod.1 hq
    have hs : ‖q.1 + q.2‖ < a := by
      have := hsum q.1 hq1 q.2 hq2
      have : ε + β < a := by linarith
      linarith
    have hWq : AnalyticAt ℂ W (q.1 + q.2) := hW _ (mem_ball_zero_iff.2 hs)
    have hadd : AnalyticAt ℂ (fun q : X × X ↦ q.1 + q.2) q :=
      analyticAt_fst.add analyticAt_snd
    have h1 : AnalyticAt ℂ (fun q : X × X ↦ W (q.1 + q.2)) q :=
      hWq.comp (f := fun q : X × X ↦ q.1 + q.2) hadd
    have hKW : AnalyticAt ℂ (fun q : X × X ↦ K (W (q.1 + q.2))) q :=
      (K.analyticAt _).comp (f := fun q : X × X ↦ W (q.1 + q.2)) h1
    exact analyticAt_const.sub hKW
  have hTmaps : ∀ p ∈ ball (0 : X) β, ∀ ξ ∈ closedBall (0 : X) ε,
      j - K (W (ξ + p)) ∈ closedBall (0 : X) ε := by
    intro p hp ξ hξ
    rw [mem_closedBall_zero_iff]
    have hs := hsum ξ hξ p hp
    have hWb' : ‖W (ξ + p)‖ ≤ C * (ε + β) ^ 2 := by
      have hmem : ξ + p ∈ ball (0 : X) a := mem_ball_zero_iff.2 (by linarith)
      refine (hWb _ hmem).trans ?_
      gcongr
    calc ‖j - K (W (ξ + p))‖ ≤ ‖j‖ + ‖K (W (ξ + p))‖ := norm_sub_le _ _
      _ ≤ ‖j‖ + ‖K‖ * (C * (ε + β) ^ 2) := by
          gcongr
          exact K.le_opNorm_of_le hWb'
      _ = ‖j‖ + ‖K‖ * C * (ε + β) ^ 2 := by ring
      _ ≤ ε := hmaps
  have hTlip : ∀ p ∈ ball (0 : X) β, ∀ ξ ∈ closedBall (0 : X) ε, ∀ ξ' ∈ closedBall (0 : X) ε,
      ‖j - K (W (ξ + p)) - (j - K (W (ξ' + p)))‖ ≤ 1 / 2 * ‖ξ - ξ'‖ := by
    intro p hp ξ hξ ξ' hξ'
    have h1 := hsum ξ hξ p hp
    have h2 := hsum ξ' hξ' p hp
    have hW' := hlipW _ _ h1 h2
    have e : j - K (W (ξ + p)) - (j - K (W (ξ' + p))) = -K (W (ξ + p) - W (ξ' + p)) := by
      rw [map_sub]; abel
    rw [e, norm_neg]
    calc ‖K (W (ξ + p) - W (ξ' + p))‖ ≤ ‖K‖ * ‖W (ξ + p) - W (ξ' + p)‖ := K.le_opNorm _
      _ ≤ ‖K‖ * (4 * C * (ε + β) * ‖ξ + p - (ξ' + p)‖) := by gcongr
      _ = 4 * ‖K‖ * C * (ε + β) * ‖ξ - ξ'‖ := by rw [add_sub_add_right_eq_sub]; ring
      _ ≤ 1 / 2 * ‖ξ - ξ'‖ := by gcongr
  -- the fixed point
  obtain ⟨ξ, hξ, hξan, -⟩ := exists_analyticOnNhd_fixedPoint (T := fun q : X × X ↦
      j - K (W (q.1 + q.2))) isOpen_ball hε (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hTan hTmaps hTlip
  refine ⟨ξ, hξan, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hξ p hp
  exact ⟨mem_closedBall_zero_iff.1 h1, h2.symm, fun ξ' hξ' heq ↦
    h3 ξ' (mem_closedBall_zero_iff.2 hξ') heq.symm⟩
