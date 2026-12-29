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

omit [CompleteSpace X] in
/-- **The norm of the fixed point map**: if
`‖W z‖ ≤ C ‖z‖²` on the ball of radius `a` and `‖ξ + p‖ < a`, then
`‖j - K (W (ξ + p))‖ ≤ ‖j‖ + ‖K‖ C ‖ξ + p‖²`. -/
theorem norm_sub_comp_add_le (K : Y →L[ℂ] X) (j : X) {W : X → Y} {a C : ℝ}
    (hWb : ∀ z ∈ ball (0 : X) a, ‖W z‖ ≤ C * ‖z‖ ^ 2) {ξ p : X} (h : ‖ξ + p‖ < a) :
    ‖j - K (W (ξ + p))‖ ≤ ‖j‖ + ‖K‖ * C * ‖ξ + p‖ ^ 2 := by
  have hW := hWb _ (mem_ball_zero_iff.2 h)
  calc ‖j - K (W (ξ + p))‖ ≤ ‖j‖ + ‖K (W (ξ + p))‖ := norm_sub_le _ _
    _ ≤ ‖j‖ + ‖K‖ * (C * ‖ξ + p‖ ^ 2) :=
        add_le_add le_rfl ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg K)))
    _ = ‖j‖ + ‖K‖ * C * ‖ξ + p‖ ^ 2 := by ring

omit [CompleteSpace X] in
/-- **The fixed point map preserves a closed ball**: if `‖W z‖ ≤ C ‖z‖²` on the ball of radius
`a`, `0 ≤ C`, `r + b < a` and
`‖j‖ + ‖K‖ C (r + b)² ≤ r`, then for `‖p‖ ≤ b` the map `ξ ↦ j - K (W (ξ + p))` maps the closed
ball of radius `r` into itself. -/
theorem mapsTo_closedBall_sub_comp_add (K : Y →L[ℂ] X) (j : X) {W : X → Y} {a C r b : ℝ}
    (hC : 0 ≤ C) (hWb : ∀ z ∈ ball (0 : X) a, ‖W z‖ ≤ C * ‖z‖ ^ 2) (hrb : r + b < a)
    (hmaps : ‖j‖ + ‖K‖ * C * (r + b) ^ 2 ≤ r) {p : X} (hp : ‖p‖ ≤ b) :
    MapsTo (fun ξ ↦ j - K (W (ξ + p))) (closedBall 0 r) (closedBall 0 r) := by
  intro ξ hξ
  have hs : ‖ξ + p‖ ≤ r + b :=
    (norm_add_le _ _).trans (add_le_add (mem_closedBall_zero_iff.1 hξ) hp)
  rw [mem_closedBall_zero_iff]
  refine (norm_sub_comp_add_le K j hWb (hs.trans_lt hrb)).trans (le_trans ?_ hmaps)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2)
    (mul_nonneg (norm_nonneg K) hC))

omit [CompleteSpace X] in
/-- **The fixed point map is Lipschitz on a ball, by Cauchy's estimate**: if `W` is analytic with
`‖W z‖ ≤ C ‖z‖²` on the ball of radius `a`,
`0 < r + b`, `2 (r + b) < a`, `‖ξ‖, ‖ξ′‖ ≤ r` and `‖p‖ ≤ b`, then
`‖K (W (ξ + p)) - K (W (ξ′ + p))‖ ≤ 4 ‖K‖ C (r + b) ‖ξ - ξ′‖`. -/
theorem norm_comp_add_sub_comp_add_le (K : Y →L[ℂ] X) {W : X → Y} {a C r b : ℝ} (hC : 0 ≤ C)
    (hW : AnalyticOnNhd ℂ W (ball 0 a)) (hWb : ∀ z ∈ ball (0 : X) a, ‖W z‖ ≤ C * ‖z‖ ^ 2)
    (hrb0 : 0 < r + b) (hrb : 2 * (r + b) < a) {ξ ξ' p : X} (hξ : ‖ξ‖ ≤ r) (hξ' : ‖ξ'‖ ≤ r)
    (hp : ‖p‖ ≤ b) :
    ‖K (W (ξ + p)) - K (W (ξ' + p))‖ ≤ 4 * ‖K‖ * C * (r + b) * ‖ξ - ξ'‖ := by
  have hR0 : 0 < 2 * (r + b) := by linarith
  have hne : r + b ≠ 0 := hrb0.ne'
  have hWR : ∀ z ∈ ball (0 : X) (2 * (r + b)), ‖W z‖ ≤ C * (2 * (r + b)) ^ 2 := fun z hz ↦
    (hWb z (ball_subset_ball hrb.le hz)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le 2) hC)
  have h1 : ‖ξ + p‖ ≤ 2 * (r + b) / 2 := by
    have := (norm_add_le ξ p).trans (add_le_add hξ hp)
    linarith
  have h2 : ‖ξ' + p‖ ≤ 2 * (r + b) / 2 := by
    have := (norm_add_le ξ' p).trans (add_le_add hξ' hp)
    linarith
  have hL := norm_sub_le_of_ball_zero hR0 (hW.mono (ball_subset_ball hrb.le)) hWR h1 h2
  have e : 2 * (C * (2 * (r + b)) ^ 2) / (2 * (r + b)) = 4 * C * (r + b) := by
    field_simp
    ring
  rw [e, add_sub_add_right_eq_sub] at hL
  calc ‖K (W (ξ + p)) - K (W (ξ' + p))‖ = ‖K (W (ξ + p) - W (ξ' + p))‖ := by rw [map_sub]
    _ ≤ ‖K‖ * ‖W (ξ + p) - W (ξ' + p)‖ := K.le_opNorm _
    _ ≤ ‖K‖ * (4 * C * (r + b) * ‖ξ - ξ'‖) := mul_le_mul_of_nonneg_left hL (norm_nonneg K)
    _ = 4 * ‖K‖ * C * (r + b) * ‖ξ - ξ'‖ := by ring

/-- **The fixed point equation with the constants chosen first**: let `‖K‖ ≤ B₀`, `W` analytic
with `‖W z‖ ≤ C ‖z‖²` on the ball of radius `a`, `‖j‖ ≤ j₀`, `0 < j₀`, `0 < b₀ ≤ κ j₀` and
`2 j₀ ≤ ε₄ ≤ a₄`, where
`a₄ = min (a / (4 (1 + κ))) (1 / (8 B₀ C ((1 + κ)² + (1 + κ) + κ²) + 1))` depends only on
`B₀, C, a, κ`. Then for `‖p‖ < b₀` the equation `ξ = j - K (W (ξ + p))` has exactly one solution
`ξ(p)` with `‖ξ(p)‖ < ε₄`; it has `‖ξ(p)‖ < 3 j₀` and is analytic in `p`. -/
theorem exists_analyticOnNhd_eq_sub_comp_add_of_small (K : Y →L[ℂ] X) {B₀ : ℝ} (hK : ‖K‖ ≤ B₀)
    {W : X → Y} {a C : ℝ} (hW : AnalyticOnNhd ℂ W (ball 0 a))
    (hWb : ∀ z ∈ ball (0 : X) a, ‖W z‖ ≤ C * ‖z‖ ^ 2) (j : X) {ε₄ j₀ b₀ κ : ℝ} (hB₀ : 0 ≤ B₀)
    (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hj₀ : 0 < j₀) (hj : ‖j‖ ≤ j₀) (h2 : 2 * j₀ ≤ ε₄)
    (hε₄ : ε₄ ≤ min (a / (4 * (1 + κ))) (1 / (8 * B₀ * C * ((1 + κ) ^ 2 + (1 + κ) + κ ^ 2) + 1)))
    (hb₀ : 0 < b₀) (hbκ : b₀ ≤ κ * j₀) :
    ∃ ξ : X → X, AnalyticOnNhd ℂ ξ (ball 0 b₀) ∧ ∀ p ∈ ball (0 : X) b₀,
      ‖ξ p‖ < ε₄ ∧ ‖ξ p‖ < 3 * j₀ ∧ ξ p = j - K (W (ξ p + p)) ∧
      ∀ ξ' : X, ‖ξ'‖ < ε₄ → ξ' = j - K (W (ξ' + p)) → ξ' = ξ p := by
  have hm : 1 ≤ 1 + κ := by linarith
  have hD : 0 ≤ 8 * B₀ * C * ((1 + κ) ^ 2 + (1 + κ) + κ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB₀) hC)
      (add_nonneg (add_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _))
  have hε0 : 0 < ε₄ := by linarith
  have hεa : ε₄ * (4 * (1 + κ)) ≤ a :=
    (le_div_iff₀ (by linarith)).1 (hε₄.trans (min_le_left _ _))
  have hεs : ε₄ * (8 * B₀ * C * ((1 + κ) ^ 2 + (1 + κ) + κ ^ 2) + 1) ≤ 1 :=
    (le_div_iff₀ (by linarith)).1 (hε₄.trans (min_le_right _ _))
  -- `q = B₀ C ε₄` and its products with the constants
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = B₀ * C * ε₄ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ mul_nonneg (mul_nonneg hB₀ hC) hε0.le
  have t1 : 0 ≤ (1 + κ) ^ 2 * q := mul_nonneg (sq_nonneg _) hq0
  have t2 : 0 ≤ (1 + κ) * q := mul_nonneg (by linarith) hq0
  have t3 : 0 ≤ κ ^ 2 * q := mul_nonneg (sq_nonneg _) hq0
  have e0 : ε₄ * (8 * B₀ * C * ((1 + κ) ^ 2 + (1 + κ) + κ ^ 2) + 1) =
      8 * ((1 + κ) ^ 2 * q) + 8 * ((1 + κ) * q) + 8 * (κ ^ 2 * q) + ε₄ := by
    rw [hq]
    ring
  have hq2 : (1 + κ) ^ 2 * q ≤ 1 / 8 := by linarith
  have hq1 : (1 + κ) * q ≤ 1 / 8 := by linarith
  have hqk : κ ^ 2 * q ≤ 1 / 8 := by linarith
  have hqq : q ≤ 1 / 8 := (le_mul_of_one_le_left hq0 (one_le_pow₀ hm)).trans hq2
  -- the radii
  have hjε : j₀ ≤ ε₄ := by linarith
  have hb0 : b₀ ≤ κ * ε₄ := hbκ.trans (mul_le_mul_of_nonneg_left hjε hκ)
  have hR : ε₄ + b₀ ≤ (1 + κ) * ε₄ := by linarith
  have hRa : 2 * (ε₄ + b₀) < a := by linarith
  have hKC : ‖K‖ * C ≤ B₀ * C := mul_le_mul_of_nonneg_right hK hC
  have hBC : 0 ≤ B₀ * C := mul_nonneg hB₀ hC
  have hsq : B₀ * C * (ε₄ + b₀) ^ 2 ≤ ε₄ / 8 := by
    have h1 : (ε₄ + b₀) ^ 2 ≤ ((1 + κ) * ε₄) ^ 2 := pow_le_pow_left₀ (by linarith) hR 2
    have h2 : B₀ * C * ((1 + κ) * ε₄) ^ 2 = (1 + κ) ^ 2 * q * ε₄ := by
      rw [hq]
      ring
    calc B₀ * C * (ε₄ + b₀) ^ 2 ≤ B₀ * C * ((1 + κ) * ε₄) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hBC
      _ = (1 + κ) ^ 2 * q * ε₄ := h2
      _ ≤ 1 / 8 * ε₄ := mul_le_mul_of_nonneg_right hq2 hε0.le
      _ = ε₄ / 8 := by ring
  have hmaps : ‖j‖ + ‖K‖ * C * (ε₄ + b₀) ^ 2 ≤ ε₄ := by
    have := mul_le_mul_of_nonneg_right hKC (sq_nonneg (ε₄ + b₀))
    linarith
  have hlip : 4 * ‖K‖ * C * (ε₄ + b₀) ≤ 1 / 2 := by
    have h1 : ‖K‖ * C * (ε₄ + b₀) ≤ B₀ * C * ((1 + κ) * ε₄) :=
      mul_le_mul hKC hR (by linarith) hBC
    have h2 : B₀ * C * ((1 + κ) * ε₄) = (1 + κ) * q := by
      rw [hq]
      ring
    linarith
  obtain ⟨ξ, hξan, hξ⟩ := exists_analyticOnNhd_eq_sub_comp_add K j hε0.le hb₀ hC hW hWb hRa
    hmaps hlip
  refine ⟨ξ, hξan, fun p hp ↦ ?_⟩
  obtain ⟨hξb, hξeq, hξu⟩ := hξ p hp
  have hp' : ‖p‖ < b₀ := mem_ball_zero_iff.1 hp
  have hs : ‖ξ p + p‖ ≤ ‖ξ p‖ + b₀ := (norm_add_le _ _).trans (by linarith)
  have hs0 : 0 ≤ ‖ξ p + p‖ := norm_nonneg _
  have hx : ‖ξ p‖ ≤ j₀ + B₀ * C * ‖ξ p + p‖ ^ 2 := by
    calc ‖ξ p‖ = ‖j - K (W (ξ p + p))‖ := congrArg norm hξeq
      _ ≤ ‖j‖ + ‖K‖ * C * ‖ξ p + p‖ ^ 2 := norm_sub_comp_add_le K j hWb (by linarith)
      _ ≤ j₀ + B₀ * C * ‖ξ p + p‖ ^ 2 :=
          add_le_add hj (mul_le_mul_of_nonneg_right hKC (sq_nonneg _))
  refine ⟨?_, ?_, hξeq, fun ξ' hξ' heq ↦ hξu ξ' hξ'.le heq⟩
  · have h1 : ‖ξ p + p‖ ^ 2 ≤ (ε₄ + b₀) ^ 2 := pow_le_pow_left₀ hs0 (by linarith) 2
    have h2 := mul_le_mul_of_nonneg_left h1 hBC
    linarith
  · have hxn : 0 ≤ ‖ξ p‖ := norm_nonneg _
    have h1 : ‖ξ p + p‖ ^ 2 ≤ 2 * ‖ξ p‖ ^ 2 + 2 * b₀ ^ 2 := by
      have h0 : ‖ξ p + p‖ ^ 2 ≤ (‖ξ p‖ + b₀) ^ 2 := pow_le_pow_left₀ hs0 hs 2
      nlinarith [sq_nonneg (‖ξ p‖ - b₀)]
    have h2 : B₀ * C * ‖ξ p‖ ^ 2 ≤ 1 / 8 * ‖ξ p‖ := by
      have h3 : B₀ * C * ‖ξ p‖ ≤ q := hq ▸ mul_le_mul_of_nonneg_left hξb hBC
      calc B₀ * C * ‖ξ p‖ ^ 2 = B₀ * C * ‖ξ p‖ * ‖ξ p‖ := by ring
        _ ≤ q * ‖ξ p‖ := mul_le_mul_of_nonneg_right h3 hxn
        _ ≤ 1 / 8 * ‖ξ p‖ := mul_le_mul_of_nonneg_right hqq hxn
    have h3 : B₀ * C * b₀ ^ 2 ≤ 1 / 16 * j₀ := by
      have h4 : b₀ ^ 2 ≤ (κ * j₀) ^ 2 := pow_le_pow_left₀ hb₀.le hbκ 2
      have h5 : κ ^ 2 * q * j₀ ≤ 1 / 8 * j₀ := mul_le_mul_of_nonneg_right hqk hj₀.le
      have h6 : B₀ * C * (κ * j₀) ^ 2 ≤ κ ^ 2 * q * j₀ / 2 := by
        have h7 : B₀ * C * κ ^ 2 * j₀ * (ε₄ - 2 * j₀) ≥ 0 :=
          mul_nonneg (mul_nonneg (mul_nonneg hBC (sq_nonneg κ)) hj₀.le) (by linarith)
        have e : κ ^ 2 * q * j₀ / 2 - B₀ * C * (κ * j₀) ^ 2 =
            B₀ * C * κ ^ 2 * j₀ * (ε₄ - 2 * j₀) / 2 := by
          rw [hq]
          ring
        linarith
      calc B₀ * C * b₀ ^ 2 ≤ B₀ * C * (κ * j₀) ^ 2 := mul_le_mul_of_nonneg_left h4 hBC
        _ ≤ κ ^ 2 * q * j₀ / 2 := h6
        _ ≤ 1 / 16 * j₀ := by linarith
    have h4 := mul_le_mul_of_nonneg_left h1 hBC
    linarith

/-- info: 'norm_sub_comp_add_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_comp_add_le

/-- info: 'mapsTo_closedBall_sub_comp_add'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mapsTo_closedBall_sub_comp_add

/-- info: 'norm_comp_add_sub_comp_add_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_comp_add_sub_comp_add_le

/-- info: 'exists_analyticOnNhd_eq_sub_comp_add_of_small'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_analyticOnNhd_eq_sub_comp_add_of_small
