/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegionRelative
public import GibbsMeasure.Mathlib.Analysis.Analytic.PartialDerivativeBounds
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexTowerAnalytic

/-!
# Joint relative charts from bounded complex tower charts

The multiplicative chart is the existing `mulChart`. The estimates below select
one product ball before the input and output index sets and before the analytic map.
-/

@[expose] public section

open Complex Metric NormedSpace

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

/-- The pointwise second-order estimate for the native multiplicative chart gives
the same bound in the supremum norm, independently of the size of the index set. -/
theorem norm_mulChart_le_of_norm_le {X : Type*} [Fintype X] {ρ B a b : ℝ}
    (hB : 0 ≤ B)
    (hchart : ∀ (Z Y : X → A) l, ‖Z l‖ ≤ ρ → ‖Y l‖ ≤ ρ →
      ‖mulChart Z Y l - Y l - Z l‖ ≤ B * ‖Y l‖ * ‖Z l‖)
    (Z Y : X → A) (ha : 0 ≤ a) (hb : 0 ≤ b) (haρ : a ≤ ρ) (hbρ : b ≤ ρ)
    (hZ : ‖Z‖ ≤ a) (hY : ‖Y‖ ≤ b) : ‖mulChart Z Y‖ ≤ b + a + B * b * a := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro l
  have hZl := (norm_le_pi_norm Z l).trans hZ
  have hYl := (norm_le_pi_norm Y l).trans hY
  have h := norm_mulChart_apply_le Z Y l (hchart Z Y l (hZl.trans haρ) (hYl.trans hbρ))
  have hp : B * ‖Y l‖ * ‖Z l‖ ≤ B * b * a :=
    mul_le_mul (mul_le_mul_of_nonneg_left hYl hB) hZl (norm_nonneg _) (by positivity)
  linarith

/-- A complex map with a linear bound on a ball has a bounded joint relative chart
on one product ball selected independently of the input and output dimensions. -/
theorem exists_analyticOnNhd_mulChart_comp {R D : ℝ} (hR : 0 < R) (hD : 1 ≤ D) :
    ∃ r > 0, ∃ M ≥ 0, ∀ {X Y : Type*} [Fintype X] [Fintype Y]
      (G : (X → A) → Y → A), AnalyticOnNhd ℂ G (ball 0 R) →
      (∀ Z ∈ ball 0 R, ‖G Z‖ ≤ D * ‖Z‖) →
      let F := fun p : (X → A) × (X → A) ↦ mulChart (-G p.1) (G (mulChart p.1 p.2))
      AnalyticOnNhd ℂ F (ball 0 r) ∧ ∀ p ∈ ball 0 r, ‖F p‖ ≤ M := by
  obtain ⟨ρ, hρ, B, hB, ρ₁, _, hlog, H⟩ := exists_norm_mulChart_sub_sub_le A
  let r := min (ρ / 4) (min (R / 4) (min (ρ / (4 * D)) (1 / (B + 1))))
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hr : 0 < r := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hrρ : r ≤ ρ / 4 := min_le_left _ _
  have hrR : r ≤ R / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hrD : r ≤ ρ / (4 * D) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrB : r ≤ 1 / (B + 1) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hBr : B * r ≤ 1 := by
    have h := (le_div_iff₀ (by linarith : 0 < B + 1)).1 hrB
    nlinarith
  have hDr : D * r ≤ ρ / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * D)).1 hrD
    nlinarith
  have h3r : 3 * r < R := by linarith
  have hrr : r ≤ ρ := by linarith
  have hDrρ : 3 * D * r ≤ ρ := by linarith
  refine ⟨r, hr, 4 * D * r + 3 * B * (D * r) ^ 2, by positivity, ?_⟩
  intro X Y _ _ G hG hGn F
  have Hscalar (a b : A) (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) :=
    H (fun _ : Unit ↦ a) (fun _ : Unit ↦ b) () ha hb
  have hchart (a b : A) (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) :
      ‖-(I • localLog ℂ A (exp (I • b) * exp (I • a))) - b - a‖ ≤ B * ‖b‖ * ‖a‖ :=
    (Hscalar a b ha hb).2.2.1
  have hinner (p : (X → A) × (X → A)) (hp : p ∈ ball 0 r) :
      ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ r ∧ ‖mulChart p.1 p.2‖ ≤ 3 * r := by
    have hp' := mem_ball_zero_iff.1 hp
    rw [Prod.norm_def, max_lt_iff] at hp'
    refine ⟨hp'.1.le, hp'.2.le, ?_⟩
    have h := norm_mulChart_le_of_norm_le hB
      (fun Z Y l hZ hY ↦ hchart (Z l) (Y l) hZ hY) p.1 p.2 hr.le hr.le hrr hrr
      hp'.1.le hp'.2.le
    nlinarith [mul_le_mul_of_nonneg_right hBr hr.le]
  have hvalues (p : (X → A) × (X → A)) (hp : p ∈ ball 0 r) :
      ‖G p.1‖ ≤ D * r ∧ ‖G (mulChart p.1 p.2)‖ ≤ 3 * D * r := by
    obtain ⟨h0, _, h2⟩ := hinner p hp
    have hpR : p.1 ∈ ball 0 R := mem_ball_zero_iff.2 (h0.trans_lt (by linarith))
    have hmR : mulChart p.1 p.2 ∈ ball 0 R := mem_ball_zero_iff.2 (h2.trans_lt h3r)
    refine ⟨(hGn _ hpR).trans (mul_le_mul_of_nonneg_left h0 hD0.le), ?_⟩
    exact (hGn _ hmR).trans ((mul_le_mul_of_nonneg_left h2 hD0.le).trans_eq (by ring))
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨hp0, hp1, hm⟩ := hinner p hp
    have hpR : p.1 ∈ ball 0 R := mem_ball_zero_iff.2 (hp0.trans_lt (by linarith))
    have hmR : mulChart p.1 p.2 ∈ ball 0 R := mem_ball_zero_iff.2 (hm.trans_lt h3r)
    have hin : AnalyticAt ℂ (fun q : (X → A) × (X → A) ↦ mulChart q.1 q.2) p :=
      analyticAt_mulChart hlog fun l ↦ (Hscalar (p.1 l) (p.2 l)
        ((norm_le_pi_norm p.1 l).trans (hp0.trans hrr))
        ((norm_le_pi_norm p.2 l).trans (hp1.trans hrr))).1
    have h0 : AnalyticAt ℂ (fun q : (X → A) × (X → A) ↦ G q.1) p :=
      (hG _ hpR).comp (f := Prod.fst) analyticAt_fst
    have h1 : AnalyticAt ℂ (fun q : (X → A) × (X → A) ↦ G (mulChart q.1 q.2)) p :=
      (hG _ hmR).comp (f := fun q : (X → A) × (X → A) ↦ mulChart q.1 q.2) hin
    have hout : AnalyticAt ℂ (fun q : (Y → A) × (Y → A) ↦ mulChart q.1 q.2)
        (-G p.1, G (mulChart p.1 p.2)) :=
      analyticAt_mulChart hlog fun l ↦ (Hscalar ((-G p.1) l) (G (mulChart p.1 p.2) l)
        (by simpa only [Pi.neg_apply, norm_neg] using
          (norm_le_pi_norm (G p.1) l).trans ((hvalues p hp).1.trans (by linarith)))
        ((norm_le_pi_norm (G (mulChart p.1 p.2)) l).trans
          ((hvalues p hp).2.trans hDrρ))).1
    exact hout.comp (f := fun q : (X → A) × (X → A) ↦
      (-G q.1, G (mulChart q.1 q.2))) (h0.neg.prod h1)
  · obtain ⟨h0, h1⟩ := hvalues p hp
    have h := norm_mulChart_le_of_norm_le hB
      (fun Z Y l hZ hY ↦ hchart (Z l) (Y l) hZ hY) (-G p.1) (G (mulChart p.1 p.2))
      (by positivity : 0 ≤ D * r) (by positivity : 0 ≤ 3 * D * r)
      (by linarith) hDrρ (by simpa only [norm_neg] using h0) h1
    exact h.trans_eq (by ring)

/-- The native complex tower has a bounded joint relative chart and a Cauchy bound
for the variation of its linearisation in the background. The constants are selected
before the torus and the starting level, for each number of averaging steps. -/
theorem exists_analyticOnNhd_relative_seriesLog_complexLevelAverage_one
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nontrivial A] {L : ℕ} [NeZero L] :
    ∀ k : ℕ, ∃ r > 0, ∃ M ≥ 0, ∀ (N : ℕ) [NeZero N] (m : ℕ),
      let G := fun (Z : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → A) c ↦
        (-I) • seriesLog ℂ (complexLevelAverage L N m (k + 1) (twistedField 1 Z 1) c : A)
      let F := fun p ↦ mulChart (-G p.1) (G (mulChart p.1 p.2))
      AnalyticOnNhd ℂ F (ball 0 r) ∧ (∀ p ∈ ball 0 r, ‖F p‖ ≤ M) ∧
        ∀ B B', ‖B‖ ≤ r / 4 → ‖B'‖ ≤ r / 4 →
          ‖fderiv ℂ (fun Y ↦ F (B, Y)) 0 - fderiv ℂ (fun Y ↦ F (B', Y)) 0‖ ≤
            8 * M / r ^ 2 * ‖B - B'‖ := by
  obtain ⟨R, hR, C, hC, H⟩ :=
    exists_analyticOnNhd_seriesLog_complexLevelAverage_one (A := A) (ι := ι) (L := L)
  intro k
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨r, hr, M, hM, Hrel⟩ := exists_analyticOnNhd_mulChart_comp (A := A)
    (div_pos hR (pow_pos hC0 k)) (one_le_pow₀ hC : 1 ≤ C ^ (k + 1))
  refine ⟨r, hr, M, hM, fun N _ m ↦ ?_⟩
  intro G F
  have hG := H k N m
  obtain ⟨han, hb⟩ := Hrel G hG.1 (fun Z hZ ↦ (hG.2 Z hZ).2.1)
  exact ⟨han, hb, fun B B' hB hB' ↦ norm_fderiv_snd_sub_le_of_ball_zero hr han hb hB hB'⟩

end LatticeGauge
