/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRelative
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupAnalyticProd

/-!
# The relative average depends analytically on the background (AVG-X (c))

T. Bałaban, CMP 98 (1985), Proposition 7: the relative `k`-step average `Q_k(U₀, ·)` of
Proposition 4 is analytic jointly in the background and the relative field, uniformly in the depth
and the volume; in particular its linear part `Q_k(U₀)` is Lipschitz in the background. Here for
the relative average `relativeIterCoarseLogC` of CMP 99a (1.20) in Bałaban's chart, on the
curl-aware balls of the whole torus (the derivatives needed by the gauge-fixing map of CHART-X).

* `exists_relativeIterCoarseLogC_ball`: on the product of the curl-aware balls of radius `R` the
  relative average is jointly analytic in `(Z₀, W)` and bounded by `M` in the coarse curl-aware
  norm, with `R`, `M` depending on `d`, `L ≥ 2`, `A` only.
* `exists_relativeIterCoarseLogC_background`: the linear part is Lipschitz in the background,
  `‖Q_k(Z₀, ·)′(0) W - Q_k(Z₀′, ·)′(0) W‖_σ ≤ C ‖Z₀ - Z₀′‖_η ‖W‖_η`, from the Cauchy estimate of the
  second derivative on the product ball (`ScaledSup.norm_ofFun_fderiv_snd_sub_le`).
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

section Background

variable (A L) in
/-- **The relative average on the product of the curl-aware balls**: jointly analytic in the
background and the relative field, and bounded in the coarse curl-aware norm, uniformly in the
depth and the volume. -/
theorem exists_relativeIterCoarseLogC_ball (hL : 2 ≤ L) :
    ∃ R > 0, ∃ M ≥ 0, ∀ (N : ℕ) [NeZero N] (k : ℕ) (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
      ∀ Z₀ W : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη),
      ‖Z₀‖ < R → ‖W‖ < R →
      AnalyticAt ℂ (fun p : (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ×
          (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ↦
            relativeIterCoarseLogC A L N k p.1 p.2) (ScaledSup.toFun Z₀, ScaledSup.toFun W) ∧
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η)
          (mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη))
        (relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀) (ScaledSup.toFun W))‖ ≤ M := by
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, hlogan, hB⟩ := exists_norm_mulChart_sub_sub_le A
  obtain ⟨ρc, hρc, Cc, hCc, hcb⟩ := exists_curlBall_mulChart (ι := ι) A
  obtain ⟨rQ, hrQ, CQ, hCQ, hQ⟩ := exists_iterCoarseLogC_curlBall (ι := ι) A L hL
  -- the radius
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (min (min ρc ρB) (1 / (2 * Cc + 2)))
      (min (rQ / 2) (min ρc ρB / (4 * CQ + 1))) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min (lt_min (lt_min hρc hρB) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hs₁ : s ≤ min (min ρc ρB) (1 / (2 * Cc + 2)) := hs ▸ min_le_left _ _
  have hs₂ : s ≤ min (rQ / 2) (min ρc ρB / (4 * CQ + 1)) := hs ▸ min_le_right _ _
  have hsρc : s ≤ ρc := (hs₁.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hsρB : s ≤ ρB := (hs₁.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hsC' : s ≤ 1 / (2 * Cc + 2) := hs₁.trans (min_le_right _ _)
  have hsC : Cc * s ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hsC'
    linarith
  have hs1 : s ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hsC'
    nlinarith [mul_nonneg hs0.le hCc]
  have hsQ : 2 * s ≤ rQ := by linarith [hs₂.trans (min_le_left _ _)]
  have hsm : 4 * CQ * s ≤ min ρc ρB := by
    have h := hs₂.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * CQ * s := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hmc : m ≤ ρc := by rw [hm]; exact hsm.trans (min_le_left _ _)
  have hmB : m ≤ ρB := by rw [hm]; exact hsm.trans (min_le_right _ _)
  refine ⟨s / 2, by positivity, 2 * m + 4 * Cc * m * m, by positivity,
    fun N _ k η hη hN hσ1 Z₀ W hZ₀ hW ↦ ?_⟩
  have hσ0 : 0 < (L : ℝ) ^ k * η := mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη
  have hη1 : η ≤ 1 := by
    have hLk : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
    nlinarith
  -- link bounds from the curl-aware norms
  have hlinks {M' : ℕ} [NeZero M'] {σ : ℝ} {hσ : 0 < σ} (hσ1' : σ ≤ 1)
      (Y : ScaledSup (torusCurlScaling (ι := ι) A M' σ hσ)) {r : ℝ} (hr : 0 ≤ r) (hY : ‖Y‖ ≤ r)
      (l : LatticeLink (ι → ZMod M') ι) : ‖ScaledSup.toFun Y l‖ ≤ r :=
    ((CurlNorm.norm_le_iff hr).1 hY).1 l |>.trans (mul_le_of_le_one_right hr hσ1')
  -- the fine chart
  obtain ⟨-, hΦ⟩ := hcb (towerSize L N k) η hη hη1 Z₀ W (s / 2) (s / 2) hZ₀.le hW.le
    (by linarith) (by linarith)
  have hΦb : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N k) η hη)
      (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun W))‖ ≤ 2 * s := by
    refine hΦ.trans ?_
    have := mul_le_mul_of_nonneg_right hsC hs0.le
    nlinarith
  -- the `k`-step average at the chart and at the background
  have hQb (Y : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη))
      (hY : ‖Y‖ ≤ 2 * s) :
      AnalyticAt ℂ (iterCoarseLogC A L N k) (ScaledSup.toFun Y) ∧
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
        (iterCoarseLogC A L N k (ScaledSup.toFun Y))‖ ≤ m := by
    have han := (hQ N k η hη hN hσ1 Y 0 (hY.trans hsQ) (by rw [norm_zero]; exact hrQ.le)).1
    obtain ⟨-, h1, h2⟩ := hQ N k η hη hN hσ1 0 Y (by rw [norm_zero]; exact hrQ.le)
      (hY.trans hsQ)
    have hQ0 : iterCoarseLogC A L N k (ScaledSup.toFun
        (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη))) = 0 :=
      iterCoarseLogC_zero_apply k
    rw [hQ0, sub_zero, ScaledSup.toFun_zero, zero_add] at h2
    refine ⟨han, ?_⟩
    have e : ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
        (iterCoarseLogC A L N k (ScaledSup.toFun Y)) =
        ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
          (iterCoarseLogC A L N k (ScaledSup.toFun Y) -
            fderiv ℂ (iterCoarseLogC A L N k) 0 (ScaledSup.toFun Y)) +
        ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
          (fderiv ℂ (iterCoarseLogC A L N k) 0 (ScaledSup.toFun Y)) :=
      (sub_add_cancel _ _).symm
    rw [e]
    have hY0 : 0 ≤ ‖Y‖ := norm_nonneg _
    have hY1 : ‖Y‖ ≤ 1 := by linarith
    have hYY : ‖Y‖ ^ 2 ≤ ‖Y‖ := by
      have := mul_le_of_le_one_left hY0 hY1
      rwa [← sq] at this
    calc _ ≤ CQ * ‖Y‖ ^ 2 + CQ * ‖Y‖ := (norm_add_le _ _).trans (add_le_add h2 h1)
      _ ≤ CQ * ‖Y‖ + CQ * ‖Y‖ := by
          have := mul_le_mul_of_nonneg_left hYY hCQ
          linarith
      _ ≤ m := by
          rw [hm]
          have := mul_le_mul_of_nonneg_left hY hCQ
          linarith
  set Y₁ := ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N k) η hη)
    (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun W)) with hY₁
  obtain ⟨hQan₁, hQb₁⟩ := hQb Y₁ hΦb
  obtain ⟨-, hQb₀⟩ := hQb Z₀ (by linarith)
  -- the coarse chart
  have hV₀ : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
      (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀))‖ ≤ m := by
    have hneg : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
        (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀))‖ =
        ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
          (iterCoarseLogC A L N k (ScaledSup.toFun Z₀))‖ := norm_neg _
    rw [hneg]
    exact hQb₀
  obtain ⟨-, h₂⟩ := hcb N ((L : ℝ) ^ k * η) hσ0 hσ1
    (ScaledSup.ofFun _ (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀)))
    (ScaledSup.ofFun _ (iterCoarseLogC A L N k (mulChart (ScaledSup.toFun Z₀)
      (ScaledSup.toFun W)))) m m hV₀ hQb₁ hmc hmc
  refine ⟨?_, h₂.trans (le_of_eq (by ring))⟩
  -- joint analyticity
  have hZl := hlinks hη1 Z₀ (by positivity) hZ₀.le
  have hWl := hlinks hη1 W (by positivity) hW.le
  have hfine : AnalyticAt ℂ (fun p : (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ×
      (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ↦ mulChart p.1 p.2)
      (ScaledSup.toFun Z₀, ScaledSup.toFun W) :=
    analyticAt_mulChart hlogan fun l ↦ (hB (ScaledSup.toFun Z₀) (ScaledSup.toFun W) l
      ((hZl l).trans (by linarith)) ((hWl l).trans (by linarith))).1
  have hV₀l := hlinks hσ1 _ hm0 hV₀
  have hVl := hlinks hσ1 _ hm0 hQb₁
  have hcoarse : AnalyticAt ℂ (fun q : (LatticeLink (ι → ZMod N) ι → A) ×
      (LatticeLink (ι → ZMod N) ι → A) ↦ mulChart q.1 q.2)
      (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀),
        iterCoarseLogC A L N k (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun W))) :=
    analyticAt_mulChart hlogan fun c ↦ (hB (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀))
      (iterCoarseLogC A L N k (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun W))) c
      ((hV₀l c).trans hmB) ((hVl c).trans hmB)).1
  have hQZ : AnalyticAt ℂ (iterCoarseLogC A L N k) (ScaledSup.toFun Z₀) :=
    (hQb Z₀ (by linarith)).1
  have hinner : AnalyticAt ℂ (fun p : (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ×
      (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ↦
        (-iterCoarseLogC A L N k p.1, iterCoarseLogC A L N k (mulChart p.1 p.2)))
      (ScaledSup.toFun Z₀, ScaledSup.toFun W) := by
    refine AnalyticAt.prod ?_ ?_
    · exact (AnalyticAt.comp (g := iterCoarseLogC A L N k) (f := Prod.fst) hQZ
        analyticAt_fst).neg
    · exact AnalyticAt.comp (g := iterCoarseLogC A L N k)
        (f := fun p : (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ×
          (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ↦ mulChart p.1 p.2) hQan₁ hfine
  exact AnalyticAt.comp (g := fun q : (LatticeLink (ι → ZMod N) ι → A) ×
      (LatticeLink (ι → ZMod N) ι → A) ↦ mulChart q.1 q.2)
    (f := fun p : (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ×
      (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ↦
        (-iterCoarseLogC A L N k p.1, iterCoarseLogC A L N k (mulChart p.1 p.2)))
    (x := (ScaledSup.toFun Z₀, ScaledSup.toFun W)) hcoarse hinner

variable (A L) in
/-- **The linear part of the relative average is Lipschitz in the background** (CMP 98,
Proposition 7): for backgrounds `Z₀`, `Z₀′` and a field `W` on the curl-aware `η`-ball of
radius `r`, `‖Q_k(Z₀, ·)′(0) W - Q_k(Z₀′, ·)′(0) W‖_{L^k η} ≤ C ‖Z₀ - Z₀′‖_η ‖W‖_η`,
with `r`, `C` depending on `d`, `L ≥ 2`, `A` only. -/
theorem exists_relativeIterCoarseLogC_background [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (k : ℕ) (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
      ∀ Z₀ Z₀' W : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη),
      ‖Z₀‖ ≤ r → ‖Z₀'‖ ≤ r →
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η)
          (mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη))
        (fderiv ℂ (relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀)) 0 (ScaledSup.toFun W) -
          fderiv ℂ (relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀')) 0
            (ScaledSup.toFun W))‖ ≤ C * ‖Z₀ - Z₀'‖ * ‖W‖ := by
  obtain ⟨R, hR, M, hM, hball⟩ := exists_relativeIterCoarseLogC_ball (ι := ι) A L hL
  refine ⟨R / 4, by positivity, 8 * M / R ^ 2, by positivity,
    fun N _ k η hη hN hσ1 Z₀ Z₀' W hZ₀ hZ₀' ↦ ?_⟩
  exact ScaledSup.norm_ofFun_fderiv_snd_sub_le
    (F := fun p ↦ relativeIterCoarseLogC A L N k p.1 p.2) hR
    (fun x w hx hw ↦ (hball N k η hη hN hσ1 x w hx hw).1)
    (fun x w hx hw ↦ (hball N k η hη hN hσ1 x w hx hw).2) Z₀ Z₀' W hZ₀ hZ₀'

end Background

end LatticeGauge
