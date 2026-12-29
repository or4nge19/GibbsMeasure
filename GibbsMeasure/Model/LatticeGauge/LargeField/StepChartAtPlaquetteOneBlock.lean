/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteColumn

/-!
# The growth, the bridge, the differentiability and the entries of the chart under one block

T. Bałaban, CMP 98 (1985) 17, (131) (PDF p. 38), (150) (PDF p. 40), Proposition 4 (PDF p. 38) and
(156), (157) (PDF p. 42), at the carrier's step and root averages, for a background with the
plaquette bound (52) on every plaquette of the torus. Said first, what is weaker than the print:
the factor is `L^{K-m} Γ` with `Γ = exp (4 d C₁′ a / (L (L² - 1)))` at the (52) constant `a`
(tending to `1` as `a → 0`, as the print's `e^{O(1) 2 α₀}` does), `C₁′` the letter of the one-step
bundle (the `C₁′` of (139), PDF p. 39, times `L³`); the entries of (156), (157) are their
right-hand members in entry form; ℂ-differentiability at every field of the open ball stands for
the analyticity of Proposition 4; the constants depend on `d`, `L` and the algebra; the carrier's
new average (CMP 109 (0.4)) and the carrier's conditions of Proposition 2.

* `exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette`: (131), the first
  line of (150), the differentiability of the chart and the entries of (156), (157), with ONE
  choice of the constants `r, B, C₁′, a₀, ρ₁` before the torus, the depth and the background.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- RV153-b. (131) in the form `≤ 2 Γ Lʲ η α₁`, the first line of (150) at the root averages,
ℂ-differentiability on the open ball and the right-hand members of (156), (157) in entry form,
under five constants `r, B, C₁′, a₀, ρ₁` chosen after the dimension type, the algebra and `L`
and before the threshold, the torus, the depth and the background; the smallness of the
background is the hypothesis (52) at `a ≤ a₀`. `Γ = exp (4 d C₁′ a / (L (L² − 1)))` bounds the
product over the levels of the one-step factors `1 + (2 d / L) C₁′ α_l`, `α_l = 2 a L^{-2l}`, and
stands for the print's `e^{O(1)(1 + L⁻² + …)α₀}` of (131) (PDF p. 38) at the (52) constant;
`C₁′` is the bundle's letter, `L³` times the `C₁′` of (139) (PDF p. 39), that is `L` times the
letter as (144)–(145) use it (PDF p. 40). STRONGER HYPOTHESIS than the print's: (52) on every
plaquette of the torus (the print, PDF p. 26: "on some set of plaquettes", and the local
sentence of Proposition 2); the form with (52) and the norm of the field on the blocks of `c₋`,
`c₊` only is not stated here. Not in this statement: the support clause of Proposition 4 ("of
the variables A_b, b ⊂ Bᵏ(c₋) ∪ Bᵏ(c₊)", PDF p. 38; it is
`fderiv_towerNewCoordC_single_apply_eq_zero`), analyticity, the second line of (150), (130),
(133)–(135). Neither Proposition 4 nor Proposition 5 of CMP 98 is compiled as printed.

Said first, WEAKER THAN THE PRINT: (131) (PDF p. 38) in the form
`‖Q_j(U₀, ηA)‖ ≤ 2 Γ Lʲ η α₁` (the print: `< 2 Lʲ η α₁`), with
`Γ = exp (4 d C₁′ a / (L (L² − 1)))` at the (52) constant `a` (it tends to `1` as `a → 0`, as the
print's `e^{O(1) 2 α₀}` does; its `α₀` is the (52) constant) and the bundle's `C₁′` (the `C₁′` of
(139), PDF p. 39, times `L³`); of (156), (157) (PDF p. 42) the right-hand members
`< 1 + 2C₁′α₀ + C₃α₁` and `< C₃α₁` in entry form (`‖Z‖ < e`, a direction carried by one fine link,
every coarse link), with `Γ (1 + C₃ …)` for `1 + 2C₁′α₀ + C₃α₁` and
`C₃ = 16 d (8 B / r²) L^d / L²` for the print's `6 C₁″`; ℂ-differentiability at every field of the
open ball for the analyticity of Proposition 4 (PDF p. 38); (52) on EVERY plaquette of the torus;
constants of `d`, `L` and the algebra; the threshold `M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`, the volume
`2 ((2 d + 3) L + 1) ≤ L N` and the carrier's conditions of Proposition 2; the carrier's new
average (CMP 109 (0.4) with the mean over its contour family, where CMP 98 has (15)). Not stated:
the second line of (150), (130), (133)–(135), the middle members of (156), (157) with `|A|`, and
the pointwise dominations (143), (146)–(147), (149), (154) by `Q_j|δA|`, `Q_j″|δA|` (PDF
pp. 39–41). No statement here is "with `1 + 2C₁′α₀`".

**CMP 98 (131), the first line of (150), the differentiability of the chart and the entries of
(156), (157) under ONE choice of the constants** (displays of the text of Propositions 4 and 5,
PDF pp. 38–42; neither proposition is compiled as printed; at the root averages
`levelFieldN U m`, the print's `Ū₀ʲ`, `j = K - m`). THE BINDERS: `r, B, C₁′, a₀,
ρ₁` are chosen once (`a₀` is below the threshold `α₀` of the one-step bundle, which does not
enter the statement), then the threshold `M₀`, the torus `N`, the depth `K`, the background
`U`, its (52) constant `a ≤ a₀`, the level `j`, the radius `e` with `0 < e ≤ ρ₁`,
`8 (8 B / r²) L^{K-j} Γ e ≤ L²` and `2 L^{K-j-1} Γ e ≤ r / 4`, the field `Z` with `‖Z‖ < e`, and
the level `m ∈ [j, K]`. Conclusions at `m`: for `m < K` the bridge (150) at the root average of
level `m + 1`; `exp ∘ log = id` at the values of level `m`;
`L² ‖z_m‖ ≤ L² (L^{K-m} Γ) e + 8 (8 B / r²) (L^{K-m} Γ)² e²`; `‖z_m‖ ≤ 2 (L^{K-m} Γ) e`; the
chart `z_m` is ℂ-differentiable at `Z`; and, under `C₃ L^{K-j-1} Γ e ≤ 1`, for every fine link
`b`, value `w` and coarse link `c`,
`‖z_m′(Z) (single b w) c‖ ≤ (L^{d(K-m)})⁻¹ (L^{K-m} Γ) (1 + C₃ (L^{K-m} Γ e)) ‖w‖` and
`‖(z_m′(Z) − z_m′(0)) (single b w) c‖ ≤ C₃ (L^{K-m} Γ e) ((L^{d(K-m)})⁻¹ (L^{K-m} Γ) ‖w‖)`. At
`m = 0` the print's functional derivative (138) is `η^{1-d}`, `η = L^{-K}`, times these left
sides. -/
theorem exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (j : ℕ) (e : ℝ), 0 < e → e ≤ ρ₁ →
      8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
        Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4 →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ < e →
      ∀ m, j ≤ m → m ≤ K →
      (m < K → towerNewCoordC contourFamily U m Z = fun c ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (expField (towerNewCoordC contourFamily U (m + 1) Z) *
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
          (stepNewAverageUnits contourFamily L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) ∧
      (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        exp (localLog ℂ A
          ((towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
          (towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A)) ∧
      (L : ℝ) ^ 2 * ‖towerNewCoordC contourFamily U m Z‖ ≤
        (L : ℝ) ^ 2 * ((L : ℝ) ^ (K - m) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e +
          8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 * e ^ 2 ∧
      ‖towerNewCoordC contourFamily U m Z‖ ≤ 2 * ((L : ℝ) ^ (K - m) *
        Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e ∧
      DifferentiableAt ℂ (towerNewCoordC contourFamily U m) Z ∧
      (16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
          ((L : ℝ) ^ (K - (j + 1)) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * e) ≤ 1 →
        ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (w : A)
          (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
        ‖fderiv ℂ (towerNewCoordC contourFamily U m) Z (Pi.single b w) c‖ ≤
            (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
              Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) *
            (1 + 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
              ((L : ℝ) ^ (K - m) *
                Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * e)) * ‖w‖ ∧
          ‖(fderiv ℂ (towerNewCoordC contourFamily U m) Z -
              fderiv ℂ (towerNewCoordC contourFamily U m) 0) (Pi.single b w) c‖ ≤
            16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
              ((L : ℝ) ^ (K - m) *
                Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * e) *
              ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
                Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * ‖w‖)) := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨a₁, ha₁, Hl⟩ := towerNewAverageUnits_toUnits_of_fine_plaquette (ι := ι) A hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  refine ⟨r, hr, B, hB, C₁', hC₁', min (min α₀ a₁) (1 / (3 * (432 * κ ^ 2 + 1))),
    lt_min (lt_min hα₀ ha₁) (by positivity), ρ₁, hρ₁,
    fun M₀ hM₀ hM₀4 N K _ hN hN' U a ha haa₀ hU j e he0 he h1 h2 Z hZ m hjm hmK ↦ ?_⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ,
      Γ = Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ,
      C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 :=
    ⟨_, rfl⟩
  rw [← hΓ] at h1 h2 ⊢
  rw [← hC₃]
  have haα : a ≤ α₀ := haa₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha1 : a ≤ a₁ := haa₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha3 : a ≤ 1 / (3 * (432 * κ ^ 2 + 1)) := haa₀.trans (min_le_right _ _)
  have hκa : 432 * κ ^ 2 * a ≤ 1 / 3 := by
    rw [le_div_iff₀ (by positivity)] at ha3
    nlinarith
  have hκ' : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * a ≤
      1 / 3 := by
    rw [← hκ]
    exact hκa
  have h0 := Hl contourFamily N K hN' U a ha ha1 hU
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun i ↦ 2 * a * (((L : ℝ) ^ i)⁻¹) ^ 2 := ⟨_, rfl⟩
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ by
    simp only [hαdef]
    exact mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg _)
  have hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m := fun m hjm hmK ↦ by
    have h := norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_rate hL hN' ha hκ' haα hU
      (m := m) (by omega) hmK
    simp only [hαdef]
    exact h
  have hprod : ∀ i, ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
      (L : ℝ) ^ (K - i) * Γ := fun i ↦ by
    have h := prod_levelFactor_le_of_rate (ι := ι) hL hC₁' ha le_rfl i K
    simp only [hαdef]
    rw [hΓ]
    exact h
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hK₂ : (0 : ℝ) ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    positivity
  have h8 : (0 : ℝ) ≤ 8 * (8 * B / r ^ 2) := mul_nonneg (by norm_num) hK₂
  have h1' : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hprod j) h8) he0.le) h1
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
      e ≤ r / 4 :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hprod (j + 1)) (by norm_num : (0 : ℝ) ≤ 2)) he0.le) h2
  have hS := H M₀ hM₀ hM₀4
  have h0' : ∀ i, j ≤ i → i ≤ K → towerNewAverageUnits contourFamily U (Unitary.toUnits ∘ U) i =
      Unitary.toUnits ∘ levelFieldN A L N K U i := fun i _ hi ↦ h0 i hi
  obtain ⟨G1, G2, G3, G4⟩ := hS.norm_towerNewCoordC_le_of_plaquette hC₁' hL hN U h0' α hα hlog'
    hZ.le (hZ.trans_le he) h1' h2' hjm hmK
  have hD := (hS.differentiableAt_towerNewCoordC_of_plaquette hC₁' hL hN U h0' α hα hlog' he h1'
    h2' hZ hjm hmK).1
  have hΛ0 : 0 ≤ ∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
    prod_nonneg fun l _ ↦ add_nonneg hL0.le (mul_nonneg (by positivity)
      (mul_nonneg hC₁' (hα0 (l + 1))))
  have hΛP := hprod m
  have hsq := pow_le_pow_left₀ hΛ0 hΛP 2
  have t1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hΛP (sq_nonneg (L : ℝ))) he0.le
  have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h8) (sq_nonneg e)
  have t3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hΛP (by norm_num : (0 : ℝ) ≤ 2)) he0.le
  refine ⟨G1, G2, by linarith, by linarith, hD, fun h3 b w c ↦ ?_⟩
  have h3' : C₃ * ((∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
      e) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hprod (j + 1)) he0.le)
      hC₃0) h3
  obtain ⟨E1, E2⟩ := hS.norm_fderiv_towerNewCoordC_single_le_of_plaquette hC₁' hL hN U h0' α hα
    hlog' he0 he h1' h2' hC₃ h3' hZ b w hjm hmK c
  have hμeq : ∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) =
      (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ *
        ∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) := by
    rw [prod_mul_distrib, prod_const, Nat.card_Ico, inv_pow]
  rw [hμeq] at E1 E2
  have hD0 : 0 ≤ (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ := by positivity
  have hw0 := norm_nonneg w
  have k1 := mul_le_mul_of_nonneg_left hΛP hD0
  have k2 := mul_le_mul_of_nonneg_right hΛP he0.le
  have k3 := mul_le_mul_of_nonneg_left k2 hC₃0
  have k4 : 0 ≤ 1 + C₃ * ((∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
      e) := by
    have := mul_nonneg hC₃0 (mul_nonneg hΛ0 he0.le)
    linarith
  have k5 := le_trans (mul_nonneg hD0 hΛ0) k1
  exact ⟨E1.trans (mul_le_mul_of_nonneg_right (mul_le_mul k1 (by linarith) k4 k5) hw0),
    E2.trans (mul_le_mul k3 (mul_le_mul_of_nonneg_right k1 hw0)
      (mul_nonneg (mul_nonneg hD0 hΛ0) hw0) (le_trans (mul_nonneg hC₃0 (mul_nonneg hΛ0 he0.le))
        k3))⟩

end LatticeGauge
