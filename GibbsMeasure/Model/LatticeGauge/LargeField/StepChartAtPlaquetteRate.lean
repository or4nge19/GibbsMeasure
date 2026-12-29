/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteComposite
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedMixedRightInverse

/-!
# The growth (131) along the levels at the print's rate of the level backgrounds

ON THE PRINT'S ROUTE, AT THE ROOT-AVERAGE LEVEL BACKGROUNDS OF A FINE BACKGROUND WITH THE
PLAQUETTE BOUND (52): T. Bałaban, CMP 98 (1985) 17, the growth (127)–(131) of Proposition 4
(PDF pp. 37–38), whose bound of `C_j` enters (154) (PDF p. 41), in the print's sup norm, with the
level backgrounds `Ū₀ʲ` (single bar; the carrier's `levelFieldN U (K - j)`) at the rate that
Proposition 2 gives them on PDF p. 37: "the configurations Ū₀ʲ for j<k satisfy the assumptions of
Proposition 3 for V₀ = Ū₀ʲ if α₀L^{2j}η² + 2C₀(α₀L^{2j}η²)² ≤ 2α₀L^{2j}η² < α₀ ≤ c₃" — the
carrier's `norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul` (the bound `2 α₀ (L^j η)²`,
`η = L^{-K}`). At that rate the product of the level factors is `L^{K-m}` times a constant of
`d`, `L`, `C₁′` and the bundle's `α₀` alone, chosen before the depth, the torus and the
background. Still a premise here: the new averages of the background are its root averages
(`h0`; its supply from (52) through the loops is in `StepChartAtPlaquetteFine`). Not here: the
column induction (149)–(155), (156), (157).

* `prod_Ico_add_mul_inv_pow_succ_sq_le` — the product of the level factors at the rate
  `L^{-2(l+1)}` is `L^{K-j}` times a constant independent of the depth.
* `norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_rate` — the hypotheses of the bundle at the
  root average of every level `m ≥ 1`, at the rate `2 a L^{-2m}`.
* `prod_levelFactor_le_of_rate` — the product of the level factors at that rate.
* `IsStepChartAtPlaquette.norm_towerNewCoordC_le_of_rate` — the growth (131) along the levels
  from (52), with the depth-free product.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The product of the level factors at the print's rate is `L^{K-j}` times a constant
independent of the depth** (CMP 98 (130)–(131), PDF p. 38, the factor `e^{O(1)(L^{2j} + ⋯ + L²)
η² α₀}`, with the rate `2 α₀ (L^j η)²` of PDF p. 37): for `x ≥ 2` and `c ≥ 0`,
`∏_{j ≤ l < K} (x + c x^{-2(l+1)}) ≤ x^{K-j} exp (c / (x (x² - 1)))` (`1 + t ≤ e^t` and the
geometric sum `∑_{l ≥ j} x^{-2(l+1)} ≤ (x² - 1)⁻¹`). -/
theorem prod_Ico_add_mul_inv_pow_succ_sq_le {x c : ℝ} (hx : 2 ≤ x) (hc : 0 ≤ c) (j K : ℕ) :
    ∏ l ∈ Ico j K, (x + c * ((x ^ (l + 1))⁻¹) ^ 2) ≤
      x ^ (K - j) * Real.exp (c / (x * (x ^ 2 - 1))) := by
  have hx0 : 0 < x := by linarith
  have h : ∏ l ∈ Ico j K, (x + c * ((x ^ (l + 1))⁻¹) ^ 2) ≤
      x ^ (Ico j K).card * Real.exp ((∑ l ∈ Ico j K, c * ((x ^ (l + 1))⁻¹) ^ 2) / x) :=
    prod_add_le_pow_card_mul_exp (Ico j K) hx0 fun l _ ↦ by positivity
  rw [Nat.card_Ico] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (x ^ 2)⁻¹ := ⟨_, rfl⟩
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y < 1 := by rw [hy]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have e : ∀ l : ℕ, ((x ^ (l + 1))⁻¹) ^ 2 = y * y ^ l := fun l ↦ by
    rw [hy, ← pow_succ', inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hg : ∑ l ∈ Ico j K, y ^ l ≤ (1 - y)⁻¹ := by
    have h1 : ∑ l ∈ Ico j K, y ^ l ≤ y ^ j / (1 - y) := geom_sum_Ico_le_of_lt_one hy0.le hy1
    have h2 : y ^ j ≤ 1 := pow_le_one₀ hy0.le hy1.le
    have h3 : 0 ≤ 1 - y := by linarith
    calc ∑ l ∈ Ico j K, y ^ l ≤ y ^ j / (1 - y) := h1
      _ ≤ 1 / (1 - y) := div_le_div_of_nonneg_right h2 h3
      _ = (1 - y)⁻¹ := one_div _
  have hs : ∑ l ∈ Ico j K, c * ((x ^ (l + 1))⁻¹) ^ 2 ≤ c * (x ^ 2 - 1)⁻¹ := by
    simp_rw [e]
    rw [← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc
    calc y * ∑ l ∈ Ico j K, y ^ l ≤ y * (1 - y)⁻¹ := mul_le_mul_of_nonneg_left hg hy0.le
      _ = (x ^ 2 - 1)⁻¹ := by
          rw [hy]
          field_simp
  calc (∑ l ∈ Ico j K, c * ((x ^ (l + 1))⁻¹) ^ 2) / x ≤ c * (x ^ 2 - 1)⁻¹ / x :=
        div_le_div_of_nonneg_right hs hx0.le
    _ = c / (x * (x ^ 2 - 1)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring

/-- **The root averages of the levels `m ≥ 1` of a background with (52) are backgrounds with the
plaquette bound (109) at the print's rate** (CMP 98 Proposition 2 along the tower, PDF p. 26, as
used on PDF p. 37: "the configurations Ū₀ʲ for j<k satisfy the assumptions of Proposition 3 for
V₀ = Ū₀ʲ if … 2α₀L^{2j}η² < α₀ ≤ c₃";
`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_inv_pow`, the form `2 a L^{-2m}` of
`2 a (L^{K-m} η)²`, `η = L^{-K}`). WEAKER THAN THE PRINT, said first: the
volume condition `2 ((2 d + 3) L + 1) ≤ L N` and `432 κ² a ≤ 1/3` of the carrier's Proposition 2.
For `2 ≤ L`, a background `U` whose plaquettes are within `a η²` of `1`, `0 ≤ a ≤ α₀`, and a level
`1 ≤ m ≤ K`: `0 ≤ 2 a L^{-2m} ≤ α₀` and every plaquette of `levelFieldN U m` is within
`2 a L^{-2m}` of `1` (the print's `2 α₀ L^{2j} η² < α₀ ≤ c₃` with `c₃` the threshold `α₀` here). -/
theorem norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_rate {L N K : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {a α₀ : ℝ} (ha : 0 ≤ a)
    (hκ : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * a ≤ 1 / 3)
    (haα : a ≤ α₀)
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      a * (((L : ℝ) ^ K)⁻¹) ^ 2)
    {m : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) :
    0 ≤ 2 * a * (((L : ℝ) ^ m)⁻¹) ^ 2 ∧ 2 * a * (((L : ℝ) ^ m)⁻¹) ^ 2 ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          2 * a * (((L : ℝ) ^ m)⁻¹) ^ 2 := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg _), ?_,
    norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_inv_pow hL hN ha hκ hU hmK⟩
  have h2m : (2 : ℝ) ≤ (L : ℝ) ^ m :=
    calc (2 : ℝ) ≤ L := hLR
      _ = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (L : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have h4 : (4 : ℝ) ≤ ((L : ℝ) ^ m) ^ 2 := by nlinarith
  have h5 : (((L : ℝ) ^ m)⁻¹) ^ 2 ≤ 4⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (by norm_num) h4
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 2 * a)
  linarith

omit [LinearOrder ι] in
/-- **The product of the level factors at the print's rate is `L^{K-i} Γ`, `Γ` independent of the
depth** (CMP 98 (130)–(131), PDF p. 38, with the rate `2 a (L^j η)²` of PDF p. 37): for `2 ≤ L`,
`0 ≤ C₁′`, `0 ≤ a ≤ α₀`,
`∏_{i ≤ l < K} (L + 2 d C₁′ · 2 a L^{-2(l+1)}) ≤ L^{K-i} exp (4 d C₁′ α₀ / (L (L² - 1)))`
(`prod_Ico_add_mul_inv_pow_succ_sq_le`). -/
theorem prod_levelFactor_le_of_rate {L : ℕ} (hL : 2 ≤ L) {C₁' a α₀ : ℝ} (hC : 0 ≤ C₁')
    (ha : 0 ≤ a) (haα : a ≤ α₀) (i K : ℕ) :
    ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * (2 * a * (((L : ℝ) ^ (l + 1))⁻¹) ^ 2))) ≤
      (L : ℝ) ^ (K - i) * Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h := prod_Ico_add_mul_inv_pow_succ_sq_le hLR
    (c := 4 * Fintype.card ι * C₁' * a) (by positivity) i K
  have heq : ∏ l ∈ Ico i K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * (2 * a * (((L : ℝ) ^ (l + 1))⁻¹) ^ 2))) =
      ∏ l ∈ Ico i K, ((L : ℝ) + 4 * Fintype.card ι * C₁' * a * (((L : ℝ) ^ (l + 1))⁻¹) ^ 2) :=
    prod_congr rfl fun l _ ↦ by ring
  rw [heq]
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have hden : 0 < (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by nlinarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haα (by positivity)) hden.le

namespace IsStepChartAtPlaquette

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B α₀ C₁' : ℝ}

/-- CMP 98 (131) (PDF p. 38) in the form `‖Q_j(U₀, ηA)‖ ≤ 2 Γ Lʲ η α₁` (the print: `< 2 Lʲ η α₁`),
and the first line of (150) (PDF p. 40), `Q_{j+1}(U₀, ηA) = Q(Ū₀ʲ, Q_j(U₀, ηA))`, at the carrier's
step and root averages, for a background with (52) on EVERY plaquette of the torus. `Γ = exp (4 d
C₁′ α₀ / (L (L² − 1)))` is taken at the threshold `α₀` of the one-step bundle (the print's `c₃`, PDF
p. 37), not at the (52) constant `a`: it does not tend to `1` as `a → 0`, where the print's factor
`e^{O(1)α₀}` (its `α₀` is the (52) constant) does. Not stated here: the second line of (150), (130),
(133)–(135) (the bound `C₂|A|²` of the remainder) and the analyticity of Proposition 4 (PDF p. 38).
The six constants are those of this statement.

**CMP 98 (131) along the levels from the plaquette bound (52), with the product of the level
factors independent of the depth** (the growth of Proposition 4's induction, (127)–(131), PDF
pp. 37–38, used by (154), PDF p. 41; ON THE PRINT'S ROUTE: no gauge, no logarithm of the
backgrounds, no smallness of their links; the level backgrounds are the root averages
`levelFieldN U m`, the print's `Ū₀ʲ`, `j = K - m`, at the rate `2 a (L^j η)²`, `η = L^{-K}`, that
Proposition 2 gives them on PDF p. 37, `norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`;
the print's sup norm). WEAKER THAN THE PRINT, said first: the new averages of `U` itself are its
root averages on the levels `m ≥ j` (`h0`, a premise here; supplied from (52) through the loops in
`exists_norm_towerNewCoordC_le_of_fine_plaquette`); `L^{K-m} Γ` in the place of the print's
`L^{K-m} e^{O(1) α₀}`, `Γ = exp (4 d C₁′ α₀ / (L (L² - 1)))` with the bundle's `α₀` (the print's
`c₃` of Proposition 3) and `C₁′` (the `C₁′` of (139), PDF p. 39, as `C₁′ L³`); the constants
depend on `L` and the algebra; the carrier's new average (CMP 109 (0.4) with the mean over its
contour family, where CMP 98 has (15) and one contour per block point); the volume condition
`2 ((2 d + 3) L + 1) ≤ L N` and `432 κ² a ≤ 1/3` of the carrier's Proposition 2. THE BINDERS:
`Γ` is a closed formula of `d`, `L`, `C₁′` and `α₀`, parameters of the bundle fixed before the
torus `N`, the depth `K`, the background `U`, the (52) constant `a ≤ α₀`, the level `j`, the
field `Z` and the radius `e`. For the step `S = stepNewAverageUnits F L` with
`IsStepChartAtPlaquette`, `0 ≤ C₁′`, `2 ≤ L`, `M₀ ≤ N`, a background `U` whose plaquettes are
within `a η²` of `1`, `0 ≤ a ≤ α₀`, `h0` from the level `j` on, a radius `ρ₁` on which
`log ∘ exp = id`, and `‖Z‖ ≤ e`, `‖Z‖ < ρ₁`, `8 (8 B / r²) L^{K-j} Γ e ≤ L²`,
`2 L^{K-j-1} Γ e ≤ r / 4`: at every level `m ∈ [j, K]` the bridge (150) at the root average of
level `m + 1` (for `m < K`), `exp ∘ log = id` at the values of level `m`,
`L² ‖z_m‖ ≤ L² (L^{K-m} Γ) e + 8 (8 B / r²) (L^{K-m} Γ)² e²` and `‖z_m‖ ≤ 2 (L^{K-m} Γ) e`. -/
theorem norm_towerNewCoordC_le_of_rate
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a : ℝ} (ha : 0 ≤ a)
    (hκ : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * a ≤ 1 / 3)
    (haα : a ≤ α₀)
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      a * (((L : ℝ) ^ K)⁻¹) ^ 2)
    {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {e : ℝ} (hZ : ‖Z‖ ≤ e)
    (hZρ : ‖Z‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
      Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * ((L : ℝ) ^ (K - (j + 1)) *
      Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) :
    (m < K → towerNewCoordC F U m Z = fun c ↦
      -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (expField (towerNewCoordC F U (m + 1) Z) *
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
        (stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) ∧
    (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A)) ∧
    (L : ℝ) ^ 2 * ‖towerNewCoordC F U m Z‖ ≤
      (L : ℝ) ^ 2 * ((L : ℝ) ^ (K - m) *
          Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e +
        8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m) *
          Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 * e ^ 2 ∧
    ‖towerNewCoordC F U m Z‖ ≤ 2 * ((L : ℝ) ^ (K - m) *
      Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e := by
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ,
      Γ = Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  rw [← hΓ] at h1 h2 ⊢
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun i ↦ 2 * a * (((L : ℝ) ^ i)⁻¹) ^ 2 := ⟨_, rfl⟩
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have he0 : 0 ≤ e := (norm_nonneg _).trans hZ
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ by
    simp only [hαdef]
    exact mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg _)
  have hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m := fun m hjm hmK ↦ by
    have h := norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_rate hL hN' ha hκ haα hU
      (m := m) (by omega) hmK
    simp only [hαdef]
    exact h
  have hprod : ∀ i, ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
      (L : ℝ) ^ (K - i) * Γ := fun i ↦ by
    have h := prod_levelFactor_le_of_rate (ι := ι) hL hC ha haα i K
    simp only [hαdef]
    rw [hΓ]
    exact h
  have h8 : (0 : ℝ) ≤ 8 * (8 * B / r ^ 2) := mul_nonneg (by norm_num) hK₂
  have h1' : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hprod j) h8) he0) h1
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
      e ≤ r / 4 :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hprod (j + 1)) (by norm_num : (0 : ℝ) ≤ 2)) he0) h2
  obtain ⟨H1, H2, H3, H4⟩ :=
    hS.norm_towerNewCoordC_le_of_plaquette hC hL hN U h0 α hα hρ₁ hZ hZρ h1' h2' hjm hmK
  have hΛ0 : 0 ≤ ∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
    prod_nonneg fun l _ ↦ add_nonneg hL0.le (mul_nonneg (by positivity)
      (mul_nonneg hC (hα0 (l + 1))))
  have hΛP := hprod m
  have hsq := pow_le_pow_left₀ hΛ0 hΛP 2
  have t1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hΛP (sq_nonneg (L : ℝ))) he0
  have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h8) (sq_nonneg e)
  have t3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hΛP (by norm_num : (0 : ℝ) ≤ 2)) he0
  exact ⟨H1, H2, by linarith, by linarith⟩

end IsStepChartAtPlaquette

end LatticeGauge
