/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteRate
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform

/-!
# The growth (131) along the levels from the plaquette bound (52) alone

ON THE PRINT'S ROUTE, AT THE ROOT-AVERAGE LEVEL BACKGROUNDS OF A FINE BACKGROUND WITH THE
PLAQUETTE BOUND (52): T. Bałaban, CMP 98 (1985) 17, Propositions 2 and 4 along the levels (PDF
pp. 26, 37–38), in the print's sup norm. The premise `h0` of
`IsStepChartAtPlaquette.norm_towerNewCoordC_le_of_rate` — the new averages of the background are
its root averages — is discharged from (52): the plaquettes of every level are within `2 a` of
`1` (`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`), so the loops of the double-contour
averages of every level are within the ball where `log` is `i` times the argument
(`norm_pathHolonomy_blockLoopWord_sub_one_lt`, `exists_ball_localLog_unitary`), and every
normaliser is `1` (`towerNewAverageUnits_toUnits_of_loops`). Not here: the column induction
(149)–(155), (156), (157).

* `towerNewAverageUnits_toUnits_of_fine_plaquette` — the new averages of a background with (52)
  are its root averages at every level, the threshold before the torus and the depth.
* `exists_norm_towerNewCoordC_le_of_fine_plaquette` — the growth (131) and the bridge (150) along
  the levels with no premise beyond (52) and the smallness of the field.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- CMP 98 (131) (PDF p. 38) in the form `‖Q_j(U₀, ηA)‖ ≤ 2 Γ Lʲ η α₁` (the print: `< 2 Lʲ η α₁`),
and the first line of (150) (PDF p. 40), `Q_{j+1}(U₀, ηA) = Q(Ū₀ʲ, Q_j(U₀, ηA))`, at the carrier's
step and root averages, for a background with (52) on EVERY plaquette of the torus.

**The new averages of a background with the plaquette bound (52) are its root averages at
every level** (CMP 98 (52), PDF p. 26, through Proposition 2 along the tower and the loops of the
double-contour average; the new average is the carrier's reading: the root average CMP 109 (0.4),
where CMP 98 has (15)). For `2 ≤ L` there is `a₀ > 0`, depending on `d`, `L` and the algebra, such
that for every choice of contours `F`, every torus with `2 ((2 d + 3) L + 1) ≤ L N`, every depth
`K`, every background `U` whose plaquettes are within `a η²` of `1`, `0 ≤ a ≤ a₀`, `η = L^{-K}`,
and every level `m ≤ K`, `towerNewAverageUnits F U (toUnits ∘ U) m = toUnits ∘ levelFieldN U m`. -/
theorem towerNewAverageUnits_toUnits_of_fine_plaquette {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ m, m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
        Unitary.toUnits ∘ levelFieldN A L N K U m := by
  obtain ⟨ρ, hρ, -, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨min (1 / (3 * (432 * κ ^ 2 + 1))) (ρ / (4 * (q + 1))), lt_min (by positivity)
    (by positivity), fun F N K _ hN U a ha haa₀ hU m hmK ↦ ?_⟩
  have ha₁ : a ≤ 1 / (3 * (432 * κ ^ 2 + 1)) := haa₀.trans (min_le_left _ _)
  have ha₂ : a ≤ ρ / (4 * (q + 1)) := haa₀.trans (min_le_right _ _)
  have hκa : 432 * κ ^ 2 * a ≤ 1 / 3 := by
    rw [le_div_iff₀ (by positivity)] at ha₁
    nlinarith
  have hκ' : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * a ≤
      1 / 3 := by
    rw [← hκ]
    exact hκa
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlev : ∀ i, i ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U i) p : unitary A) : A) - 1‖ ≤
        2 * a := fun i hiK p ↦ by
    refine (norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN ha hκ' hU hiK p).trans ?_
    have h1 : (L : ℝ) ^ (K - i) ≤ (L : ℝ) ^ K := pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : 0 < (L : ℝ) ^ K := by positivity
    have h3 : (L : ℝ) ^ (K - i) * ((L : ℝ) ^ K)⁻¹ ≤ 1 :=
      calc (L : ℝ) ^ (K - i) * ((L : ℝ) ^ K)⁻¹ ≤ (L : ℝ) ^ K * ((L : ℝ) ^ K)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := mul_inv_cancel₀ h2.ne'
    have h4 : 0 ≤ (L : ℝ) ^ (K - i) * ((L : ℝ) ^ K)⁻¹ := by positivity
    have h5 : ((L : ℝ) ^ (K - i) * ((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ h4 h3
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 2 * a)
    linarith
  have har : 2 * a < ρ / ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1) := by
    rw [← hq, lt_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ha₂
    nlinarith
  have hloops : ∀ j, 0 ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
        (torusBlockCenter L (towerSize L N j) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ := fun j _ hj c t ht ↦
    norm_pathHolonomy_blockLoopWord_sub_one_lt (by positivity) (hlev (j + 1) hj) har _ _ ht
  exact towerNewAverageUnits_toUnits_of_loops F U hρ harg hloops m (Nat.zero_le m) hmK

variable (A) in
/-- CMP 98 (131) (PDF p. 38) in the form `‖Q_j(U₀, ηA)‖ ≤ 2 Γ Lʲ η α₁` (the print: `< 2 Lʲ η α₁`),
and the first line of (150) (PDF p. 40), `Q_{j+1}(U₀, ηA) = Q(Ū₀ʲ, Q_j(U₀, ηA))`, at the carrier's
step and root averages, for a background with (52) on EVERY plaquette of the torus. `Γ = exp (4 d
C₁′ α₀ / (L (L² − 1)))` is taken at the threshold `α₀` of the one-step bundle (the print's `c₃`, PDF
p. 37), not at the (52) constant `a`: it does not tend to `1` as `a → 0`, where the print's factor
`e^{O(1)α₀}` (its `α₀` is the (52) constant) does. Not stated here: the second line of (150), (130),
(133)–(135) (the bound `C₂|A|²` of the remainder) and the analyticity of Proposition 4 (PDF p. 38).
The six constants are those of this statement.

**CMP 98 (131) and the bridge (150) along the levels from the plaquette bound (52) alone, with
the product of the level factors independent of the depth** (Propositions 2 and 4, PDF pp. 26,
37–38, used by (154), PDF p. 41; ON THE PRINT'S ROUTE: the level backgrounds are the root averages
`levelFieldN U m`, the print's `Ū₀ʲ`, `j = K - m`, at the rate `2 a (L^j η)²` of PDF p. 37; no
gauge, no logarithm of the backgrounds, no smallness of their links; the print's sup norm).
WEAKER THAN THE PRINT, said first: `L^{K-m} Γ` in the place of `L^{K-m} e^{O(1) α₀}`, with
`Γ = exp (4 d C₁′ α₀ / (L (L² - 1)))` and `α₀`, `C₁′` the constants of the one-step bundle (the
print's `c₃` of Proposition 3 and the `C₁′` of (139), PDF p. 39, as `C₁′ L³`); the constants
depend on `d`, `L` and the algebra (the print: on `d` and `L`); the coarse side `M₀ ≥ 4` with
`2 (R + 1) ≤ L M₀`, the volume `2 ((2 d + 3) L + 1) ≤ L N`; the carrier's new average (CMP 109 (0.4)
with the mean over its contour family, where CMP 98 has (15) and one contour per block point).
THE BINDERS: `r, B, α₀, C₁′, a₀, ρ₁` are chosen first (so `Γ` is fixed by `d`, `L`, `C₁′` and
`α₀`), then the threshold `M₀`, the torus `N`, the depth `K`, the background `U`, the (52)
constant `a ≤ a₀`, the level `j`, the field `Z` and the radius `e`. For every background `U` whose
plaquettes are within `a η²` of `1`, `η = L^{-K}`, and every field with `‖Z‖ ≤ e`, `‖Z‖ < ρ₁`,
`8 (8 B / r²) L^{K-j} Γ e ≤ L²`, `2 L^{K-j-1} Γ e ≤ r / 4`: the four conclusions of
`IsStepChartAtPlaquette.norm_towerNewCoordC_le_of_rate` at every level `m ∈ [j, K]`. -/
theorem exists_norm_towerNewCoordC_le_of_fine_plaquette [FiniteDimensional ℂ A] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (j : ℕ) (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (e : ℝ), ‖Z‖ ≤ e →
      ‖Z‖ < ρ₁ →
      8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
        Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4 →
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
            Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e +
          8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m) *
            Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 * e ^ 2 ∧
      ‖towerNewCoordC contourFamily U m Z‖ ≤ 2 * ((L : ℝ) ^ (K - m) *
        Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨a₁, ha₁, Hl⟩ := towerNewAverageUnits_toUnits_of_fine_plaquette (ι := ι) A hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', min (min α₀ a₁) (1 / (3 * (432 * κ ^ 2 + 1))),
    lt_min (lt_min hα₀ ha₁) (by positivity), ρ₁, hρ₁,
    fun M₀ hM₀ hM₀4 N K _ hN hN' U a ha haa₀ hU j Z e hZ hZρ h1 h2 m hjm hmK ↦ ?_⟩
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
  exact (H M₀ hM₀ hM₀4).norm_towerNewCoordC_le_of_rate hC₁' hL hN hN' U ha hκ' haα hU
    (fun i _ hi ↦ h0 i hi) hlog' hZ hZρ h1 h2 hjm hmK

end LatticeGauge
