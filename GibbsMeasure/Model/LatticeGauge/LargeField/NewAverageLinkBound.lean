/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageBound

/-!
# The link bound of the new averages from the bound of the field: CMP 98 (130), (131), (161)

T. Bałaban, CMP 98 (1985), 17, Proposition 4, (130)–(131), PDF pp. 39–40, and (161), PDF p. 42
("From Proposition 4, and especially from (131)"), as used for the premise of CMP 99a (1.71), PDF
p. 88 ("Using (130) and (1.69)"): if the field is `e^{iY}` with `‖Y‖ ≤ e` on the fine links (the
print's (1.69), `|A| < B₁(α₀+α₁)(L^jη)⁻¹`), the new average of level `n = K - m` is within
`O(e Lⁿ)` of the averaged background on every link.

* `exists_norm_towerNewAverage_twistField_sub_le_of_firstInequality`: at link-small backgrounds,
  the new average of level `m` of `exp (i Y) U` (the carrier's unitary `towerNewAverage`, and its
  units form `towerNewAverageUnits`) is within `8 e L^{K-m}` of `Ū^{K-m}(U)` on every link.
* `exists_norm_towerNewAverage_twistField_one_sub_one_le`: at the unit background, within
  `8 e L^{K-m}` of `1`: the link bound `ε` of the field of level `m` that the bound of the
  logarithm of the averaged contour variable
  (`exists_norm_localLog_specialUnitaryContourLieMean_le`) takes as its premise, here a
  consequence of the bound of the fine field.

**Weaker than the print, said first.** The bound of the field is asked on ALL fine links and the
conclusion holds on ALL links (the print: `|A| < α₁ (L^j η)⁻¹` on `B^j(Λ_j)` only); Hermitian
fields (the print's complexified `A` is owed); the contours `contourFamily` of CMP 109 (0.4); the
conclusion bounds `‖Ū̄ - Ū₀‖`, not the logarithm `Q_n` itself; the constants depend on `d`, `L` and
`A` (a reading of "O(1)"); the constant `8` in place of the print's `2` of (131) (the carrier's
(161) bound `4 Λ_m e` with `Λ_m ≤ 2 L^{K-m}`). The averaged contour variable of CMP 109 (0.11) is
defined on `SU(n)`-valued fields: the passage from this unitary bound to that object (the new
average as an `SU(n)`-valued field) is not composed here.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- Said first: AT LINK-SMALL BACKGROUNDS ONLY (the level backgrounds `exp (i Y_m)`, `Y_m`
Hermitian, `‖Y_m‖ ≤ r₀`, plaquettes at most `α_m`, growth `Λ_m ≤ 2 L^{K-m}`; at the flat
background `U₀ = 1`: `α_m = 0`, `Λ_m = L^{K-m}`); the print's backgrounds are all `U₀` with the
plaquette bound (52) of CMP 98, the regular-background form is owed. WEAKER THAN THE PRINT: the
bound of the field on ALL fine links and the conclusion on ALL links of every level (the print:
`B^j(Λ_j)`); Hermitian fields; the contours `contourFamily` of CMP 109 (0.4); the difference
`‖Ū̄ - Ū₀‖`, not its logarithm; the constant `8` in place of the print's `2`.

**CMP 98 (161) for the new averages, under the first inequality of CMP 99b (3.37)** (CMP 98 (130),
(131), PDF pp. 39–40; (161), PDF p. 42): for `L ≥ 2` and finite-dimensional `A` there are `r₀`,
`C₁′` (of the step of (0.4)), `ρ > 0` (a ball of the argument) and `c₀ > 0` such that for every
threshold `M₀`, torus `N ≥ M₀`, depth `K`, background `U` and level `i` with the loops of the
levels `m ∈ [i, K)` within `ρ / 2` and the level backgrounds as above, and every Hermitian field
`Y` with `‖Y‖ ≤ e` on every fine link and `e L^{K-i} ≤ c₀`, on every level `m ∈ [i, K]` the new
average in the units of `exp (i Y) U` is the carrier's unitary new average of the twisted field,
and the latter is within `8 e L^{K-m}` of `Ū^{K-m}(U)` on every link. BINDERS: the constants are
bound before `M₀`, `N`, `K`, `U`, `i`, `Y`, `e`, `m`, `b`. -/
theorem exists_norm_towerNewAverage_twistField_sub_le_of_firstInequality [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r₀ > (0 : ℝ), ∃ C₁' ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ c₀ > (0 : ℝ),
      ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ →
      ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ),
      (∀ m, i ≤ m → m < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1))
          (torusBlockCenter L (towerSize L N m) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ / 2) →
      ∀ (Yb : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (αp : ℕ → ℝ),
      (∀ m, i < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        Unitary.toUnits (levelFieldN A L N K U m l) = expField (Yb m) l ∧
          star (Yb m l) = Yb m l ∧ ‖Yb m l‖ ≤ r₀) →
      (∀ m, i < m → m ≤ K → 0 ≤ αp m) →
      (∀ m, i < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Yb m)) p : Aˣ) : A) - 1‖ ≤ αp m) →
      (∀ m, i ≤ m → m ≤ K →
        ∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1))) ≤
          2 * (L : ℝ) ^ (K - m)) →
      ∀ (Y : FineField ι A L N K) (e : ℝ), 0 ≤ e → (∀ l, ‖(Y l : A)‖ ≤ e) →
      e * (L : ℝ) ^ (K - i) ≤ c₀ →
      ∀ m, i ≤ m → m ≤ K →
        towerNewAverageUnits contourFamily U
            (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) m =
          Unitary.toUnits ∘ towerNewAverage contourFamily U (twistField U Y) m ∧
        ∀ b : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          ‖((towerNewAverage contourFamily U (twistField U Y) m b : unitary A) : A) -
              levelFieldN A L N K U m b‖ ≤ 8 * e * (L : ℝ) ^ (K - m) := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog₁⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨ρ, hρ, -, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨δ, hδ, -⟩ := exists_ball_norm_localLog_le_one_add ℂ A one_pos
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := by positivity
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℕ, ℓ = Fintype.card ι * L := ⟨_, rfl⟩
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L := by positivity
  obtain ⟨c₀, hc₀, hcK, hcr, hc1, hcρ, hcQ, -, hcρ₁⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧
      16 * (8 * B / r ^ 2) * c₀ ≤ (L : ℝ) ^ 2 ∧ c₀ ≤ r / 16 ∧ c₀ ≤ 1 / 4 ∧
      8 * (ℓ : ℝ) * c₀ < ρ ∧ 8 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * c₀ < ρ / 2 ∧
      8 * (ℓ : ℝ) * c₀ < δ ∧ c₀ < ρ₁ := by
    obtain ⟨m₀, hm₀, hm₀r, hm₀1, hm₀ρ, hm₀δ, hm₀ρ₁, hm₀L⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ r ∧
        m₀ ≤ 1 ∧ m₀ ≤ ρ ∧ m₀ ≤ δ ∧ m₀ ≤ ρ₁ ∧ m₀ ≤ (L : ℝ) ^ 2 :=
      ⟨min (min r 1) (min (min ρ δ) (min ρ₁ ((L : ℝ) ^ 2))),
        lt_min (lt_min hr one_pos) (lt_min (lt_min hρ hδ) (lt_min hρ₁ (by positivity))),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hD0 : 0 < 16 * (8 * B / r ^ 2 + ℓ + 2 * ((Fintype.card ι : ℝ) + 1) * L + 1) := by
      positivity
    obtain ⟨c, hc, hcD⟩ : ∃ c : ℝ, 0 < c ∧
        16 * (8 * B / r ^ 2 + ℓ + 2 * ((Fintype.card ι : ℝ) + 1) * L + 1) * c = m₀ :=
      ⟨m₀ / (16 * (8 * B / r ^ 2 + ℓ + 2 * ((Fintype.card ι : ℝ) + 1) * L + 1)),
        div_pos hm₀ hD0, by field_simp⟩
    have P1 := mul_nonneg hℓ0 hc.le
    have P2 := mul_nonneg hQ0 hc.le
    have P3 := mul_nonneg hK₂ hc.le
    refine ⟨c, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨r₀, hr₀, C₁', hC₁', ρ, hρ, c₀, hc₀, ?_⟩
  intro M₀ hM₀ hM₀4 N K _ hN U i hloops Yb αp hY hαp hp hΛ Y e he hYe hec m him hmK
  have hS := H M₀ hM₀ hM₀4
  have hℓc : ∀ n ∈ blockOffsets L, ∀ Γ ∈ contourFamily n, Γ.length ≤ ℓ := fun n hn Γ hΓ ↦ by
    rw [hℓdef]
    exact length_le_of_mem_contourFamily hn hΓ
  have hpow1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) := one_le_pow₀ (by linarith)
  have hee : e ≤ c₀ := by
    have := mul_le_mul_of_nonneg_left hpow1 he
    linarith
  have hΛe : ∀ j, i ≤ j → j ≤ K →
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤ 2 * c₀ := by
    intro j hj hjK
    have h1 := mul_le_mul_of_nonneg_right (hΛ j hj hjK) he
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega : K - j ≤ K - i))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he)
    linarith
  have h1' : ∀ j, i ≤ j → j ≤ K → 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤
        (L : ℝ) ^ 2 := by
    intro j hj hjK
    have := mul_le_mul_of_nonneg_left (hΛe j hj hjK)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂)
    linarith
  have h2' : ∀ j, i ≤ j → j ≤ K →
      2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤
        r / 4 := by
    intro j hj hjK
    rcases Nat.lt_or_ge j K with hjK' | hjK'
    · have := hΛe (j + 1) (by omega) hjK'
      linarith
    · rw [Ico_eq_empty_of_le (by omega), prod_empty]
      linarith
  have hs' : ∀ j, i ≤ j → j ≤ K →
      2 * (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤ 1 ∧
      (ℓ : ℝ) * (4 * (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e) <
        ρ ∧
      2 * ((Fintype.card ι : ℝ) + 1) * L *
        (4 * (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e) <
          ρ / 2 := by
    intro j hj hjK
    have h := hΛe j hj hjK
    have hl := mul_le_mul_of_nonneg_left h hℓ0
    have hq := mul_le_mul_of_nonneg_left h hQ0
    refine ⟨by linarith, by linarith, by linarith⟩
  have key := hS.norm_towerNewAverage_twistField_sub_le hC₁' hL hN U hρ harg hℓc hloops Yb αp
    hY hαp hp (fun x hx ↦ hlog₁ x (by rwa [Metric.mem_ball, dist_zero_right])) Y he hYe
    (hee.trans_lt hcρ₁) h1' h2' hs'
  obtain ⟨hD, hb⟩ := key m him hmK
  refine ⟨hD, fun b ↦ (hb b).trans ?_⟩
  have hαm := mul_le_mul_of_nonneg_left (hΛ m him hmK)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) he)
  linarith

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT: the bound of the field on ALL fine links and the conclusion on ALL links
(the print: `B^j(Λ_j)`); Hermitian fields; the contours `contourFamily` of CMP 109 (0.4); the
difference `‖Ū̄ - 1‖`, not its logarithm; the constant `8` in place of the print's `2`; the
`SU(n)`-valued form taken by the averaged contour variable (0.11) is not composed. **The link bound
of the new averages from the bound of the field, at the unit background** (CMP 98 (130), (131),
(161), PDF pp. 39–42; the premise of CMP 99a (1.71), PDF p. 88, "Using (130) and (1.69)"): for
`L ≥ 2` and finite-dimensional `A` there is `c₀ > 0` such that for every threshold `M₀`, torus
`N ≥ M₀`, depth `K` and level `i`, and every Hermitian field `Y` with `‖Y‖ ≤ e` on every fine link
and `e L^{K-i} ≤ c₀`, on every level `m ∈ [i, K]` the new average in the units of `exp (i Y)` is
the unitary new average of `exp (i Y)` at the unit background, and the latter is within
`8 e L^{K-m}` of `1` on every link. BINDERS: `c₀` before `M₀`, `N`, `K`, `i`, `Y`, `e`, `m`, `b`. -/
theorem exists_norm_towerNewAverage_twistField_one_sub_one_le [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ c₀ > (0 : ℝ), ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ →
      ∀ (N K : ℕ) [NeZero N], M₀ ≤ N → ∀ (i : ℕ) (Y : FineField ι A L N K) (e : ℝ), 0 ≤ e →
      (∀ l, ‖(Y l : A)‖ ≤ e) → e * (L : ℝ) ^ (K - i) ≤ c₀ →
      ∀ m, i ≤ m → m ≤ K →
        towerNewAverageUnits contourFamily 1 (expField (fun l ↦ (Y l : A))) m =
          Unitary.toUnits ∘ towerNewAverage contourFamily 1 (twistField 1 Y) m ∧
        ∀ b : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          ‖((towerNewAverage contourFamily 1 (twistField 1 Y) m b : unitary A) : A) - 1‖ ≤
            8 * e * (L : ℝ) ^ (K - m) := by
  obtain ⟨r₀, hr₀, C₁', -, ρ, hρ, c₀, hc₀, H⟩ :=
    exists_norm_towerNewAverage_twistField_sub_le_of_firstInequality (ι := ι) (A := A) hL
  refine ⟨c₀, hc₀, ?_⟩
  intro M₀ hM₀ hM₀4 N K _ hN i Y e he hYe hec m him hmK
  have hloops : ∀ m, i ≤ m → m < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
        (levelFieldN A L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m + 1))
        (torusBlockCenter L (towerSize L N m) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ / 2 := by
    intro m' _ _ c t _
    have h1 : pathHolonomy (Pi.single · 1)
        (levelFieldN A L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m' + 1))
        (torusBlockCenter L (towerSize L N m') c.site) (blockLoopWord L c.dir t.2.1 t.2.2) = 1 := by
      rw [levelFieldN_one]
      exact pathHolonomy_one _ _ _
    rw [h1]
    simpa using half_pos hρ
  obtain ⟨hD, hb⟩ := H M₀ hM₀ hM₀4 N K hN 1 i hloops (fun _ ↦ 0) (fun _ ↦ 0)
    (fun m' _ _ l ↦ ⟨by simp [levelFieldN_one, expField_zero], by simp, by simp [hr₀.le]⟩)
    (fun _ _ _ ↦ le_rfl)
    (fun m' _ _ p ↦ by simp [expField_zero, plaquetteHolonomy_eq_pathHolonomy, pathHolonomy_one])
    (fun m' _ _ ↦ by
      simp only [mul_zero, add_zero, prod_const, Nat.card_Ico]
      linarith [pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) (K - m')])
    Y e he hYe hec m him hmK
  have hU1 : expField (fun l ↦ (Y l : A)) *
      (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)) =
      expField (fun l ↦ (Y l : A)) := by
    funext l
    simp
  rw [hU1] at hD
  refine ⟨hD, fun b ↦ ?_⟩
  simpa [levelFieldN_one] using hb b

end LatticeGauge
