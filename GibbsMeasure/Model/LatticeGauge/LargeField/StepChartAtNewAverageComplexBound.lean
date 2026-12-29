/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageBound

/-!
# The bound on `B_n` at a complex field, in the units

Said first, what of CMP 99b p. 406 this does NOT have: the averages are not shown ANALYTIC in the
field (the first clause of the sentence: "analytic functions of `A` on configurations satisfying the
first inequality in (3.37)"); the bound on the field is asked on ALL fine links and the conclusion
is given on ALL links of every level (the print: `|A| < α₁ (L^j η)⁻¹` on `B^j(Λ_j)`); AT LINK-SMALL
BACKGROUNDS ONLY, as the Hermitian form; the averages are the carrier's NEW averages in the units
(`towerNewAverageUnits`, CMP 98 (89)–(91)) over the contours `contourFamily` of CMP 109 (0.4), and
`B_n` is the chart `towerNewCoordC` (a READING of the print's `Ũ′ⁿ = exp i B_n`); the root
averages `levelFieldN` of the Hermitian form are defined for unitary fields only and are not used.

T. Bałaban, CMP 99b (1985), p. 406 (PDF p. 406, the field `A` with values in the complexified
algebra, PDF p. 396): "By Proposition 6 [5] the averages `Ũ′ⁿ`, `n = j-1, …, 0`, are analytic
functions of `A` on configurations satisfying the first inequality in (3.37), i.e.
`|A| < α₁ (L^j η)⁻¹` on `B^j(Λ_j)`. Denoting `Ũ′ⁿ = exp iB_n`, we have `|B_n| < O(1) α₁ Lⁿ ξ`,
`ξ = L^{-j}`". The sentence asks nothing of the imaginary part beyond the bound on `|A|`.

* `exists_norm_towerNewAverageUnits_expField_sub_le_of_firstInequality`: at a field `Z` with values
  in `A` (no self-adjointness), at every level and link, the new average in the units of
  `exp (i Z) U` is `exp (i B_n) Ū`, `‖B_n‖ ≤ C e L^{K-m}`, and the move is at most `C e L^{K-m}`;
  through the chart of the step at the level of each link
  (`IsStepChartAt.norm_towerNewCoordC_apply_le_of_cone_of_local`), which takes complex fields.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- Said first, what of CMP 99b p. 406 it does NOT have: the averages are not shown ANALYTIC in the
field (the first clause of the sentence); the bound on the field is asked on ALL fine links and the
conclusion is given on ALL links of every level (the print: `|A| < α₁ (L^j η)⁻¹` on `B^j(Λ_j)`);
AT LINK-SMALL BACKGROUNDS ONLY, as the Hermitian form (`Ū^{K-m}(U) = exp (i Y_m)`, `Y_m` Hermitian,
`‖Y_m‖ ≤ r₀`, plaquettes at most `α_m` with growth `Λ_m ≤ 2 L^{K-m}`; the print's backgrounds are
all `U₀` with the plaquette bound (52) of CMP 98); `e = sup ‖Z‖` in place of `α₁ ξ` and the level
`m` in place of `n = K - m`; the averages are the carrier's NEW averages in the units over the
contours `contourFamily` of CMP 109 (0.4) and `B_n` is `towerNewCoordC` (a READING); the constants
depend on `d`, `L` and the algebra `A` (a READING of "O(1)").

**The bound on `B_n` at a COMPLEX field** (CMP 99b p. 406, the field with values in the
complexified algebra, p. 396; by the chart of the step, CMP 98 (127)–(131) and (159)–(163)): for
`L ≥ 2` and finite-dimensional `A` there are `r₀`, `C₁′` (of the bundle of the step (0.4)), `ρ > 0`
(a ball of the argument), `c₀ > 0` and `C ≥ 0` such that for every threshold `M₀`, torus
`N ≥ M₀`, depth `K`, background `U` and level `i` with the loops of the levels `m ∈ [i, K)` within
`ρ / 2` and the level backgrounds as above, and every field `Z` with values in `A` with `‖Z‖ ≤ e`
on every fine link and `e L^{K-i} ≤ c₀`: at every level `m ∈ [i, K]` and link `b`, the new
average in the units of `exp (i Z) U` is `exp (i B_n(b)) Ū^{K-m}(U)_b` with
`B_n = towerNewCoordC contourFamily U m Z`, `‖B_n(b)‖ ≤ C e L^{K-m}`, and it is within
`C e L^{K-m}` of `Ū^{K-m}(U)_b`. BINDERS: as
`exists_norm_levelFieldN_twistField_sub_le_of_firstInequality`, the Hermitian `Y` replaced by `Z`;
`C = 8`. -/
theorem exists_norm_towerNewAverageUnits_expField_sub_le_of_firstInequality
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r₀ > (0 : ℝ), ∃ C₁' ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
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
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (e : ℝ), 0 ≤ e →
      (∀ l, ‖Z l‖ ≤ e) → e * (L : ℝ) ^ (K - i) ≤ c₀ →
      ∀ m, i ≤ m → m ≤ K → ∀ b : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        (towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m b : A) =
            exp (I • towerNewCoordC contourFamily U m Z b) * levelFieldN A L N K U m b ∧
        ‖towerNewCoordC contourFamily U m Z b‖ ≤ C * e * (L : ℝ) ^ (K - m) ∧
        ‖(towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m b : A) -
            levelFieldN A L N K U m b‖ ≤ C * e * (L : ℝ) ^ (K - m) := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog₁⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨ρ, hρ, -, harg⟩ := exists_ball_localLog_unitary A
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := by positivity
  obtain ⟨c₀, hc₀, hcK, hcr, hc1, hcρ₁⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧
      16 * (8 * B / r ^ 2) * c₀ ≤ (L : ℝ) ^ 2 ∧ c₀ ≤ r / 16 ∧ c₀ ≤ 1 / 4 ∧ c₀ < ρ₁ := by
    obtain ⟨m₀, hm₀, hm₀r, hm₀1, hm₀ρ₁, hm₀L⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ r ∧ m₀ ≤ 1 ∧
        m₀ ≤ ρ₁ ∧ m₀ ≤ (L : ℝ) ^ 2 :=
      ⟨min (min r 1) (min ρ₁ ((L : ℝ) ^ 2)),
        lt_min (lt_min hr one_pos) (lt_min hρ₁ (by positivity)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have hD0 : 0 < 16 * (8 * B / r ^ 2 + 1) := by positivity
    obtain ⟨c, hc, hcD⟩ : ∃ c : ℝ, 0 < c ∧ 16 * (8 * B / r ^ 2 + 1) * c = m₀ :=
      ⟨m₀ / (16 * (8 * B / r ^ 2 + 1)), div_pos hm₀ hD0, by field_simp⟩
    have P3 := mul_nonneg hK₂ hc.le
    refine ⟨c, hc, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨r₀, hr₀, C₁', hC₁', ρ, hρ, c₀, hc₀, 8, by norm_num, ?_⟩
  intro M₀ hM₀ hM₀4 N K _ hN U i hloops Yb αp hY hαp hp hΛ Z e he hZe hec m him hmK b
  have hS := H M₀ hM₀ hM₀4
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
  have h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤
        (L : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hΛe m him hmK)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂)
    linarith
  have h2 : 2 * (∏ l ∈ Ico (m + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) *
      e ≤ r / 4 := by
    rcases Nat.lt_or_ge m K with hmK' | hmK'
    · have := hΛe (m + 1) (by omega) hmK'
      linarith
    · rw [Ico_eq_empty_of_le (by omega), prod_empty]
      linarith
  -- the new averages of the background on the cone of `b`, then the chart at `b`
  have h0 := hS.towerNewAverageUnits_toUnits_apply_of_cone hN U hρ harg b
    (fun i' hi' hi'K c' _ t ht ↦ (hloops i' (by omega) hi'K c' t ht).trans (half_lt_self hρ))
  obtain ⟨-, hexp, -, hz⟩ := hS.norm_towerNewCoordC_apply_le_of_cone_of_local hC₁' hL hN U b h0
    Yb αp (fun m' hm' hm'K l _ ↦ hY m' (by omega) hm'K l)
    (fun m' hm' hm'K ↦ hαp m' (by omega) hm'K) (fun m' hm' hm'K p _ ↦ hp m' (by omega) hm'K p)
    (fun x hx ↦ hlog₁ x (by rwa [Metric.mem_ball, dist_zero_right])) Z he
    (fun l _ _ ↦ ⟨hZe l, (hZe l).trans_lt (hee.trans_lt hcρ₁)⟩) h1 h2 le_rfl hmK b
    ⟨Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩
  -- `i B_n` is the logarithm of the relative average
  have hBn : I • towerNewCoordC contourFamily U m Z b =
      localLog ℂ A ((towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U))
        m b : A) * (((levelFieldN A L N K U m b)⁻¹ : unitary A) : A)) := by
    simp only [towerNewCoordC, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  have hzn : ‖localLog ℂ A ((towerNewAverageUnits contourFamily U
        (expField Z * (Unitary.toUnits ∘ U)) m b : A) *
        (((levelFieldN A L N K U m b)⁻¹ : unitary A) : A))‖ =
      ‖towerNewCoordC contourFamily U m Z b‖ := by
    simp only [towerNewCoordC, norm_neg, norm_smul, Complex.norm_I, one_mul]
  have hid : (towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m b :
      A) = exp (I • towerNewCoordC contourFamily U m Z b) * levelFieldN A L N K U m b := by
    rw [hBn, hexp, mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, mul_one]
  have hx1 : (towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m b :
      A) - levelFieldN A L N K U m b =
      ((towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m b : A) *
        (((levelFieldN A L N K U m b)⁻¹ : unitary A) : A) - 1) *
        ((levelFieldN A L N K U m b : unitary A) : A) := by
    rw [sub_mul, one_mul, mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
      mul_one]
  have hΛm := mul_le_mul_of_nonneg_right (hΛ m him hmK) he
  have hΛm' := hΛe m him hmK
  have hp0 : 0 ≤ e * (L : ℝ) ^ (K - m) := mul_nonneg he (by positivity)
  have hmove : ‖(towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m b :
      A) - levelFieldN A L N K U m b‖ ≤ 2 * ‖towerNewCoordC contourFamily U m Z b‖ := by
    rw [hx1, CStarRing.norm_mul_coe_unitary, ← hexp, ← hzn]
    exact norm_exp_sub_one_le_two_mul (by rw [hzn]; linarith)
  refine ⟨hid, by linarith, hmove.trans (by linarith)⟩

end LatticeGauge
