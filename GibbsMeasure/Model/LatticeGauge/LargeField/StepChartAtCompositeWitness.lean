/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeColumn
public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairPureGauge
public import GibbsMeasure.Model.LatticeGauge.TowerStep
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare

/-!
# Inhabitants of the level hypothesis of the composite T2-1′ and T2-5′

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (127)–(133), (149), (153)–(156) (extract D l.147–221,
l.329–375). The composite statements `exists_norm_towerNewCoordC_le` and
`exists_sum_norm_fderiv_towerNewCoordC_le` take as a hypothesis that the level backgrounds of `U`
are `exp (i Y_m)` with `Y_m` Hermitian, `‖Y_m‖ ≤ r₀` and plaquettes within `α_m` of `1`. Here the
hypothesis is met at explicit backgrounds, the statements are applied there, and their conclusions
hold for every fluctuation of norm at most an explicit `s > 0`, one of them non-zero.

* `exists_norm_towerNewCoordC_le_of_one`, `exists_sum_norm_fderiv_towerNewCoordC_le_of_one`: the
  flat background `U = 1`, `Y = 0`, `α = 0`.
* `exists_norm_towerNewCoordC_le_of_pureGauge`: a tower that is not `1`, the pure gauge
  `U = u 1 u⁻¹` with `u(x) = exp (i θ(x) H)`; its level backgrounds are the pure gauges of the
  restricted gauge transformations, `Y_m(l) = arg u_m(l₋) − arg u_m(l₊)`, every plaquette is `1`
  (`α = 0`), and the finest one is `Y_K(l) = (θ(l₋) − θ(l₊)) H`, non-zero where `θ` jumps and
  `H ≠ 0` (`pureGauge_apply_ne_zero`).

THE SCALES (extract D l.149, `U₁ = e^{iηA}`, `|A| < α₁`, `η = L^{-K}`): the fluctuation `Z` of the
finest level is the print's `ηA`, the radius `e` is `ηα₁`, and `Λ_m = L^{K-m} P_m` with
`P_m = ∏ (1 + 2 d C₁′ α_{l+1} / L)`; after this rescaling the bounds are the print's (130), (131)
and the column form of (149), uniformly in the depth when `∑ α` is bounded
(`prod_add_le_pow_card_mul_exp`). NOT SHOWN HERE: a level plaquette `≠ 1` (`α > 0`); a
non-abelian background; the remainder `C₁′ α Q″` at `0 < α`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **A smallness premise at an explicit radius**: for `1 ≤ L`, `a ≤ K`, `0 ≤ c` and
`0 ≤ s ≤ t / ((c + 1) L^K)`, `c L^a s ≤ t`. -/
theorem mul_pow_mul_le_of_le_div {L c s t : ℝ} (hL : 1 ≤ L) {a K : ℕ} (ha : a ≤ K) (hc : 0 ≤ c)
    (hs0 : 0 ≤ s) (hs : s ≤ t / ((c + 1) * L ^ K)) : c * L ^ a * s ≤ t := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hLK : 0 < (c + 1) * L ^ K := mul_pos (by linarith) (pow_pos (by linarith) K)
  have h1 : L ^ a ≤ L ^ K := pow_le_pow_right₀ hL ha
  have h2 : s * ((c + 1) * L ^ K) ≤ t := (le_div_iff₀ hLK).1 hs
  have h3 : c * L ^ a ≤ (c + 1) * L ^ K :=
    mul_le_mul (by linarith) h1 (pow_nonneg hL0 a) (by linarith)
  calc c * L ^ a * s ≤ (c + 1) * L ^ K * s := mul_le_mul_of_nonneg_right h3 hs0
    _ = s * ((c + 1) * L ^ K) := by ring
    _ ≤ t := h2

/-- **The radius of the composite premises at a flat level factor**: for `1 ≤ L`, `ρ₁, r > 0` and
`c₁, c₃ ≥ 0` there is `s ∈ (0, ρ₁ / 2]` such that every `0 ≤ s′ ≤ s` has `c₁ L^{K-j} s′ ≤ L²`,
`2 L^{K-(j+1)} s′ ≤ r / 4` and `c₃ L^{K-(j+1)} s′ ≤ 1` (the premises `h1`, `h2`, `h3` of the
composite statements at `Λ_m = L^{K-m}`). -/
theorem exists_radius_mul_pow_mul_le {L : ℝ} (hL : 1 ≤ L) (K j : ℕ) {ρ₁ c₁ c₃ r : ℝ}
    (hρ₁ : 0 < ρ₁) (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃) (hr : 0 < r) :
    ∃ s > 0, s ≤ ρ₁ / 2 ∧ ∀ s', 0 ≤ s' → s' ≤ s →
      c₁ * L ^ (K - j) * s' ≤ L ^ 2 ∧ 2 * L ^ (K - (j + 1)) * s' ≤ r / 4 ∧
        c₃ * L ^ (K - (j + 1)) * s' ≤ 1 := by
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < L ^ K := pow_pos hL0 K
  refine ⟨min (ρ₁ / 2) (min (L ^ 2 / ((c₁ + 1) * L ^ K))
    (min (r / 4 / ((2 + 1) * L ^ K)) (1 / ((c₃ + 1) * L ^ K)))),
    lt_min (by linarith) (lt_min (div_pos (pow_pos hL0 2) (mul_pos (by linarith) hK0))
      (lt_min (div_pos (by linarith) (mul_pos (by norm_num) hK0))
        (div_pos one_pos (mul_pos (by linarith) hK0)))), min_le_left _ _,
    fun s' hs0 hs' ↦ ⟨?_, ?_, ?_⟩⟩
  · exact mul_pow_mul_le_of_le_div hL (Nat.sub_le K j) hc₁ hs0
      (hs'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact mul_pow_mul_le_of_le_div hL (Nat.sub_le K (j + 1)) (by norm_num) hs0
      (hs'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  · exact mul_pow_mul_le_of_le_div hL (Nat.sub_le K (j + 1)) hc₃ hs0
      (hs'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))

/-- **A non-zero field of every size**: on a nonempty set of directions and a nontrivial algebra,
the constant field `s • 1` is non-zero and has norm at most `s`. -/
theorem exists_field_ne_zero_norm_le [Nontrivial A] [Nonempty ι] (M : ℕ) [NeZero M] {s : ℝ}
    (hs : 0 < s) :
    ∃ Z : LatticeLink (ι → ZMod M) ι → A, Z ≠ 0 ∧ ‖Z‖ ≤ s := by
  refine ⟨fun _ ↦ (s : ℂ) • (1 : A), fun h ↦ ?_, (pi_norm_le_iff_of_nonneg hs.le).2 fun _ ↦ ?_⟩
  · have h1 := congrFun h ⟨0, Classical.arbitrary ι⟩
    simp only [Pi.zero_apply, smul_eq_zero, Complex.ofReal_eq_zero, one_ne_zero, or_false] at h1
    exact hs.ne' h1
  · rw [norm_smul, norm_one, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_one]

/-- **The loops of a level are near `1` when its plaquettes are `1`**
(`norm_pathHolonomy_blockLoopWord_sub_one_lt` at `a₀ = 0`): for every background `U` whose
plaquettes of level `i + 1` are within `0` of `1`. -/
theorem norm_pathHolonomy_levelFieldN_sub_one_lt_of_plaquette_eq_one {L N K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (hpl : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1)) p :
      unitary A) : A) - 1‖ ≤ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
      (torusBlockCenter L (towerSize L N i) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
        unitary A) : A) - 1‖ < ρ :=
  norm_pathHolonomy_blockLoopWord_sub_one_lt le_rfl hpl (by positivity) _ _ ht


/-- **The pure gauge of `1` by exponentials of one Hermitian direction, at every level** (AT
LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds
are all `V₀` with the plaquette bound (109); the regular-background form is owed — here the
backgrounds are pure gauges). Let `u(x) = exp (i θ(x) H)` with `|θ(x)| ‖H‖ ≤ τ ≤ 1` and
`U = u 1 u⁻¹`. For every level `m ≤ K`, with `Y_m(l) = arg u_m(l₋) − arg u_m(l₊)`, `u_m` the
restricted gauge transformation (`levelGaugeN`): the averaged field of level `m` is `exp (i Y_m)`,
`Y_m` is Hermitian with `‖Y_m‖ ≤ 2 τ`, and every plaquette of `exp (i Y_m)` and of the level `m` of
`U` is `1`; at the finest level `Y_K(l) = (θ(l₋) − θ(l₊)) H`. -/
theorem levelFieldN_pureGauge {L N K : ℕ} [NeZero L] [NeZero N] (H : selfAdjoint A)
    (θ : (ι → ZMod (towerSize L N K)) → ℝ) {τ : ℝ} (hτ1 : τ ≤ 1)
    (hθ : ∀ x, |θ x| * ‖(H : A)‖ ≤ τ) (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (hu : ∀ x, u x = selfAdjoint.expUnitary (θ x • H))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hU : U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A)
    (hY : ∀ m l, Y m l = (Unitary.argSelfAdjoint (levelGaugeN A L N K u m l.site) : A) -
      (Unitary.argSelfAdjoint (levelGaugeN A L N K u m (l.target (Pi.single · 1))) : A)) :
    (∀ m, m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ 2 * τ ∧
      (∀ p, plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p = 1) ∧
      ∀ p, plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p = 1) ∧
    ∀ l, Y K l = (((θ l.site - θ (l.target (Pi.single · 1)) : ℝ)) : ℂ) • (H : A) := by
  have hτ0 : 0 ≤ τ := by
    obtain ⟨x⟩ : Nonempty (ι → ZMod (towerSize L N K)) := ⟨0⟩
    exact (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans (hθ x)
  have harg : ∀ t : ℝ, |t| * ‖(H : A)‖ ≤ τ →
      (Unitary.argSelfAdjoint (selfAdjoint.expUnitary (t • H)) : A) = t • (H : A) := by
    intro t ht
    have hn : ‖t • H‖ < Real.pi := by
      rw [norm_smul, Real.norm_eq_abs]
      have e : ‖H‖ = ‖(H : A)‖ := rfl
      rw [e]
      linarith [Real.pi_gt_three]
    rw [_root_.argSelfAdjoint_expUnitary hn, selfAdjoint.val_smul]
  have hv : ∀ m, m ≤ K → ∀ z, ∃ t : ℝ, |t| * ‖(H : A)‖ ≤ τ ∧
      levelGaugeN A L N K u m z = selfAdjoint.expUnitary (t • H) := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self => exact fun z ↦ ⟨θ z, hθ z, by rw [levelGaugeN_self, hu]⟩
    | of_succ m hmK ih =>
      intro z
      obtain ⟨t, ht, hzt⟩ := ih (torusBlockCenter L (towerSize L N m) z)
      exact ⟨t, ht, by rw [levelGaugeN_succ u hmK, hzt]⟩
  have ha : ∀ m, m ≤ K → ∀ z, ∃ t : ℝ, |t| * ‖(H : A)‖ ≤ τ ∧
      (Unitary.argSelfAdjoint (levelGaugeN A L N K u m z) : A) = t • (H : A) ∧
      levelGaugeN A L N K u m z = selfAdjoint.expUnitary (t • H) := fun m hm z ↦ by
    obtain ⟨t, ht, hzt⟩ := hv m hm z
    exact ⟨t, ht, by rw [hzt, harg t ht], hzt⟩
  have hplU : ∀ m, m ≤ K → ∀ p,
      plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p = 1 := fun m hm p ↦ by
    rw [hU, levelFieldN_gaugeTransform u 1 hm, levelFieldN_one, plaquetteHolonomy_gaugeTransform]
    simp [plaquetteHolonomy, squareHolonomy]
  have hlev : ∀ m, m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) := by
    intro m hm
    funext l
    refine Units.ext ?_
    obtain ⟨t₁, -, ha₁, hg₁⟩ := ha m hm l.site
    obtain ⟨t₂, -, ha₂, hg₂⟩ := ha m hm (l.target (Pi.single · 1))
    have hc : Commute ((t₁ • H - t₂ • H : selfAdjoint A) : A) ((t₂ • H : selfAdjoint A) : A) := by
      simp only [AddSubgroup.coe_sub, selfAdjoint.val_smul]
      exact (((Commute.refl (H : A)).smul_left t₁).smul_right t₂).sub_left
        (((Commute.refl (H : A)).smul_left t₂).smul_right t₂)
    have key : selfAdjoint.expUnitary (t₁ • H) * (selfAdjoint.expUnitary (t₂ • H))⁻¹ =
        selfAdjoint.expUnitary (t₁ • H - t₂ • H) := by
      have h := Commute.expUnitary_add hc
      rw [sub_add_cancel] at h
      rw [h, mul_inv_cancel_right]
    rw [Function.comp_apply, Unitary.val_toUnits_apply, hU, levelFieldN_gaugeTransform u 1 hm,
      levelFieldN_one, gaugeTransform_apply, Pi.one_apply, mul_one, hg₁, hg₂, key,
      selfAdjoint.expUnitary_coe, coe_expField, hY m l, ha₁, ha₂, AddSubgroup.coe_sub,
      selfAdjoint.val_smul, selfAdjoint.val_smul]
  refine ⟨fun m hm ↦ ⟨hlev m hm, ?_, ?_, fun p ↦ ?_, hplU m hm⟩, fun l ↦ ?_⟩
  · funext l
    rw [fieldStar_apply, hY m l, star_sub, selfAdjoint.star_val_eq, selfAdjoint.star_val_eq]
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun l ↦ ?_
    obtain ⟨t₁, ht₁, ha₁, -⟩ := ha m hm l.site
    obtain ⟨t₂, ht₂, ha₂, -⟩ := ha m hm (l.target (Pi.single · 1))
    rw [hY m l, ha₁, ha₂]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  · rw [← hlev m hm, hU, levelFieldN_gaugeTransform u 1 hm, levelFieldN_one, map_gaugeTransform,
      plaquetteHolonomy_gaugeTransform]
    simp [plaquetteHolonomy, squareHolonomy]
  · rw [hY K l, levelGaugeN_self, hu, hu, harg _ (hθ _), harg _ (hθ _), Complex.coe_smul,
      sub_smul]

variable (A) in
/-- **The composite T2-1′ applied at the flat background with a non-zero fluctuation** (CMP 98
(127)–(133), (150), extract D l.147–221, on the print's contours `contourFamily`, CMP 109 (0.4);
AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed —
here `U = 1`, `Y = 0`, `α = 0`). WEAKER THAN THE PRINT: as `exists_norm_towerNewCoordC_le`, at the
flat background only (`Λ_m = L^{K-m}`). A WITNESS of the level hypothesis of
`exists_norm_towerNewCoordC_le`, which it applies: Lean checks that `U = 1` meets the loop
hypothesis and the level hypothesis, and the conclusions hold for every `Z` with `‖Z‖ ≤ s`, `s > 0`
explicit, one of them non-zero. BINDERS: `r, B` (those of the instance) before the threshold
`M₀`, the torus `N` and the depth `K`; then the level `j`, the radius `s` and `Z`. DOES NOT SHOW:
a background other than `1`; a level factor other than `L`. For finite-dimensional nontrivial `A`
and `2 ≤ L`, at every level `m ∈ [j, K]`: the bridge (150) at `Y = 0` (for `m < K`),
`‖z_m‖ ≤ 2 L^{K-m} ‖Z‖` ((131)) and `‖z_m − b_m‖ ≤ 2 (8 B / r²) (L^{K-m})² ‖Z‖²` for every
chain `b` of the level linear parts ((130)). -/
theorem exists_norm_towerNewCoordC_le_of_one [FiniteDimensional ℂ A] [Nontrivial A] [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ j : ℕ, ∃ s > 0, (∃ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, Z ≠ 0 ∧ ‖Z‖ ≤ s) ∧
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ ≤ s → ∀ m, j ≤ m → m ≤ K →
        (m < K → towerNewCoordC contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m Z =
          stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m) 0
            (towerNewCoordC contourFamily 1 (m + 1) Z)) ∧
        ‖towerNewCoordC contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m Z‖ ≤
          2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
        ∀ b : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A, b K = Z →
          (∀ m', j ≤ m' → m' < K → b m' =
            fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m') 0) 0
              (b (m' + 1))) →
          ‖towerNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m Z - b m‖ ≤
            2 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m)) ^ 2 * ‖Z‖ ^ 2 := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', -, ρ₁, hρ₁, Hc⟩ :=
    exists_norm_towerNewCoordC_le (ι := ι) A hL
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_localLog_coe_unitary A)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg r)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine ⟨r, hr, B, hB, fun M₀ hM₀ hM₀4 N K _ hN j ↦ ?_⟩
  obtain ⟨s, hs, hsρ, hsm⟩ := exists_radius_mul_pow_mul_le hL1 K j hρ₁
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂) le_rfl hr
  refine ⟨s, hs, exists_field_ne_zero_norm_le (towerSize L N K) hs, fun Z hZ m hjm hmK ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := hsm ‖Z‖ (norm_nonneg Z) hZ
  have hZρ : ‖Z‖ < ρ₁ := by linarith
  have hargρ : ∀ w : unitary A, ‖(w : A) - 1‖ < ρ →
      localLog ℂ A w = I • (Unitary.argSelfAdjoint w : A) :=
    fun w hw ↦ hball (w : A) (by rwa [Metric.mem_ball, dist_eq_norm]) w rfl
  have hpl : ∀ i, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (i + 1))) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1)) p : unitary A) :
          A) - 1‖ ≤ 0 := fun i p ↦ by
    rw [levelFieldN_one]
    simp [plaquetteHolonomy, squareHolonomy]
  have hY0 : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m =
        expField (0 : LatticeLink (ι → ZMod (towerSize L N m)) ι → A) ∧
      fieldStar (0 : LatticeLink (ι → ZMod (towerSize L N m)) ι → A) = 0 ∧
      ‖(0 : LatticeLink (ι → ZMod (towerSize L N m)) ι → A)‖ ≤ r₀ ∧ (0 : ℝ) ≤ 0 ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1)
          (expField (0 : LatticeLink (ι → ZMod (towerSize L N m)) ι → A)) p : Aˣ) : A) - 1‖ ≤ 0 :=
    fun m _ _ ↦ ⟨by rw [levelFieldN_one, expField_zero]; funext l; simp,
      by funext l; simp [fieldStar_apply], by simp [hr₀.le], le_rfl,
      fun p ↦ by simp [expField_zero, plaquetteHolonomy, squareHolonomy]⟩
  have g := Hc M₀ hM₀ hM₀4 N K hN 1 ρ hρ hargρ j
    (fun i _ _ c t ht ↦
      norm_pathHolonomy_levelFieldN_sub_one_lt_of_plaquette_eq_one 1 (hpl i) hρ c ht)
    (fun m ↦ (0 : LatticeLink (ι → ZMod (towerSize L N m)) ι → A)) (fun _ ↦ 0) hY0 Z ‖Z‖ le_rfl
    hZρ (by simpa only [mul_zero, add_zero, prod_const, Nat.card_Ico] using h1)
    (by simpa only [mul_zero, add_zero, prod_const, Nat.card_Ico] using h2) m hjm hmK
  simp only [mul_zero, add_zero, prod_const, Nat.card_Ico] at g
  exact g

variable (A) in
/-- **The composite T2-5′ in column form applied at the flat background with a non-zero
fluctuation** (CMP 98 (149), (153)–(156), extract D l.329–375, on the print's contours
`contourFamily`, CMP 109 (0.4); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian,
`‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed — here `U = 1`, `Y = 0`, `α = 0`). WEAKER THAN THE PRINT: as
`exists_sum_norm_fderiv_towerNewCoordC_le`, at the flat background only; the column form, not the
entry bound (157) (extract D l.379). A WITNESS of the level hypothesis of
`exists_sum_norm_fderiv_towerNewCoordC_le`, which it applies at `e = s`. BINDERS: `r, B` (those
of the instance, which fix `C₃ = 16 d (8 B / r²) L^d / L²`) before the threshold `M₀`, the torus
`N` and the depth `K`; then the level `j`, the radius `s`, `Z` and the direction `δ`. DOES NOT
SHOW: a background other than `1`. For finite-dimensional nontrivial `A` and `2 ≤ L`, for every
`Z` with `‖Z‖ < s` (one of them non-zero), every `δ` and `m ∈ [j, K]`:
`∑_c ‖z_m′(0) δ c‖ ≤ (L^{1-d})^{K-m} ∑ ‖δ‖` and
`∑_c ‖(z_m′(Z) − z_m′(0)) δ c‖ ≤ C₃ (L^{K-m} s) ((L^{1-d})^{K-m} ∑ ‖δ‖)`. -/
theorem exists_sum_norm_fderiv_towerNewCoordC_le_of_one [FiniteDimensional ℂ A] [Nontrivial A]
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ j : ℕ, ∃ s > 0, (∃ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, Z ≠ 0 ∧ ‖Z‖ < s) ∧
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ < s →
      ∀ δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ∀ m, j ≤ m → m ≤ K →
        ∑ c, ‖fderiv ℂ (towerNewCoordC contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m) 0 δ c‖ ≤
            (((L : ℝ) ^ Fintype.card ι)⁻¹ * (L : ℝ)) ^ (K - m) * ∑ l, ‖δ l‖ ∧
          ∑ c, ‖(fderiv ℂ (towerNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m) Z -
            fderiv ℂ (towerNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m) 0) δ c‖ ≤
            16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
              ((L : ℝ) ^ (K - m) * s) *
              ((((L : ℝ) ^ Fintype.card ι)⁻¹ * (L : ℝ)) ^ (K - m) * ∑ l, ‖δ l‖) := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', -, ρ₁, hρ₁, Hc⟩ :=
    exists_sum_norm_fderiv_towerNewCoordC_le (ι := ι) A hL
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_localLog_coe_unitary A)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg r)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hC₃ : 0 ≤ 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hK₂) (by positivity)) (by positivity)
  refine ⟨r, hr, B, hB, fun M₀ hM₀ hM₀4 N K _ hN j ↦ ?_⟩
  obtain ⟨s, hs, hsρ, hsm⟩ := exists_radius_mul_pow_mul_le hL1 K j hρ₁
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂) hC₃ hr
  obtain ⟨Z₀, hZ₀, hZ₀s⟩ := exists_field_ne_zero_norm_le (A := A) (ι := ι) (towerSize L N K)
    (half_pos hs)
  refine ⟨s, hs, ⟨Z₀, hZ₀, hZ₀s.trans_lt (half_lt_self hs)⟩, fun Z hZ δ m hjm hmK ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hsm s hs.le le_rfl
  have hargρ : ∀ w : unitary A, ‖(w : A) - 1‖ < ρ →
      localLog ℂ A w = I • (Unitary.argSelfAdjoint w : A) :=
    fun w hw ↦ hball (w : A) (by rwa [Metric.mem_ball, dist_eq_norm]) w rfl
  have hpl : ∀ i, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (i + 1))) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1)) p : unitary A) :
          A) - 1‖ ≤ 0 := fun i p ↦ by
    rw [levelFieldN_one]
    simp [plaquetteHolonomy, squareHolonomy]
  have hY0 : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) m =
        expField (0 : LatticeLink (ι → ZMod (towerSize L N m)) ι → A) ∧
      fieldStar (0 : LatticeLink (ι → ZMod (towerSize L N m)) ι → A) = 0 ∧
      ‖(0 : LatticeLink (ι → ZMod (towerSize L N m)) ι → A)‖ ≤ r₀ ∧ (0 : ℝ) ≤ 0 ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1)
          (expField (0 : LatticeLink (ι → ZMod (towerSize L N m)) ι → A)) p : Aˣ) : A) - 1‖ ≤ 0 :=
    fun m _ _ ↦ ⟨by rw [levelFieldN_one, expField_zero]; funext l; simp,
      by funext l; simp [fieldStar_apply], by simp [hr₀.le], le_rfl,
      fun p ↦ by simp [expField_zero, plaquetteHolonomy, squareHolonomy]⟩
  have g := Hc M₀ hM₀ hM₀4 N K hN 1 ρ hρ hargρ j
    (fun i _ _ c t ht ↦
      norm_pathHolonomy_levelFieldN_sub_one_lt_of_plaquette_eq_one 1 (hpl i) hρ c ht)
    (fun m ↦ (0 : LatticeLink (ι → ZMod (towerSize L N m)) ι → A)) (fun _ ↦ 0) hY0 s hs
    (by linarith) (by simpa only [mul_zero, add_zero, prod_const, Nat.card_Ico] using h1)
    (by simpa only [mul_zero, add_zero, prod_const, Nat.card_Ico] using h2)
    (by simpa only [mul_zero, add_zero, prod_const, Nat.card_Ico, mul_assoc] using h3) Z hZ δ m
    hjm hmK
  simp only [mul_zero, add_zero, prod_const, Nat.card_Ico] at g
  exact g

variable (A) in
/-- **The composite T2-1′ applied along a tower that is not `1`: a pure gauge** (CMP 98
(127)–(133), (150), extract D l.147–221, on the print's contours `contourFamily`, CMP 109 (0.4);
AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed —
here the pure gauges `U = u 1 u⁻¹`, `u(x) = exp (i θ(x) H)`). WEAKER THAN THE PRINT: as
`exists_norm_towerNewCoordC_le`; one Hermitian direction `H`; every level plaquette is `1`
(`α = 0`, `Λ_m = L^{K-m}`). A WITNESS of the level hypothesis of `exists_norm_towerNewCoordC_le`,
which it applies: the level backgrounds `Y_m(l) = arg u_m(l₋) − arg u_m(l₊)` (`u_m` the
restricted gauge transformations) are Hermitian, of norm at most `2 τ`, with plaquettes `1`, and
the finest one is `Y_K(l) = (θ(l₋) − θ(l₊)) H`, non-zero where `θ` jumps and `H ≠ 0`
(`pureGauge_apply_ne_zero`). BINDERS: `r, B, τ` before the threshold `M₀`, the torus `N` and
the depth `K`; then `H`, `θ`, `u`, `U`, `Y`, the level `j`, the radius `s` and `Z`. DOES NOT SHOW:
a level plaquette `≠ 1`; a non-abelian background; the remainder `C₁′ α Q″` at `0 < α`. For
finite-dimensional nontrivial `A` and `2 ≤ L`, at every level `m ∈ [j, K]`, for every `Z` with
`‖Z‖ ≤ s` (one of them non-zero): the bridge (150) at `Y_{m+1}` (for `m < K`),
`‖z_m‖ ≤ 2 L^{K-m} ‖Z‖` ((131)) and `‖z_m − b_m‖ ≤ 2 (8 B / r²) (L^{K-m})² ‖Z‖²` for every
chain `b` of the level linear parts at the backgrounds `Y_{m′+1}` ((130)). -/
theorem exists_norm_towerNewCoordC_le_of_pureGauge [FiniteDimensional ℂ A] [Nontrivial A]
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ τ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (H : selfAdjoint A) (θ : (ι → ZMod (towerSize L N K)) → ℝ),
      (∀ x, |θ x| * ‖(H : A)‖ ≤ τ) → ∀ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ x, u x = selfAdjoint.expUnitary (θ x • H)) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 →
      ∀ Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A,
      (∀ m l, Y m l = (Unitary.argSelfAdjoint (levelGaugeN A L N K u m l.site) : A) -
        (Unitary.argSelfAdjoint (levelGaugeN A L N K u m (l.target (Pi.single · 1))) : A)) →
      (∀ m, m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
        fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ 2 * τ ∧
        ∀ p, plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p = 1) ∧
      (∀ l, Y K l = (((θ l.site - θ (l.target (Pi.single · 1)) : ℝ)) : ℂ) • (H : A)) ∧
      ∀ j : ℕ, ∃ s > 0, (∃ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, Z ≠ 0 ∧ ‖Z‖ ≤ s) ∧
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ ≤ s → ∀ m, j ≤ m → m ≤ K →
        (m < K → towerNewCoordC contourFamily U m Z =
          stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m) (Y (m + 1))
            (towerNewCoordC contourFamily U (m + 1) Z)) ∧
        ‖towerNewCoordC contourFamily U m Z‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
        ∀ b : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A, b K = Z →
          (∀ m', j ≤ m' → m' < K → b m' =
            fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m')
              (Y (m' + 1))) 0 (b (m' + 1))) →
          ‖towerNewCoordC contourFamily U m Z - b m‖ ≤
            2 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m)) ^ 2 * ‖Z‖ ^ 2 := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', -, ρ₁, hρ₁, Hc⟩ :=
    exists_norm_towerNewCoordC_le (ι := ι) A hL
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_localLog_coe_unitary A)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg r)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hτ : 0 < min (r₀ / 2) 1 := lt_min (by linarith) one_pos
  refine ⟨r, hr, B, hB, min (r₀ / 2) 1, hτ,
    fun M₀ hM₀ hM₀4 N K _ hN H θ hθ u hu U hU Y hY ↦ ?_⟩
  have hτr : 2 * min (r₀ / 2) 1 ≤ r₀ := by linarith [min_le_left (r₀ / 2) 1]
  obtain ⟨hlev, hYK⟩ :=
    levelFieldN_pureGauge H θ (min_le_right (r₀ / 2) 1) hθ u hu U hU Y hY
  refine ⟨fun m hm ↦ ⟨(hlev m hm).1, (hlev m hm).2.1, (hlev m hm).2.2.1, (hlev m hm).2.2.2.1⟩,
    hYK, fun j ↦ ?_⟩
  obtain ⟨s, hs, hsρ, hsm⟩ := exists_radius_mul_pow_mul_le hL1 K j hρ₁
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂) le_rfl hr
  refine ⟨s, hs, exists_field_ne_zero_norm_le (towerSize L N K) hs, fun Z hZ m hjm hmK ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := hsm ‖Z‖ (norm_nonneg Z) hZ
  have hZρ : ‖Z‖ < ρ₁ := by linarith
  have hargρ : ∀ w : unitary A, ‖(w : A) - 1‖ < ρ →
      localLog ℂ A w = I • (Unitary.argSelfAdjoint w : A) :=
    fun w hw ↦ hball (w : A) (by rwa [Metric.mem_ball, dist_eq_norm]) w rfl
  have hloops : ∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ :=
    fun i _ hi c t ht ↦ norm_pathHolonomy_levelFieldN_sub_one_lt_of_plaquette_eq_one U
      (fun p ↦ by rw [(hlev (i + 1) (by omega)).2.2.2.2 p]; simp) hρ c ht
  have hYc : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ (0 : ℝ) ≤ 0 ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ 0 :=
    fun m _ hmK ↦ ⟨(hlev m hmK).1, (hlev m hmK).2.1, (hlev m hmK).2.2.1.trans hτr, le_rfl,
      fun p ↦ by rw [(hlev m hmK).2.2.2.1 p]; simp⟩
  have g := Hc M₀ hM₀ hM₀4 N K hN U ρ hρ hargρ j hloops Y (fun _ ↦ 0) hYc Z ‖Z‖ le_rfl hZρ
    (by simpa only [mul_zero, add_zero, prod_const, Nat.card_Ico] using h1)
    (by simpa only [mul_zero, add_zero, prod_const, Nat.card_Ico] using h2) m hjm hmK
  simp only [mul_zero, add_zero, prod_const, Nat.card_Ico] at g
  exact g

end LatticeGauge
