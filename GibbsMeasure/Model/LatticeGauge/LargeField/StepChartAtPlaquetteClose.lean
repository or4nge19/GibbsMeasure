/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteColumn

/-!
# The closeness (130), (133) along the levels, carrier's form, from the plaquette bound (52)

T. Bałaban, CMP 98 (1985) 17, §D, (130), (132), (133), PDF p. 38, at backgrounds with the plaquette
bound (52), the print's backgrounds (no gauge, no logarithm of the backgrounds, no smallness of
their links). The continued chart `z_m = towerNewCoordC F U m` at the level `m = K - j` is the
print's `Q_j(U₀, ηA)` with `Z = ηA`; its derivative at `0` applied to `Z` is the print's
`Lʲη Q_j(U₀) A`, the composition of the linear parts (`Q_{j+1}(U₀) = Q(Ū₀ʲ) Q_j(U₀)`, PDF p. 38),
by the chain rule along the bridge (150) at `0`. So (130) multiplied by `Lʲη` reads
`‖z_m(Z) − z_m′(0) Z‖ ≤ …`, and (133) is the level `m = 0`. The plaquette-tier counterpart of
`IsStepChartAt.norm_towerNewCoordC_sub_fderiv_le` (link-small level backgrounds).

WEAKER THAN THE PRINT, said first: the constant `2 (8 B / r²) Λ_m²` in the place of
`e^{O(1)(L^{2j} + ⋯ + L²) η² α₀} 4 C₁ (Lʲ + ⋯ + L) Lʲ`; at the instance `Λ_m ≤ L^{K-m} Γ`,
`Γ = exp (4 d C₁′ α₀ / (L (L² - 1)))`, so the factor is `2 L²` where the print has
`4 (Lʲ + ⋯ + L) / Lʲ` when `8 B / r²` is read as the print's `C₁ L²`, and `Γ²` stands for
`e^{O(1) α₀}`; the radius `e ≥ ‖Z‖` is the print's `ηα₁`; the constants depend on `d`, `L` and
the algebra; the carrier's new average (CMP 109 (0.4) with the mean over its contour family, where
CMP 98 has (15)); `Γ` is taken at the threshold `α₀` of the one-step bundle, not at the (52)
constant `a` (it does not tend to `1` as `a → 0`); the differentiability of the chart at `0` is
not a conjunct (the bound is on the difference with `fderiv`). NOT WITNESSED HERE.

* `IsStepChartAtPlaquette.norm_towerNewCoordC_sub_fderiv_le_of_plaquette` — at the bundle, with
  the premise `h0` and free plaquette bounds `α_m` of the root averages.
* `exists_norm_towerNewCoordC_sub_fderiv_le_of_fine_plaquette` — at the carrier's step, from (52)
  alone, the six constants before the depth.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChartAtPlaquette

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B α₀ C₁' : ℝ}

/-- **The closeness of the continued chart to its linear part at `0` along the levels, at
root-average level backgrounds with the plaquette bound (109)** (the carrier's form of CMP 98
(130) multiplied by `Lʲη` and of (133), PDF p. 38, by the one-level bound (132) along the bridge
(150)). A THEOREM WITH PREMISES, named first: `hS` (the one-step bundle at parameter constants
`r, B, α₀, C₁′`), `h0` (the new averages of `U` are its root averages on the levels `m ≥ j`;
supplied from (52) in `towerNewAverageUnits_toUnits_of_fine_plaquette`), `hα` (the plaquettes of
the root average of each level `m ∈ (j, K]` within `α_m ≤ α₀`), the smallness `h1`, `h2`, and
`‖Z‖ ≤ e`, `0 < e < ρ₁`. WEAKER THAN THE PRINT, said first: `α_m` is a free premise (the print's
is `2 α₀ (Lʲη)²`; at that value `Λ_m ≤ L^{K-m} Γ` in
`exists_norm_towerNewCoordC_sub_fderiv_le_of_fine_plaquette`); the constant `2 (8 B / r²) Λ_m²`,
`Λ_m = ∏_{m ≤ l < K} (L + 2 d C₁′ α_{l+1})`, has the factor `2 L²` where the print's (130) has
`4 (Lʲ + ⋯ + L) / Lʲ` when `8 B / r²` is read as the print's `C₁ L²`; the plaquette premise is on
the whole level torus; the differentiability of the chart at `0` is not a conjunct (the bound is on
the difference with `fderiv`, the derivative where the chart is differentiable; under these
premises it is `differentiableAt_towerNewCoordC_of_plaquette` at `Z = 0`). Conclusion: at every
level `m ∈ [j, K]`,
`‖z_m(Z) − z_m′(0) Z‖ ≤ 2 (8 B / r²) Λ_m² e²` in the print's sup norm, `z_m′(0) Z` being the
print's `Lʲη Q_j(U₀) A` (the composition of the linear parts: the chain rule at `0` along the
bridge, `z_{m+1}(0) = 0`); at `m = 0` this is the form of (133) with `e = ηα₁`. -/
theorem norm_towerNewCoordC_sub_fderiv_le_of_plaquette
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he0 : 0 < e)
    (he : e < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} (hZ : ‖Z‖ ≤ e) {m : ℕ} (hjm : j ≤ m)
    (hmK : m ≤ K) :
    ‖towerNewCoordC F U m Z - fderiv ℂ (towerNewCoordC F U m) 0 Z‖ ≤ 2 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 * e ^ 2 := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ,
      lam = fun l ↦ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := ⟨_, rfl⟩
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hZρ : ‖Z‖ < ρ₁ := hZ.trans_lt he
  have h00 : ‖(0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)‖ < e := by
    rw [norm_zero]
    exact he0
  have hlamL : ∀ l, j ≤ l → l < K → (L : ℝ) ≤ lam l := fun l hjl hlK ↦ by
    simp only [hlam]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega)).1))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have hz0 : ∀ i, j ≤ i → i ≤ K → towerNewCoordC F U i 0 = 0 := fun i hji hiK ↦ by
    have h := (hS.norm_towerNewCoordC_le_of_plaquette hC hL hN U h0 α hα hρ₁ (e := 0)
      norm_zero.le (h00.trans he) (by rw [mul_zero]; positivity) (by rw [mul_zero]; linarith)
      hji hiK).2.2.2
    rw [mul_zero] at h
    exact norm_le_zero_iff.1 h
  have key : ∀ m, j ≤ m → m ≤ K →
      ‖towerNewCoordC F U m Z - fderiv ℂ (towerNewCoordC F U m) 0 Z‖ ≤
        2 * (8 * B / r ^ 2) * (∏ l ∈ Ico m K, lam l) ^ 2 * e ^ 2 := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      rw [fderiv_towerNewCoordC_self F U hρ₁ (h00.trans he), ContinuousLinearMap.id_apply,
        (towerNewCoordC_self_of_localLog F U (Z := Z) fun l ↦ hρ₁ _ (by
          rw [norm_smul, Complex.norm_I, one_mul]
          exact (norm_le_pi_norm Z l).trans_lt hZρ)).1, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK₂) (sq_nonneg _)) (sq_nonneg e)
    | of_succ m hmK ih =>
      intro hjm
      have ihm := ih (by omega)
      obtain ⟨hαn, hαα, hp⟩ := hα (m + 1) (by omega) hmK
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
      have hbr := (hS.norm_towerNewCoordC_le_of_plaquette hC hL hN U h0 α hα hρ₁ hZ hZρ h1 h2
        hjm hmK.le).1 hmK
      have hgr := (hS.norm_towerNewCoordC_le_of_plaquette hC hL hN U h0 α hα hρ₁ hZ hZρ h1 h2
        (m := m + 1) (by omega) hmK).2.2.2
      have hy' : ‖towerNewCoordC F U (m + 1) Z‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e := by
        simp only [hlam]
        exact hgr
      have hx : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
          (by omega)
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0.le
        linarith
      have hch0' := (hS.differentiableAt_towerNewCoordC_of_plaquette hC hL hN U h0 α hα hρ₁
        he.le h1 h2 h00 hjm hmK.le).2 hmK
      have hch0 : fderiv ℂ (towerNewCoordC F U m) 0 =
          (fderiv ℂ (fun (z : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A)
              (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) ↦
            -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (expField z * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
              (stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) 0).comp
            (fderiv ℂ (towerNewCoordC F U (m + 1)) 0) :=
        hch0'.trans (congrArg (fun z ↦
          (fderiv ℂ (fun (z : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A)
              (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) ↦
            -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (expField z * (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
              (stepNewAverageUnits F L (towerSize L N m)
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) z).comp
            (fderiv ℂ (towerNewCoordC F U (m + 1)) 0)) (hz0 (m + 1) (by omega) hmK))
      have hstep := hS.norm_pairChart_sub_fderiv_le hC hM (levelFieldN A L N K U (m + 1)) hαn
        hαα hp (b := fderiv ℂ (towerNewCoordC F U (m + 1)) 0 Z) hy' hx
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      have hxm : ‖towerNewCoordC F U m Z - fderiv ℂ (towerNewCoordC F U m) 0 Z‖ ≤
          lam m * ‖towerNewCoordC F U (m + 1) Z - fderiv ℂ (towerNewCoordC F U (m + 1)) 0 Z‖ +
            8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e) ^ 2 := by
        rw [hch0, ContinuousLinearMap.comp_apply, hbr, ← hlm]
        exact hstep
      rw [prod_eq_prod_Ico_succ_bot hmK lam]
      exact closeness_le_of_step (by linarith [hlamL m hjm hmK]) hK₂ ihm hxm
  have hk := key m hjm hmK
  subst hlam
  exact hk

end IsStepChartAtPlaquette

variable (A) in
/-- **The closeness of the continued chart to its linear part at `0` along the levels at the
carrier's step, from the plaquette bound (52) alone, with the constants chosen before the depth**
(the carrier's form of CMP 98 (130) multiplied by `Lʲη` and of (133), PDF p. 38, with the rate
`2 a (Lʲη)²` of the level backgrounds, PDF p. 37). WEAKER THAN THE PRINT, said first: the bound
`2 (8 B / r²) (L^{K-m} Γ)² e²`, `Γ = exp (4 d C₁′ α₀ / (L (L² - 1)))`, in the place of
`e^{O(1)(L^{2j} + ⋯ + L²) η² α₀} 4 C₁ (Lʲ + ⋯ + L) Lʲ e²` (`e = ηα₁`, `j = K - m`): the factor
`2 L²` where the print has `4 (Lʲ + ⋯ + L) / Lʲ` when `8 B / r²` is read as the print's `C₁ L²`,
and `Γ²` for `e^{O(1) α₀}`; at `m = 0` it is the form of (133) with `C₂ = 2 (8 B / r²) Γ²` and
`L^K e = α₁`; the constants depend on `d`, `L` and the algebra (the print: on `d` and `L`); the
coarse side `M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`, the volume `2 ((2 d + 3) L + 1) ≤ L N`; the carrier's
new average (CMP 109 (0.4) with the mean over its contour family, where CMP 98 has (15)); `Γ` is
taken at the threshold `α₀` of the one-step bundle (the print's `c₃`, PDF p. 37), not at the (52)
constant `a`: it does not tend to `1` as `a → 0`, where the print's `e^{O(1) α₀}` (its `α₀` is the
(52) constant) does; the differentiability of the chart at `0` is not a conjunct (the bound is on
the difference with `fderiv`, the derivative where the chart is differentiable).
THE BINDERS: `r, B, α₀, C₁′, a₀, ρ₁` are chosen first, by the construction of
`exists_norm_towerNewCoordC_le_of_fine_plaquette` (chosen anew by this existential), then the
threshold `M₀`, the torus `N`, the depth `K`, the background `U`, the (52) constant `a ≤ a₀`, the
level `j`, the field `Z` and the radius `e`. For every background `U` whose plaquettes are within
`a η²` of `1`, `η = L^{-K}`, and every field with `‖Z‖ ≤ e`, `0 < e < ρ₁`,
`8 (8 B / r²) L^{K-j} Γ e ≤ L²` and `2 L^{K-j-1} Γ e ≤ r / 4`: at every level `m ∈ [j, K]`,
`‖z_m(Z) − z_m′(0) Z‖ ≤ 2 (8 B / r²) (L^{K-m} Γ)² e²`. NOT WITNESSED HERE. -/
theorem exists_norm_towerNewCoordC_sub_fderiv_le_of_fine_plaquette [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (j : ℕ) (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (e : ℝ), ‖Z‖ ≤ e →
      0 < e → e < ρ₁ →
      8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
        Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4 →
      ∀ m, j ≤ m → m ≤ K →
      ‖towerNewCoordC contourFamily U m Z - fderiv ℂ (towerNewCoordC contourFamily U m) 0 Z‖ ≤
        2 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m) *
          Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 * e ^ 2 := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨a₁, ha₁, Hl⟩ := towerNewAverageUnits_toUnits_of_fine_plaquette (ι := ι) A hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', min (min α₀ a₁) (1 / (3 * (432 * κ ^ 2 + 1))),
    lt_min (lt_min hα₀ ha₁) (by positivity), ρ₁, hρ₁,
    fun M₀ hM₀ hM₀4 N K _ hN hN' U a ha haa₀ hU j Z e hZ he0 he h1 h2 m hjm hmK ↦ ?_⟩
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
  have hS := H M₀ hM₀ hM₀4
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ,
      Γ = Real.exp (4 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  rw [← hΓ] at h1 h2 ⊢
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun i ↦ 2 * a * (((L : ℝ) ^ i)⁻¹) ^ 2 := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < L := by
    have h2L : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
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
    have h := prod_levelFactor_le_of_rate (ι := ι) hL hC₁' ha haα i K
    simp only [hαdef]
    rw [hΓ]
    exact h
  have h8 : (0 : ℝ) ≤ 8 * (8 * B / r ^ 2) := mul_nonneg (by norm_num) hK₂
  have h1' : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hprod j) h8) he0.le) h1
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
      e ≤ r / 4 :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hprod (j + 1)) (by norm_num : (0 : ℝ) ≤ 2)) he0.le) h2
  have hcl := hS.norm_towerNewCoordC_sub_fderiv_le_of_plaquette hC₁' hL hN U
    (fun i _ hi ↦ h0 i hi) α hα hlog' he0 he h1' h2' hZ hjm hmK
  have hΛ0 : 0 ≤ ∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
    prod_nonneg fun l _ ↦ add_nonneg hL0.le (mul_nonneg (by positivity)
      (mul_nonneg hC₁' (hα0 (l + 1))))
  have hsq := pow_le_pow_left₀ hΛ0 (hprod m) 2
  have h2K : (0 : ℝ) ≤ 2 * (8 * B / r ^ 2) := mul_nonneg (by norm_num) hK₂
  exact hcl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq h2K) (sq_nonneg e))

end LatticeGauge
