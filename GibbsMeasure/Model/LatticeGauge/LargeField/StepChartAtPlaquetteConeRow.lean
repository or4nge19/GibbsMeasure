/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeDeriv
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeSupply
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCompare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowChain

/-!
# The cone theorems at a row from the fine plaquettes near the row

T. Bałaban, CMP 98 (1985) 17, (52) read on a ball around the row, (130)–(131), (150), PDF pp. 26,
37–38, 40, for the step of CMP 109 (0.4) with its contour family: the premises of the cone
theorems (the loops and the plaquettes of the root averages on the cone, the chain of the linear
parts) are supplied from the fine plaquette bound on one ball around the corner of the row.

* `exists_norm_towerNewCoordC_apply_sub_fderiv_le_of_cone_of_rate` — growth and closeness at the
  rate, the chain discharged by the derivatives of the components at `0`.
* `exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_ball` — growth and closeness from the fine
  plaquettes on one ball around the corner of the link.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The growth (131) and the closeness (130) on the backward cone of a link at the rate, against
the linear parts of the components** (CMP 98 (130)–(131), (150), PDF pp. 37–38, 40): as
`exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_rate` with `0 ≤ a ≤ a₁` in the place of
`2 a ≤ α₀` and the chain discharged: the closeness is against `a_m(c) Z`, `a_m(c)` the derivative
at `0` of `W ↦ z_m(W)(c)` (the chain (150) of these on the cone is
`IsStepChartAtPlaquette.fderiv_towerNewCoordC_apply_zero_apply_eq_of_cone`). -/
theorem exists_norm_towerNewCoordC_apply_sub_fderiv_le_of_cone_of_rate [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∃ a₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ρ : ℝ), 0 < ρ →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) →
      ∀ (j : ℕ) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι),
      (∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ((towerIndex L N i j c.site = c₀.site ∨
            towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
            towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) →
      ∀ a lam : ℝ, 0 ≤ a → a ≤ a₁ → 0 ≤ lam → lam ≤ (L : ℝ) ^ j →
      (∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) -
          1‖ ≤ 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (e : ℝ), 0 ≤ e →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁) →
      8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4 →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        (m < K → towerNewCoordC contourFamily U m Z c =
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L (towerSize L N m)
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
              (expField (towerNewCoordC contourFamily U (m + 1) Z) *
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
            (stepNewAverageUnits contourFamily L (towerSize L N m)
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) ∧
        ‖towerNewCoordC contourFamily U m Z c‖ ≤ 2 * ((L : ℝ) ^ (K - m) *
          Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ∧
        ‖towerNewCoordC contourFamily U m Z c -
            fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0 Z‖ ≤
          2 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m) *
            Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 * e ^ 2 := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, H⟩ :=
    exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_rate (ι := ι) A hL
  obtain ⟨r', hr', B', hB', α₀', hα₀', C₁'', hC₁'', H'⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨_r, _, _B, _, _r₀, _, _C, _, H''⟩ := isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₂, hρ₂, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, min (α₀ / 2) (α₀' / 2),
    lt_min (by positivity) (by positivity), fun M₀ hM₀ hM₀4 N K _ hN U ρ hρ harg j c₀ hloops a
    lam ha haa₁ hlam0 hlamj hp Z e he hZ h1 h2 m hjm hmK c hc ↦ ?_⟩
  have ha1 : 2 * a ≤ α₀ := by linarith [haa₁.trans (min_le_left (α₀ / 2) (α₀' / 2))]
  have ha2 : 2 * a ≤ α₀' := by linarith [haa₁.trans (min_le_right (α₀ / 2) (α₀' / 2))]
  have hS := H' M₀ hM₀ hM₀4
  have h0 := (H'' M₀ hM₀ hM₀4).towerNewAverageUnits_toUnits_apply_of_cone hN U hρ harg c₀ hloops
  have hlog' : ∀ x : A, ‖x‖ < ρ₂ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hα : ∀ m, j < m → m ≤ K → 0 ≤ 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 ∧
      2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 ≤ α₀' ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) -
          1‖ ≤ 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 := by
    intro m' hjm' hm'
    have hq : lam * ((L : ℝ) ^ m')⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (hlamj.trans (pow_le_pow_right₀ hL1 hjm'.le))
    have hq0 : 0 ≤ lam * ((L : ℝ) ^ m')⁻¹ := by positivity
    have hsq : (lam * ((L : ℝ) ^ m')⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hq0 hq
    refine ⟨by positivity, ?_, hp m' hjm' hm'⟩
    calc 2 * a * (lam * ((L : ℝ) ^ m')⁻¹) ^ 2 ≤ 2 * a * 1 :=
          mul_le_mul_of_nonneg_left hsq (by linarith)
      _ ≤ α₀' := by linarith
  have hΛ : ∀ i : ℕ, 0 ≤ ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι *
      (C₁'' * (2 * a * (lam * ((L : ℝ) ^ (l + 1))⁻¹) ^ 2))) := fun i ↦
    prod_nonneg fun l _ ↦ by positivity
  obtain ⟨e', he'0, he'ρ, he'm⟩ := exists_pos_le_half_forall_mul_le hρ₂
    (a := 8 * (8 * B' / r' ^ 2) * ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι *
      (C₁'' * (2 * a * (lam * ((L : ℝ) ^ (l + 1))⁻¹) ^ 2))))
    (b := 2 * ∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι *
      (C₁'' * (2 * a * (lam * ((L : ℝ) ^ (l + 1))⁻¹) ^ 2))))
    (c := (L : ℝ) ^ 2) (d := r' / 4)
    (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hB')
      (sq_nonneg r'))) (hΛ j)) (mul_nonneg (by norm_num) (hΛ (j + 1))) (pow_pos hL0 2)
    (div_pos hr' (by norm_num))
  have he' := he'm e' he'0.le le_rfl
  exact H M₀ hM₀ hM₀4 N K hN U ρ hρ harg j c₀ hloops a lam ha ha1 hlam0 hlamj hp Z e he hZ h1 h2
    (fun (m : ℕ) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) ↦
      fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0 Z)
    (fun l _ _ ↦ (DFunLike.congr_fun (fderiv_towerNewCoordC_self_apply contourFamily U hlog'
      (W₀ := 0) l (by simpa using hρ₂)) Z).trans (ContinuousLinearMap.proj_apply _ _))
    (fun m' hjm' hm' c' hc' ↦ hS.fderiv_towerNewCoordC_apply_zero_apply_eq_of_cone hC₁'' hL hN U
      c₀ h0 (fun m ↦ 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2) hα hlog' he'0 (by linarith) he'.1
      he'.2 hjm' hm' c' hc' Z) m hjm hmK c hc

variable (A) in
/-- **The growth (131) and the closeness (130) on the backward cone of a link from the fine
plaquettes near the link** (CMP 98 (52) on a ball, (130)–(131), (150), PDF pp. 26, 37–38, 40, for
the step of CMP 109 (0.4) with its contour family). The constants `r`, `B`, `α₀`, `C₁′`, `ρ₁`, `a₀`
depend on `d`, `L` and the algebra, not on the depth. For a link `c₀` of level `j` with fine corner
`z₀`, a background `U` whose fine plaquettes within `(6 d + 6 + (5 d + 5) L) L^{K-j}` of `z₀` are
within `a (λ L^{-K})²` of `1`, `0 ≤ a ≤ a₀`, `0 < λ ≤ L^j`, and a field with `‖Z_l‖ ≤ e`,
`‖Z_l‖ < ρ₁` on the cone of the finest level, `8 (8 B / r²) L^{K-j} Γ e ≤ L²`,
`2 L^{K-j-1} Γ e ≤ r / 4`, `Γ = exp (2 d C₁′ α₀ / (L (L² - 1)))`: at every link `c` of the cone of
level `m ∈ [j, K]`, the bridge (150), `‖z_m(c)‖ ≤ 2 L^{K-m} Γ e` and
`‖z_m(c) − a_m(c) Z‖ ≤ 2 (8 B / r²) (L^{K-m} Γ)² e²`, `a_m(c)` the derivative at `0` of
`W ↦ z_m(W)(c)`. -/
theorem exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_ball [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∃ a₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (e : ℝ), 0 ≤ e →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁) →
      8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4 →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        (m < K → towerNewCoordC contourFamily U m Z c =
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L (towerSize L N m)
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
              (expField (towerNewCoordC contourFamily U (m + 1) Z) *
                (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
            (stepNewAverageUnits contourFamily L (towerSize L N m)
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) ∧
        ‖towerNewCoordC contourFamily U m Z c‖ ≤ 2 * ((L : ℝ) ^ (K - m) *
          Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e ∧
        ‖towerNewCoordC contourFamily U m Z c -
            fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0 Z‖ ≤
          2 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - m) *
            Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 * e ^ 2 := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, a₁, ha₁, H⟩ :=
    exists_norm_towerNewCoordC_apply_sub_fderiv_le_of_cone_of_rate (ι := ι) A hL
  obtain ⟨ρ, hρ, -, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁,
    min a₁ (min (1 / (3 * (432 * κ ^ 2 + 1))) (ρ / (4 * (q + 1)))),
    lt_min ha₁ (lt_min (by positivity) (by positivity)),
    fun M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam ha haa₀ hlam0 hlamj hU Z e he hZ h1 h2 m hjm hmK c
      hc ↦ ?_⟩
  have ha1 : a ≤ a₁ := haa₀.trans (min_le_left _ _)
  have ha3 : a ≤ 1 / (3 * (432 * κ ^ 2 + 1)) :=
    haa₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha4 : a ≤ ρ / (4 * (q + 1)) := haa₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκa : 432 * κ ^ 2 * a ≤ 1 / 3 := by
    rw [le_div_iff₀ (by positivity)] at ha3
    nlinarith
  have hκ' : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * a ≤
      1 / 3 := by
    rw [← hκ]
    exact hκa
  have hqa : q * (2 * a) ≤ ρ / 2 := by
    rw [le_div_iff₀ (by positivity)] at ha4
    nlinarith
  have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    calc 2 * ((2 * Fintype.card ι + 3) * L + 1) = 2 * (coarsePlaquetteRadius ι L + 1) := by
          unfold coarsePlaquetteRadius
          ring
      _ ≤ L * M₀ := hM₀
      _ ≤ L * N := Nat.mul_le_mul_left L hN
  have hLn : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hsq : ∀ i, j ≤ i → (lam * ((L : ℝ) ^ i)⁻¹) ^ 2 ≤ 1 := fun i hji ↦ by
    have h1' : lam * ((L : ℝ) ^ i)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (hlamj.trans (pow_le_pow_right₀ hL1 hji))
    exact pow_le_one₀ (by positivity) h1'
  have hloops : ∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c.site = c₀.site ∨
          towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ := by
    intro i hji hiK c' hc' t ht
    have hx : towerIndex L N i j c'.site ∈
        ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) :=
      Finset.mem_insert.2 (hc'.1.imp id fun h ↦ Finset.mem_singleton.2 h)
    have h575 := torusDist_towerIndex_towerCorner_le_of_mem hji hiK.le c₀ hx
    have hε := pow_mul_sub_mul_mul_inv_pow_sq hLn (show j ≤ K by omega) a lam
    have hε1 := pow_mul_sub_mul_mul_inv_pow_sq hLn (show i + 1 ≤ K by omega) a lam
    have hloop := norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_near hL hN' U
      (towerCorner L N K j c₀.site) (j := K - j) (Nat.sub_le K j)
      (a := a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2)
      (ε₀ := (L : ℝ) ^ (2 * (K - j)) * (a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2)) (by positivity) rfl
      (by
        rw [hε]
        exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha (hsq j le_rfl))
          (by positivity)).trans hκ')
      (s := (Fintype.card ι : ℝ) + 1)
      (fun p hp' ↦ hU p (hp'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))
      (by omega) hiK c' (by rw [show K - (K - j) = j by omega]; exact h575) ht
    rw [hε1, ← hq] at hloop
    have h2a : 2 * (a * (lam * ((L : ℝ) ^ (i + 1))⁻¹) ^ 2) ≤ 2 * a := by
      have := mul_le_of_le_one_right ha (hsq (i + 1) (by omega))
      linarith
    calc _ ≤ q * (2 * (a * (lam * ((L : ℝ) ^ (i + 1))⁻¹) ^ 2)) := hloop
      _ ≤ q * (2 * a) := mul_le_mul_of_nonneg_left h2a hq0
      _ ≤ ρ / 2 := hqa
      _ < ρ := by linarith
  have hp : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
        towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) -
        1‖ ≤ 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 := by
    intro m' hjm' hm' p hpc
    have hps : p.site ∈ p.corners (Pi.single · 1) := by
      rw [corners_eq]
      exact Set.mem_insert _ _
    have hx : towerIndex L N m' j p.site ∈
        ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) :=
      Finset.mem_insert.2 ((hpc p.site hps).imp id fun h ↦ Finset.mem_singleton.2 h)
    have h575 := torusDist_towerIndex_towerCorner_le_of_mem hjm'.le hm' c₀ hx
    have hP : (0 : ℝ) ≤ (L : ℝ) ^ (m' - j) := by positivity
    have hdP : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ (m' - j) := by positivity
    have hdL : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * L := by positivity
    have hL0 : (0 : ℝ) ≤ L := by positivity
    exact norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_ball_scale hL hN' U
      (towerCorner L N K j c₀.site) ha hκ' (i := j) (by omega) hlam0 hlamj hU (t := m')
      hjm'.le hm' p (by linarith)
  exact H M₀ hM₀ hM₀4 N K hN U ρ hρ harg j c₀ hloops a lam ha ha1 hlam0.le hlamj hp Z e he hZ
    h1 h2 m hjm hmK c hc

end LatticeGauge

/-- info:
'LatticeGauge.exists_norm_towerNewCoordC_apply_sub_fderiv_le_of_cone_of_rate' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerNewCoordC_apply_sub_fderiv_le_of_cone_of_rate

/-- info:
'LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_ball' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_ball
