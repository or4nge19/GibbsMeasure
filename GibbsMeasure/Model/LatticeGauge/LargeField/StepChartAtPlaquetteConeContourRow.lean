/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeContour
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeRow

/-!
# The relative contour variables at a row from the fine plaquettes near the row

T. Bałaban, CMP 98 (1985) 17, (52) read on a ball around the row, (105), (127), (131), PDF pp. 26,
33, 37–38, for the step of CMP 109 (0.4) with its contour family: the cone theorems on the new
averages of `e^{iZ} U` and on the relative contour variables of the next step hold at a row whose
fine plaquettes on one ball are small, with the constants of the step.

* `exists_cone_loops_plaquettes_of_ball` — the loops and the plaquettes of the root averages on
  the cone from the fine plaquettes on one ball.
* `prod_Ico_add_two_mul_mul_rate_le` — the product of the level factors at the rate.
* `exists_norm_relativeLogAverageUnits_le_of_cone_of_ball` — the new averages of `e^{iZ} U` on the
  cone and (5.4) at the blocks of its links, multiplicative and in logarithm.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The loops and the plaquettes of the root averages on the backward cone of a link from the
fine plaquettes near the link** (CMP 98 (52) on a ball, PDF p. 26): there are a radius `ρ` of the
local logarithm on unitaries and `a₀ > 0` such that, when the fine plaquettes of `U` within
`(6 d + 6 + (5 d + 5) L) L^{K-j}` of the corner of `c₀` are within `a (λ L^{-K})²` of `1`,
`0 ≤ a ≤ a₀`, `0 < λ ≤ L^j`, the block loops of the root averages at the links of the cone of `c₀`
are within `ρ` of `1` and the plaquettes of the root average of level `m ∈ (j, K]` on the cone are
within `2 a (λ L^{-m})²` of `1`. -/
theorem exists_cone_loops_plaquettes_of_ball {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ρ > 0, (∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) ∧
      ∃ a₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      (∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ((towerIndex L N i j c.site = c₀.site ∨
            towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
            towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) ∧
      (∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) -
          1‖ ≤ 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2) := by
  obtain ⟨ρ, hρ, -, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨ρ, hρ, harg, min (1 / (3 * (432 * κ ^ 2 + 1))) (ρ / (4 * (q + 1))),
    lt_min (by positivity) (by positivity),
    fun N K _ hNc U j c₀ a lam ha haa₀ hlam0 hlamj hU ↦ ?_⟩
  have ha3 : a ≤ 1 / (3 * (432 * κ ^ 2 + 1)) := haa₀.trans (min_le_left _ _)
  have ha4 : a ≤ ρ / (4 * (q + 1)) := haa₀.trans (min_le_right _ _)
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
      _ ≤ L * N := hNc
  have hLn : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hsq : ∀ i, j ≤ i → (lam * ((L : ℝ) ^ i)⁻¹) ^ 2 ≤ 1 := fun i hji ↦ by
    have h1' : lam * ((L : ℝ) ^ i)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (hlamj.trans (pow_le_pow_right₀ hL1 hji))
    exact pow_le_one₀ (by positivity) h1'
  refine ⟨fun i hji hiK c' hc' t ht ↦ ?_, fun m' hjm' hm' p hpc ↦ ?_⟩
  · have hx : towerIndex L N i j c'.site ∈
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
  · have hps : p.site ∈ p.corners (Pi.single · 1) := by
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

/-- **The product of the level factors at the rate of the level backgrounds**: for `L ≥ 2`,
`d, C ≥ 0`, `0 ≤ a`, `2 a ≤ α₀`, `0 ≤ λ ≤ L^i` and `α m = 2 a (λ L^{-m})²`,
`∏_{i ≤ l < K} (L + 2 d C α_{l+1}) ≤ L^{K-i} exp (2 d C α₀ / (L (L² - 1)))`. -/
theorem prod_Ico_add_two_mul_mul_rate_le {L : ℕ} (hL : 2 ≤ L) {d C α₀ a lam : ℝ} (hd : 0 ≤ d)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ha₀ : 2 * a ≤ α₀) (hlam0 : 0 ≤ lam) {i : ℕ}
    (hlam : lam ≤ (L : ℝ) ^ i) {α : ℕ → ℝ}
    (hα : α = fun m ↦ 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2) (K : ℕ) :
    ∏ l ∈ Ico i K, ((L : ℝ) + 2 * d * (C * α (l + 1))) ≤
      (L : ℝ) ^ (K - i) * Real.exp (2 * d * C * α₀ / (L * ((L : ℝ) ^ 2 - 1))) := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hden : 0 < (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by nlinarith
  have heq : ∏ l ∈ Ico i K, ((L : ℝ) + 2 * d * (C * α (l + 1))) =
      ∏ l ∈ Ico i K, ((L : ℝ) + 4 * d * C * a * (lam * ((L : ℝ) ^ (l + 1))⁻¹) ^ 2) :=
    prod_congr rfl fun l _ ↦ by
      simp only [hα]
      ring
  have hnum : 4 * d * C * a ≤ 2 * d * C * α₀ :=
    calc 4 * d * C * a = 2 * d * C * (2 * a) := by ring
      _ ≤ 2 * d * C * α₀ := mul_le_mul_of_nonneg_left ha₀ (by positivity)
  have hexp : Real.exp (4 * d * C * a / (L * ((L : ℝ) ^ 2 - 1))) ≤
      Real.exp (2 * d * C * α₀ / (L * ((L : ℝ) ^ 2 - 1))) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.2 hden.le)
  rw [heq]
  exact (prod_Ico_add_mul_mul_inv_pow_succ_sq_le hL2 (by positivity) hlam0 hlam K).trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))

variable (A) in
/-- **The new averages of `e^{iZ} U` and the relative contour variables on the backward cone of a
link from the fine plaquettes near the link** (CMP 98 (52) on a ball, (105), (127), (131), PDF pp.
26, 33, 37–38, for the step of CMP 109 (0.4) with its contour family). The constants `r`, `B`,
`α₀`, `C₁′`, `ρ₁`, `a₀`, `δ` depend on `d`, `L` and the algebra, not on the depth. Under the
premises of `exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_ball` and
`d L · 2 L^{K-j-1} Γ e ≤ δ`, `Γ = exp (2 d C₁′ α₀ / (L (L² - 1)))`: at every link `c` of the cone
of level `m ∈ [j, K]` the new average of `e^{iZ} U` is `e^{i z_m(c)}` times the root average; at
every link `c′` of the cone of level `i ∈ [j, K)` and block point `z ∈ {c′₋, c′₊}`, with
`x_i = d L · 2 L^{K-i-1} Γ e`, the relative contour variables of the next step are within
`exp x_i − 1` of `1` and their logarithmic average is at most `4 x_i`. -/
theorem exists_norm_relativeLogAverageUnits_le_of_cone_of_ball [FiniteDimensional ℂ A]
    [Nontrivial A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∃ a₀ > 0, ∃ δ > 0, ∀ M₀ : ℕ,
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
      Fintype.card ι * L * (2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e) ≤ δ →
      (∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) m c =
          expField (towerNewCoordC contourFamily U m Z) c *
            Unitary.toUnits (levelFieldN A L N K U m c)) ∧
      ∀ i, j ≤ i → i < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ((towerIndex L N i j c'.site = c₀.site ∨
          towerIndex L N i j c'.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site ∨
          towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ∀ z : ι → ZMod (towerSize L N i), z = c'.site ∨ z = c'.site + Pi.single c'.dir 1 →
        (∀ n ∈ blockOffsets L, ∀ γ ∈ contourFamily n,
          ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits contourFamily U
                (expField Z * (Unitary.toUnits ∘ U)) (i + 1))
                (torusBlockCenter L (towerSize L N i) z) γ *
              (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
                (torusBlockCenter L (towerSize L N i) z) γ)⁻¹ : Aˣ) : A) - 1‖ ≤
            Real.exp (Fintype.card ι * L * (2 * ((L : ℝ) ^ (K - (i + 1)) *
              Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e)) - 1) ∧
        ‖relativeLogAverageUnits (Pi.single · 1) contourFamily L
            (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
            (towerNewAverageUnits contourFamily U (expField Z * (Unitary.toUnits ∘ U)) (i + 1))
            (torusBlockCenter L (towerSize L N i) z)‖ ≤
          4 * (Fintype.card ι * L * (2 * ((L : ℝ) ^ (K - (i + 1)) *
            Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e)) := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', H⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨_r', _, _B', _, _r₀', _, _C', _, H'⟩ := isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog₁⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨ρ, hρ, harg, a₁, ha₁, HS⟩ := exists_cone_loops_plaquettes_of_ball (ι := ι) A hL
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, hlog₂⟩ := exists_norm_localLog_sub_sub_le A
  have hC₂' : (0 : ℝ) ≤ C₂ := hC₂
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, min (α₀ / 2) a₁, lt_min (half_pos hα₀) ha₁,
    min 1 (min (ρ₂ / 2) (1 / (2 * (C₂ + 1)))),
    lt_min one_pos (lt_min (half_pos hρ₂) (div_pos one_pos (by linarith))),
    fun M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam ha haa₀ hlam0 hlamj hU Z e he hZ h1 h2 hδ ↦ ?_⟩
  have hN' : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N :=
    hM₀.trans (Nat.mul_le_mul_left L hN)
  have hS := H M₀ hM₀ hM₀4
  have hsup := HS N K hN' U j c₀ a lam ha (haa₀.trans (min_le_right _ _)) hlam0 hlamj hU
  have h0 := (H' M₀ hM₀ hM₀4).towerNewAverageUnits_toUnits_apply_of_cone hN U hρ harg c₀ hsup.1
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog₁ x (by rwa [Metric.mem_ball, dist_zero_right])
  have ha2 : 2 * a ≤ α₀ := by linarith [haa₀.trans (min_le_left (α₀ / 2) a₁)]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun m ↦ 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 :=
    ⟨_, rfl⟩
  have hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) -
          1‖ ≤ α m := by
    intro m hjm' hmK'
    have hq : lam * ((L : ℝ) ^ m)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (hlamj.trans (pow_le_pow_right₀ hL1 hjm'.le))
    have hq0 : 0 ≤ lam * ((L : ℝ) ^ m)⁻¹ := by positivity
    have hsq : (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hq0 hq
    have h2a : 0 ≤ 2 * a := by linarith
    simp only [hαdef]
    refine ⟨by positivity, ?_, fun p hpc ↦ hsup.2 m hjm' hmK' p hpc⟩
    calc 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 ≤ 2 * a * 1 := mul_le_mul_of_nonneg_left hsq h2a
      _ ≤ α₀ := by linarith
  have hΛ : ∀ i, j ≤ i → ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
      (L : ℝ) ^ (K - i) * Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) :=
    fun i hji ↦ prod_Ico_add_two_mul_mul_rate_le hL (Nat.cast_nonneg _) hC₁' ha ha2 hlam0.le
      (hlamj.trans (pow_le_pow_right₀ hL1 hji)) hαdef K
  have hK8 : 0 ≤ 8 * (8 * B / r ^ 2) :=
    mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg r))
  have h1' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛ j le_rfl) hK8) he).trans
    h1
  have h2' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛ (j + 1)
    (Nat.le_succ j)) (by norm_num : (0 : ℝ) ≤ 2)) he).trans h2
  refine ⟨fun m hjm hmK c hc ↦ hS.towerNewAverageUnits_apply_eq_of_cone hC₁' hL hN U c₀ h0 α hα
    hlog' Z he hZ h1' h2' hjm hmK c hc, fun i hji hiK c' hc' z hz ↦ ?_⟩
  have hd0 : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
  have hxi : (Fintype.card ι : ℝ) * L * (2 * (∏ l ∈ Ico (i + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) ≤
      Fintype.card ι * L * (2 * ((L : ℝ) ^ (K - (i + 1)) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hΛ (i + 1) (by omega)) (by norm_num)) he) hd0
  have hxj : (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (i + 1)) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e) ≤
      Fintype.card ι * L * (2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * e) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) (Real.exp_pos _).le)
      (by norm_num)) he) hd0
  have hx := (hxi.trans hxj).trans hδ
  have hx1 := hx.trans (min_le_left _ _)
  have hxρ' := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxC' := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC : (0 : ℝ) ≤ C₁' := hC₁'
  have hP0 : 0 ≤ ∏ l ∈ Ico (i + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
    prod_nonneg fun l _ ↦ by
      simp only [hαdef]
      positivity
  have hx0 : (0 : ℝ) ≤ Fintype.card ι * L * (2 * (∏ l ∈ Ico (i + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) :=
    mul_nonneg hd0 (mul_nonneg (mul_nonneg two_pos.le hP0) he)
  have hxρ : 2 * ((Fintype.card ι : ℝ) * L * (2 * (∏ l ∈ Ico (i + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e)) ≤ ρ₂ :=
    (le_div_iff₀' two_pos).1 hxρ'
  have h3 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (C₂ + 1))).1 hxC'
  have hxC : C₂ * (2 * ((Fintype.card ι : ℝ) * L * (2 * (∏ l ∈ Ico (i + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e))) ≤ 1 :=
    calc C₂ * (2 * ((Fintype.card ι : ℝ) * L * (2 * (∏ l ∈ Ico (i + 1) K,
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e))) ≤
          (C₂ + 1) * (2 * ((Fintype.card ι : ℝ) * L * (2 * (∏ l ∈ Ico (i + 1) K,
            ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e))) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (mul_nonneg two_pos.le hx0)
      _ = (Fintype.card ι : ℝ) * L * (2 * (∏ l ∈ Ico (i + 1) K,
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) * (2 * (C₂ + 1)) := by ring
      _ ≤ 1 := h3
  refine ⟨fun n hn γ hγ ↦ ?_, ?_⟩
  · have g := hS.norm_pathHolonomy_mul_inv_sub_one_le_of_cone hC₁' hL hN U c₀ h0 α hα hlog' Z he
      hZ h1' h2' hji hiK c' hc' hz hn hγ
    exact g.trans (sub_le_sub_right (Real.exp_le_exp.2 hxi) 1)
  · have g := hS.norm_relativeLogAverageUnits_le_of_cone hC₁' hL hN U c₀ h0 α hα hlog' Z he hZ
      h1' h2' isContourChoice_contourFamily (fun b hb ↦ (hlog₂ b hb).2) hC₂' hx1 hxρ hxC hji
      hiK c' hc' hz
    exact g.trans (mul_le_mul_of_nonneg_left hxi (by norm_num))

end LatticeGauge

/-- info:
'LatticeGauge.exists_cone_loops_plaquettes_of_ball' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_cone_loops_plaquettes_of_ball

/-- info:
'LatticeGauge.prod_Ico_add_two_mul_mul_rate_le' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.prod_Ico_add_two_mul_mul_rate_le

/-- info:
'LatticeGauge.exists_norm_relativeLogAverageUnits_le_of_cone_of_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_relativeLogAverageUnits_le_of_cone_of_ball
