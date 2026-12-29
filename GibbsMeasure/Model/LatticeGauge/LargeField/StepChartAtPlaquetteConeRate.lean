/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteRate

/-!
# Growth and closeness on the backward cone, uniformly in the depth

T. Bałaban, CMP 98 (1985) 17, (130)–(131), PDF p. 38, at the rate of the level backgrounds of
PDF p. 37: when the plaquettes of the root average of level `m` on the cone of `c₀` are within
`2 a (λ L^{-m})²` of `1` with `λ ≤ L^j`, the product of the level factors is `L^{K-m}` times a
constant independent of the depth, and the cone theorems of `StepChartAtPlaquetteCone` hold with
the print's scales `L^{K-m}`.

* `prod_Ico_add_mul_mul_inv_pow_succ_sq_le` — the product at the scaled rate.
* `exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_rate` — the growth (131) and the closeness
  (130) on the cone at the step of (0.4), uniformly in the depth.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **The product of the level factors at a scaled rate is `x^{K-j}` times a constant independent
of the depth**: for `x ≥ 2`, `c ≥ 0` and `0 ≤ λ ≤ x^j`,
`∏_{j ≤ l < K} (x + c (λ x^{-(l+1)})²) ≤ x^{K-j} exp (c / (x (x² - 1)))`. -/
theorem prod_Ico_add_mul_mul_inv_pow_succ_sq_le {x c lam : ℝ} (hx : 2 ≤ x) (hc : 0 ≤ c)
    (hlam0 : 0 ≤ lam) {j : ℕ} (hlam : lam ≤ x ^ j) (K : ℕ) :
    ∏ l ∈ Ico j K, (x + c * (lam * (x ^ (l + 1))⁻¹) ^ 2) ≤
      x ^ (K - j) * Real.exp (c / (x * (x ^ 2 - 1))) := by
  have hx0 : 0 < x := by linarith
  have hfac : ∀ l ∈ Ico j K, x + c * (lam * (x ^ (l + 1))⁻¹) ^ 2 ≤
      x + c * ((x ^ (l - j + 1))⁻¹) ^ 2 := by
    intro l hl
    have hjl : j ≤ l := (mem_Ico.1 hl).1
    have hpow : x ^ (l + 1) = x ^ j * x ^ (l - j + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h1 : lam * (x ^ j)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 hlam
    have h2 : lam * (x ^ (l + 1))⁻¹ ≤ (x ^ (l - j + 1))⁻¹ := by
      rw [hpow, mul_inv, ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) h1
    have h3 : 0 ≤ lam * (x ^ (l + 1))⁻¹ := by positivity
    gcongr
  have hre : ∏ l ∈ Ico j K, (x + c * ((x ^ (l - j + 1))⁻¹) ^ 2) =
      ∏ l ∈ Ico 0 (K - j), (x + c * ((x ^ (l + 1))⁻¹) ^ 2) := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.Ico_zero_eq_range]
    refine prod_congr rfl fun l _ ↦ ?_
    simp only [Nat.add_sub_cancel_left]
  calc ∏ l ∈ Ico j K, (x + c * (lam * (x ^ (l + 1))⁻¹) ^ 2)
      ≤ ∏ l ∈ Ico j K, (x + c * ((x ^ (l - j + 1))⁻¹) ^ 2) :=
        prod_le_prod₀ (fun l _ ↦ by positivity) hfac
    _ = ∏ l ∈ Ico 0 (K - j), (x + c * ((x ^ (l + 1))⁻¹) ^ 2) := hre
    _ ≤ x ^ (K - j - 0) * Real.exp (c / (x * (x ^ 2 - 1))) :=
        prod_Ico_add_mul_inv_pow_succ_sq_le hx hc 0 (K - j)
    _ = x ^ (K - j) * Real.exp (c / (x * (x ^ 2 - 1))) := by rw [Nat.sub_zero]

variable (A) in
/-- **The growth (131) and the closeness (130) on the backward cone of a link, uniformly in the
depth** (CMP 98 (130)–(131), PDF p. 38, at the rate of the level backgrounds of PDF p. 37, here
`2 a (λ L^{-m})²` on the cone with `λ ≤ L^j`). As
`exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_plaquette` with the plaquettes of the root
average of level `m ∈ (j, K]` on the cone within
`2 a (λ L^{-m})²` of `1`, `2 a ≤ α₀`, `0 ≤ λ ≤ L^j`: with `Γ = exp (2 d C₁′ α₀ / (L (L² - 1)))`
(independent of the depth), `8 (8 B / r²) L^{K-j} Γ e ≤ L²` and `2 L^{K-j-1} Γ e ≤ r / 4` give at
every link `c` of the cone of level `m ∈ [j, K]` the bridge (150), `‖z_m(c)‖ ≤ 2 L^{K-m} Γ e` and
`‖z_m(c) − b_m(c)‖ ≤ 2 (8 B / r²) (L^{K-m} Γ)² e²`. -/
theorem exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_rate [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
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
      ∀ a lam : ℝ, 0 ≤ a → 2 * a ≤ α₀ → 0 ≤ lam → lam ≤ (L : ℝ) ^ j →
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
      ∀ b : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        b K l = Z l) →
      (∀ m', j ≤ m' → m' < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m')) ι,
        ((towerIndex L N m' j c.site = c₀.site ∨
          towerIndex L N m' j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m' j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m' j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        b m' c = fderiv ℂ (fun a : LatticeLink (ι → ZMod (towerSize L N (m' + 1))) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L (towerSize L N m')
              (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1))
              (expField a * (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1))) c *
            (stepNewAverageUnits contourFamily L (towerSize L N m')
              (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1))
              (Unitary.toUnits ∘ levelFieldN A L N K U (m' + 1)) c)⁻¹ : Aˣ) : A))) 0
            (b (m' + 1))) →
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
        ‖towerNewCoordC contourFamily U m Z c - b m c‖ ≤ 2 * (8 * B / r ^ 2) *
          ((L : ℝ) ^ (K - m) *
            Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) ^ 2 * e ^ 2 := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, H⟩ :=
    exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_plaquette (ι := ι) A hL
  refine ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, fun M₀ hM₀ hM₀4 N K _ hN U ρ hρ harg j c₀
    hloops a lam ha ha₀ hlam0 hlamj hp Z e he hZ h1 h2 b hbK hb m hjm hmK c hc ↦ ?_⟩
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun m ↦ 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 :=
    ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB
  have hC : 0 ≤ C₁' := hC₁'
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hden : 0 < (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by nlinarith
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
    refine ⟨by positivity, ?_, fun p hpc ↦ hp m hjm' hmK' p hpc⟩
    calc 2 * a * (lam * ((L : ℝ) ^ m)⁻¹) ^ 2 ≤ 2 * a * 1 := mul_le_mul_of_nonneg_left hsq h2a
      _ ≤ α₀ := by linarith
  have hΛ : ∀ i, j ≤ i → ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
      (L : ℝ) ^ (K - i) * Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) := by
    intro i hji
    have heq : ∏ l ∈ Ico i K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) =
        ∏ l ∈ Ico i K, ((L : ℝ) +
          4 * Fintype.card ι * C₁' * a * (lam * ((L : ℝ) ^ (l + 1))⁻¹) ^ 2) :=
      prod_congr rfl fun l _ ↦ by
        simp only [hαdef]
        ring
    have hli : lam ≤ (L : ℝ) ^ i := hlamj.trans (pow_le_pow_right₀ hL1 hji)
    have hnum : 4 * Fintype.card ι * C₁' * a ≤ 2 * Fintype.card ι * C₁' * α₀ :=
      calc 4 * Fintype.card ι * C₁' * a = 2 * Fintype.card ι * C₁' * (2 * a) := by ring
        _ ≤ 2 * Fintype.card ι * C₁' * α₀ := mul_le_mul_of_nonneg_left ha₀ (by positivity)
    have hexp : Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) ≤
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) := by
      refine Real.exp_le_exp.2 ?_
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.2 hden.le)
    rw [heq]
    exact (prod_Ico_add_mul_mul_inv_pow_succ_sq_le hL2 (by positivity) hlam0 hli K).trans
      (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hK8 : 0 ≤ 8 * (8 * B / r ^ 2) := by positivity
  have h1' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛ j le_rfl) hK8) he).trans
    h1
  have h2' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛ (j + 1)
    (Nat.le_succ j)) (by norm_num : (0 : ℝ) ≤ 2)) he).trans h2
  have hΛ0 : 0 ≤ ∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
    prod_nonneg fun l _ ↦ by
      simp only [hαdef]
      positivity
  have g := H M₀ hM₀ hM₀4 N K hN U ρ hρ harg j c₀ hloops α hα Z e he hZ h1' h2' b hbK hb m hjm
    hmK c hc
  refine ⟨g.1, g.2.1.trans ?_, g.2.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛ m hjm) (by norm_num)) he
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hΛ0 (hΛ m hjm) 2) (by positivity)) (sq_nonneg e)

end LatticeGauge

/-- info:
'LatticeGauge.prod_Ico_add_mul_mul_inv_pow_succ_sq_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.prod_Ico_add_mul_mul_inv_pow_succ_sq_le

/-- info:
'LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_rate' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_rate
