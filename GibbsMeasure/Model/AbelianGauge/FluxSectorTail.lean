/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.ExpNegSqTail
public import GibbsMeasure.Model.AbelianGauge.FluxSectorGaussian
public import GibbsMeasure.Model.AbelianGauge.SourceShift
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The summed magnetic-flux tail

This file sums the pointwise Gaussian suppression of magnetic-flux sectors. It proves the
three-dimensional bound `ς(Φ ≠ 0) ≤ ς_tail ≤ 7 exp (-2π²/(q²n))` when `q²n ≤ 1`,
including its direct chamber-law instance. These are the probability and numerical parts of
VTM1 Proposition 4.1 (`prop:transfer-flux-defect`, lines 790--836).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Real
open scoped BigOperators ProbabilityTheory

namespace AbelianGauge

/-- The sum of the Gaussian majorants of all nonzero integer flux sectors. -/
def fluxGaussianTail (n : ℕ) [NeZero n] (q : ℝ) : ℝ :=
  Real.latticeGaussianTail (Set.powersetCard (Fin 3) 2)
    (2 * Real.pi ^ 2 / (q ^ 2 * n))

/-- If `q²n ≤ 1`, the summed three-dimensional flux tail is at most
`7 exp (-2π²/(q²n))`. -/
theorem fluxGaussianTail_le {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q)
    (hsmall : q ^ 2 * n ≤ 1) :
    fluxGaussianTail n q ≤ 7 * Real.exp (-(2 * Real.pi ^ 2 / (q ^ 2 * n))) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hden : 0 < q ^ 2 * (n : ℝ) := mul_pos (sq_pos_of_pos hq) hn
  have hb : 2 * Real.pi ^ 2 ≤ 2 * Real.pi ^ 2 / (q ^ 2 * n) := by
    rw [le_div_iff₀ hden]
    nlinarith [Real.pi_pos]
  apply Real.latticeGaussianTail_le_seven_mul_exp_neg hb
  rw [Fintype.card_eq_nat_card, Set.powersetCard.card]
  norm_num

/-- At the same small-charge scale, the flux tail is strictly smaller than `1/8`. -/
theorem fluxGaussianTail_lt_one_div_eight {n : ℕ} [NeZero n] {q : ℝ}
    (hq : 0 < q) (hsmall : q ^ 2 * n ≤ 1) :
    fluxGaussianTail n q < 1 / 8 := by
  let b := 2 * Real.pi ^ 2 / (q ^ 2 * (n : ℝ))
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hden : 0 < q ^ 2 * (n : ℝ) := mul_pos (sq_pos_of_pos hq) hn
  have hb : 2 * Real.pi ^ 2 ≤ b := by
    dsimp [b]
    rw [le_div_iff₀ hden]
    nlinarith [Real.pi_pos]
  have hb18 : (18 : ℝ) ≤ b := by
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have hehalf : (10 : ℝ) ≤ 1 + b / 2 := by linarith
  have hexphalf : 1 + b / 2 ≤ Real.exp (b / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (b / 2)
  have he100 : (100 : ℝ) ≤ Real.exp b := by
    rw [show b = b / 2 + b / 2 by ring, Real.exp_add]
    nlinarith
  have hxe : Real.exp (-b) * Real.exp b = 1 := by
    rw [← Real.exp_add]
    simp
  have hxle : Real.exp (-b) ≤ 1 / 100 := by
    have hmul : 0 ≤ Real.exp (-b) * (Real.exp b - 100) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr he100)
    nlinarith
  have htail := fluxGaussianTail_le hq hsmall
  change fluxGaussianTail n q < (1 : ℝ) / 8
  change fluxGaussianTail n q ≤ 7 * Real.exp (-b) at htail
  nlinarith

/-- The complement of the zero-flux sector has probability at most the summed sector
majorant. -/
theorem one_sub_fluxSectorProbability_zero_le_fluxGaussianTail
    (n : ℕ) [NeZero n] {q : ℝ} (hq : 0 < q)
    (mu : Measure (Configuration
      (fun nu ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single nu 1))
        (2 * Real.pi / q) 1)) [IsProbabilityMeasure mu]
    (hmu : RandomField.IsGaussianDominated (1 / 2)
      (mu.map (fieldStrength
        (fun nu ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single nu 1))
          (2 * Real.pi / q) 1))) :
    1 - fluxSectorProbability n (2 * Real.pi / q) mu 0 ≤ fluxGaussianTail n q := by
  classical
  let phi := fun c : Configuration
      (fun nu ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single nu 1))
        (2 * Real.pi / q) 1 ↦
    fluxSector (fun _ : Fin 3 ↦ n) (2 * Real.pi / q) 1
      (configurationCongr (2 * Real.pi / q) 1
        (cubicProjHom_steps (fun _ : Fin 3 ↦ n)).symm c)
  have hphi : Measurable phi := measurable_fluxSector.comp
    (measurePreserving_configurationCongr
      (cubicProjHom_steps (fun _ : Fin 3 ↦ n)).symm 1).measurable
  have hset : ∀ w, fluxSectorSet n (2 * Real.pi / q) w = phi ⁻¹' {w} := fun _ ↦ rfl
  have hsumENN : ∑' w, mu (fluxSectorSet n (2 * Real.pi / q) w) = 1 := by
    calc
      ∑' w, mu (fluxSectorSet n (2 * Real.pi / q) w) =
          ∑' w, (mu.map phi) {w} := by
        apply tsum_congr
        intro w
        rw [hset, Measure.map_apply hphi (measurableSet_singleton w)]
      _ = (mu.map phi) Set.univ := by
        simpa using Measure.tsum_indicator_apply_singleton
          (mu.map phi) Set.univ MeasurableSet.univ
      _ = 1 := measure_univ
  have hsumNe : (∑' w, mu (fluxSectorSet n (2 * Real.pi / q) w)) ≠ ⊤ := by
    rw [hsumENN]
    exact ENNReal.one_ne_top
  have hprobSum : ∑' w, fluxSectorProbability n (2 * Real.pi / q) mu w = 1 := by
    change (∑' w, (mu (fluxSectorSet n (2 * Real.pi / q) w)).toReal) = 1
    rw [← ENNReal.tsum_toReal_eq
      (fun w ↦ measure_ne_top mu (fluxSectorSet n (2 * Real.pi / q) w)), hsumENN]
    exact ENNReal.toReal_one
  have hprobSummable : Summable fun w ↦
      fluxSectorProbability n (2 * Real.pi / q) mu w := by
    simpa only [fluxSectorProbability] using ENNReal.summable_toReal hsumNe
  let weight := fun w : Set.powersetCard (Fin 3) 2 → ℤ ↦
    Real.exp (-(2 * Real.pi ^ 2 / (q ^ 2 * n) * ∑ I, (w I : ℝ) ^ 2))
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hb : 0 < 2 * Real.pi ^ 2 / (q ^ 2 * (n : ℝ)) := by
    exact div_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos))
      (mul_pos (sq_pos_of_pos hq) hn)
  have hweightSummable : Summable weight := by
    have h := Real.summable_pi_exp_neg_mul_sum_sq
      (d := Set.powersetCard (Fin 3) 2) hb
    simpa only [weight, neg_mul] using h
  have hprobRest : Summable fun w ↦
      if w = 0 then 0 else fluxSectorProbability n (2 * Real.pi / q) mu w :=
    Summable.of_nonneg_of_le
      (fun w ↦ by
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg)
      (fun w ↦ by split_ifs <;> simp [fluxSectorProbability]) hprobSummable
  have hweightRest : Summable fun w ↦ if w = 0 then 0 else weight w :=
    Summable.of_nonneg_of_le
      (fun w ↦ by
        split_ifs
        · exact le_rfl
        · exact (Real.exp_pos _).le)
      (fun w ↦ by
        by_cases hw : w = 0
        · simp only [hw, ite_true]
          exact (Real.exp_pos _).le
        · simp only [hw, ite_false]
          exact le_rfl) hweightSummable
  have hrest : (∑' w, if w = 0 then 0 else
      fluxSectorProbability n (2 * Real.pi / q) mu w) ≤
      ∑' w, if w = 0 then 0 else weight w := by
    exact hprobRest.tsum_le_tsum (fun w ↦ by
      split_ifs with hw
      · exact le_rfl
      · exact fluxSectorProbability_le_exp_charge n hq w mu hmu) hweightRest
  have hsplit := hprobSummable.tsum_eq_add_tsum_ite
    (0 : Set.powersetCard (Fin 3) 2 → ℤ)
  rw [hprobSum] at hsplit
  calc
    1 - fluxSectorProbability n (2 * Real.pi / q) mu 0 =
        ∑' w, if w = 0 then 0 else
          fluxSectorProbability n (2 * Real.pi / q) mu w := by linarith
    _ ≤ ∑' w, if w = 0 then 0 else weight w := hrest
    _ = fluxGaussianTail n q := by
      simp only [fluxGaussianTail, Real.latticeGaussianTail, weight, neg_mul]

/-- The chamber law itself satisfies the summed nonzero-flux bound; no extra probability or
Gaussian-domination assumption remains. -/
theorem chamberLaw_one_sub_zeroFluxProbability_le_fluxGaussianTail
    {s : Type*} [Fintype s] [DecidableEq s] (n : ℕ) [NeZero n]
    (hn : 2 ≤ n) {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ mu, (σ mu).IsHermitian)
    (hσσ : ∀ mu nu, σ mu * σ nu + σ nu * σ mu = if mu = nu then 2 else 0)
    {weight : Fin 4 → ℝ} (hw : ∀ i, weight i ≠ 0)
    (hw0 : 0 ≤ weight 0) (hw3 : 0 ≤ weight (Fin.last 3))
    {rho : ℝ} (hrho : |rho| < 1) (M : ℝ) :
    1 - fluxSectorProbability n (2 * Real.pi / q)
        (chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)) 0 ≤
      fluxGaussianTail n q := by
  let mu := chamberLaw (cubicProjHom fun _ : Fin 3 ↦ n) σ weight rho M
    (cubicBackground (fun _ : Fin 3 ↦ n) 1) (2 * Real.pi / q)
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  have hrho2 : rho ^ 2 ≠ 1 := by
    rw [abs_lt] at hrho
    nlinarith
  have hprob : IsProbabilityMeasure mu :=
    isProbabilityMeasure_chamberLaw _ _ _ _ _ _ hr hσσ hw hrho2
  refine @one_sub_fluxSectorProbability_zero_le_fluxGaussianTail
    n _ q hq mu hprob ?_
  exact isGaussianDominated_map_fieldStrength_chamberLaw_cubicBackground
    (n := 2) (m := fun _ : Fin 3 ↦ n) hσ hσσ hw hw0 hw3 hrho M hr
    (l := [0, 1, 2]) (by simp) (by norm_num) (by intro _ _; exact hn)

end AbelianGauge
