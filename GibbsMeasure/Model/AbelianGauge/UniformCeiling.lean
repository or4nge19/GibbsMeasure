/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberLaw

/-!
# The uniform ceiling of the chamber partition functions

The partition function `Z_𝕋[1] = ∫ e^{-‖F‖²/2} |det 𝒟̄|²` of the photon coupled to the chamber
fermion in three dimensions is bounded by `e^{f̄ |𝕋|}` with one constant `f̄` for every torus,
every background (boundary character) and every real mass ([LP1, lem:uniform-ceiling]). This file
owns that constant and the bound; it is the ceiling used for the empty slabs of the comparison
for arbitrary sides (`Specification.RandomField.AnySide`).

## Main definitions

* `AbelianGauge.periodizedGaussianSup r = C_q = sup_y ∑_{j ∈ ℤ} e^{-(y + r j)²/2}` ([LP1,
  eq:reg-gaussian-sum], `C_q = C_q(1/2)`): finite (`≤ 2 + √(2π)/r`) and at least one.
* `AbelianGauge.pressureCeiling w ρ M r = f̄ = 192 log H_M + 3 log(r C_q)` with
  `H_M = |M| + ((1 + |ρ|)/2) ∑ᵢ |wᵢ|`.

## Main results

* `AbelianGauge.integral_photonFermionWeight_le_exp` ([LP1, lem:uniform-ceiling]): for `r > 0`
  and `H_M > 0`, `Z_𝕋[1] ≤ e^{f̄ |𝕋|}`.
* `AbelianGauge.integral_photonFermionWeight_mem_Ioc` (the full statement of lem:uniform-ceiling):
  for `r > 0`, nonzero weights and `ρ² ≠ 1`, `0 < Z_𝕋[1] ≤ e^{f̄ |𝕋|}`.
* `AbelianGauge.log_integral_photonFermionWeight_div_le` (its consequence `f(a, b, c) ≤ f̄`): the
  finite-volume pressure `log Z_𝕋[1] / |𝕋|` is at most `f̄`.

The other half of the consequence, `f_∞ ≤ f(a, b, c)`, is [LP1, prop:slab-pressure]: the
pressure is non-increasing in each side and converges to its infimum
(`AbelianGauge.cubicPressure_antitone`, `AbelianGauge.tendsto_cubicPressure`,
`Model/AbelianGauge/SlabPressure`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), eq:reg-gaussian-sum, eq:reg-partition-bounds and `lem:uniform-ceiling` of §10.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix Real

namespace AbelianGauge

/-- **The periodized Gaussian constant** `C_q = sup_y ∑_{j ∈ ℤ} e^{-(y + r j)²/2}` of the
flux sums at link spacing `r` ([LP1, eq:reg-gaussian-sum], `C_q = C_q(1/2)`). -/
noncomputable def periodizedGaussianSup (r : ℝ) : ℝ :=
  (⨆ y : ℝ, ∑' j : ℤ, ENNReal.ofReal (exp (-(y + r * j) ^ 2 / 2))).toReal

theorem iSup_tsum_ofReal_exp_le {r : ℝ} (hr : 0 < r) :
    ⨆ y : ℝ, ∑' j : ℤ, ENNReal.ofReal (exp (-(y + r * j) ^ 2 / 2)) ≤
      ENNReal.ofReal (2 + √(2 * π) / r) := by
  refine iSup_le fun y ↦ ?_
  have h := ENNReal.tsum_ofReal_exp_neg_mul_add_mul_intCast_sq_le one_half_pos hr y
  have h2 : π / (1 / 2) = 2 * π := by ring
  have h3 : ∀ j : ℤ, -(1 / 2) * (y + r * j) ^ 2 = -(y + r * j) ^ 2 / 2 := fun j ↦ by ring
  simpa only [h2, h3] using h

theorem iSup_tsum_ofReal_exp_ne_top {r : ℝ} (hr : 0 < r) :
    ⨆ y : ℝ, ∑' j : ℤ, ENNReal.ofReal (exp (-(y + r * j) ^ 2 / 2)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_tsum_ofReal_exp_le hr)

theorem ofReal_periodizedGaussianSup {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (periodizedGaussianSup r) =
      ⨆ y : ℝ, ∑' j : ℤ, ENNReal.ofReal (exp (-(y + r * j) ^ 2 / 2)) :=
  ENNReal.ofReal_toReal (iSup_tsum_ofReal_exp_ne_top hr)

/-- `C_q ≥ 1`: the term `j = 0` at `y = 0` is `1`. -/
theorem one_le_periodizedGaussianSup {r : ℝ} (hr : 0 < r) : 1 ≤ periodizedGaussianSup r := by
  have h : (1 : ENNReal) ≤ ⨆ y : ℝ, ∑' j : ℤ, ENNReal.ofReal (exp (-(y + r * j) ^ 2 / 2)) := by
    refine le_trans ?_ (le_iSup _ (0 : ℝ))
    refine le_trans ?_ (ENNReal.le_tsum (0 : ℤ))
    simp
  have := ENNReal.toReal_mono (iSup_tsum_ofReal_exp_ne_top hr) h
  rwa [ENNReal.toReal_one] at this

theorem periodizedGaussianSup_le {r : ℝ} (hr : 0 < r) :
    periodizedGaussianSup r ≤ 2 + √(2 * π) / r :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (iSup_tsum_ofReal_exp_le hr)

/-- **The uniform pressure ceiling** `f̄ = 192 log H_M + 3 log(r C_q)`,
`H_M = |M| + ((1 + |ρ|)/2) ∑ᵢ |wᵢ|` ([LP1, §10]). -/
noncomputable def pressureCeiling (w : Fin 4 → ℝ) (ρ M r : ℝ) : ℝ :=
  192 * log (|M| + (1 + |ρ|) / 2 * ∑ i, |w i|) + 3 * log (r * periodizedGaussianSup r)

section Ceiling

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] (p : (Fin 3 → ℤ) →+ X)
  (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin 3) 1 → Circle) {r : ℝ}

/-- **[LP1, lem:uniform-ceiling], the upper bound**: for `r > 0` and `H_M > 0`,
`Z_𝕋[1] = ∫ e^{-‖F‖²/2} |det 𝒟̄|² ≤ e^{f̄ |𝕋|}`, for every background `τ`. It is
`(r C_q)^{3|𝕋|} H_M^{192|𝕋|}` (`lintegral_photonFermionWeight_pauli_le`) written as an
exponential. -/
theorem integral_photonFermionWeight_le_exp (hr : 0 < r)
    (hH : 0 < |M| + (1 + |ρ|) / 2 * ∑ i, |w i|) :
    ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, photonFermionWeight p pauli w ρ M τ c ≤
      exp (pressureCeiling w ρ M r * Fintype.card X) := by
  set H := |M| + (1 + |ρ|) / 2 * ∑ i, |w i|
  set C := periodizedGaussianSup r
  set V := Fintype.card X
  have hC : 0 < r * C := mul_pos hr (zero_lt_one.trans_le (one_le_periodizedGaussianSup hr))
  have hb := lintegral_photonFermionWeight_pauli_le p w ρ M τ (r := r)
  rw [← ofReal_periodizedGaussianSup hr, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_pow hC.le,
    ← ENNReal.ofReal_pow hH.le, ← ENNReal.ofReal_mul (by positivity)] at hb
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (photonFermionWeight_nonneg p pauli w ρ M τ))
    (measurable_photonFermionWeight p pauli w ρ M τ).aestronglyMeasurable]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hb).trans (le_of_eq ?_)
  rw [show pressureCeiling w ρ M r * V = ((192 * V : ℕ) : ℝ) * log H + ((3 * V : ℕ) : ℝ) *
      log (r * C) by rw [pressureCeiling]; push_cast; ring, exp_add, exp_nat_mul, exp_nat_mul,
    exp_log hH, exp_log hC, mul_comm]

/-- **[LP1, lem:uniform-ceiling]**: for `r > 0`, nonzero weights and `ρ² ≠ 1`,
`0 < Z_𝕋[1] ≤ e^{f̄ |𝕋|}`, for every background `τ` and every real mass. -/
theorem integral_photonFermionWeight_mem_Ioc (hr : 0 < r) (hw : ∀ i, w i ≠ 0) (hρ : ρ ^ 2 ≠ 1) :
    ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1, photonFermionWeight p pauli w ρ M τ c ∈
      Set.Ioc 0 (exp (pressureCeiling w ρ M r * Fintype.card X)) := by
  have hH : 0 < |M| + (1 + |ρ|) / 2 * ∑ i, |w i| := by
    have : 0 < ∑ i, |w i| :=
      Finset.sum_pos (fun i _ ↦ abs_pos.2 (hw i)) Finset.univ_nonempty
    positivity
  exact ⟨integral_photonFermionWeight_pos p pauli w ρ M τ hr pauli_mul_add_pauli_mul hw hρ,
    integral_photonFermionWeight_le_exp p w ρ M τ hr hH⟩

/-- **The finite-volume pressure is at most `f̄`** ([LP1, lem:uniform-ceiling], consequence):
`log Z_𝕋[1] / |𝕋| ≤ f̄` for a nonempty torus. -/
theorem log_integral_photonFermionWeight_div_le [Nonempty X] (hr : 0 < r) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) :
    log (∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        photonFermionWeight p pauli w ρ M τ c) / Fintype.card X ≤ pressureCeiling w ρ M r := by
  obtain ⟨h0, h1⟩ := integral_photonFermionWeight_mem_Ioc p w ρ M τ hr hw hρ
  have hV : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  rw [div_le_iff₀ hV, ← log_exp (pressureCeiling w ρ M r * Fintype.card X)]
  exact log_le_log h0 h1

end Ceiling

end AbelianGauge
