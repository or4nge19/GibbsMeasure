/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProduct
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAnalytic

/-!
# The averages of every level are analytic on the class `Λ_k(U, α)`

T. Bałaban, CMP 98 (1985), §F, (208): the average of a gauge transformation is analytic in it
where the relative transports from the block centres stay in a ball about `1` on which the
logarithm is analytic (`analyticAt_gaugeTransformAverage`). Along the tower of (166)–(167), every
level of the averages of an analytic family `e ↦ w_e` is analytic at `e₀` when `w_{e₀}` lies in
the class `Λ_k(U, α)` with `α` below that radius: the transports of the class from the block
centres of level `j` are within `α L^{k - j} η ≤ α` of `1`.

* `analyticAt_levelGaugeAverage_of_isGaugeAverageClass`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ} [NeZero L] [NeZero N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The levels of the averages are analytic on the class** (CMP 98 (208) on every level of the
tower of (166)–(167)): if the logarithm is analytic on the ball of radius `ρ` about `1`,
`0 ≤ α < ρ`, `η ≥ 0` with `L^k η ≤ 1`, `e ↦ w_e(x)` is analytic at `e₀` at every site and `w_{e₀}`
lies in the class `Λ_k(U, α)`, then `e ↦ \overline{R_0 w_e}^j(x)` is analytic at `e₀` on every
level `j` and at every site `x`. -/
theorem analyticAt_levelGaugeAverage_of_isGaugeAverageClass {ρ : ℝ}
    (hlog : AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ)) (k : ℕ) :
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
      (w : E → (ι → ZMod (towerSize L N k)) → Aˣ) (e₀ : E) (α η : ℝ), 0 ≤ α → α < ρ →
      0 ≤ η → (L : ℝ) ^ k * η ≤ 1 → IsGaugeAverageClass A F L N k U (w e₀) α η →
      (∀ x, AnalyticAt ℂ (fun e ↦ (w e x : A)) e₀) →
      ∀ (j : Fin (k + 1)) (x : ι → ZMod (towerSize L N j)),
        AnalyticAt ℂ (fun e ↦ (levelGaugeAverage A F L N k U (w e) j x : A)) e₀ := by
  induction k with
  | zero =>
    intro U w e₀ α η _ _ _ _ _ hw j
    induction j using Fin.lastCases with
    | last =>
      intro x
      simpa only [levelGaugeAverage_last] using hw x
    | cast i => exact i.elim0
  | succ k ih =>
    intro U w e₀ α η hα0 hαρ hη hσ hcl hw j
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
    obtain ⟨-, htr, hcl'⟩ := (isGaugeAverageClass_succ_iff k U (w e₀) α η).1 hcl
    have hσ' : (L : ℝ) ^ k * (L * η) ≤ 1 := by
      rw [← mul_assoc, ← pow_succ]
      exact hσ
    have hLη : (L : ℝ) * η ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hL1 (Nat.succ_ne_zero k)) hη).trans hσ
    induction j using Fin.lastCases with
    | last =>
      intro x
      simpa only [levelGaugeAverage_last] using hw x
    | cast i =>
      intro x
      simp only [levelGaugeAverage_succ_castSucc]
      refine ih (torusBlockAverageMap L (towerSize L N k) U)
        (fun e ↦ gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) (w e)) e₀
        α (L * η) hα0 hαρ (by positivity) hσ' hcl' (fun z ↦ ?_) i x
      refine analyticAt_gaugeTransformAverage (N := towerSize L N k) hlog
        (Unitary.toUnits ∘ U) hw z fun n hn Γ hΓ ↦ ?_
      calc _ ≤ α * (L * η) := htr z n hn Γ hΓ
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hLη hα0
        _ < ρ := by rw [mul_one]; exact hαρ

end LatticeGauge
