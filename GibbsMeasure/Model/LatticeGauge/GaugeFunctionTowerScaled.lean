/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionTower

/-!
# One step of the tower of averages of gauge transformations at a rescaled threshold

T. Bałaban, CMP 98 (1985), §F, Proposition 9 for `v₁ = 1` ((199)–(200), p. 49 of the print, read
as an image), in the form of `exists_gaugeTowerStep`, rescaled. The constants of
`exists_gaugeTowerStep` are bound before the spacing `η` and the bounds `a`, `s`, `b`, so the step
applies at `η′ = λ η`, `a′ = a λ⁻¹`, `b′ = b λ⁻²` for every `λ ∈ (0, 1]` fixed after the
constants. The gauge gradient `η′ a′ = η a`, the plaquette bound `η′² b′ = η² b`, the values, the
drift and the relative transports are unchanged; the gradient of the average becomes
`L η (a + κ λ² η)`: at the threshold `a ≤ λ a₀` the second-order coefficient is `κ λ²`
(`exists_gaugeTowerStep_scaled`). A smaller threshold, needed by a later comparison, thus keeps
the coefficient below half of the threshold, which the tower at `L^k η = 1` asks.

**Weaker than the print, said first.** As `exists_gaugeTowerStep`: `v₁ = 1`; the second-order
coefficient is a constant of the carrier's step (here `κ λ²`) where the print has
`C₄′ L² (α₀ α₄ + α₃′ α₄′ + α₄²)` ((199)); the background is small through its plaquettes, not
through (52).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

variable (A) in
/-- WEAKER THAN THE PRINT, said first: `v₁ = 1` (CMP 98 Proposition 9, p. 49 of the print); the
second-order coefficient is `κ λ²`, `κ` a constant of the carrier's step, where the print has
`C₄′ L² (α₀ α₄ + α₃′ α₄′ + α₄²)` ((199)); the values grow by `κ_s η a` where the print has
`C₅′ L α₄′` ((200)); the background is small through its plaquettes (`η² b`), not through (52).
**One step of the tower at a rescaled threshold**: with the constants of `exists_gaugeTowerStep`
(bound before `λ`, the contours, the volume, the fields and the spacing), for every `λ ∈ (0, 1]`,
if `a ≤ λ a₀` and `b ≤ λ² b₀`, then the averaged gauge transformation has gauge gradient at most
`L η (a + κ λ² η)` at the averaged field, values within `s + κ_s η a` of `1`, drift `κ_d η a`,
and relative transports within `ρ_l / 2` of `1`. Proof: `exists_gaugeTowerStep` at `η′ = λ η`,
`a′ = a λ⁻¹`, `b′ = b λ⁻²`. -/
theorem exists_gaugeTowerStep_scaled (L : ℕ) [NeZero L] :
    ∃ ρl > 0, AnalyticOnNhd ℂ (NormedSpace.localLog ℂ A) (Metric.ball 1 ρl) ∧
    (∀ a : A, ‖a - 1‖ < ρl → NormedSpace.exp (NormedSpace.localLog ℂ A a) = a ∧
      ‖NormedSpace.localLog ℂ A a‖ ≤ 2 / ρl * ‖a - 1‖) ∧
    ∃ a₀ > 0, ∃ s₀ > 0, s₀ ≤ ρl / 2 ∧ ∃ b₀ > 0, ∃ κ ≥ 0, κ ≤ a₀ / 2 ∧ ∃ κs ≥ 0,
      κs * a₀ ≤ s₀ / 4 ∧ ∃ κd ≥ 0, ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
        (v : (ι → ZMod (L * N)) → Aˣ) (η a s b : ℝ),
        2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N → 0 ≤ η → η ≤ 1 → 0 ≤ a →
        a ≤ lam * a₀ → 0 ≤ s → s ≤ s₀ → 0 ≤ b → b ≤ lam ^ 2 * b₀ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) v (η * a) → GaugeValueLE v s →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ torusBlockAverageMap L N U)
          (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v)
          (L * η * (a + κ * lam ^ 2 * η)) ∧
        GaugeValueLE (gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v) (s + κs * η * a) ∧
        (∀ z, ‖(((v (torusBlockCenter L N z))⁻¹ *
            gaugeTransformAverage F L N (Unitary.toUnits ∘ U) v z : Aˣ) : A) - 1‖ ≤ κd * η * a) ∧
        ∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v (torusBlockCenter L N z) Γ :
            Aˣ) : A) - 1‖ ≤ ρl / 2 := by
  obtain ⟨ρl, hρl, hlogan, hlog, a₀, ha₀, s₀, hs₀, hs₀l, b₀, hb₀, κ, hκ, hκa, κs, hκs, hκss, κd,
    hκd, hstep⟩ := exists_gaugeTowerStep (ι := ι) A L
  refine ⟨ρl, hρl, hlogan, hlog, a₀, ha₀, s₀, hs₀, hs₀l, b₀, hb₀, κ, hκ, hκa, κs, hκs, hκss, κd,
    hκd, ?_⟩
  intro lam hlam0 hlam1 F hF N _ U v η a s b hN hη0 hη1 ha0 ha hs0 hs hb0 hb hp hW hv
  have hlam : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0.ne'
  have hli : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam0.le
  have e₁ : lam * η * (a * lam⁻¹) = η * a := by
    calc lam * η * (a * lam⁻¹) = η * a * (lam * lam⁻¹) := by ring
      _ = η * a := by rw [hlam, mul_one]
  have e₂ : (lam * η) ^ 2 * (b * lam⁻¹ ^ 2) = η ^ 2 * b := by
    calc (lam * η) ^ 2 * (b * lam⁻¹ ^ 2) = η ^ 2 * b * (lam * lam⁻¹) ^ 2 := by ring
      _ = η ^ 2 * b := by rw [hlam, one_pow, mul_one]
  have e₃ : (L : ℝ) * (lam * η) * (a * lam⁻¹ + κ * (lam * η)) =
      L * η * (a + κ * lam ^ 2 * η) := by
    calc (L : ℝ) * (lam * η) * (a * lam⁻¹ + κ * (lam * η)) =
        L * η * (a * (lam * lam⁻¹) + κ * lam ^ 2 * η) := by ring
      _ = L * η * (a + κ * lam ^ 2 * η) := by rw [hlam, mul_one]
  have e₄ : κs * (lam * η) * (a * lam⁻¹) = κs * η * a := by
    calc κs * (lam * η) * (a * lam⁻¹) = κs * η * a * (lam * lam⁻¹) := by ring
      _ = κs * η * a := by rw [hlam, mul_one]
  have e₅ : κd * (lam * η) * (a * lam⁻¹) = κd * η * a := by
    calc κd * (lam * η) * (a * lam⁻¹) = κd * η * a * (lam * lam⁻¹) := by ring
      _ = κd * η * a := by rw [hlam, mul_one]
  have ha' : a * lam⁻¹ ≤ a₀ := by
    calc a * lam⁻¹ ≤ lam * a₀ * lam⁻¹ := mul_le_mul_of_nonneg_right ha hli
      _ = a₀ * (lam * lam⁻¹) := by ring
      _ = a₀ := by rw [hlam, mul_one]
  have hb' : b * lam⁻¹ ^ 2 ≤ b₀ := by
    calc b * lam⁻¹ ^ 2 ≤ lam ^ 2 * b₀ * lam⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hb (pow_nonneg hli 2)
      _ = b₀ * (lam * lam⁻¹) ^ 2 := by ring
      _ = b₀ := by rw [hlam, one_pow, mul_one]
  have hη' : lam * η ≤ 1 := (mul_le_mul hlam1 hη1 hη0 zero_le_one).trans_eq (one_mul 1)
  obtain ⟨hg, hval, hdrift, hrel⟩ := hstep F hF N U v (lam * η) (a * lam⁻¹) s (b * lam⁻¹ ^ 2) hN
    (mul_nonneg hlam0.le hη0) hη' (mul_nonneg ha0 hli) ha' hs0 hs
    (mul_nonneg hb0 (pow_nonneg hli 2)) hb' (fun p ↦ (hp p).trans_eq e₂.symm)
    (by rw [e₁]; exact hW) hv
  refine ⟨fun c ↦ ?_, fun z ↦ ?_, fun z ↦ (hdrift z).trans_eq e₅, hrel⟩
  · rw [← e₃]
    exact hg c
  · rw [← e₄]
    exact hval z

end LatticeGauge
