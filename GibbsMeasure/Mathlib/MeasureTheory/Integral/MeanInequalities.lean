/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hölder's inequality for a pointwise product bound

If `f ^ n ≤ g₀ ⋯ g_{n-1}` pointwise, then `(∫⁻ f)^n ≤ ∫⁻ g₀ ⋯ ∫⁻ g_{n-1}`
(`ENNReal.lintegral_pow_le_prod_lintegral`): Hölder's inequality with `n` equal exponents
(`ENNReal.lintegral_prod_norm_pow_le`) applied to `f ≤ ∏ⱼ gⱼ^{1/n}`.

This is the form in which a family of trace inequalities, one for each value of a parameter, is
integrated over the parameter: in a transfer-operator representation with a Bloch parameter `ξ`,
`|Tr(∏ⱼ Uⱼ(ξ) Xⱼ(ξ) Xⱼ(ξ)⋆)|^n ≤ ∏ⱼ Tr((Xⱼ(ξ) Xⱼ(ξ)⋆)^n)` for each `ξ` integrates to the same
inequality for the `ξ`-integrated traces.

## References

* [TP] *Terminal measure and pressure for lattice QED in three dimensions* (paper host, `TPM1`),
  Section "Gaussian domination in the zero-flux sector", proof of
  Proposition (interacting-zero-flux-domination): "Hölder in `ξ`".
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Hölder's inequality for a pointwise product bound**: if `f ^ n ≤ ∏ⱼ gⱼ` almost everywhere,
`n ≠ 0`, then `(∫⁻ f)^n ≤ ∏ⱼ ∫⁻ gⱼ`. -/
theorem lintegral_pow_le_prod_lintegral {n : ℕ} (hn : n ≠ 0) {f : α → ℝ≥0∞}
    {g : Fin n → α → ℝ≥0∞} (hg : ∀ j, AEMeasurable (g j) μ)
    (hfg : ∀ᵐ a ∂μ, f a ^ n ≤ ∏ j, g j a) :
    (∫⁻ a, f a ∂μ) ^ n ≤ ∏ j, ∫⁻ a, g j a ∂μ := by
  have h1 : ∀ᵐ a ∂μ, f a ≤ ∏ j, g j a ^ (n⁻¹ : ℝ) := by
    filter_upwards [hfg] with a ha
    rw [prod_rpow_of_nonneg (by positivity), ← pow_rpow_inv_natCast hn (f a)]
    exact rpow_le_rpow ha (by positivity)
  have h2 := lintegral_prod_norm_pow_le (μ := μ) Finset.univ (fun j _ ↦ hg j)
    (p := fun _ ↦ (n⁻¹ : ℝ)) (by simp [hn]) fun _ _ ↦ by positivity
  calc (∫⁻ a, f a ∂μ) ^ n ≤ (∫⁻ a, ∏ j, g j a ^ (n⁻¹ : ℝ) ∂μ) ^ n :=
        pow_le_pow_left' (lintegral_mono_ae h1) n
    _ ≤ (∏ j, (∫⁻ a, g j a ∂μ) ^ (n⁻¹ : ℝ)) ^ n := pow_le_pow_left' h2 n
    _ = ∏ j, ∫⁻ a, g j a ∂μ := by
        rw [← Finset.prod_pow]
        simp only [rpow_inv_natCast_pow hn]

end ENNReal
