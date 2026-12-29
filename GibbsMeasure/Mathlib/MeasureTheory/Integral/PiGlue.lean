/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiWithDensity

/-!
# Exchanging the auxiliary variables of a product of kernels

Let `B : W → 𝕜` be a weight and, for finitely many `i`, `Kᵢ : W → Cᵢ → 𝕜` and `Gᵢ : W → Eᵢ → 𝕜`
kernels with the same partial integrals, `∫ Kᵢ (w, c) dκᵢ(c) = ∫ Gᵢ (w, η) dνᵢ(η)` for every `w`.
Then (Fubini, both sides integrable)

`∫ B (w) ∏ᵢ Kᵢ (w, cᵢ) d(μ ⊗ ∏ κᵢ) = ∫ B (w) ∏ᵢ Gᵢ (w, ηᵢ) d(μ ⊗ ∏ νᵢ)`

(`integral_mul_prod_pi_eq_of_integral_eq`): the auxiliary variables `c` may be traded for `η`.
This is how the cut variables of the levels of a chain are traded for the dual (Gram) variables
of a mirror: `∫ (cut weight) = ∫ (Gram vector of one half) (Gram vector of the other half)`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ]
  {ι : Type*} [Fintype ι] {C E : ι → Type*} [∀ i, MeasurableSpace (C i)]
  [∀ i, MeasurableSpace (E i)] {κ : ∀ i, Measure (C i)} {ν : ∀ i, Measure (E i)}
  [∀ i, SigmaFinite (κ i)] [∀ i, SigmaFinite (ν i)]

/-- **Exchanging the auxiliary variables of a product of kernels**: if `∫ Kᵢ (w, ·) = ∫ Gᵢ (w, ·)`
for every `w` and `i`, then `∫ B ∏ᵢ Kᵢ = ∫ B ∏ᵢ Gᵢ` over `W` and the auxiliary variables, both
integrands being integrable. -/
theorem integral_mul_prod_pi_eq_of_integral_eq (B : W → 𝕜) (K : ∀ i, W → C i → 𝕜)
    (G : ∀ i, W → E i → 𝕜)
    (hK : Integrable (fun p : W × (∀ i, C i) ↦ B p.1 * ∏ i, K i p.1 (p.2 i))
      (μ.prod (Measure.pi κ)))
    (hG : Integrable (fun p : W × (∀ i, E i) ↦ B p.1 * ∏ i, G i p.1 (p.2 i))
      (μ.prod (Measure.pi ν)))
    (hKG : ∀ w i, ∫ c, K i w c ∂(κ i) = ∫ η, G i w η ∂(ν i)) :
    ∫ p, B p.1 * ∏ i, K i p.1 (p.2 i) ∂(μ.prod (Measure.pi κ)) =
      ∫ p, B p.1 * ∏ i, G i p.1 (p.2 i) ∂(μ.prod (Measure.pi ν)) := by
  rw [integral_prod _ hK, integral_prod _ hG]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [integral_const_mul]
  rw [integral_fintype_prod_eq_prod (f := fun i c ↦ K i w c),
    integral_fintype_prod_eq_prod (f := fun i η ↦ G i w η)]
  simp only [hKG]

omit [SFinite μ] in
open scoped ENNReal in
/-- **A weight times a product of kernels with uniformly integrable auxiliary variables is
integrable**: if `‖B‖ ≤ b` with `∫ b < ∞` and `∫ ‖Kᵢ (w, ·)‖ ≤ Mᵢ < ∞` for every `w`, then
`B (w) ∏ᵢ Kᵢ (w, cᵢ)` is integrable over `W` and the auxiliary variables. -/
theorem integrable_mul_prod_pi_of_le {B : W → 𝕜} {K : ∀ i, W → C i → 𝕜}
    (hm : Measurable fun p : W × (∀ i, C i) ↦ B p.1 * ∏ i, K i p.1 (p.2 i))
    (hKm : ∀ i w, Measurable (K i w)) {b : W → ℝ≥0∞} (hB : ∀ w, ‖B w‖ₑ ≤ b w)
    (hb : ∫⁻ w, b w ∂μ ≠ ⊤) {M : ι → ℝ≥0∞} (hM : ∀ i, M i ≠ ⊤)
    (hK : ∀ i w, ∫⁻ c, ‖K i w c‖ₑ ∂κ i ≤ M i) :
    Integrable (fun p : W × (∀ i, C i) ↦ B p.1 * ∏ i, K i p.1 (p.2 i)) (μ.prod (Measure.pi κ)) := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm (x : 𝕜) (f : ι → 𝕜) : ‖x * ∏ i, f i‖ₑ = ‖x‖ₑ * ∏ i, ‖f i‖ₑ := by
    rw [eNorm_mul, ← ofReal_norm (∏ i, f i), norm_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
    simp only [ofReal_norm]
  have hMt : ∏ i, M i ≠ ⊤ := ENNReal.prod_ne_top fun i _ ↦ hM i
  have hpt (w : W) : ∫⁻ c, ‖B w * ∏ i, K i w (c i)‖ₑ ∂(Measure.pi κ) ≤ b w * ∏ i, M i := by
    simp_rw [hnorm]
    rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_pi_prod κ fun i ↦ (hKm i w).eNorm]
    exact mul_le_mul' (hB w) (Finset.prod_le_prod fun i _ ↦ hK i w)
  calc ∫⁻ p, ‖B p.1 * ∏ i, K i p.1 (p.2 i)‖ₑ ∂(μ.prod (Measure.pi κ))
      ≤ ∫⁻ w, ∫⁻ c, ‖B w * ∏ i, K i w (c i)‖ₑ ∂(Measure.pi κ) ∂μ := lintegral_prod_le _
    _ ≤ ∫⁻ w, b w * ∏ i, M i ∂μ := lintegral_mono hpt
    _ = (∫⁻ w, b w ∂μ) * ∏ i, M i := lintegral_mul_const' _ _ hMt
    _ < ⊤ := ENNReal.mul_lt_top hb.lt_top hMt.lt_top

end MeasureTheory
