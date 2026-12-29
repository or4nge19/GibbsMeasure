/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldLogBound
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The small-field integral has modulus at most two

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19191–19204: "The small-field
integral has modulus at most `2`": on the polydisc `|t|_∞ ≤ t_2` the integrand `e^{𝒢(t; θ, A)}`
has modulus at most two at every point carrying the small-field measure `v_sf`, whose mass is at
most one.

* `AbelianGauge.norm_integral_cexp_le_two_of_components`: `|∫ e^{𝒢(t; ·)} dv_sf| ≤ 2`.
-/

@[expose] public section

open MeasureTheory

namespace AbelianGauge

/-- REDUCTION, premises first: `hℓ`, `hw`, `hmix`, `hG0`, the premises of
`norm_le_half_and_norm_cexp_le_two_of_components` for the logarithm `𝒢(·; x)` at every point `x`
of a set `S` off which `v` vanishes (the order-two and order-one Schwarz steps of the singleton
components, l.19191–19195, and eq:interacting-mixed-logarithm, l.18974–18978, for the components
of at least two cells). Weaker than the print, said next: `v` is any finite measure of mass at
most one null off `S`; the scalar conditions are those of
`norm_le_half_and_norm_cexp_le_two_of_components`.
**The small-field integral has modulus at most two** (QED3.tex 31a47c5, proof of
prop:interacting-complement l.19191–19204): `‖∫ e^{𝒢(t; x)} v(dx)‖ ≤ 2` for every mark of the
closed polydisc of radius `t_2`. -/
theorem norm_integral_cexp_le_two_of_components {σ : Type*} [Fintype σ] [DecidableEq σ]
    {E : Type*} [MeasurableSpace E] (v : Measure E) [IsFiniteMeasure v]
    (hv1 : v.real Set.univ ≤ 1) {S : Set E} (hS : v Sᶜ = 0) {G : (σ → ℂ) → E → ℂ}
    {ℓ₀ : E → σ → ℂ → ℂ} {B₀ tx t₂ ϖp κ s : ℝ} {N : ℕ}
    (hℓ : ∀ x ∈ S, ∀ c, ∀ z : ℂ, ‖z‖ ≤ t₂ → ‖ℓ₀ x c z‖ ≤ B₀ * ‖z‖ ^ 2 / tx ^ 2)
    (hw : ∀ x ∈ S, ∀ c, ∀ z : ℂ, ‖z‖ ≤ t₂ →
      ‖G (Pi.single c z) x - ℓ₀ x c z‖ ≤ 3 / 8 * ‖z‖ / tx)
    (hmix : ∀ x ∈ S, ∀ T : Finset σ, 2 ≤ T.card → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ t₂) →
      ‖Function.variableSetComponent (fun t ↦ G t x) T t‖ ≤ ϖp)
    (hG0 : ∀ x ∈ S, G 0 x = 0) (hB₀ : B₀ ≤ 1 / 4) (htx : 0 < tx) (ht₂ : 0 ≤ t₂)
    (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N) (hs0 : 0 < s) (hs1 : s < 1) (hκ : 0 ≤ κ)
    (hsep : 2 * ϖp ≤ κ ^ N) (hNκ : (N : ℝ) * κ ^ (1 - s) ≤ 1 / 2)
    (h8 : 8 * (N : ℝ) * t₂ ≤ tx) (t : σ → ℂ) (ht : ∀ c, ‖t c‖ ≤ t₂) :
    ‖∫ x, Complex.exp (G t x) ∂v‖ ≤ 2 := by
  have hae : ∀ᵐ x ∂v, ‖Complex.exp (G t x)‖ ≤ 2 := by
    filter_upwards [mem_ae_iff.2 hS] with x hx
    exact (norm_le_half_and_norm_cexp_le_two_of_components (G := fun t ↦ G t x) (hℓ x hx)
      (hw x hx) (hmix x hx) (hG0 x hx) hB₀ htx ht₂ hN hN1 hs0 hs1 hκ hsep hNκ h8 t ht).2
  calc ‖∫ x, Complex.exp (G t x) ∂v‖ ≤ 2 * v.real Set.univ :=
        norm_integral_le_of_norm_le_const hae
    _ ≤ 2 := mul_le_of_le_one_right (by norm_num) hv1

end AbelianGauge
