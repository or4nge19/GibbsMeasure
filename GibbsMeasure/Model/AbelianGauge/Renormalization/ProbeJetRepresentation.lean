/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.BigOperators.PowersetComponents
public import GibbsMeasure.Mathlib.Analysis.Complex.VariableSetComponent
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The jet representation of the generating function at the level of functions

REDUCTION, premises first: the small-field representation
eq:interacting-small-field-representation of prop:interacting-complement (QED3.tex 31a47c5
l.19067–19090) and the split of the normalized generating function into its small-field part and
the normalized complement `L` enter as PREMISES at one mark `t`. WEAKER THAN THE PRINT, then: the
identity is between values of functions at the mark `t`; the print's display
eq:interacting-jet-representation is in the jet ring `𝒥` (l.19274), and the jet map (l.19276)
and the commutation of the jet with the integral (l.19322–19328) are not composed here.

* `AbelianGauge.generatingFunction_eq_mul_integral_add_of_smallFieldRepresentation`:
  `Φ̊(t) = ∏_c e^{ℓ_0(t_c)} ∫ ∏_c e^{w_c(t_c)} ∏_{|S| ≥ 2} e^{𝒢_S(t)} dv + L(t)`, by the
  decomposition of `𝒢` into its value at `0`, its singleton components and its components with
  at least two variables (`Finset.eq_add_sum_sub_add_sum_powerset_neg_one_pow_card_sdiff_zsmul`).

## References

* QED3.tex 31a47c5: l.18142–18147, l.18195–18198, l.18211, l.18413–18414, l.19067–19090,
  l.19272–19284, l.19313–19333.
-/

@[expose] public section

namespace AbelianGauge

/-- REDUCTION on eq:interacting-small-field-representation (l.19081–19084) of
prop:interacting-complement (l.19067–19090), which enters as the PREMISE `hsf` at the mark `t`:
`ν̄^{a(t)}(𝔊)/ν̄(F_N) = ∫ e^{𝒢(t;θ,A)} v_sf(dθ dA)`; and on the split of the normalized
generating function into that small-field part and the normalized complement
`L(t) = ν̄^{a(t)}(F_N \ 𝔊)/ν̄(F_N)` (l.19085–19086), the PREMISE `hΦ`, which the print uses at
l.19313–19333 without a display. WEAKER THAN THE PRINT, then: an identity of values at one mark
`t`, where the print's display is in the jet ring `𝒥` (l.19274); the jet map (l.19276) and the
commutation of the jet with the integral (l.19322–19328) are not composed here; `v` is any
measure on any measurable space (the print's `v_sf` is a finite positive measure on
`[-π,π]^3 × {A : χ_*(A) = 1}`, l.19078–19080); `𝒢(0;θ,A) = 0` (the definition l.18142–18147 at
`t = 0`) and the definition `w_c(t) = 𝒢(t e_c;θ,A) - ℓ_0(t)` (l.18211) are hypotheses.
**The jet representation of the generating function at the level of functions**
(eq:interacting-jet-representation l.19315–19321, by its proof l.19329–19333: the singleton
components of `𝒢` are `ℓ_0(t_c) + w_c(t_c)`):
`Φ̊(t) = ∏_c e^{ℓ_0(t_c)} ∫ ∏_c e^{w_c(t_c)} ∏_{|S| ≥ 2} e^{𝒢_S(t)} dv + L(t)`. Here
`e^{ℓ_0} = N_0` (l.18198), whose fourth jet is `φ_0` (l.18413–18414), and as functions
`e^{w_c} = 1 + k_{c}`, `e^{𝒢_S} = 1 + k_S` (l.19280–19282). -/
theorem generatingFunction_eq_mul_integral_add_of_smallFieldRepresentation
    {σ X : Type*} [Fintype σ] [DecidableEq σ] [MeasurableSpace X]
    {v : MeasureTheory.Measure X} {G : (σ → ℂ) → X → ℂ} {Φ Rsf L : (σ → ℂ) → ℂ}
    {ℓ₀ : ℂ → ℂ} {w : σ → ℂ → X → ℂ} {t : σ → ℂ}
    (hsf : Rsf t = ∫ x, Complex.exp (G t x) ∂v) (hΦ : Φ t = Rsf t + L t)
    (hG0 : ∀ x, G 0 x = 0)
    (hw : ∀ c x, w c (t c) x = G (Pi.single c (t c)) x - ℓ₀ (t c)) :
    Φ t = (∏ c, Complex.exp (ℓ₀ (t c))) *
        (∫ x, (∏ c, Complex.exp (w c (t c) x)) *
          ∏ S ∈ (Finset.univ : Finset σ).powerset with 2 ≤ S.card,
            Complex.exp (Function.variableSetComponent (fun s ↦ G s x) S t) ∂v) + L t := by
  have hsingle : ∀ c, Function.restrictCoordinates {c} t = Pi.single c (t c) := by
    intro c
    funext i
    rw [Function.restrictCoordinates_apply, Pi.single_apply]
    by_cases h : i = c
    · subst h
      simp
    · simp [h]
  have hpt : ∀ x, Complex.exp (G t x) = (∏ c, Complex.exp (ℓ₀ (t c))) *
      ((∏ c, Complex.exp (w c (t c) x)) *
        ∏ S ∈ (Finset.univ : Finset σ).powerset with 2 ≤ S.card,
          Complex.exp (Function.variableSetComponent (fun s ↦ G s x) S t)) := by
    intro x
    have h := Finset.eq_add_sum_sub_add_sum_powerset_neg_one_pow_card_sdiff_zsmul
      (fun C ↦ G (Function.restrictCoordinates C t) x) Finset.univ
    simp only [Function.restrictCoordinates_univ, Function.restrictCoordinates_empty, hG0,
      sub_zero, zero_add, hsingle] at h
    calc Complex.exp (G t x)
        = Complex.exp (∑ c, G (Pi.single c (t c)) x +
            ∑ S ∈ (Finset.univ : Finset σ).powerset with 2 ≤ S.card,
              Function.variableSetComponent (fun s ↦ G s x) S t) := by
          rw [h]
          rfl
      _ = (∏ c, (Complex.exp (ℓ₀ (t c)) * Complex.exp (w c (t c) x))) *
            ∏ S ∈ (Finset.univ : Finset σ).powerset with 2 ≤ S.card,
              Complex.exp (Function.variableSetComponent (fun s ↦ G s x) S t) := by
          rw [Complex.exp_add, Complex.exp_sum, Complex.exp_sum]
          congr 1
          refine Finset.prod_congr rfl fun c _ ↦ ?_
          rw [← Complex.exp_add, hw c x]
          congr 1
          ring
      _ = _ := by rw [Finset.prod_mul_distrib, mul_assoc]
  rw [hΦ, hsf, ← MeasureTheory.integral_const_mul]
  simp only [hpt]

end AbelianGauge
