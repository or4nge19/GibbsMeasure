/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorMixedDeriv
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceError

/-!
# The reference error of the interacting response for the print's `Θ_m^{(0)}`

QED3.tex 31a47c5, thm:interacting-reference-error, eq:interacting-Theta-bound (l.19335–19345),
for `Θ_m^{(0)} = |(∏_c (∂_{t_c}^m - c_m) Φ̊)(0)|^{1/N_*}` of eq:interacting-reference-error
(l.17907–17913), through the identity `(Θ_m^{(0)})^{N_*} = |ℓ(Φ̊)|` of the proof (l.19360–19363).

* `AbelianGauge.rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation`: a REDUCTION on the
  premises of `AbelianGauge.norm_tensorFunctional_taylor_le_of_smallFieldRepresentation`:
  `Θ ≤ m! r^{-m} (2 e κ^s + λ) ≤ 8 m! r^{-m} κ^s`.
-/

@[expose] public section

open Finset MvPolynomial

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: as
`norm_tensorFunctional_taylor_le_of_smallFieldRepresentation` (a parameter `κ ≤ 1` with `2 M_1 ≤ κ`
in place of `κ̄_1 = 6 e_*^{1/4-9ε}` and of the constant `3` of eq:interacting-one-cell-error, the
one-cell error on a circle `|t| = R` with `2r ≤ R`, the derivative order `d` any of `1, …, 4`, the
measurability, the torus bound and the continuity of `𝒢` as hypotheses, `v` any finite measure of
mass at most one), with the fourth jet of `L` read from its Taylor polynomial of order `4 |σ|`;
`Φ̊` at real marks is a function `ψ` equal to `Φ̊` on the real box (the print: `Φ̊(e z)` is an
expectation of real exponentials, l.17030–17034) and `c_d = N_0^{(d)}(0)` is real (`hc₀`; `ℓ_0` is
real on the real axis, l.18200–18202).
**thm:interacting-reference-error, eq:interacting-Theta-bound for `Θ_d^{(0)}`** (QED3.tex 31a47c5
l.19335–19345, `Θ_d^{(0)}` of eq:interacting-reference-error l.17907–17913, the identity of
l.19363), a REDUCTION. PREMISES, named first: those of
`norm_tensorFunctional_taylor_le_of_smallFieldRepresentation` (`hμ1`, `hsf`, `hΦ`, `hLa`, `hL4`,
`hmix`, `hϖ`, `hw1`, `hw1M`). With `Θ = |∏_{c ∈ cs} (∂_{t_c}^d - c_d) ψ (0)|^{1/N_*}`
(`ProbabilityTheory.centeredMixedDeriv`, `cs` an enumeration of the cells without repetitions):
`Θ ≤ d! r^{-d} (2 e κ^s + λ_L) ≤ 8 d! r^{-d} κ^s`. -/
theorem rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation
    {σ Ω : Type*} [Fintype σ] [DecidableEq σ] [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {G : (σ → ℂ) → Ω → ℂ} {Φ Rsf L : (σ → ℂ) → ℂ} {ℓ₀ : ℂ → ℂ} {w : σ → ℂ → Ω → ℂ}
    {tx ρ B r R M₁ κ s ϖ ϖp ν : ℝ} {d : ℕ}
    (hμ1 : μ.real Set.univ ≤ 1)
    (hsf : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2),
      Rsf t = ∫ x, Complex.exp (G t x) ∂μ)
    (hΦ : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + L t)
    (hLa : DifferentiableOn ℂ L (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hL4 : weightedCoeffNorm r
      (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ 4),
        monomial β ((∑ n ∈ range (4 * Fintype.card σ + 1), ∑ v : Fin n → σ,
          C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n L 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff β)) ≤
        ν ^ Fintype.card σ)
    (hmix : ∀ x (S : Finset σ), 2 ≤ S.card → ∀ t : σ → ℂ, (∀ c, ‖t c‖ ≤ tx / 2) →
      ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ) (hϖ : ϖ ≤ ϖp)
    (hw1 : ∀ x c, DiffContOnCl ℂ (fun s ↦ w c s x) (Metric.ball 0 R))
    (hw1M : ∀ x c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖w c z x‖ ≤ M₁)
    {ψ : (σ → ℝ) → ℝ}
    (hψ : ∀ x : σ → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ))
    {c₀ : ℝ} (hc₀ : (c₀ : ℂ) = iteratedDeriv d (fun s ↦ Complex.exp (ℓ₀ s)) 0)
    {cs : List σ} (hcs : cs.Nodup) (hcsu : ∀ i, i ∈ cs)
    (htx : 0 < tx)
    (hΦa : DifferentiableOn ℂ Φ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGa : ∀ x, DifferentiableOn ℂ (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGc : ∀ x, ContinuousOn (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ ↦ Metric.closedBall (0 : ℂ) (tx / 2)))
    (hGm : ∀ t, Measurable fun x ↦ G t x) (hρ : 0 < ρ) (hρx : ρ < tx / 2)
    (hGb : ∀ x (t : σ → ℂ), (∀ c, ‖t c‖ = ρ) → ‖Complex.exp (G t x)‖ ≤ B)
    (hG0 : ∀ x, G 0 x = 0) (hℓ₀0 : ℓ₀ 0 = 0)
    (hw : ∀ c s x, w c s x = G (Pi.single c s) x - ℓ₀ s)
    (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2)))
    (hN : DiffContOnCl ℂ (fun s ↦ Complex.exp (ℓ₀ s)) (Metric.ball 0 (4 * r)))
    (hN1 : ∀ z ∈ Metric.sphere (0 : ℂ) (4 * r), ‖Complex.exp (ℓ₀ z) - 1‖ ≤ 1 / 2)
    (hr : 0 < r) (hrR : 2 * r ≤ R) (hrx : 2 * r ≤ tx / 2) (hκ0 : 0 ≤ κ) (hM₁ : 2 * M₁ ≤ κ)
    (hκ1 : κ ≤ 1) (hs0 : 0 ≤ s) (hjet : 2 * ϖp ≤ κ ^ Fintype.card σ)
    (hNκ : (Fintype.card σ : ℝ) * κ ^ (1 - s) ≤ 1 / 2) (hN2 : 2 ≤ Fintype.card σ) (hν : 0 ≤ ν)
    (hνκ : ν ≤ κ ^ s) (hd0 : d ≠ 0) (hd4 : d ≤ 4) :
    |ProbabilityTheory.centeredMixedDeriv d c₀ cs ψ| ^ (1 / (Fintype.card σ : ℝ)) ≤
        (d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ ^ s + ν) ∧
      (d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ ^ s + ν) ≤
        8 * (d.factorial : ℝ) / r ^ d * κ ^ s := by
  have hN0 : Fintype.card σ ≠ 0 := by omega
  have h := norm_tensorFunctional_taylor_le_of_smallFieldRepresentation
    (m := 4 * Fintype.card σ) (m' := 4 * Fintype.card σ) hμ1 hsf hΦ hLa hL4 hmix hϖ hw1 hw1M
    htx hΦa hGa hGc hGm hρ hρx hGb hG0 hℓ₀0 hw hℓ₀ hN hN1 hr hrR hrx hκ0 hM₁ hκ1 hs0 hjet hNκ
    hN2 hν hνκ hd0 hd4 le_rfl le_rfl
  have hid := centeredMixedDeriv_eq_tensorFunctional_sum_taylor (by linarith : (0 : ℝ) < tx / 2)
    hΦa hψ d c₀ hcs hcsu (M := 4 * Fintype.card σ) (Nat.mul_le_mul_right _ hd4)
  rw [hc₀] at hid
  rw [← hid, Complex.norm_real, Real.norm_eq_abs] at h
  have hX0 : 0 ≤ (d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ ^ s + ν) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _))
      (add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hκ0 _)) hν)
  have hY0 : 0 ≤ 8 * (d.factorial : ℝ) / r ^ d * κ ^ s :=
    mul_nonneg (div_nonneg (by positivity) (pow_nonneg hr.le _)) (Real.rpow_nonneg hκ0 _)
  refine ⟨?_, (pow_le_pow_iff_left₀ hX0 hY0 hN0).1 h.2⟩
  calc |ProbabilityTheory.centeredMixedDeriv d c₀ cs ψ| ^ (1 / (Fintype.card σ : ℝ))
      ≤ (((d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ ^ s + ν)) ^ Fintype.card σ) ^
          (1 / (Fintype.card σ : ℝ)) :=
        Real.rpow_le_rpow (abs_nonneg _) h.1 (by positivity)
    _ = _ := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast hX0 hN0

end AbelianGauge
