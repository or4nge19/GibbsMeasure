/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitaryDensity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Haar measure of exponential balls in `SU(n)` and the real normalizer lower bound

Research note RS18, round 2, §12.2: the normalizing integral of T. Bałaban, CMP 122 (1989) 355,
(1.2), p. 358, over the free links of a box, with product Haar measure, is bounded below by
integrating a lower bound of the integrand over a small exponential neighbourhood (12.5); the
Haar factor `(σ₀ g^m)^n` of that neighbourhood is the prefactor `E_k(Λ)` of (1.10) (12.3).

* `Matrix.specialUnitaryGroup.exists_le_measure_image_expTracelessPart_ball`: for every Haar
  probability `μ` on `SU(n)` and additive Haar measure `ν` on `tracelessSelfAdjoint n` there are
  `r₀ > 0` and `0 < c < ∞` with, for `0 < ρ ≤ r₀`, `2 ρ ≤ 1`,
  `c e^{-m (2ρ)²/12} ρ^m ν(B₁) ≤ μ (exp (i B_ρ))`, `m = n² - 1`, `B_ρ` the ball of radius `ρ`
  (operator norm), and `exp (i B_ρ)` open. From the density of Haar measure in exponential
  coordinates and the Jacobian bound (12.2)
  (`eventually_exists_expChart_withDensity`,
  `exp_neg_card_sq_sub_one_mul_sq_div_twelve_le_det_expCoordDeriv`); with `ρ = g ρ_B` the
  factor `ρ^m = g^m ρ_B^m` is the `g^m` of (12.3).
* `MeasureTheory.Measure.pow_mul_le_lintegral_pi`: a function at least `a` on the product
  `sᶥ` of a set of measure at least `b` has integral at least `b^|ι| a` for the product measure.
* `Matrix.specialUnitaryGroup.exists_le_lintegral_pi_expTracelessPart`: together, an integrand
  at least `a` on the exponential polyball `{exp (i X) : ‖X_e‖ < ρ}` has product Haar integral at
  least `(c e^{-m(2ρ)²/12} ρ^m ν(B₁))^{|ι|} a`, with `r₀`, `c` independent of `ι`, `ρ`, `F`: the
  real lower bound (12.5) once `a` is the lower bound of the actual exponent on the polyball.

The actual exponent bounds (`Λ_K`, `u`), the upper bound (12.6) (Gaussian integral in
Hilbert–Schmidt coordinates) and the complex continuation (`d_K`, `d_ℓ`, `d_r` of (12.7)) are not
here.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Matrix.Norms.L2Operator

namespace MeasureTheory.Measure

/-- **Product lower bound**: if `b ≤ μ s` and `a ≤ F x` whenever every coordinate of `x` lies in
`s`, then `b ^ |ι| a ≤ ∫⁻ F d(μ^ι)`. -/
theorem pow_mul_le_lintegral_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {s : Set α} (hs : MeasurableSet s) {a b : ℝ≥0∞} (hb : b ≤ μ s)
    {F : (ι → α) → ℝ≥0∞} (hF : ∀ x, (∀ i, x i ∈ s) → a ≤ F x) :
    b ^ Fintype.card ι * a ≤ ∫⁻ x, F x ∂(Measure.pi fun _ : ι ↦ μ) := by
  classical
  calc b ^ Fintype.card ι * a ≤ μ s ^ Fintype.card ι * a := by gcongr
    _ = ∫⁻ x, (univ.pi fun _ : ι ↦ s).indicator (fun _ ↦ a) x ∂(Measure.pi fun _ : ι ↦ μ) := by
        rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ ↦ hs), Measure.pi_pi,
          Finset.prod_const, Finset.card_univ, mul_comm]
    _ ≤ ∫⁻ x, F x ∂(Measure.pi fun _ : ι ↦ μ) := lintegral_mono fun x ↦ by
        by_cases hx : x ∈ univ.pi fun _ : ι ↦ s
        · rw [indicator_of_mem hx]
          exact hF x fun i ↦ hx i (mem_univ i)
        · rw [indicator_of_notMem hx]
          exact zero_le

end MeasureTheory.Measure

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  [MeasurableSpace (tracelessSelfAdjoint n)] [BorelSpace (tracelessSelfAdjoint n)]

/-- **Haar measure of a small exponential ball** (RS18 (12.1)–(12.3)): there are `r₀ > 0` and
`0 < c < ∞` such that for `0 < ρ ≤ r₀` with `2 ρ ≤ 1` the image `exp (i B_ρ)` of the ball of
radius `ρ` is open and `c e^{-m (2ρ)²/12} ρ^m ν(B₁) ≤ μ (exp (i B_ρ))`, `m = n² - 1`. -/
theorem exists_le_measure_image_expTracelessPart_ball (μ : Measure (specialUnitaryGroup n ℂ))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure (tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] :
    ∃ r₀ > 0, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → 2 * ρ ≤ 1 →
      IsOpen ((fun X ↦ expTracelessPart (tracelessToSelfAdjoint n X)) '' ball 0 ρ) ∧
      c * ENNReal.ofReal (Real.exp (-((Fintype.card n ^ 2 - 1 : ℕ) * (2 * ρ) ^ 2) / 12) *
          ρ ^ (Fintype.card n ^ 2 - 1)) * ν (ball 0 1) ≤
        μ ((fun X ↦ expTracelessPart (tracelessToSelfAdjoint n X)) '' ball 0 ρ) := by
  obtain ⟨r₁, ⟨e, hsrc, htgt, -, hsymm, c, hc0, hctop, hmap⟩, hr₁⟩ :=
    ((eventually_exists_expChart_withDensity μ ν).and self_mem_nhdsWithin).exists
  refine ⟨r₁, hr₁, c, hc0, hctop, fun ρ hρ hρr hρ2 ↦ ?_⟩
  have hsub : ball (0 : tracelessSelfAdjoint n) ρ ⊆ e.target := htgt ▸ ball_subset_ball hρr
  have himg : (fun X ↦ expTracelessPart (tracelessToSelfAdjoint n X)) '' ball 0 ρ =
      e.symm '' ball 0 ρ := by
    refine image_congr fun X _ ↦ Subtype.ext ?_
    rw [hsymm, coe_expTracelessPart, tracelessPart_tracelessToSelfAdjoint]
  obtain ⟨hμ, -, -⟩ := measure_image_expTracelessPart_ball_eq htgt hsymm hc0 hmap hρ hρr
  refine ⟨himg ▸ e.symm.isOpen_image_of_subset_source isOpen_ball hsub, ?_⟩
  have hball : ν (ball 0 ρ) =
      ENNReal.ofReal (ρ ^ (Fintype.card n ^ 2 - 1)) * ν (ball 0 1) := by
    rw [Measure.addHaar_ball_of_pos _ _ hρ, finrank_tracelessSelfAdjoint]
  have hlow : ENNReal.ofReal (Real.exp (-((Fintype.card n ^ 2 - 1 : ℕ) * (2 * ρ) ^ 2) / 12)) *
      ν (ball 0 ρ) ≤ ∫⁻ X in ball 0 ρ, ENNReal.ofReal
        |(Unitary.expCoordDeriv (tracelessToSelfAdjoint n) (tracelessPart n) X).det| ∂ν := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
    have hXle : ‖X‖ ≤ ρ := (mem_ball_zero_iff.1 hX).le
    have h2 : 2 * ‖X‖ ≤ 1 := by linarith
    refine le_trans ?_ ((exp_neg_card_sq_sub_one_mul_sq_div_twelve_le_det_expCoordDeriv
      h2).1.trans (le_abs_self _))
    gcongr
  rw [hμ]
  calc c * ENNReal.ofReal (Real.exp (-((Fintype.card n ^ 2 - 1 : ℕ) * (2 * ρ) ^ 2) / 12) *
          ρ ^ (Fintype.card n ^ 2 - 1)) * ν (ball 0 1)
      = c * (ENNReal.ofReal (Real.exp (-((Fintype.card n ^ 2 - 1 : ℕ) * (2 * ρ) ^ 2) / 12)) *
          ν (ball 0 ρ)) := by
        rw [hball, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring
    _ ≤ _ := by gcongr

universe u in
/-- **The Haar part of the real normalizer lower bound** (RS18 (12.3), (12.5)): there are
`r₀ > 0` and `0 < c < ∞` such that for every finite set `ι` of free links, `0 < ρ ≤ r₀`,
`2 ρ ≤ 1`, and every integrand `F` at least `a` on the exponential polyball
`{(exp (i X_e))_e : ‖X_e‖ < ρ}`, the product Haar integral of `F` is at least
`(c e^{-m (2ρ)²/12} ρ^m ν(B₁))^{|ι|} a`. -/
theorem exists_le_lintegral_pi_expTracelessPart (μ : Measure (specialUnitaryGroup n ℂ))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure (tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] :
    ∃ r₀ > 0, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ (ι : Type u) [Fintype ι] (ρ : ℝ) (a : ℝ≥0∞)
      (F : (ι → specialUnitaryGroup n ℂ) → ℝ≥0∞), 0 < ρ → ρ ≤ r₀ → 2 * ρ ≤ 1 →
      (∀ X : ι → tracelessSelfAdjoint n, (∀ i, ‖X i‖ < ρ) →
        a ≤ F fun i ↦ expTracelessPart (tracelessToSelfAdjoint n (X i))) →
      (c * ENNReal.ofReal (Real.exp (-((Fintype.card n ^ 2 - 1 : ℕ) * (2 * ρ) ^ 2) / 12) *
          ρ ^ (Fintype.card n ^ 2 - 1)) * ν (ball 0 1)) ^ Fintype.card ι * a ≤
        ∫⁻ V, F V ∂(Measure.pi fun _ : ι ↦ μ) := by
  obtain ⟨r₀, hr₀, c, hc0, hctop, h⟩ := exists_le_measure_image_expTracelessPart_ball μ ν
  refine ⟨r₀, hr₀, c, hc0, hctop, fun ι _ ρ a F hρ hρr hρ2 hF ↦ ?_⟩
  obtain ⟨hopen, hle⟩ := h ρ hρ hρr hρ2
  refine Measure.pow_mul_le_lintegral_pi μ hopen.measurableSet hle fun x hx ↦ ?_
  choose X hX hXx using hx
  have hx' : x = fun i ↦ expTracelessPart (tracelessToSelfAdjoint n (X i)) :=
    (funext hXx).symm
  rw [hx']
  exact hF X fun i ↦ mem_ball_zero_iff.1 (hX i)

end Matrix.specialUnitaryGroup
