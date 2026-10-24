/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.ParametricIntegralExp
public import GibbsMeasure.Mathlib.Probability.Moments.Hermite
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Hermite insertions against sources with exponential moments

This file extends the finite-cell Wick product identity
`integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv` of
`GibbsMeasure.Mathlib.Probability.Moments.Hermite` from bounded sources to sources with
exponential moments. The induction on the list of sources differentiates in one source at a
time; the bounded weight of the bounded case is replaced by a weight `G` with every `e^{r S} G`
integrable, `S` an envelope of all sources. The weight `e^{-v (q t)²/2} e^{q t X_i} G` produced
at each step stays in this class, and so do Hermite insertions (`|x|^k ≤ k! e^{|x|}`).

## Main statements

* `integral_scaledHermite_mul_eq_iteratedDeriv_of_integrable_exp`: for `|X| ≤ S`,
  `∫ Hₙ(X; v) G = ∂ₜⁿ (e^{-v t²/2} ∫ e^{t X} G)|ₜ₌₀`.
* `integrable_exp_mul_prod_pow_mul_scaledHermite_sub_mul`: products of centred Hermite
  insertions keep every `e^{r S} G` integrable.
* `integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv_of_integrable_exp`: **the Wick
  product identity under a common exponential envelope**, on an arbitrary measure.
* `integrable_exp_mul_sum_abs`: on a finite measure, the two-sided exponential moments of the
  `X i` give every exponential moment of `∑ᵢ |X i|` (`e^a e^b ≤ e^{2a} + e^{2b}`).
* `integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv_of_integrable_exp_mul`: **the
  Wick product identity for sources with all exponential moments** and a bounded weight, on a
  finite measure (envelope `S = ∑ᵢ |X i|`).
* `HasSubgaussianMGF.of_lintegral_exp_mul_le`: `∫⁻ e^{t X} ≤ e^{c t²/2}` for all `t` gives
  `HasSubgaussianMGF X c μ`; `HasSubgaussianMGF.mono`: monotonicity in the parameter.
* `integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv_of_hasSubgaussianMGF`: the
  Wick product identity for sub-Gaussian sources.

## References

* [RRM1] *Reference response*, Proposition 3.2, `eq:external-Wick-product`
  (QED3/Submanuscripts/Reference response (RR1)/RRM1.tex, lines 1472--1517): differentiation of
  the compensated generating function under the expectation, with an exponential majorant.
* T09, `AbelianGauge.lintegral_exp_pairing_map_zeroFluxLaw_le`: the Gaussian bound consumed by
  `HasSubgaussianMGF.of_lintegral_exp_mul_le` in `GibbsMeasure.Model.AbelianGauge.ZeroFluxWick`.

## Searches

At the pin `d13f23b7`: `Polynomial.hermite` (`RingTheory/Polynomial/Hermite`) is the
variance-one probabilists' polynomial, with no moment identity; `ProbabilityTheory.mgf`,
`iteratedDeriv_mgf` and `analyticOn_mgf` (`Probability/Moments/MGFAnalytic`) treat one source
and `G = 1`; `integrable_exp_mul_abs` and `aemeasurable_of_integrable_exp_mul`
(`Probability/Moments/IntegrableExpMul`) are consumed; `HasSubgaussianMGF` has no constructor
from a lower-integral bound (`grep -n lintegral Mathlib/Probability/Moments/SubGaussian.lean`).
The carrier `GibbsMeasure.Mathlib.Probability.Moments.Hermite` needs bounded sources and weight.
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### One source under an exponential envelope -/

section OneSource

variable {X S G : Ω → ℝ}

/-- **Hermite insertion against an exponentially integrable weight.** If `|X| ≤ S` and every
`e^{r S} G` is integrable, inserting `Hₙ(X; v)` is the `n`-th derivative at zero of the
quadratically compensated moment-generating integral. -/
theorem integral_scaledHermite_mul_eq_iteratedDeriv_of_integrable_exp
    (hX : AEStronglyMeasurable X μ) (hXS : ∀ ω, |X ω| ≤ S ω)
    (hSG : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * G ω) μ) (n : ℕ) (v : ℝ) :
    ∫ ω, scaledHermite n v (X ω) * G ω ∂μ =
      iteratedDeriv n (fun t : ℝ ↦
        Real.exp (-v * t ^ 2 / 2) * ∫ ω, Real.exp (t * X ω) * G ω ∂μ) 0 := by
  have hint (k : ℕ) : Integrable (fun ω ↦ X ω ^ k * G ω) μ := by
    simpa using integrable_exp_mul_mul_pow_mul hX hXS hSG k 0
  have hrewrite : (fun ω ↦ scaledHermite n v (X ω) * G ω) = fun ω ↦
      ∑ i ∈ range (n + 1), ((n.choose i : ℝ) *
        iteratedDeriv i (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0) *
          (X ω ^ (n - i) * G ω) := by
    funext ω
    simp only [scaledHermite, sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hrewrite, integral_finsetSum _ fun i _ ↦ (hint (n - i)).const_mul _]
  simp_rw [integral_const_mul]
  change _ = iteratedDeriv n ((fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) *
    fun t ↦ ∫ ω, Real.exp (t * X ω) * G ω ∂μ) 0
  rw [iteratedDeriv_mul (by fun_prop) (contDiff_integral_exp_mul_mul hX hXS hSG).contDiffAt]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_integral_exp_mul_mul hX hXS hSG]
  simp

/-- A scalar source rescaling can be placed either on a Hermite insertion or on its compensated
moment-generating function, for an exponentially integrable weight. -/
theorem integral_pow_mul_scaledHermite_mul_eq_iteratedDeriv_of_integrable_exp
    (hX : AEStronglyMeasurable X μ) (hXS : ∀ ω, |X ω| ≤ S ω)
    (hSG : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * G ω) μ) (n : ℕ) (v q : ℝ) :
    ∫ ω, q ^ n * scaledHermite n v (X ω) * G ω ∂μ =
      iteratedDeriv n (fun t : ℝ ↦
        Real.exp (-v * (q * t) ^ 2 / 2) *
          ∫ ω, Real.exp (q * t * X ω) * G ω ∂μ) 0 := by
  have hcore := integral_scaledHermite_mul_eq_iteratedDeriv_of_integrable_exp
    (hX.const_mul q) (S := fun ω ↦ |q| * S ω)
    (fun ω ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hXS ω) (abs_nonneg q))
    (fun r ↦ by simpa only [mul_assoc] using hSG (r * |q|)) n (q ^ 2 * v)
  rw [show (fun t : ℝ => Real.exp (-(q ^ 2 * v) * t ^ 2 / 2) *
      ∫ ω, Real.exp (t * (q * X ω)) * G ω ∂μ) = fun t =>
        Real.exp (-v * (q * t) ^ 2 / 2) *
          ∫ ω, Real.exp (q * t * X ω) * G ω ∂μ by
    funext t
    have hint : (∫ ω, Real.exp (t * (q * X ω)) * G ω ∂μ) =
        ∫ ω, Real.exp (q * t * X ω) * G ω ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      refine congrArg (fun u : ℝ ↦ Real.exp u * G ω) ?_
      ring
    rw [hint, show -(q ^ 2 * v) * t ^ 2 / 2 = -v * (q * t) ^ 2 / 2 by ring]] at hcore
  rw [← hcore]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change q ^ n * scaledHermite n v (X ω) * G ω =
    scaledHermite n (q ^ 2 * v) (q * X ω) * G ω
  rw [scaledHermite_mul n v q (X ω)]

/-- Hermite insertions preserve integrability against every exponential weight of an
envelope `S ≥ |X|`. -/
theorem integrable_exp_mul_scaledHermite_mul (hX : AEStronglyMeasurable X μ)
    (hXS : ∀ ω, |X ω| ≤ S ω)
    (hSG : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * G ω) μ) (n : ℕ) (v r : ℝ) :
    Integrable (fun ω ↦ Real.exp (r * S ω) * (scaledHermite n v (X ω) * G ω)) μ := by
  have h : (fun ω ↦ Real.exp (r * S ω) * (scaledHermite n v (X ω) * G ω)) = fun ω ↦
      ∑ i ∈ range (n + 1), ((n.choose i : ℝ) *
        iteratedDeriv i (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0) *
          (Real.exp (r * S ω) * (X ω ^ (n - i) * G ω)) := by
    funext ω
    simp only [scaledHermite, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h]
  exact integrable_finsetSum _ fun i _ ↦
    (integrable_exp_mul_mul_pow_mul hX hXS hSG _ r).const_mul _

/-- Centred, rescaled Hermite insertions preserve integrability against every exponential
weight of an envelope `S ≥ |X|`. -/
theorem integrable_exp_mul_pow_mul_scaledHermite_sub_mul (hX : AEStronglyMeasurable X μ)
    (hXS : ∀ ω, |X ω| ≤ S ω)
    (hSG : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * G ω) μ) (n : ℕ) (v q c r : ℝ) :
    Integrable (fun ω ↦
      Real.exp (r * S ω) * ((q ^ n * scaledHermite n v (X ω) - c) * G ω)) μ := by
  refine (((integrable_exp_mul_scaledHermite_mul hX hXS hSG n v r).const_mul (q ^ n)).sub
    ((hSG r).const_mul c)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply]
  ring

end OneSource

/-! ### Several sources under a common exponential envelope -/

section Product

variable {X : ι → Ω → ℝ} {S G : Ω → ℝ}

/-- Finite products of centred, rescaled Hermite insertions of sources dominated by `S`
preserve integrability against every exponential weight of `S`. -/
theorem integrable_exp_mul_prod_pow_mul_scaledHermite_sub_mul
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (s : Finset ι) (hXS : ∀ i ∈ s, ∀ ω, |X i ω| ≤ S ω)
    (hSG : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * G ω) μ) (n : ℕ) (v q c r : ℝ) :
    Integrable (fun ω ↦ Real.exp (r * S ω) *
      ((∏ i ∈ s, (q ^ n * scaledHermite n v (X i ω) - c)) * G ω)) μ := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => simpa using hSG r
  | insert j s hj ih =>
    refine (integrable_exp_mul_pow_mul_scaledHermite_sub_mul (hX j) (hXS j (mem_insert_self j s))
      (ih fun i hi ↦ hXS i (mem_insert_of_mem hi)) n v q c r).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [prod_insert hj]
    ring

variable [DecidableEq ι]

/-- **Finite-cell Wick product identity for sources with exponential moments**
([RRM1, Proposition 3.2, `eq:external-Wick-product`, lines 1472--1517]). If the distinct sources
`X i`, `i ∈ l`, are dominated by a common envelope `S` and every `e^{r S} G` is integrable, the
integral of a product of centred scaled-Hermite insertions is the corresponding mixed centred
derivative of the jointly compensated moment-generating function. No finiteness of `μ` is
used. -/
theorem integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv_of_integrable_exp
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (m : ℕ) (v q c : ℝ)
    (hSG : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * G ω) μ) (l : List ι)
    (hl : l.Nodup) (hXS : ∀ i ∈ l, ∀ ω, |X i ω| ≤ S ω) :
    ∫ ω, (∏ i ∈ l.toFinset, (q ^ m * scaledHermite m v (X i ω) - c)) * G ω ∂μ =
      centeredMixedDeriv m c l (fun z =>
        Real.exp (-v * (∑ i ∈ l.toFinset, (q * z i) ^ 2) / 2) *
          ∫ ω, Real.exp (∑ i ∈ l.toFinset, q * z i * X i ω) * G ω ∂μ) := by
  induction l generalizing G with
  | nil => simp [centeredMixedDeriv]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hil : i ∉ l.toFinset := by simpa using hl.1
    have hXSi : ∀ ω, |X i ω| ≤ S ω := hXS i List.mem_cons_self
    have hXSl : ∀ j ∈ l, ∀ ω, |X j ω| ≤ S ω := fun j hj ↦ hXS j (List.mem_cons_of_mem i hj)
    let Y : Ω → ℝ := fun ω =>
      (∏ j ∈ l.toFinset, (q ^ m * scaledHermite m v (X j ω) - c)) * G ω
    have hYS : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * Y ω) μ :=
      integrable_exp_mul_prod_pow_mul_scaledHermite_sub_mul hX l.toFinset
        (fun j hj ↦ hXSl j (List.mem_toFinset.1 hj)) hSG m v q c
    have hinner : (fun t => centeredMixedDeriv m c l (fun z =>
        Real.exp (-v * (∑ j ∈ (i :: l).toFinset, (q * Function.update z i t j) ^ 2) / 2) *
          ∫ ω, Real.exp (∑ j ∈ (i :: l).toFinset,
            q * Function.update z i t j * X j ω) * G ω ∂μ)) =
        fun t => ∫ ω, Real.exp (-v * (q * t) ^ 2 / 2) *
          Real.exp (q * t * X i ω) * Y ω ∂μ := by
      funext t
      let Gt : Ω → ℝ := fun ω =>
        (Real.exp (-v * (q * t) ^ 2 / 2) * Real.exp (q * t * X i ω)) * G ω
      have hGtS : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * Gt ω) μ := by
        intro r
        refine ((hSG (r + |q * t|)).norm.const_mul (Real.exp (-v * (q * t) ^ 2 / 2))).mono'
          ((((Real.continuous_exp.comp_aestronglyMeasurable ((hX i).const_mul (q * t))).const_mul
            (Real.exp (-v * (q * t) ^ 2 / 2))).mul (hSG r).aestronglyMeasurable).congr
              (Filter.Eventually.of_forall fun ω ↦ ?_))
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        · simp only [Pi.mul_apply, Gt]
          ring
        · simp only [Gt, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (r * S ω) *
                (Real.exp (-v * (q * t) ^ 2 / 2) * Real.exp (q * t * X i ω) * |G ω|)
              ≤ Real.exp (r * S ω) *
                (Real.exp (-v * (q * t) ^ 2 / 2) * Real.exp (|q * t| * S ω) * |G ω|) := by
                gcongr _ * (_ * ?_ * _)
                exact Real.exp_mul_le_exp_abs_mul _ (hXSi ω)
            _ = Real.exp (-v * (q * t) ^ 2 / 2) *
                (Real.exp ((r + |q * t|) * S ω) * |G ω|) := by
                rw [add_mul, Real.exp_add]
                ring
      calc
        centeredMixedDeriv m c l (fun z =>
            Real.exp (-v * (∑ j ∈ (i :: l).toFinset,
              (q * Function.update z i t j) ^ 2) / 2) *
              ∫ ω, Real.exp (∑ j ∈ (i :: l).toFinset,
                q * Function.update z i t j * X j ω) * G ω ∂μ) =
            centeredMixedDeriv m c l (fun z =>
              Real.exp (-v * (∑ j ∈ l.toFinset, (q * z j) ^ 2) / 2) *
                ∫ ω, Real.exp (∑ j ∈ l.toFinset, q * z j * X j ω) * Gt ω ∂μ) := by
                  congr 1
                  funext z
                  have hsum_sq : ∑ j ∈ (i :: l).toFinset,
                      (q * Function.update z i t j) ^ 2 =
                      (q * t) ^ 2 + ∑ j ∈ l.toFinset, (q * z j) ^ 2 := by
                    simp only [List.toFinset_cons, sum_insert hil, Function.update_self]
                    congr 1
                    refine Finset.sum_congr rfl fun j hj => ?_
                    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hil)]
                  have hsum_X (ω : Ω) : ∑ j ∈ (i :: l).toFinset,
                      q * Function.update z i t j * X j ω =
                      q * t * X i ω + ∑ j ∈ l.toFinset, q * z j * X j ω := by
                    simp only [List.toFinset_cons, sum_insert hil, Function.update_self]
                    congr 1
                    refine Finset.sum_congr rfl fun j hj => ?_
                    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hil)]
                  rw [hsum_sq]
                  dsimp only [Gt]
                  rw [← integral_const_mul, ← integral_const_mul]
                  refine integral_congr_ae (μ := μ)
                    (Filter.Eventually.of_forall fun ω : Ω => ?_)
                  change Real.exp (-v * ((q * t) ^ 2 +
                      ∑ j ∈ l.toFinset, (q * z j) ^ 2) / 2) *
                      (Real.exp (∑ j ∈ (i :: l).toFinset,
                        q * Function.update z i t j * X j ω) * G ω) = _
                  rw [hsum_X ω, Real.exp_add]
                  have hvsplit : -v * ((q * t) ^ 2 +
                      ∑ j ∈ l.toFinset, (q * z j) ^ 2) / 2 =
                      -v * (q * t) ^ 2 / 2 +
                        -v * (∑ j ∈ l.toFinset, (q * z j) ^ 2) / 2 := by
                    ring
                  rw [hvsplit, Real.exp_add]
                  ring
        _ = ∫ ω, (∏ j ∈ l.toFinset,
              (q ^ m * scaledHermite m v (X j ω) - c)) * Gt ω ∂μ :=
            (ih hGtS hl.2 hXSl).symm
        _ = ∫ ω, Real.exp (-v * (q * t) ^ 2 / 2) *
              Real.exp (q * t * X i ω) * Y ω ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω : Ω => ?_)
            simp only [Gt, Y]
            ring
    simp only [centeredMixedDeriv]
    rw [hinner]
    have hzero : centeredMixedDeriv m c l (fun z =>
        Real.exp (-v * (∑ j ∈ (i :: l).toFinset,
          (q * Function.update z i 0 j) ^ 2) / 2) *
          ∫ ω, Real.exp (∑ j ∈ (i :: l).toFinset,
            q * Function.update z i 0 j * X j ω) * G ω ∂μ) =
        ∫ ω, Y ω ∂μ := by
      simpa using congrFun hinner 0
    rw [hzero]
    have hscaled := integral_pow_mul_scaledHermite_mul_eq_iteratedDeriv_of_integrable_exp
      (hX i) hXSi hYS m v q
    have heq : (fun t => ∫ ω,
        Real.exp (-v * (q * t) ^ 2 / 2) * Real.exp (q * t * X i ω) * Y ω ∂μ) =
        fun t => Real.exp (-v * (q * t) ^ 2 / 2) *
          ∫ ω, Real.exp (q * t * X i ω) * Y ω ∂μ := by
      funext t
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      ring
    rw [heq, ← hscaled]
    rw [← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [List.toFinset_cons, prod_insert hil, Y]
      ring
    · simpa [mul_assoc] using
        (integrable_exp_mul_scaledHermite_mul (hX i) hXSi hYS m v 0).const_mul (q ^ m)
    · simpa using (hYS 0).const_mul c

end Product

/-! ### Sources with two-sided exponential moments -/

section ExpMoments

variable {X : ι → Ω → ℝ}

/-- **Exponential moments of a sum of absolute values.** On a finite measure, if every
`e^{t X i}` with `i ∈ s` is integrable, so is every `e^{r ∑_{i ∈ s} |X i|}`: by induction on `s`
with `e^a e^b ≤ e^{2a} + e^{2b}`. -/
theorem integrable_exp_mul_sum_abs [IsFiniteMeasure μ] (s : Finset ι)
    (hX : ∀ i ∈ s, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X i ω)) μ) (r : ℝ) :
    Integrable (fun ω ↦ Real.exp (r * ∑ i ∈ s, |X i ω|)) μ := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => simp
  | insert j s hj ih =>
    have hXs : ∀ i ∈ s, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X i ω)) μ :=
      fun i hi ↦ hX i (mem_insert_of_mem hi)
    have hj' (u : ℝ) : Integrable (fun ω ↦ Real.exp (u * |X j ω|)) μ :=
      integrable_exp_mul_abs (hX j (mem_insert_self j s) u) (hX j (mem_insert_self j s) (-u))
    refine ((hj' (2 * r)).add (ih hXs (2 * r))).mono'
      (((hj' r).aestronglyMeasurable.mul (ih hXs r).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun ω ↦ ?_)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    · simp only [Pi.mul_apply, sum_insert hj, mul_add, Real.exp_add]
    · have key (a b : ℝ) : Real.exp a * Real.exp b ≤ Real.exp (2 * a) + Real.exp (2 * b) := by
        rw [two_mul, two_mul, Real.exp_add, Real.exp_add]
        nlinarith [Real.exp_pos a, Real.exp_pos b, two_mul_le_add_sq (Real.exp a) (Real.exp b)]
      simpa only [Pi.add_apply, Real.norm_eq_abs, abs_mul, Real.abs_exp, sum_insert hj,
        mul_add, Real.exp_add, mul_assoc] using key (r * |X j ω|) (r * ∑ i ∈ s, |X i ω|)

variable [DecidableEq ι]

/-- **Finite-cell Wick product identity for sources with exponential moments**
([RRM1, Proposition 3.2, `eq:external-Wick-product`, lines 1472--1517]). On a finite measure,
for distinct sources all of whose two-sided exponential moments `∫ e^{t X i}` are finite and a
bounded weight `G`, the integral of a product of centred scaled-Hermite insertions is the
corresponding mixed centred derivative of the jointly compensated moment-generating
function. -/
theorem integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv_of_integrable_exp_mul
    [IsFiniteMeasure μ] (hX : ∀ i, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X i ω)) μ)
    (m : ℕ) (v q c : ℝ) {G : Ω → ℝ} (hG : AEStronglyMeasurable G μ) {K : ℝ}
    (hK : ∀ ω, ‖G ω‖ ≤ K) (l : List ι) (hl : l.Nodup) :
    ∫ ω, (∏ i ∈ l.toFinset, (q ^ m * scaledHermite m v (X i ω) - c)) * G ω ∂μ =
      centeredMixedDeriv m c l (fun z =>
        Real.exp (-v * (∑ i ∈ l.toFinset, (q * z i) ^ 2) / 2) *
          ∫ ω, Real.exp (∑ i ∈ l.toFinset, q * z i * X i ω) * G ω ∂μ) :=
  integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv_of_integrable_exp
    (S := fun ω ↦ ∑ i ∈ l.toFinset, |X i ω|)
    (fun i ↦ (aemeasurable_of_integrable_exp_mul one_ne_zero (hX i 1)
      (hX i 0)).aestronglyMeasurable) m v q c
    (fun r ↦ (integrable_exp_mul_sum_abs l.toFinset (fun i _ ↦ hX i) r).mul_bdd hG
      (Filter.Eventually.of_forall hK)) l hl
    (fun _ hi ω ↦ single_le_sum (f := fun j ↦ |X j ω|) (fun _ _ ↦ abs_nonneg _)
      (List.mem_toFinset.2 hi))

end ExpMoments

/-! ### Sub-Gaussian sources -/

section SubGaussian

/-- **A Gaussian bound on the exponential moments is a sub-Gaussian moment-generating function**:
if `∫⁻ e^{t X} ≤ e^{c t² / 2}` for every real `t`, then `X` has a sub-Gaussian mgf with
parameter `c`. -/
theorem HasSubgaussianMGF.of_lintegral_exp_mul_le {X : Ω → ℝ} {c : ℝ≥0} (hX : AEMeasurable X μ)
    (h : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (c * t ^ 2 / 2))) :
    HasSubgaussianMGF X c μ := by
  have hint (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
    refine ⟨(Real.measurable_exp.comp_aemeasurable (hX.const_mul t)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)]
    exact (h t).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, fun t ↦ ?_⟩
  rw [mgf, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) (hint t).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (h t)

/-- **A larger parameter keeps a sub-Gaussian moment-generating function sub-Gaussian.** -/
theorem HasSubgaussianMGF.mono {X : Ω → ℝ} {c c' : ℝ≥0} (h : HasSubgaussianMGF X c μ)
    (hcc' : c ≤ c') : HasSubgaussianMGF X c' μ :=
  ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans (Real.exp_le_exp.2 (by gcongr))⟩

variable [DecidableEq ι] {X : ι → Ω → ℝ}

/-- **Finite-cell Wick product identity for sub-Gaussian sources**
([RRM1, Proposition 3.2, `eq:external-Wick-product`]): sub-Gaussian sources have all
exponential moments (`HasSubgaussianMGF.integrable_exp_mul`). -/
theorem integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv_of_hasSubgaussianMGF
    [IsFiniteMeasure μ] {κ : ι → ℝ≥0} (hX : ∀ i, HasSubgaussianMGF (X i) (κ i) μ)
    (m : ℕ) (v q c : ℝ) {G : Ω → ℝ} (hG : AEStronglyMeasurable G μ) {K : ℝ}
    (hK : ∀ ω, ‖G ω‖ ≤ K) (l : List ι) (hl : l.Nodup) :
    ∫ ω, (∏ i ∈ l.toFinset, (q ^ m * scaledHermite m v (X i ω) - c)) * G ω ∂μ =
      centeredMixedDeriv m c l (fun z =>
        Real.exp (-v * (∑ i ∈ l.toFinset, (q * z i) ^ 2) / 2) *
          ∫ ω, Real.exp (∑ i ∈ l.toFinset, q * z i * X i ω) * G ω ∂μ) :=
  integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv_of_integrable_exp_mul
    (fun i ↦ (hX i).integrable_exp_mul) m v q c hG hK l hl

end SubGaussian

end ProbabilityTheory
