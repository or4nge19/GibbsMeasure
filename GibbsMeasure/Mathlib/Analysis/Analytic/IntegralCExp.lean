/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import GibbsMeasure.Mathlib.Analysis.Complex.RealAxis
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponential moments are entire in the sources

For an integrable weight `w` and finitely many bounded functions `V j` on a measure space, the
exponential moment `λ ↦ ∫ w e^{∑_j λ_j V_j}` is an entire function of the sources `λ ∈ ℂ^ι`
(`MeasureTheory.analyticOnNhd_integral_mul_exp`): the analyticity, in the sources or marks, of
integrated activities and generating functionals.

Proof: the polynomial moments `λ ↦ ∫ w (∑_j λ_j V_j)^n` are finite sums of monomials in `λ`
(`MeasureTheory.analyticOnNhd_integral_mul_pow`); on the ball of radius `R` they are bounded by
`(∫ ‖w‖) (#ι R C)^n`, so the exponential series of moments converges normally there
(`analyticOnNhd_tsum_of_summable`), and it sums to the exponential moment by dominated convergence
(`integral_tsum_of_summable_integral_norm`).

## Provenance

The statement is `analyticOnNhd_integral_mul_exp` of scottnarmstrong/balaban-lean `ed64dadd`,
`Balaban/Polymer/LaplaceAnalytic.lean`, generalized from a product of probability measures to an
arbitrary measure and from measurable to almost everywhere strongly measurable `V j`. The proof
is not ported: the origin's route (the inductive predicate `LamPoly` of
`Balaban/Polymer/MayerAnalytic.lean`, truncated exponentials, Weierstrass near `0` and a
translation) is replaced by the exponential series of the polynomial moments.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Nat

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {ι : Type*} [Fintype ι]

/-- The polynomial moments `λ ↦ ∫ w (∑_j λ_j V_j)^n` of bounded functions against an integrable
weight are entire: finite sums of monomials in the sources. -/
theorem analyticOnNhd_integral_mul_pow {w : X → ℂ} (hw : Integrable w ν) {V : ι → X → ℂ}
    (hVm : ∀ j, AEStronglyMeasurable (V j) ν) {C : ℝ} (hC : ∀ j x, ‖V j x‖ ≤ C) (n : ℕ) :
    AnalyticOnNhd ℂ (fun l : ι → ℂ => ∫ x, w x * (∑ j, l j * V j x) ^ n ∂ν) Set.univ := by
  classical
  have hint : ∀ p : Fin n → ι, Integrable (fun x => w x * ∏ k, V (p k) x) ν := fun p =>
    hw.mul_bdd (Finset.aestronglyMeasurable_fun_prod _ fun k _ => hVm (p k))
      (ae_of_all _ fun x => by
        rw [norm_prod]
        exact (prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => hC (p k) x).trans_eq rfl)
  have heq : (fun l : ι → ℂ => ∫ x, w x * (∑ j, l j * V j x) ^ n ∂ν) =
      fun l => ∑ p : Fin n → ι, (∏ k, l (p k)) * ∫ x, w x * ∏ k, V (p k) x ∂ν := by
    funext l
    have hpt : ∀ x, w x * (∑ j, l j * V j x) ^ n =
        ∑ p : Fin n → ι, (∏ k, l (p k)) * (w x * ∏ k, V (p k) x) := fun x => by
      rw [sum_pow', Fintype.piFinset_univ, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [prod_mul_distrib]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun p _ => (hint p).const_mul _]
    simp_rw [integral_const_mul]
  rw [heq]
  refine Finset.analyticOnNhd_fun_sum _ fun p _ => ?_
  refine AnalyticOnNhd.mul (Finset.analyticOnNhd_fun_prod _ fun k _ => ?_) analyticOnNhd_const
  exact fun l _ => (ContinuousLinearMap.proj (p k) : (ι → ℂ) →L[ℂ] ℂ).analyticAt l

/-- **Exponential moments are entire in the sources**: for an integrable weight `w` and bounded
almost everywhere strongly measurable `V j`, `λ ↦ ∫ w e^{∑_j λ_j V_j}` is analytic on `ℂ^ι`. -/
theorem analyticOnNhd_integral_mul_exp {w : X → ℂ} (hw : Integrable w ν) {V : ι → X → ℂ}
    (hVm : ∀ j, AEStronglyMeasurable (V j) ν) {C : ℝ} (hC : ∀ j x, ‖V j x‖ ≤ C) :
    AnalyticOnNhd ℂ (fun l : ι → ℂ => ∫ x, w x * Complex.exp (∑ j, l j * V j x) ∂ν)
      Set.univ := by
  set C' : ℝ := max C 0
  have hC' : ∀ j x, ‖V j x‖ ≤ C' := fun j x => (hC j x).trans (le_max_left _ _)
  have hhCnn : 0 ≤ C' := le_max_right _ _
  set A : ℝ := ∫ x, ‖w x‖ ∂ν
  have hL : ∀ (l : ι → ℂ) (x : X), ‖∑ j, l j * V j x‖ ≤ Fintype.card ι * (‖l‖ * C') := by
    intro l x
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖l j * V j x‖ ≤ ∑ _j : ι, ‖l‖ * C' := sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm l j) (hC' j x) (norm_nonneg _) (norm_nonneg _)
      _ = Fintype.card ι * (‖l‖ * C') := by simp
  have hLm : ∀ l : ι → ℂ, AEStronglyMeasurable (fun x => ∑ j, l j * V j x) ν := fun l =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hVm j).const_mul _
  -- the terms of the exponential series and their bound by `A q ^ n / n!`
  have hterm : ∀ (l : ι → ℂ) (q : ℝ), Fintype.card ι * (‖l‖ * C') ≤ q → ∀ n : ℕ,
      Integrable (fun x => w x * ((∑ j, l j * V j x) ^ n / n !)) ν ∧
        ∫ x, ‖w x * ((∑ j, l j * V j x) ^ n / n !)‖ ∂ν ≤ A * (q ^ n / n !) := by
    intro l q hq n
    have hpt : ∀ x, ‖(∑ j, l j * V j x) ^ n / (n ! : ℂ)‖ ≤ q ^ n / n ! := fun x => by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      gcongr
      exact (hL l x).trans hq
    have hm : AEStronglyMeasurable (fun x => (∑ j, l j * V j x) ^ n / (n ! : ℂ)) ν := by
      simp_rw [div_eq_mul_inv]
      exact ((hLm l).fun_pow n).mul_const _
    refine ⟨hw.mul_bdd hm (ae_of_all _ hpt), ?_⟩
    calc ∫ x, ‖w x * ((∑ j, l j * V j x) ^ n / n !)‖ ∂ν
        ≤ ∫ x, ‖w x‖ * (q ^ n / n !) ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
            (hw.norm.mul_const _) (ae_of_all _ fun x => ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hpt x) (norm_nonneg _)
      _ = A * (q ^ n / n !) := integral_mul_const _ _
  have hsum : ∀ q : ℝ, Summable fun n : ℕ => A * (q ^ n / n !) := fun q =>
    (Real.summable_pow_div_factorial q).mul_left A
  -- the exponential moment is the sum of the series of moments
  have heq : (fun l : ι → ℂ => ∫ x, w x * Complex.exp (∑ j, l j * V j x) ∂ν) =
      fun l => ∑' n : ℕ, ∫ x, w x * ((∑ j, l j * V j x) ^ n / n !) ∂ν := by
    funext l
    have hF := fun n => (hterm l _ le_rfl n).1
    have hFs : Summable fun n : ℕ => ∫ x, ‖w x * ((∑ j, l j * V j x) ^ n / n !)‖ ∂ν :=
      Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
        (fun n => (hterm l _ le_rfl n).2) (hsum _)
    rw [integral_tsum_of_summable_integral_norm hF hFs]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hexp : HasSum (fun n : ℕ => (∑ j, l j * V j x) ^ n / n !)
        (Complex.exp (∑ j, l j * V j x)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    exact ((hexp.mul_left (w x)).tsum_eq).symm
  rw [heq]
  intro l₀ _
  set R : ℝ := ‖l₀‖ + 1
  have hfn : ∀ n : ℕ, AnalyticOnNhd ℂ
      (fun l : ι → ℂ => ∫ x, w x * ((∑ j, l j * V j x) ^ n / n !) ∂ν) (Metric.ball 0 R) := by
    intro n
    have h : (fun l : ι → ℂ => ∫ x, w x * ((∑ j, l j * V j x) ^ n / n !) ∂ν) =
        fun l => (n ! : ℂ)⁻¹ * ∫ x, w x * (∑ j, l j * V j x) ^ n ∂ν := by
      funext l
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [div_eq_mul_inv]; ring)
    rw [h]
    exact (analyticOnNhd_const.mul (analyticOnNhd_integral_mul_pow hw hVm hC n)).mono
      (Set.subset_univ _)
  refine analyticOnNhd_tsum_of_summable Metric.isOpen_ball hfn
    (hsum (Fintype.card ι * (R * C'))) (fun n l hl => ?_) l₀ (by simp [R])
  have hlR : ‖l‖ ≤ R := by
    rw [Metric.mem_ball, dist_zero_right] at hl
    exact hl.le
  refine (norm_integral_le_integral_norm _).trans (hterm l _ ?_ n).2
  gcongr

/-- **Analytic continuation of an exponential-moment identity from real sources.**  An
integrable weight and finitely many bounded measurable observables make the source integral
entire.  Hence an identity with any other entire function that holds when all source coordinates
are real holds for every complex source.

This is the parameter-integral and identity-theorem step used when a real Gaussian translation
has already proved the source-shift formula. -/
theorem integral_mul_exp_sum_eq_of_eq_on_real {w : X → ℂ} (hw : Integrable w ν)
    {V : ι → X → ℂ} (hVm : ∀ j, AEStronglyMeasurable (V j) ν) {C : ℝ}
    (hC : ∀ j x, ‖V j x‖ ≤ C) {G : (ι → ℂ) → ℂ} (hG : Differentiable ℂ G)
    (hreal : ∀ l : ι → ℂ, (∀ j, (l j).im = 0) →
      (∫ x, w x * Complex.exp (∑ j, l j * V j x) ∂ν) = G l) :
    (fun l : ι → ℂ ↦ ∫ x, w x * Complex.exp (∑ j, l j * V j x) ∂ν) = G := by
  have hF : Differentiable ℂ
      (fun l : ι → ℂ ↦ ∫ x, w x * Complex.exp (∑ j, l j * V j x) ∂ν) :=
    fun l ↦ (analyticOnNhd_integral_mul_exp hw hVm hC l (Set.mem_univ l)).differentiableAt
  exact Complex.eq_of_forall_re_apply_eq hF hG hreal

end MeasureTheory
