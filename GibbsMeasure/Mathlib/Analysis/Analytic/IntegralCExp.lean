/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import GibbsMeasure.Mathlib.Analysis.Analytic.Integral
public import GibbsMeasure.Mathlib.Analysis.Complex.RealAxis
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Comp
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

/-- Exponential integrability of the absolute observables supplies local domination, including
for unbounded observables and a complex weight. -/
theorem locally_dominated_mul_exp_sum {w : X → ℂ} {V : ι → X → ℂ}
    (hi : ∀ R : ℝ, 0 ≤ R →
      Integrable (fun x ↦ ‖w x‖ * Real.exp (R * ∑ i, ‖V i x‖)) ν) :
    ∀ z : ι → ℂ, ∃ r > 0, ∃ bound : X → ℝ, Integrable bound ν ∧
      ∀ᵐ x ∂ν, ∀ y ∈ Metric.ball z r,
        ‖w x * Complex.exp (∑ i, y i * V i x)‖ ≤ bound x := by
  intro z
  refine ⟨1, one_pos, fun x ↦ ‖w x‖ * Real.exp ((‖z‖ + 1) * ∑ i, ‖V i x‖),
    hi _ (by positivity), ae_of_all _ fun x y hy ↦ ?_⟩
  rw [norm_mul, Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  calc
    (∑ i, y i * V i x).re ≤ ‖∑ i, y i * V i x‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖y i * V i x‖ := norm_sum_le _ _
    _ ≤ ∑ i, (‖z‖ + 1) * ‖V i x‖ := by
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (norm_le_pi_norm y i).trans
      have h := mem_ball_iff_norm.mp hy
      linarith [norm_le_insert' y z]
    _ = (‖z‖ + 1) * ∑ i, ‖V i x‖ := (mul_sum ..).symm

/-- Absolute exponential moments imply integrability of each weighted complex insertion. -/
theorem integrable_mul_exp_sum_of_integrable_exp_norm {w : X → ℂ}
    (hw : AEStronglyMeasurable w ν) {V : ι → X → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) ν)
    (hi : ∀ R : ℝ, 0 ≤ R →
      Integrable (fun x ↦ ‖w x‖ * Real.exp (R * ∑ i, ‖V i x‖)) ν) (z : ι → ℂ) :
    Integrable (fun x ↦ w x * Complex.exp (∑ i, z i * V i x)) ν := by
  obtain ⟨r, hr, bound, hi, hb⟩ := locally_dominated_mul_exp_sum hi z
  exact hi.mono'
    (hw.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hV i).const_mul _)))
    (hb.mono fun x hx ↦ hx z (Metric.mem_ball_self hr))

/-- The weighted joint exponential transform is entire when all absolute exponential moments
exist. The observables may be complex and unbounded; neither positivity of the weight nor
finiteness of the underlying measure is required. -/
theorem analyticOnNhd_integral_mul_exp_of_integrable_exp_norm {w : X → ℂ}
    (hw : AEStronglyMeasurable w ν) {V : ι → X → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) ν)
    (hi : ∀ R : ℝ, 0 ≤ R →
      Integrable (fun x ↦ ‖w x‖ * Real.exp (R * ∑ i, ‖V i x‖)) ν) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦
      ∫ x, w x * Complex.exp (∑ i, z i * V i x) ∂ν) Set.univ := by
  refine analyticOnNhd_integral_of_locally_dominated isOpen_univ
    (fun z _ ↦ hw.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hV i).const_mul _)))
    (ae_of_all _ fun x ↦ ?_) (fun z _ ↦ locally_dominated_mul_exp_sum hi z)
  exact ((Differentiable.fun_sum fun i _ ↦
    (differentiable_apply i).mul_const (V i x)).cexp.const_mul (w x)).differentiableOn

/-- Inserting one linear observable preserves all absolute exponential moments. This is the
induction step for arbitrary mixed derivatives, without additional moment hypotheses. -/
theorem integrable_exp_norm_mul_sum {w : X → ℂ}
    (hw : AEStronglyMeasurable w ν) {V : ι → X → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) ν)
    (hi : ∀ R : ℝ, 0 ≤ R →
      Integrable (fun x ↦ ‖w x‖ * Real.exp (R * ∑ i, ‖V i x‖)) ν)
    (m : ι → ℂ) (R : ℝ) (hR : 0 ≤ R) :
    Integrable (fun x ↦ ‖w x * ∑ i, m i * V i x‖ *
      Real.exp (R * ∑ i, ‖V i x‖)) ν := by
  have hm := Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (hV i).const_mul (m i)
  refine ((hi (R + 1) (by positivity)).const_mul ‖m‖).mono'
    ((hw.mul hm).norm.mul (Real.continuous_exp.comp_aestronglyMeasurable
      ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hV i).norm).const_mul R)))
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul]
  have hs : ‖∑ i, m i * V i x‖ ≤ ‖m‖ * ∑ i, ‖V i x‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm m i) (norm_nonneg _)
  have he : ∑ i, ‖V i x‖ ≤ Real.exp (∑ i, ‖V i x‖) := by
    linarith [Real.add_one_le_exp (∑ i, ‖V i x‖)]
  calc
    ‖w x‖ * ‖∑ i, m i * V i x‖ * Real.exp (R * ∑ i, ‖V i x‖)
        ≤ ‖w x‖ * (‖m‖ * Real.exp (∑ i, ‖V i x‖)) *
          Real.exp (R * ∑ i, ‖V i x‖) := by
            gcongr
            exact hs.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    _ = ‖m‖ * (‖w x‖ * Real.exp ((R + 1) * ∑ i, ‖V i x‖)) := by
      rw [add_mul, one_mul, Real.exp_add]
      ring

/-- Differentiating a weighted exponential transform in any direction inserts the
corresponding linear combination of observables. -/
theorem fderiv_integral_mul_exp_sum_apply {w : X → ℂ}
    (hw : AEStronglyMeasurable w ν) {V : ι → X → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) ν)
    (hi : ∀ R : ℝ, 0 ≤ R →
      Integrable (fun x ↦ ‖w x‖ * Real.exp (R * ∑ i, ‖V i x‖)) ν)
    (z m : ι → ℂ) :
    fderiv ℂ (fun y : ι → ℂ ↦ ∫ x, w x * Complex.exp (∑ i, y i * V i x) ∂ν) z m =
      ∫ x, (w x * ∑ i, m i * V i x) * Complex.exp (∑ i, z i * V i x) ∂ν := by
  let f := fun y : ι → ℂ ↦ ∫ x, w x * Complex.exp (∑ i, y i * V i x) ∂ν
  have ha := analyticOnNhd_integral_mul_exp_of_integrable_exp_norm hw hV hi
  have hd (x : X) : Differentiable ℂ (fun y : ι → ℂ ↦
      w x * Complex.exp (∑ i, y i * V i x)) := by
    exact ((Differentiable.fun_sum fun i _ ↦
      (differentiable_apply i).mul_const (V i x)).cexp.const_mul (w x))
  have h := integrable_deriv_and_hasDerivAt_integral_comp_of_locally_dominated
    (fun y ↦ hw.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hV i).const_mul _)))
    (ae_of_all _ hd) (locally_dominated_mul_exp_sum hi)
    (γ := fun t : ℂ ↦ z + t • m)
    ((differentiable_id.smul_const m).const_add z) 0
  have hpoint (x : X) : deriv (fun t : ℂ ↦
      w x * Complex.exp (∑ i, (z + t • m) i * V i x)) 0 =
      (w x * ∑ i, m i * V i x) * Complex.exp (∑ i, z i * V i x) := by
    have heq : (fun t : ℂ ↦ ∑ i, (z + t • m) i * V i x) =
        fun t ↦ (∑ i, z i * V i x) + t * (∑ i, m i * V i x) := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
        mul_assoc, mul_sum]
    simp_rw [congrFun heq]
    have ht := (((hasDerivAt_id (0 : ℂ)).mul_const (∑ i, m i * V i x)).const_add
      (∑ i, z i * V i x)).cexp.const_mul (w x)
    simpa [mul_assoc, mul_comm, mul_left_comm] using ht.deriv
  have hchain : HasDerivAt (fun t : ℂ ↦ f (z + t • m)) (fderiv ℂ f z m) 0 := by
    have hF : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • m) := by
      simpa [f] using (ha z (Set.mem_univ _)).differentiableAt.hasFDerivAt
    convert! hF.comp_hasDerivAt 0
      (((hasDerivAt_id (0 : ℂ)).smul_const m).const_add z) using 1 <;> simp
  exact (hchain.unique h.2).trans (integral_congr_ae (ae_of_all _ hpoint))

/-- Every mixed Fréchet derivative of an exponential transform is the integral with the
corresponding product insertion. Repeated directions include arbitrary multi-indices. -/
theorem iteratedFDeriv_integral_mul_exp_sum {w : X → ℂ}
    (hw : AEStronglyMeasurable w ν) {V : ι → X → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) ν)
    (hi : ∀ R : ℝ, 0 ≤ R →
      Integrable (fun x ↦ ‖w x‖ * Real.exp (R * ∑ i, ‖V i x‖)) ν)
    (n : ℕ) (z : ι → ℂ) (m : Fin n → ι → ℂ) :
    iteratedFDeriv ℂ n (fun y : ι → ℂ ↦
      ∫ x, w x * Complex.exp (∑ i, y i * V i x) ∂ν) z m =
      ∫ x, (w x * ∏ j, ∑ i, m j i * V i x) *
        Complex.exp (∑ i, z i * V i x) ∂ν := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have hΓ := (analyticOnNhd_integral_mul_exp_of_integrable_exp_norm hw hV hi).contDiff
      (n := (⊤ : WithTop ℕ∞))
    rw [iteratedFDeriv_succ_apply_right,
      ← iteratedFDeriv_clm_apply_const_apply (hΓ.fderiv_right (m := ⊤) le_top) le_top]
    have heq := funext fun y ↦ fderiv_integral_mul_exp_sum_apply hw hV hi y (m (Fin.last n))
    rw [heq]
    rw [ih (w := fun x ↦ w x * ∑ i, m (Fin.last n) i * V i x)
      (hw.mul (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hV i).const_mul _))
      (integrable_exp_norm_mul_sum hw hV hi (m (Fin.last n)))]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      simp only [Fin.prod_univ_castSucc, Fin.init]
      ring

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
