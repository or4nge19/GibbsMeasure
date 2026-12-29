/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Covariance
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLipschitz
public import Mathlib.Analysis.Normed.Operator.Mul
public import GibbsMeasure.Mathlib.Analysis.Analytic.Implicit

/-!
# The conjugation coefficient of the nonlinear link chart

The actual coefficient `Ad(exp(-i λ))` is locally Lipschitz on the full complex algebra.
Its difference bound is independent of the lattice, rank, spacing and background.
Both it and the pure-gauge derivative coefficient are analytic on the full complex
algebra: at zero increment the logarithm in the latter is evaluated at `1`.
-/

@[expose] public section

open Complex NormedSpace Filter Topology
open scoped ContDiff

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

/-- The actual adjoint coefficient of the link chart is Lipschitz on every complex
ball. No self-adjointness, commutativity or flatness is required. -/
theorem norm_exp_I_conj_sub_le (lam mu a : A) :
    ‖exp (-(I • lam)) * a * exp (I • lam) -
      exp (-(I • mu)) * a * exp (I • mu)‖ ≤
        2 * Real.exp (2 * max ‖lam‖ ‖mu‖) * ‖lam - mu‖ * ‖a‖ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let +nondep : NormedAlgebra ℝ A := .restrictScalars ℝ ℂ A
  let E := Real.exp (max ‖lam‖ ‖mu‖)
  have he (v : A) (hv : ‖v‖ ≤ max ‖lam‖ ‖mu‖) :
      ‖exp (I • v)‖ ≤ E ∧ ‖exp (-(I • v))‖ ≤ E := by
    have hp := norm_exp_le_exp_norm norm_one_le_one (I • v)
    have hn := norm_exp_le_exp_norm norm_one_le_one (-(I • v))
    simp only [norm_neg, norm_smul, norm_I, one_mul] at hp hn
    exact ⟨hp.trans (Real.exp_le_exp.2 hv), hn.trans (Real.exp_le_exp.2 hv)⟩
  have hd : ‖exp (I • lam) - exp (I • mu)‖ ≤ E * ‖lam - mu‖ := by
    have h := norm_exp_sub_exp_le (I • mu) (I • lam)
    simpa only [norm_smul, norm_I, one_mul, max_comm, ← smul_sub] using h
  have hd' : ‖exp (-(I • lam)) - exp (-(I • mu))‖ ≤ E * ‖lam - mu‖ := by
    have h := norm_exp_sub_exp_le (-(I • mu)) (-(I • lam))
    have hn : ‖-(I • lam) - -(I • mu)‖ = ‖lam - mu‖ := by
      rw [neg_sub_neg, norm_sub_rev, ← smul_sub, norm_smul, norm_I, one_mul]
    simpa only [hn, norm_neg, norm_smul, norm_I, one_mul, max_comm] using h
  have heq : exp (-(I • lam)) * a * exp (I • lam) -
      exp (-(I • mu)) * a * exp (I • mu) =
      (exp (-(I • lam)) - exp (-(I • mu))) * a * exp (I • lam) +
        exp (-(I • mu)) * a * (exp (I • lam) - exp (I • mu)) := by noncomm_ring
  rw [heq]
  calc _ ≤ ‖exp (-(I • lam)) - exp (-(I • mu))‖ * ‖a‖ * ‖exp (I • lam)‖ +
        ‖exp (-(I • mu))‖ * ‖a‖ * ‖exp (I • lam) - exp (I • mu)‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))))
    _ ≤ (E * ‖lam - mu‖) * ‖a‖ * E + E * ‖a‖ * (E * ‖lam - mu‖) := by
      gcongr <;> first
      | exact hd'
      | exact (he lam (le_max_left _ _)).1
      | exact (he mu (le_max_right _ _)).2
      | exact hd
    _ = 2 * Real.exp (2 * max ‖lam‖ ‖mu‖) * ‖lam - mu‖ * ‖a‖ := by
      rw [show Real.exp (2 * max ‖lam‖ ‖mu‖) = E * E by
        rw [two_mul, Real.exp_add]]
      ring

/-- The coefficient estimate in operator norm, for the canonical continuous linear
maps `a ↦ exp(-i λ) a exp(i λ)`. -/
theorem norm_mulLeftRight_exp_I_sub_le (lam mu : A) :
    ‖ContinuousLinearMap.mulLeftRight ℂ A (exp (-(I • lam))) (exp (I • lam)) -
      ContinuousLinearMap.mulLeftRight ℂ A (exp (-(I • mu))) (exp (I • mu))‖ ≤
        2 * Real.exp (2 * max ‖lam‖ ‖mu‖) * ‖lam - mu‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  simpa only [sub_apply, ContinuousLinearMap.mulLeftRight_apply]
    using norm_exp_I_conj_sub_le lam mu a

/-- The actual adjoint coefficient is analytic on the full complex algebra. -/
theorem analyticAt_mulLeftRight_exp_I (lam : A) :
    AnalyticAt ℂ (fun x : A ↦ ContinuousLinearMap.mulLeftRight ℂ A
      (exp (-(I • x))) (exp (I • x))) lam := by
  have hm := (exp_analytic (𝕂 := ℂ) _).comp
    ((analyticAt_id : AnalyticAt ℂ (fun x : A ↦ x) lam).const_smul (c := I)).neg
  have hp := (exp_analytic (𝕂 := ℂ) _).comp
    ((analyticAt_id : AnalyticAt ℂ (fun x : A ↦ x) lam).const_smul (c := I))
  have hl : AnalyticAt ℂ (fun x : A ↦
      (ContinuousLinearMap.mul ℂ A) (exp (-(I • x)))) lam :=
    ((ContinuousLinearMap.mul ℂ A).analyticAt _).comp hm
  have hr : AnalyticAt ℂ (fun x : A ↦
      (ContinuousLinearMap.mul ℂ A).flip (exp (I • x))) lam :=
    ((ContinuousLinearMap.mul ℂ A).flip.analyticAt _).comp hp
  apply (hl.mul hr).congr
  exact Filter.Eventually.of_forall fun x ↦ by
    apply ContinuousLinearMap.ext
    intro a
    change exp (-(I • x)) * (a * exp (I • x)) =
      exp (-(I • x)) * a * exp (I • x)
    exact (mul_assoc _ _ _).symm

/-- The actual pure-gauge derivative coefficient `g(lambda)` of the link chart is
analytic at every complex generator. Its logarithm is differentiated at `1`, so no
fixed-radius identity for the local logarithm away from `1` is used. -/
theorem analyticAt_fderiv_linkChart_zero (lam : A) :
    AnalyticAt ℂ (fun x : A ↦
      fderiv ℂ (fun h ↦ linkChart (-x) 0 (-(x + h))) 0) lam := by
  have hm : AnalyticAt ℂ (fun p : A × A ↦ (-p.1, (0 : A), -(p.1 + p.2))) (lam, 0) :=
    analyticAt_fst.neg.prod (analyticAt_const.prod (analyticAt_fst.add analyticAt_snd).neg)
  have he : AnalyticAt ℂ
      (fun p : A × A ↦ conjExp (-p.1) 0 (-(p.1 + p.2))) (lam, 0) :=
    (analyticAt_conjExp (-lam, (0 : A), -(lam + 0))).comp_of_eq hm rfl
  have hl := (localLog_spec ℂ A).1.comp_of_eq he (by
    simp only [add_zero]
    exact conjExp_self_zero (-lam))
  have hf : AnalyticAt ℂ (fun p : A × A ↦ linkChart (-p.1) 0 (-(p.1 + p.2))) (lam, 0) :=
    (hl.const_smul (c := I)).neg
  exact hf.fderiv_partial.comp_of_eq
    ((analyticAt_id : AnalyticAt ℂ (fun x : A ↦ x) lam).prod analyticAt_const) rfl

/-- The pure-gauge derivative coefficient at zero is the identity operator. -/
theorem fderiv_linkChart_zero_eq_id :
    fderiv ℂ (fun h : A ↦ linkChart (-(0 : A)) 0 (-(0 + h))) 0 =
      ContinuousLinearMap.id ℂ A := by
  have ht : Filter.Tendsto (fun h : A ↦ I • h) (nhds 0) (nhds 0) := by
    simpa only [smul_zero] using
      (continuous_const_smul I : Continuous (fun h : A ↦ I • h)).tendsto 0
  have he : (fun h : A ↦ linkChart (-(0 : A)) 0 (-(0 + h))) =ᶠ[nhds 0] id := by
    filter_upwards [ht.eventually (localLog_spec ℂ A).2.2.2.1] with h hh
    simp only [linkChart, conjExp, neg_zero, zero_add, smul_zero, NormedSpace.exp_zero, one_mul,
      smul_neg, neg_neg, hh, smul_smul, I_mul_I, neg_one_smul, id_eq]
  exact ((hasFDerivAt_id (𝕜 := ℂ) (0 : A)).congr_of_eventuallyEq he).fderiv

/-- The actual pure-gauge derivative coefficient has local operator bounds at zero,
including a Lipschitz bound in its generator. The radius and constant depend only on
the algebra, before any lattice, spacing or background is chosen. -/
theorem exists_norm_fderiv_linkChart_zero_sub_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ lam : A, ‖lam‖ ≤ ρ →
      ‖fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 -
          ContinuousLinearMap.id ℂ A‖ ≤ C * ‖lam‖ ∧
      ∀ mu : A, ‖mu‖ ≤ ρ →
        ‖fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 -
          fderiv ℂ (fun h ↦ linkChart (-mu) 0 (-(mu + h))) 0‖ ≤ C * ‖lam - mu‖ := by
  let g : A → A →L[ℂ] A := fun x ↦ fderiv ℂ (fun h ↦ linkChart (-x) 0 (-(x + h))) 0
  have hc : ContDiffAt ℂ (⊤ : ℕ∞ω) g 0 := (analyticAt_fderiv_linkChart_zero (0 : A)).contDiffAt
  obtain ⟨C, S, hS, hLip⟩ := (hc.hasStrictFDerivAt_fderiv (by simp)).exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hS
  have hb (x y : A) (hx : ‖x‖ ≤ r / 2) (hy : ‖y‖ ≤ r / 2) :
      ‖g x - g y‖ ≤ (C : ℝ) * ‖x - y‖ :=
    (lipschitzOnWith_iff_norm_sub_le.1 hLip)
      (hball (mem_ball_zero_iff.2 (hx.trans_lt (by linarith))))
      (hball (mem_ball_zero_iff.2 (hy.trans_lt (by linarith))))
  have h0 : g 0 = ContinuousLinearMap.id ℂ A := fderiv_linkChart_zero_eq_id
  refine ⟨r / 2, by positivity, (C : ℝ), C.property, fun lam hl ↦ ⟨?_, ?_⟩⟩
  · simpa only [h0, sub_zero] using hb lam 0 hl (by simp only [norm_zero]; positivity)
  · exact fun mu hm ↦ hb lam mu hl hm

end LatticeGauge

/-- info:
'LatticeGauge.norm_exp_I_conj_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_exp_I_conj_sub_le

/-- info:
'LatticeGauge.norm_mulLeftRight_exp_I_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_mulLeftRight_exp_I_sub_le

/-- info:
'LatticeGauge.analyticAt_mulLeftRight_exp_I' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_mulLeftRight_exp_I

/-- info:
'LatticeGauge.analyticAt_fderiv_linkChart_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_fderiv_linkChart_zero

/-- info:
'LatticeGauge.fderiv_linkChart_zero_eq_id' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_linkChart_zero_eq_id

/-- info:
'LatticeGauge.exists_norm_fderiv_linkChart_zero_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_linkChart_zero_sub_le
