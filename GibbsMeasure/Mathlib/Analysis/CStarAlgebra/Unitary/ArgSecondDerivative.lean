/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.SecondDerivative

/-!
# The second-order term of the argument of a product of exponentials

For self-adjoint `x, y` of a C⋆-algebra, `s ↦ ∂ₜ arg (exp (i s x) exp (i t y))|_{t = 0}` has
derivative `(i / 2) [x, y]` at `0`
(`Unitary.hasDerivAt_deriv_argSelfAdjoint_expUnitary_mul_expUnitary`): the second-order
Baker–Campbell–Hausdorff term. Near `1` the argument is `-i ℓ` for an analytic local logarithm
`ℓ` (`Unitary.exists_argSelfAdjoint_eq_log`), whose mixed second jet along two exponentials is
`NormedSpace.hasDerivAt_deriv_exp_smul_mul_exp_smul_of_exp_eq`.
-/

@[expose] public section

open Filter Topology NormedSpace
open Complex (I I_mul_I)

variable {A : Type*} [CStarAlgebra A]

namespace Unitary

/-- **The second-order Baker–Campbell–Hausdorff term of the argument**: for self-adjoint `x, y`,
`s ↦ ∂ₜ arg (exp (i s x) exp (i t y))|_{t = 0}` has derivative `(i / 2) [x, y]` at `0`. -/
theorem hasDerivAt_deriv_argSelfAdjoint_expUnitary_mul_expUnitary (x y : selfAdjoint A) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (argSelfAdjoint
      (selfAdjoint.expUnitary (s • x) * selfAdjoint.expUnitary (t • y)) : A)) 0)
      ((I / 2) • ⁅(x : A), (y : A)⁆) 0 := by
  obtain ⟨ℓ, r, hr, han, hinv, harg⟩ := exists_argSelfAdjoint_eq_log (A := A)
  have hab (s t : ℝ) : ((selfAdjoint.expUnitary (s • x) * selfAdjoint.expUnitary (t • y) :
      unitary A) : A) = exp (s • (I • (x : A))) * exp (t • (I • (y : A))) := by
    simp only [Submonoid.coe_mul, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]
    rw [smul_comm I s (x : A), smul_comm I t (y : A)]
  have hℓ : AnalyticAt ℝ ℓ 1 := (han 1 (by simpa using hr)).restrictScalars
  have hinv' : ∀ᶠ z in 𝓝 (0 : A), ℓ (exp z) = z :=
    Metric.eventually_nhds_iff.2 ⟨r, hr, fun z hz ↦ hinv z (by simpa using hz)⟩
  have hc : ContinuousAt (fun p : ℝ × ℝ ↦
      exp (p.1 • (I • (x : A))) * exp (p.2 • (I • (y : A)))) ((0 : ℝ), (0 : ℝ)) :=
    ((exp_analytic (𝕂 := ℝ) _).continuousAt.comp (continuousAt_fst.smul continuousAt_const)).mul
      ((exp_analytic (𝕂 := ℝ) _).continuousAt.comp (continuousAt_snd.smul continuousAt_const))
  have ht : Tendsto (fun p : ℝ × ℝ ↦ exp (p.1 • (I • (x : A))) * exp (p.2 • (I • (y : A))))
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 1) := by
    simpa using hc.tendsto
  have hS : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ),
      dist (exp (s • (I • (x : A))) * exp (t • (I • (y : A)))) 1 < r := by
    have h0 := ht.eventually (Metric.eventually_nhds_iff.2 ⟨r, hr, fun z hz ↦ hz⟩)
    rw [nhds_prod_eq] at h0
    exact h0.curry
  have hk : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (argSelfAdjoint
      (selfAdjoint.expUnitary (s • x) * selfAdjoint.expUnitary (t • y)) : A)) 0) =ᶠ[𝓝 0]
      fun s ↦ -(I • deriv (fun t : ℝ ↦
        ℓ (exp (s • (I • (x : A))) * exp (t • (I • (y : A))))) 0) := by
    filter_upwards [hS] with s hs
    have he : (fun t : ℝ ↦ (argSelfAdjoint
        (selfAdjoint.expUnitary (s • x) * selfAdjoint.expUnitary (t • y)) : A)) =ᶠ[𝓝 0]
        fun t ↦ -(I • ℓ (exp (s • (I • (x : A))) * exp (t • (I • (y : A))))) := by
      filter_upwards [hs] with t ht
      rw [harg (selfAdjoint.expUnitary (s • x) * selfAdjoint.expUnitary (t • y))
        (by rw [hab, ← dist_eq_norm]; exact ht), hab]
    rw [he.deriv_eq, deriv.fun_neg, deriv_fun_const_smul_field]
  refine (((hasDerivAt_deriv_exp_smul_mul_exp_smul_of_exp_eq hℓ hinv' (I • (x : A))
    (I • (y : A))).fun_const_smul I).fun_neg.congr_of_eventuallyEq hk).congr_deriv ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, I_mul_I, neg_one_smul, neg_one_smul, neg_sub_neg,
    Ring.lie_def, ← neg_sub ((x : A) * y), smul_neg, smul_neg, neg_neg,
    smul_comm I (1 / 2 : ℝ) ((x : A) * y - y * x), ← smul_assoc]
  congr 1
  rw [Complex.real_smul]
  push_cast
  ring

/-- **The second-order Baker–Campbell–Hausdorff term of the argument**, as a mixed second
derivative: `∂ₛ ∂ₜ arg (exp (i s x) exp (i t y))|_{0} = (i / 2) [x, y]`. -/
theorem deriv_deriv_argSelfAdjoint_expUnitary_mul_expUnitary (x y : selfAdjoint A) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (argSelfAdjoint
      (selfAdjoint.expUnitary (s • x) * selfAdjoint.expUnitary (t • y)) : A)) 0) 0 =
      (I / 2) • ⁅(x : A), (y : A)⁆ :=
  (hasDerivAt_deriv_argSelfAdjoint_expUnitary_mul_expUnitary x y).deriv

end Unitary

/-- info:
'Unitary.hasDerivAt_deriv_argSelfAdjoint_expUnitary_mul_expUnitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.hasDerivAt_deriv_argSelfAdjoint_expUnitary_mul_expUnitary

/-- info:
'Unitary.deriv_deriv_argSelfAdjoint_expUnitary_mul_expUnitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.deriv_deriv_argSelfAdjoint_expUnitary_mul_expUnitary
