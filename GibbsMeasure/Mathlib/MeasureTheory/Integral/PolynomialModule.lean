/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.RCLike.Basic

/-!
# Integrating module-valued polynomial families coefficient by coefficient

For a family in Mathlib's `PolynomialModule` with a common finite coefficient support and
integrable coefficients, the integral of its evaluation at `t` is the evaluation at `t` of the
polynomial whose coefficients are the coefficient integrals. The parameter is unrestricted.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset

namespace PolynomialModule

variable {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integration of a polynomial family with a common finite support is coefficientwise. -/
theorem integral_eval [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E]
    (P : Ω → PolynomialModule 𝕜 E) (s : Finset ℕ)
    (hs : ∀ x, (P x).coeff.support ⊆ s)
    (hP : ∀ n ∈ s, Integrable (fun x ↦ (P x).coeff n) μ) (t : 𝕜) :
    (∫ x, eval t (P x) ∂μ) =
      eval t (∑ n ∈ s, single 𝕜 n (∫ x, (P x).coeff n ∂μ)) := by
  have heval (x : Ω) : eval t (P x) = ∑ n ∈ s, t ^ n • (P x).coeff n :=
    Finsupp.sum_of_support_subset (P x).coeff (hs x) _ (fun _ _ ↦ smul_zero _)
  simp_rw [heval]
  rw [integral_finsetSum s (f := fun n x ↦ t ^ n • (P x).coeff n)
    (fun n hn ↦ (hP n hn).smul (t ^ n))]
  simp only [map_sum, eval_single, integral_smul]

end PolynomialModule

/-- info:
'PolynomialModule.integral_eval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialModule.integral_eval
