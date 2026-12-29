/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Polynomial.Module.Interpolation
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.PolynomialModule
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrating a polynomial family over a compact set

Let `p : X → PolynomialModule 𝕜 E` have all coefficients vanish from degree `d` on, and let its
values at `d` distinct parameters be continuous on a compact set `K`. Then every coefficient is
continuous on `K` (it is a fixed combination of these values), and the integral over `K` of the
value at EVERY parameter `r` is the value at `r` of the polynomial of the coefficient integrals,
for every measure that is finite on compact sets. No integrability is assumed.

* `PolynomialModule.continuousOn_coeff`;
* `PolynomialModule.setIntegral_eval_eq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Matrix

namespace PolynomialModule

variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace X]

/-- **The coefficients of a polynomial family are continuous on a set** on which its values at
`d` distinct parameters are continuous, when all coefficients vanish from degree `d` on. -/
theorem continuousOn_coeff {d : ℕ} {t : Fin d → 𝕜} (ht : Function.Injective t)
    {p : X → PolynomialModule 𝕜 E} (hp : ∀ x n, d ≤ n → (p x).coeff n = 0) {s : Set X}
    (hc : ∀ i, ContinuousOn (fun x ↦ eval (t i) (p x)) s) (n : ℕ) :
    ContinuousOn (fun x ↦ (p x).coeff n) s := by
  by_cases hn : n < d
  · have h : (fun x ↦ (p x).coeff n) =
        fun x ↦ ∑ i, (vandermonde t)⁻¹ ⟨n, hn⟩ i • eval (t i) (p x) :=
      funext fun x ↦ coeff_eq_sum_inv_vandermonde_smul_eval ht (hp x) n hn
    rw [h]
    exact continuousOn_finsetSum _ fun i _ ↦ (hc i).const_smul _
  · have h : (fun x ↦ (p x).coeff n) = fun _ ↦ 0 := funext fun x ↦ hp x n (not_lt.1 hn)
    rw [h]
    exact continuousOn_const

variable [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] [MeasurableSpace X] [OpensMeasurableSpace X]
  [T2Space X]

/-- **A polynomial family integrates coefficientwise over a compact set**: if all coefficients
of `p x` vanish from degree `d` on and its values at `d` distinct parameters are continuous on
the compact set `K`, then for every measure finite on compact sets and EVERY parameter `r`,
`∫_K eval r (p x) = eval r (∑_{n < d} single n (∫_K (p x).coeff n))`. -/
theorem setIntegral_eval_eq {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X}
    (hK : IsCompact K) {d : ℕ} {t : Fin d → 𝕜} (ht : Function.Injective t)
    {p : X → PolynomialModule 𝕜 E} (hp : ∀ x n, d ≤ n → (p x).coeff n = 0)
    (hc : ∀ i, ContinuousOn (fun x ↦ eval (t i) (p x)) K) (r : 𝕜) :
    ∫ x in K, eval r (p x) ∂μ =
      eval r (∑ n ∈ range d, single 𝕜 n (∫ x in K, (p x).coeff n ∂μ)) :=
  integral_eval (μ := μ.restrict K) p (range d)
    (fun x n hn ↦ mem_range.2 (lt_of_not_ge fun h ↦ (Finsupp.mem_support_iff.1 hn) (hp x n h)))
    (fun n _ ↦ (continuousOn_coeff ht hp hc n).integrableOn_compact hK) r

end PolynomialModule

/-- info:
'PolynomialModule.continuousOn_coeff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialModule.continuousOn_coeff

/-- info:
'PolynomialModule.setIntegral_eval_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialModule.setIntegral_eval_eq
