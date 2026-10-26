/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Analytic.Constructions

/-!
# The low derivatives of `exp ∘ ℓ` and the even fourth cumulant

For `N = exp ∘ ℓ` with `ℓ` analytic at `x`, the derivative `N' = ℓ' N` and Leibniz's rule give
`N^{(k+1)}(x) = ∑_{i ≤ k} (k choose i) ℓ^{(i+1)}(x) N^{(k-i)}(x)`
(`Complex.iteratedDeriv_succ_exp_comp`). For an **even** `ℓ` with `ℓ(0) = 0` the odd derivatives
vanish and the fourth derivatives are related by the cumulant identity

  `ℓ^{(4)}(0) = N^{(4)}(0) - 3 N''(0)²`,  `N''(0) = ℓ''(0)`

(`Complex.iteratedDeriv_four_eq_of_even`, `Complex.iteratedDeriv_two_exp_comp_of_even`). With
Cauchy's estimate (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) a bound
`|N - 1| ≤ C` on a circle of radius `R` gives `|N''(0)| ≤ 2C/R²` and `|N^{(4)}(0)| ≤ 24C/R⁴`
(`Complex.norm_iteratedDeriv_le_of_norm_sub_one_le`).

Searched (pin `d13f23b7`): `iteratedDeriv_mul` (Leibniz), `iteratedDeriv_succ'`,
`Filter.EventuallyEq.iteratedDeriv_eq`, `iteratedDeriv_comp_neg` and Cauchy's estimate are
consumed; Mathlib's Faà di Bruno (`iteratedDeriv_comp_three`) stops at order three and has no
closed form of the fourth derivative of `exp ∘ ℓ`.

## References

* RRM1: *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), after
  Proposition 7.1, (interacting-free-jet) and `ℓ₀^{(4)}(0) = c₄ - 3 c₂²`.
-/

@[expose] public section

open Filter Topology Metric

namespace Complex

variable {ℓ : ℂ → ℂ} {x : ℂ}

/-- **The derivatives of `exp ∘ ℓ`**: for `ℓ` analytic at `x`,
`(exp ∘ ℓ)^{(k+1)}(x) = ∑_{i ≤ k} (k choose i) ℓ^{(i+1)}(x) (exp ∘ ℓ)^{(k-i)}(x)`. -/
theorem iteratedDeriv_succ_exp_comp (hℓ : AnalyticAt ℂ ℓ x) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z ↦ exp (ℓ z)) x = ∑ i ∈ Finset.range (k + 1),
      k.choose i * iteratedDeriv (i + 1) ℓ x * iteratedDeriv (k - i) (fun z ↦ exp (ℓ z)) x := by
  have hev : (deriv fun z ↦ exp (ℓ z)) =ᶠ[𝓝 x] (deriv ℓ * fun z ↦ exp (ℓ z)) := by
    filter_upwards [hℓ.eventually_analyticAt] with z hz
    rw [Pi.mul_apply, (hz.differentiableAt.hasDerivAt.cexp).deriv, mul_comm]
  have hdℓ : ContDiffAt ℂ k (deriv ℓ) x := hℓ.deriv.contDiffAt
  have hN : ContDiffAt ℂ k (fun z ↦ exp (ℓ z)) x := hℓ.cexp.contDiffAt
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_mul hdℓ hN]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← iteratedDeriv_succ']

/-- The odd derivatives of an even function vanish at `0`. -/
theorem iteratedDeriv_eq_zero_of_even (hev : ∀ z, ℓ (-z) = ℓ z) {n : ℕ} (hn : Odd n) :
    iteratedDeriv n ℓ 0 = 0 := by
  have h := iteratedDeriv_comp_neg n ℓ 0
  simp only [hev, neg_zero, hn.neg_one_pow, smul_eq_mul, neg_mul, one_mul] at h
  have : (fun x ↦ ℓ x) = ℓ := rfl
  rw [this] at h
  linear_combination h / 2

/-- **The second derivative of `exp ∘ ℓ`** for an even analytic `ℓ` with `ℓ(0) = 0`:
`(exp ∘ ℓ)''(0) = ℓ''(0)`. -/
theorem iteratedDeriv_two_exp_comp_of_even (hℓ : AnalyticAt ℂ ℓ 0) (hev : ∀ z, ℓ (-z) = ℓ z)
    (h0 : ℓ 0 = 0) : iteratedDeriv 2 (fun z ↦ exp (ℓ z)) 0 = iteratedDeriv 2 ℓ 0 := by
  have h1 := iteratedDeriv_eq_zero_of_even hev (n := 1) (by decide)
  rw [iteratedDeriv_succ_exp_comp hℓ 1]
  simp [Finset.sum_range_succ, h1, h0, iteratedDeriv_zero]

/-- **The even fourth cumulant**: for an even analytic `ℓ` with `ℓ(0) = 0` and `N = exp ∘ ℓ`,
`N^{(4)}(0) = ℓ^{(4)}(0) + 3 ℓ''(0)²`. -/
theorem iteratedDeriv_four_exp_comp_of_even (hℓ : AnalyticAt ℂ ℓ 0) (hev : ∀ z, ℓ (-z) = ℓ z)
    (h0 : ℓ 0 = 0) : iteratedDeriv 4 (fun z ↦ exp (ℓ z)) 0 =
      iteratedDeriv 4 ℓ 0 + 3 * iteratedDeriv 2 ℓ 0 ^ 2 := by
  have h1 := iteratedDeriv_eq_zero_of_even hev (n := 1) (by decide)
  have h3 := iteratedDeriv_eq_zero_of_even hev (n := 3) (by decide)
  have hN1 : iteratedDeriv 1 (fun z ↦ exp (ℓ z)) 0 = 0 := by
    rw [iteratedDeriv_succ_exp_comp hℓ 0]
    simp [h1]
  have hN2 := iteratedDeriv_two_exp_comp_of_even hℓ hev h0
  have hN3 : iteratedDeriv 3 (fun z ↦ exp (ℓ z)) 0 = 0 := by
    rw [iteratedDeriv_succ_exp_comp hℓ 2]
    simp [Finset.sum_range_succ, h1, h3, hN1]
  rw [iteratedDeriv_succ_exp_comp hℓ 3]
  simp [Finset.sum_range_succ, h1, h3, hN1, hN2, hN3, h0, iteratedDeriv_zero, Nat.choose]
  ring

/-- **The even fourth cumulant from the moments**: `ℓ^{(4)}(0) = N^{(4)}(0) - 3 N''(0)²`. -/
theorem iteratedDeriv_four_eq_of_even (hℓ : AnalyticAt ℂ ℓ 0) (hev : ∀ z, ℓ (-z) = ℓ z)
    (h0 : ℓ 0 = 0) : iteratedDeriv 4 ℓ 0 =
      iteratedDeriv 4 (fun z ↦ exp (ℓ z)) 0 - 3 * iteratedDeriv 2 (fun z ↦ exp (ℓ z)) 0 ^ 2 := by
  rw [iteratedDeriv_four_exp_comp_of_even hℓ hev h0, iteratedDeriv_two_exp_comp_of_even hℓ hev h0]
  ring

/-- **Cauchy's estimate about `1`**: if `N` is differentiable on the disc of radius `R`, continuous
on its closure and `|N - 1| ≤ C` on its boundary, then `|N^{(n)}(c)| ≤ n! C / Rⁿ` for `n ≥ 1`. -/
theorem norm_iteratedDeriv_le_of_norm_sub_one_le {N : ℂ → ℂ} {c : ℂ} {R C : ℝ} (hR : 0 < R)
    (hN : DiffContOnCl ℂ N (ball c R)) (hC : ∀ z ∈ sphere c R, ‖N z - 1‖ ≤ C) {n : ℕ}
    (hn : n ≠ 0) : ‖iteratedDeriv n N c‖ ≤ n.factorial * C / R ^ n := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (hN.sub_const 1) hC
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hd : (deriv fun z ↦ N z - 1) = deriv N := funext fun z ↦ deriv_sub_const 1
  rwa [iteratedDeriv_succ', hd, ← iteratedDeriv_succ'] at h

end Complex
