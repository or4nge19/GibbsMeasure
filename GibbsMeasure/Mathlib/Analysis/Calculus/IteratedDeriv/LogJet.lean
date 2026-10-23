/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Low-order jets of `exp ∘ L` and `log ∘ N` for even functions

The iterated derivatives of an even (odd) function at `-x` are those at `x` times `(-1) ^ n`
(`-(-1) ^ n`), so the odd (even) ones vanish at `0`. For `L` analytic at `x`, the derivatives of
`exp ∘ L` up to order four are the moment–cumulant polynomials in those of `L`; for `L` even
they reduce, at `0`, to `exp (L 0) * L''` and `exp (L 0) * (L'''' + 3 L''²)`. For `N` even,
analytic at `0` and `N 0 = 1`, the principal logarithm satisfies `(log N)'' 0 = N'' 0` and
`(log N)'''' 0 = N'''' 0 - 3 N'' 0 ²`: the second and fourth cumulants of an even jet.

## Main results

* (parity, in `Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean`)
  `Function.Even.iteratedDeriv_eq_zero_of_odd`: the odd derivatives of an even function vanish at
  `0`.
* `iteratedDeriv_succ_cexp_comp`: `(exp ∘ L)⁽ⁿ⁺¹⁾ = ∑ᵢ (n choose i) (exp ∘ L)⁽ⁱ⁾ L⁽ⁿ⁻ⁱ⁺¹⁾`, the
  Leibniz rule for `(exp ∘ L)' = (exp ∘ L) * L'`; `iteratedDeriv_two_cexp_comp`,
  `iteratedDeriv_three_cexp_comp`, `iteratedDeriv_four_cexp_comp`: its closed forms.
* `Function.Even.iteratedDeriv_two_cexp_comp`, `Function.Even.iteratedDeriv_four_cexp_comp`: the
  even case at `0`.
* `Function.Even.iteratedDeriv_two_clog_comp`, `Function.Even.iteratedDeriv_four_clog_comp`:
  `iteratedDeriv 2 (log ∘ N) 0 = iteratedDeriv 2 N 0` and
  `iteratedDeriv 4 (log ∘ N) 0 = iteratedDeriv 4 N 0 - 3 * iteratedDeriv 2 N 0 ^ 2`.

## Searches

Searched at the pin `d13f23b7`: Mathlib has `Function.Even`, `Function.Odd`
(`Mathlib/Algebra/Group/EvenFunction.lean`), `iteratedDeriv_comp_neg`, the Leibniz rule
`iteratedDeriv_mul`, `Filter.EventuallyEq.iteratedDeriv_eq`, `deriv_cexp` and
`iteratedDeriv_cexp_const_mul`, and Faà di Bruno over `OrderedFinpartition`
(`iteratedFDeriv_comp`); it has no parity lemma for `iteratedDeriv` and no closed form of an
iterated derivative of `exp ∘ L`. The carrier has Faà di Bruno for `exp` over set partitions
(`iteratedFDeriv_exp_comp_eq_sum_finpartition`, in `Calculus/ContDiff/FaaDiBruno.lean`) and
the cumulant–derivative identity for random variables
(`ProbabilityTheory.jointCumulant_const_eq_iteratedDeriv_cgf`); the one-variable closed forms
below use the Leibniz recursion directly, which is shorter than specializing the partition sum.
-/

@[expose] public section

open Complex Finset Filter


variable {L : ℂ → ℂ} {x : ℂ}

/-- The Leibniz rule for `(exp ∘ L)' = (exp ∘ L) * L'`: the `(n + 1)`-st derivative of `exp ∘ L`
at a point where `L` is analytic. -/
theorem iteratedDeriv_succ_cexp_comp (hL : AnalyticAt ℂ L x) (n : ℕ) :
    iteratedDeriv (n + 1) (fun z ↦ cexp (L z)) x = ∑ i ∈ range (n + 1),
      n.choose i * iteratedDeriv i (fun z ↦ cexp (L z)) x * iteratedDeriv (n - i + 1) L x := by
  have hd : deriv (fun z ↦ cexp (L z)) =ᶠ[nhds x] (fun z ↦ cexp (L z)) * deriv L := by
    filter_upwards [hL.eventually_analyticAt] with y hy
    exact deriv_cexp hy.differentiableAt
  rw [iteratedDeriv_succ', hd.iteratedDeriv_eq,
    iteratedDeriv_mul (f := fun z ↦ cexp (L z)) hL.cexp.contDiffAt hL.deriv.contDiffAt]
  simp only [iteratedDeriv_succ']

/-- The second derivative of `exp ∘ L`: `exp L * (L'' + L'²)`. -/
theorem iteratedDeriv_two_cexp_comp (hL : AnalyticAt ℂ L x) :
    iteratedDeriv 2 (fun z ↦ cexp (L z)) x =
      cexp (L x) * (iteratedDeriv 2 L x + deriv L x ^ 2) := by
  rw [iteratedDeriv_succ_cexp_comp hL]
  simp [sum_range_succ, iteratedDeriv_succ_cexp_comp hL 0]
  ring

/-- The third derivative of `exp ∘ L`: `exp L * (L''' + 3 L' L'' + L'³)`. -/
theorem iteratedDeriv_three_cexp_comp (hL : AnalyticAt ℂ L x) :
    iteratedDeriv 3 (fun z ↦ cexp (L z)) x = cexp (L x) *
      (iteratedDeriv 3 L x + 3 * deriv L x * iteratedDeriv 2 L x + deriv L x ^ 3) := by
  rw [iteratedDeriv_succ_cexp_comp hL]
  simp [sum_range_succ, iteratedDeriv_succ_cexp_comp hL 0, iteratedDeriv_two_cexp_comp hL]
  ring

/-- The fourth derivative of `exp ∘ L`:
`exp L * (L'''' + 4 L' L''' + 3 L''² + 6 L'² L'' + L'⁴)`. -/
theorem iteratedDeriv_four_cexp_comp (hL : AnalyticAt ℂ L x) :
    iteratedDeriv 4 (fun z ↦ cexp (L z)) x = cexp (L x) *
      (iteratedDeriv 4 L x + 4 * deriv L x * iteratedDeriv 3 L x + 3 * iteratedDeriv 2 L x ^ 2 +
        6 * deriv L x ^ 2 * iteratedDeriv 2 L x + deriv L x ^ 4) := by
  rw [iteratedDeriv_succ_cexp_comp hL]
  simp [sum_range_succ, iteratedDeriv_succ_cexp_comp hL 0, iteratedDeriv_two_cexp_comp hL,
    iteratedDeriv_three_cexp_comp hL]
  ring

namespace Function.Even

/-- For `L` even and analytic at `0`, `(exp ∘ L)'' 0 = exp (L 0) * L'' 0`. -/
theorem iteratedDeriv_two_cexp_comp (hL : L.Even) (hL' : AnalyticAt ℂ L 0) :
    iteratedDeriv 2 (fun z ↦ cexp (L z)) 0 = cexp (L 0) * iteratedDeriv 2 L 0 := by
  rw [_root_.iteratedDeriv_two_cexp_comp hL', ← iteratedDeriv_one,
    hL.iteratedDeriv_eq_zero_of_odd odd_one]
  ring

/-- For `L` even and analytic at `0`, `(exp ∘ L)'''' 0 = exp (L 0) * (L'''' 0 + 3 L'' 0 ²)`. -/
theorem iteratedDeriv_four_cexp_comp (hL : L.Even) (hL' : AnalyticAt ℂ L 0) :
    iteratedDeriv 4 (fun z ↦ cexp (L z)) 0 =
      cexp (L 0) * (iteratedDeriv 4 L 0 + 3 * iteratedDeriv 2 L 0 ^ 2) := by
  rw [_root_.iteratedDeriv_four_cexp_comp hL', ← iteratedDeriv_one,
    hL.iteratedDeriv_eq_zero_of_odd odd_one,
    hL.iteratedDeriv_eq_zero_of_odd (by decide : Odd 3)]
  ring

variable {N : ℂ → ℂ}

/-- For `N` even, analytic at `0` and `N 0 = 1`, the second derivative of the principal
logarithm of `N` at `0` is that of `N`. -/
theorem iteratedDeriv_two_clog_comp (hN : N.Even) (hN' : AnalyticAt ℂ N 0) (hN0 : N 0 = 1) :
    iteratedDeriv 2 (fun z ↦ log (N z)) 0 = iteratedDeriv 2 N 0 := by
  have hL : (fun z ↦ log (N z)).Even := hN.left_comp log
  have hNL : N =ᶠ[nhds 0] fun z ↦ cexp (log (N z)) := by
    filter_upwards [hN'.continuousAt.eventually_ne (by simp [hN0] : N 0 ≠ 0)] with z hz
    exact (exp_log hz).symm
  rw [hNL.iteratedDeriv_eq, hL.iteratedDeriv_two_cexp_comp (hN'.clog (by simp [hN0]))]
  simp [hN0]

/-- For `N` even, analytic at `0` and `N 0 = 1`, the fourth derivative of the principal
logarithm of `N` at `0` is `N'''' 0 - 3 N'' 0 ²`: the fourth cumulant of the even jet. -/
theorem iteratedDeriv_four_clog_comp (hN : N.Even) (hN' : AnalyticAt ℂ N 0) (hN0 : N 0 = 1) :
    iteratedDeriv 4 (fun z ↦ log (N z)) 0 =
      iteratedDeriv 4 N 0 - 3 * iteratedDeriv 2 N 0 ^ 2 := by
  have hL : (fun z ↦ log (N z)).Even := hN.left_comp log
  have hNL : N =ᶠ[nhds 0] fun z ↦ cexp (log (N z)) := by
    filter_upwards [hN'.continuousAt.eventually_ne (by simp [hN0] : N 0 ≠ 0)] with z hz
    exact (exp_log hz).symm
  rw [← hN.iteratedDeriv_two_clog_comp hN' hN0, hNL.iteratedDeriv_eq,
    hL.iteratedDeriv_four_cexp_comp (hN'.clog (by simp [hN0]))]
  simp [hN0]

end Function.Even
