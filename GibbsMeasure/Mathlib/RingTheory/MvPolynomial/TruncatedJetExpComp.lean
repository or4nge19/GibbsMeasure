/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJetExp
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Complex.ExpCompJet
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The exponential polynomial of a jet is the jet of the exponential

Let `w` be analytic at `0` with `w(0) = 0`, `a_j = w^{(j)}(0)/j!`, and let
`P = ∑_{i<m} a_{i+1} t_c^{i+1}` be its jet in the variable `t_c`. The exponential polynomial
`∑_{n<m'} P^{n+1}/(n+1)!` of `P` (the polynomial of `MvPolynomial.weightedCoeffNorm_sum_expPoly_le`)
has, at `t_c^j` for `j ≤ min m m'`, the Taylor coefficient `(e^w - 1)^{(j)}(0)/j!` of
`e^w - 1` (`MvPolynomial.coeff_single_sum_expPoly_cauchyJet_eq`): modulo `t_c^{min m m' + 1}` it
is the jet of `e^w - 1`, the truncated jet map being multiplicative. The hypothesis `w(0) = 0` is
needed: `e^w = e^{w(0)} e^{w - w(0)}` rescales every coefficient.

* `MvPolynomial.coeff_single_mul_eq_sum_range`: the coefficients at the powers of one variable of
  a product convolve; `MvPolynomial.coeff_single_pderiv`, `MvPolynomial.coeff_single_pow_eq_zero`.
* `MvPolynomial.pderiv_sum_range_C_inv_factorial_mul_pow`: `∂(∑_{n≤m'} P^n/n!) =
  ∂P · (∑_{n≤m'} P^n/n! - P^{m'}/m'!)`.
* `Complex.add_one_mul_iteratedDeriv_succ_exp_comp_div_factorial`: the Taylor coefficients `b_k`
  of `exp ∘ w` satisfy `(k+1) b_{k+1} = ∑_{i≤k} (i+1) a_{i+1} b_{k-i}`
  (from `Complex.iteratedDeriv_succ_exp_comp`); `Complex.eq_of_succ_mul_eq_sum_range`: a sequence
  is determined by this recursion and its value at `0`.
* `MvPolynomial.weightedCoeffNorm_sum_jet_exp_sub_one_le`: for `w` holomorphic on `|t| < R`,
  continuous on the closure, `w(0) = 0` and `|w| ≤ M ≤ 1` on `|t| = R`, the jet of `e^w - 1` through
  order `m` has `‖·‖_r ≤ 2M` for `2r ≤ R` (truncation decreases the norm,
  `MvPolynomial.weightedCoeffNorm_sum_monomial_coeff_le`).
-/

@[expose] public section

open Finset

namespace Complex

/-- **A sequence determined by the exponential recursion**: if `f` and `b` agree at `0` and both
satisfy `(k+1) x_{k+1} = ∑_{i≤k} (i+1) a_{i+1} x_{k-i}` for `k < N`, they agree up to `N`. -/
theorem eq_of_succ_mul_eq_sum_range {f b a : ℕ → ℂ} {N : ℕ} (h0 : f 0 = b 0)
    (hf : ∀ k < N, f (k + 1) * ((k : ℂ) + 1) =
      ∑ i ∈ range (k + 1), ((i : ℂ) + 1) * a (i + 1) * f (k - i))
    (hb : ∀ k < N, b (k + 1) * ((k : ℂ) + 1) =
      ∑ i ∈ range (k + 1), ((i : ℂ) + 1) * a (i + 1) * b (k - i)) :
    ∀ j ≤ N, f j = b j := by
  intro j
  refine Nat.strong_induction_on j ?_
  intro j ih hj
  rcases j with _ | k
  · exact h0
  · have hk1 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    refine mul_right_cancel₀ hk1 ?_
    rw [hf k (by omega), hb k (by omega)]
    exact sum_congr rfl fun i _ ↦ by rw [ih (k - i) (by omega) (by omega)]

/-- **The Taylor coefficients of `exp ∘ w`**: for `w` analytic at `0`, with
`a_j = w^{(j)}(0)/j!` and `b_j = (exp ∘ w)^{(j)}(0)/j!`,
`(k+1) b_{k+1} = ∑_{i≤k} (i+1) a_{i+1} b_{k-i}`. -/
theorem add_one_mul_iteratedDeriv_succ_exp_comp_div_factorial {w : ℂ → ℂ}
    (hw : AnalyticAt ℂ w 0) (k : ℕ) :
    ((k : ℂ) + 1) * (iteratedDeriv (k + 1) (fun t ↦ exp (w t)) 0 / ((k + 1).factorial : ℂ)) =
      ∑ i ∈ range (k + 1), ((i : ℂ) + 1) *
        (iteratedDeriv (i + 1) w 0 / ((i + 1).factorial : ℂ)) *
          (iteratedDeriv (k - i) (fun t ↦ exp (w t)) 0 / ((k - i).factorial : ℂ)) := by
  have hk1 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hk : ((k : ℂ) + 1) *
      (iteratedDeriv (k + 1) (fun t ↦ exp (w t)) 0 / ((k + 1).factorial : ℂ)) =
      iteratedDeriv (k + 1) (fun t ↦ exp (w t)) 0 / (k.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    try ring
  rw [hk, iteratedDeriv_succ_exp_comp hw k, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hc : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hC : (k.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hik).ne'
  have hif : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
  have hkif : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k - i))
  have hi1 : (i : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero i
  rw [← hc, Nat.factorial_succ i]
  push_cast
  field_simp
  try ring

end Complex

namespace MvPolynomial

variable {σ : Type*} {R : Type*} [CommSemiring R]

/-- The coefficients of a product at the powers of one variable convolve:
`[t_c^k](A B) = ∑_{i ≤ k} [t_c^i] A · [t_c^{k-i}] B`. -/
theorem coeff_single_mul_eq_sum_range (c : σ) (A B : MvPolynomial σ R) (k : ℕ) :
    (A * B).coeff (Finsupp.single c k) =
      ∑ i ∈ range (k + 1), A.coeff (Finsupp.single c i) * B.coeff (Finsupp.single c (k - i)) := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, sum_map,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- `[t_c^k] ∂_c F = (k+1) [t_c^{k+1}] F`. -/
theorem coeff_single_pderiv (c : σ) (F : MvPolynomial σ R) (k : ℕ) :
    (pderiv c F).coeff (Finsupp.single c k) = F.coeff (Finsupp.single c (k + 1)) * (k + 1) := by
  rw [coeff_pderiv, ← Finsupp.single_add, Finsupp.single_eq_same]

/-- If `[t_c^0] A = 0`, then `[t_c^l] A^n = 0` for `l < n`. -/
theorem coeff_single_pow_eq_zero (c : σ) {A : MvPolynomial σ R}
    (hA : A.coeff (Finsupp.single c 0) = 0) (n : ℕ) :
    ∀ l < n, (A ^ n).coeff (Finsupp.single c l) = 0 := by
  induction n with
  | zero => intro l hl; exact absurd hl (Nat.not_lt_zero l)
  | succ n ih =>
    intro l hl
    rw [pow_succ', coeff_single_mul_eq_sum_range]
    refine sum_eq_zero fun i hi ↦ ?_
    have hil : i ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, hA, zero_mul]
    · rw [ih (l - i) (by omega), mul_zero]

/-- The jet `∑_{j<m} a_{j+1} t_c^{j+1}` has `[t_c^{k+1}] = a_{k+1}` for `k < m` and `0`
otherwise. -/
theorem coeff_single_succ_sum_monomial_single (c : σ) (a : ℕ → R) (m k : ℕ) :
    (∑ j ∈ range m, monomial (Finsupp.single c (j + 1)) (a (j + 1))).coeff
        (Finsupp.single c (k + 1)) =
      if k < m then a (k + 1) else 0 := by
  classical
  rw [coeff_sum]
  have hne : ∀ j, j ≠ k →
      (monomial (Finsupp.single c (j + 1)) (a (j + 1))).coeff (Finsupp.single c (k + 1)) = 0 := by
    intro j hjk
    rw [coeff_monomial, ite_eq_right]
    intro h
    have := Finsupp.single_injective c h
    omega
  split_ifs with hk
  · rw [sum_eq_single k (fun j _ hjk ↦ hne j hjk) (fun hk' ↦ absurd (mem_range.2 hk) hk'),
      coeff_monomial, ite_eq_left rfl]
  · exact sum_eq_zero fun j hj ↦ hne j fun h ↦ hk (by have := mem_range.1 hj; omega)

/-- The jet `∑_{j<m} a_{j+1} t_c^{j+1}` has no constant term. -/
theorem coeff_single_zero_sum_monomial_single (c : σ) (a : ℕ → R) (m : ℕ) :
    (∑ j ∈ range m, monomial (Finsupp.single c (j + 1)) (a (j + 1))).coeff (Finsupp.single c 0) =
      0 := by
  classical
  rw [coeff_sum]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [coeff_monomial, ite_eq_right]
  intro h
  have := Finsupp.single_injective c h
  omega

/-- `∂_c (∑_{n≤m'} P^n/n!) = ∂_c P · (∑_{n≤m'} P^n/n! - P^{m'}/m'!)`. -/
theorem pderiv_sum_range_C_inv_factorial_mul_pow (c : σ) (P : MvPolynomial σ ℂ) (m' : ℕ) :
    pderiv c (∑ n ∈ range (m' + 1), C ((n.factorial : ℂ)⁻¹) * P ^ n) =
      pderiv c P * (∑ n ∈ range (m' + 1), C ((n.factorial : ℂ)⁻¹) * P ^ n -
        C ((m'.factorial : ℂ)⁻¹) * P ^ m') := by
  induction m' with
  | zero => simp
  | succ m' ih =>
    rw [sum_range_succ, map_add, ih, pderiv_C_mul, pderiv_pow]
    have hs : C (((m' + 1).factorial : ℂ)⁻¹) * ((m' + 1 : ℕ) : MvPolynomial σ ℂ) =
        C ((m'.factorial : ℂ)⁻¹) := by
      rw [← map_natCast (C : ℂ →+* MvPolynomial σ ℂ), ← map_mul]
      congr 1
      have h1 : (m'.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m')
      have h2 : (m' : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m'
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      try ring
    simp only [Nat.add_sub_cancel]
    linear_combination (pderiv c P * P ^ m') * hs

/-- If `[t_c^0] P = 0`, then `[t_c^0] ∑_{n≤m'} P^n/n! = 1`. -/
theorem coeff_single_zero_sum_range_inv_factorial_mul_pow (c : σ) {P : MvPolynomial σ ℂ}
    (hP0 : P.coeff (Finsupp.single c 0) = 0) (m' : ℕ) :
    (∑ n ∈ range (m' + 1), C ((n.factorial : ℂ)⁻¹) * P ^ n).coeff (Finsupp.single c 0) = 1 := by
  rw [coeff_sum, sum_range_succ', sum_eq_zero, zero_add]
  · simp
  · intro n _
    rw [coeff_C_mul, coeff_single_pow_eq_zero c hP0 (n + 1) 0 (Nat.succ_pos n), mul_zero]

/-- **The exponential recursion of the polynomial side**: if `[t_c^0] P = 0` and
`[t_c^{i+1}] P = a_{i+1}` for `i < m`, the coefficients `f_k = [t_c^k] ∑_{n≤m'} P^n/n!` satisfy
`(k+1) f_{k+1} = ∑_{i≤k} (i+1) a_{i+1} f_{k-i}` for `k < m`, `k < m'`. -/
theorem coeff_single_succ_sum_range_inv_factorial_mul_pow (c : σ) {P : MvPolynomial σ ℂ}
    {a : ℕ → ℂ} {m m' : ℕ} (hP0 : P.coeff (Finsupp.single c 0) = 0)
    (hPa : ∀ i < m, P.coeff (Finsupp.single c (i + 1)) = a (i + 1)) {k : ℕ} (hkm : k < m)
    (hkm' : k < m') :
    (∑ n ∈ range (m' + 1), C ((n.factorial : ℂ)⁻¹) * P ^ n).coeff (Finsupp.single c (k + 1)) *
        ((k : ℂ) + 1) =
      ∑ i ∈ range (k + 1), ((i : ℂ) + 1) * a (i + 1) *
        (∑ n ∈ range (m' + 1), C ((n.factorial : ℂ)⁻¹) * P ^ n).coeff
          (Finsupp.single c (k - i)) := by
  rw [← coeff_single_pderiv, pderiv_sum_range_C_inv_factorial_mul_pow,
    coeff_single_mul_eq_sum_range]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [coeff_single_pderiv, hPa i (by omega), coeff_sub, coeff_C_mul,
    coeff_single_pow_eq_zero c hP0 m' (k - i) (by omega), mul_zero, sub_zero]
  ring

/-- Under the hypotheses of `coeff_single_succ_sum_range_inv_factorial_mul_pow`, a sequence `b`
with `b_0 = 1` and the same recursion for `k < min m m'` is `[t_c^j] ∑_{n≤m'} P^n/n!` for
`j ≤ min m m'`. -/
theorem coeff_single_sum_range_inv_factorial_mul_pow_eq {c : σ} {P : MvPolynomial σ ℂ}
    {a b : ℕ → ℂ} {m m' : ℕ} (hP0 : P.coeff (Finsupp.single c 0) = 0)
    (hPa : ∀ i < m, P.coeff (Finsupp.single c (i + 1)) = a (i + 1)) (hb0 : b 0 = 1)
    (hb : ∀ k < min m m', b (k + 1) * ((k : ℂ) + 1) =
      ∑ i ∈ range (k + 1), ((i : ℂ) + 1) * a (i + 1) * b (k - i))
    {j : ℕ} (hj : j ≤ min m m') :
    (∑ n ∈ range (m' + 1), C ((n.factorial : ℂ)⁻¹) * P ^ n).coeff (Finsupp.single c j) = b j :=
  Complex.eq_of_succ_mul_eq_sum_range
    (f := fun j ↦ (∑ n ∈ range (m' + 1), C ((n.factorial : ℂ)⁻¹) * P ^ n).coeff
      (Finsupp.single c j))
    ((coeff_single_zero_sum_range_inv_factorial_mul_pow c hP0 m').trans hb0.symm)
    (fun _ hk ↦ coeff_single_succ_sum_range_inv_factorial_mul_pow c hP0 hPa
      (lt_min_iff.1 hk).1 (lt_min_iff.1 hk).2) hb j hj

/-- **The exponential polynomial of the jet is the jet of `e^w - 1`**: for `w` analytic at `0`
with `w(0) = 0` and `j ≤ m`, `j ≤ m'`, the coefficient at `t_c^j` of the exponential polynomial
`∑_{n<m'} P^{n+1}/(n+1)!` of the jet `P = ∑_{i<m} w^{(i+1)}(0)/(i+1)! t_c^{i+1}` is the Taylor
coefficient `(e^w - 1)^{(j)}(0)/j!`. With `MvPolynomial.vars_sum_expPoly_cauchyJet_subset` the
polynomial is the jet of `e^w - 1` through order `min m m'`. -/
theorem coeff_single_sum_expPoly_cauchyJet_eq (c : σ) {w : ℂ → ℂ} (hw : AnalyticAt ℂ w 0)
    (hw0 : w 0 = 0) {m m' j : ℕ} (hjm : j ≤ m) (hjm' : j ≤ m') :
    (∑ n ∈ range m', C (((n + 1).factorial : ℂ)⁻¹) *
      (∑ i ∈ range m, monomial (Finsupp.single c (i + 1))
        (iteratedDeriv (i + 1) w 0 / ((i + 1).factorial : ℂ))) ^ (n + 1)).coeff
        (Finsupp.single c j) =
      iteratedDeriv j (fun t ↦ Complex.exp (w t) - 1) 0 / (j.factorial : ℂ) := by
  have hP0 : (∑ i ∈ range m, monomial (Finsupp.single c (i + 1))
      (iteratedDeriv (i + 1) w 0 / ((i + 1).factorial : ℂ))).coeff (Finsupp.single c 0) = 0 :=
    coeff_single_zero_sum_monomial_single c (fun i ↦ iteratedDeriv i w 0 / (i.factorial : ℂ)) m
  have hPa : ∀ i < m, (∑ l ∈ range m, monomial (Finsupp.single c (l + 1))
      (iteratedDeriv (l + 1) w 0 / ((l + 1).factorial : ℂ))).coeff (Finsupp.single c (i + 1)) =
        (fun i ↦ iteratedDeriv i w 0 / (i.factorial : ℂ)) (i + 1) := fun i hi ↦
    (coeff_single_succ_sum_monomial_single c
      (fun i ↦ iteratedDeriv i w 0 / (i.factorial : ℂ)) m i).trans (ite_eq_left hi)
  have hb0 : (fun j ↦ iteratedDeriv j (fun t ↦ Complex.exp (w t)) 0 / (j.factorial : ℂ)) 0 = 1 := by
    simp [hw0]
  have hF := coeff_single_sum_range_inv_factorial_mul_pow_eq
    (a := fun i ↦ iteratedDeriv i w 0 / (i.factorial : ℂ))
    (b := fun j ↦ iteratedDeriv j (fun t ↦ Complex.exp (w t)) 0 / (j.factorial : ℂ)) hP0 hPa hb0
    (fun k _ ↦ (mul_comm _ _).trans
      (Complex.add_one_mul_iteratedDeriv_succ_exp_comp_div_factorial hw k))
    (le_min hjm hjm')
  have hQ : (∑ n ∈ range m', C (((n + 1).factorial : ℂ)⁻¹) *
      (∑ i ∈ range m, monomial (Finsupp.single c (i + 1))
        (iteratedDeriv (i + 1) w 0 / ((i + 1).factorial : ℂ))) ^ (n + 1)) =
      (∑ n ∈ range (m' + 1), C ((n.factorial : ℂ)⁻¹) *
        (∑ i ∈ range m, monomial (Finsupp.single c (i + 1))
          (iteratedDeriv (i + 1) w 0 / ((i + 1).factorial : ℂ))) ^ n) - 1 := by
    rw [sum_range_succ']
    simp
  rw [hQ, coeff_sub, hF]
  rcases j with _ | j
  · simp [hw0]
  · have hsub : iteratedDeriv (j + 1) (fun t ↦ Complex.exp (w t) - 1) =
        iteratedDeriv (j + 1) (fun t ↦ Complex.exp (w t)) := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1
      funext x
      exact deriv_sub_const 1
    classical
    rw [coeff_one, ite_eq_right (fun h ↦ by simpa using h.symm), sub_zero, hsub]

/-- The jet `∑_{j<m} a_j t_c^{j+1}` involves only `t_c`. -/
theorem vars_sum_monomial_single_subset (c : σ) (a : ℕ → ℂ) (m : ℕ) :
    (∑ j ∈ range m, monomial (Finsupp.single c (j + 1)) (a j)).vars ⊆ {c} := by
  classical
  refine (vars_sum_subset _ _).trans ?_
  refine biUnion_subset.2 fun j _ ↦ ?_
  by_cases h0 : a j = 0
  · rw [h0, monomial_zero, vars_0]
    exact empty_subset _
  · rw [vars_monomial h0]
    exact Finsupp.support_single_subset

/-- **Truncation decreases the weighted coefficient norm**: the part
`∑_{j<m} [t_c^{j+1}] Q · t_c^{j+1}` of `Q` has `‖·‖_r ≤ ‖Q‖_r`. -/
theorem weightedCoeffNorm_sum_monomial_coeff_le {r : ℝ} (hr : 0 ≤ r) (c : σ)
    (Q : MvPolynomial σ ℂ) (m : ℕ) :
    weightedCoeffNorm r (∑ j ∈ range m,
      monomial (Finsupp.single c (j + 1)) (Q.coeff (Finsupp.single c (j + 1)))) ≤
      weightedCoeffNorm r Q := by
  classical
  have hinj : Set.InjOn (fun j : ℕ ↦ Finsupp.single c (j + 1)) (range m) := fun a _ b _ h ↦ by
    have := Finsupp.single_injective c h
    omega
  calc weightedCoeffNorm r (∑ j ∈ range m,
        monomial (Finsupp.single c (j + 1)) (Q.coeff (Finsupp.single c (j + 1))))
      ≤ ∑ j ∈ range m, weightedCoeffNorm r
          (monomial (Finsupp.single c (j + 1)) (Q.coeff (Finsupp.single c (j + 1)))) :=
        weightedCoeffNorm_sum_le hr _ _
    _ = ∑ α ∈ (range m).image (fun j : ℕ ↦ Finsupp.single c (j + 1)),
          ‖Q.coeff α‖ * r ^ α.degree := by
        rw [sum_image hinj]
        simp only [weightedCoeffNorm_monomial]
    _ ≤ ∑ α ∈ Q.support ∪ (range m).image (fun j : ℕ ↦ Finsupp.single c (j + 1)),
          ‖Q.coeff α‖ * r ^ α.degree :=
        sum_le_sum_of_subset_of_nonneg subset_union_right fun _ _ _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
    _ = weightedCoeffNorm r Q := (weightedCoeffNorm_eq_sum_of_subset subset_union_left).symm

/-- **The jet of `e^w - 1` in one variable**: if `w` is holomorphic on `|t| < R`, continuous on
its closure, `w(0) = 0` and `|w| ≤ M ≤ 1` on `|t| = R`, then for `0 ≤ r`, `2r ≤ R` the jet
`∑_{j<m} (e^w - 1)^{(j+1)}(0)/(j+1)! t_c^{j+1}` has weighted coefficient norm at most `2M`: it is
the part of degree at most `m` of the exponential polynomial of the jet of `w`
(`MvPolynomial.coeff_single_sum_expPoly_cauchyJet_eq`), whose norm is at most `2M`
(`MvPolynomial.weightedCoeffNorm_sum_expPoly_cauchyJet_le`). -/
theorem weightedCoeffNorm_sum_jet_exp_sub_one_le (c : σ) {w : ℂ → ℂ} {R M r : ℝ} (hR : 0 < R)
    (hw : DiffContOnCl ℂ w (Metric.ball 0 R)) (hw0 : w 0 = 0)
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖w z‖ ≤ M) (hM1 : M ≤ 1) (hr : 0 ≤ r)
    (hrR : 2 * r ≤ R) (m : ℕ) :
    weightedCoeffNorm r (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
      (iteratedDeriv (j + 1) (fun t ↦ Complex.exp (w t) - 1) 0 / ((j + 1).factorial : ℂ))) ≤
      2 * M := by
  have han : AnalyticAt ℂ w 0 := hw.differentiableOn.analyticAt (Metric.ball_mem_nhds 0 hR)
  have hK : (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
      (iteratedDeriv (j + 1) (fun t ↦ Complex.exp (w t) - 1) 0 / ((j + 1).factorial : ℂ))) =
      ∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
        ((∑ n ∈ range m, C (((n + 1).factorial : ℂ)⁻¹) *
          (∑ i ∈ range m, monomial (Finsupp.single c (i + 1))
            (iteratedDeriv (i + 1) w 0 / ((i + 1).factorial : ℂ))) ^ (n + 1)).coeff
          (Finsupp.single c (j + 1))) :=
    sum_congr rfl fun j hj ↦ congrArg (monomial (Finsupp.single c (j + 1)))
      (coeff_single_sum_expPoly_cauchyJet_eq c han hw0 (mem_range.1 hj) (mem_range.1 hj)).symm
  rw [hK]
  exact (weightedCoeffNorm_sum_monomial_coeff_le hr c _ m).trans
    (weightedCoeffNorm_sum_expPoly_cauchyJet_le c hR hw hM hM1 hr hrR m m)

end MvPolynomial
