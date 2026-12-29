/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorMul
public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJetExpComp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Taylor polynomial of `e^G - 1`: the jet of the exponential

For `G : (ι → ℂ) → ℂ`, `ι` finite, analytic near `0` with `G 0 = 0`, let `T_{≤ m} G` be its
Taylor polynomial of order `m` at `0` (`GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor`) and
`E_{m'} (P) = ∑_{q < m'} P^{q+1}/(q+1)!` the exponential polynomial of `e^P - 1`.

* `MvPolynomial.coeff_single_aeval_C_mul_X`: **a polynomial on a line through `0`**: the
  coefficient of `X^k` in the image of `Q` under `t_i ↦ z_i X` is the value at `z` of the
  homogeneous component of degree `k` of `Q`.
* `MvPolynomial.coeff_single_sum_expPoly_eq_of_coeff`: if `P` has no constant term in `t_c` and
  `[t_c^{i+1}] P = w^{(i+1)}(0)/(i+1)!` for `i < m`, `w` analytic at `0` with `w 0 = 0`, then
  `[t_c^j] E_{m'} (P) = (e^w - 1)^{(j)}(0)/j!` for `j ≤ min m m'`.
* `homogeneousComponent_sum_taylor`: the homogeneous component of degree `j` of `T_{≤ m} G` is the
  Taylor summand of degree `j` for `j ≤ m` and `0` otherwise.
* `sum_C_mul_prod_X_iteratedFDeriv_exp_sub_one`: for `k ≤ min m m'` the Taylor summand of degree
  `k` of `e^G - 1` is the homogeneous component of degree `k` of `E_{m'} (T_{≤ m} G)`; on every
  complex line through `0` this is the one-variable statement.
* `coeff_sum_taylor_exp_sub_one_eq_coeff_expPoly`: the coefficients of total degree at most
  `min m m'` of `T_{≤ m} (e^G - 1)` and of `E_{m'} (T_{≤ m} G)` agree.
* `mk_sum_taylor_exp_sub_one`: **the jet of `e^G - 1` is the exponential of the jet**: in
  `ℂ[t_i : i ∈ ι] ⧸ (t_i^{k+1} : i ∈ ι)` the classes of `T_{≤ m} (e^G - 1)` and of
  `E_{m'} (T_{≤ m} G)` agree for `m, m' ≥ k |ι|`.
-/

@[expose] public section

open Finset MvPolynomial

namespace MvPolynomial

variable {ι : Type*}

/-- **A polynomial on a line through `0`**: for `z : ι → R`, the coefficient of `X^k` in the image
of `Q` under `t_i ↦ z_i X` (the restriction `λ ↦ Q (λ z)`) is the value at `z` of the homogeneous
component of degree `k` of `Q`. -/
theorem coeff_single_aeval_C_mul_X {R : Type*} [CommSemiring R] (z : ι → R)
    (Q : MvPolynomial ι R) (k : ℕ) :
    (aeval (fun i => C (z i) * X ()) Q : MvPolynomial Unit R).coeff (Finsupp.single () k) =
      eval z (homogeneousComponent k Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial β a =>
    have hmon : (aeval (fun i => C (z i) * X ()) (monomial β a) : MvPolynomial Unit R) =
        monomial (Finsupp.single () β.degree) (a * β.prod fun i e => z i ^ e) := by
      rw [aeval_monomial, MvPolynomial.algebraMap_eq]
      simp only [Finsupp.prod, mul_pow, prod_mul_distrib, ← map_pow, ← map_prod,
        prod_pow_eq_pow_sum]
      rw [← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial]
      rfl
    rw [hmon, coeff_monomial, homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial a rfl))]
    simp only [(Finsupp.single_injective ()).eq_iff]
    by_cases h : k = β.degree
    · rw [ite_eq_left h.symm, ite_eq_left h, eval_monomial]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, map_zero]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

variable {σ : Type*}

/-- **The exponential polynomial of a jet, coefficient by coefficient**: let `w` be analytic at
`0` with `w 0 = 0`, and let `P` have `[t_c^0] P = 0` and `[t_c^{i+1}] P = w^{(i+1)}(0)/(i+1)!` for
`i < m`. Then for `j ≤ m` and `j ≤ m'` the coefficient at `t_c^j` of `∑_{n<m'} P^{n+1}/(n+1)!` is
the Taylor coefficient `(e^w - 1)^{(j)}(0)/j!`. The jet of
`MvPolynomial.coeff_single_sum_expPoly_cauchyJet_eq` is one such `P`. -/
theorem coeff_single_sum_expPoly_eq_of_coeff (c : σ) {w : ℂ → ℂ} (hw : AnalyticAt ℂ w 0)
    (hw0 : w 0 = 0) {P : MvPolynomial σ ℂ} {m m' j : ℕ}
    (hP0 : P.coeff (Finsupp.single c 0) = 0)
    (hPa : ∀ i < m, P.coeff (Finsupp.single c (i + 1)) =
      iteratedDeriv (i + 1) w 0 / ((i + 1).factorial : ℂ))
    (hjm : j ≤ m) (hjm' : j ≤ m') :
    (∑ n ∈ range m', C (((n + 1).factorial : ℂ)⁻¹) * P ^ (n + 1)).coeff (Finsupp.single c j) =
      iteratedDeriv j (fun t ↦ Complex.exp (w t) - 1) 0 / (j.factorial : ℂ) := by
  have hb0 : (fun j ↦ iteratedDeriv j (fun t ↦ Complex.exp (w t)) 0 / (j.factorial : ℂ)) 0 = 1 := by
    simp [hw0]
  have hF := coeff_single_sum_range_inv_factorial_mul_pow_eq
    (a := fun i ↦ iteratedDeriv i w 0 / (i.factorial : ℂ))
    (b := fun j ↦ iteratedDeriv j (fun t ↦ Complex.exp (w t)) 0 / (j.factorial : ℂ)) hP0 hPa hb0
    (fun k _ ↦ (mul_comm _ _).trans
      (Complex.add_one_mul_iteratedDeriv_succ_exp_comp_div_factorial hw k))
    (le_min hjm hjm')
  have hQ : (∑ n ∈ range m', C (((n + 1).factorial : ℂ)⁻¹) * P ^ (n + 1)) =
      (∑ n ∈ range (m' + 1), C ((n.factorial : ℂ)⁻¹) * P ^ n) - 1 := by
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

end MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **The homogeneous components of the Taylor polynomial**: the homogeneous component of degree
`j` of the Taylor polynomial of order `m` of `G` at `0` is its Taylor summand of degree `j` if
`j ≤ m`, and `0` otherwise. -/
theorem homogeneousComponent_sum_taylor [DecidableEq ι] (G : (ι → ℂ) → ℂ) (m j : ℕ) :
    homogeneousComponent j (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) =
      if j ∈ range (m + 1) then ∑ v : Fin j → ι, C (((j.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ j G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) else 0 := by
  have hn : ∀ n, homogeneousComponent j (∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
      iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) =
      if j = n then ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) else 0 :=
    fun n => homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_sum_C_mul_prod_X _))
  rw [map_sum]
  simp only [hn]
  exact sum_ite_eq _ _ _

/-- **The Taylor summands of `e^G - 1`**: if `G` is analytic on an open set `U ∋ 0` with
`G 0 = 0` and `k ≤ m`, `k ≤ m'`, the Taylor summand of degree `k` of `e^G - 1` at `0` is the
homogeneous component of degree `k` of `∑_{q<m'} (T_{≤ m} G)^{q+1}/(q+1)!`. -/
theorem sum_C_mul_prod_X_iteratedFDeriv_exp_sub_one [DecidableEq ι] {G : (ι → ℂ) → ℂ}
    {U : Set (ι → ℂ)} (hU : IsOpen U) (h0 : (0 : ι → ℂ) ∈ U) (hG : AnalyticOnNhd ℂ G U)
    (hG0 : G 0 = 0) {m m' k : ℕ} (hkm : k ≤ m) (hkm' : k ≤ m') :
    ∑ v : Fin k → ι, C (((k.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ k
        (fun z => Complex.exp (G z) - 1) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) =
      homogeneousComponent k (∑ q ∈ range m', C (((q + 1).factorial : ℂ)⁻¹) *
        (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) ^ (q + 1)) := by
  refine MvPolynomial.funext fun z => ?_
  have hE : AnalyticOnNhd ℂ (fun z => Complex.exp (G z) - 1) U :=
    hG.cexp.sub analyticOnNhd_const
  have hw : AnalyticAt ℂ (fun t : ℂ => G (t • z)) 0 :=
    (hG 0 h0).comp_of_eq (by fun_prop : AnalyticAt ℂ (fun t : ℂ => t • z) 0) (by simp)
  have hw0 : G ((0 : ℂ) • z) = 0 := by rw [zero_smul, hG0]
  have hcoeff : ∀ j, (aeval (fun i => C (z i) * X ())
      (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) :
          MvPolynomial Unit ℂ).coeff (Finsupp.single () j) =
      if j ∈ range (m + 1) then iteratedDeriv j (fun t : ℂ => G (t • z)) 0 / (j.factorial : ℂ)
        else 0 := by
    intro j
    rw [coeff_single_aeval_C_mul_X, homogeneousComponent_sum_taylor]
    split_ifs
    · rw [eval_sum_C_mul_prod_X_iteratedFDeriv, iteratedDeriv_comp_smul_eq hU h0 hG z,
        div_eq_inv_mul]
    · rw [map_zero]
  have hP0 : (aeval (fun i => C (z i) * X ())
      (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) :
          MvPolynomial Unit ℂ).coeff (Finsupp.single () 0) = 0 := by
    rw [hcoeff, ite_eq_left (mem_range.2 (by omega : 0 < m + 1))]
    simp [hG0]
  have hPa : ∀ i < m, (aeval (fun i => C (z i) * X ())
      (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) :
          MvPolynomial Unit ℂ).coeff (Finsupp.single () (i + 1)) =
      iteratedDeriv (i + 1) (fun t : ℂ => G (t • z)) 0 / ((i + 1).factorial : ℂ) :=
    fun i hi => by rw [hcoeff, ite_eq_left (mem_range.2 (by omega : i + 1 < m + 1))]
  rw [eval_sum_C_mul_prod_X_iteratedFDeriv,
    ← iteratedDeriv_comp_smul_eq (F := fun z => Complex.exp (G z) - 1) hU h0 hE z k,
    ← coeff_single_aeval_C_mul_X, map_sum]
  simp only [map_mul (aeval fun i => C (z i) * X ()), map_pow (aeval fun i => C (z i) * X ()),
    aeval_C, MvPolynomial.algebraMap_eq]
  rw [coeff_single_sum_expPoly_eq_of_coeff () hw hw0 hP0 hPa hkm hkm', div_eq_inv_mul]

/-- **The Taylor polynomial of `e^G - 1` through order `min m m'`**: if `G` is analytic on an open
set `U ∋ 0` with `G 0 = 0` and `|α| ≤ m`, `|α| ≤ m'`, the coefficient of `t^α` in the Taylor
polynomial of order `m` of `e^G - 1` at `0` is that in `∑_{q<m'} (T_{≤ m} G)^{q+1}/(q+1)!`. -/
theorem coeff_sum_taylor_exp_sub_one_eq_coeff_expPoly [DecidableEq ι] {G : (ι → ℂ) → ℂ}
    {U : Set (ι → ℂ)} (hU : IsOpen U) (h0 : (0 : ι → ℂ) ∈ U) (hG : AnalyticOnNhd ℂ G U)
    (hG0 : G 0 = 0) {m m' : ℕ} {α : ι →₀ ℕ} (hα : α.degree ≤ m) (hα' : α.degree ≤ m') :
    (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
        (fun z => Complex.exp (G z) - 1) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α =
      (∑ q ∈ range m', C (((q + 1).factorial : ℂ)⁻¹) *
        (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) ^ (q + 1)).coeff
        α := by
  rw [coeff_sum, sum_eq_single_of_mem _ (mem_range.2 (Nat.lt_succ_of_le hα)) fun n _ hn =>
      (isHomogeneous_sum_C_mul_prod_X _).coeff_eq_zero (Ne.symm hn),
    sum_C_mul_prod_X_iteratedFDeriv_exp_sub_one hU h0 hG hG0 hα hα',
    coeff_homogeneousComponent, ite_eq_left rfl]

/-- **The jet of `e^G - 1` is the exponential of the jet**: if `G` is analytic on an open set
`U ∋ 0` with `G 0 = 0` and `k |ι| ≤ m`, `k |ι| ≤ m'`, then in the jet ring
`ℂ[t_i : i ∈ ι] ⧸ (t_i^{k+1} : i ∈ ι)` the class of the Taylor polynomial of order `m` of
`e^G - 1` at `0` is that of `∑_{q<m'} (T_{≤ m} G)^{q+1}/(q+1)!`. -/
theorem mk_sum_taylor_exp_sub_one [DecidableEq ι] {G : (ι → ℂ) → ℂ} {U : Set (ι → ℂ)}
    (hU : IsOpen U) (h0 : (0 : ι → ℂ) ∈ U) (hG : AnalyticOnNhd ℂ G U) (hG0 : G 0 = 0)
    {k m m' : ℕ} (hm : k * Fintype.card ι ≤ m) (hm' : k * Fintype.card ι ≤ m') :
    Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
          (fun z => Complex.exp (G z) - 1) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
        (∑ q ∈ range m', C (((q + 1).factorial : ℂ)⁻¹) *
          (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
            iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) ^ (q + 1)) := by
  rw [Ideal.Quotient.eq]
  exact MvPolynomial.mem_ideal_span_X_pow_of_coeff_eq_zero (le_min hm hm') fun α hα => by
    rw [coeff_sub, coeff_sum_taylor_exp_sub_one_eq_coeff_expPoly hU h0 hG hG0
      (hα.trans (min_le_left _ _)) (hα.trans (min_le_right _ _)), sub_self]
