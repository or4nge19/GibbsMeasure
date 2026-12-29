/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The Taylor polynomial of a product: the jet homomorphism

For `F : (ι → ℂ) → ℂ`, `ι` finite, let `Tₙ F = ∑_{v : Fin n → ι} (n!)⁻¹ Dⁿ F (0) (e_{v 1}, …,
e_{v n}) t_{v 1} ⋯ t_{v n}` be the homogeneous Taylor summand of degree `n` at `0` and
`T_{≤ m} F = ∑_{n ≤ m} Tₙ F` the Taylor polynomial of order `m`
(`GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor`).

* `sum_C_mul_prod_X_iteratedFDeriv_mul`: **the Leibniz rule**: for `F`, `G` analytic on an open
  set containing `0`, `Tₖ (F G) = ∑_{j ≤ k} Tⱼ F · T_{k-j} G`; on every complex line through `0`
  this is the one-variable Leibniz rule.
* `coeff_sum_taylor_mul_eq_coeff_mul`: every coefficient of total degree at most `m` of
  `T_{≤ m} (F G)` is that of `T_{≤ m} F · T_{≤ m} G`.
* `MvPolynomial.mem_ideal_span_X_pow_of_coeff_eq_zero`: a polynomial whose coefficients of total
  degree at most `m` vanish lies in the ideal `(t_i^{k+1} : i ∈ ι)` when `k |ι| ≤ m`.
* `mk_sum_taylor_mul`: **the jet homomorphism**: in `ℂ[t_i : i ∈ ι] ⧸ (t_i^{k+1} : i ∈ ι)`, the
  jet of order `k` in every variable, the class of `T_{≤ m} (F G)` is the product of the classes
  of `T_{≤ m} F` and `T_{≤ m} G` for `m ≥ k |ι|`.
-/

@[expose] public section

open Finset MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **The Leibniz rule for the homogeneous Taylor summands**: if `F` and `G` are analytic on an
open set `U ∋ 0`, the summand of degree `k` of the Taylor polynomial of `F G` at `0` is
`∑_{j ≤ k}` (summand of degree `j` of `F`) · (summand of degree `k - j` of `G`). -/
theorem sum_C_mul_prod_X_iteratedFDeriv_mul [DecidableEq ι] {F G : (ι → ℂ) → ℂ}
    {U : Set (ι → ℂ)} (hU : IsOpen U) (h0 : (0 : ι → ℂ) ∈ U) (hF : AnalyticOnNhd ℂ F U)
    (hG : AnalyticOnNhd ℂ G U) (k : ℕ) :
    ∑ v : Fin k → ι, C (((k.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ k (F * G) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) =
      ∑ j ∈ range (k + 1),
        (∑ v : Fin j → ι, C (((j.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ j F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) *
        ∑ v : Fin (k - j) → ι, C ((((k - j).factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ (k - j) G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) := by
  refine MvPolynomial.funext fun z => ?_
  have hline : ∀ {H : (ι → ℂ) → ℂ}, AnalyticOnNhd ℂ H U →
      ContDiffAt ℂ k (fun t : ℂ => H (t • z)) 0 := fun hH =>
    ((hH 0 h0).comp_of_eq (by fun_prop : AnalyticAt ℂ (fun t : ℂ => t • z) 0)
      (by simp)).contDiffAt
  rw [eval_sum_C_mul_prod_X_iteratedFDeriv, map_sum,
    ← iteratedDeriv_comp_smul_eq (F := F * G) hU h0 (hF.mul hG) z k]
  simp only [map_mul (eval z), eval_sum_C_mul_prod_X_iteratedFDeriv,
    ← iteratedDeriv_comp_smul_eq hU h0 hF z, ← iteratedDeriv_comp_smul_eq hU h0 hG z]
  have hfg : (fun t : ℂ => (F * G) (t • z)) =
      (fun t : ℂ => F (t • z)) * fun t : ℂ => G (t • z) := rfl
  rw [hfg, iteratedDeriv_mul (hline hF) (hline hG), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hc : (k.factorial : ℂ) = (k.choose j : ℂ) * j.factorial * (k - j).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjk).symm
  have h1 : (k.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hjk).ne'
  have h2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have h3 : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [hc]
  field_simp

/-- **The Taylor polynomial of a product, through order `m`**: if `F` and `G` are analytic on an
open set `U ∋ 0` and `|α| ≤ m`, the coefficient of `t^α` in the Taylor polynomial of order `m`
of `F G` at `0` is that in the product of the Taylor polynomials of order `m` of `F` and `G`. -/
theorem coeff_sum_taylor_mul_eq_coeff_mul [DecidableEq ι] {F G : (ι → ℂ) → ℂ}
    {U : Set (ι → ℂ)} (hU : IsOpen U) (h0 : (0 : ι → ℂ) ∈ U) (hF : AnalyticOnNhd ℂ F U)
    (hG : AnalyticOnNhd ℂ G U) {m : ℕ} {α : ι →₀ ℕ} (hα : α.degree ≤ m) :
    (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n (F * G) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α =
      ((∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) *
      ∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α := by
  have key : ∀ c : ℕ → ℕ → ℂ, (∀ i j, i + j ≠ α.degree → c i j = 0) →
      ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), c i j =
        ∑ j ∈ range (α.degree + 1), c j (α.degree - j) := by
    intro c hc
    have hsub : range (α.degree + 1) ⊆ range (m + 1) := range_subset_range.2 (by omega)
    have hz : ∀ i ∈ range (m + 1), i ∉ range (α.degree + 1) →
        ∑ j ∈ range (m + 1), c i j = 0 := by
      intro i _ hi
      rw [mem_range] at hi
      exact sum_eq_zero fun j _ => hc i j (by omega)
    rw [← sum_subset hsub hz]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ α.degree := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [sum_eq_single_of_mem (α.degree - i) (mem_range.2 (by omega))
      fun j _ hj => hc i j (by omega)]
  rw [coeff_sum, sum_eq_single_of_mem _ (mem_range.2 (Nat.lt_succ_of_le hα)) fun n _ hn =>
      (isHomogeneous_sum_C_mul_prod_X _).coeff_eq_zero (Ne.symm hn),
    sum_C_mul_prod_X_iteratedFDeriv_mul hU h0 hF hG, coeff_sum, sum_mul_sum]
  simp only [coeff_sum]
  exact (key (fun i j => ((∑ v : Fin i → ι, C (((i.factorial : ℂ))⁻¹ *
      iteratedFDeriv ℂ i F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) *
    ∑ v : Fin j → ι, C (((j.factorial : ℂ))⁻¹ *
      iteratedFDeriv ℂ j G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α)
    fun i j h => ((isHomogeneous_sum_C_mul_prod_X _).mul
      (isHomogeneous_sum_C_mul_prod_X _)).coeff_eq_zero (Ne.symm h)).symm

namespace MvPolynomial

/-- **Truncation in every variable**: if every coefficient of `P` of total degree at most `m`
vanishes and `k |ι| ≤ m`, then `P` lies in the ideal generated by the `t_i^{k+1}`, `i ∈ ι`:
a monomial of total degree above `k |ι|` has an exponent above `k`. -/
theorem mem_ideal_span_X_pow_of_coeff_eq_zero {R : Type*} [CommSemiring R]
    {P : MvPolynomial ι R} {k m : ℕ} (hm : k * Fintype.card ι ≤ m)
    (hP : ∀ α : ι →₀ ℕ, α.degree ≤ m → P.coeff α = 0) :
    P ∈ Ideal.span (Set.range fun i => (X i : MvPolynomial ι R) ^ (k + 1)) := by
  have hset : (Set.range fun i => (X i : MvPolynomial ι R) ^ (k + 1)) =
      (fun s => monomial s (1 : R)) '' Set.range fun i => Finsupp.single i (k + 1) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact X_pow_eq_monomial
  rw [hset, mem_ideal_span_monomial_image]
  intro β hβ
  have hdeg : m < β.degree := by
    by_contra h
    exact (mem_support_iff.1 hβ) (hP β (not_lt.1 h))
  by_contra hno
  push Not at hno
  have hle : ∀ i, β i ≤ k := fun i => by
    by_contra hi
    exact hno _ ⟨i, rfl⟩ (Finsupp.single_le_iff.2 (by omega))
  have hsum : β.degree ≤ k * Fintype.card ι := by
    rw [Finsupp.degree_eq_sum]
    calc ∑ i, β i ≤ ∑ _i : ι, k := sum_le_sum fun i _ => hle i
      _ = k * Fintype.card ι := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  exact absurd (hsum.trans hm) (not_le.2 hdeg)

end MvPolynomial

/-- **The jet homomorphism**: if `F` and `G` are analytic on an open set `U ∋ 0` and
`k |ι| ≤ m`, then in the jet ring `ℂ[t_i : i ∈ ι] ⧸ (t_i^{k+1} : i ∈ ι)` the class of the
Taylor polynomial of order `m` of `F G` at `0` is the product of the classes of those of `F`
and `G`. -/
theorem mk_sum_taylor_mul [DecidableEq ι] {F G : (ι → ℂ) → ℂ} {U : Set (ι → ℂ)}
    (hU : IsOpen U) (h0 : (0 : ι → ℂ) ∈ U) (hF : AnalyticOnNhd ℂ F U)
    (hG : AnalyticOnNhd ℂ G U) {k m : ℕ} (hm : k * Fintype.card ι ≤ m) :
    Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (F * G) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
          (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
            iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) *
        Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
          (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
            iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) := by
  rw [← map_mul, Ideal.Quotient.eq]
  exact MvPolynomial.mem_ideal_span_X_pow_of_coeff_eq_zero hm fun α hα => by
    rw [coeff_sub, coeff_sum_taylor_mul_eq_coeff_mul hU h0 hF hG hα, sub_self]
