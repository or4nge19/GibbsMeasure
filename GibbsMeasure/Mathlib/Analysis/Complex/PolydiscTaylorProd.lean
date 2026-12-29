/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorMul

/-!
# The Taylor polynomial of a sum, a difference, a constant and a finite product

For `F : (ι → ℂ) → ℂ`, `ι` finite, `T_m F` is the Taylor polynomial of order `m` at `0`
(`GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor`).

* `MvPolynomial.coeff_eq_coeff_of_mk_eq`: two polynomials with the same class in
  `R[t_i : i ∈ σ] ⧸ (t_i^k : i ∈ σ)` have the same coefficient at every `α` with `αᵢ < k` for all
  `i`.
* `sum_taylor_add`, `sum_taylor_sub`: `T_m (F ± G) = T_m F ± T_m G` for `F`, `G` analytic at `0`.
* `sum_taylor_const`: the Taylor polynomial of a constant `c` is `c`.
* `mk_sum_taylor_prod`: **the jet of a finite product**: for `k |ι| ≤ m` and functions `Fⱼ`
  analytic on an open set containing `0`, the class of `T_m (∏ⱼ Fⱼ)` in
  `ℂ[t_i : i ∈ ι] ⧸ (t_i^{k+1} : i ∈ ι)` is the product of the classes of the `T_m Fⱼ`.
-/

@[expose] public section

open Finset MvPolynomial

namespace MvPolynomial

/-- **The coefficients of a class of the jet ring**: if `P` and `Q` have the same class in
`R[t_i : i ∈ σ] ⧸ (t_i^k : i ∈ σ)`, then `P_α = Q_α` for every `α` with `αᵢ < k` for all `i`. -/
theorem coeff_eq_coeff_of_mk_eq {σ R : Type*} [CommRing R] {k : ℕ} {P Q : MvPolynomial σ R}
    (h : Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial σ R) ^ k)) P =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial σ R) ^ k)) Q)
    {α : σ →₀ ℕ} (hα : ∀ i, α i < k) : P.coeff α = Q.coeff α := by
  have hspan : (Set.range fun i => (X i : MvPolynomial σ R) ^ k) =
      (fun s => monomial s (1 : R)) '' Set.range fun i => Finsupp.single i k := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact X_pow_eq_monomial
  rw [Ideal.Quotient.eq, hspan, mem_ideal_span_monomial_image] at h
  by_contra hne
  obtain ⟨si, ⟨i, rfl⟩, hle⟩ := h α (mem_support_iff.2 (by rwa [coeff_sub, sub_ne_zero]))
  have h1 := Finsupp.single_le_iff.1 hle
  have h2 := hα i
  omega

end MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **The Taylor polynomial of a sum**: for `F`, `G` analytic at `0`,
`T_m (F + G) = T_m F + T_m G`. -/
theorem sum_taylor_add [DecidableEq ι] {F G : (ι → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0)
    (hG : AnalyticAt ℂ G 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n (F + G) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) =
      ∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) +
        ∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [iteratedFDeriv_add_apply hF.contDiffAt hG.contDiffAt, add_apply, mul_add, map_add, add_mul]

/-- **The Taylor polynomial of a difference**: for `F`, `G` analytic at `0`,
`T_m (F - G) = T_m F - T_m G`. -/
theorem sum_taylor_sub [DecidableEq ι] {F G : (ι → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0)
    (hG : AnalyticAt ℂ G 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n (F - G) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) =
      ∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) -
        ∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n G 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [iteratedFDeriv_sub_apply hF.contDiffAt hG.contDiffAt, sub_apply, mul_sub, map_sub, sub_mul]

/-- **The Taylor polynomial of a constant**: `T_m c = c`. -/
theorem sum_taylor_const [DecidableEq ι] (c : ℂ) (m : ℕ) :
    ∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n (fun _ : ι → ℂ => c) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l) =
      C c := by
  have h : ∀ n ∈ range m, ∑ v : Fin (n + 1) → ι, C ((((n + 1).factorial : ℂ))⁻¹ *
      iteratedFDeriv ℂ (n + 1) (fun _ : ι → ℂ => c) 0 (fun l => Pi.single (v l) 1)) *
        ∏ l, (X (v l) : MvPolynomial ι ℂ) = 0 := fun n _ => sum_eq_zero fun v _ => by
    rw [iteratedFDeriv_const_of_ne (n := n + 1) (by omega) c, Pi.zero_apply, zero_apply, mul_zero,
      map_zero, zero_mul]
  rw [sum_range_succ', sum_eq_zero h, zero_add]
  simp [iteratedFDeriv_zero_apply]

/-- **The jet of a finite product**: if every `Fⱼ`, `j ∈ s`, is analytic on an open set `U ∋ 0`
and `k |ι| ≤ m`, then in `ℂ[t_i : i ∈ ι] ⧸ (t_i^{k+1} : i ∈ ι)` the class of the Taylor
polynomial of order `m` of `∏_{j ∈ s} Fⱼ` at `0` is the product of the classes of those of the
`Fⱼ`. -/
theorem mk_sum_taylor_prod [DecidableEq ι] {κ : Type*} (s : Finset κ) {F : κ → (ι → ℂ) → ℂ}
    {U : Set (ι → ℂ)} (hU : IsOpen U) (h0 : (0 : ι → ℂ) ∈ U)
    (hF : ∀ j ∈ s, AnalyticOnNhd ℂ (F j) U) {k m : ℕ} (hm : k * Fintype.card ι ≤ m) :
    Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (∏ j ∈ s, F j) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) =
      ∏ j ∈ s, Ideal.Quotient.mk
          (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (F j) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, show (1 : (ι → ℂ) → ℂ) = fun _ => 1 from rfl,
      sum_taylor_const, map_one, map_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mk_sum_taylor_mul hU h0 (hF a (mem_insert_self a s))
      (Finset.analyticOnNhd_prod s fun j hj => hF j (mem_insert_of_mem hj)) hm,
      ih fun j hj => hF j (mem_insert_of_mem hj)]
