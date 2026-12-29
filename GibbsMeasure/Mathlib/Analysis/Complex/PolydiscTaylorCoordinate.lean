/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.Basic
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood
public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorExp

/-!
# The Taylor polynomial of a function of one coordinate

For `F : (ι → ℂ) → ℂ`, `ι` finite, `T_m F` is the Taylor polynomial of order `m` at `0`
(`GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor`). For a function of the single coordinate
`t_c` it is the one-variable Taylor polynomial in `t_c`:

* `sum_taylor_comp_apply`: for `f` holomorphic on a disc `|s| < R`, the Taylor polynomial of
  `t ↦ f (t_c)` is `∑_{n ≤ m} f^{(n)}(0)/n! t_c^n`.
* `mk_sum_taylor_comp_apply`: for `k ≤ m`, in `ℂ[t_i : i ∈ ι] ⧸ (t_i^{k+1} : i ∈ ι)` the class
  of that polynomial is the class of `∑_{n ≤ k} f^{(n)}(0)/n! t_c^n`.
* `mk_sum_taylor_exp_comp_apply_sub_one`: for `w` holomorphic on `|s| < R` with `w(0) = 0` and
  `k |ι| ≤ m, m'`, the class of the Taylor polynomial of `t ↦ e^{w(t_c)} - 1` is the class of
  the exponential polynomial `∑_{q<m'} P^{q+1}/(q+1)!` of the one-variable jet
  `P = ∑_{j<m} w^{(j+1)}(0)/(j+1)! t_c^{j+1}`.
-/

@[expose] public section

open Finset MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **The Taylor polynomial of a function of one coordinate**: if `f` is holomorphic on the disc
`|s| < R`, `0 < R`, the Taylor polynomial of order `m` at `0` of `t ↦ f (t_c)` is
`∑_{n ≤ m} f^{(n)}(0)/n! t_c^n`. -/
theorem sum_taylor_comp_apply [DecidableEq ι] (c : ι) {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (m : ℕ) :
    ∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n (fun t : ι → ℂ => f (t c)) 0 (fun l => Pi.single (v l) 1)) *
          ∏ l, X (v l) =
      ∑ n ∈ range (m + 1), monomial (Finsupp.single c n)
        (iteratedDeriv n f 0 / (n.factorial : ℂ)) := by
  have hf' : ContDiffOn ℂ ⊤ f (Metric.ball 0 R) :=
    hf.contDiffOn_of_finiteDimensional Metric.isOpen_ball
  have h0 : (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c) 0 ∈
      Metric.ball (0 : ℂ) R := by
    rw [map_zero]
    exact Metric.mem_ball_self hR
  have hD : ∀ n : ℕ, iteratedFDeriv ℂ n (fun t : ι → ℂ => f (t c)) 0 =
      (iteratedFDeriv ℂ n f 0).compContinuousLinearMap
        fun _ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c := fun n =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) c).iteratedFDeriv_comp_right_of_isOpen
      Metric.isOpen_ball hf' h0 le_top
  refine sum_congr rfl fun n _ => ?_
  have hzero : ∀ v : Fin n → ι, v ≠ (fun _ => c) →
      C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n (fun t : ι → ℂ => f (t c)) 0
        (fun l => Pi.single (v l) 1)) * ∏ l, (X (v l) : MvPolynomial ι ℂ) = 0 := by
    intro v hv
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hv
    have hl' : c ≠ v l := fun h => hl h.symm
    rw [hD, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [ContinuousLinearMap.proj_apply]
    rw [(iteratedFDeriv ℂ n f 0).map_coord_zero l (Pi.single_eq_of_ne hl' 1), mul_zero,
      map_zero, zero_mul]
  rw [sum_eq_single (fun _ => c) (fun v _ hv => hzero v hv) (fun h => absurd (mem_univ _) h),
    hD, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same]
  rw [← iteratedDeriv_eq_iteratedFDeriv, Fin.prod_const, C_mul_X_pow_eq_monomial, div_eq_inv_mul]

/-- **The class of the Taylor polynomial of a function of one coordinate**: if `f` is holomorphic
on `|s| < R`, `0 < R`, and `k ≤ m`, then in `ℂ[t_i : i ∈ ι] ⧸ (t_i^{k+1} : i ∈ ι)` the class of
the Taylor polynomial of order `m` at `0` of `t ↦ f (t_c)` is the class of
`∑_{n ≤ k} f^{(n)}(0)/n! t_c^n`. -/
theorem mk_sum_taylor_comp_apply [DecidableEq ι] (c : ι) {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {k m : ℕ} (hkm : k ≤ m) :
    Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (fun t : ι → ℂ => f (t c)) 0 (fun l => Pi.single (v l) 1)) *
            ∏ l, X (v l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
        (∑ n ∈ range (k + 1), monomial (Finsupp.single c n)
          (iteratedDeriv n f 0 / (n.factorial : ℂ))) := by
  have hmem : ∑ n ∈ Ico (k + 1) (m + 1), monomial (Finsupp.single c n)
      (iteratedDeriv n f 0 / (n.factorial : ℂ)) ∈
        Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)) := by
    refine Ideal.sum_mem _ fun n hn => ?_
    have hn' : k + 1 ≤ n := (mem_Ico.1 hn).1
    have h : monomial (Finsupp.single c n) (iteratedDeriv n f 0 / (n.factorial : ℂ)) =
        X c ^ (k + 1) * monomial (Finsupp.single c (n - (k + 1)))
          (iteratedDeriv n f 0 / (n.factorial : ℂ)) := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, ← Finsupp.single_add,
        Nat.add_sub_of_le hn']
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨c, rfl⟩)
  rw [sum_taylor_comp_apply c hR hf m, ← sum_range_add_sum_Ico _ (by omega : k + 1 ≤ m + 1),
    map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hmem, add_zero]

/-- **The jet of `e^{w(t_c)} - 1` is the exponential of the one-variable jet**: if `w` is
holomorphic on `|s| < R`, `0 < R`, with `w(0) = 0`, and `k |ι| ≤ m`, `k |ι| ≤ m'`, then in
`ℂ[t_i : i ∈ ι] ⧸ (t_i^{k+1} : i ∈ ι)` the class of the Taylor polynomial of order `m` at `0` of
`t ↦ e^{w(t_c)} - 1` is the class of `∑_{q<m'} P^{q+1}/(q+1)!`, with
`P = ∑_{j<m} w^{(j+1)}(0)/(j+1)! t_c^{j+1}` the one-variable jet of `w`. -/
theorem mk_sum_taylor_exp_comp_apply_sub_one [DecidableEq ι] (c : ι) {w : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hw : DifferentiableOn ℂ w (Metric.ball 0 R)) (hw0 : w 0 = 0) {k m m' : ℕ}
    (hm : k * Fintype.card ι ≤ m) (hm' : k * Fintype.card ι ≤ m') :
    Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (fun t : ι → ℂ => Complex.exp (w (t c)) - 1) 0
            (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i => (X i : MvPolynomial ι ℂ) ^ (k + 1)))
        (∑ q ∈ range m', C (((q + 1).factorial : ℂ)⁻¹) *
          (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
            (iteratedDeriv (j + 1) w 0 / ((j + 1).factorial : ℂ))) ^ (q + 1)) := by
  have hU : IsOpen ((fun t : ι → ℂ => t c) ⁻¹' Metric.ball (0 : ℂ) R) :=
    Metric.isOpen_ball.preimage (continuous_apply c)
  have h0 : (0 : ι → ℂ) ∈ (fun t : ι → ℂ => t c) ⁻¹' Metric.ball (0 : ℂ) R := by
    simp [hR]
  have hd : DifferentiableOn ℂ (fun t : ι → ℂ => w (t c))
      ((fun t : ι → ℂ => t c) ⁻¹' Metric.ball (0 : ℂ) R) :=
    DifferentiableOn.comp (f := fun t : ι → ℂ => t c) hw (differentiable_apply c).differentiableOn
      fun _ ht => ht
  have hW : AnalyticOnNhd ℂ (fun t : ι → ℂ => w (t c))
      ((fun t : ι → ℂ => t c) ⁻¹' Metric.ball (0 : ℂ) R) :=
    hd.analyticOnNhd_of_finiteDimensional hU
  rw [mk_sum_taylor_exp_sub_one hU h0 hW hw0 hm hm', sum_taylor_comp_apply c hR hw m,
    sum_range_succ' (fun n => monomial (Finsupp.single c n)
      (iteratedDeriv n w 0 / (n.factorial : ℂ))), iteratedDeriv_zero, hw0, zero_div, map_zero,
    add_zero]
