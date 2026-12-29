/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Lagrange's identity

For families `σ a : ι → 𝕜` over a finite type and an `RCLike` field `𝕜`, Lagrange's identity
`∑_{μ < ν} ‖σ_μ a_ν - σ_ν a_μ‖² = (∑_μ ‖σ_μ‖²) (∑_μ ‖a_μ‖²) - ‖∑_μ conj σ_μ a_μ‖²`
exhibits the defect of the Cauchy–Schwarz inequality `Finset.sum_mul_sq_le_sq_mul_sq` as a sum of
squares.

## Main statements

* `Finset.sum_sum_eq_two_nsmul_sum_lt`: in an additive commutative monoid, a symmetric double
  sum with zero diagonal is twice the sum over the pairs `μ < ν`;
* `Finset.sum_sum_norm_mul_sub_mul_sq`: the double-sum form
  `∑_{μ, ν} ‖σ_μ a_ν - σ_ν a_μ‖² = 2 ((∑ ‖σ_μ‖²) (∑ ‖a_μ‖²) - ‖∑ conj σ_μ a_μ‖²)`;
* `Finset.sum_lt_norm_mul_sub_mul_sq`: Lagrange's identity over the pairs `μ < ν`.
-/

@[expose] public section

namespace Finset

variable {ι : Type*} [Fintype ι]

/-- **A symmetric double sum with zero diagonal** is twice the sum over the pairs `μ < ν`. -/
theorem sum_sum_eq_two_nsmul_sum_lt {M : Type*} [AddCommMonoid M] [LinearOrder ι]
    (G : ι → ι → M) (hsymm : ∀ μ ν, G μ ν = G ν μ) (hdiag : ∀ μ, G μ μ = 0) :
    ∑ μ, ∑ ν, G μ ν = 2 • ∑ q : {q : ι × ι // q.1 < q.2}, G q.1.1 q.1.2 := by
  have h3 : ∑ q : {q : ι × ι // q.1 < q.2}, G q.1.1 q.1.2 =
      ∑ μ, ∑ ν, if μ < ν then G μ ν else 0 := by
    rw [← Finset.sum_subtype (univ.filter fun q : ι × ι ↦ q.1 < q.2) (by simp)
      (fun q ↦ G q.1 q.2), Finset.sum_filter, Fintype.sum_prod_type]
  have h4 : ∑ μ, ∑ ν, (if ν < μ then G μ ν else 0) =
      ∑ μ, ∑ ν, if μ < ν then G μ ν else 0 := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ by rw [hsymm]
  have h1 : ∑ μ, ∑ ν, G μ ν =
      ∑ μ, ∑ ν, ((if μ < ν then G μ ν else 0) + if ν < μ then G μ ν else 0) := by
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    rcases lt_trichotomy μ ν with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hdiag]
    · simp [h, h.not_gt]
  rw [h1]
  simp only [sum_add_distrib]
  rw [h4, h3, two_nsmul]

/-- **Lagrange's identity, double-sum form**:
`∑_{μ, ν} ‖σ_μ a_ν - σ_ν a_μ‖² = 2 ((∑ ‖σ_μ‖²) (∑ ‖a_μ‖²) - ‖∑ conj σ_μ a_μ‖²)`. -/
theorem sum_sum_norm_mul_sub_mul_sq {𝕜 : Type*} [RCLike 𝕜] (σ a : ι → 𝕜) :
    ∑ μ, ∑ ν, ‖σ μ * a ν - σ ν * a μ‖ ^ 2 =
      2 * ((∑ μ, ‖σ μ‖ ^ 2) * (∑ μ, ‖a μ‖ ^ 2) - ‖∑ μ, star (σ μ) * a μ‖ ^ 2) := by
  have e (μ ν : ι) : ‖σ μ * a ν - σ ν * a μ‖ ^ 2 =
      ‖σ μ‖ ^ 2 * ‖a ν‖ ^ 2 + ‖σ ν‖ ^ 2 * ‖a μ‖ ^ 2 -
        2 * RCLike.re (star (σ μ) * a μ * star (star (σ ν) * a ν)) := by
    simp only [RCLike.norm_sq_eq_def, star_mul', RCLike.star_def, map_sub, RCLike.mul_re,
      RCLike.mul_im, RCLike.conj_re, RCLike.conj_im]
    ring
  have hA : ∑ μ, ∑ ν, ‖σ ν‖ ^ 2 * ‖a μ‖ ^ 2 = (∑ μ, ‖σ μ‖ ^ 2) * ∑ μ, ‖a μ‖ ^ 2 := by
    rw [Finset.sum_comm, sum_mul_sum]
  have hA' : ∑ μ, ∑ ν, ‖σ μ‖ ^ 2 * ‖a ν‖ ^ 2 = (∑ μ, ‖σ μ‖ ^ 2) * ∑ μ, ‖a μ‖ ^ 2 := by
    rw [sum_mul_sum]
  have hS : ∑ μ, ∑ ν, star (σ μ) * a μ * star (star (σ ν) * a ν) =
      (∑ μ, star (σ μ) * a μ) * star (∑ μ, star (σ μ) * a μ) := by
    rw [star_sum, sum_mul_sum]
  have hR : ∑ μ, ∑ ν, RCLike.re (star (σ μ) * a μ * star (star (σ ν) * a ν)) =
      ‖∑ μ, star (σ μ) * a μ‖ ^ 2 := by
    calc ∑ μ, ∑ ν, RCLike.re (star (σ μ) * a μ * star (star (σ ν) * a ν))
        = RCLike.re (∑ μ, ∑ ν, star (σ μ) * a μ * star (star (σ ν) * a ν)) := by
          simp only [map_sum]
      _ = RCLike.re ((∑ μ, star (σ μ) * a μ) * star (∑ μ, star (σ μ) * a μ)) := by
          rw [hS]
      _ = ‖∑ μ, star (σ μ) * a μ‖ ^ 2 := by
          rw [RCLike.star_def, RCLike.mul_conj, RCLike.re_ofReal_pow]
  have hsum : ∑ μ, ∑ ν, ‖σ μ * a ν - σ ν * a μ‖ ^ 2 =
      (∑ μ, ∑ ν, ‖σ μ‖ ^ 2 * ‖a ν‖ ^ 2) + (∑ μ, ∑ ν, ‖σ ν‖ ^ 2 * ‖a μ‖ ^ 2) -
        2 * ∑ μ, ∑ ν, RCLike.re (star (σ μ) * a μ * star (star (σ ν) * a ν)) := by
    simp only [e, sum_sub_distrib, sum_add_distrib, mul_sum]
  rw [hsum, hA, hA', hR]
  ring

/-- **Lagrange's identity**:
`∑_{μ < ν} ‖σ_μ a_ν - σ_ν a_μ‖² = (∑ ‖σ_μ‖²) (∑ ‖a_μ‖²) - ‖∑ conj σ_μ a_μ‖²`. -/
theorem sum_lt_norm_mul_sub_mul_sq {𝕜 : Type*} [RCLike 𝕜] [LinearOrder ι] (σ a : ι → 𝕜) :
    ∑ q : {q : ι × ι // q.1 < q.2}, ‖σ q.1.1 * a q.1.2 - σ q.1.2 * a q.1.1‖ ^ 2 =
      (∑ μ, ‖σ μ‖ ^ 2) * (∑ μ, ‖a μ‖ ^ 2) - ‖∑ μ, star (σ μ) * a μ‖ ^ 2 := by
  have h := sum_sum_eq_two_nsmul_sum_lt (fun μ ν ↦ ‖σ μ * a ν - σ ν * a μ‖ ^ 2)
    (fun μ ν ↦ by rw [← norm_neg, neg_sub])
    (fun μ ↦ by simp)
  beta_reduce at h
  rw [sum_sum_norm_mul_sub_mul_sq, two_nsmul] at h
  linarith

end Finset
