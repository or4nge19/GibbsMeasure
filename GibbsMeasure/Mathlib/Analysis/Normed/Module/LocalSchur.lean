/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The Schur test for local operators between fields

Let `T : (J → E) →L[𝕜] (I → F)` be a continuous linear map between spaces of fields (supremum
norms) that is **local**: the component `T x i` depends only on the values of `x` on a finite set
`N i`. If every `N i` has at most `m_r ≥ 0` elements and every `j` lies in at most `m_c` of them,
then `T` is bounded in the `ℓ²` norms:

  `∑_i ‖T x i‖² ≤ m_r m_c ‖T‖² ∑_j ‖x j‖²` (`sum_norm_sq_apply_le_of_local`).

Here `‖T‖` is the operator norm for the supremum norms. On a lattice, with `N i` the sites within
a fixed range of `i`, the counts are independent of the volume, so a volume-uniform supremum bound
of a local operator is a volume-uniform `ℓ²` bound. The proof: `T x i = ∑_{j ∈ N i} T (δ_j x_j) i`,
each term is at most `‖T‖ ‖x_j‖`, Cauchy–Schwarz in `j ∈ N i`, and the exchange of the sums.

Intended home: `Mathlib/Analysis/Normed/Module/`.
-/

@[expose] public section

open Finset

variable {𝕜 I J E F : Type*} [NontriviallyNormedField 𝕜] [Fintype I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

omit [Fintype I] [Fintype J] in
/-- A local operator is the sum of its actions on the single values in the range. -/
theorem apply_eq_sum_apply_single_of_local (T : (J → E) →L[𝕜] (I → F)) (N : I → Finset J)
    (hloc : ∀ x i, (∀ j ∈ N i, x j = 0) → T x i = 0) (x : J → E) (i : I) :
    T x i = ∑ j ∈ N i, T (Pi.single j (x j)) i := by
  have h : T (x - ∑ j ∈ N i, Pi.single j (x j)) i = 0 := by
    refine hloc _ i fun j hj ↦ ?_
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem j hj
      (fun k _ hkj ↦ Pi.single_eq_of_ne hkj.symm _), Pi.single_eq_same, sub_self]
  rw [map_sub, Pi.sub_apply, sub_eq_zero, map_sum, Finset.sum_apply] at h
  exact h

/-- **The Schur test for local operators**: see the module documentation. -/
theorem sum_norm_sq_apply_le_of_local (T : (J → E) →L[𝕜] (I → F)) (N : I → Finset J)
    (hloc : ∀ x i, (∀ j ∈ N i, x j = 0) → T x i = 0) {mr mc : ℝ} (hmr : 0 ≤ mr)
    (hrow : ∀ i, ((N i).card : ℝ) ≤ mr) (hcol : ∀ j, ((univ.filter fun i ↦ j ∈ N i).card : ℝ) ≤ mc)
    (x : J → E) :
    ∑ i, ‖T x i‖ ^ 2 ≤ mr * mc * ‖T‖ ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  have hpt : ∀ i, ‖T x i‖ ≤ ‖T‖ * ∑ j ∈ N i, ‖x j‖ := fun i ↦ by
    rw [apply_eq_sum_apply_single_of_local T N hloc x i, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    calc ‖T (Pi.single j (x j)) i‖ ≤ ‖T (Pi.single j (x j))‖ := norm_le_pi_norm _ i
      _ ≤ ‖T‖ * ‖(Pi.single j (x j) : J → E)‖ := T.le_opNorm _
      _ = ‖T‖ * ‖x j‖ := by rw [Pi.norm_single]
  have hsq : ∀ i, ‖T x i‖ ^ 2 ≤ ‖T‖ ^ 2 * (mr * ∑ j ∈ N i, ‖x j‖ ^ 2) := fun i ↦ by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt i) 2
    have h2 := sq_sum_le_card_mul_sum_sq (s := N i) (f := fun j ↦ ‖x j‖)
    have h3 : ((N i).card : ℝ) * ∑ j ∈ N i, ‖x j‖ ^ 2 ≤ mr * ∑ j ∈ N i, ‖x j‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hrow i)
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    calc ‖T x i‖ ^ 2 ≤ (‖T‖ * ∑ j ∈ N i, ‖x j‖) ^ 2 := h1
      _ = ‖T‖ ^ 2 * (∑ j ∈ N i, ‖x j‖) ^ 2 := by ring
      _ ≤ ‖T‖ ^ 2 * (mr * ∑ j ∈ N i, ‖x j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg _)
  have hswap : ∑ i, ∑ j ∈ N i, ‖x j‖ ^ 2 =
      ∑ j, ((univ.filter fun i ↦ j ∈ N i).card : ℝ) * ‖x j‖ ^ 2 := by
    calc ∑ i, ∑ j ∈ N i, ‖x j‖ ^ 2 = ∑ i, ∑ j, if j ∈ N i then ‖x j‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ j, ∑ i, if j ∈ N i then ‖x j‖ ^ 2 else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ∑ i, ‖T x i‖ ^ 2 ≤ ∑ i, ‖T‖ ^ 2 * (mr * ∑ j ∈ N i, ‖x j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hsq i
    _ = ‖T‖ ^ 2 * mr * ∑ i, ∑ j ∈ N i, ‖x j‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ‖T‖ ^ 2 * mr * ∑ j, ((univ.filter fun i ↦ j ∈ N i).card : ℝ) * ‖x j‖ ^ 2 := by
        rw [hswap]
    _ ≤ ‖T‖ ^ 2 * mr * ∑ j, (mc : ℝ) * ‖x j‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hmr)
    _ = mr * mc * ‖T‖ ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring
