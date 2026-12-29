/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormInteraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormAdd

/-!
# The tree norms of a quadratic element

For a basis `b` of `N` indexed by a finite linearly ordered type and a matrix `A : J → J → R`, the
quadratic element `∑_{j, j'} A j j' ι (b j) ι (b j')` has its monomials on the pairs `{j, j'}`,
`j ≠ j'`: `ι (b j) ι (b j') = ± b_{{j, j'}}` and `ι (b j) ι (b j) = 0`
(`norm_repr_smul_ι_mul_ι`). For `h ≥ 0` and a weight `W ≥ 0` on the sets of generators:

* `treeSumNorm_sum_smul_ι_mul_ι_le`: the tree sum norm is at most
  `2 h² ∑_{j, j'} ‖A j j'‖ W {j, j'}` (the degree factor `|s| = 2`);
* `treeRootNorm_sum_smul_ι_mul_ι_le`: the rooted tree norm is at most `h² ρ` when, for every
  generator `u`, the entries on the pairs containing `u` have
  `∑_{j, j'; u ∈ {j, j'}} ‖A j j'‖ W {j, j'} ≤ ρ`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

variable {R N J : Type*} [SeminormedCommRing R] [AddCommGroup N] [Module R N] [LinearOrder J]

/-- **The coefficients of `r ι (b j) ι (b j')`**: the norm of its coefficient at `s` is `‖r‖` when
`j ≠ j'` and `s = {j, j'}`, and `0` otherwise (`basis_mul_of_disjoint`, `ι_sq_zero`). -/
theorem norm_repr_smul_ι_mul_ι (b : Basis J R N) (r : R) (j j' : J) (s : Finset J) :
    ‖b.ExteriorAlgebra.repr (r • (ι R (b j) * ι R (b j'))) s‖ =
      if j ≠ j' ∧ s = {j, j'} then ‖r‖ else 0 := by
  by_cases hjj : j = j'
  · subst hjj
    rw [ι_sq_zero, smul_zero, map_zero, Finsupp.zero_apply, norm_zero,
      ite_eq_right fun h ↦ h.1 rfl]
  · have hd : Disjoint ({j} : Finset J) {j'} := Finset.disjoint_singleton.2 hjj
    have hmul := basis_mul_of_disjoint b
      (Set.powersetCard.ofCard (rfl : ({j} : Finset J).card = ({j} : Finset J).card))
      (Set.powersetCard.ofCard (rfl : ({j'} : Finset J).card = ({j'} : Finset J).card)) hd
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, b.ExteriorAlgebra {j} * b.ExteriorAlgebra {j'} =
        σ • b.ExteriorAlgebra (({j} : Finset J).disjUnion {j'} hd) := ⟨_, hmul⟩
    rw [Finset.disjUnion_eq_union, ← Finset.insert_eq] at hσ
    have hcoef : ‖b.ExteriorAlgebra.repr (r • b.ExteriorAlgebra {j, j'}) s‖ =
        if j ≠ j' ∧ s = {j, j'} then ‖r‖ else 0 := by
      rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      by_cases hs : s = {j, j'}
      · rw [ite_eq_left hs.symm, ite_eq_left ⟨hjj, hs⟩, smul_eq_mul, mul_one]
      · rw [ite_eq_right fun h ↦ hs h.symm, ite_eq_right fun h ↦ hs h.2, smul_zero, norm_zero]
    rw [ι_eq_basis_singleton, ι_eq_basis_singleton, hσ]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [one_smul, hcoef]
    · rw [Units.neg_smul, one_smul, smul_neg, map_neg, Finsupp.neg_apply, norm_neg, hcoef]

variable [Fintype J]

/-- **The tree sum norm of a quadratic element**: for `h ≥ 0` and `W ≥ 0`,
`treeSumNorm b h W (∑_{j, j'} A j j' ι (b j) ι (b j')) ≤ 2 h² ∑_{j, j'} ‖A j j'‖ W {j, j'}`. -/
theorem treeSumNorm_sum_smul_ι_mul_ι_le (b : Basis J R N) {h : ℝ} (hh : 0 ≤ h)
    {W : Finset J → ℝ} (hW : 0 ≤ W) (A : J → J → R) :
    treeSumNorm b h W (∑ j, ∑ j', A j j' • (ι R (b j) * ι R (b j'))) ≤
      2 * h ^ 2 * ∑ j, ∑ j', ‖A j j'‖ * W {j, j'} := by
  have h0 : treeSumNorm b h W 0 ≤ 0 := by simp [treeSumNorm, setWeightedCoeffNorm]
  have hterm : ∀ j j', treeSumNorm b h W (A j j' • (ι R (b j) * ι R (b j'))) ≤
      2 * h ^ 2 * (‖A j j'‖ * W {j, j'}) := by
    intro j j'
    by_cases hjj : j = j'
    · subst hjj
      have hz : treeSumNorm b h W (A j j • (ι R (b j) * ι R (b j))) = 0 := by
        simp [treeSumNorm, setWeightedCoeffNorm]
      rw [hz]
      exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (hW _))
    · rw [treeSumNorm, setWeightedCoeffNorm, Fintype.sum_eq_single {j, j'} fun s hs ↦ by
        rw [norm_repr_smul_ι_mul_ι, ite_eq_right fun h ↦ hs h.2, zero_mul]]
      rw [norm_repr_smul_ι_mul_ι, ite_eq_left ⟨hjj, rfl⟩, Finset.card_pair_eq_two_iff.2 hjj]
      apply le_of_eq
      push_cast
      ring
  calc treeSumNorm b h W (∑ j, ∑ j', A j j' • (ι R (b j) * ι R (b j')))
      ≤ ∑ j, treeSumNorm b h W (∑ j', A j j' • (ι R (b j) * ι R (b j'))) :=
        le_sum_of_subadditive _ h0 (treeSumNorm_add_le b hh hW) _ _
    _ ≤ ∑ j, ∑ j', treeSumNorm b h W (A j j' • (ι R (b j) * ι R (b j'))) :=
        sum_le_sum fun j _ ↦ le_sum_of_subadditive _ h0 (treeSumNorm_add_le b hh hW) _ _
    _ ≤ ∑ j, ∑ j', 2 * h ^ 2 * (‖A j j'‖ * W {j, j'}) :=
        sum_le_sum fun j _ ↦ sum_le_sum fun j' _ ↦ hterm j j'
    _ = _ := by simp only [mul_sum]

/-- **The rooted sums of `r ι (b j) ι (b j')`**: at degree `p` and root `u`,
`∑_{|s| = p, u ∈ s} ‖(r ι (b j) ι (b j'))_s‖ W(s) ≤ ‖r‖ W {j, j'}` if `p = 2` and `u ∈ {j, j'}`,
and `≤ 0` otherwise (`W ≥ 0`). -/
theorem rootSum_smul_ι_mul_ι_le (b : Basis J R N) {W : Finset J → ℝ} (hW : 0 ≤ W) (r : R)
    (j j' : J) (p : ℕ) (u : J) :
    ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ u ∈ s),
        ‖b.ExteriorAlgebra.repr (r • (ι R (b j) * ι R (b j'))) s‖ * W s ≤
      if p = 2 ∧ (u = j ∨ u = j') then ‖r‖ * W {j, j'} else 0 := by
  have hR : 0 ≤ if p = 2 ∧ (u = j ∨ u = j') then ‖r‖ * W {j, j'} else 0 := by
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (hW _)
    · exact le_rfl
  by_cases hjj : j = j'
  · rw [sum_eq_zero fun s _ ↦ by
      rw [norm_repr_smul_ι_mul_ι, ite_eq_right fun h ↦ h.1 hjj, zero_mul]]
    exact hR
  · by_cases ht : ({j, j'} : Finset J) ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ u ∈ s)
    · rw [sum_eq_single_of_mem _ ht fun s _ hs ↦ by
        rw [norm_repr_smul_ι_mul_ι, ite_eq_right fun h ↦ hs h.2, zero_mul]]
      rw [norm_repr_smul_ι_mul_ι, ite_eq_left ⟨hjj, rfl⟩]
      obtain ⟨hp, hu⟩ := (mem_filter.1 ht).2
      rw [Finset.card_pair_eq_two_iff.2 hjj] at hp
      rw [ite_eq_left ⟨hp.symm, by simpa using hu⟩]
    · rw [sum_eq_zero fun s hs ↦ by
        rw [norm_repr_smul_ι_mul_ι,
          ite_eq_right fun (h : j ≠ j' ∧ s = {j, j'}) ↦ ht (h.2 ▸ hs), zero_mul]]
      exact hR

/-- **The rooted tree norm of a quadratic element**: for `h ≥ 0`, `W ≥ 0`, `ρ ≥ 0`, if for every
generator `u` the entries on the pairs containing `u` satisfy
`∑_{j, j'; u ∈ {j, j'}} ‖A j j'‖ W {j, j'} ≤ ρ`, then
`treeRootNorm b h W (∑_{j, j'} A j j' ι (b j) ι (b j')) ≤ h² ρ` (only the degree `2` occurs). -/
theorem treeRootNorm_sum_smul_ι_mul_ι_le (b : Basis J R N) {h : ℝ} (hh : 0 ≤ h)
    {W : Finset J → ℝ} (hW : 0 ≤ W) (A : J → J → R) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ u, ∑ j, ∑ j', (if u = j ∨ u = j' then ‖A j j'‖ * W {j, j'} else 0) ≤ ρ) :
    treeRootNorm b h W (∑ j, ∑ j', A j j' • (ι R (b j) * ι R (b j'))) ≤ h ^ 2 * ρ := by
  have hy : (∑ j, ∑ j', A j j' • (ι R (b j) * ι R (b j'))) =
      ∑ q : J × J, A q.1 q.2 • (ι R (b q.1) * ι R (b q.2)) :=
    (Fintype.sum_prod_type fun q : J × J ↦ A q.1 q.2 • (ι R (b q.1) * ι R (b q.2))).symm
  have hyz : ∀ s : Finset J, s.Nonempty →
      ‖b.ExteriorAlgebra.repr (∑ j, ∑ j', A j j' • (ι R (b j) * ι R (b j'))) s‖ ≤
        ‖b.ExteriorAlgebra.repr 0 s‖ + ∑ q ∈ (univ : Finset (J × J)),
          ‖b.ExteriorAlgebra.repr (A q.1 q.2 • (ι R (b q.1) * ι R (b q.2))) s‖ := by
    intro s _
    rw [hy, map_zero, Finsupp.zero_apply, norm_zero, zero_add, map_sum, Finsupp.finsetSum_apply]
    exact norm_sum_le _ _
  have hB0 : 0 ≤ fun p : ℕ ↦ if p = 2 then h ^ 2 * ρ else 0 := fun p ↦ by
    dsimp only
    split_ifs
    · exact mul_nonneg (pow_nonneg hh 2) hρ0
    · exact le_rfl
  have hB : ∀ (p : ℕ) (u : J), h ^ p * ∑ q ∈ (univ : Finset (J × J)),
      ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ u ∈ s),
        ‖b.ExteriorAlgebra.repr (A q.1 q.2 • (ι R (b q.1) * ι R (b q.2))) s‖ * W s ≤
      (fun p : ℕ ↦ if p = 2 then h ^ 2 * ρ else 0) p := by
    intro p u
    have h1 : ∑ q ∈ (univ : Finset (J × J)),
        ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ u ∈ s),
          ‖b.ExteriorAlgebra.repr (A q.1 q.2 • (ι R (b q.1) * ι R (b q.2))) s‖ * W s ≤
        ∑ q : J × J, if p = 2 ∧ (u = q.1 ∨ u = q.2) then ‖A q.1 q.2‖ * W {q.1, q.2} else 0 :=
      sum_le_sum fun q _ ↦ rootSum_smul_ι_mul_ι_le b hW _ q.1 q.2 p u
    dsimp only
    by_cases hp : p = 2
    · subst hp
      have h2 : ∑ q : J × J, (if 2 = 2 ∧ (u = q.1 ∨ u = q.2) then ‖A q.1 q.2‖ * W {q.1, q.2}
          else 0) = ∑ j, ∑ j', (if u = j ∨ u = j' then ‖A j j'‖ * W {j, j'} else 0) := by
        rw [Fintype.sum_prod_type]
        simp only [true_and]
      rw [ite_eq_left rfl]
      exact mul_le_mul_of_nonneg_left (h1.trans (h2.le.trans (hρ u))) (pow_nonneg hh 2)
    · have h2 : ∑ q : J × J, (if p = 2 ∧ (u = q.1 ∨ u = q.2) then ‖A q.1 q.2‖ * W {q.1, q.2}
          else 0) = 0 := sum_eq_zero fun q _ ↦ ite_eq_right fun h ↦ hp h.1
      rw [ite_eq_right hp]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2.le) (pow_nonneg hh p)
      rwa [mul_zero] at h3
  have hmain := treeRootNorm_le_add_of_norm_repr_le b hh hW (univ : Finset (J × J)) _ 0
    (fun q : J × J ↦ A q.1 q.2 • (ι R (b q.1) * ι R (b q.2))) hyz hB0 hB
  have hz : treeRootNorm b h W 0 ≤ 0 :=
    (treeRootNorm_le_treeSumNorm b hh hW 0).trans (by simp [treeSumNorm, setWeightedCoeffNorm])
  have hsum : ∑ p ∈ range (Fintype.card J + 1), (if p = 2 then h ^ 2 * ρ else 0) ≤ h ^ 2 * ρ := by
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg hh 2) hρ0
  linarith

end ExteriorAlgebra
