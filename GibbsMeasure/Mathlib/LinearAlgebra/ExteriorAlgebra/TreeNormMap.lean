/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ContractionNatural
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict

/-!
# The tree norms of a substitution of the generators

Let `f` be a linear substitution of the generators, from the basis `b` to the basis `b'`, so that
`ExteriorAlgebra.map f` sends the monomial `b_s` to the ordered product of the images `f (b i)`,
`i ∈ s`; the coordinates `‖b'.repr (f (b i)) j‖` are the legs of the substitution. For a weight `W`
on the sets of generators dominated by a product weight, `W(s') ≤ c ∏_{j ∈ s'} ω j`, the tree norms
of `TreeNorm` of `map f x` (`treeSumNorm`, the full sum, and `treeRootNorm`, the sums with one
fixed argument) are bounded leg by leg: in the full sum every leg contributes its row sum
`∑ⱼ ‖f(bᵢ)ⱼ‖ ωⱼ`, and the leg through a fixed argument `j` contributes `‖f(bᵢ)ⱼ‖ ωⱼ`.

* `treeSumNorm_le_mul_weightedCoeffNorm`: `treeSumNorm b' h W y ≤ c ‖y‖_{a h ω}` when `n ≤ aⁿ`
  (the degree factor `|s|` of the full sum is absorbed into the weight `a`).
* `treeSumNorm_map_le`: the full sum of a substitution, `treeSumNorm b' h W (map f x) ≤ c ‖x‖_w`
  when every leg row satisfies `∑ⱼ ‖f(bᵢ)ⱼ‖ a h ωⱼ ≤ wᵢ`.
* `repr_contractLeft_coord`, `weightedCoeffNorm_contractLeft_coord`: the left derivative `∂ⱼ` has
  the coefficients `± x_{t ∪ {j}}`, so its weighted norm is the rooted sum
  `∑_{s ∋ j} ‖xₛ‖ ∏_{i ∈ s \ {j}} wᵢ`.
* `repr_map_coeffRestrict_card`: a substitution preserves the degree.
* `rootSum_map_le`, `rootSumDeg_map_le`: the sum with one fixed argument `j`, when the fixed leg
  is `‖f(bᵢ)ⱼ‖ ωⱼ ≤ g j · wᵢ`: `∑_{s' ∋ j} ‖(map f z)_{s'}‖ ∏ ω ≤ g j ∑ₛ |s| ‖zₛ‖ ∏ w`, and at
  degree `p` with the weight `W`, `≤ c g j · p ∑_{|s| = p} ‖xₛ‖ ∏ w`.
* `treeRootNorm_map_le`: `treeRootNorm b' h W (map f x) ≤ c (sup g) treeSumNorm b h (∏ w) x`.
* `diamWeight_le_exp_mul_prod`, `setDistWeight_le_exp_mul_prod`: the diameter weight and the
  set-distance weight are below `e^{ϑ D} ∏_{j ∈ s} e^{ϑ eⱼ}` when every distance passes through a
  set of diameter `D` at the distances `e` (the triangle inequality through that set).

The tree norms are the closed formulas of `TreeNorm` on the monomial coefficients; no kernel object
is introduced here.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

section Coefficients

variable {R M N I J : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Finite I] [LinearOrder I] [LinearOrder J]

/-- **The coefficients of the left derivative.** For the left Grassmann derivative
`∂ⱼ = contractLeft (b.coord j)`, the coefficient of `∂ⱼ x` at `t` is `0` for `j ∈ t` and
`(-1) ^ #{i ∈ t ∪ {j} | i < j} x_{t ∪ {j}}` for `j ∉ t` (`contractLeft_basis` on each monomial). -/
theorem repr_contractLeft_coord (b : Basis I R M) (j : I) (x : ExteriorAlgebra R M)
    (t : Finset I) :
    b.ExteriorAlgebra.repr (CliffordAlgebra.contractLeft (b.coord j) x) t =
      if j ∈ t then 0 else
        (-1 : R) ^ #{i ∈ insert j t | i < j} * b.ExteriorAlgebra.repr x (insert j t) := by
  have := Fintype.ofFinite I
  have hterm : ∀ s : Finset I, b.ExteriorAlgebra.repr (CliffordAlgebra.contractLeft (b.coord j)
      (b.ExteriorAlgebra.repr x s • b.ExteriorAlgebra s)) t =
      if j ∈ s ∧ s.erase j = t then
        (-1 : R) ^ #{i ∈ s | i < j} * b.ExteriorAlgebra.repr x s else 0 := by
    intro s
    rw [map_smul, contractLeft_basis b j s]
    by_cases hs : j ∈ s
    · rw [ite_eq_left hs, smul_smul, map_smul, Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      by_cases hst : s.erase j = t
      · rw [ite_eq_left hst, ite_eq_left (And.intro hs hst), mul_one, mul_comm]
      · rw [ite_eq_right hst, ite_eq_right (not_and_of_not_right _ hst), mul_zero]
    · rw [ite_eq_right hs, smul_zero, map_zero, Finsupp.zero_apply,
        ite_eq_right (not_and_of_not_left _ hs)]
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply, sum_congr rfl fun s _ ↦ hterm s]
  by_cases hjt : j ∈ t
  · rw [ite_eq_left hjt]
    refine sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ ?_
    exact notMem_erase j s (by rw [h.2]; exact hjt)
  · rw [ite_eq_right hjt, sum_eq_single (insert j t)]
    · rw [ite_eq_left (And.intro (mem_insert_self j t) (erase_insert hjt))]
    · intro s _ hs
      refine ite_eq_right fun h ↦ hs ?_
      rw [← h.2, insert_erase h.1]
    · intro h
      exact absurd (mem_univ _) h

/-- **A substitution of the generators preserves the degree.** The coefficient of
`map f (x|_{|s| = p})` at `s` is that of `map f x` when `|s| = p` and `0` otherwise
(`map_basis_mem_exteriorPower`, `basis_repr_eq_zero_of_mem_exteriorPower`). -/
theorem repr_map_coeffRestrict_card (b : Basis I R M) (b' : Basis J R N) (f : M →ₗ[R] N)
    (x : ExteriorAlgebra R M) (p : ℕ) (s : Finset J) :
    b'.ExteriorAlgebra.repr (map f (coeffRestrict b (fun t ↦ t.card = p) x)) s =
      if s.card = p then b'.ExteriorAlgebra.repr (map f x) s else 0 := by
  have := Fintype.ofFinite I
  have hm : ∀ t : Finset I, t.card ≠ s.card →
      b'.ExteriorAlgebra.repr (map f (b.ExteriorAlgebra t)) s = 0 := fun t ht ↦
    basis_repr_eq_zero_of_mem_exteriorPower b' (map_basis_mem_exteriorPower b f t) (Ne.symm ht)
  have hx : ∀ y : ExteriorAlgebra R M, b'.ExteriorAlgebra.repr (map f y) s =
      ∑ t, b.ExteriorAlgebra.repr y t *
        b'.ExteriorAlgebra.repr (map f (b.ExteriorAlgebra t)) s := by
    intro y
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr y]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hx (coeffRestrict b (fun t ↦ t.card = p) x), hx x]
  by_cases hsp : s.card = p
  · rw [ite_eq_left hsp]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [repr_coeffRestrict]
    by_cases htp : t.card = p
    · rw [ite_eq_left htp]
    · rw [ite_eq_right htp, hm t (by omega), zero_mul, mul_zero]
  · rw [ite_eq_right hsp]
    refine sum_eq_zero fun t _ ↦ ?_
    rw [repr_coeffRestrict]
    by_cases htp : t.card = p
    · rw [ite_eq_left htp, hm t (by omega), mul_zero]
    · rw [ite_eq_right htp, zero_mul]

end Coefficients

variable {R M N I J : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

/-- **The weighted norm of the left derivative is the rooted sum**:
`‖∂ⱼ x‖_w = ∑_{s ∋ j} ‖xₛ‖ ∏_{i ∈ s \ {j}} wᵢ` (`repr_contractLeft_coord`; the signs have
norm one). -/
theorem weightedCoeffNorm_contractLeft_coord (b : Basis I R M) (w : I → ℝ) (j : I)
    (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord j) x) =
      ∑ s ∈ univ.filter (fun s : Finset I ↦ j ∈ s),
        ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s.erase j, w i := by
  have hterm : ∀ t : Finset I,
      ‖b.ExteriorAlgebra.repr (CliffordAlgebra.contractLeft (b.coord j) x) t‖ * ∏ i ∈ t, w i =
        if j ∉ t then ‖b.ExteriorAlgebra.repr x (insert j t)‖ * ∏ i ∈ t, w i else 0 := by
    intro t
    rw [repr_contractLeft_coord]
    by_cases hjt : j ∈ t
    · rw [ite_eq_left hjt, ite_eq_right (not_not.2 hjt), norm_zero, zero_mul]
    · rw [ite_eq_right hjt, ite_eq_left hjt]
      rcases neg_one_pow_eq_or R #{i ∈ insert j t | i < j} with h | h <;> rw [h] <;> simp
  rw [weightedCoeffNorm, sum_congr rfl fun t _ ↦ hterm t, ← sum_filter]
  refine sum_nbij' (fun t ↦ insert j t) (fun s ↦ s.erase j) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp
  · intro s _
    simp
  · intro t ht
    exact erase_insert (mem_filter.1 ht).2
  · intro s hs
    exact insert_erase (mem_filter.1 hs).2
  · intro t ht
    rw [erase_insert (mem_filter.1 ht).2]

/-- **The tree sum norm below a product weight**: if `W(s) ≤ c ∏_{j ∈ s} ω j` and `n ≤ aⁿ` for
every `n`, then `treeSumNorm b' h W y ≤ c ‖y‖_{a h ω}`; the degree factor `|s|` of the full sum is
absorbed into the weight `a`. -/
theorem treeSumNorm_le_mul_weightedCoeffNorm (b' : Basis J R N) {h a c : ℝ} (hh : 0 ≤ h)
    (hc : 0 ≤ c) {W : Finset J → ℝ} {ω : J → ℝ} (hω : 0 ≤ ω)
    (hW : ∀ s, W s ≤ c * ∏ j ∈ s, ω j) (ha : ∀ n : ℕ, (n : ℝ) ≤ a ^ n)
    (y : ExteriorAlgebra R N) :
    treeSumNorm b' h W y ≤ c * weightedCoeffNorm b' (fun j ↦ a * h * ω j) y := by
  rw [treeSumNorm, setWeightedCoeffNorm, weightedCoeffNorm, mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  have hy := norm_nonneg (b'.ExteriorAlgebra.repr y s)
  have hω' : 0 ≤ ∏ j ∈ s, ω j := prod_nonneg fun j _ ↦ hω j
  have hp : ∏ j ∈ s, (a * h * ω j) = a ^ s.card * h ^ s.card * ∏ j ∈ s, ω j := by
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
  have key : (s.card : ℝ) * h ^ s.card * W s ≤ c * ∏ j ∈ s, (a * h * ω j) := by
    rw [hp]
    calc (s.card : ℝ) * h ^ s.card * W s
        ≤ (s.card : ℝ) * h ^ s.card * (c * ∏ j ∈ s, ω j) :=
          mul_le_mul_of_nonneg_left (hW s) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh _))
      _ ≤ a ^ s.card * h ^ s.card * (c * ∏ j ∈ s, ω j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha _) (pow_nonneg hh _))
            (mul_nonneg hc hω')
      _ = c * (a ^ s.card * h ^ s.card * ∏ j ∈ s, ω j) := by ring
  calc ‖b'.ExteriorAlgebra.repr y s‖ * ((s.card : ℝ) * h ^ s.card * W s)
      ≤ ‖b'.ExteriorAlgebra.repr y s‖ * (c * ∏ j ∈ s, (a * h * ω j)) :=
        mul_le_mul_of_nonneg_left key hy
    _ = c * (‖b'.ExteriorAlgebra.repr y s‖ * ∏ j ∈ s, (a * h * ω j)) := by ring

/-- **The full sum of a substitution**: every leg of a monomial contributes its row sum. If
`W(s') ≤ c ∏_{j ∈ s'} ω j`, `n ≤ aⁿ`, and every leg row satisfies
`∑ⱼ ‖b'.repr (f (b i)) j‖ a h ωⱼ ≤ wᵢ`, then `treeSumNorm b' h W (map f x) ≤ c ‖x‖_w`. -/
theorem treeSumNorm_map_le (b : Basis I R M) (b' : Basis J R N) {f : M →ₗ[R] N} {h a c : ℝ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) {W : Finset J → ℝ} {ω : J → ℝ} (hω : 0 ≤ ω)
    (hW : ∀ s, W s ≤ c * ∏ j ∈ s, ω j) (ha : ∀ n : ℕ, (n : ℝ) ≤ a ^ n) {w : I → ℝ}
    (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * (a * h * ω j) ≤ w i) (x : ExteriorAlgebra R M) :
    treeSumNorm b' h W (map f x) ≤ c * weightedCoeffNorm b w x := by
  have ha1 : (1 : ℝ) ≤ a := by simpa using ha 1
  have hw' : (0 : J → ℝ) ≤ fun j ↦ a * h * ω j := fun j ↦
    mul_nonneg (mul_nonneg (zero_le_one.trans ha1) hh) (hω j)
  exact (treeSumNorm_le_mul_weightedCoeffNorm b' hh hc hω hW ha (map f x)).trans
    (mul_le_mul_of_nonneg_left (weightedCoeffNorm_map_le_of_sum_le hw' hf x) hc)

/-- **The sum with one fixed argument**: the leg through the fixed argument `j` contributes its
coordinate at `j` instead of its row sum. If every summed leg satisfies `∑ⱼ ‖f(bᵢ)ⱼ‖ ωⱼ ≤ wᵢ` and
the fixed leg satisfies `‖f(bᵢ)ⱼ‖ ωⱼ ≤ g j · wᵢ`, then
`∑_{s' ∋ j} ‖(map f z)_{s'}‖ ∏_{k ∈ s'} ω k ≤ g j ∑ₛ |s| ‖zₛ‖ ∏_{i ∈ s} wᵢ`. The left derivative
`∂ⱼ` is natural under `map f` (`contractLeft_map`) and its norm is the rooted sum
(`weightedCoeffNorm_contractLeft_coord`). -/
theorem rootSum_map_le (b : Basis I R M) (b' : Basis J R N) {f : M →ₗ[R] N} {ω : J → ℝ}
    (hω : 0 ≤ ω) {w : I → ℝ} (hw : 0 ≤ w)
    (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * ω j ≤ w i) {g : J → ℝ}
    (hg : ∀ i j, ‖b'.repr (f (b i)) j‖ * ω j ≤ g j * w i) (z : ExteriorAlgebra R M) (j : J) :
    ∑ s ∈ univ.filter (fun s : Finset J ↦ j ∈ s),
        ‖b'.ExteriorAlgebra.repr (map f z) s‖ * ∏ k ∈ s, ω k ≤
      g j * ∑ s, (s.card : ℝ) * (‖b.ExteriorAlgebra.repr z s‖ * ∏ i ∈ s, w i) := by
  have hdual : b'.coord j ∘ₗ f = ∑ i, b'.repr (f (b i)) j • b.coord i := by
    refine b.ext fun k ↦ ?_
    simp [Finsupp.single_apply]
  have hder : CliffordAlgebra.contractLeft (b'.coord j) (map f z) =
      map f (∑ i, b'.repr (f (b i)) j • CliffordAlgebra.contractLeft (b.coord i) z) := by
    rw [contractLeft_map, hdual]
    congr 1
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have hz : ∀ i, 0 ≤ ∑ s ∈ univ.filter (fun s : Finset I ↦ i ∈ s),
      ‖b.ExteriorAlgebra.repr z s‖ * ∏ k ∈ s.erase i, w k := fun i ↦
    sum_nonneg fun s _ ↦ mul_nonneg (norm_nonneg _) (prod_nonneg fun k _ ↦ hw k)
  calc _ = ω j * weightedCoeffNorm b' ω (CliffordAlgebra.contractLeft (b'.coord j) (map f z)) := by
        rw [weightedCoeffNorm_contractLeft_coord, mul_sum]
        refine sum_congr rfl fun s hs ↦ ?_
        rw [← mul_prod_erase s ω (mem_filter.1 hs).2]
        ring
    _ ≤ ω j * ∑ i, ‖b'.repr (f (b i)) j‖ * ∑ s ∈ univ.filter (fun s : Finset I ↦ i ∈ s),
          ‖b.ExteriorAlgebra.repr z s‖ * ∏ k ∈ s.erase i, w k := by
        refine mul_le_mul_of_nonneg_left ?_ (hω j)
        rw [hder]
        refine (weightedCoeffNorm_map_le_of_sum_le hω hf _).trans
          ((weightedCoeffNorm_sum_le hw _ _).trans (sum_le_sum fun i _ ↦ ?_))
        refine (weightedCoeffNorm_smul_le hw _ _).trans (le_of_eq ?_)
        rw [weightedCoeffNorm_contractLeft_coord]
    _ ≤ ∑ i, g j * (w i * ∑ s ∈ univ.filter (fun s : Finset I ↦ i ∈ s),
          ‖b.ExteriorAlgebra.repr z s‖ * ∏ k ∈ s.erase i, w k) := by
        rw [mul_sum]
        refine sum_le_sum fun i _ ↦ ?_
        rw [← mul_assoc, ← mul_assoc, mul_comm (ω j)]
        exact mul_le_mul_of_nonneg_right (hg i j) (hz i)
    _ = g j * ∑ s, (s.card : ℝ) * (‖b.ExteriorAlgebra.repr z s‖ * ∏ i ∈ s, w i) := by
        rw [← mul_sum]
        congr 1
        have hin : ∀ i, w i * ∑ s ∈ univ.filter (fun s : Finset I ↦ i ∈ s),
            ‖b.ExteriorAlgebra.repr z s‖ * ∏ k ∈ s.erase i, w k =
            ∑ s, if i ∈ s then ‖b.ExteriorAlgebra.repr z s‖ * ∏ k ∈ s, w k else 0 := by
          intro i
          rw [mul_sum, sum_filter]
          refine sum_congr rfl fun s _ ↦ ?_
          split_ifs with his
          · rw [← mul_prod_erase s w his]
            ring
          · rfl
        rw [sum_congr rfl fun i _ ↦ hin i, sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

/-- **The sum with one fixed argument at one degree** (the supremum of `treeRootNorm` is taken
separately at each degree): if `W(s') ≤ c ∏_{j ∈ s'} ω j` and the legs are as in `rootSum_map_le`,
then at degree `p`
`∑_{|s'| = p, j ∈ s'} ‖(map f x)_{s'}‖ W(s') ≤ c g j · p ∑_{|s| = p} ‖xₛ‖ ∏_{i ∈ s} wᵢ`. -/
theorem rootSumDeg_map_le (b : Basis I R M) (b' : Basis J R N) {f : M →ₗ[R] N} {c : ℝ}
    (hc : 0 ≤ c) {W : Finset J → ℝ} {ω : J → ℝ} (hω : 0 ≤ ω)
    (hW : ∀ s, W s ≤ c * ∏ j ∈ s, ω j) {w : I → ℝ} (hw : 0 ≤ w)
    (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * ω j ≤ w i) {g : J → ℝ}
    (hg : ∀ i j, ‖b'.repr (f (b i)) j‖ * ω j ≤ g j * w i) (x : ExteriorAlgebra R M) (p : ℕ)
    (j : J) :
    ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
        ‖b'.ExteriorAlgebra.repr (map f x) s‖ * W s ≤
      c * g j * (p * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
        ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i) := by
  have h1 : ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
      ‖b'.ExteriorAlgebra.repr (map f x) s‖ * W s ≤
      c * ∑ s ∈ univ.filter (fun s : Finset J ↦ j ∈ s),
        ‖b'.ExteriorAlgebra.repr (map f (coeffRestrict b (fun t ↦ t.card = p) x)) s‖ *
          ∏ k ∈ s, ω k := by
    rw [mul_sum, sum_filter, sum_filter]
    refine sum_le_sum fun s _ ↦ ?_
    rw [repr_map_coeffRestrict_card]
    by_cases hj : j ∈ s
    · by_cases hp : s.card = p
      · rw [ite_eq_left (And.intro hp hj), ite_eq_left hj, ite_eq_left hp]
        calc ‖b'.ExteriorAlgebra.repr (map f x) s‖ * W s
            ≤ ‖b'.ExteriorAlgebra.repr (map f x) s‖ * (c * ∏ k ∈ s, ω k) :=
              mul_le_mul_of_nonneg_left (hW s) (norm_nonneg _)
          _ = c * (‖b'.ExteriorAlgebra.repr (map f x) s‖ * ∏ k ∈ s, ω k) := by ring
      · simp [hj, hp]
    · simp [hj]
  calc _ ≤ c * ∑ s ∈ univ.filter (fun s : Finset J ↦ j ∈ s),
        ‖b'.ExteriorAlgebra.repr (map f (coeffRestrict b (fun t ↦ t.card = p) x)) s‖ *
          ∏ k ∈ s, ω k := h1
    _ ≤ c * (g j * ∑ s, (s.card : ℝ) * (‖b.ExteriorAlgebra.repr
          (coeffRestrict b (fun t ↦ t.card = p) x) s‖ * ∏ i ∈ s, w i)) :=
        mul_le_mul_of_nonneg_left (rootSum_map_le b b' hω hw hf hg _ j) hc
    _ = c * g j * (p * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
          ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i) := by
        rw [mul_assoc]
        congr 2
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [repr_coeffRestrict]
        split_ifs with hs
        · rw [hs]
        · simp

/-- **The rooted tree norm of a substitution**: with the weight `W(s') ≤ c ∏_{j ∈ s'} ω j`, summed
legs `∑ⱼ ‖f(bᵢ)ⱼ‖ ωⱼ ≤ wᵢ` and fixed legs `‖f(bᵢ)ⱼ‖ ωⱼ ≤ g j · wᵢ` (`g ≥ 0`),
`treeRootNorm b' h W (map f x) ≤ c (sup_j g j) treeSumNorm b h (∏ w) x`. -/
theorem treeRootNorm_map_le (b : Basis I R M) (b' : Basis J R N) {f : M →ₗ[R] N} {h c : ℝ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) {W : Finset J → ℝ} {ω : J → ℝ} (hω : 0 ≤ ω)
    (hW : ∀ s, W s ≤ c * ∏ j ∈ s, ω j) {w : I → ℝ} (hw : 0 ≤ w)
    (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * ω j ≤ w i) {g : J → ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ i j, ‖b'.repr (f (b i)) j‖ * ω j ≤ g j * w i) (x : ExteriorAlgebra R M) :
    treeRootNorm b' h W (map f x) ≤
      c * (⨆ j, g j) * treeSumNorm b h (fun s ↦ ∏ i ∈ s, w i) x := by
  have hS : ∀ p : ℕ, 0 ≤ (p : ℝ) * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
      ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i := fun p ↦
    mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun s _ ↦ mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ ↦ hw i))
  have hg' : 0 ≤ ⨆ j, g j := Real.iSup_nonneg fun j ↦ hg0 j
  have hsup : ∀ p : ℕ, (⨆ j, ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
      ‖b'.ExteriorAlgebra.repr (map f x) s‖ * W s) ≤
      c * (⨆ j, g j) * ((p : ℝ) * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
        ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i) := by
    intro p
    rcases isEmpty_or_nonempty J with hJ | hJ
    · simp only [Real.iSup_of_isEmpty, mul_zero, zero_mul, le_refl]
    · refine ciSup_le fun j ↦ (rootSumDeg_map_le b b' hc hω hW hw hf hg x p j).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_ciSup ((Set.finite_range g).bddAbove) j) hc) (hS p)
  have hsplit : treeSumNorm b h (fun s ↦ ∏ i ∈ s, w i) x =
      ∑ p ∈ range (Fintype.card I + 1), h ^ p * ((p : ℝ) * ∑ s ∈ univ.filter
        (fun s : Finset I ↦ s.card = p), ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i) := by
    rw [treeSumNorm, setWeightedCoeffNorm]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (Fintype.card I + 1))
      (g := fun s : Finset I ↦ s.card) (fun s _ ↦ mem_range.2 (Nat.lt_succ_of_le
        (card_le_univ s)))]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [(mem_filter.1 hs).2]
    ring
  have hzero : ∀ p ∈ range (Fintype.card J + 1) ∪ range (Fintype.card I + 1),
      p ∉ range (Fintype.card I + 1) → h ^ p * ((p : ℝ) * ∑ s ∈ univ.filter
        (fun s : Finset I ↦ s.card = p), ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i) = 0 := by
    intro p _ hp
    rw [filter_eq_empty_iff.2 fun s _ hs ↦ hp (mem_range.2 (by
      have h1 := card_le_univ s
      have h2 : s.card = p := hs
      omega)), sum_empty, mul_zero, mul_zero]
  have hrange : ∑ p ∈ range (Fintype.card J + 1), h ^ p * ((p : ℝ) * ∑ s ∈ univ.filter
      (fun s : Finset I ↦ s.card = p), ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i) ≤
      treeSumNorm b h (fun s ↦ ∏ i ∈ s, w i) x := by
    rw [hsplit, sum_subset subset_union_right hzero]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ ↦
      mul_nonneg (pow_nonneg hh p) (hS p)
  rw [treeRootNorm]
  calc _ ≤ ∑ p ∈ range (Fintype.card J + 1), h ^ p * (c * (⨆ j, g j) * ((p : ℝ) *
        ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
          ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i)) :=
        sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hsup p) (pow_nonneg hh p)
    _ = c * (⨆ j, g j) * ∑ p ∈ range (Fintype.card J + 1), h ^ p * ((p : ℝ) *
        ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
          ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i) := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ ↦ by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrange (mul_nonneg hc hg')

end ExteriorAlgebra

namespace ExteriorAlgebra

variable {J : Type*}

/-- **The diameter weight below a product weight**, by the triangle inequality between the two
farthest arguments through a set of diameter `D`: if `d i i = 0` and every distance passes through
that set at the distances `e`, `d i j ≤ e i + D + e j`, then
`diamWeight ϑ d s = e^{ϑ max_{i, j ∈ s} d(i, j)} ≤ e^{ϑ D} ∏_{j ∈ s} e^{ϑ e j}` for `ϑ, D ≥ 0`. -/
theorem diamWeight_le_exp_mul_prod {ϑ D : ℝ} (hϑ : 0 ≤ ϑ) (hD : 0 ≤ D) {d : J → J → ℕ}
    (hd0 : ∀ i, d i i = 0) {e : J → ℕ} (hd : ∀ i j, (d i j : ℝ) ≤ e i + D + e j)
    (s : Finset J) :
    diamWeight ϑ d s ≤ Real.exp (ϑ * D) * ∏ j ∈ s, Real.exp (ϑ * e j) := by
  classical
  rw [← Real.exp_sum, ← Real.exp_add, diamWeight]
  refine Real.exp_le_exp.2 ?_
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hϑ
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hD
  obtain ⟨i, hi, hie⟩ := s.exists_mem_eq_sup hs fun i ↦ s.sup fun j ↦ d i j
  obtain ⟨j, hj, hje⟩ := s.exists_mem_eq_sup hs fun j ↦ d i j
  rw [hie, hje]
  have he : ∀ k ∈ s, (0 : ℝ) ≤ e k := fun k _ ↦ Nat.cast_nonneg _
  by_cases hij : i = j
  · subst hij
    rw [hd0, Nat.cast_zero]
    exact add_nonneg hD (sum_nonneg he)
  · have hpair : ∑ k ∈ ({i, j} : Finset J), (e k : ℝ) ≤ ∑ k ∈ s, (e k : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (insert_subset_iff.2 ⟨hi, singleton_subset_iff.2 hj⟩)
        fun k hk _ ↦ he k hk
    rw [sum_pair hij] at hpair
    linarith [hd i j]

/-- **The set-distance weight below a product weight**: if `dP j ≤ D + e j` for every `j`, then
`setDistWeight ϑ dP s = e^{ϑ max_{j ∈ s} dP j} ≤ e^{ϑ D} ∏_{j ∈ s} e^{ϑ e j}` for `ϑ, D ≥ 0`. -/
theorem setDistWeight_le_exp_mul_prod {ϑ D : ℝ} (hϑ : 0 ≤ ϑ) (hD : 0 ≤ D) {dP e : J → ℕ}
    (hd : ∀ j, (dP j : ℝ) ≤ D + e j) (s : Finset J) :
    setDistWeight ϑ dP s ≤ Real.exp (ϑ * D) * ∏ j ∈ s, Real.exp (ϑ * e j) := by
  rw [← Real.exp_sum, ← Real.exp_add, setDistWeight]
  refine Real.exp_le_exp.2 ?_
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hϑ
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hD
  obtain ⟨j, hj, hje⟩ := s.exists_mem_eq_sup hs dP
  rw [hje]
  have : (e j : ℝ) ≤ ∑ k ∈ s, (e k : ℝ) :=
    single_le_sum (f := fun k ↦ (e k : ℝ)) (fun k _ ↦ Nat.cast_nonneg _) hj
  linarith [hd j]

end ExteriorAlgebra
