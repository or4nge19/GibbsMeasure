/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The exponential formula for set partitions

For block weights `t : ℕ → R` depending on the size of the block, the partition sum
`partitionSum t s = ∑_P ∏_{B ∈ P} t(#B)` over the finite partitions of a finset `s` is the
complete exponential Bell polynomial `completeBell t #s`, defined by its recursion
`B₀ = 1`, `B_{n+1} = ∑_{m=0}^{n} C(n, m) t_{m+1} B_{n-m}`; and the exponential generating function
of the Bell polynomials is the exponential of that of `t`.

## Main results

* `partitionSum_insert`: for `a ∉ s`, a partition of `insert a s` is the block `insert a S` of
  `a` and a partition of `s \ S` (`Finpartition.avoid`, `Finpartition.extend`);
* `partitionSum_eq_completeBell`, `partitionSum_range`: `∑_P ∏_{B ∈ P} t(#B) = B_{#s}(t)`;
* `sum_range_completeBell_mul_pow_div_eq_exp` (**the exponential formula**): over `ℂ`, if
  `∑ₙ |tₙ| Rⁿ / n! < ∞` and `Bₙ(t) = 0` for `n ≥ N`, then for `|x| < R`
  `∑_{n < N} Bₙ(t) xⁿ / n! = exp (∑_{n ≥ 1} tₙ xⁿ / n!)`. The proof: the recursion is
  `F' = G' F` for the polynomial `F` and the power series `G`, so `F e^{-G}` is constant on the
  disc.

This is the analytic resummation of a connected expansion whose moments `∫ V^n` are partition sums
of connected parts (the tree sums of `SimpleGraph.eq_sum_finpartition_prod_sum_treesOn`): the
nilpotent Grassmann moments vanish from some `N` on, and a tree bound gives the radius.

## References

* [RRM1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), proof of
  Proposition `prop:interacting-tree-log`, lines 3045–3062: "the exponential formula for
  partitions identifies the Gaussian integral with the exponential of the connected tree sum".

## Searches

Mathlib `d13f23b7`: `Finpartition.avoid`, `Finpartition.extend`, `Finset.sum_powerset_apply_card`,
`hasDerivAt_tsum_of_isPreconnected`, `IsOpen.is_const_of_deriv_eq_zero`,
`tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`; no exponential formula, no Bell
polynomials (`rg -i "bell|exponential formula" Mathlib/Combinatorics Mathlib/Order/Partition`).
The carrier has the Möbius inversion of the partition lattice (`Finpartition.cumulant`,
`Order/Partition/Mobius.lean`) and the forest exponential formula
(`SimpleGraph.sum_forestsOn_prod_components`), no generating-function identity.
-/

@[expose] public section

open Finset

namespace Finpartition

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The partition sum `∑_P ∏_{B ∈ P} t(#B)` of a finset, for block weights depending on the
size of the block. -/
noncomputable def partitionSum (t : ℕ → R) (s : Finset ι) : R :=
  ∑ P : Finpartition s, ∏ B ∈ P.parts, t #B

/-- The complete exponential Bell polynomial `Bₙ(t₁, …, tₙ)`, by its recursion `B₀ = 1`,
`B_{n+1} = ∑_{m=0}^{n} C(n, m) t_{m+1} B_{n-m}`. -/
def completeBell (t : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => ∑ m : Fin (n + 1), (n.choose m : R) * t (m + 1) * completeBell t (n - m)
termination_by n => n
decreasing_by omega

theorem completeBell_zero (t : ℕ → R) : completeBell t 0 = 1 := by
  rw [completeBell]

theorem completeBell_succ (t : ℕ → R) (n : ℕ) :
    completeBell t (n + 1) =
      ∑ m ∈ range (n + 1), (n.choose m : R) * t (m + 1) * completeBell t (n - m) := by
  rw [completeBell, Fin.sum_univ_eq_sum_range (fun m ↦ (n.choose m : R) * t (m + 1) *
    completeBell t (n - m))]

theorem parts_avoid_of_mem {s : Finset ι} (P : Finpartition s) {B : Finset ι}
    (hB : B ∈ P.parts) : (P.avoid B).parts = P.parts.erase B := by
  ext c
  rw [mem_avoid, mem_erase]
  constructor
  · rintro ⟨d, hd, hdB, rfl⟩
    have hne : d ≠ B := fun h ↦ hdB (h ▸ le_rfl)
    have hdisj : Disjoint d B := P.disjoint hd hB hne
    rw [hdisj.sdiff_eq_left]
    exact ⟨hne, hd⟩
  · rintro ⟨hne, hc⟩
    have hdisj : Disjoint c B := P.disjoint hc hB hne
    refine ⟨c, hc, fun hle ↦ ?_, hdisj.sdiff_eq_left⟩
    exact P.ne_bot hc (hdisj.eq_bot_of_le hle)

/-- **Partitions by the block of a point**: for `a ∉ s`, a partition of `insert a s` is the block
`insert a S` of `a`, `S ⊆ s`, and a partition of `s \ S`. -/
theorem partitionSum_insert (t : ℕ → R) {a : ι} {s : Finset ι} (ha : a ∉ s) :
    partitionSum t (insert a s) = ∑ S ∈ s.powerset, t (#S + 1) * partitionSum t (s \ S) := by
  unfold partitionSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := s.powerset)
    (g := fun P : Finpartition (insert a s) ↦ (P.part a).erase a) fun P _ ↦ ?_]
  swap
  · rw [mem_powerset]
    intro x hx
    obtain ⟨hxa, hx⟩ := mem_erase.1 hx
    exact (mem_insert.1 (P.part_subset a hx)).resolve_left hxa
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [mem_powerset] at hS
  have haS : a ∉ S := fun h ↦ ha (hS h)
  set B := insert a S with hBdef
  have haB : a ∈ B := mem_insert_self a S
  have hB0 : B ≠ ⊥ := ne_empty_of_mem haB
  have hdisj : Disjoint (s \ S) B := by
    rw [Finset.disjoint_left]
    intro x hx hxB
    rcases mem_insert.1 hxB with rfl | hxS
    · exact ha (mem_sdiff.1 hx).1
    · exact (mem_sdiff.1 hx).2 hxS
  have hsup : s \ S ⊔ B = insert a s := by
    rw [sup_eq_union]
    ext x
    simp only [mem_union, mem_sdiff, mem_insert, B]
    constructor
    · rintro (⟨hx, -⟩ | rfl | hx)
      · exact Or.inr hx
      · exact Or.inl rfl
      · exact Or.inr (hS hx)
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · by_cases hxS : x ∈ S
        · exact Or.inr (Or.inr hxS)
        · exact Or.inl ⟨hx, hxS⟩
  have hdiff : insert a s \ B = s \ S := by
    ext x
    simp only [mem_sdiff, mem_insert, B, not_or]
    constructor
    · rintro ⟨rfl | hx, hxa, hxS⟩
      · exact absurd rfl hxa
      · exact ⟨hx, hxS⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨Or.inr hx, fun h ↦ ha (h ▸ hx), hxS⟩
  have hfib : ∀ P : Finpartition (insert a s), (P.part a).erase a = S → P.part a = B := by
    intro P hP
    change P.part a = insert a S
    rw [← hP, insert_erase (P.mem_part_self.2 (mem_insert_self a s))]
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun P ↦ (P.avoid B).copy hdiff)
    (fun Q ↦ Q.extend hB0 hdisj hsup) (fun _ _ ↦ mem_univ _) (fun Q _ ↦ ?_) (fun P hP ↦ ?_)
    (fun Q _ ↦ ?_) (fun P hP ↦ ?_)
  · rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have : (Q.extend hB0 hdisj hsup).part a = B :=
      (Q.extend hB0 hdisj hsup).part_eq_of_mem (by rw [extend_parts]; exact mem_insert_self _ _)
        haB
    simp only [this, B, erase_insert haS]
  · have hPB := hfib P (mem_filter.1 hP).2
    have hBmem : B ∈ P.parts := hPB ▸ P.part_mem.2 (mem_insert_self a s)
    ext1
    rw [extend_parts, copy_parts, parts_avoid_of_mem P hBmem, insert_erase hBmem]
  · have hBmem : B ∈ (Q.extend hB0 hdisj hsup).parts := by
      rw [extend_parts]; exact mem_insert_self _ _
    have hBnot : B ∉ Q.parts := fun h ↦
      (mem_sdiff.1 (Q.subset h haB)).1 |> fun h' ↦ ha h'
    ext1
    rw [copy_parts, parts_avoid_of_mem _ hBmem, extend_parts, erase_insert hBnot]
  · have hPB := hfib P (mem_filter.1 hP).2
    have hBmem : B ∈ P.parts := hPB ▸ P.part_mem.2 (mem_insert_self a s)
    rw [copy_parts, parts_avoid_of_mem P hBmem, ← mul_prod_erase P.parts _ hBmem,
      card_insert_of_notMem haS]

theorem partitionSum_empty (t : ℕ → R) : partitionSum t (∅ : Finset ι) = 1 := by
  have hparts : ∀ P : Finpartition (∅ : Finset ι), P.parts = ∅ := fun P ↦
    P.parts_eq_empty_iff.2 rfl
  have hcard : Fintype.card (Finpartition (∅ : Finset ι)) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⊥, fun P ↦ Finpartition.ext (by rw [hparts, hparts])⟩
  rw [partitionSum, Finset.sum_congr rfl fun P _ ↦ by rw [hparts P, prod_empty], sum_const,
    card_univ, hcard, one_nsmul]

/-- **The partition sum is the complete Bell polynomial**: `∑_P ∏_{B ∈ P} t(#B) = B_{#s}(t)`. -/
theorem partitionSum_eq_completeBell (t : ℕ → R) (s : Finset ι) :
    partitionSum t s = completeBell t #s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [card_empty] at hn
      rw [← hn, partitionSum_empty, completeBell_zero]
    · have hcard : #(s.erase a) + 1 = n := by
        have := card_pos.2 ⟨a, ha⟩
        rw [card_erase_of_mem ha]; omega
      rw [← insert_erase ha, partitionSum_insert t (notMem_erase a s), ← hcard, completeBell_succ]
      rw [Finset.sum_congr rfl fun S hS ↦ by
        rw [ih #(s.erase a \ S)
          (by have := card_le_card (sdiff_subset (s := s.erase a) (t := S)); omega)
          (s.erase a \ S) rfl, card_sdiff_of_subset (mem_powerset.1 hS)]]
      rw [sum_powerset_apply_card (fun m ↦ t (m + 1) * completeBell t (#(s.erase a) - m))]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [nsmul_eq_mul, mul_assoc]

/-- **The exponential formula, coefficientwise**: the partitions of `range n` give the complete
Bell polynomial. -/
theorem partitionSum_range (t : ℕ → R) (n : ℕ) : partitionSum t (range n) = completeBell t n := by
  rw [partitionSum_eq_completeBell, card_range]

/-! ### The exponential formula -/

open Nat in
theorem summable_norm_succ_mul_pow_div_factorial {t : ℕ → ℂ} {R r : ℝ} (hr : 0 < r)
    (hrR : r < R) (ht : Summable fun n ↦ ‖t n‖ * R ^ n / (n)!) :
    Summable fun k ↦ ‖t (k + 1)‖ * r ^ k / (k)! := by
  have hR : 0 < R := hr.trans hrR
  set q := r / R
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hR).2 hrR
  have hsq : Summable fun k : ℕ ↦ ((k : ℝ) + 1) * q ^ k := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
      (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
    have h2 := summable_geometric_of_lt_one hq0 hq1
    simpa [add_mul] using h1.add h2
  set C := ∑' k : ℕ, ((k : ℝ) + 1) * q ^ k
  have hC : ∀ k : ℕ, ((k : ℝ) + 1) * q ^ k ≤ C := fun k ↦
    hsq.le_tsum k fun j _ ↦ by positivity
  have hv : Summable fun k ↦ ‖t (k + 1)‖ * R ^ (k + 1) / (k + 1)! :=
    (summable_nat_add_iff 1).2 ht
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hv.mul_right (C / R))
  have heq : ‖t (k + 1)‖ * r ^ k / (k)! =
      ‖t (k + 1)‖ * R ^ (k + 1) / (k + 1)! * (((k : ℝ) + 1) * q ^ k / R) := by
    simp only [q, div_pow, factorial_succ, cast_mul, pow_succ]
    field_simp
    push_cast
    ring
  rw [heq]
  gcongr
  exact hC k

open Nat in
/-- **The exponential formula** (the analytic resummation of [RRM1] Proposition
`prop:interacting-tree-log`): if `t` has a positive radius `R` in the sense
`∑ₙ |tₙ| Rⁿ / n! < ∞` and the complete Bell polynomials `Bₙ(t)` (the partition sums
`∑_P ∏_{B ∈ P} t(#B)`, `partitionSum_range`) vanish from `N` on, then for `|x| < R`
`∑_{n < N} Bₙ(t) xⁿ / n! = exp (∑_{n ≥ 1} tₙ xⁿ / n!)`. -/
theorem sum_range_completeBell_mul_pow_div_eq_exp (t : ℕ → ℂ) {R : ℝ}
    (ht : Summable fun n ↦ ‖t n‖ * R ^ n / (n)!) {N : ℕ}
    (hN : ∀ n, N ≤ n → completeBell t n = 0) {x : ℂ} (hx : ‖x‖ < R) :
    ∑ n ∈ range N, completeBell t n * x ^ n / (n)! =
      Complex.exp (∑' n, t (n + 1) * x ^ (n + 1) / (n + 1)!) := by
  obtain ⟨r, hxr, hrR⟩ := exists_between hx
  have hr : 0 < r := (norm_nonneg x).trans_lt hxr
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := by
    rcases N with _ | M
    · have := hN 0 le_rfl
      rw [completeBell_zero] at this
      exact absurd this one_ne_zero
    · exact ⟨M, rfl⟩
  set U := Metric.ball (0 : ℂ) r
  have hU : IsOpen U := Metric.isOpen_ball
  have hU' : IsPreconnected U := (convex_ball (0 : ℂ) r).isPreconnected
  have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self hr
  have hxU : x ∈ U := by rwa [Metric.mem_ball, dist_zero_right]
  set B := completeBell t
  set G : ℂ → ℂ := fun y ↦ ∑' n, t (n + 1) * y ^ (n + 1) / (n + 1)!
  set a : ℕ → ℂ → ℂ := fun k y ↦ t (k + 1) * y ^ k / (k)!
  set F : ℂ → ℂ := fun y ↦ ∑ n ∈ range (M + 1), B n * y ^ n / (n)!
  have hu := summable_norm_succ_mul_pow_div_factorial hr hrR ht
  have hbound : ∀ k y, y ∈ U → ‖a k y‖ ≤ ‖t (k + 1)‖ * r ^ k / (k)! := fun k y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy
    simp only [a, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    gcongr
  have hG : ∀ y ∈ U, HasDerivAt G (∑' k, a k y) y := fun y hy ↦ by
    refine hasDerivAt_tsum_of_isPreconnected hu hU hU' (fun n y _ ↦ ?_) hbound h0U ?_ hy
    · have h := ((hasDerivAt_pow (n + 1) y).const_mul (t (n + 1))).div_const ((n + 1)! : ℂ)
      convert h using 1
      simp only [a, factorial_succ, cast_mul, Nat.add_sub_cancel]
      field_simp
    · simp
  -- the derivative of the polynomial
  set F' : ℂ → ℂ := fun y ↦ ∑ n ∈ range M, B (n + 1) * y ^ n / (n)!
  have hF : ∀ y, HasDerivAt F (F' y) y := fun y ↦ by
    have h := HasDerivAt.fun_sum (u := range (M + 1)) (fun n _ ↦
      ((hasDerivAt_pow n y).const_mul (B n)).div_const (n ! : ℂ))
    convert h using 1
    rw [sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [factorial_succ, cast_mul, Nat.add_sub_cancel]
    field_simp
  -- the recursion gives `F' = G' F`
  have hFG : ∀ y ∈ U, F' y = (∑' k, a k y) * F y := fun y hy ↦ by
    set b : ℕ → ℂ := fun j ↦ B j * y ^ j / (j)!
    have hb0 : ∀ j ∉ range (M + 1), b j = 0 := fun j hj ↦ by
      simp only [b, hN j (by simpa using hj), zero_mul, zero_div]
    have hFb : F y = ∑' j, b j := (tsum_eq_sum hb0).symm
    have hbs : Summable fun j ↦ ‖b j‖ :=
      summable_of_ne_finset_zero (s := range (M + 1)) fun j hj ↦ by rw [hb0 j hj, norm_zero]
    have has : Summable fun k ↦ ‖a k y‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbound k y hy) hu
    rw [hFb, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm has hbs]
    have hterm : ∀ n, ∑ kl ∈ antidiagonal n, a kl.1 y * b kl.2 = B (n + 1) * y ^ n / (n)! := by
      intro n
      rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        show B (n + 1) = completeBell t (n + 1) from rfl, completeBell_succ, sum_mul, sum_div]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      simp only [a, b, B]
      rw [Nat.cast_choose ℂ hkn]
      have hpow : y ^ n = y ^ k * y ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
      rw [hpow]
      have hn0 : ((n)! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have hk0 : ((k)! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have hnk0 : ((n - k)! : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
      field_simp
    simp only [hterm]
    rw [tsum_eq_sum (s := range M) fun n hn ↦ by
      rw [hN (n + 1) (by simp at hn; omega), zero_mul, zero_div]]
  -- `F e^{-G}` is constant
  set H : ℂ → ℂ := fun y ↦ F y * Complex.exp (-G y)
  have hH : ∀ y ∈ U, HasDerivAt H 0 y := fun y hy ↦ by
    have h := (hF y).mul ((hG y hy).neg.cexp)
    convert h using 1
    rw [hFG y hy]
    ring
  have hconst := hU.is_const_of_deriv_eq_zero hU'
    (fun y hy ↦ (hH y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hH y hy).deriv) hxU h0U
  have hF0 : F 0 = 1 := by
    simp only [F]
    rw [sum_range_succ', sum_eq_zero fun n _ ↦ by simp, zero_add]
    simp [B, completeBell_zero]
  have hG0 : G 0 = 0 := by simp [G]
  simp only [H, hF0, hG0, neg_zero, Complex.exp_zero, mul_one] at hconst
  have := congrArg (· * Complex.exp (G x)) hconst
  simp only [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one,
    one_mul] at this
  exact this

end Finpartition
