/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.Recursion
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Coefficient
public import Mathlib.Data.Nat.Choose.Cast

/-!
# The cluster expansion of a polymer gas (Kotecký–Preiss), with activities in a Banach algebra

For a graph `G` of incompatibilities on polymers `α`, activities `w : α → 𝔸` in a commutative
complex Banach algebra (`ℂ`, or the even Grassmann elements with a submultiplicative coefficient
norm) and a finite family `Λ`, the partition function `G.indepPartitionFunction w Λ` (Mathlib
PR #42888) is the exponential of the **cluster series**

`∑ₙ G.clusterTerm w Λ n`, `G.clusterTerm w Λ n = (n!)⁻¹ ∑_{X ∈ Λⁿ} φᵀ(X) ∏ᵢ w (X i)`,

as soon as the Kotecký–Preiss criterion holds for a majorant `κ ≥ ‖w‖`:
`∑_{u ∈ N[v]} κ u e^{a u} ≤ a v` (`SimpleGraph.KoteckyPreissCriterion κ a`). The sums run over
tuples with repetitions (CMP 116 (2.12)), and `φᵀ = SimpleGraph.clusterCoeff`.

## Main results

* `SimpleGraph.KoteckyPreissCriterion.tsum_clusterWeight_le`: **the rooted bound** (Kotecký–Preiss
  1986): for every finite `s`, the absolute weight of the clusters meeting `s`,
  `∑ₙ (n!)⁻¹ ∑_{X ∈ Λⁿ, X meets s} |φᵀ(X)| ∏ κ (X i)`, is summable and at most
  `∑_{v ∈ Λ ∩ s} κ v e^{a v}`; with `s = N[v]` it is at most `a v`
  (`tsum_clusterWeight_closedNeighborFinset_le`).
* `SimpleGraph.KoteckyPreissCriterion.summable_norm_clusterTerm`, `hasSum_clusterTerm`: absolute
  convergence of the cluster series.
* `SimpleGraph.KoteckyPreissCriterion.indepPartitionFunction_eq_normedSpaceExp`:
  `Z = exp (∑ₙ clusterTerm n)` in `𝔸`; `indepPartitionFunction_eq_exp` is the case `𝔸 = ℂ`.
* `SimpleGraph.KoteckyPreissCriterion.norm_tsum_clusterTerm_le`: `‖∑ₙ clusterTerm n‖ ≤
  ∑_{v ∈ Λ} κ v e^{a v}`, and `norm_indepPartitionFunction_mem_Icc`: `e^{-B} ≤ ‖Z‖ ≤ e^{B}` for
  that bound `B`.

The statement is `Z = exp L`, not `log Z = L`: for complex activities `L` need not lie in the strip
of the principal logarithm. For real activities the terms are real and
`SimpleGraph.KoteckyPreissCriterion.hasSum_log_indepPartitionFunction` gives `∑ₙ clusterTerm n =
log Z_Λ`.

## Proof

The rooted sums `z_N(Y) = ∑_{X'} φᵀ(Y, X') ∏ K (X' i) / N!` obey a convolution recursion
(`ClusterExpansion.rootedSum_eq`); for the activities `-κ` all terms are nonnegative (the sign of
`φᵀ`), and the exponential inequality for the recursion
(`sum_range_le_exp_of_recursion`) together with the criterion gives `∑ₙ z_n(Y) ≤ e^{a Y}` by
induction on the order. Then `Ψ(s) = Z(s w)` and `Φ(s) = exp L(s w)` have the same derivative
`∑_Y w Y Z(s w restricted to the polymers compatible with Y)` on `(-1, 1)`, by induction on the
number of nonzero activities and the exponential identity for the recursion
(`tsum_eq_exp_neg_tsum_of_recursion_algebra`), and agree at `0`. Only the submultiplicativity of
the norm, `‖1‖ = 1` and the derivative of the exponential of a commutative Banach algebra enter.

The core is proved on a finite type with the whole type as volume; a finite family `Λ` is the
finite type `↥Λ` with the restricted graph.

## Provenance

Ported from scottnarmstrong/balaban-lean (Apache 2.0, Scott Armstrong),
`Balaban/Polymer/{KP,Expansion,PE}.lean` at `7721834`, onto the objects of Mathlib PR #42888: the
origin's partition function `Xi` is `SimpleGraph.indepPartitionFunction`, its hypothesis `KPCond`
is `SimpleGraph.KoteckyPreissCriterion` with a nonnegative majorant, its cluster sum `logSeries` is
`∑' n, clusterTerm n` (indexed by the number of polymers), and it is stated for a finite family
`Λ` in an arbitrary type. Renamings: `aaw` ↦ `absUrsell`, `sp` ↦ `touchingSum`, `zq` ↦
`rootedMajorant`, `zN` ↦ `normalizedRec`, `Kc` ↦ `compatActivity`, `clTerm` ↦ `term`, `ccSeq` ↦
`logCoeff`, `pe_clusterBound` ↦ `tsum_clusterWeight_le`, `pe_xi_eq_exp` ↦
`indepPartitionFunction_eq_exp`; the origin's bound by test objects `pe_logSeries_bound` is
replaced by `norm_tsum_clusterTerm_le` (sum over the polymers of `Λ`).
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {α : Type*} (G : SimpleGraph α)

/-- The **cluster term** of order `n` of the polymer gas on `Λ` with activities `w` in a
commutative complex algebra `𝔸`: `(n!)⁻¹ ∑_{X ∈ Λⁿ} φᵀ(X) ∏ᵢ w (X i)`, tuples with repetitions.
For `𝔸 = ℂ` the scalar action is multiplication (`clusterTerm_eq_mul`). -/
def clusterTerm {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸] (w : α → 𝔸) (Λ : Finset α) (n : ℕ) : 𝔸 :=
  (n.factorial : ℂ)⁻¹ •
    ∑ X ∈ Fintype.piFinset (fun _ : Fin n => Λ), (G.clusterCoeff X : 𝔸) * ∏ i, w (X i)

/-- For complex activities the cluster term is `(n!)⁻¹ ∑ φᵀ(X) ∏ w (X i)` with multiplication. -/
theorem clusterTerm_eq_mul (w : α → ℂ) (Λ : Finset α) (n : ℕ) :
    G.clusterTerm w Λ n = (n.factorial : ℂ)⁻¹ *
      ∑ X ∈ Fintype.piFinset (fun _ : Fin n => Λ), (G.clusterCoeff X : ℂ) * ∏ i, w (X i) :=
  rfl

/-- The absolute weight `(n!)⁻¹ ∑ |φᵀ(X)| ∏ κ (X i)` of the clusters `X ∈ Λⁿ` that meet `s`. -/
def clusterWeight [DecidableEq α] (κ : α → ℝ) (Λ s : Finset α) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ *
    ∑ X ∈ (Fintype.piFinset fun _ : Fin n => Λ).filter (fun X => ∃ i, X i ∈ s),
      |(G.clusterCoeff X : ℝ)| * ∏ i, κ (X i)

namespace ClusterExpansion

/-! ### The normalized recursion -/

section Seq

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The normalized solution `blockRec c n / n!` of the block recursion. -/
def normalizedRec (c : ℕ → 𝕜) (n : ℕ) : 𝕜 := blockRec c n / (n.factorial : 𝕜)

theorem normalizedRec_zero (c : ℕ → 𝕜) : normalizedRec c 0 = 1 := by
  simp [normalizedRec, blockRec_zero]

theorem normalizedRec_succ (c : ℕ → 𝕜) (n : ℕ) :
    ((n : 𝕜) + 1) * normalizedRec c (n + 1) =
      -∑ m ∈ range (n + 1), ((m : 𝕜) + 1) * (c (m + 1) / ((m + 1).factorial : 𝕜)) *
        normalizedRec c (n - m) := by
  have hn : ((n.factorial : ℕ) : 𝕜) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [normalizedRec, blockRec_succ, Nat.factorial_succ]
  push_cast
  have hn1 : ((n : 𝕜) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hm1 : ((m.factorial : ℕ) : 𝕜) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hm2 : (((n - m).factorial : ℕ) : 𝕜) ≠ 0 := by exact_mod_cast (n - m).factorial_ne_zero
  have hm3 : ((m : 𝕜) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  rw [Nat.cast_choose 𝕜 hmn, normalizedRec, Nat.factorial_succ]
  push_cast
  field_simp

end Seq

/-! ### Nonnegative weights: the Kotecký–Preiss induction -/

section Positive

variable [Fintype α] (κ : α → ℝ)

/-- The nonnegative form `(-1) ^ n φᵀ` of the Ursell function of a cluster of `n + 1`
polymers. -/
def absUrsell {n : ℕ} (X : Fin (n + 1) → α) : ℝ :=
  (-1 : ℝ) ^ n * ((G.clusterGraph X).ursellOn Finset.univ : ℝ)

omit [Fintype α] in
theorem absUrsell_nonneg {n : ℕ} (X : Fin (n + 1) → α) : 0 ≤ absUrsell G X := by
  have := neg_one_pow_mul_ursellOn_nonneg (G.clusterGraph X) n Finset.univ (by simp)
  unfold absUrsell
  exact_mod_cast this

omit [Fintype α] in
theorem absUrsell_eq_abs {n : ℕ} (X : Fin (n + 1) → α) :
    absUrsell G X = |(G.clusterCoeff X : ℝ)| := by
  rw [← Int.cast_abs, abs_clusterCoeff, absUrsell, clusterCoeff_eq_ursellOn]
  push_cast
  rfl

omit [Fintype α] in
theorem absUrsell_perm {n : ℕ} (X : Fin (n + 1) → α) (σ : Equiv.Perm (Fin (n + 1))) :
    absUrsell G (X ∘ σ) = absUrsell G X := by
  rw [absUrsell_eq_abs, absUrsell_eq_abs, clusterCoeff_comp_perm]

/-- The block sums `s_n(R)`: clusters of `n + 1` polymers, one of which satisfies `R`, with
weights `|φᵀ| ∏ κ`. -/
def touchingSum (R : α → Prop) [DecidablePred R] (n : ℕ) : ℝ :=
  (((n + 1).factorial : ℕ) : ℝ)⁻¹ * ∑ X : Fin (n + 1) → α,
    (if ∃ i, R (X i) then (1 : ℝ) else 0) * absUrsell G X * ∏ i, κ (X i)

theorem touchingSum_nonneg (hκ : ∀ x, 0 ≤ κ x) (R : α → Prop) [DecidablePred R] (n : ℕ) :
    0 ≤ touchingSum G κ R n := by
  unfold touchingSum
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun X _ => ?_))
  have := absUrsell_nonneg G X
  have : 0 ≤ ∏ i, κ (X i) := Finset.prod_nonneg (fun i _ => hκ _)
  positivity

/-- The rooted sums `z_N(Y)` for the activities `-κ`. -/
def rootedMajorant (Y : α) (N : ℕ) : ℝ := normalizedRec (blockSum G Y (fun x => -κ x)) N

theorem rootedSum_neg (Y : α) (N : ℕ) :
    rootedSum G Y (fun x => -κ x) N =
      ∑ X' : Fin N → α, absUrsell G (Fin.cons Y X' : Fin (N + 1) → α) * ∏ i, κ (X' i) := by
  unfold rootedSum
  refine Finset.sum_congr rfl (fun X' _ => ?_)
  simp only [absUrsell, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  ring

theorem rootedMajorant_eq (Y : α) (N : ℕ) :
    rootedMajorant G κ Y N = (((N.factorial : ℕ) : ℝ))⁻¹ *
      ∑ X' : Fin N → α, absUrsell G (Fin.cons Y X' : Fin (N + 1) → α) * ∏ i, κ (X' i) := by
  rw [rootedMajorant, normalizedRec, ← rootedSum_eq, rootedSum_neg, div_eq_inv_mul]

theorem rootedMajorant_nonneg (hκ : ∀ x, 0 ≤ κ x) (Y : α) (N : ℕ) :
    0 ≤ rootedMajorant G κ Y N := by
  rw [rootedMajorant_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun X' _ => ?_))
  have := absUrsell_nonneg G (Fin.cons Y X' : Fin (N + 1) → α)
  have : 0 ≤ ∏ i, κ (X' i) := Finset.prod_nonneg (fun i _ => hκ _)
  positivity

theorem blockSum_neg [DecidableEq α] [DecidableRel G.Adj] (Y : α) (n : ℕ) :
    blockSum G Y (fun x => -κ x) (n + 1) =
      -(((n + 1).factorial : ℕ) : ℝ) * touchingSum G κ (fun x => Y = x ∨ G.Adj Y x) n := by
  unfold blockSum touchingSum
  have hf : (((n + 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  rw [neg_mul, ← mul_assoc, mul_inv_cancel₀ hf, one_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  simp only [absUrsell, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  by_cases h : ∃ i, Y = X i ∨ G.Adj Y (X i)
  · simp only [h, ite_true]; ring
  · simp only [h, ite_false]; ring

omit [Fintype α] in
theorem sum_cons_pi [Fintype α] {n : ℕ} {B : Type*} [AddCommMonoid B]
    (g : (Fin (n + 1) → α) → B) :
    ∑ X, g X = ∑ Y : α, ∑ X' : Fin n → α, g (Fin.cons Y X') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => α)) _ _ (fun _ => rfl)).symm

theorem sum_root_eq (R : α → Prop) [DecidablePred R] (n : ℕ) :
    ∑ X : Fin (n + 1) → α, (if R (X 0) then (1 : ℝ) else 0) * (absUrsell G X * ∏ j, κ (X j)) =
      (n.factorial : ℝ) * ∑ Y : α, (if R Y then κ Y else 0) * rootedMajorant G κ Y n := by
  rw [sum_cons_pi, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [rootedMajorant_eq]
  by_cases hR : R Y
  · simp only [hR, ite_true, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ, one_mul]
    have : ∑ X' : Fin n → α, absUrsell G (Fin.cons Y X' : Fin (n + 1) → α) *
        (κ Y * ∏ i, κ (X' i)) = κ Y * ∑ X' : Fin n → α,
          absUrsell G (Fin.cons Y X' : Fin (n + 1) → α) * ∏ i, κ (X' i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [this]; field_simp
  · simp [hR]

theorem sum_swap_eq (R : α → Prop) [DecidablePred R] (n : ℕ) (i : Fin (n + 1)) :
    ∑ X : Fin (n + 1) → α, (if R (X i) then (1 : ℝ) else 0) * (absUrsell G X * ∏ j, κ (X j)) =
    ∑ X : Fin (n + 1) → α, (if R (X 0) then (1 : ℝ) else 0) * (absUrsell G X * ∏ j, κ (X j)) := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i with hσ
  let e : (Fin (n + 1) → α) ≃ (Fin (n + 1) → α) := Equiv.arrowCongr σ.symm (Equiv.refl α)
  rw [← Equiv.sum_comp e
    (fun X => (if R (X 0) then (1 : ℝ) else 0) * (absUrsell G X * ∏ j, κ (X j)))]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  have h1 : (e X) = X ∘ σ := by
    ext j; simp [e, Equiv.arrowCongr]
  rw [h1, absUrsell_perm]
  have h2 : ∏ j, κ ((X ∘ σ) j) = ∏ j, κ (X j) := Equiv.prod_comp σ (fun j => κ (X j))
  rw [h2]
  simp [σ]

theorem touchingSum_le (hκ : ∀ x, 0 ≤ κ x) (R : α → Prop) [DecidablePred R] (n : ℕ) :
    touchingSum G κ R n ≤ ∑ Y : α, (if R Y then κ Y else 0) * rootedMajorant G κ Y n := by
  unfold touchingSum
  have hF : ∀ X : Fin (n + 1) → α, 0 ≤ absUrsell G X * ∏ j, κ (X j) := fun X =>
    mul_nonneg (absUrsell_nonneg G X) (Finset.prod_nonneg (fun j _ => hκ _))
  have hind : ∀ X : Fin (n + 1) → α, (if ∃ i, R (X i) then (1 : ℝ) else 0) ≤
      ∑ i : Fin (n + 1), (if R (X i) then (1 : ℝ) else 0) := by
    intro X
    by_cases h : ∃ i, R (X i)
    · obtain ⟨i, hi⟩ := h
      simp only [show (∃ i, R (X i)) from ⟨i, hi⟩, ite_true]
      calc (1 : ℝ) = (if R (X i) then (1 : ℝ) else 0) := by simp [hi]
        _ ≤ _ := Finset.single_le_sum (f := fun i => (if R (X i) then (1 : ℝ) else 0))
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    · simp only [h, ite_false]
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have h1 : ∑ X : Fin (n + 1) → α, (if ∃ i, R (X i) then (1 : ℝ) else 0) * absUrsell G X *
      ∏ i, κ (X i) ≤ ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) *
        ∑ Y : α, (if R Y then κ Y else 0) * rootedMajorant G κ Y n := by
    calc _ ≤ ∑ X : Fin (n + 1) → α, (∑ i : Fin (n + 1), (if R (X i) then (1 : ℝ) else 0)) *
            (absUrsell G X * ∏ j, κ (X j)) := by
          refine Finset.sum_le_sum (fun X _ => ?_)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hind X) (hF X)
      _ = ∑ i : Fin (n + 1), ∑ X : Fin (n + 1) → α,
            (if R (X i) then (1 : ℝ) else 0) * (absUrsell G X * ∏ j, κ (X j)) := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ i : Fin (n + 1), ∑ X : Fin (n + 1) → α,
            (if R (X 0) then (1 : ℝ) else 0) * (absUrsell G X * ∏ j, κ (X j)) :=
          Finset.sum_congr rfl (fun i _ => sum_swap_eq G κ R n i)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sum_root_eq, nsmul_eq_mul]
          push_cast; ring
  have hf : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpos : (0 : ℝ) < (((n + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast (n + 1).factorial_pos
  calc _ ≤ (((n + 1).factorial : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) *
        ∑ Y : α, (if R Y then κ Y else 0) * rootedMajorant G κ Y n) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
    _ = _ := by
        rw [hf]; push_cast
        field_simp

theorem sum_range_rootedMajorant_le_exp [DecidableEq α] [DecidableRel G.Adj]
    (hκ : ∀ x, 0 ≤ κ x) (Y : α) (M : ℕ) :
    ∑ n ∈ range (M + 1), rootedMajorant G κ Y n ≤
      Real.exp (∑ m ∈ range M, touchingSum G κ (fun x => Y = x ∨ G.Adj Y x) m) := by
  have key := sum_range_le_exp_of_recursion
    (fun k => touchingSum G κ (fun x => Y = x ∨ G.Adj Y x) (k - 1))
    (fun n => rootedMajorant G κ Y n)
    (fun k => touchingSum_nonneg G κ hκ _ _) (by simp [rootedMajorant, normalizedRec_zero]) ?_ M
  · simpa using key
  · intro n
    have h := normalizedRec_succ (blockSum G Y (fun x => -κ x)) n
    have h2 : ∀ m : ℕ, blockSum G Y (fun x => -κ x) (m + 1) / (((m + 1).factorial : ℕ) : ℝ) =
        - touchingSum G κ (fun x => Y = x ∨ G.Adj Y x) m := by
      intro m
      have hf : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (m + 1).factorial_ne_zero
      rw [blockSum_neg]; field_simp
    simp only [rootedMajorant]
    rw [h]
    simp only [h2, Nat.add_sub_cancel]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring

omit [Fintype α] in
/-- The Kotecký–Preiss criterion on a finite type, for a nonnegative majorant, in the form used by
the induction: `∑_{Y' incompatible with Y} κ Y' e^{a Y'} ≤ a Y`. -/
theorem _root_.SimpleGraph.KoteckyPreissCriterion.sum_ite_le [Fintype α] [DecidableEq α]
    [DecidableRel G.Adj] {a : α → ℝ} (h : G.KoteckyPreissCriterion κ a) (hκ : ∀ x, 0 ≤ κ x)
    (Y : α) : ∑ Y', (if Y = Y' ∨ G.Adj Y Y' then κ Y' * Real.exp (a Y') else 0) ≤ a Y := by
  rw [← Finset.sum_filter]
  have hN : Finset.univ.filter (fun Y' => Y = Y' ∨ G.Adj Y Y') = G.closedNeighborFinset Y := by
    ext u
    simp [mem_closedNeighborFinset, eq_comm]
  rw [hN]
  refine le_trans (le_of_eq ?_) (h.neighborhood_budget Y)
  exact Finset.sum_congr rfl fun u _ => by rw [abs_of_nonneg (hκ u)]

theorem sum_range_rootedMajorant_le [DecidableEq α] [DecidableRel G.Adj] {a : α → ℝ}
    (h : G.KoteckyPreissCriterion κ a) (hκ : ∀ x, 0 ≤ κ x) :
    ∀ (M : ℕ) (Y : α), ∑ n ∈ range (M + 1), rootedMajorant G κ Y n ≤ Real.exp (a Y) := by
  have hKP := h.sum_ite_le G κ hκ
  have ha0 : ∀ Y, 0 ≤ a Y := fun Y => le_trans (Finset.sum_nonneg (fun Y' _ => by
    split_ifs
    · exact mul_nonneg (hκ _) (Real.exp_pos _).le
    · exact le_refl _)) (hKP Y)
  intro M
  induction M with
  | zero =>
    intro Y
    simp only [zero_add, range_one, sum_singleton, rootedMajorant, normalizedRec_zero]
    exact Real.one_le_exp (ha0 Y)
  | succ M ih =>
    intro Y
    refine (sum_range_rootedMajorant_le_exp G κ hκ Y (M + 1)).trans (Real.exp_le_exp.mpr ?_)
    calc ∑ m ∈ range (M + 1), touchingSum G κ (fun x => Y = x ∨ G.Adj Y x) m
        ≤ ∑ m ∈ range (M + 1), ∑ Y', (if Y = Y' ∨ G.Adj Y Y' then κ Y' else 0) *
            rootedMajorant G κ Y' m :=
          Finset.sum_le_sum (fun m _ => touchingSum_le G κ hκ _ m)
      _ = ∑ Y', (if Y = Y' ∨ G.Adj Y Y' then κ Y' else 0) *
            ∑ m ∈ range (M + 1), rootedMajorant G κ Y' m := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ Y', (if Y = Y' ∨ G.Adj Y Y' then κ Y' * Real.exp (a Y') else 0) := by
          refine Finset.sum_le_sum (fun Y' _ => ?_)
          by_cases h : Y = Y' ∨ G.Adj Y Y'
          · simp only [h, ite_true]
            exact mul_le_mul_of_nonneg_left (ih Y') (hκ _)
          · simp [h]
      _ ≤ a Y := hKP Y

theorem sum_range_touchingSum_le [DecidableEq α] [DecidableRel G.Adj] {a : α → ℝ}
    (h : G.KoteckyPreissCriterion κ a) (hκ : ∀ x, 0 ≤ κ x) (R : α → Prop) [DecidablePred R]
    (M : ℕ) :
    ∑ m ∈ range M, touchingSum G κ R m ≤ ∑ Y, (if R Y then κ Y * Real.exp (a Y) else 0) := by
  calc ∑ m ∈ range M, touchingSum G κ R m
      ≤ ∑ m ∈ range M, ∑ Y, (if R Y then κ Y else 0) * rootedMajorant G κ Y m :=
        Finset.sum_le_sum (fun m _ => touchingSum_le G κ hκ R m)
    _ = ∑ Y, (if R Y then κ Y else 0) * ∑ m ∈ range M, rootedMajorant G κ Y m := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun Y _ => ?_)
        by_cases hR : R Y
        · simp only [hR, ite_true]
          refine mul_le_mul_of_nonneg_left ?_ (hκ _)
          rcases M with _ | M
          · simp only [range_zero, sum_empty]; exact (Real.exp_pos _).le
          · exact sum_range_rootedMajorant_le G κ h hκ M Y
        · simp [hR]

theorem summable_touchingSum [DecidableEq α] [DecidableRel G.Adj] {a : α → ℝ}
    (h : G.KoteckyPreissCriterion κ a) (hκ : ∀ x, 0 ≤ κ x) (R : α → Prop) [DecidablePred R] :
    Summable (touchingSum G κ R) :=
  summable_of_sum_range_le (fun n => touchingSum_nonneg G κ hκ R n)
    (fun M => sum_range_touchingSum_le G κ h hκ R M)

/-- **The Kotecký–Preiss bound** on a finite type: the clusters touching `R` have total absolute
weight at most `∑_{R Y} κ Y e^{a Y}`. -/
theorem tsum_touchingSum_le [DecidableEq α] [DecidableRel G.Adj] {a : α → ℝ}
    (h : G.KoteckyPreissCriterion κ a) (hκ : ∀ x, 0 ≤ κ x) (R : α → Prop) [DecidablePred R] :
    ∑' n, touchingSum G κ R n ≤ ∑ Y, (if R Y then κ Y * Real.exp (a Y) else 0) :=
  (summable_touchingSum G κ h hκ R).tsum_le_of_sum_range_le
    (fun M => sum_range_touchingSum_le G κ h hκ R M)

theorem summable_rootedMajorant [DecidableEq α] [DecidableRel G.Adj] {a : α → ℝ}
    (h : G.KoteckyPreissCriterion κ a) (hκ : ∀ x, 0 ≤ κ x) (Y : α) :
    Summable (rootedMajorant G κ Y) := by
  refine summable_of_sum_range_le (c := Real.exp (a Y))
    (fun n => rootedMajorant_nonneg G κ hκ Y n) (fun M => ?_)
  rcases M with _ | M
  · simp only [range_zero, sum_empty]; exact (Real.exp_pos _).le
  · exact sum_range_rootedMajorant_le G κ h hκ M Y

end Positive

/-! ### The cluster expansion on a finite type -/

section Expansion

variable [Fintype α] {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The cluster term of order `n + 1` on the whole finite type. -/
def term (K : α → 𝔸) (n : ℕ) : 𝔸 :=
  (((n + 1).factorial : ℕ) : ℂ)⁻¹ •
    ∑ X : Fin (n + 1) → α, ((G.clusterGraph X).ursellOn Finset.univ : 𝔸) * ∏ i, K (X i)

/-- The cluster sum on the whole finite type. -/
def logSeries (K : α → 𝔸) : 𝔸 := ∑' n, term G K n

/-- The rooted sums normalized by `N!`. -/
def rootedTerm (Y : α) (K : α → 𝔸) (N : ℕ) : 𝔸 :=
  ((N.factorial : ℕ) : ℂ)⁻¹ • rootedSum G Y K N

/-- The coefficients of `s ↦ logSeries (s K)` as a power series in `s`. -/
def logCoeff (K : α → 𝔸) (m : ℕ) : 𝔸 := if m = 0 then 0 else term G K (m - 1)

theorem logCoeff_succ (K : α → 𝔸) (n : ℕ) : logCoeff G K (n + 1) = term G K n := by
  simp [logCoeff]

variable [NormOneClass 𝔸] (κ : α → ℝ)

omit [Fintype α] in
theorem norm_ursellOn_eq {n : ℕ} (X : Fin (n + 1) → α) :
    ‖((G.clusterGraph X).ursellOn Finset.univ : ℂ)‖ = absUrsell G X := by
  have h0 := absUrsell_nonneg G X
  have : absUrsell G X =
      (-1 : ℝ) ^ n * ((G.clusterGraph X).ursellOn Finset.univ : ℝ) := rfl
  rw [Complex.norm_intCast, ← abs_of_nonneg h0, this, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]

omit [Fintype α] in
theorem norm_intCast_ursellOn_eq {n : ℕ} (X : Fin (n + 1) → α) :
    ‖((G.clusterGraph X).ursellOn Finset.univ : 𝔸)‖ = absUrsell G X := by
  rw [show ((G.clusterGraph X).ursellOn Finset.univ : 𝔸) =
      ((G.clusterGraph X).ursellOn Finset.univ : ℂ) • (1 : 𝔸) by
    rw [← Algebra.algebraMap_eq_smul_one, map_intCast], norm_smul, norm_one, mul_one,
    norm_ursellOn_eq]

omit [Fintype α] in
theorem norm_intCast_ursellOn_mul_prod_le {n : ℕ} (X : Fin (n + 1) → α) (K : α → 𝔸)
    (hK : ∀ x, ‖K x‖ ≤ κ x) :
    ‖((G.clusterGraph X).ursellOn Finset.univ : 𝔸) * ∏ i, K (X i)‖ ≤
      absUrsell G X * ∏ i, κ (X i) := by
  refine (norm_mul_le _ _).trans ?_
  rw [norm_intCast_ursellOn_eq]
  exact mul_le_mul_of_nonneg_left ((Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hK _))) (absUrsell_nonneg G X)

theorem norm_term_le (K : α → 𝔸) (hK : ∀ x, ‖K x‖ ≤ κ x) (n : ℕ) :
    ‖term G K n‖ ≤ touchingSum G κ (fun _ => True) n := by
  unfold term touchingSum
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun X _ => ?_))
  have hex : (∃ i : Fin (n + 1), True) := ⟨0, trivial⟩
  simp only [hex, ite_true, one_mul]
  exact norm_intCast_ursellOn_mul_prod_le G κ X K hK

omit [NormOneClass 𝔸] in
theorem prod_smul_eq {ι : Type*} [Fintype ι] (c : ℂ) (f : ι → 𝔸) :
    ∏ i, c • f i = c ^ Fintype.card ι • ∏ i, f i := by
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const, map_pow,
    Finset.card_univ]

omit [NormOneClass 𝔸] in
theorem term_smul (K : α → 𝔸) (c : ℂ) (n : ℕ) :
    term G (fun x => c • K x) n = c ^ (n + 1) • term G K n := by
  unfold term
  simp only [prod_smul_eq, Fintype.card_fin, mul_smul_comm, ← Finset.smul_sum]
  rw [smul_comm]

omit [NormOneClass 𝔸] in
theorem term_eq_root (K : α → 𝔸) (n : ℕ) :
    ((n : ℂ) + 1) • term G K n = ∑ Y, K Y * rootedTerm G Y K n := by
  unfold term rootedTerm
  rw [sum_cons_pi]
  have hf : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hc : ((n : ℂ) + 1) * (((n + 1).factorial : ℕ) : ℂ)⁻¹ = ((n.factorial : ℕ) : ℂ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [smul_smul, hc, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  rw [mul_smul_comm, rootedSum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun X' _ => ?_)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

variable [DecidableEq α] [DecidableRel G.Adj]

/-- The activities restricted to the polymers compatible with `Y`. -/
def compatActivity (Y : α) (K : α → 𝔸) : α → 𝔸 :=
  fun x => if Y = x ∨ G.Adj Y x then 0 else K x

omit [Fintype α] [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸] in
theorem prod_compatActivity {n : ℕ} (Y : α) (K : α → 𝔸) (X : Fin n → α) :
    ∏ i, compatActivity G Y K (X i) =
      if (∃ i, Y = X i ∨ G.Adj Y (X i)) then 0 else ∏ i, K (X i) := by
  by_cases h : ∃ i, Y = X i ∨ G.Adj Y (X i)
  · obtain ⟨i, hi⟩ := h
    simp only [show (∃ i, Y = X i ∨ G.Adj Y (X i)) from ⟨i, hi⟩, ite_true]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [compatActivity, hi])
  · simp only [h, ite_false]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have : ¬ (Y = X i ∨ G.Adj Y (X i)) := fun hh => h ⟨i, hh⟩
    simp [compatActivity, this]

omit [NormOneClass 𝔸] in
theorem term_sub_compatActivity (Y : α) (K : α → 𝔸) (n : ℕ) :
    term G K n - term G (compatActivity G Y K) n =
      (((n + 1).factorial : ℕ) : ℂ)⁻¹ • blockSum G Y K (n + 1) := by
  unfold term blockSum
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [prod_compatActivity]
  by_cases h : ∃ i, Y = X i ∨ G.Adj Y (X i)
  · simp [h]
  · simp [h]

omit [DecidableEq α] [DecidableRel G.Adj] in
theorem norm_rootedSum_le (K : α → 𝔸) (hK : ∀ x, ‖K x‖ ≤ κ x) (Y : α) (N : ℕ) :
    ‖rootedSum G Y K N‖ ≤ rootedSum G Y (fun x => -κ x) N := by
  rw [rootedSum_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun X' _ => ?_))
  refine (norm_mul_le _ _).trans ?_
  rw [norm_intCast_ursellOn_eq]
  exact mul_le_mul_of_nonneg_left ((Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hK _))) (absUrsell_nonneg G _)

omit [DecidableEq α] [DecidableRel G.Adj] in
theorem norm_rootedTerm_le (K : α → 𝔸) (hK : ∀ x, ‖K x‖ ≤ κ x) (Y : α) (N : ℕ) :
    ‖rootedTerm G Y K N‖ ≤ rootedMajorant G κ Y N := by
  rw [rootedTerm, rootedMajorant, normalizedRec, ← rootedSum_eq, norm_smul, norm_inv,
    Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_rootedSum_le G κ K hK Y N) (by positivity)

theorem norm_blockSum_le (K : α → 𝔸) (hK : ∀ x, ‖K x‖ ≤ κ x) (Y : α) (n : ℕ) :
    ‖(((n + 1).factorial : ℕ) : ℂ)⁻¹ • blockSum G Y K (n + 1)‖ ≤
      touchingSum G κ (fun x => Y = x ∨ G.Adj Y x) n := by
  rw [norm_smul, norm_inv, Complex.norm_natCast, touchingSum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold blockSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun X _ => ?_))
  by_cases h : ∃ i, Y = X i ∨ G.Adj Y (X i)
  · simp only [h, ite_true, one_mul]
    exact norm_intCast_ursellOn_mul_prod_le G κ X K hK
  · simp [h]

omit [NormOneClass 𝔸] [DecidableEq α] [DecidableRel G.Adj] in
/-- The rooted sums obey the normalized block recursion. -/
theorem rootedTerm_succ (Y : α) (K : α → 𝔸) (n : ℕ) :
    (n + 1) • rootedTerm G Y K (n + 1) = -∑ m ∈ range (n + 1), (m + 1) •
      ((((m + 1).factorial : ℕ) : ℂ)⁻¹ • blockSum G Y K (m + 1) * rootedTerm G Y K (n - m)) := by
  unfold rootedTerm
  simp only [rootedSum_eq, blockRec_succ]
  rw [smul_neg, smul_neg, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Finset.smul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, smul_smul]
  congr 1
  rw [show ((n.choose m : ℕ) : 𝔸) * blockSum G Y K (m + 1) * blockRec (blockSum G Y K) (n - m) =
      ((n.choose m : ℕ) : ℂ) • (blockSum G Y K (m + 1) * blockRec (blockSum G Y K) (n - m)) by
    rw [mul_assoc, Nat.cast_smul_eq_nsmul, nsmul_eq_mul], smul_smul]
  congr 1
  have h1 : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h3 : (((n - m).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (n - m).factorial_ne_zero
  have h4 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have h5 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [Nat.cast_choose ℂ hmn, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp

variable {κ} {a : α → ℝ}

theorem summable_norm_term (h : G.KoteckyPreissCriterion κ a) (hκ : ∀ x, 0 ≤ κ x)
    (K : α → 𝔸) (hK : ∀ x, ‖K x‖ ≤ κ x) : Summable (fun n => ‖term G K n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le G κ K hK)
    (summable_touchingSum G κ h hκ (fun _ => True))

theorem tsum_rootedTerm_eq [CompleteSpace 𝔸] (h : G.KoteckyPreissCriterion κ a)
    (hκ : ∀ x, 0 ≤ κ x) (K : α → 𝔸) (hK : ∀ x, ‖K x‖ ≤ κ x) (Y : α) :
    ∑' n, rootedTerm G Y K n =
      NormedSpace.exp (logSeries G (compatActivity G Y K) - logSeries G K) := by
  have hKc : ∀ x, ‖compatActivity G Y K x‖ ≤ κ x := fun x => by
    unfold compatActivity; split_ifs
    · simpa using (le_trans (norm_nonneg _) (hK x))
    · exact hK x
  have hsz : Summable (fun n => ‖rootedTerm G Y K n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_rootedTerm_le G κ K hK Y)
      (summable_rootedMajorant G κ h hκ Y)
  set aa : ℕ → 𝔸 := fun n => if n = 0 then 0 else
    ((n.factorial : ℕ) : ℂ)⁻¹ • blockSum G Y K n with haa
  have haa1 : ∀ n, aa (n + 1) = (((n + 1).factorial : ℕ) : ℂ)⁻¹ • blockSum G Y K (n + 1) := by
    intro n; simp [haa]
  have hsa : Summable (fun n => ‖aa n‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_touchingSum G κ h hκ (fun x => Y = x ∨ G.Adj Y x))
    rw [haa1]; exact norm_blockSum_le G κ K hK Y n
  have hmain := tsum_eq_exp_neg_tsum_of_recursion_algebra aa (fun n => rootedTerm G Y K n)
    (by simp [haa]) (by simp [rootedTerm, rootedSum_eq, blockRec_zero])
    (fun n => by
      rw [rootedTerm_succ]
      simp only [haa1])
    hsa hsz
  rw [hmain]
  congr 1
  have hs1 : Summable (fun n => term G K n) :=
    Summable.of_norm (summable_norm_term G h hκ K hK)
  have hs2 : Summable (fun n => term G (compatActivity G Y K) n) :=
    Summable.of_norm (summable_norm_term G h hκ _ hKc)
  rw [logSeries, logSeries, ← Summable.tsum_sub hs2 hs1]
  have e1 : ∑' n, aa n = ∑' n, aa (n + 1) := by
    rw [hsa.of_norm.tsum_eq_zero_add]; simp [haa]
  have e2 : ∑' n, aa (n + 1) = ∑' n, (term G K n - term G (compatActivity G Y K) n) :=
    tsum_congr (fun n => by rw [haa1, term_sub_compatActivity])
  rw [e1, e2, ← tsum_neg]
  exact tsum_congr (fun n => (neg_sub _ _))

omit [NormOneClass 𝔸] in
theorem indepPartitionFunction_smul (K : α → 𝔸) (s : ℂ) :
    G.indepPartitionFunction (fun x => s • K x) Finset.univ =
      ∑ Γ ∈ (Finset.univ : Finset α).powerset.filter (fun S : Finset α => G.IsIndepSet (S : Set α)),
        s ^ Γ.card • ∏ X ∈ Γ, K X := by
  unfold indepPartitionFunction
  refine Finset.sum_congr rfl (fun Γ _ => ?_)
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const, map_pow]

omit [NormOneClass 𝔸] in
theorem indepPartitionFunction_deriv_identity (K : α → 𝔸) (s : ℂ) :
    ∑ Γ ∈ (Finset.univ : Finset α).powerset.filter (fun S : Finset α => G.IsIndepSet (S : Set α)),
        ((Γ.card : ℂ) * s ^ (Γ.card - 1)) • ∏ X ∈ Γ, K X =
      ∑ Y, K Y * G.indepPartitionFunction (fun x => s • compatActivity G Y K x) Finset.univ := by
  set C := (Finset.univ : Finset α).powerset.filter
    (fun S : Finset α => G.IsIndepSet (S : Set α)) with hC
  have hL : ∀ Γ ∈ C, ((Γ.card : ℂ) * s ^ (Γ.card - 1)) • ∏ X ∈ Γ, K X =
      ∑ Y ∈ Γ, s ^ (Γ.card - 1) • ∏ X ∈ Γ, K X := by
    intro Γ _
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [Finset.sum_congr rfl hL]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun Y => C.filter (fun Γ => Y ∈ Γ))
    (fun Γ Y => by simp [and_comm])]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  have hA : G.indepPartitionFunction (fun x => s • compatActivity G Y K x) Finset.univ =
      ∑ Γ' ∈ C.filter (fun Γ' => ∀ X ∈ Γ', ¬ (Y = X ∨ G.Adj Y X)),
        s ^ Γ'.card • ∏ X ∈ Γ', K X := by
    rw [indepPartitionFunction_smul]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun Γ' _ => ?_)
    by_cases h : ∀ X ∈ Γ', ¬ (Y = X ∨ G.Adj Y X)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      congr 1
      exact Finset.prod_congr rfl (fun X hX => by simp [compatActivity, h X hX])
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      obtain ⟨X, hX, hl⟩ : ∃ X ∈ Γ', Y = X ∨ G.Adj Y X := by
        by_contra hcon
        exact h (fun X hX hl => hcon ⟨X, hX, hl⟩)
      rw [Finset.prod_eq_zero hX (by simp [compatActivity, hl]), smul_zero]
  rw [hA, Finset.mul_sum]
  have hYnot : ∀ Γ' ∈ C.filter (fun Γ' => ∀ X ∈ Γ', ¬ (Y = X ∨ G.Adj Y X)), Y ∉ Γ' :=
    fun Γ' hΓ' hY => (Finset.mem_filter.mp hΓ').2 Y hY (Or.inl rfl)
  refine Finset.sum_nbij' (fun Γ => Γ.erase Y) (fun Γ' => insert Y Γ') ?_ ?_ ?_ ?_ ?_
  · intro Γ hΓ
    simp only [hC, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      isIndepSet_coe_iff] at hΓ ⊢
    obtain ⟨hcomp, hY⟩ := hΓ
    refine ⟨fun x hx y hy => hcomp x (Finset.mem_of_mem_erase hx) y
      (Finset.mem_of_mem_erase hy), ?_⟩
    intro X hX hl
    rcases hl with rfl | hl
    · exact Finset.notMem_erase _ _ hX
    · exact hcomp Y hY X (Finset.mem_of_mem_erase hX) hl
  · intro Γ' hΓ'
    have hY := hYnot Γ' hΓ'
    simp only [hC, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      isIndepSet_coe_iff] at hΓ' ⊢
    obtain ⟨hcomp, hl⟩ := hΓ'
    refine ⟨?_, Finset.mem_insert_self _ _⟩
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact G.irrefl
      · exact fun h => hl y hy' (Or.inr h)
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact fun h => hl x hx' (Or.inr h.symm)
      · exact hcomp x hx' y hy'
  · intro Γ hΓ
    simp only [Finset.mem_filter] at hΓ
    exact Finset.insert_erase hΓ.2
  · intro Γ' hΓ'
    exact Finset.erase_insert (hYnot Γ' hΓ')
  · intro Γ hΓ
    simp only [Finset.mem_filter] at hΓ
    rw [Finset.card_erase_of_mem hΓ.2, ← Finset.mul_prod_erase Γ K hΓ.2, mul_smul_comm]

omit [Fintype α] [NormOneClass 𝔸] in
theorem compatActivity_smul (Y : α) (K : α → 𝔸) (c : ℂ) :
    compatActivity G Y (fun x => c • K x) = fun x => c • compatActivity G Y K x := by
  funext x; unfold compatActivity; split_ifs <;> simp

omit [DecidableEq α] [DecidableRel G.Adj] [NormOneClass 𝔸] in
theorem rootedTerm_smul (Y : α) (K : α → 𝔸) (c : ℂ) (n : ℕ) :
    rootedTerm G Y (fun x => c • K x) n = c ^ n • rootedTerm G Y K n := by
  unfold rootedTerm rootedSum
  simp only [prod_smul_eq, Fintype.card_fin, mul_smul_comm, ← Finset.smul_sum]
  rw [smul_comm]

theorem summable_logCoeff (h : G.KoteckyPreissCriterion κ a) (hκ : ∀ x, 0 ≤ κ x) (K : α → 𝔸)
    (hK : ∀ x, ‖K x‖ ≤ κ x) : Summable (fun m => ‖logCoeff G K m‖) := by
  rw [← summable_nat_add_iff 1]
  simpa [logCoeff_succ] using summable_norm_term G h hκ K hK

theorem logSeries_smul_eq [CompleteSpace 𝔸] (h : G.KoteckyPreissCriterion κ a)
    (hκ : ∀ x, 0 ≤ κ x) (K : α → 𝔸) (hK : ∀ x, ‖K x‖ ≤ κ x) {y : ℝ} (hy : |y| ≤ 1) :
    logSeries G (fun x => (y : ℂ) • K x) = ∑' m, y ^ m • logCoeff G K m := by
  have hsy : Summable (fun m => y ^ m • logCoeff G K m) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (summable_logCoeff G h hκ K hK))
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hy)
  rw [hsy.tsum_eq_zero_add]
  simp only [logCoeff, logSeries, term_smul]
  simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, pow_zero, ite_true, smul_zero,
    zero_add]
  exact tsum_congr (fun n => by rw [← Complex.ofReal_pow, Complex.coe_smul])

theorem continuousOn_logSeries [CompleteSpace 𝔸] (h : G.KoteckyPreissCriterion κ a)
    (hκ : ∀ x, 0 ≤ κ x) (K : α → 𝔸) (hK : ∀ x, ‖K x‖ ≤ κ x) :
    ContinuousOn (fun y : ℝ => logSeries G (fun x => (y : ℂ) • K x)) (Set.Icc 0 1) := by
  refine (continuousOn_tsum_pow_smul (logCoeff G K)
    (summable_logCoeff G h hκ K hK)).congr (fun y hy => ?_)
  exact logSeries_smul_eq G h hκ K hK (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)

theorem hasDerivAt_logSeries [CompleteSpace 𝔸] (h : G.KoteckyPreissCriterion κ a)
    (hκ : ∀ x, 0 ≤ κ x) (K : α → 𝔸) (hK : ∀ x, ‖K x‖ ≤ κ x) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (fun y : ℝ => logSeries G (fun x => (y : ℂ) • K x))
      (∑ Y, K Y * ∑' n, rootedTerm G Y (fun x => (s : ℂ) • K x) n) s := by
  have hsum := summable_logCoeff G h hκ K hK
  have hD := hasDerivAt_tsum_pow_smul (logCoeff G K) hsum hs
  have hev : (fun y : ℝ => logSeries G (fun x => (y : ℂ) • K x)) =ᶠ[nhds s]
      (fun y : ℝ => ∑' m, y ^ m • logCoeff G K m) := by
    have : {y : ℝ | |y| < 1} ∈ nhds s := (isOpen_lt continuous_abs continuous_const).mem_nhds hs
    filter_upwards [this] with y hy using logSeries_smul_eq G h hκ K hK hy.le
  refine (hD.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [tsum_natCast_mul_pow_sub_one_smul (logCoeff G K) hsum hs]
  have hKs : ∀ x, ‖(s : ℂ) • K x‖ ≤ κ x := fun x => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |s| * ‖K x‖ ≤ 1 * ‖K x‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)
      _ ≤ κ x := by rw [one_mul]; exact hK x
  have hr : ∀ Y, Summable (fun n => rootedTerm G Y (fun x => (s : ℂ) • K x) n) := fun Y =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_rootedTerm_le G κ _ hKs Y) (summable_rootedMajorant G κ h hκ Y))
  have hk : ∀ Y, Summable (fun n => K Y * rootedTerm G Y (fun x => (s : ℂ) • K x) n) :=
    fun Y => (hr Y).mul_left _
  have : ∀ n : ℕ, (((n : ℝ) + 1) * s ^ n) • logCoeff G K (n + 1) =
      ∑ Y, K Y * rootedTerm G Y (fun x => (s : ℂ) • K x) n := by
    intro n
    rw [logCoeff_succ, mul_comm, ← smul_smul, ← Complex.coe_smul, ← Complex.coe_smul]
    push_cast
    rw [term_eq_root, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun Y _ => ?_)
    rw [rootedTerm_smul, mul_smul_comm]
  simp_rw [this]
  rw [Summable.tsum_finsetSum (fun Y _ => hk Y)]
  exact Finset.sum_congr rfl (fun Y _ => (hr Y).tsum_mul_left _)

open Classical in
theorem indepPartitionFunction_eq_exp_aux [CompleteSpace 𝔸] (h : G.KoteckyPreissCriterion κ a)
    (hκ : ∀ x, 0 ≤ κ x) : ∀ (N : ℕ) (K : α → 𝔸), (∀ x, ‖K x‖ ≤ κ x) →
      (Finset.univ.filter (fun x => K x ≠ 0)).card = N →
        G.indepPartitionFunction K Finset.univ = NormedSpace.exp (logSeries G K) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro K hK hN
  set C := (Finset.univ : Finset α).powerset.filter
    (fun S : Finset α => G.IsIndepSet (S : Set α)) with hC
  set Ψ : ℝ → 𝔸 := fun s => G.indepPartitionFunction (fun x => (s : ℂ) • K x) Finset.univ
    with hΨ
  set Φ : ℝ → 𝔸 := fun s => NormedSpace.exp (logSeries G (fun x => (s : ℂ) • K x)) with hΦ
  have hKs : ∀ s : ℝ, |s| ≤ 1 → ∀ x, ‖(s : ℂ) • K x‖ ≤ κ x := fun s hs x => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |s| * ‖K x‖ ≤ 1 * ‖K x‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ ≤ κ x := by rw [one_mul]; exact hK x
  have hdΨ : ∀ s : ℝ, HasDerivAt Ψ
      (∑ Y, K Y * G.indepPartitionFunction (fun x => (s : ℂ) • compatActivity G Y K x)
        Finset.univ) s := by
    intro s
    have hform : Ψ = fun s : ℝ => ∑ Γ ∈ C, s ^ Γ.card • ∏ X ∈ Γ, K X :=
      funext (fun s => by
        rw [hΨ]; simp only
        rw [indepPartitionFunction_smul G K (s : ℂ)]
        exact Finset.sum_congr rfl fun Γ _ => by rw [← Complex.ofReal_pow, Complex.coe_smul])
    rw [hform]
    have := HasDerivAt.fun_sum (u := C) (x := s)
      (A := fun (Γ : Finset α) (y : ℝ) => y ^ Γ.card • ∏ X ∈ Γ, K X)
      (A' := fun (Γ : Finset α) => ((Γ.card : ℝ) * s ^ (Γ.card - 1)) • ∏ X ∈ Γ, K X)
      (fun Γ _ => (hasDerivAt_pow Γ.card s).smul_const (∏ X ∈ Γ, K X))
    rw [← indepPartitionFunction_deriv_identity G K (s : ℂ)]
    convert this using 1
    refine Finset.sum_congr rfl fun Γ _ => ?_
    rw [← Complex.coe_smul]
    push_cast
    rfl
  have hdΦ : ∀ s : ℝ, |s| < 1 → HasDerivAt Φ
      (∑ Y, K Y * G.indepPartitionFunction (fun x => (s : ℂ) • compatActivity G Y K x)
        Finset.univ) s := by
    intro s hs
    have hL := hasDerivAt_logSeries G h hκ K hK hs
    have hE := (hasFDerivAt_exp (𝕂 := ℝ)
      (x := logSeries G (fun x => (s : ℂ) • K x))).comp_hasDerivAt s hL
    convert hE using 1
    · rfl
    rw [_root_.smul_apply, one_apply_eq_self, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Y _ => ?_)
    by_cases hKY : K Y = 0
    · simp [hKY]
    · rw [tsum_rootedTerm_eq G h hκ (fun x => (s : ℂ) • K x) (hKs s hs.le) Y,
        compatActivity_smul]
      have hKc' : ∀ x, ‖(s : ℂ) • compatActivity G Y K x‖ ≤ κ x := fun x => by
        have := hKs s hs.le x
        unfold compatActivity
        split_ifs
        · simpa using (le_trans (norm_nonneg _) (hK x))
        · exact this
      have hY : Y ∈ Finset.univ.filter (fun x => K x ≠ 0) := by simp [hKY]
      have hsub : Finset.univ.filter (fun x => (s : ℂ) • compatActivity G Y K x ≠ 0) ⊆
          (Finset.univ.filter (fun x => K x ≠ 0)).erase Y := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hx
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rintro rfl
          exact hx (by simp [compatActivity])
        · intro hx0
          exact hx (by simp [compatActivity, hx0])
      have hlt : (Finset.univ.filter
          (fun x => (s : ℂ) • compatActivity G Y K x ≠ 0)).card < N := by
        refine (Finset.card_le_card hsub).trans_lt ?_
        rw [Finset.card_erase_of_mem hY, hN]
        have : 0 < N := hN ▸ Finset.card_pos.mpr ⟨Y, hY⟩
        omega
      rw [ih _ hlt _ hKc' rfl, sub_eq_add_neg,
        NormedSpace.exp_add_of_commute (Commute.all _ _)]
      have hinv : NormedSpace.exp (-logSeries G (fun x => (s : ℂ) • K x)) *
          NormedSpace.exp (logSeries G (fun x => (s : ℂ) • K x)) = 1 := by
        rw [← NormedSpace.exp_add_of_commute (Commute.all _ _), neg_add_cancel,
          NormedSpace.exp_zero]
      rw [mul_comm (NormedSpace.exp _) (K Y * _), mul_assoc, mul_assoc, hinv, mul_one]
  have hΨ0 : Ψ 0 = 1 := by
    simp only [hΨ, indepPartitionFunction_smul, Complex.ofReal_zero]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro Γ _ hΓ
      rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hΓ)), zero_smul]
    · intro hmem
      exact absurd (by simp) hmem
  have hΦ0 : Φ 0 = 1 := by
    have : ∀ n, term G (fun x : α => ((0 : ℝ) : ℂ) • K x) n = 0 := fun n => by
      rw [term_smul]; simp
    simp only [hΦ, logSeries, this, tsum_zero, NormedSpace.exp_zero]
  have hD : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, Ψ s = Φ s := by
    intro s hs
    have hconst := IsOpen.is_const_of_deriv_eq_zero (f := fun y => Ψ y - Φ y) isOpen_Ioo
      isPreconnected_Ioo
      (fun y hy => ((hdΨ y).fun_sub (hdΦ y (abs_lt.mpr ⟨(Set.mem_Ioo.mp hy).1,
        (Set.mem_Ioo.mp hy).2⟩))).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have := (hdΨ y).fun_sub (hdΦ y (abs_lt.mpr ⟨(Set.mem_Ioo.mp hy).1,
          (Set.mem_Ioo.mp hy).2⟩))
        rw [this.deriv]; simp)
      (y := 0) hs (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)
    simp only [hΨ0, hΦ0, sub_self] at hconst
    exact sub_eq_zero.mp hconst
  have hEq : Set.EqOn Ψ Φ (Set.Icc 0 1) := by
    refine Set.EqOn.of_subset_closure (s := Set.Ico 0 1) (fun y hy => ?_) ?_ ?_
      Set.Ico_subset_Icc_self ?_
    · exact hD y (Set.mem_Ioo.mpr ⟨by linarith [hy.1], hy.2⟩)
    · exact (continuous_iff_continuousAt.mpr (fun y => (hdΨ y).continuousAt)).continuousOn
    · exact NormedSpace.exp_continuous.comp_continuousOn (continuousOn_logSeries G h hκ K hK)
    · rw [closure_Ico (by norm_num)]
  have := hEq (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
  simpa [hΨ, hΦ] using this

/-- `Ξ = exp L` on a finite type, in a commutative complex Banach algebra. -/
theorem indepPartitionFunction_univ_eq_exp [CompleteSpace 𝔸] (h : G.KoteckyPreissCriterion κ a)
    (hκ : ∀ x, 0 ≤ κ x) (K : α → 𝔸) (hK : ∀ x, ‖K x‖ ≤ κ x) :
    G.indepPartitionFunction K Finset.univ = NormedSpace.exp (logSeries G K) :=
  indepPartitionFunction_eq_exp_aux G h hκ _ K hK rfl

end Expansion

end ClusterExpansion

/-! ### Restriction to a finite family -/

section Restrict

variable {β : Type*}

theorem clusterGraph_comap_comp (f : β → α) (hf : Function.Injective f) {ι : Type*}
    (X : ι → β) : (G.comap f).clusterGraph X = G.clusterGraph (f ∘ X) := by
  ext i j
  simp [clusterGraph_adj, hf.eq_iff]

/-- The cluster coefficients only see the polymers of the cluster. -/
theorem clusterCoeff_comap (f : β → α) (hf : Function.Injective f) {n : ℕ} (X : Fin n → β) :
    (G.comap f).clusterCoeff X = G.clusterCoeff (f ∘ X) := by
  rw [clusterCoeff, clusterCoeff, clusterGraph_comap_comp G f hf]

theorem clusterCoeff_of_isEmpty (X : Fin 0 → α) : G.clusterCoeff X = 0 :=
  clusterCoeff_eq_zero_of_not_connected G fun h => (h.nonempty.elim Fin.elim0)

@[simp]
theorem clusterTerm_zero {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸] (w : α → 𝔸) (Λ : Finset α) :
    G.clusterTerm w Λ 0 = 0 := by
  simp [clusterTerm, clusterCoeff_of_isEmpty]

theorem sum_piFinset_eq_sum_subtype {M : Type*} [AddCommMonoid M] (Λ : Finset α) {n : ℕ}
    (F : (Fin n → α) → M) :
    ∑ X ∈ Fintype.piFinset (fun _ : Fin n => Λ), F X =
      ∑ X' : Fin n → Λ, F (fun i => (X' i : α)) := by
  symm
  refine Finset.sum_bij (fun X' _ => fun i => (X' i : α)) ?_ ?_ ?_ ?_
  · intro X' _
    simp
  · intro X₁ _ X₂ _ h
    funext i
    exact Subtype.ext (congrFun h i)
  · intro X hX
    rw [Fintype.mem_piFinset] at hX
    exact ⟨fun i => ⟨X i, hX i⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

theorem clusterTerm_succ_comap_val {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (w : α → 𝔸) (Λ : Finset α) (n : ℕ) :
    G.clusterTerm w Λ (n + 1) =
      ClusterExpansion.term (G.comap ((↑) : Λ → α)) (fun x => w x) n := by
  rw [clusterTerm, ClusterExpansion.term, sum_piFinset_eq_sum_subtype]
  congr 1
  refine Finset.sum_congr rfl fun X' _ => ?_
  rw [← clusterCoeff_eq_ursellOn, clusterCoeff_comap G _ Subtype.val_injective]
  rfl

theorem clusterWeight_succ_comap_val [DecidableEq α] (κ : α → ℝ) (Λ s : Finset α) (n : ℕ) :
    G.clusterWeight κ Λ s (n + 1) =
      ClusterExpansion.touchingSum (G.comap ((↑) : Λ → α)) (fun x => κ x)
        (fun x => (x : α) ∈ s) n := by
  rw [clusterWeight, ClusterExpansion.touchingSum, Finset.sum_filter, sum_piFinset_eq_sum_subtype]
  congr 1
  refine Finset.sum_congr rfl fun X' _ => ?_
  rw [ClusterExpansion.absUrsell_eq_abs, clusterCoeff_comap G _ Subtype.val_injective]
  split_ifs <;> simp_all [Function.comp_def]

theorem clusterWeight_zero [DecidableEq α] (κ : α → ℝ) (Λ s : Finset α) :
    G.clusterWeight κ Λ s 0 = 0 := by
  simp [clusterWeight]

theorem indepPartitionFunction_comap_val [DecidableEq α] [DecidableRel G.Adj] {R : Type*}
    [CommSemiring R] (w : α → R) (Λ : Finset α) :
    (G.comap ((↑) : Λ → α)).indepPartitionFunction (fun x => w x) Finset.univ =
      G.indepPartitionFunction w Λ := by
  unfold indepPartitionFunction
  refine Finset.sum_bij (fun S' _ => S'.map (Function.Embedding.subtype (· ∈ Λ))) ?_ ?_ ?_ ?_
  · intro S' hS'
    simp only [Finset.mem_filter, Finset.mem_powerset, isIndepSet_coe_iff] at hS' ⊢
    refine ⟨fun x hx => ?_, fun v hv u hu => ?_⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      exact hS'.2 v' hv' u' hu'
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective _ h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset, isIndepSet_coe_iff] at hS
    refine ⟨S.subtype (· ∈ Λ), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        isIndepSet_coe_iff, comap_adj]
      intro v hv u hu
      exact hS.2 v (Finset.mem_subtype.mp hv) u (Finset.mem_subtype.mp hu)
    · exact Finset.subtype_map_of_mem fun x hx => hS.1 hx
  · intro S' _
    rw [Finset.prod_map]
    rfl

namespace KoteckyPreissCriterion

variable {G} [DecidableEq α] [G.LocallyFinite] {κ a : α → ℝ}

/-- The Kotecký–Preiss criterion passes to the graph restricted to a finite family. -/
theorem comap_val [DecidableRel G.Adj] (h : G.KoteckyPreissCriterion κ a) (Λ : Finset α) :
    (G.comap ((↑) : Λ → α)).KoteckyPreissCriterion (fun x => κ x) (fun x => a x) where
  budget_nonneg x := h.budget_nonneg x
  neighborhood_budget v := by
    refine le_trans ?_ (h.neighborhood_budget v)
    have hsub : ((G.comap ((↑) : Λ → α)).closedNeighborFinset v).map
        (Function.Embedding.subtype (· ∈ Λ)) ⊆ G.closedNeighborFinset (v : α) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      rw [mem_closedNeighborFinset] at hy ⊢
      rcases hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr hy
    calc ∑ u ∈ (G.comap ((↑) : Λ → α)).closedNeighborFinset v, |κ u| * Real.exp (a u)
        = ∑ u ∈ ((G.comap ((↑) : Λ → α)).closedNeighborFinset v).map
            (Function.Embedding.subtype (· ∈ Λ)), |κ u| * Real.exp (a u) := by
          rw [Finset.sum_map]; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

/-! ### The rooted bound -/

theorem summable_clusterWeight (h : G.KoteckyPreissCriterion κ a) (hκ : ∀ v, 0 ≤ κ v)
    (Λ s : Finset α) : Summable (G.clusterWeight κ Λ s) := by
  classical
  rw [← summable_nat_add_iff 1]
  simp_rw [clusterWeight_succ_comap_val]
  exact ClusterExpansion.summable_touchingSum _ _ (h.comap_val Λ) (fun x => hκ x) _

/-- **The Kotecký–Preiss rooted bound.** The clusters of polymers of `Λ` that meet `s` have
total absolute weight `∑ₙ (n!)⁻¹ ∑_{X ∈ Λⁿ, X meets s} |φᵀ(X)| ∏ κ (X i)` at most
`∑_{v ∈ Λ ∩ s} κ v e^{a v}`. -/
theorem tsum_clusterWeight_le (h : G.KoteckyPreissCriterion κ a) (hκ : ∀ v, 0 ≤ κ v)
    (Λ s : Finset α) :
    ∑' n, G.clusterWeight κ Λ s n ≤ ∑ v ∈ Λ with v ∈ s, κ v * Real.exp (a v) := by
  classical
  rw [(h.summable_clusterWeight hκ Λ s).tsum_eq_zero_add, clusterWeight_zero, zero_add]
  simp_rw [clusterWeight_succ_comap_val]
  refine (ClusterExpansion.tsum_touchingSum_le _ _ (h.comap_val Λ) (fun x => hκ x) _).trans
    (le_of_eq ?_)
  rw [Finset.sum_filter, ← Finset.sum_coe_sort Λ]

/-- **The Kotecký–Preiss bound at a polymer** (KP 1986): the clusters incompatible with `v`
have total absolute weight at most `a v`. -/
theorem tsum_clusterWeight_closedNeighborFinset_le (h : G.KoteckyPreissCriterion κ a)
    (hκ : ∀ v, 0 ≤ κ v) (Λ : Finset α) (v : α) :
    ∑' n, G.clusterWeight κ Λ (G.closedNeighborFinset v) n ≤ a v := by
  refine (h.tsum_clusterWeight_le hκ Λ _).trans (le_trans ?_ (h.neighborhood_budget v))
  calc ∑ u ∈ Λ with u ∈ G.closedNeighborFinset v, κ u * Real.exp (a u)
      ≤ ∑ u ∈ G.closedNeighborFinset v, κ u * Real.exp (a u) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp hu).2)
          fun u _ _ => mul_nonneg (hκ u) (Real.exp_pos _).le
    _ = ∑ u ∈ G.closedNeighborFinset v, |κ u| * Real.exp (a u) := by
        simp_rw [abs_of_nonneg (hκ _)]

/-! ### The cluster series and `Ξ = exp L` -/

section Algebra

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
  {w : α → 𝔸}

omit [CompleteSpace 𝔸] in
theorem summable_norm_clusterTerm (h : G.KoteckyPreissCriterion κ a) (hw : ∀ v, ‖w v‖ ≤ κ v)
    (Λ : Finset α) : Summable fun n => ‖G.clusterTerm w Λ n‖ := by
  classical
  rw [← summable_nat_add_iff 1]
  simp_rw [clusterTerm_succ_comap_val]
  exact ClusterExpansion.summable_norm_term _ (h.comap_val Λ)
    (fun x => (norm_nonneg _).trans (hw x)) _ (fun x => hw x)

theorem tsum_clusterTerm_eq_logSeries (h : G.KoteckyPreissCriterion κ a)
    (hw : ∀ v, ‖w v‖ ≤ κ v) (Λ : Finset α) :
    ∑' n, G.clusterTerm w Λ n =
      ClusterExpansion.logSeries (G.comap ((↑) : Λ → α)) (fun x => w x) := by
  classical
  rw [(h.summable_norm_clusterTerm hw Λ).of_norm.tsum_eq_zero_add, clusterTerm_zero, zero_add,
    ClusterExpansion.logSeries]
  simp_rw [clusterTerm_succ_comap_val]

/-- **The cluster expansion in a commutative Banach algebra** (Kotecký–Preiss 1986): for
activities `w` in a commutative complex Banach algebra `𝔸` (e.g. the even Grassmann elements
with a submultiplicative coefficient norm), under the criterion for a majorant `κ ≥ ‖w‖`, the
cluster series converges absolutely and `Z_Λ = exp (∑ₙ G.clusterTerm w Λ n)`. -/
theorem indepPartitionFunction_eq_normedSpaceExp [DecidableRel G.Adj]
    (h : G.KoteckyPreissCriterion κ a) (hw : ∀ v, ‖w v‖ ≤ κ v) (Λ : Finset α) :
    G.indepPartitionFunction w Λ = NormedSpace.exp (∑' n, G.clusterTerm w Λ n) := by
  rw [h.tsum_clusterTerm_eq_logSeries hw Λ, ← indepPartitionFunction_comap_val]
  exact ClusterExpansion.indepPartitionFunction_univ_eq_exp _ (h.comap_val Λ)
    (fun x => (norm_nonneg _).trans (hw x)) _ (fun x => hw x)

theorem hasSum_clusterTerm (h : G.KoteckyPreissCriterion κ a) (hw : ∀ v, ‖w v‖ ≤ κ v)
    (Λ : Finset α) : HasSum (G.clusterTerm w Λ) (∑' n, G.clusterTerm w Λ n) :=
  (h.summable_norm_clusterTerm hw Λ).of_norm.hasSum

omit [CompleteSpace 𝔸] in
theorem tsum_norm_clusterTerm_le (h : G.KoteckyPreissCriterion κ a) (hw : ∀ v, ‖w v‖ ≤ κ v)
    (Λ : Finset α) : ∑' n, ‖G.clusterTerm w Λ n‖ ≤ ∑ v ∈ Λ, κ v * Real.exp (a v) := by
  have hκ : ∀ v, 0 ≤ κ v := fun v => (norm_nonneg _).trans (hw v)
  refine le_trans (Summable.tsum_le_tsum (fun n => ?_) (h.summable_norm_clusterTerm hw Λ)
    (h.summable_clusterWeight hκ Λ Λ)) ?_
  · rcases n with _ | n
    · simp [clusterWeight_zero]
    rw [clusterTerm_succ_comap_val, clusterWeight_succ_comap_val]
    refine (ClusterExpansion.norm_term_le (G.comap ((↑) : Λ → α)) (fun x => κ x)
      (fun x => w x) (fun x => hw x) n).trans (le_of_eq ?_)
    unfold ClusterExpansion.touchingSum
    congr 1
    refine Finset.sum_congr rfl fun X _ => ?_
    simp
  · refine (h.tsum_clusterWeight_le hκ Λ Λ).trans (le_of_eq ?_)
    rw [Finset.filter_true_of_mem fun _ hv => hv]

omit [CompleteSpace 𝔸] in
/-- The cluster series is bounded by the total budget: `‖L‖ ≤ ∑_{v ∈ Λ} κ v e^{a v}`. -/
theorem norm_tsum_clusterTerm_le (h : G.KoteckyPreissCriterion κ a) (hw : ∀ v, ‖w v‖ ≤ κ v)
    (Λ : Finset α) : ‖∑' n, G.clusterTerm w Λ n‖ ≤ ∑ v ∈ Λ, κ v * Real.exp (a v) :=
  (norm_tsum_le_tsum_norm (h.summable_norm_clusterTerm hw Λ)).trans
    (h.tsum_norm_clusterTerm_le hw Λ)

end Algebra

variable {w : α → ℂ}

/-- **The cluster expansion** (Kotecký–Preiss 1986, complex activities): under the criterion
for a majorant `κ ≥ ‖w‖`, the cluster series converges absolutely and
`Z_Λ = exp (∑ₙ G.clusterTerm w Λ n)`. -/
theorem indepPartitionFunction_eq_exp [DecidableRel G.Adj] (h : G.KoteckyPreissCriterion κ a)
    (hw : ∀ v, ‖w v‖ ≤ κ v) (Λ : Finset α) :
    G.indepPartitionFunction w Λ = Complex.exp (∑' n, G.clusterTerm w Λ n) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact h.indepPartitionFunction_eq_normedSpaceExp hw Λ

/-- Two-sided bounds on the partition function: `e^{-B} ≤ ‖Z_Λ‖ ≤ e^{B}`,
`B = ∑_{v ∈ Λ} κ v e^{a v}`. -/
theorem norm_indepPartitionFunction_mem_Icc [DecidableRel G.Adj] (h : G.KoteckyPreissCriterion κ a)
    (hw : ∀ v, ‖w v‖ ≤ κ v) (Λ : Finset α) :
    Real.exp (-∑ v ∈ Λ, κ v * Real.exp (a v)) ≤ ‖G.indepPartitionFunction w Λ‖ ∧
      ‖G.indepPartitionFunction w Λ‖ ≤ Real.exp (∑ v ∈ Λ, κ v * Real.exp (a v)) := by
  have hL := h.norm_tsum_clusterTerm_le hw Λ
  rw [h.indepPartitionFunction_eq_exp hw Λ, Complex.norm_exp]
  have hre := Complex.abs_re_le_norm (∑' n, G.clusterTerm w Λ n)
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hre).1])
  · exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hre).2])

omit [DecidableEq α] [G.LocallyFinite] in
/-- For real activities the cluster terms are real. -/
theorem _root_.SimpleGraph.clusterTerm_ofReal_im (w : α → ℝ) (Λ : Finset α) (n : ℕ) :
    (G.clusterTerm (fun x => (w x : ℂ)) Λ n).im = 0 := by
  have : G.clusterTerm (fun x => (w x : ℂ)) Λ n =
      (((n.factorial : ℝ)⁻¹ * ∑ X ∈ Fintype.piFinset (fun _ : Fin n => Λ),
        (G.clusterCoeff X : ℝ) * ∏ i, w (X i) : ℝ) : ℂ) := by
    simp [clusterTerm_eq_mul]
  rw [this, Complex.ofReal_im]

/-- **The cluster expansion of `log Z` for real activities**: under the criterion for a majorant
`κ ≥ |w|`, the cluster terms are real and their sum is `log Z_Λ`. -/
theorem hasSum_log_indepPartitionFunction [DecidableRel G.Adj] (h : G.KoteckyPreissCriterion κ a)
    {w : α → ℝ} (hw : ∀ v, |w v| ≤ κ v) (Λ : Finset α) :
    HasSum (fun n => (G.clusterTerm (fun x => (w x : ℂ)) Λ n).re)
      (Real.log (G.indepPartitionFunction w Λ)) := by
  have hw' : ∀ v, ‖(w v : ℂ)‖ ≤ κ v := fun v => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hw v
  set t : ℕ → ℝ := fun n => (G.clusterTerm (fun x => (w x : ℂ)) Λ n).re with ht
  have hterm : ∀ n, G.clusterTerm (fun x => (w x : ℂ)) Λ n = (t n : ℂ) := fun n =>
    Complex.ext (by simp [ht]) (by simp [ht, G.clusterTerm_ofReal_im])
  have hts : Summable t :=
    Summable.of_norm_bounded (h.summable_norm_clusterTerm hw' Λ) fun n => by
      rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
  have hZ := h.indepPartitionFunction_eq_exp hw' Λ
  have hZc : G.indepPartitionFunction (fun x => (w x : ℂ)) Λ =
      ((G.indepPartitionFunction w Λ : ℝ) : ℂ) := by
    unfold indepPartitionFunction
    push_cast
    rfl
  simp_rw [hterm] at hZ
  rw [hZc, ← Complex.ofReal_tsum, ← Complex.ofReal_exp, Complex.ofReal_inj] at hZ
  rw [hZ, Real.log_exp]
  exact hts.hasSum

end KoteckyPreissCriterion

end Restrict

end SimpleGraph
