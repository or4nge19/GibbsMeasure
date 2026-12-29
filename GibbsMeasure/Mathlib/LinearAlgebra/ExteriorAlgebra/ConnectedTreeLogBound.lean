/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedSeries
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedDerivTreeNorm

/-!
# The size of the connected tree logarithm

The tree sum norm `N(x; W) = ∑_s |s| h^{|s|} ‖x_s‖ W(s)` is at most the number of generators times
the tree root norm `ρ(x; W') = ∑_p h^p sup_i ∑_{|s| = p, i ∈ s} ‖x_s‖ W'(s)` when `W ≤ W'`: a
sum over the generators of the rooted sums. With the tree bound of the connected tree functionals,
the connected tree series `∑_{n ≥ 1} T_n(V, …, V)/n!` of an element without constant coefficient
is then absolutely summable, of norm at most `2 |X × 2| r̄`, under the smallness `α r̄ ≤ 1/2` of
`ρ(V; w_δ) ≤ r̄`.

* `ExteriorAlgebra.treeSumNorm_le_card_mul_treeRootNorm` (`..._witness`);
* `ExteriorAlgebra.norm_tsum_connectedTree_le_of_treeRootNorm` (`..._witness` at `G = 0`).

## Searches

Pinned Mathlib and Mathlib master `upstream-master-20261111` have no connected tree functional
(declaration search for `connectedTree`, `treeSumNorm`). In the carrier the tree series appears in
`replicaExpectation_exp_eq_exp_tsum_connectedTree` and its corollaries (an identity, no norm bound),
`analyticOnNhd_tsum_connectedTree` (analyticity) and the partial-sum bounds of
`ConnectedTreeMixedSeries.lean` (consumed here); no comparison of `treeSumNorm` with
`treeRootNorm` other than `treeRootNorm_le_treeSumNorm` (the other direction).

## References

* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, in *Constructive Physics*, Lecture Notes in Physics 446, Springer, 1995.
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

section Norms

variable {R M I : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M] [Fintype I]
  [LinearOrder I]

/-- **The tree sum norm is at most the number of generators times the tree root norm**: for
`W ≤ W'` and `h ≥ 0`, `N(x; W) ≤ |I| ρ(x; W')`. -/
theorem treeSumNorm_le_card_mul_treeRootNorm (b : Module.Basis I R M) {h : ℝ} (hh : 0 ≤ h)
    {W W' : Finset I → ℝ} (hWW : ∀ s, W s ≤ W' s)
    (x : ExteriorAlgebra R M) :
    treeSumNorm b h W x ≤ Fintype.card I * treeRootNorm b h W' x := by
  have hsplit : treeSumNorm b h W x = ∑ i : I, ∑ s ∈ univ.filter (fun s : Finset I ↦ i ∈ s),
      ‖b.ExteriorAlgebra.repr x s‖ * (h ^ #s * W s) := by
    have h1 : ∀ s : Finset I, ‖b.ExteriorAlgebra.repr x s‖ * (#s * h ^ #s * W s) =
        ∑ i : I, if i ∈ s then ‖b.ExteriorAlgebra.repr x s‖ * (h ^ #s * W s) else 0 := by
      intro s
      rw [Finset.sum_ite_mem_eq s (fun _ ↦ ‖b.ExteriorAlgebra.repr x s‖ * (h ^ #s * W s)),
        sum_const, nsmul_eq_mul]
      ring
    rw [treeSumNorm, setWeightedCoeffNorm]
    simp only [h1]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ (sum_filter _ _).symm
  have hroot : ∀ i : I, ∑ s ∈ univ.filter (fun s : Finset I ↦ i ∈ s),
      ‖b.ExteriorAlgebra.repr x s‖ * (h ^ #s * W s) ≤ treeRootNorm b h W' x := by
    intro i
    have hfib := Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun s : Finset I ↦ i ∈ s))
      (t := range (Fintype.card I + 1)) (g := Finset.card)
      (fun s _ ↦ mem_range.2 (Nat.lt_succ_of_le (card_le_univ s)))
      (fun s ↦ ‖b.ExteriorAlgebra.repr x s‖ * (h ^ #s * W s))
    rw [← hfib, treeRootNorm]
    refine sum_le_sum fun p _ ↦ ?_
    have hset : (univ.filter (fun s : Finset I ↦ i ∈ s)).filter (fun s ↦ #s = p) =
        univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s) := by
      rw [filter_filter]
      exact Finset.filter_congr fun s _ ↦ and_comm
    rw [hset]
    calc ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s),
          ‖b.ExteriorAlgebra.repr x s‖ * (h ^ #s * W s) =
        h ^ p * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s),
          ‖b.ExteriorAlgebra.repr x s‖ * W s := by
          rw [mul_sum]
          refine sum_congr rfl fun s hs ↦ ?_
          rw [(mem_filter.1 hs).2.1]
          ring
      _ ≤ h ^ p * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s),
          ‖b.ExteriorAlgebra.repr x s‖ * W' s :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (hWW s) (norm_nonneg _)) (pow_nonneg hh p)
      _ ≤ h ^ p * ⨆ j : I, ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ j ∈ s),
          ‖b.ExteriorAlgebra.repr x s‖ * W' s :=
          mul_le_mul_of_nonneg_left (le_ciSup (f := fun j : I ↦
            ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ j ∈ s),
              ‖b.ExteriorAlgebra.repr x s‖ * W' s) (Set.finite_range _).bddAbove i)
            (pow_nonneg hh p)
  rw [hsplit]
  calc ∑ i : I, ∑ s ∈ univ.filter (fun s : Finset I ↦ i ∈ s),
        ‖b.ExteriorAlgebra.repr x s‖ * (h ^ #s * W s) ≤ ∑ _i : I, treeRootNorm b h W' x :=
        sum_le_sum fun i _ ↦ hroot i
    _ = Fintype.card I * treeRootNorm b h W' x := by
        rw [sum_const, card_univ, nsmul_eq_mul]

end Norms

variable {X : Type*} [Fintype X] [LinearOrder X]

open scoped Matrix.Norms.L2Operator in
/-- **The connected tree series is absolutely summable and of size at most `2 |X × 2| r̄`**: for a
covariance `G` with `‖G‖ ≤ γ²` and row and column sums at most `α` in an edge weight `E ≥ 1`
(`γ, α ≥ 0`), a weight `w_δ ≥ 1` and `V` without constant coefficient with the tree root norm
`ρ(V; w_δ) ≤ r̄` at `h = 1 + γ` and `α r̄ ≤ 1/2`, the norms of `T_{n+1}(V, …, V)/(n + 1)!` are
summable and `‖∑_n T_{n+1}(V, …, V)/(n + 1)!‖ ≤ 2 |X × 2| r̄`. Proof: the partial sums of
`sum_range_inv_factorial_mul_sum_norm_connectedTree_update_le` at `A = V`, with
`N(V; 1) ≤ |X × 2| ρ(V; w_δ)` (`treeSumNorm_le_card_mul_treeRootNorm`). -/
theorem norm_tsum_connectedTree_le_of_treeRootNorm (G : Matrix X X ℂ)
    (e : ∀ n, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α rbar : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (E : X → X → ℝ) (hE1 : ∀ x z, 1 ≤ E x z)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * E x z ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ * E x z ≤ α)
    (wδ : Finset (X ×ₗ Fin 2) → ℝ) (hwδ1 : ∀ S, 1 ≤ wδ S)
    (hV0 : (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V ∅ = 0)
    (hρ : treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) wδ V ≤ rbar)
    (hsmall : α * rbar ≤ 1 / 2) :
    Summable (fun n ↦ ‖connectedTree G (e (n + 1)) (fun _ ↦ V) / ((n + 1).factorial : ℂ)‖) ∧
      ‖∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V) / ((n + 1).factorial : ℂ)‖ ≤
        2 * Fintype.card (X ×ₗ Fin 2) * rbar := by
  obtain ⟨MV, hMVd⟩ : ∃ MV : ℕ → ℝ, ∀ q, MV q = ⨆ u : X ×ₗ Fin 2,
      ∑ S ∈ univ.filter (fun S : Finset (X ×ₗ Fin 2) ↦ u ∈ S ∧ #S = q),
        ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * wδ S := ⟨_, fun _ ↦ rfl⟩
  have hMV0 : ∀ q, 0 ≤ MV q := fun q ↦ by
    rw [hMVd]
    exact Real.iSup_nonneg fun u ↦ sum_nonneg fun S _ ↦ mul_nonneg (norm_nonneg _)
      (zero_le_one.trans (hwδ1 S))
  have hMV : ∀ u q, ∑ S ∈ univ.filter (fun S : Finset (X ×ₗ Fin 2) ↦ u ∈ S ∧ #S = q),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * wδ S ≤ MV q := fun u q ↦ by
    rw [hMVd]
    exact le_ciSup (f := fun u : X ×ₗ Fin 2 ↦
      ∑ S ∈ univ.filter (fun S : Finset (X ×ₗ Fin 2) ↦ u ∈ S ∧ #S = q),
        ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * wδ S)
      (Set.finite_range _).bddAbove u
  have heq : ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q =
      treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) wδ V := by
    rw [treeRootNorm_eq_sum_Icc]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [hMVd]
    congr 1
    refine iSup_congr fun u ↦ ?_
    refine Finset.sum_congr (Finset.ext fun S ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have hsm : α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q ≤ 1 / 2 := by
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hρ hα).trans hsmall
  have hpart := sum_range_inv_factorial_mul_sum_norm_connectedTree_update_le G e V V hγ hα hG E
    hE1 hrow hcol wδ hwδ1 MV hMV0 hMV hV0 hsm
  have hN : ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ ≤
        Fintype.card (X ×ₗ Fin 2) * rbar := by
    have h2 := treeSumNorm_le_card_mul_treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2))
      (h := 1 + γ) (by linarith) (W := fun _ ↦ 1) (W' := wδ) hwδ1 V
    have h3 : treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) (fun _ ↦ 1) V =
        ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
          ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ := by
      rw [treeSumNorm, setWeightedCoeffNorm]
      exact sum_congr rfl fun S _ ↦ by ring
    rw [← h3]
    exact h2.trans (mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _))
  have hfg : ∀ n : ℕ,
      ‖connectedTree G (e (n + 1)) (fun _ ↦ V) / ((n + 1).factorial : ℂ)‖ ≤
        ((n + 1).factorial : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), ‖connectedTree G (e (n + 1)) (Function.update (fun _ ↦ V) i V)‖ := by
    intro n
    have hupd : ∀ i : Fin (n + 1), Function.update (fun _ : Fin (n + 1) ↦ V) i V = fun _ ↦ V :=
      fun i ↦ Function.update_eq_self _ _
    simp only [hupd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [norm_div, Complex.norm_natCast, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hf0 : ∀ n : ℕ,
      0 ≤ ‖connectedTree G (e (n + 1)) (fun _ ↦ V) / ((n + 1).factorial : ℂ)‖ :=
    fun n ↦ norm_nonneg _
  have hpartf : ∀ K : ℕ, ∑ n ∈ range K,
      ‖connectedTree G (e (n + 1)) (fun _ ↦ V) / ((n + 1).factorial : ℂ)‖ ≤
        2 * (Fintype.card (X ×ₗ Fin 2) * rbar) := by
    intro K
    have h0 : 0 ≤ ((0 : ℕ).factorial : ℝ)⁻¹ *
        ∑ i : Fin 0, ‖connectedTree G (e 0) (Function.update (fun _ ↦ V) i V)‖ := by
      simp
    calc ∑ n ∈ range K,
          ‖connectedTree G (e (n + 1)) (fun _ ↦ V) / ((n + 1).factorial : ℂ)‖ ≤
        ∑ n ∈ range K, ((n + 1).factorial : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), ‖connectedTree G (e (n + 1)) (Function.update (fun _ ↦ V) i V)‖ :=
          sum_le_sum fun n _ ↦ hfg n
      _ ≤ ∑ m ∈ range (K + 1), (m.factorial : ℝ)⁻¹ *
          ∑ i : Fin m, ‖connectedTree G (e m) (Function.update (fun _ ↦ V) i V)‖ := by
          rw [sum_range_succ' _ K]
          linarith
      _ ≤ 2 * ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
          ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ := hpart (K + 1)
      _ ≤ 2 * (Fintype.card (X ×ₗ Fin 2) * rbar) := by linarith
  have hsum := summable_of_sum_range_le hf0 hpartf
  refine ⟨hsum, ?_⟩
  calc ‖∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V) / ((n + 1).factorial : ℂ)‖ ≤
        ∑' n, ‖connectedTree G (e (n + 1)) (fun _ ↦ V) / ((n + 1).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ 2 * (Fintype.card (X ×ₗ Fin 2) * rbar) := Real.tsum_le_of_sum_range_le hf0 hpartf
    _ = 2 * Fintype.card (X ×ₗ Fin 2) * rbar := by ring

/-- **Witness** for `treeSumNorm_le_card_mul_treeRootNorm`: `h = 1`, `W = 1 ≤ W' = 2`. -/
theorem treeSumNorm_le_card_mul_treeRootNorm_witness :
    (0 : ℝ) ≤ 1 ∧ ∀ _s : Finset (Fin 2), (1 : ℝ) ≤ 2 :=
  ⟨zero_le_one, fun _ ↦ one_le_two⟩

open scoped Matrix.Norms.L2Operator in
/-- **Witness** for `norm_tsum_connectedTree_le_of_treeRootNorm`: at the covariance `G = 0`
(`γ = α = 0`), the unit edge weight and `w_δ = 1`, every `V` without constant coefficient (a
generator, a product of two generators, ...) satisfies the hypotheses with `r̄ = ρ(V; 1)`. -/
theorem norm_tsum_connectedTree_le_of_treeRootNorm_witness
    (V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ))
    (hV0 : (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V ∅ = 0) :
    ‖(0 : Matrix X X ℂ)‖ ≤ (0 : ℝ) ^ 2 ∧ (∀ _x _z : X, (1 : ℝ) ≤ 1) ∧
      (∀ x : X, ∑ z, ‖(0 : Matrix X X ℂ) x z‖ * 1 ≤ (0 : ℝ)) ∧
      (∀ z : X, ∑ x, ‖(0 : Matrix X X ℂ) x z‖ * 1 ≤ (0 : ℝ)) ∧
      (∀ _S : Finset (X ×ₗ Fin 2), (1 : ℝ) ≤ 1) ∧
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V ∅ = 0 ∧
      treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + 0) (fun _ ↦ 1) V ≤
        treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + 0) (fun _ ↦ 1) V ∧
      (0 : ℝ) * treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + 0) (fun _ ↦ 1) V ≤ 1 / 2 := by
  refine ⟨by simp, fun _ _ ↦ le_rfl, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ le_rfl, hV0, le_rfl,
    by norm_num⟩

/-- info:
'ExteriorAlgebra.treeSumNorm_le_card_mul_treeRootNorm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms treeSumNorm_le_card_mul_treeRootNorm

/-- info:
'ExteriorAlgebra.norm_tsum_connectedTree_le_of_treeRootNorm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_tsum_connectedTree_le_of_treeRootNorm

/-- info:
'ExteriorAlgebra.treeSumNorm_le_card_mul_treeRootNorm_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms treeSumNorm_le_card_mul_treeRootNorm_witness

/-- info:
'ExteriorAlgebra.norm_tsum_connectedTree_le_of_treeRootNorm_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_tsum_connectedTree_le_of_treeRootNorm_witness

end ExteriorAlgebra
