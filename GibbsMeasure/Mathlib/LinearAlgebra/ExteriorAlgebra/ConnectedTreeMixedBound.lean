/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeWeightBound
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkTriangle

/-!
# The connected tree functional with one or two marked elements

The terms of the second derivative of a connected tree sum `∑_n T_n(V, …, V) / n!` in two
directions: either both derivatives act on the same element (one marked element `A` among copies
of `V`), or they act on two different elements (two marked elements `B` and `C`).

With two marked elements `B` at `i₀` and `C` at `j₀ ≠ i₀`, the weights `w_P`, `w_{P'}` at the
marked vertices and `w_δ` elsewhere, the weight condition of the exponentially weighted tree bound
holds with the distance `D` of the two supports: along the path of a spanning tree from `i₀` to
`j₀`, `D` is at most the two endpoint distances, the edge distances and the diameters of the
argument sets at the interior vertices (`SimpleGraph.Reachable.exp_le_prod_mul_prod_exp`). Hence
`|T_n| ≤ e^{-ϑ₀ D} (n - 2)! α^{n-1} N(B; w_P) ρ(C; w_{P'}) ρ(V; w_δ)^{n-2}`. With one marked
element `A` without constant term and weights `1` at its vertex,
`|T_n| ≤ (n - 2)! α^{n-1} N(A; 1) ρ(V; w_δ)^{n-1}` for every `n ≥ 1`. The norms are weighted
coefficient sums over the ordered monomials with the factors `(1 + γ)^p`:
`N(F; w) = ∑_S #S (1 + γ)^{#S} ‖F_S‖ w(S)` and `ρ(F; w) = ∑_p (1 + γ)^p M p` for a bound `M p` of
`∑_{S ∋ u, #S = p} ‖F_S‖ w(S)` uniform in the generator `u`.

## Main results

* `ExteriorAlgebra.norm_connectedTree_update_update_le`: two marked elements;
* `ExteriorAlgebra.norm_connectedTree_update_le`: one marked element.

See A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
expansions*, in *Constructive Physics*, Lecture Notes in Physics 446, Springer, 1995, for the
weighted tree bounds.
-/

@[expose] public section

open Finset SimpleGraph

namespace ExteriorAlgebra

variable {X : Type*} [Fintype X] [LinearOrder X]

open scoped Matrix.Norms.L2Operator in
/-- **The connected tree functional with two marked elements.** For a covariance `G` on the
generators of one copy with `‖G‖ ≤ γ²` (`L²` operator norm), `γ ≥ 0`, a nonnegative symmetric
function `d` on the sites with the triangle inequality, a rate `ϑ₀ ≥ 0` with weighted row and
column sums `∑_z ‖G x z‖ e^{ϑ₀ d(x, z)} ≤ α`, distances `dP`, `dP'` of the sites to two supports
and `D` with `D ≤ dP x + d(x, x') + dP' x'`, weights `w_P, w_{P'} ≥ 0` with `e^{ϑ₀ dP(u)} ≤ w_P(S)`
and `e^{ϑ₀ dP'(u)} ≤ w_{P'}(S)` for the generators `u ∈ S`, and `w_δ ≥ 1` with
`e^{ϑ₀ d(u, u')} ≤ w_δ(S)` for `u, u' ∈ S`, and bounds `M_C p`, `M_V p` of
`∑_{S ∋ u, #S = p} ‖C_S‖ w_{P'}(S)` and `∑_{S ∋ u, #S = p} ‖V_S‖ w_δ(S)` for every generator `u`:
the connected tree functional of `B` at `i₀`, `C` at `j₀ ≠ i₀` and `V` at the other vertices
satisfies `|T_n| ≤ e^{-ϑ₀ D} (n - 2)! α^{n-1} N(B; w_P) ρ(C; w_{P'}) ρ(V; w_δ)^{n-2}` with
`N(B; w) = ∑_S #S (1 + γ)^{#S} ‖B_S‖ w(S)` and `ρ(F; w) = ∑_p (1 + γ)^p M p`. -/
theorem norm_connectedTree_update_update_le (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀)
    (B C V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (d : X → X → ℝ) (hd0 : ∀ x y, 0 ≤ d x y) (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z) {ϑ₀ : ℝ} (hϑ₀ : 0 ≤ ϑ₀)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (hcol : ∀ z, ∑ x, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (dP dP' : X → ℝ) (D : ℝ) (hD : ∀ x x', D ≤ dP x + d x x' + dP' x')
    (wP wP' wδ : Finset (X ×ₗ Fin 2) → ℝ) (hwP0 : ∀ S, 0 ≤ wP S) (hwP'0 : ∀ S, 0 ≤ wP' S)
    (hwδ1 : ∀ S, 1 ≤ wδ S) (hwP : ∀ S, ∀ q ∈ S, Real.exp (ϑ₀ * dP (ofLex q).1) ≤ wP S)
    (hwP' : ∀ S, ∀ q ∈ S, Real.exp (ϑ₀ * dP' (ofLex q).1) ≤ wP' S)
    (hwδ : ∀ S, ∀ q ∈ S, ∀ q' ∈ S, Real.exp (ϑ₀ * d (ofLex q).1 (ofLex q').1) ≤ wδ S)
    (MC MV : ℕ → ℝ) (hMC0 : ∀ k, 0 ≤ MC k) (hMV0 : ∀ k, 0 ≤ MV k)
    (hMC : ∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr C S‖ * wP' S ≤ MC k)
    (hMV : ∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * wδ S ≤ MV k) :
    ‖connectedTree G e (Function.update (Function.update (fun _ ↦ V) j₀ C) i₀ B)‖ ≤
      Real.exp (-(ϑ₀ * D)) * ((n - 2).factorial * α ^ (n - 1) *
        ((∑ S, (#S : ℝ) * (1 + γ) ^ #S *
            (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S‖ * wP S)) *
          ((∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MC q) *
            (∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q) ^ (n - 2)))) := by
  have hji : j₀ ≠ i₀ := hij.symm
  have hn : 2 ≤ n := by
    have h1 := i₀.isLt
    have h2 := j₀.isLt
    have h3 : (i₀ : ℕ) ≠ j₀ := fun h ↦ hij (Fin.ext h)
    omega
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ),
      F = Function.update (Function.update (fun _ ↦ V) j₀ C) i₀ B := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin n → Finset (X ×ₗ Fin 2) → ℝ,
      w = Function.update (Function.update (fun _ ↦ wδ) j₀ wP') i₀ wP := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Fin n → ℕ → ℝ,
      M = Function.update (Function.update (fun _ ↦ MV) j₀ MC) i₀
        (fun _ ↦ ∑ S, ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S‖ * wP S) :=
    ⟨_, rfl⟩
  rw [← hF]
  have hFi : F i₀ = B := by rw [hF, Function.update_self]
  have hFj : F j₀ = C := by rw [hF, Function.update_of_ne hji, Function.update_self]
  have hFv : ∀ v, v ≠ i₀ → v ≠ j₀ → F v = V := fun v h1 h2 ↦ by
    rw [hF, Function.update_of_ne h1, Function.update_of_ne h2]
  have hwi : w i₀ = wP := by rw [hw, Function.update_self]
  have hwj : w j₀ = wP' := by rw [hw, Function.update_of_ne hji, Function.update_self]
  have hwv : ∀ v, v ≠ i₀ → v ≠ j₀ → w v = wδ := fun v h1 h2 ↦ by
    rw [hw, Function.update_of_ne h1, Function.update_of_ne h2]
  have hMi : M i₀ = fun _ ↦
      ∑ S, ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S‖ * wP S := by
    rw [hM, Function.update_self]
  have hMj : M j₀ = MC := by rw [hM, Function.update_of_ne hji, Function.update_self]
  have hMv : ∀ v, v ≠ i₀ → v ≠ j₀ → M v = MV := fun v h1 h2 ↦ by
    rw [hM, Function.update_of_ne h1, Function.update_of_ne h2]
  have hw0 : ∀ v S, 0 ≤ w v S := fun v S ↦ by
    rcases eq_or_ne v i₀ with rfl | h1
    · rw [hwi]
      exact hwP0 S
    · rcases eq_or_ne v j₀ with rfl | h2
      · rw [hwj]
        exact hwP'0 S
      · rw [hwv v h1 h2]
        exact zero_le_one.trans (hwδ1 S)
  have hM0 : ∀ v k, 0 ≤ M v k := fun v k ↦ by
    rcases eq_or_ne v i₀ with rfl | h1
    · rw [hMi]
      exact sum_nonneg fun S _ ↦ mul_nonneg (norm_nonneg _) (hwP0 S)
    · rcases eq_or_ne v j₀ with rfl | h2
      · rw [hMj]
        exact hMC0 k
      · rw [hMv v h1 h2]
        exact hMV0 k
  have hMb : ∀ v u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F v) S‖ * w v S ≤ M v k := by
    intro v u k
    rcases eq_or_ne v i₀ with rfl | h1
    · rw [hFi, hwi, hMi]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun S _ _ ↦ mul_nonneg (norm_nonneg _) (hwP0 S)
    · rcases eq_or_ne v j₀ with rfl | h2
      · rw [hFj, hwj, hMj]
        exact hMC u k
      · rw [hFv v h1 h2, hwv v h1 h2, hMv v h1 h2]
        exact hMV u k
  have hW : ∀ T ∈ treesOn (univ : Finset (Fin n)), ∀ (eT : Fin #T ≃ T) (i j : Fin #T → Fin n)
      (x y : Fin #T → X) (S : Fin n → Finset (X ×ₗ Fin 2)),
      (∀ l, s(i l, j l) = (eT l : Sym2 (Fin n))) → (∀ l, toLex (x l, (0 : Fin 2)) ∈ S (i l)) →
      (∀ l, toLex (y l, (1 : Fin 2)) ∈ S (j l)) →
      1 ≤ Real.exp (-(ϑ₀ * D)) *
        ((∏ l, Real.exp (ϑ₀ * d (x l) (y l))) * ∏ v, w v (S v)) := by
    intro T hT eT i j x y S h1 h2 h3
    have hR : (ofEdges T).Reachable i₀ j₀ :=
      (mem_treesOn.1 hT).2 i₀ (mem_univ _) j₀ (mem_univ _)
    have hadj : ∀ u v, (ofEdges T).Adj u v → ∃ l, s(i l, j l) = s(u, v) := fun u v huv ↦ by
      have hm : s(u, v) ∈ T := ((fromEdgeSet_adj _).1 huv).1
      exact ⟨eT.symm ⟨s(u, v), hm⟩, by rw [h1, Equiv.apply_symm_apply]⟩
    have hd0' : ∀ a b : X ×ₗ Fin 2, 0 ≤ ϑ₀ * d (ofLex a).1 (ofLex b).1 :=
      fun a b ↦ mul_nonneg hϑ₀ (hd0 _ _)
    have hds' : ∀ a b : X ×ₗ Fin 2,
        ϑ₀ * d (ofLex a).1 (ofLex b).1 = ϑ₀ * d (ofLex b).1 (ofLex a).1 :=
      fun a b ↦ by rw [hds]
    have hdt' : ∀ a b c : X ×ₗ Fin 2, ϑ₀ * d (ofLex a).1 (ofLex c).1 ≤
        ϑ₀ * d (ofLex a).1 (ofLex b).1 + ϑ₀ * d (ofLex b).1 (ofLex c).1 := fun a b c ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hdt _ _ _) hϑ₀
    have hD' : ∀ a ∈ (S i₀ : Set (X ×ₗ Fin 2)), ∀ b ∈ (S j₀ : Set (X ×ₗ Fin 2)),
        ϑ₀ * D ≤ ϑ₀ * dP (ofLex a).1 + ϑ₀ * d (ofLex a).1 (ofLex b).1 +
          ϑ₀ * dP' (ofLex b).1 := fun a _ b _ ↦ by
      have h := mul_le_mul_of_nonneg_left (hD (ofLex a).1 (ofLex b).1) hϑ₀
      rw [mul_add, mul_add] at h
      exact h
    have hc₁ : ∀ v, v ≠ i₀ → v ≠ j₀ → 1 ≤ w v (S v) := fun v h1 h2 ↦ by
      rw [hwv v h1 h2]
      exact hwδ1 _
    have hci : ∀ a ∈ (S i₀ : Set (X ×ₗ Fin 2)), Real.exp (ϑ₀ * dP (ofLex a).1) ≤ w i₀ (S i₀) :=
      fun a ha ↦ by
        rw [hwi]
        exact hwP _ a ha
    have hcj : ∀ b ∈ (S j₀ : Set (X ×ₗ Fin 2)), Real.exp (ϑ₀ * dP' (ofLex b).1) ≤ w j₀ (S j₀) :=
      fun b hb ↦ by
        rw [hwj]
        exact hwP' _ b hb
    have hc : ∀ v, v ≠ i₀ → v ≠ j₀ → ∀ a ∈ (S v : Set (X ×ₗ Fin 2)),
        ∀ b ∈ (S v : Set (X ×ₗ Fin 2)),
          Real.exp (ϑ₀ * d (ofLex a).1 (ofLex b).1) ≤ w v (S v) := fun v h1 h2 a ha b hb ↦ by
      rw [hwv v h1 h2]
      exact hwδ _ a ha b hb
    have key : Real.exp (ϑ₀ * D) ≤ (∏ v, w v (S v)) * ∏ l, Real.exp (ϑ₀ * d (x l) (y l)) :=
      hR.exp_le_prod_mul_prod_exp hij (fun v ↦ (S v : Set (X ×ₗ Fin 2))) i j
        (fun l ↦ toLex (x l, (0 : Fin 2))) (fun l ↦ toLex (y l, (1 : Fin 2))) h2 h3 hadj
        (fun a b ↦ ϑ₀ * d (ofLex a).1 (ofLex b).1) hd0' hds' hdt'
        (fun a ↦ ϑ₀ * dP (ofLex a).1) (fun b ↦ ϑ₀ * dP' (ofLex b).1) (ϑ₀ * D) hD'
        (fun v ↦ w v (S v)) hc₁ hci hcj hc
    calc (1 : ℝ) = Real.exp (-(ϑ₀ * D)) * Real.exp (ϑ₀ * D) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ Real.exp (-(ϑ₀ * D)) * ((∏ v, w v (S v)) * ∏ l, Real.exp (ϑ₀ * d (x l) (y l))) :=
          mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = Real.exp (-(ϑ₀ * D)) * ((∏ l, Real.exp (ϑ₀ * d (x l) (y l))) * ∏ v, w v (S v)) := by
          rw [mul_comm (∏ v, w v (S v))]
  have hb := norm_connectedTree_le_mul_factorial_mul_pow_mul G hn e F hγ hα hG
    (fun x z ↦ Real.exp (ϑ₀ * d x z)) (fun _ _ ↦ (Real.exp_pos _).le) hrow hcol w hw0 i₀ M hM0
    hMb (Real.exp_pos (-(ϑ₀ * D))).le hW
  have hj : j₀ ∈ univ.erase i₀ := mem_erase.2 ⟨hji, mem_univ _⟩
  have hrest : ∀ v ∈ (univ.erase i₀).erase j₀,
      ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ (q - 1) * M v q =
        ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ (q - 1) * MV q := fun v hv ↦ by
    rw [hMv v (ne_of_mem_erase (mem_of_mem_erase hv)) (ne_of_mem_erase hv)]
  have hcard : #((univ.erase i₀).erase j₀) = n - 2 := by
    have h1 := card_erase_of_mem hj
    have h2 := card_erase_of_mem (mem_univ i₀)
    rw [card_univ, Fintype.card_fin] at h2
    omega
  have hprod : ∏ v ∈ univ.erase i₀, ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
      (1 + γ) ^ (q - 1) * M v q =
      (∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ (q - 1) * MC q) *
        (∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ (q - 1) * MV q) ^ (n - 2) := by
    rw [← mul_prod_erase _ _ hj, hMj, prod_congr rfl hrest, prod_const, hcard]
  rw [hFi, hwi, hprod] at hb
  have h1γ : (1 : ℝ) ≤ 1 + γ := by linarith
  have hγ0 : (0 : ℝ) ≤ 1 + γ := by linarith
  have hsum : ∀ m : ℕ → ℝ, (∀ k, 0 ≤ m k) →
      0 ≤ ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ (q - 1) * m q ∧
        ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ (q - 1) * m q ≤
          ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * m q := fun m hm ↦
    ⟨sum_nonneg fun q _ ↦ mul_nonneg (pow_nonneg hγ0 _) (hm q),
      sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h1γ (Nat.sub_le _ _)) (hm q)⟩
  obtain ⟨hC0, hC⟩ := hsum MC hMC0
  obtain ⟨hV0, hV⟩ := hsum MV hMV0
  have hN : ∑ S, (#S : ℝ) * (1 + γ) ^ (#S - 1) *
      (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S‖ * wP S) ≤
      ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
        (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S‖ * wP S) :=
    sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1γ (Nat.sub_le _ _)) (Nat.cast_nonneg _))
      (mul_nonneg (norm_nonneg _) (hwP0 S))
  have hN0 : 0 ≤ ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
      (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S‖ * wP S) :=
    sum_nonneg fun S _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0 _))
      (mul_nonneg (norm_nonneg _) (hwP0 S))
  refine hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hN (mul_le_mul hC (pow_le_pow_left₀ hV0 hV _) (pow_nonneg hV0 _)
      (hC0.trans hC)) (mul_nonneg hC0 (pow_nonneg hV0 _)) hN0)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα _))) (Real.exp_pos _).le)

open scoped Matrix.Norms.L2Operator in
/-- **The connected tree functional with one marked element.** For a covariance `G` on the
generators of one copy with `‖G‖ ≤ γ²` (`L²` operator norm), `γ ≥ 0`, an edge weight `E ≥ 1`
with `∑_z ‖G x z‖ E x z ≤ α` and `∑_x ‖G x z‖ E x z ≤ α`, a weight `w_δ ≥ 1` on the sets of
generators and bounds `M_V p` of `∑_{S ∋ u, #S = p} ‖V_S‖ w_δ(S)` for every generator `u`: the
connected tree functional of `A` at `i₀`, with vanishing constant coefficient, and `V` at the
other `n - 1` vertices satisfies `|T_n| ≤ (n - 2)! α^{n-1} N(A; 1) ρ(V; w_δ)^{n-1}` with
`N(A; 1) = ∑_S #S (1 + γ)^{#S} ‖A_S‖` and `ρ(V; w_δ) = ∑_p (1 + γ)^p M_V p`; for `n = 1` this
reads `|T_1(A)| ≤ N(A; 1)`. -/
theorem norm_connectedTree_update_le (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) (i₀ : Fin n)
    (A V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (E : X → X → ℝ) (hE1 : ∀ x z, 1 ≤ E x z)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * E x z ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ * E x z ≤ α)
    (wδ : Finset (X ×ₗ Fin 2) → ℝ) (hwδ1 : ∀ S, 1 ≤ wδ S) (MV : ℕ → ℝ) (hMV0 : ∀ k, 0 ≤ MV k)
    (hMV : ∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * wδ S ≤ MV k)
    (hA : (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A ∅ = 0) :
    ‖connectedTree G e (Function.update (fun _ ↦ V) i₀ A)‖ ≤
      (n - 2).factorial * α ^ (n - 1) *
        ((∑ S, (#S : ℝ) * (1 + γ) ^ #S *
            ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A S‖) *
          (∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q) ^ (n - 1)) := by
  have hn : 1 ≤ n := by
    have h1 := i₀.isLt
    omega
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ),
      F = Function.update (fun _ ↦ V) i₀ A := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin n → Finset (X ×ₗ Fin 2) → ℝ,
      w = Function.update (fun _ ↦ wδ) i₀ (fun _ ↦ 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Fin n → ℕ → ℝ,
      M = Function.update (fun _ ↦ MV) i₀
        (fun _ ↦ ∑ S, ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A S‖) := ⟨_, rfl⟩
  rw [← hF]
  have hFi : F i₀ = A := by rw [hF, Function.update_self]
  have hFv : ∀ v, v ≠ i₀ → F v = V := fun v h ↦ by rw [hF, Function.update_of_ne h]
  have hwi : w i₀ = fun _ ↦ 1 := by rw [hw, Function.update_self]
  have hwv : ∀ v, v ≠ i₀ → w v = wδ := fun v h ↦ by rw [hw, Function.update_of_ne h]
  have hMi : M i₀ = fun _ ↦ ∑ S, ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A S‖ := by
    rw [hM, Function.update_self]
  have hMv : ∀ v, v ≠ i₀ → M v = MV := fun v h ↦ by rw [hM, Function.update_of_ne h]
  have hw1 : ∀ v S, 1 ≤ w v S := fun v S ↦ by
    rcases eq_or_ne v i₀ with rfl | h
    · simp only [hwi, le_refl]
    · rw [hwv v h]
      exact hwδ1 S
  have hM0 : ∀ v k, 0 ≤ M v k := fun v k ↦ by
    rcases eq_or_ne v i₀ with rfl | h
    · rw [hMi]
      exact sum_nonneg fun S _ ↦ norm_nonneg _
    · rw [hMv v h]
      exact hMV0 k
  have hMb : ∀ v u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F v) S‖ * w v S ≤ M v k := by
    intro v u k
    rcases eq_or_ne v i₀ with rfl | h
    · rw [hFi, hwi, hMi]
      simp only [mul_one]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ ↦ norm_nonneg _
    · rw [hFv v h, hwv v h, hMv v h]
      exact hMV u k
  have hW : ∀ T ∈ treesOn (univ : Finset (Fin n)), ∀ (eT : Fin #T ≃ T) (i j : Fin #T → Fin n)
      (x y : Fin #T → X) (S : Fin n → Finset (X ×ₗ Fin 2)),
      (∀ l, s(i l, j l) = (eT l : Sym2 (Fin n))) → (∀ l, toLex (x l, (0 : Fin 2)) ∈ S (i l)) →
      (∀ l, toLex (y l, (1 : Fin 2)) ∈ S (j l)) →
      1 ≤ 1 * ((∏ l, E (x l) (y l)) * ∏ v, w v (S v)) := fun T _ eT i j x y S _ _ _ ↦ by
    rw [one_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_prod₀ fun l _ ↦ hE1 _ _)
      (one_le_prod₀ fun v _ ↦ hw1 v (S v))
  have hb := norm_connectedTree_le_mul_factorial_mul_pow_mul_one_add_pow G hn e F hγ hα hG E
    (fun x z ↦ zero_le_one.trans (hE1 x z)) hrow hcol w (fun v S ↦ zero_le_one.trans (hw1 v S))
    i₀ M hM0 hMb (by rw [hFi]; exact hA) zero_le_one hW
  have hrest : ∀ v ∈ univ.erase i₀,
      ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * M v q =
        ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q := fun v hv ↦ by
    rw [hMv v (ne_of_mem_erase hv)]
  have hcard : #(univ.erase i₀) = n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [one_mul, hFi, hwi, prod_congr rfl hrest, prod_const, hcard] at hb
  simpa only [mul_one] using hb

end ExteriorAlgebra
