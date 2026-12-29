/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedBound
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The series of the connected tree functionals with one or two marked elements

Two derivatives of the connected tree series `∑_n T_n(V, …, V) / n!` in two directions act
either on one element, which gives `∑_i T_n(…, A, …)` with `A` at the vertex `i`, or on two
different elements, which gives `∑_{i ≠ j} T_n(…, B, …, C, …)` with `B` at `i` and `C` at `j`.
Under the smallness condition `α ρ(V; w_δ) ≤ 1/2`, every partial sum of
`∑_n (1/n!) (∑_i |T_n(A at i)| + ∑_{i ≠ j} |T_n(B at i, C at j)|)` is at most
`2 N(A; 1) + 2 α N(B; w_P) ρ(C; w_{P'}) e^{-ϑ₀ D}`: the `n` positions and the `n (n - 1)` ordered
pairs against `n!` and the factor `(n - 2)!` of the tree bound, and `∑_m 2^{-m} ≤ 2`. The norms
are the weighted coefficient sums of `ExteriorAlgebra.norm_connectedTree_update_update_le`.

## Main results

* `ExteriorAlgebra.sum_range_inv_factorial_mul_sum_norm_connectedTree_update_le`: one marked
  element;
* `ExteriorAlgebra.sum_range_inv_factorial_mul_sum_sum_norm_connectedTree_update_update_le`: two
  marked elements;
* `ExteriorAlgebra.sum_range_inv_factorial_mul_norm_connectedTree_mixed_le`: both kinds of terms.

See A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
expansions*, in *Constructive Physics*, Lecture Notes in Physics 446, Springer, 1995, for the
convergence of the connected tree series.
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

variable {X : Type*} [Fintype X] [LinearOrder X]

open scoped Matrix.Norms.L2Operator in
/-- **The series of the connected tree functionals with one marked element.** Under the
hypotheses of `norm_connectedTree_update_le` and `α ρ(V; w_δ) ≤ 1/2` with
`ρ(V; w_δ) = ∑_p (1 + γ)^p M_V p`, every partial sum of `∑_n (1/n!) ∑_i |T_n(A at i)|`, where
`T_n(A at i)` has `A` at the vertex `i` and `V` at the others, is at most `2 N(A; 1)` with
`N(A; 1) = ∑_S #S (1 + γ)^{#S} ‖A_S‖`. -/
theorem sum_range_inv_factorial_mul_sum_norm_connectedTree_update_le (G : Matrix X X ℂ)
    (e : ∀ n, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (A V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (E : X → X → ℝ) (hE1 : ∀ x z, 1 ≤ E x z)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * E x z ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ * E x z ≤ α)
    (wδ : Finset (X ×ₗ Fin 2) → ℝ) (hwδ1 : ∀ S, 1 ≤ wδ S) (MV : ℕ → ℝ) (hMV0 : ∀ k, 0 ≤ MV k)
    (hMV : ∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * wδ S ≤ MV k)
    (hA : (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A ∅ = 0)
    (hsmall : α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q ≤ 1 / 2)
    (K : ℕ) :
    ∑ n ∈ range K, (n.factorial : ℝ)⁻¹ *
        ∑ i : Fin n, ‖connectedTree G (e n) (Function.update (fun _ ↦ V) i A)‖ ≤
      2 * ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
        ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A S‖ := by
  obtain ⟨NA, hNA⟩ : ∃ NA : ℝ, NA = ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A S‖ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ,
      ρ = ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun n ↦ (n.factorial : ℝ)⁻¹ *
      ∑ i : Fin n, ‖connectedTree G (e n) (Function.update (fun _ ↦ V) i A)‖ := ⟨_, rfl⟩
  rw [← hNA]
  rw [← hρ] at hsmall
  have hγ0 : (0 : ℝ) ≤ 1 + γ := by linarith
  have hNA0 : 0 ≤ NA := by
    rw [hNA]
    exact sum_nonneg fun S _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0 _))
      (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact sum_nonneg fun q _ ↦ mul_nonneg (pow_nonneg hγ0 _) (hMV0 q)
  have hx0 : 0 ≤ α * ρ := mul_nonneg hα hρ0
  have ht0 : ∀ n, 0 ≤ t n := fun n ↦ by
    rw [ht]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun i _ ↦ norm_nonneg _)
  have hzero : t 0 = 0 := by
    rw [ht]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun i _ ↦ i.elim0)
  have hterm : ∀ m, t (m + 1) ≤ NA * (1 / 2) ^ m := fun m ↦ by
    have hb : ∀ i : Fin (m + 1),
        ‖connectedTree G (e (m + 1)) (Function.update (fun _ ↦ V) i A)‖ ≤
          ((m - 1).factorial : ℝ) * (α * ρ) ^ m * NA := fun i ↦ by
      have h := norm_connectedTree_update_le G (e (m + 1)) i A V hγ hα hG E hE1 hrow hcol wδ
        hwδ1 MV hMV0 hMV hA
      rw [← hNA, ← hρ, show m + 1 - 2 = m - 1 by omega, Nat.add_sub_cancel] at h
      calc _ ≤ _ := h
        _ = _ := by ring
    have hsum : ∑ i : Fin (m + 1),
        ‖connectedTree G (e (m + 1)) (Function.update (fun _ ↦ V) i A)‖ ≤
          ((m + 1 : ℕ) : ℝ) * (((m - 1).factorial : ℝ) * (α * ρ) ^ m * NA) := by
      refine (sum_le_sum fun i _ ↦ hb i).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnat : (m + 1) * (m - 1).factorial ≤ (m + 1).factorial := by
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.sub_le m 1))
    have hc : ((m + 1).factorial : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * ((m - 1).factorial : ℝ)) ≤ 1 :=
      inv_mul_le_one_of_le₀ (by exact_mod_cast hnat) (Nat.cast_nonneg _)
    have hpow : (α * ρ) ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ hx0 hsmall m
    rw [ht]
    calc ((m + 1).factorial : ℝ)⁻¹ * ∑ i : Fin (m + 1),
          ‖connectedTree G (e (m + 1)) (Function.update (fun _ ↦ V) i A)‖
        ≤ ((m + 1).factorial : ℝ)⁻¹ *
            (((m + 1 : ℕ) : ℝ) * (((m - 1).factorial : ℝ) * (α * ρ) ^ m * NA)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = ((m + 1).factorial : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * ((m - 1).factorial : ℝ)) *
            ((α * ρ) ^ m * NA) := by ring
      _ ≤ 1 * ((1 / 2) ^ m * NA) :=
          mul_le_mul hc (mul_le_mul_of_nonneg_right hpow hNA0)
            (mul_nonneg (pow_nonneg hx0 _) hNA0) zero_le_one
      _ = NA * (1 / 2) ^ m := by ring
  have key : ∑ n ∈ range K, t n ≤ 2 * NA :=
    calc ∑ n ∈ range K, t n ≤ ∑ n ∈ range (K + 1), t n :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ K))
            fun n _ _ ↦ ht0 n
      _ = ∑ m ∈ range K, t (m + 1) + t 0 := sum_range_succ' _ _
      _ ≤ ∑ m ∈ range K, NA * (1 / 2) ^ m + 0 :=
          add_le_add (sum_le_sum fun m _ ↦ hterm m) hzero.le
      _ = NA * ∑ m ∈ range K, (1 / 2 : ℝ) ^ m := by rw [add_zero, mul_sum]
      _ ≤ NA * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le K) hNA0
      _ = 2 * NA := mul_comm _ _
  rw [ht] at key
  exact key

open scoped Matrix.Norms.L2Operator in
/-- **The series of the connected tree functionals with two marked elements.** Under the
hypotheses of `norm_connectedTree_update_update_le` and `α ρ(V; w_δ) ≤ 1/2` with
`ρ(V; w_δ) = ∑_p (1 + γ)^p M_V p`, every partial sum of
`∑_n (1/n!) ∑_i ∑_{j ≠ i} |T_n(B at i, C at j)|`, where `T_n(B at i, C at j)` has `B` at the
vertex `i`, `C` at the vertex `j` and `V` at the others, is at most
`2 α N(B; w_P) ρ(C; w_{P'}) e^{-ϑ₀ D}` with `N(B; w_P) = ∑_S #S (1 + γ)^{#S} ‖B_S‖ w_P(S)` and
`ρ(C; w_{P'}) = ∑_p (1 + γ)^p M_C p`. -/
theorem sum_range_inv_factorial_mul_sum_sum_norm_connectedTree_update_update_le
    (G : Matrix X X ℂ) (e : ∀ n, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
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
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * wδ S ≤ MV k)
    (hsmall : α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q ≤ 1 / 2)
    (K : ℕ) :
    ∑ n ∈ range K, (n.factorial : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ univ.erase i,
        ‖connectedTree G (e n) (Function.update (Function.update (fun _ ↦ V) j C) i B)‖ ≤
      2 * α * (∑ S, (#S : ℝ) * (1 + γ) ^ #S *
          (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S‖ * wP S)) *
        (∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MC q) *
          Real.exp (-(ϑ₀ * D)) := by
  obtain ⟨NB, hNB⟩ : ∃ NB : ℝ, NB = ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
      (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S‖ * wP S) := ⟨_, rfl⟩
  obtain ⟨ρC, hρC⟩ : ∃ ρC : ℝ,
      ρC = ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MC q := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ,
      ρ = ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = α * NB * ρC * Real.exp (-(ϑ₀ * D)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun n ↦ (n.factorial : ℝ)⁻¹ * ∑ i : Fin n,
      ∑ j ∈ univ.erase i,
        ‖connectedTree G (e n) (Function.update (Function.update (fun _ ↦ V) j C) i B)‖ :=
    ⟨_, rfl⟩
  rw [← hNB, ← hρC]
  rw [← hρ] at hsmall
  have hγ0 : (0 : ℝ) ≤ 1 + γ := by linarith
  have hNB0 : 0 ≤ NB := by
    rw [hNB]
    exact sum_nonneg fun S _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0 _))
      (mul_nonneg (norm_nonneg _) (hwP0 S))
  have hρC0 : 0 ≤ ρC := by
    rw [hρC]
    exact sum_nonneg fun q _ ↦ mul_nonneg (pow_nonneg hγ0 _) (hMC0 q)
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact sum_nonneg fun q _ ↦ mul_nonneg (pow_nonneg hγ0 _) (hMV0 q)
  have hx0 : 0 ≤ α * ρ := mul_nonneg hα hρ0
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (mul_nonneg (mul_nonneg hα hNB0) hρC0) (Real.exp_pos _).le
  have ht0 : ∀ n, 0 ≤ t n := fun n ↦ by
    rw [ht]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ norm_nonneg _)
  have hzero : t 0 = 0 := by
    rw [ht]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun i _ ↦ i.elim0)
  have hone : t (0 + 1) = 0 := by
    rw [ht]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦ ?_)
    have hi := i.isLt
    have hj' := j.isLt
    exact absurd (Fin.ext (by omega)) (ne_of_mem_erase hj)
  have hterm : ∀ m, t (m + 1 + 1) ≤ Y * (1 / 2) ^ m := fun m ↦ by
    have hb : ∀ i j : Fin (m + 1 + 1), i ≠ j →
        ‖connectedTree G (e (m + 1 + 1))
          (Function.update (Function.update (fun _ ↦ V) j C) i B)‖ ≤
          (m.factorial : ℝ) * (Y * (α * ρ) ^ m) := fun i j hij ↦ by
      have h := norm_connectedTree_update_update_le G (e (m + 1 + 1)) hij B C V hγ hα hG d hd0
        hds hdt hϑ₀ hrow hcol dP dP' D hD wP wP' wδ hwP0 hwP'0 hwδ1 hwP hwP' hwδ MC MV hMC0
        hMV0 hMC hMV
      rw [← hNB, ← hρC, ← hρ, show m + 1 + 1 - 2 = m by omega,
        show m + 1 + 1 - 1 = m + 1 by omega] at h
      calc _ ≤ _ := h
        _ = _ := by
          rw [hY]
          ring
    have hin : ∀ i : Fin (m + 1 + 1), ∑ j ∈ univ.erase i,
        ‖connectedTree G (e (m + 1 + 1))
          (Function.update (Function.update (fun _ ↦ V) j C) i B)‖ ≤
          ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (Y * (α * ρ) ^ m)) := fun i ↦ by
      refine (sum_le_sum fun j hj ↦ hb i j (ne_of_mem_erase hj).symm).trans (le_of_eq ?_)
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, nsmul_eq_mul]
    have hsum : ∑ i : Fin (m + 1 + 1), ∑ j ∈ univ.erase i,
        ‖connectedTree G (e (m + 1 + 1))
          (Function.update (Function.update (fun _ ↦ V) j C) i B)‖ ≤
          ((m + 1 + 1 : ℕ) : ℝ) *
            (((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (Y * (α * ρ) ^ m))) := by
      refine (sum_le_sum fun i _ ↦ hin i).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnat : (m + 1 + 1) * ((m + 1) * m.factorial) = (m + 1 + 1).factorial := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    have hc : ((m + 1 + 1).factorial : ℝ)⁻¹ *
        (((m + 1 + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) ≤ 1 :=
      inv_mul_le_one_of_le₀ (by exact_mod_cast hnat.le) (Nat.cast_nonneg _)
    have hpow : (α * ρ) ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ hx0 hsmall m
    rw [ht]
    calc ((m + 1 + 1).factorial : ℝ)⁻¹ * ∑ i : Fin (m + 1 + 1), ∑ j ∈ univ.erase i,
          ‖connectedTree G (e (m + 1 + 1))
            (Function.update (Function.update (fun _ ↦ V) j C) i B)‖
        ≤ ((m + 1 + 1).factorial : ℝ)⁻¹ * (((m + 1 + 1 : ℕ) : ℝ) *
            (((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (Y * (α * ρ) ^ m)))) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = ((m + 1 + 1).factorial : ℝ)⁻¹ *
            (((m + 1 + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) *
              (Y * (α * ρ) ^ m) := by ring
      _ ≤ 1 * (Y * (1 / 2) ^ m) :=
          mul_le_mul hc (mul_le_mul_of_nonneg_left hpow hY0)
            (mul_nonneg hY0 (pow_nonneg hx0 _)) zero_le_one
      _ = Y * (1 / 2) ^ m := one_mul _
  have key : ∑ n ∈ range K, t n ≤ 2 * Y :=
    calc ∑ n ∈ range K, t n ≤ ∑ n ∈ range (K + 1 + 1), t n :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun n _ _ ↦ ht0 n
      _ = ∑ m ∈ range K, t (m + 1 + 1) + t (0 + 1) + t 0 := by
          rw [sum_range_succ', sum_range_succ']
      _ ≤ ∑ m ∈ range K, Y * (1 / 2) ^ m + 0 + 0 :=
          add_le_add (add_le_add (sum_le_sum fun m _ ↦ hterm m) hone.le) hzero.le
      _ = Y * ∑ m ∈ range K, (1 / 2 : ℝ) ^ m := by rw [add_zero, add_zero, mul_sum]
      _ ≤ Y * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le K) hY0
      _ = 2 * Y := mul_comm _ _
  rw [ht, hY] at key
  exact key.trans (le_of_eq (by ring))

open scoped Matrix.Norms.L2Operator in
/-- **The terms of a mixed second derivative of the connected tree series.** Under the hypotheses
of `norm_connectedTree_update_update_le`, a vanishing constant coefficient of `A` and
`α ρ(V; w_δ) ≤ 1/2` with `ρ(V; w_δ) = ∑_p (1 + γ)^p M_V p`, every partial sum of
`∑_n (1/n!) (∑_i |T_n(A at i)| + ∑_i ∑_{j ≠ i} |T_n(B at i, C at j)|)` is at most
`2 N(A; 1) + 2 α N(B; w_P) ρ(C; w_{P'}) e^{-ϑ₀ D}` with `N(A; 1) = ∑_S #S (1 + γ)^{#S} ‖A_S‖`,
`N(B; w_P) = ∑_S #S (1 + γ)^{#S} ‖B_S‖ w_P(S)` and `ρ(C; w_{P'}) = ∑_p (1 + γ)^p M_C p`. -/
theorem sum_range_inv_factorial_mul_norm_connectedTree_mixed_le (G : Matrix X X ℂ)
    (e : ∀ n, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (A B C V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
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
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * wδ S ≤ MV k)
    (hA : (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A ∅ = 0)
    (hsmall : α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q ≤ 1 / 2)
    (K : ℕ) :
    ∑ n ∈ range K, (n.factorial : ℝ)⁻¹ *
        (∑ i : Fin n, ‖connectedTree G (e n) (Function.update (fun _ ↦ V) i A)‖ +
          ∑ i : Fin n, ∑ j ∈ univ.erase i,
            ‖connectedTree G (e n) (Function.update (Function.update (fun _ ↦ V) j C) i B)‖) ≤
      2 * ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
          ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A S‖ +
        2 * α * (∑ S, (#S : ℝ) * (1 + γ) ^ #S *
            (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S‖ * wP S)) *
          (∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MC q) *
            Real.exp (-(ϑ₀ * D)) := by
  have h1 := sum_range_inv_factorial_mul_sum_norm_connectedTree_update_le G e A V hγ hα hG
    (fun x z ↦ Real.exp (ϑ₀ * d x z)) (fun x z ↦ Real.one_le_exp (mul_nonneg hϑ₀ (hd0 x z)))
    hrow hcol wδ hwδ1 MV hMV0 hMV hA hsmall K
  have h2 := sum_range_inv_factorial_mul_sum_sum_norm_connectedTree_update_update_le G e B C V
    hγ hα hG d hd0 hds hdt hϑ₀ hrow hcol dP dP' D hD wP wP' wδ hwP0 hwP'0 hwδ1 hwP hwP' hwδ MC
    MV hMC0 hMV0 hMC hMV hsmall K
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun n _ ↦ mul_add _ _ _

end ExteriorAlgebra
