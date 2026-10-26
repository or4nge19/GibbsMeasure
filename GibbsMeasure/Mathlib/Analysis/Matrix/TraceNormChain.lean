/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticNaturalNorm
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SingularValuesResolvent
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.FiniteDimension

/-!
# Traces of resolvent chains with low-rank insertions

For a square matrix `G` (a resolvent) and insertions `T_j = H_j + B_j` with `B_j` of small trace
norm, the trace of the chain `G T_0 G T_1 ⋯ G T_k` is the chain of the `H_j` up to the chains with
one `B_j`:

* `Matrix.traceNorm_prod_ofFn_sub_le` (telescoping): `‖∏ X - ∏ Y‖₁ ≤ k m^{k-1} δ` when
  `‖Xᵢ‖, ‖Yᵢ‖ ≤ m` and `‖Xᵢ - Yᵢ‖₁ ≤ δ`;
* `Matrix.norm_trace_prod_ofFn_mul_le` (Hölder): `|tr (G H_0 ⋯ G H_k)| ≤ ‖G‖_{k+1}^{k+1} ∏ ‖H_j‖`;
* `Matrix.norm_trace_prod_ofFn_mul_add_le`: the two together,
  `|tr ∏ G (H_j + B_j)| ≤ ‖G‖_{k+1}^{k+1} ∏ ‖H_j‖ + (k + 1) (g m)^k g β`.

A Schatten norm of lower order is controlled by a higher one and the dimension,
`‖T‖_p^p ≤ (dim E)^{1 - p/q} ‖T‖_q^p` for `p ≤ q`
(`LinearMap.schattenNorm_rpow_le_finrank_rpow_mul`, the power mean inequality).

These are the estimates of the fourth log-determinant derivative of the terminal Bloch operator
([TP1] eq:term-Bloch-fourth): the `H_j` are the Dirac derivatives `‖D_j‖ ≲ τ^{j-1}`, the `B_j` the
block derivatives of bounded rank.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), proof of Proposition 4.2, the bound `C_Flg`.
* Raphaël Ponge, *Schatten classes*, slides 54–56 (2025).
-/

@[expose] public section

open Finset Module


namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

theorem toEuclideanLin_mul (A B : Matrix n n 𝕜) :
    toEuclideanLin (A * B) = toEuclideanLin A * toEuclideanLin B := by
  ext x i
  simp [toEuclideanLin, mulVec_mulVec]

theorem toEuclideanLin_one : toEuclideanLin (1 : Matrix n n 𝕜) = 1 := by
  ext x i
  simp [toEuclideanLin]

theorem toEuclideanLin_list_prod (l : List (Matrix n n 𝕜)) :
    toEuclideanLin l.prod = (l.map toEuclideanLin).prod := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      exact toEuclideanLin_one
  | cons A l ih => rw [List.prod_cons, toEuclideanLin_mul, ih, List.map_cons, List.prod_cons]

theorem norm_toContinuousLinearMap_toEuclideanLin {m : Type*} [Fintype m]
    (A : Matrix m n 𝕜) : ‖LinearMap.toContinuousLinearMap (toEuclideanLin A)‖ = ‖A‖ :=
  (l2_opNorm_def A).symm

end RCLike

/-- The trace norm is bounded by rank times operator norm, independently of ambient dimension. -/
theorem traceNorm_le_rank_mul_norm (A : Matrix n n ℂ) :
    traceNorm A ≤ A.rank * ‖A‖ := by
  have h := (toEuclideanLin A).schattenNorm_rpow_le_finrank_range_mul_norm_rpow one_pos
  rw [Real.rpow_one, Real.rpow_one, norm_toContinuousLinearMap_toEuclideanLin,
    toEuclideanLin_eq_toLin_orthonormal, ← rank_eq_finrank_range_toLin] at h
  exact h

/-- `‖A B‖₁ ≤ ‖A‖ ‖B‖₁`. -/
theorem traceNorm_mul_le_norm_mul (A B : Matrix n n ℂ) :
    traceNorm (A * B) ≤ ‖A‖ * traceNorm B := by
  unfold traceNorm
  rw [toEuclideanLin_mul, Module.End.mul_eq_comp, ← norm_toContinuousLinearMap_toEuclideanLin]
  exact LinearMap.schattenNorm_comp_le_norm_mul one_pos _ _

/-- `‖A B‖₁ ≤ ‖A‖₁ ‖B‖`. -/
theorem traceNorm_mul_le_mul_norm (A B : Matrix n n ℂ) :
    traceNorm (A * B) ≤ traceNorm A * ‖B‖ := by
  unfold traceNorm
  rw [toEuclideanLin_mul, Module.End.mul_eq_comp, ← norm_toContinuousLinearMap_toEuclideanLin B]
  exact LinearMap.schattenNorm_comp_le_mul_norm one_pos _ _

/-- **Minkowski**: `‖A + B‖₁ ≤ ‖A‖₁ + ‖B‖₁`. -/
theorem traceNorm_add_le (A B : Matrix n n ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  unfold traceNorm
  rw [map_add]
  exact LinearMap.schattenNorm_add_le le_rfl _ _

/-- `|tr A| ≤ ‖A‖₁`. -/
theorem norm_trace_le_traceNorm (A : Matrix n n ℂ) : ‖A.trace‖ ≤ traceNorm A := by
  rw [← trace_toEuclideanLin]
  exact LinearMap.norm_trace_le_schattenNorm_one _

/-- `‖∏ Y‖ ≤ m^k` for factors of norm at most `m`. -/
theorem l2_opNorm_prod_ofFn_le {k : ℕ} (Y : Fin k → Matrix n n ℂ) {m : ℝ} (hm : 0 ≤ m)
    (hY : ∀ i, ‖Y i‖ ≤ m) : ‖(List.ofFn Y).prod‖ ≤ m ^ k := by
  induction k with
  | zero => simpa using l2_opNorm_one_le
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact (l2_opNorm_mul _ _).trans (mul_le_mul (hY 0) (ih _ fun i ↦ hY i.succ)
      (norm_nonneg _) hm)

/-- **Telescoping the chain**: `‖∏ X - ∏ Y‖₁ ≤ k m^{k-1} δ` when all factors have norm at most
`m` and `‖Xᵢ - Yᵢ‖₁ ≤ δ`. -/
theorem traceNorm_prod_ofFn_sub_le {k : ℕ} (X Y : Fin k → Matrix n n ℂ) {m δ : ℝ}
    (hm : 0 ≤ m) (hX : ∀ i, ‖X i‖ ≤ m) (hY : ∀ i, ‖Y i‖ ≤ m)
    (hXY : ∀ i, traceNorm (X i - Y i) ≤ δ) :
    traceNorm ((List.ofFn X).prod - (List.ofFn Y).prod) ≤ k * m ^ (k - 1) * δ := by
  induction k with
  | zero => simp [traceNorm, LinearMap.schattenNorm_zero one_ne_zero]
  | succ k ih =>
    have hδ : 0 ≤ δ := (traceNorm_nonneg _).trans (hXY 0)
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have hsplit : X 0 * (List.ofFn fun i ↦ X i.succ).prod -
        Y 0 * (List.ofFn fun i ↦ Y i.succ).prod =
        X 0 * ((List.ofFn fun i ↦ X i.succ).prod - (List.ofFn fun i ↦ Y i.succ).prod) +
          (X 0 - Y 0) * (List.ofFn fun i ↦ Y i.succ).prod := by noncomm_ring
    rw [hsplit]
    have h1 := ih (fun i ↦ X i.succ) (fun i ↦ Y i.succ) (fun i ↦ hX _) (fun i ↦ hY _)
      fun i ↦ hXY _
    have h2 := l2_opNorm_prod_ofFn_le (fun i ↦ Y i.succ) hm fun i ↦ hY _
    refine (traceNorm_add_le _ _).trans ?_
    refine (add_le_add (traceNorm_mul_le_norm_mul _ _) (traceNorm_mul_le_mul_norm _ _)).trans ?_
    have h3 : ‖X 0‖ * traceNorm ((List.ofFn fun i ↦ X i.succ).prod -
        (List.ofFn fun i ↦ Y i.succ).prod) ≤ m * (k * m ^ (k - 1) * δ) :=
      mul_le_mul (hX 0) h1 (traceNorm_nonneg _) hm
    have h4 : traceNorm (X 0 - Y 0) * ‖(List.ofFn fun i ↦ Y i.succ).prod‖ ≤ δ * m ^ k :=
      mul_le_mul (hXY 0) h2 (norm_nonneg _) hδ
    have h5 : m * (k * m ^ (k - 1) * δ) ≤ k * m ^ k * δ := by
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        nlinarith [pow_nonneg hm k]
    rw [Nat.add_sub_cancel]
    push_cast
    nlinarith

/-- **Hölder for a resolvent chain**: `|tr (G H_0 ⋯ G H_k)| ≤ ‖G‖_{k+1}^{k+1} ∏ ‖H_j‖`. -/
theorem norm_trace_prod_ofFn_mul_le {k : ℕ} (G : Matrix n n ℂ) (H : Fin (k + 1) → Matrix n n ℂ) :
    ‖(List.ofFn fun j ↦ G * H j).prod.trace‖ ≤
      (toEuclideanLin G).schattenNorm (k + 1) ^ (k + 1) * ∏ j, ‖H j‖ := by
  rw [← trace_toEuclideanLin, toEuclideanLin_list_prod, List.map_ofFn]
  have h := LinearMap.norm_trace_prod_ofFn_mul_le (toEuclideanLin G)
    (fun j ↦ toEuclideanLin (H j))
  simp only [Function.comp_def, toEuclideanLin_mul, norm_toContinuousLinearMap_toEuclideanLin]
    at h ⊢
  exact h

/-- **The resolvent chain with low-rank insertions** ([TP1] proof of Prop. 4.2, `C_Flg`): for
`‖G‖ ≤ g`, `‖H_j‖, ‖H_j + B_j‖ ≤ m` and `‖B_j‖₁ ≤ β`,
`|tr ∏_j G (H_j + B_j)| ≤ ‖G‖_{k+1}^{k+1} ∏ ‖H_j‖ + (k + 1) (g m)^k g β`. -/
theorem norm_trace_prod_ofFn_mul_add_le {k : ℕ} (G : Matrix n n ℂ)
    (H B : Fin (k + 1) → Matrix n n ℂ) {g m β : ℝ} (hg : ‖G‖ ≤ g) (hm : 0 ≤ m)
    (hH : ∀ j, ‖H j‖ ≤ m) (hHB : ∀ j, ‖H j + B j‖ ≤ m) (hB : ∀ j, traceNorm (B j) ≤ β) :
    ‖(List.ofFn fun j ↦ G * (H j + B j)).prod.trace‖ ≤
      (toEuclideanLin G).schattenNorm (k + 1) ^ (k + 1) * ∏ j, ‖H j‖ +
        (k + 1) * (g * m) ^ k * (g * β) := by
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hg
  have htel := traceNorm_prod_ofFn_sub_le (fun j ↦ G * (H j + B j)) (fun j ↦ G * H j)
    (m := g * m) (δ := g * β) (by positivity)
    (fun j ↦ (l2_opNorm_mul _ _).trans (mul_le_mul hg (hHB j) (norm_nonneg _) hg0))
    (fun j ↦ (l2_opNorm_mul _ _).trans (mul_le_mul hg (hH j) (norm_nonneg _) hg0))
    (fun j ↦ by
      rw [← mul_sub, add_sub_cancel_left]
      exact (traceNorm_mul_le_norm_mul _ _).trans (mul_le_mul hg (hB j) (traceNorm_nonneg _)
        hg0))
  have hsplit : (List.ofFn fun j ↦ G * (H j + B j)).prod.trace =
      (List.ofFn fun j ↦ G * H j).prod.trace +
        ((List.ofFn fun j ↦ G * (H j + B j)).prod - (List.ofFn fun j ↦ G * H j).prod).trace := by
    rw [trace_sub]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (norm_trace_prod_ofFn_mul_le G H)
    ((norm_trace_le_traceNorm _).trans (htel.trans (le_of_eq ?_))))
  push_cast
  rfl

/-- Mesh powers in the insertions cancel a scaled Schatten bound in a resolvent chain. -/
theorem norm_trace_prod_ofFn_mul_add_le_of_scaled {k : ℕ} (G : Matrix n n ℂ)
    (H B : Fin (k + 1) → Matrix n n ℂ) (e : Fin (k + 1) → ℕ) {τ a K g m β : ℝ}
    (ha : 0 ≤ a) (hg : ‖G‖ ≤ g) (hm : 0 ≤ m)
    (hH : ∀ j, ‖H j‖ ≤ m) (hHB : ∀ j, ‖H j + B j‖ ≤ m)
    (hB : ∀ j, traceNorm (B j) ≤ β) (hscale : ∀ j, ‖H j‖ ≤ a * τ ^ e j)
    (hS : τ ^ (∑ j, e j) * (toEuclideanLin G).schattenNorm (k + 1) ^ (k + 1) ≤ K) :
    ‖(List.ofFn fun j ↦ G * (H j + B j)).prod.trace‖ ≤
      K * a ^ (k + 1) + (k + 1) * (g * m) ^ k * (g * β) := by
  have hprod : ∏ j, ‖H j‖ ≤ a ^ (k + 1) * τ ^ (∑ j, e j) := by
    calc ∏ j, ‖H j‖ ≤ ∏ j, a * τ ^ e j :=
          prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hscale j)
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          prod_pow_eq_pow_sum]
  refine (norm_trace_prod_ofFn_mul_add_le G H B hg hm hH hHB hB).trans ?_
  refine add_le_add ?_ le_rfl
  calc (toEuclideanLin G).schattenNorm (k + 1) ^ (k + 1) * ∏ j, ‖H j‖
      ≤ (toEuclideanLin G).schattenNorm (k + 1) ^ (k + 1) *
          (a ^ (k + 1) * τ ^ (∑ j, e j)) :=
        mul_le_mul_of_nonneg_left hprod (pow_nonneg (LinearMap.schattenNorm_nonneg _) _)
    _ = (τ ^ (∑ j, e j) * (toEuclideanLin G).schattenNorm (k + 1) ^ (k + 1)) *
        a ^ (k + 1) := by ring
    _ ≤ K * a ^ (k + 1) := mul_le_mul_of_nonneg_right hS (pow_nonneg ha _)

/-- `‖X P Y‖₁ ≤ ‖X‖ ‖P‖₁ ‖Y‖`. -/
theorem traceNorm_mul_mul_le (X P Y : Matrix n n ℂ) :
    traceNorm (X * P * Y) ≤ ‖X‖ * traceNorm P * ‖Y‖ :=
  (traceNorm_mul_le_mul_norm _ _).trans (mul_le_mul_of_nonneg_right
    (traceNorm_mul_le_norm_mul _ _) (norm_nonneg _))

theorem traceNorm_sum_le {β : Type*} (s : Finset β) (X : β → Matrix n n ℂ) :
    traceNorm (∑ i ∈ s, X i) ≤ ∑ i ∈ s, traceNorm (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold traceNorm
    rw [map_zero, LinearMap.schattenNorm_zero one_ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

end Matrix
