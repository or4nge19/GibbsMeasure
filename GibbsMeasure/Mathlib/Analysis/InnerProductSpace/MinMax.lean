/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The Courant–Fischer min-max principle, Weyl's inequalities and Cauchy interlacing

Let `T` be a symmetric operator on a finite-dimensional inner product space `E` of dimension `n`,
with Mathlib's eigenvalues `λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{n-1}` (`LinearMap.IsSymmetric.eigenvalues`) and
eigenvector basis `vᵢ`. Then `re ⟪x, T x⟫ = ∑ᵢ λᵢ |⟪vᵢ, x⟫|²`
(`LinearMap.IsSymmetric.re_inner_apply_eq_sum`), and:

* **Courant–Fischer** (`LinearMap.IsSymmetric.eigenvalues_le_of_forall_mem`,
  `LinearMap.IsSymmetric.le_eigenvalues_of_forall_mem`, with the subspaces attaining them
  `LinearMap.IsSymmetric.exists_forall_mem_re_inner_le`,
  `LinearMap.IsSymmetric.exists_forall_mem_le_re_inner`): `λ_j` is the least `c` with
  `re ⟪x, T x⟫ ≤ c ‖x‖²` on a subspace of codimension `≤ j`, and the greatest `c` with
  `c ‖x‖² ≤ re ⟪x, T x⟫` on a subspace of dimension `> j`;
* **Loewner monotonicity** (`LinearMap.IsSymmetric.eigenvalues_le_eigenvalues`);
* **Weyl's inequality** `λ_{i+j}(S + T) ≤ λᵢ(S) + λ_j(T)`
  (`LinearMap.IsSymmetric.eigenvalues_add_le`) and the perturbation bound
  `|λ_j(S) - λ_j(T)| ≤ ‖S - T‖` (`LinearMap.IsSymmetric.abs_eigenvalues_sub_le`);
* **finite-rank interlacing**: if `S - T` has rank `≤ r`, then `λ_{j+r}(S) ≤ λ_j(T)`
  (`LinearMap.IsSymmetric.eigenvalues_le_of_finrank_range_sub_le`);
* **Cauchy interlacing** for the compression `T_K = ι† T ι` of `T` to a subspace `K` of dimension
  `m` (`ι = K.subtype`; for matrices, a principal submatrix):
  `λ_{j+(n-m)}(T) ≤ λ_j(T_K) ≤ λ_j(T)` (`LinearMap.IsSymmetric.eigenvalues_compression_le`,
  `LinearMap.IsSymmetric.le_eigenvalues_compression`).

The counting forms (`#{j | λ_j ≤ E}` as the largest dimension of a subspace on which the form is
`≤ E`) and their Loewner and finite-rank comparisons, as used for the integrated density of
states, are reformulations of these statements.

## References

* [Rajendra Bhatia, *Matrix Analysis*, Chapter III][bhatia1997]
-/

@[expose] public section

open Module Submodule Finset
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n)

section Basic

variable {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
include hT

/-- `re ⟪x, T x⟫ = ∑ᵢ λᵢ |⟪vᵢ, x⟫|²` in the eigenvector basis `vᵢ` of `T`. -/
theorem re_inner_apply_eq_sum (x : E) :
    RCLike.re ⟪x, T x⟫_𝕜 =
      ∑ i, hT.eigenvalues hn i * ‖⟪hT.eigenvectorBasis hn i, x⟫_𝕜‖ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  rw [← b.sum_inner_mul_inner, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h2 : ⟪b i, T x⟫_𝕜 = (hT.eigenvalues hn i : 𝕜) * ⟪b i, x⟫_𝕜 := by
    rw [← b.repr_apply_apply, hT.eigenvectorBasis_apply_self_apply, b.repr_apply_apply]
  rw [h2, ← inner_conj_symm, mul_left_comm, RCLike.conj_mul]
  norm_cast

/-- If `x` is orthogonal to `vᵢ` for `i > j`, then `λ_j ‖x‖² ≤ re ⟪x, T x⟫`. -/
theorem eigenvalues_mul_norm_sq_le (j : Fin n) {x : E}
    (hx : ∀ i, j < i → ⟪hT.eigenvectorBasis hn i, x⟫_𝕜 = 0) :
    hT.eigenvalues hn j * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜 := by
  rw [hT.re_inner_apply_eq_sum hn, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : j < i
  · simp [hx i hi]
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn (not_lt.1 hi)) (by positivity)

/-- If `x` is orthogonal to `vᵢ` for `i < j`, then `re ⟪x, T x⟫ ≤ λ_j ‖x‖²`. -/
theorem re_inner_le_eigenvalues_mul_norm_sq (j : Fin n) {x : E}
    (hx : ∀ i, i < j → ⟪hT.eigenvectorBasis hn i, x⟫_𝕜 = 0) :
    RCLike.re ⟪x, T x⟫_𝕜 ≤ hT.eigenvalues hn j * ‖x‖ ^ 2 := by
  rw [hT.re_inner_apply_eq_sum hn, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : i < j
  · simp [hx i hi]
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn (not_lt.1 hi)) (by positivity)

end Basic

/-- A subspace of codimension at most `j` meets every subspace of dimension `> j`. -/
theorem _root_.Submodule.exists_mem_inf_ne_zero_of_lt_finrank {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {W₁ W₂ : Submodule K V} {j : ℕ}
    (h₁ : j < finrank K W₁) (h₂ : finrank K V ≤ j + finrank K W₂) :
    ∃ x ∈ W₁, x ∈ W₂ ∧ x ≠ 0 := by
  by_contra! h
  have := finrank_add_finrank_le_of_disjoint (disjoint_def.2 h)
  omega

/-- The vectors orthogonal to `v i` for `i ∈ S` have codimension at most `#S`. -/
theorem _root_.Submodule.finrank_le_card_add_finrank_orthogonal_span_image {ι : Type*}
    (v : ι → E) (S : Finset ι) : finrank 𝕜 E ≤ #S + finrank 𝕜 (span 𝕜 (v '' S))ᗮ := by
  classical
  have h := (span 𝕜 (v '' S)).finrank_add_finrank_orthogonal
  have hS : finrank 𝕜 (span 𝕜 (v '' S)) ≤ #S := by
    have := finrank_span_finset_le_card (R := 𝕜) (S.image v)
    rw [Finset.coe_image] at this
    exact this.trans card_image_le
  omega

/-- The codimension of a preimage is at most the codimension. -/
theorem _root_.Submodule.finrank_le_add_finrank_comap {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (B : V →ₗ[K] W) {U : Submodule K W} {j : ℕ}
    (hU : finrank K W ≤ j + finrank K U) : finrank K V ≤ j + finrank K (U.comap B) := by
  have h1 := (U.mkQ ∘ₗ B).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, ker_mkQ] at h1
  have h2 := (LinearMap.range (U.mkQ ∘ₗ B)).finrank_le
  have h3 := U.finrank_quotient_add_finrank
  omega

/-- Two subspaces of codimensions at most `i` and `j` meet in codimension at most `i + j`. -/
theorem _root_.Submodule.finrank_le_add_finrank_inf {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {W₁ W₂ : Submodule K V} {i j : ℕ}
    (h₁ : finrank K V ≤ i + finrank K W₁) (h₂ : finrank K V ≤ j + finrank K W₂) :
    finrank K V ≤ i + j + finrank K ↥(W₁ ⊓ W₂) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have := (W₁ ⊔ W₂).finrank_le
  omega

section MinMax

variable {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
include hT

/-- **Courant–Fischer, upper bound**: if `re ⟪x, T x⟫ ≤ c ‖x‖²` on a subspace of codimension at
most `j`, then `λ_j ≤ c`. -/
theorem eigenvalues_le_of_forall_mem (j : Fin n) {W : Submodule 𝕜 E} {c : ℝ}
    (hW : n ≤ j + finrank 𝕜 W) (h : ∀ x ∈ W, RCLike.re ⟪x, T x⟫_𝕜 ≤ c * ‖x‖ ^ 2) :
    hT.eigenvalues hn j ≤ c := by
  classical
  set b := hT.eigenvectorBasis hn
  set S : Finset (Fin n) := {i | j < i}
  have hS : #S + (j + 1) ≤ n := by
    have : #S ≤ #(Finset.Ioi j) := card_le_card fun i hi ↦ by simpa [S] using hi
    rw [Fin.card_Ioi] at this
    omega
  have hV : (j : ℕ) < finrank 𝕜 (span 𝕜 (b '' S))ᗮ := by
    have := finrank_le_card_add_finrank_orthogonal_span_image (𝕜 := 𝕜) (⇑b) S
    omega
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_mem_inf_ne_zero_of_lt_finrank (W₂ := W) hV (by omega)
  have hx : ∀ i, j < i → ⟪b i, x⟫_𝕜 = 0 := fun i hi ↦
    inner_right_of_mem_orthogonal (subset_span (Set.mem_image_of_mem _ (by simpa [S] using hi)))
      hxV
  have := (hT.eigenvalues_mul_norm_sq_le hn j hx).trans (h x hxW)
  exact le_of_mul_le_mul_right this (by positivity)

/-- **Courant–Fischer, attained**: `re ⟪x, T x⟫ ≤ λ_j ‖x‖²` on the subspace of codimension `j`
orthogonal to the first `j` eigenvectors. -/
theorem exists_forall_mem_re_inner_le (j : Fin n) :
    ∃ W : Submodule 𝕜 E, n ≤ j + finrank 𝕜 W ∧
      ∀ x ∈ W, RCLike.re ⟪x, T x⟫_𝕜 ≤ hT.eigenvalues hn j * ‖x‖ ^ 2 := by
  classical
  set b := hT.eigenvectorBasis hn
  set S : Finset (Fin n) := {i | i < j}
  refine ⟨(span 𝕜 (b '' S))ᗮ, ?_, fun x hx ↦ hT.re_inner_le_eigenvalues_mul_norm_sq hn j
    fun i hi ↦ inner_right_of_mem_orthogonal
      (subset_span (Set.mem_image_of_mem _ (by simpa [S] using hi))) hx⟩
  have hS : #S ≤ j := by
    have : #S ≤ #(Finset.Iio j) := card_le_card fun i hi ↦ by simpa [S] using hi
    rwa [Fin.card_Iio] at this
  have := finrank_le_card_add_finrank_orthogonal_span_image (𝕜 := 𝕜) (⇑b) S
  omega

/-- **Courant–Fischer, lower bound**: if `c ‖x‖² ≤ re ⟪x, T x⟫` on a subspace of dimension
`> j`, then `c ≤ λ_j`. -/
theorem le_eigenvalues_of_forall_mem (j : Fin n) {V : Submodule 𝕜 E} {c : ℝ}
    (hV : (j : ℕ) < finrank 𝕜 V) (h : ∀ x ∈ V, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜) :
    c ≤ hT.eigenvalues hn j := by
  obtain ⟨W, hW, hTW⟩ := hT.exists_forall_mem_re_inner_le hn j
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_mem_inf_ne_zero_of_lt_finrank (W₂ := W) hV (by omega)
  exact le_of_mul_le_mul_right ((h x hxV).trans (hTW x hxW)) (by positivity)

/-- **Courant–Fischer, attained**: `λ_j ‖x‖² ≤ re ⟪x, T x⟫` on the span of the first `j + 1`
eigenvectors. -/
theorem exists_forall_mem_le_re_inner (j : Fin n) :
    ∃ V : Submodule 𝕜 E, (j : ℕ) < finrank 𝕜 V ∧
      ∀ x ∈ V, hT.eigenvalues hn j * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜 := by
  classical
  set b := hT.eigenvectorBasis hn
  set S : Finset (Fin n) := {i | j < i}
  refine ⟨(span 𝕜 (b '' S))ᗮ, ?_, fun x hx ↦ hT.eigenvalues_mul_norm_sq_le hn j
    fun i hi ↦ inner_right_of_mem_orthogonal
      (subset_span (Set.mem_image_of_mem _ (by simpa [S] using hi))) hx⟩
  have hS : #S + (j + 1) ≤ n := by
    have : #S ≤ #(Finset.Ioi j) := card_le_card fun i hi ↦ by simpa [S] using hi
    rw [Fin.card_Ioi] at this
    omega
  have := finrank_le_card_add_finrank_orthogonal_span_image (𝕜 := 𝕜) (⇑b) S
  omega

end MinMax

/-! ### Comparison theorems -/

section Comparison

variable {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
include hS hT

/-- **Loewner monotonicity**: if `S ≤ T` as quadratic forms, then `λ_j(S) ≤ λ_j(T)`. -/
theorem eigenvalues_le_eigenvalues (h : ∀ x, RCLike.re ⟪x, S x⟫_𝕜 ≤ RCLike.re ⟪x, T x⟫_𝕜)
    (j : Fin n) : hS.eigenvalues hn j ≤ hT.eigenvalues hn j := by
  obtain ⟨W, hW, hTW⟩ := hT.exists_forall_mem_re_inner_le hn j
  exact hS.eigenvalues_le_of_forall_mem hn j hW fun x hx ↦ (h x).trans (hTW x hx)

/-- **Weyl's inequality**: `λ_{i+j}(S + T) ≤ λᵢ(S) + λ_j(T)`. -/
theorem eigenvalues_add_le (i j k : Fin n) (hk : (i : ℕ) + j = k) :
    (hS.add hT).eigenvalues hn k ≤ hS.eigenvalues hn i + hT.eigenvalues hn j := by
  obtain ⟨WS, hWS, hSW⟩ := hS.exists_forall_mem_re_inner_le hn i
  obtain ⟨WT, hWT, hTW⟩ := hT.exists_forall_mem_re_inner_le hn j
  have hW : n ≤ k + finrank 𝕜 ↥(WS ⊓ WT) := by
    have := finrank_le_add_finrank_inf (K := 𝕜) (W₁ := WS) (W₂ := WT) (i := i) (j := j)
      (by omega) (by omega)
    omega
  refine (hS.add hT).eigenvalues_le_of_forall_mem hn k hW fun x hx ↦ ?_
  rw [LinearMap.add_apply, inner_add_right, map_add, add_mul]
  exact add_le_add (hSW x hx.1) (hTW x hx.2)

/-- **Weyl's perturbation bound**: `|λ_j(S) - λ_j(T)| ≤ ‖S - T‖`. -/
theorem abs_eigenvalues_sub_le (j : Fin n) :
    |hS.eigenvalues hn j - hT.eigenvalues hn j| ≤
      ‖LinearMap.toContinuousLinearMap (S - T)‖ := by
  set c := ‖LinearMap.toContinuousLinearMap (S - T)‖
  have hform : ∀ (A B : E →ₗ[𝕜] E) (x : E),
      RCLike.re ⟪x, A x⟫_𝕜 ≤ RCLike.re ⟪x, B x⟫_𝕜 +
        ‖LinearMap.toContinuousLinearMap (A - B)‖ * ‖x‖ ^ 2 := fun A B x ↦ by
    have : RCLike.re ⟪x, (A - B) x⟫_𝕜 ≤ ‖LinearMap.toContinuousLinearMap (A - B)‖ * ‖x‖ ^ 2 := by
      calc RCLike.re ⟪x, (A - B) x⟫_𝕜 ≤ ‖⟪x, (A - B) x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖x‖ * ‖(A - B) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖LinearMap.toContinuousLinearMap (A - B)‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left ((LinearMap.toContinuousLinearMap (A - B)).le_opNorm x)
              (norm_nonneg _)
        _ = _ := by ring
    rw [LinearMap.sub_apply, inner_sub_right, map_sub] at this
    linarith
  have hST : c = ‖LinearMap.toContinuousLinearMap (T - S)‖ := by
    rw [← norm_neg, ← map_neg, neg_sub]
  have h1 : hS.eigenvalues hn j ≤ hT.eigenvalues hn j + c := by
    obtain ⟨W, hW, hTW⟩ := hT.exists_forall_mem_re_inner_le hn j
    exact hS.eigenvalues_le_of_forall_mem hn j hW fun x hx ↦
      (hform S T x).trans (by rw [add_mul]; linarith [hTW x hx])
  have h2 : hT.eigenvalues hn j ≤ hS.eigenvalues hn j + c := by
    obtain ⟨W, hW, hSW⟩ := hS.exists_forall_mem_re_inner_le hn j
    exact hT.eigenvalues_le_of_forall_mem hn j hW fun x hx ↦
      (hform T S x).trans (by rw [add_mul, ← hST]; linarith [hSW x hx])
  rw [abs_le]
  constructor <;> linarith

/-- **Finite-rank interlacing**: if `S - T` has rank at most `r`, then `λ_{j+r}(S) ≤ λ_j(T)`. -/
theorem eigenvalues_le_of_finrank_range_sub_le {r : ℕ}
    (hr : finrank 𝕜 (LinearMap.range (S - T)) ≤ r) (j k : Fin n) (hk : (j : ℕ) + r = k) :
    hS.eigenvalues hn k ≤ hT.eigenvalues hn j := by
  obtain ⟨W, hW, hTW⟩ := hT.exists_forall_mem_re_inner_le hn j
  have hker : finrank 𝕜 E ≤ r + finrank 𝕜 (ker (S - T)) := by
    have := (S - T).finrank_range_add_finrank_ker
    omega
  have hW' : n ≤ k + finrank 𝕜 ↥(W ⊓ ker (S - T)) := by
    have := finrank_le_add_finrank_inf (K := 𝕜) (W₁ := W) (i := j) (by omega) hker
    omega
  refine hS.eigenvalues_le_of_forall_mem hn k hW' fun x hx ↦ ?_
  have hx' : S x = T x := sub_eq_zero.1 (mem_ker.1 hx.2)
  rw [hx']
  exact hTW x hx.1

end Comparison

/-! ### Cauchy interlacing -/

section Interlacing

variable {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (K : Submodule 𝕜 E) {m : ℕ}
  (hm : finrank 𝕜 K = m)

omit [FiniteDimensional 𝕜 E] in
theorem _root_.LinearMap.re_inner_compression_apply [FiniteDimensional 𝕜 E] (x : K) :
    RCLike.re ⟪x, (adjoint K.subtype ∘ₗ T ∘ₗ K.subtype) x⟫_𝕜 = RCLike.re ⟪(x : E), T x⟫_𝕜 := by
  rw [comp_apply, adjoint_inner_right, comp_apply, Submodule.subtype_apply]

include hT

/-- **Cauchy interlacing, upper half**: the compression of `T` to `K` has `λ_j(T_K) ≤ λ_j(T)`. -/
theorem eigenvalues_compression_le (j : Fin m) :
    (hT.adjoint_conj K.subtype).eigenvalues hm j ≤
      hT.eigenvalues hn (Fin.castLE (hm ▸ hn ▸ K.finrank_le) j) := by
  obtain ⟨V, hV, hTV⟩ := (hT.adjoint_conj K.subtype).exists_forall_mem_le_re_inner hm j
  refine hT.le_eigenvalues_of_forall_mem hn _ (V := V.map K.subtype) ?_ fun x hx ↦ ?_
  · rw [Fin.val_castLE, Submodule.finrank_map_subtype_eq]
    exact hV
  · obtain ⟨y, hy, rfl⟩ := hx
    have := hTV y hy
    rwa [LinearMap.re_inner_compression_apply K, ← K.norm_coe] at this

/-- **Cauchy interlacing, lower half**: the compression of `T` to `K` has
`λ_{j+(n-m)}(T) ≤ λ_j(T_K)`. -/
theorem le_eigenvalues_compression (j : Fin m) (k : Fin n) (hk : (j : ℕ) + (n - m) = k) :
    hT.eigenvalues hn k ≤ (hT.adjoint_conj K.subtype).eigenvalues hm j := by
  obtain ⟨W, hW, hTW⟩ := (hT.adjoint_conj K.subtype).exists_forall_mem_re_inner_le hm j
  refine hT.eigenvalues_le_of_forall_mem hn k (W := W.map K.subtype) ?_ fun x hx ↦ ?_
  · rw [Submodule.finrank_map_subtype_eq]
    have := K.finrank_le
    omega
  · obtain ⟨y, hy, rfl⟩ := hx
    have := hTW y hy
    rwa [LinearMap.re_inner_compression_apply K, ← K.norm_coe] at this

end Interlacing

end LinearMap.IsSymmetric
