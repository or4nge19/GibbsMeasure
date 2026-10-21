/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Min-max for singular values; products, sums, adjoints and Horn's inequality

For a linear map `T : E →ₗ[𝕜] F` between finite-dimensional inner product spaces, Mathlib's
`LinearMap.singularValues` are the square roots of the eigenvalues of `T† T`, in decreasing order.
Write `vᵢ` for the eigenvector basis of `T† T`. Then

  `‖T x‖² = ∑ᵢ sᵢ(T)² |⟪vᵢ, x⟫|²`   (`LinearMap.norm_apply_sq_eq_sum`),

and the **Courant–Fischer min-max principle** follows (`LinearMap.singularValues_le_of_forall_mem`,
`LinearMap.exists_forall_mem_norm_apply_le`, `LinearMap.le_singularValues_of_forall_mem`):
`s_j(T)` is the least `c ≥ 0` with `‖T x‖ ≤ c ‖x‖` on some subspace of codimension `≤ j`. In the
approximation-number form, `s_j(T)` is the distance from `T` to the maps of rank `≤ j`
(`LinearMap.singularValues_le_norm_sub`, `LinearMap.exists_norm_sub_eq_singularValues`).

## Main results

* `LinearMap.singularValues_zero_eq_norm`: `s₀(T) = ‖T‖`.
* `LinearMap.singularValues_add_le` (**Weyl**): `s_{i+j}(S + T) ≤ sᵢ(S) + s_j(T)`.
* `LinearMap.singularValues_comp_add_le` (**Weyl**): `s_{i+j}(A ∘ B) ≤ sᵢ(A) s_j(B)`; in particular
  `s_j(A ∘ B) ≤ ‖A‖ s_j(B)` and `s_j(A ∘ B) ≤ s_j(A) ‖B‖`
  (`LinearMap.singularValues_comp_le_norm_mul`, `LinearMap.singularValues_comp_le_mul_norm`).
* `LinearMap.singularValues_adjoint`: `T†` and `T` have the same singular values.
* `LinearMap.singularValues_smul`: `s_j(c • T) = ‖c‖ s_j(T)`.
* `LinearMap.prod_singularValues_comp_le` (**Horn**):
  `∏_{i<k} sᵢ(A ∘ B) ≤ ∏_{i<k} sᵢ(A) · ∏_{i<k} sᵢ(B)`, from `LinearMap.normDet_comp` on the span
  of the top `k` right singular vectors (`LinearMap.normDet_comp_topSubspace`).

## References

* [Rajendra Bhatia, *Matrix Analysis*, Chapter III][bhatia1997]
* Raphaël Ponge, *Schatten classes*, slides 3–9 (2025).
-/

@[expose] public section

open Module Submodule Finset
open scoped InnerProductSpace

/-- The vectors orthogonal to `v i` for `i ∈ S` have codimension at most `#S`. -/
theorem Submodule.finrank_le_card_add_finrank_orthogonal_span_image {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (v : ι → E)
    (S : Finset ι) : finrank 𝕜 E ≤ #S + finrank 𝕜 (span 𝕜 (v '' S))ᗮ := by
  classical
  have h := (span 𝕜 (v '' S)).finrank_add_finrank_orthogonal
  have hS : finrank 𝕜 (span 𝕜 (v '' S)) ≤ #S := by
    have := finrank_span_finset_le_card (R := 𝕜) (S.image v)
    rw [Finset.coe_image] at this
    exact this.trans card_image_le
  omega

/-- A subspace of codimension at most `j` meets every subspace of dimension `> j`. -/
theorem Submodule.exists_mem_inf_ne_zero_of_lt_finrank {K E : Type*} [DivisionRing K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {V W : Submodule K E} {j : ℕ}
    (hV : j < finrank K V) (hW : finrank K E ≤ j + finrank K W) :
    ∃ x ∈ V, x ∈ W ∧ x ≠ 0 := by
  by_contra! h
  have := finrank_add_finrank_le_of_disjoint (disjoint_def.2 h)
  omega

/-- The codimension of a preimage is at most the codimension. -/
theorem Submodule.finrank_le_add_finrank_comap {K E F : Type*} [DivisionRing K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (B : E →ₗ[K] F) {W : Submodule K F} {j : ℕ} (hW : finrank K F ≤ j + finrank K W) :
    finrank K E ≤ j + finrank K (W.comap B) := by
  have h1 := (W.mkQ ∘ₗ B).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, ker_mkQ] at h1
  have h2 := (LinearMap.range (W.mkQ ∘ₗ B)).finrank_le
  have h3 := W.finrank_quotient_add_finrank
  omega

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-! ### The singular value decomposition of `‖T x‖²` -/

section SVD

variable (T : E →ₗ[𝕜] F)

/-- `‖T x‖² = ∑ᵢ sᵢ(T)² |⟪vᵢ, x⟫|²`, where `vᵢ` is the eigenvector basis of `T† T`. -/
theorem norm_apply_sq_eq_sum (x : E) :
    ‖T x‖ ^ 2 = ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2 *
      ‖⟪T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i, x⟫_𝕜‖ ^ 2 := by
  set hT := T.isSymmetric_adjoint_comp_self
  set b := hT.eigenvectorBasis rfl
  have h1 : (‖T x‖ ^ 2 : ℝ) = RCLike.re ⟪x, (adjoint T ∘ₗ T) x⟫_𝕜 := by
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq]
  rw [h1, ← b.sum_inner_mul_inner, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h2 : ⟪b i, (adjoint T ∘ₗ T) x⟫_𝕜 = (hT.eigenvalues rfl i : 𝕜) * ⟪b i, x⟫_𝕜 := by
    rw [← b.repr_apply_apply, hT.eigenvectorBasis_apply_self_apply, b.repr_apply_apply]
  rw [h2, T.sq_singularValues_fin rfl i, ← inner_conj_symm, mul_left_comm, RCLike.conj_mul]
  norm_cast

/-- The images `T vᵢ` of the right singular vectors are orthogonal, with `‖T vᵢ‖ = sᵢ(T)`. -/
theorem inner_apply_eigenvectorBasis (i j : Fin (finrank 𝕜 E)) :
    ⟪T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i),
      T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl j)⟫_𝕜 =
      if i = j then ((T.singularValues i ^ 2 : ℝ) : 𝕜) else 0 := by
  set hT := T.isSymmetric_adjoint_comp_self
  set b := hT.eigenvectorBasis rfl
  rw [← adjoint_inner_right, ← comp_apply, hT.apply_eigenvectorBasis, inner_smul_right,
    orthonormal_iff_ite.1 b.orthonormal, T.sq_singularValues_fin rfl]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- If `x` is orthogonal to `vᵢ` for `i > j`, then `s_j(T) ‖x‖ ≤ ‖T x‖`. -/
theorem singularValues_mul_norm_le_norm_apply {j : ℕ} {x : E}
    (hx : ∀ i : Fin (finrank 𝕜 E), j < i →
      ⟪T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i, x⟫_𝕜 = 0) :
    T.singularValues j * ‖x‖ ≤ ‖T x‖ := by
  refine (pow_le_pow_iff_left₀ (mul_nonneg (T.singularValues_nonneg j) (norm_nonneg x))
    (norm_nonneg _) two_ne_zero).1 ?_
  rw [T.norm_apply_sq_eq_sum, mul_pow,
    ← (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).sum_sq_norm_inner_right x, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : j < i
  · simp [hx i hi]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg j)
      (T.singularValues_antitone (not_lt.1 hi)) 2) (by positivity)

/-- If `x` is orthogonal to `vᵢ` for `i < j`, then `‖T x‖ ≤ s_j(T) ‖x‖`. -/
theorem norm_apply_le_singularValues_mul_norm {j : ℕ} {x : E}
    (hx : ∀ i : Fin (finrank 𝕜 E), (i : ℕ) < j →
      ⟪T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i, x⟫_𝕜 = 0) :
    ‖T x‖ ≤ T.singularValues j * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (T.singularValues_nonneg j) (norm_nonneg x)) two_ne_zero).1 ?_
  rw [T.norm_apply_sq_eq_sum, mul_pow,
    ← (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).sum_sq_norm_inner_right x, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < j
  · simp [hx i hi]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg i)
      (T.singularValues_antitone (not_lt.1 hi)) 2) (by positivity)

end SVD

/-! ### The min-max principle -/

section MinMax

variable (T : E →ₗ[𝕜] F)

/-- **Courant–Fischer, upper bound**: if `‖T x‖ ≤ c ‖x‖` on a subspace of codimension at most `j`,
then `s_j(T) ≤ c`. -/
theorem singularValues_le_of_forall_mem {W : Submodule 𝕜 E} {j : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hW : finrank 𝕜 E ≤ j + finrank 𝕜 W) (h : ∀ x ∈ W, ‖T x‖ ≤ c * ‖x‖) :
    T.singularValues j ≤ c := by
  classical
  by_cases! hj : finrank 𝕜 E ≤ j
  · rw [T.singularValues_of_finrank_le hj]
    exact hc
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  set S : Finset (Fin (finrank 𝕜 E)) := {i | j < (i : ℕ)}
  have hS : #S + (j + 1) ≤ finrank 𝕜 E := by
    have : #S ≤ #(Finset.range (finrank 𝕜 E) \ Finset.range (j + 1)) := by
      refine card_le_card_of_injOn (fun i ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun _ _ _ _ ↦ Fin.ext)
      simp only [S, mem_univ, true_and, coe_filter] at hi
      simp [i.2, Nat.succ_le_of_lt hi]
    rw [card_sdiff_of_subset (Finset.range_subset_range.2 (by omega)), Finset.card_range,
      Finset.card_range] at this
    omega
  have hV : j < finrank 𝕜 (span 𝕜 (b '' S))ᗮ := by
    have := finrank_le_card_add_finrank_orthogonal_span_image (𝕜 := 𝕜) (⇑b) S
    omega
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_mem_inf_ne_zero_of_lt_finrank hV hW
  have hx : ∀ i : Fin (finrank 𝕜 E), j < i → ⟪b i, x⟫_𝕜 = 0 := fun i hi ↦
    inner_right_of_mem_orthogonal (subset_span (Set.mem_image_of_mem _ (by simpa [S] using hi))) hxV
  have := (T.singularValues_mul_norm_le_norm_apply hx).trans (h x hxW)
  exact le_of_mul_le_mul_right this (norm_pos_iff.2 hx0)

/-- **Courant–Fischer, attained**: `‖T x‖ ≤ s_j(T) ‖x‖` on the subspace of codimension at most `j`
orthogonal to the first `j` right singular vectors. -/
theorem exists_forall_mem_norm_apply_le (j : ℕ) :
    ∃ W : Submodule 𝕜 E, finrank 𝕜 E ≤ j + finrank 𝕜 W ∧
      ∀ x ∈ W, ‖T x‖ ≤ T.singularValues j * ‖x‖ := by
  classical
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  set S : Finset (Fin (finrank 𝕜 E)) := {i | (i : ℕ) < j}
  refine ⟨(span 𝕜 (b '' S))ᗮ, ?_, fun x hx ↦ T.norm_apply_le_singularValues_mul_norm fun i hi ↦
    inner_right_of_mem_orthogonal (subset_span (Set.mem_image_of_mem _ (by simpa [S] using hi))) hx⟩
  have hS : #S ≤ j := by
    have : #S ≤ #(Finset.range j) :=
      card_le_card_of_injOn (fun i ↦ (i : ℕ)) (fun i hi ↦ by simpa [S] using hi)
        (fun _ _ _ _ ↦ Fin.ext)
    simpa using this
  have := finrank_le_card_add_finrank_orthogonal_span_image (𝕜 := 𝕜) (⇑b) S
  omega

/-- **Courant–Fischer, lower bound**: if `c ‖x‖ ≤ ‖T x‖` on a subspace of dimension `> j`, then
`c ≤ s_j(T)`. -/
theorem le_singularValues_of_forall_mem {V : Submodule 𝕜 E} {j : ℕ} {c : ℝ}
    (hV : j < finrank 𝕜 V) (h : ∀ x ∈ V, c * ‖x‖ ≤ ‖T x‖) : c ≤ T.singularValues j := by
  obtain ⟨W, hW, hTW⟩ := T.exists_forall_mem_norm_apply_le j
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_mem_inf_ne_zero_of_lt_finrank hV hW
  exact le_of_mul_le_mul_right ((h x hxV).trans (hTW x hxW)) (norm_pos_iff.2 hx0)

/-- `s₀(T)` is the operator norm of `T`. -/
theorem singularValues_zero_eq_norm :
    T.singularValues 0 = ‖LinearMap.toContinuousLinearMap T‖ := by
  refine le_antisymm (T.singularValues_le_of_forall_mem (W := ⊤) (norm_nonneg _) (by simp)
    fun x _ ↦ (LinearMap.toContinuousLinearMap T).le_opNorm x) ?_
  obtain ⟨W, hW, hTW⟩ := T.exists_forall_mem_norm_apply_le 0
  have hW : W = ⊤ := eq_top_of_finrank_eq (le_antisymm (finrank_le W) (by omega))
  exact ContinuousLinearMap.opNorm_le_bound _ (T.singularValues_nonneg 0) fun x ↦ by
    simpa using hTW x (hW ▸ mem_top)

/-- If `‖T x‖ ≤ c ‖x‖` for all `x`, then every singular value of `T` is at most `c`. -/
theorem singularValues_le_of_forall {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖T x‖ ≤ c * ‖x‖) (j : ℕ) :
    T.singularValues j ≤ c :=
  T.singularValues_le_of_forall_mem (W := ⊤) hc (by simp) fun x _ ↦ h x

/-- **Eckart–Young**: the singular values bound the distance to every map of rank at most `j`. -/
theorem singularValues_le_norm_sub {R : E →ₗ[𝕜] F} {j : ℕ} (hR : finrank 𝕜 R.range ≤ j) :
    T.singularValues j ≤ ‖LinearMap.toContinuousLinearMap (T - R)‖ := by
  refine T.singularValues_le_of_forall_mem (W := ker R) (norm_nonneg _) ?_ fun x hx ↦ ?_
  · have := R.finrank_range_add_finrank_ker
    omega
  · have := (LinearMap.toContinuousLinearMap (T - R)).le_opNorm x
    simpa [mem_ker.1 hx] using this

/-- **Eckart–Young, attained**: `s_j(T)` is the distance from `T` to some map of rank at most `j`,
namely `T` composed with the projection onto the first `j` right singular vectors. -/
theorem exists_norm_sub_eq_singularValues (j : ℕ) :
    ∃ R : E →ₗ[𝕜] F, finrank 𝕜 R.range ≤ j ∧
      ‖LinearMap.toContinuousLinearMap (T - R)‖ = T.singularValues j := by
  obtain ⟨W, hW, hTW⟩ := T.exists_forall_mem_norm_apply_le j
  set P : E →ₗ[𝕜] E := (W.starProjection : E →L[𝕜] E).toLinearMap
  have hR : finrank 𝕜 (LinearMap.range (T - T ∘ₗ P)) ≤ j := by
    have hrange : LinearMap.range (T - T ∘ₗ P) ≤ Wᗮ.map T := by
      rintro _ ⟨x, rfl⟩
      exact ⟨x - P x, W.sub_starProjection_mem_orthogonal x, by simp [P]⟩
    have := (Submodule.finrank_mono hrange).trans (Submodule.finrank_map_le T Wᗮ)
    have := W.finrank_add_finrank_orthogonal
    omega
  refine ⟨T - T ∘ₗ P, hR, le_antisymm ?_ (T.singularValues_le_norm_sub hR)⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (T.singularValues_nonneg j) fun x ↦ ?_
  simp only [coe_toContinuousLinearMap', sub_sub_cancel, comp_apply, P,
    ContinuousLinearMap.coe_coe]
  exact (hTW _ (W.starProjection_apply_mem x)).trans (mul_le_mul_of_nonneg_left
    (W.norm_starProjection_apply_le x) (T.singularValues_nonneg j))

end MinMax

/-! ### Weyl's inequalities -/

section Weyl

/-- **Weyl's inequality** for sums: `s_{i+j}(S + T) ≤ sᵢ(S) + s_j(T)`. -/
theorem singularValues_add_le (S T : E →ₗ[𝕜] F) (i j : ℕ) :
    (S + T).singularValues (i + j) ≤ S.singularValues i + T.singularValues j := by
  obtain ⟨WS, hWS, hS⟩ := S.exists_forall_mem_norm_apply_le i
  obtain ⟨WT, hWT, hT⟩ := T.exists_forall_mem_norm_apply_le j
  refine (S + T).singularValues_le_of_forall_mem (W := WS ⊓ WT)
    (add_nonneg (S.singularValues_nonneg i) (T.singularValues_nonneg j)) ?_ fun x hx ↦ ?_
  · have := Submodule.finrank_sup_add_finrank_inf_eq WS WT
    have := (WS ⊔ WT).finrank_le
    omega
  · rw [add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hS x hx.1) (hT x hx.2))

/-- **Weyl's inequality** for products: `s_{i+j}(A ∘ B) ≤ sᵢ(A) s_j(B)`. -/
theorem singularValues_comp_add_le (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) (i j : ℕ) :
    (A ∘ₗ B).singularValues (i + j) ≤ A.singularValues i * B.singularValues j := by
  obtain ⟨WA, hWA, hA⟩ := A.exists_forall_mem_norm_apply_le i
  obtain ⟨WB, hWB, hB⟩ := B.exists_forall_mem_norm_apply_le j
  have hWA' := finrank_le_add_finrank_comap B hWA
  refine (A ∘ₗ B).singularValues_le_of_forall_mem (W := WA.comap B ⊓ WB)
    (mul_nonneg (A.singularValues_nonneg i) (B.singularValues_nonneg j)) ?_ fun x hx ↦ ?_
  · have := Submodule.finrank_sup_add_finrank_inf_eq (WA.comap B) WB
    have := (WA.comap B ⊔ WB).finrank_le
    omega
  · rw [comp_apply, mul_assoc]
    exact (hA _ hx.1).trans (mul_le_mul_of_nonneg_left (hB x hx.2) (A.singularValues_nonneg i))

/-- If `‖A y‖ ≤ c ‖y‖` for all `y`, then `s_j(A ∘ B) ≤ c s_j(B)`. -/
theorem singularValues_comp_le_of_forall {A : F →ₗ[𝕜] G} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ y, ‖A y‖ ≤ c * ‖y‖) (B : E →ₗ[𝕜] F) (j : ℕ) :
    (A ∘ₗ B).singularValues j ≤ c * B.singularValues j := by
  simpa using (singularValues_comp_add_le A B 0 j).trans (mul_le_mul_of_nonneg_right
    (A.singularValues_le_of_forall hc hA 0) (B.singularValues_nonneg j))

/-- If `‖B x‖ ≤ c ‖x‖` for all `x`, then `s_j(A ∘ B) ≤ s_j(A) c`. -/
theorem singularValues_comp_le_mul_of_forall (A : F →ₗ[𝕜] G) {B : E →ₗ[𝕜] F} {c : ℝ}
    (hc : 0 ≤ c) (hB : ∀ x, ‖B x‖ ≤ c * ‖x‖) (j : ℕ) :
    (A ∘ₗ B).singularValues j ≤ A.singularValues j * c := by
  simpa using (singularValues_comp_add_le A B j 0).trans (mul_le_mul_of_nonneg_left
    (B.singularValues_le_of_forall hc hB 0) (A.singularValues_nonneg j))

/-- `s_j(A ∘ B) ≤ ‖A‖ s_j(B)`. -/
theorem singularValues_comp_le_norm_mul (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) (j : ℕ) :
    (A ∘ₗ B).singularValues j ≤ ‖LinearMap.toContinuousLinearMap A‖ * B.singularValues j :=
  singularValues_comp_le_of_forall (norm_nonneg _) (LinearMap.toContinuousLinearMap A).le_opNorm
    B j

/-- `s_j(A ∘ B) ≤ s_j(A) ‖B‖`. -/
theorem singularValues_comp_le_mul_norm (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) (j : ℕ) :
    (A ∘ₗ B).singularValues j ≤ A.singularValues j * ‖LinearMap.toContinuousLinearMap B‖ :=
  A.singularValues_comp_le_mul_of_forall (norm_nonneg _)
    (LinearMap.toContinuousLinearMap B).le_opNorm j

/-- **Lipschitz continuity** of each singular value: `|s_j(S) - s_j(T)| ≤ ‖S - T‖`. -/
theorem abs_singularValues_sub_le (S T : E →ₗ[𝕜] F) (j : ℕ) :
    |S.singularValues j - T.singularValues j| ≤ ‖LinearMap.toContinuousLinearMap (S - T)‖ := by
  have h1 := singularValues_add_le (S - T) T 0 j
  have h2 := singularValues_add_le (T - S) S 0 j
  rw [sub_add_cancel, zero_add, singularValues_zero_eq_norm] at h1 h2
  have : ‖LinearMap.toContinuousLinearMap (T - S)‖ = ‖LinearMap.toContinuousLinearMap (S - T)‖ :=
    by rw [← norm_neg, ← map_neg, neg_sub]
  rw [abs_le]
  constructor <;> linarith

end Weyl

/-! ### Adjoints and scalar multiples -/

section Adjoint

variable (T : E →ₗ[𝕜] F)

theorem singularValues_adjoint_le (j : ℕ) : (adjoint T).singularValues j ≤ T.singularValues j := by
  classical
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  set S : Finset (Fin (finrank 𝕜 E)) := {i | (i : ℕ) < j}
  set K := span 𝕜 (b '' S)
  refine (adjoint T).singularValues_le_of_forall_mem (W := (K.map T)ᗮ) (T.singularValues_nonneg j)
    ?_ fun y hy ↦ ?_
  · have h1 := (K.map T).finrank_add_finrank_orthogonal
    have h2 : finrank 𝕜 K ≤ #S := by
      have := finrank_span_finset_le_card (R := 𝕜) (S.image b)
      rw [Finset.coe_image] at this
      exact this.trans card_image_le
    have h3 : #S ≤ j := by simp [S, Fin.card_filter_val_lt]
    have h4 := finrank_map_le T K
    omega
  · set z := adjoint T y
    have hz : ∀ i : Fin (finrank 𝕜 E), (i : ℕ) < j → ⟪b i, z⟫_𝕜 = 0 := fun i hi ↦ by
      rw [adjoint_inner_right]
      exact inner_right_of_mem_orthogonal
        (mem_map_of_mem (subset_span (Set.mem_image_of_mem _ (by simpa [S] using hi)))) hy
    have h1 := T.norm_apply_le_singularValues_mul_norm hz
    have h2 : ‖z‖ ^ 2 ≤ ‖y‖ * ‖T z‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), adjoint_inner_left]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    rcases (norm_nonneg z).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (T.singularValues_nonneg j) (norm_nonneg y)
    · refine le_of_mul_le_mul_left ?_ hpos
      calc ‖z‖ * ‖z‖ = ‖z‖ ^ 2 := (sq _).symm
        _ ≤ ‖y‖ * (T.singularValues j * ‖z‖) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg y))
        _ = ‖z‖ * (T.singularValues j * ‖y‖) := by ring

/-- A linear map and its adjoint have the same singular values. -/
@[simp]
theorem singularValues_adjoint : (adjoint T).singularValues = T.singularValues := by
  ext j
  refine le_antisymm (T.singularValues_adjoint_le j) ?_
  simpa using (adjoint T).singularValues_adjoint_le j

/-- `s_j(c • T) = ‖c‖ s_j(T)`. -/
@[simp]
theorem singularValues_smul (c : 𝕜) (j : ℕ) :
    (c • T).singularValues j = ‖c‖ * T.singularValues j := by
  have key : ∀ (c : 𝕜) (T : E →ₗ[𝕜] F), (c • T).singularValues j ≤ ‖c‖ * T.singularValues j :=
    fun c T ↦ by
      have e : (c • LinearMap.id) ∘ₗ T = c • T := by rw [LinearMap.smul_comp, LinearMap.id_comp]
      rw [← e]
      exact singularValues_comp_le_of_forall (A := c • LinearMap.id) (norm_nonneg c)
        (fun y ↦ by simp [norm_smul]) T j
  refine le_antisymm (key c T) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have := key c⁻¹ (c • T)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at this
    rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hc)] at this

end Adjoint

/-! ### Horn's inequality -/

section Horn

variable (T : E →ₗ[𝕜] F)

/-- On a subspace `X`, `T` has norm determinant at most `∏_{i < dim X} sᵢ(T)`. -/
theorem normDet_comp_subtype_le (X : Submodule 𝕜 E) :
    (T ∘ₗ X.subtype).normDet ≤ ∏ i ∈ Finset.range (finrank 𝕜 X), T.singularValues i := by
  rw [normDet_eq_prod_singularValues]
  exact Finset.prod_le_prod₀ (fun i _ ↦ singularValues_nonneg _ i) fun i _ ↦ by
    simpa using T.singularValues_comp_le_mul_of_forall zero_le_one (B := X.subtype)
      (fun x ↦ by simp) i

/-- On the span of the first `k` right singular vectors, `T` has norm determinant
`∏_{i<k} sᵢ(T)`; with `LinearMap.normDet_comp_subtype_le` this is the maximum over all
`k`-dimensional subspaces. -/
theorem exists_finrank_eq_normDet_comp_subtype_eq {k : ℕ} (hk : k ≤ finrank 𝕜 E) :
    ∃ X : Submodule 𝕜 E, finrank 𝕜 X = k ∧
      (T ∘ₗ X.subtype).normDet = ∏ i ∈ Finset.range k, T.singularValues i := by
  set hT := T.isSymmetric_adjoint_comp_self
  set b := hT.eigenvectorBasis rfl
  set v : Fin k → E := b ∘ Fin.castLE hk
  have hv : Orthonormal 𝕜 v := b.orthonormal.comp _ (Fin.castLE_injective hk)
  set e₀' : Basis (Fin k) 𝕜 (span 𝕜 (Set.range v)) := Basis.span hv.linearIndependent
  set e₀ : OrthonormalBasis (Fin k) 𝕜 (span 𝕜 (Set.range v)) :=
    OrthonormalBasis.mk (by convert orthonormal_span hv; simp [e₀', Basis.span_apply])
      e₀'.span_eq.ge
  have he₀ : ∀ i, (e₀ i : E) = v i := fun i ↦ by simp [e₀, e₀', Basis.span_apply]
  refine ⟨span 𝕜 (Set.range v), by simpa using (finrank_eq_card_basis e₀'), ?_⟩
  have hsq := (T ∘ₗ (span 𝕜 (Set.range v)).subtype).normDet_sq_eq_det_gram e₀
  have hgram : Matrix.gram 𝕜 (fun i ↦ (T ∘ₗ (span 𝕜 (Set.range v)).subtype) (e₀ i)) =
      Matrix.diagonal fun i ↦ ((T.singularValues (Fin.castLE hk i) ^ 2 : ℝ) : 𝕜) := by
    ext i j
    simp only [Matrix.gram, Matrix.of_apply, comp_apply, Submodule.subtype_apply, he₀, v,
      Function.comp_apply, Matrix.diagonal_apply]
    rw [T.inner_apply_eigenvectorBasis]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, (Fin.castLE_injective hk).ne hij]
  rw [hgram, Matrix.det_diagonal, ← RCLike.ofReal_prod, RCLike.ofReal_inj, Finset.prod_pow] at hsq
  simp only [Fin.val_castLE] at hsq
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ T.singularValues i) k] at hsq
  exact (pow_left_inj₀ (normDet_nonneg _)
    (prod_nonneg fun i _ ↦ T.singularValues_nonneg i) two_ne_zero).1 hsq

/-- **Horn's inequality**: `∏_{i<k} sᵢ(A ∘ B) ≤ ∏_{i<k} sᵢ(A) · ∏_{i<k} sᵢ(B)`. -/
theorem prod_singularValues_comp_le (A : F →ₗ[𝕜] G) (B : E →ₗ[𝕜] F) (k : ℕ) :
    ∏ i ∈ Finset.range k, (A ∘ₗ B).singularValues i ≤
      (∏ i ∈ Finset.range k, A.singularValues i) * ∏ i ∈ Finset.range k, B.singularValues i := by
  have hA₀ : 0 ≤ ∏ i ∈ Finset.range k, A.singularValues i :=
    prod_nonneg fun i _ ↦ A.singularValues_nonneg i
  have hB₀ : 0 ≤ ∏ i ∈ Finset.range k, B.singularValues i :=
    prod_nonneg fun i _ ↦ B.singularValues_nonneg i
  by_cases! hk : finrank 𝕜 E < k
  · rw [prod_eq_zero (Finset.mem_range.2 hk) ((A ∘ₗ B).singularValues_of_finrank_le le_rfl)]
    exact mul_nonneg hA₀ hB₀
  obtain ⟨X, hX, hdet⟩ := (A ∘ₗ B).exists_finrank_eq_normDet_comp_subtype_eq hk
  rw [← hdet, comp_assoc, normDet_comp]
  by_cases h0 : (B ∘ₗ X.subtype).normDet = 0
  · rw [h0, mul_zero]
    exact mul_nonneg hA₀ hB₀
  have hinj : ker (B ∘ₗ X.subtype) = ⊥ := by
    by_contra h
    exact h0 (normDet_eq_zero_iff_ker_ne_bot.2 h)
  have hY : finrank 𝕜 (LinearMap.range (B ∘ₗ X.subtype)) = k := by
    rw [finrank_range_of_inj (ker_eq_bot.1 hinj), hX]
  refine mul_le_mul ?_ ?_ (normDet_nonneg _) hA₀
  · have := A.normDet_comp_subtype_le (LinearMap.range (B ∘ₗ X.subtype))
    rw [hY] at this
    exact this
  · have := B.normDet_comp_subtype_le X
    rw [hX] at this
    exact this

end Horn

end LinearMap
