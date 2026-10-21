/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.ApproximationNumbers
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchattenNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Singular values of operators on Hilbert spaces

On Hilbert spaces the approximation numbers `aₙ(T) = inf {‖T - R‖ : rank R ≤ n}`
(`ContinuousLinearMap.approximationNumber`) are the singular values.

* **Compact operators** (`tendsto_approximationNumber_iff_isCompactOperator`): `T` is compact iff
  `aₙ(T) → 0`; the finite-rank approximant is the projection of `T` on a finite `ε`-net of the
  image of the unit ball.
* `aₙ(T†) = aₙ(T)` (`approximationNumber_adjoint`), and `aₙ(R† R) = aₙ(R)²` for compact `R`
  (`approximationNumber_adjoint_comp_self`); in finite dimensions the singular values of a positive
  operator are its eigenvalues (`LinearMap.IsSymmetric.singularValues_eq_eigenvalues`).
* **Finite dimensions** (`approximationNumber_eq_singularValues`): on finite-dimensional spaces
  `aₙ(T)` is the `n`-th singular value `LinearMap.singularValues` (Eckart–Young).
* **Compressions** (`approximationNumber_eq_compress`): if `range T ⊆ W` and `Vᗮ ⊆ ker T` for
  finite-dimensional `V`, `W`, then `T = ι_W (π_W T ι_V) π_V`, and `T` and its compression
  `π_W T ι_V` between finite-dimensional spaces have the same singular values. Every operator of
  finite rank is of this form, with `V = range T†`, `W = range T`.
* **Horn's inequality** (`prod_approximationNumber_comp_le`):
  `∏_{j<k} aⱼ(A B) ≤ ∏_{j<k} aⱼ(A) ∏_{j<k} aⱼ(B)` when `B` is compact; and **Ky Fan's
  inequality** (`sum_approximationNumber_add_le`): `∑_{j<k} aⱼ(A + B) ≤ ∑_{j<k} aⱼ(A) +
  ∑_{j<k} aⱼ(B)` when `A` and `B` are compact. Both reduce to finite dimensions through the
  compressions of finite-rank approximants and pass to the limit by the Lipschitz continuity of
  each `aⱼ`.
-/

@[expose] public section

open Filter Topology Submodule Module Finset
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- `‖v - P v‖ ≤ ‖v‖` for an orthogonal projection `P`. -/
theorem _root_.Submodule.norm_sub_starProjection_le (U : Submodule 𝕜 F) [U.HasOrthogonalProjection]
    (v : F) : ‖v - U.starProjection v‖ ≤ ‖v‖ := by
  rw [starProjection_minimal]
  refine (ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (0 : U)).trans ?_
  simp

/-! ### Compact operators -/

/-- **Compact operators on a Hilbert space are norm limits of finite-rank operators**:
`aₙ(T) → 0`. -/
theorem tendsto_approximationNumber_of_isCompactOperator {T : E →L[𝕜] F}
    (hT : IsCompactOperator T) : Tendsto T.approximationNumber atTop (𝓝 0) := by
  refine tendsto_approximationNumber_iff.2 fun ε hε ↦ ?_
  obtain ⟨t, htK, ht, hcov⟩ := finite_cover_balls_of_compact
    (hT.isCompact_closure_image_closedBall 1) (half_pos hε)
  set W := span 𝕜 t
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 ht
  set R := W.starProjection ∘L T
  have hrange : LinearMap.range (R : E →ₗ[𝕜] F) ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact W.starProjection_apply_mem _
  have hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0 :=
    (Submodule.rank_mono hrange).trans_lt (Module.rank_lt_aleph0 𝕜 W)
  refine ⟨R, hR, ?_⟩
  have hbound : ‖T - R‖ ≤ ε / 2 := by
    refine opNorm_le_of_unit_norm (half_pos hε).le fun x hx ↦ ?_
    have hTx : T x ∈ closure (T '' Metric.closedBall 0 1) :=
      subset_closure ⟨x, by simp [hx], rfl⟩
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (hcov hTx)
    have hyW : W.starProjection y = y := (starProjection_eq_self_iff (K := W)).2 (subset_span hyt)
    have heq : (T - R) x = (T x - y) - W.starProjection (T x - y) := by
      simp only [sub_apply, R, comp_apply, map_sub, hyW]
      abel
    rw [heq]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact (norm_sub_starProjection_le W _).trans hy.le
  linarith

/-- **Compact operators on Hilbert spaces** are exactly those with `aₙ(T) → 0`. -/
theorem tendsto_approximationNumber_iff_isCompactOperator [CompleteSpace F] {T : E →L[𝕜] F} :
    Tendsto T.approximationNumber atTop (𝓝 0) ↔ IsCompactOperator T :=
  ⟨isCompactOperator_of_tendsto_approximationNumber,
    tendsto_approximationNumber_of_isCompactOperator⟩

/-! ### Finite dimensions -/

theorem rank_le_iff_finrank_le [FiniteDimensional 𝕜 F] {R : E →ₗ[𝕜] F} {n : ℕ} :
    R.rank ≤ n ↔ finrank 𝕜 (LinearMap.range R) ≤ n := by
  rw [LinearMap.rank, ← finrank_eq_rank, Nat.cast_le]

/-- **Eckart–Young**: in finite dimensions the approximation numbers are the singular values. -/
theorem approximationNumber_eq_singularValues [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) :
    T.approximationNumber n = (T : E →ₗ[𝕜] F).singularValues n := by
  refine le_antisymm ?_ (le_approximationNumber fun R hR ↦ ?_)
  · obtain ⟨R, hR, hRT⟩ := (T : E →ₗ[𝕜] F).exists_norm_sub_eq_singularValues n
    have hR' : ((LinearMap.toContinuousLinearMap R : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ n := by
      rwa [LinearMap.coe_toContinuousLinearMap, rank_le_iff_finrank_le]
    refine (approximationNumber_le_norm_sub hR').trans_eq ?_
    rw [← hRT, map_sub]
    rfl
  · have h := (T : E →ₗ[𝕜] F).singularValues_le_norm_sub (rank_le_iff_finrank_le.1 hR)
    rwa [map_sub] at h

/-! ### Positive operators in finite dimensions -/

section FinitePositive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- `‖S x‖² = ∑ᵢ λᵢ² |⟪uᵢ, x⟫|²` for a symmetric `S` with eigenvector basis `uᵢ`. -/
theorem _root_.LinearMap.IsSymmetric.norm_apply_sq_eq_sum {S : V →ₗ[𝕜] V} (hS : S.IsSymmetric)
    {n : ℕ} (hn : finrank 𝕜 V = n) (x : V) :
    ‖S x‖ ^ 2 = ∑ i, hS.eigenvalues hn i ^ 2 * ‖⟪hS.eigenvectorBasis hn i, x⟫_𝕜‖ ^ 2 := by
  rw [← (hS.eigenvectorBasis hn).sum_sq_norm_inner_right (S x)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← hS (hS.eigenvectorBasis hn i) x, hS.apply_eigenvectorBasis, inner_smul_left, norm_mul,
    RCLike.conj_ofReal, RCLike.norm_ofReal, mul_pow, sq_abs]

/-- **The singular values of a positive operator are its eigenvalues**. -/
theorem _root_.LinearMap.IsSymmetric.singularValues_eq_eigenvalues {S : V →ₗ[𝕜] V}
    (hS : S.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 V = n) (hpos : ∀ i, 0 ≤ hS.eigenvalues hn i)
    (j : Fin n) : S.singularValues j = hS.eigenvalues hn j := by
  classical
  set b := hS.eigenvectorBasis hn
  set lam := hS.eigenvalues hn
  have hanti := hS.eigenvalues_antitone hn
  refine le_antisymm ?_ ?_
  · set T : Finset (Fin n) := {i | i < j}
    refine S.singularValues_le_of_forall_mem (W := (span 𝕜 (b '' T))ᗮ) (hpos j) ?_ fun x hx ↦ ?_
    · have hT : #T ≤ j := by
        have : #T ≤ #(Finset.Iio j) := card_le_card fun i hi ↦ by simpa [T] using hi
        rwa [Fin.card_Iio] at this
      have := finrank_le_card_add_finrank_orthogonal_span_image (𝕜 := 𝕜) (⇑b) T
      omega
    have h0 : ∀ i, i < j → ⟪b i, x⟫_𝕜 = 0 := fun i hi ↦ inner_right_of_mem_orthogonal
      (subset_span (Set.mem_image_of_mem _ (by simpa [T] using hi))) hx
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (hpos j) (norm_nonneg x))
      two_ne_zero).1 ?_
    rw [hS.norm_apply_sq_eq_sum hn, mul_pow, ← b.sum_sq_norm_inner_right x, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i < j
    · simp [b, h0 i hi]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hpos i)
        (hanti (not_lt.1 hi)) 2) (by positivity)
  · set T : Finset (Fin n) := {i | j < i}
    refine S.le_singularValues_of_forall_mem (V := (span 𝕜 (b '' T))ᗮ) ?_ fun x hx ↦ ?_
    · have hT : #T + (j + 1) ≤ n := by
        have : #T ≤ #(Finset.Ioi j) := card_le_card fun i hi ↦ by simpa [T] using hi
        rw [Fin.card_Ioi] at this
        omega
      have := finrank_le_card_add_finrank_orthogonal_span_image (𝕜 := 𝕜) (⇑b) T
      omega
    have h0 : ∀ i, j < i → ⟪b i, x⟫_𝕜 = 0 := fun i hi ↦ inner_right_of_mem_orthogonal
      (subset_span (Set.mem_image_of_mem _ (by simpa [T] using hi))) hx
    refine (pow_le_pow_iff_left₀ (mul_nonneg (hpos j) (norm_nonneg x)) (norm_nonneg _)
      two_ne_zero).1 ?_
    rw [hS.norm_apply_sq_eq_sum hn, mul_pow, ← b.sum_sq_norm_inner_right x, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : j < i
    · simp [b, h0 i hi]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hpos j)
        (hanti (not_lt.1 hi)) 2) (by positivity)

/-- `sⱼ(T† T) = sⱼ(T)²` in finite dimensions. -/
theorem _root_.LinearMap.singularValues_adjoint_comp_self {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W] (T : V →ₗ[𝕜] W) (j : ℕ) :
    (LinearMap.adjoint T ∘ₗ T).singularValues j = T.singularValues j ^ 2 := by
  by_cases hj : j < finrank 𝕜 V
  · have h := T.isSymmetric_adjoint_comp_self.singularValues_eq_eigenvalues rfl
      (T.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl) ⟨j, hj⟩
    rw [h, T.sq_singularValues_of_lt rfl hj]
  · push Not at hj
    rw [LinearMap.singularValues_of_finrank_le _ hj, LinearMap.singularValues_of_finrank_le _ hj]
    simp

end FinitePositive

/-! ### Adjoints -/

section Complete

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

theorem rank_adjoint_le {R : E →L[𝕜] F} {n : ℕ} (hR : (R : E →ₗ[𝕜] F).rank ≤ n) :
    ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E).rank ≤ n := by
  have : FiniteDimensional 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F)) :=
    Module.rank_lt_aleph0_iff.1 (hR.trans_lt (Cardinal.natCast_lt_aleph0))
  set W := LinearMap.range (R : E →ₗ[𝕜] F)
  have hle : LinearMap.range ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E) ≤
      W.map ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨W.starProjection y, W.starProjection_apply_mem y, ?_⟩
    have hker : y - W.starProjection y ∈ LinearMap.ker ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E) := by
      have h := W.sub_starProjection_mem_orthogonal y
      rwa [show Wᗮ = _ from R.orthogonal_range] at h
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
    exact hker.symm
  rw [LinearMap.rank, ← Cardinal.lift_le_nat_iff]
  exact (Cardinal.lift_le.2 (Submodule.rank_mono hle)).trans
    ((lift_rank_map_le _ _).trans (Cardinal.lift_le_nat_iff.2 hR))

theorem approximationNumber_adjoint_le (T : E →L[𝕜] F) (n : ℕ) :
    (T†).approximationNumber n ≤ T.approximationNumber n :=
  le_approximationNumber fun R hR ↦ by
    have h1 := approximationNumber_le_norm_sub (T := T†) (R := R†) (rank_adjoint_le hR) (n := n)
    have h2 : ‖T† - R†‖ = ‖T - R‖ := by
      rw [← map_sub]
      exact adjoint.norm_map (T - R)
    exact h1.trans_eq h2

/-- `aₙ(T†) = aₙ(T)`. -/
theorem approximationNumber_adjoint (T : E →L[𝕜] F) (n : ℕ) :
    (T†).approximationNumber n = T.approximationNumber n := by
  refine le_antisymm (approximationNumber_adjoint_le T n) ?_
  have := approximationNumber_adjoint_le (T†) n
  rwa [adjoint_adjoint] at this

/-- The orthogonal complement of `range T†` is `ker T`. -/
theorem orthogonal_range_adjoint (T : E →L[𝕜] F) :
    (LinearMap.range ((T† : F →L[𝕜] E) : F →ₗ[𝕜] E))ᗮ = LinearMap.ker (T : E →ₗ[𝕜] F) := by
  have := (T†).orthogonal_range
  rwa [adjoint_adjoint] at this

end Complete

/-! ### Compressions -/

/-- The compression `π_W T ι_V : V →L W` of `T` to subspaces `V ⊆ E`, `W ⊆ F`. -/
noncomputable def compress (T : E →L[𝕜] F) (V : Submodule 𝕜 E) (W : Submodule 𝕜 F)
    [W.HasOrthogonalProjection] : V →L[𝕜] W :=
  W.orthogonalProjectionOnto ∘L T ∘L V.subtypeL

theorem approximationNumber_compress_le (T : E →L[𝕜] F) (V : Submodule 𝕜 E)
    (W : Submodule 𝕜 F) [W.HasOrthogonalProjection] (n : ℕ) :
    (T.compress V W).approximationNumber n ≤ T.approximationNumber n := by
  refine (approximationNumber_comp_le_norm_mul _ _ n).trans ?_
  refine (mul_le_mul_of_nonneg_right W.orthogonalProjectionOnto_norm_le
    (approximationNumber_nonneg _ n)).trans ?_
  rw [one_mul]
  exact (approximationNumber_comp_le_mul_norm _ _ n).trans
    (mul_le_of_le_one_right (approximationNumber_nonneg _ n) (norm_subtypeL_le V))

/-- If `range T ⊆ W` and `Vᗮ ⊆ ker T`, then `T = ι_W (π_W T ι_V) π_V`. -/
theorem eq_comp_compress {T : E →L[𝕜] F} {V : Submodule 𝕜 E} {W : Submodule 𝕜 F}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hW : LinearMap.range (T : E →ₗ[𝕜] F) ≤ W) (hV : Vᗮ ≤ LinearMap.ker (T : E →ₗ[𝕜] F)) :
    T = W.subtypeL ∘L T.compress V W ∘L V.orthogonalProjectionOnto := by
  ext x
  have h1 : T (V.starProjection x) = T x := by
    have h := hV (V.sub_starProjection_mem_orthogonal x)
    rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero] at h
    exact h.symm
  have h2 : W.starProjection (T x) = T x := (starProjection_eq_self_iff (K := W)).2 (hW ⟨x, rfl⟩)
  simp only [compress, comp_apply, subtypeL_apply]
  rw [← starProjection_apply, ← starProjection_apply, h1, h2]

/-- If `range T ⊆ W` and `Vᗮ ⊆ ker T`, then `T` and its compression have the same approximation
numbers. -/
theorem approximationNumber_eq_compress {T : E →L[𝕜] F} {V : Submodule 𝕜 E}
    {W : Submodule 𝕜 F} [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hW : LinearMap.range (T : E →ₗ[𝕜] F) ≤ W) (hV : Vᗮ ≤ LinearMap.ker (T : E →ₗ[𝕜] F))
    (n : ℕ) : T.approximationNumber n = (T.compress V W).approximationNumber n := by
  refine le_antisymm ?_ (approximationNumber_compress_le T V W n)
  conv_lhs => rw [eq_comp_compress hW hV]
  refine (approximationNumber_comp_le_norm_mul _ _ n).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_subtypeL_le W) (approximationNumber_nonneg _ n)).trans ?_
  rw [one_mul]
  exact (approximationNumber_comp_le_mul_norm _ _ n).trans
    (mul_le_of_le_one_right (approximationNumber_nonneg _ n) V.orthogonalProjectionOnto_norm_le)

/-! ### Horn's and Ky Fan's inequalities -/

section Complete

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

omit [CompleteSpace E] [CompleteSpace F] in
theorem finiteDimensional_range_of_rank_lt {R : E →L[𝕜] F}
    (hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0) :
    FiniteDimensional 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F)) :=
  Module.rank_lt_aleph0_iff.1 hR

theorem finiteDimensional_range_adjoint_of_rank_lt {R : E →L[𝕜] F}
    (hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0) :
    FiniteDimensional 𝕜 (LinearMap.range ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E)) := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hR
  exact Module.rank_lt_aleph0_iff.1
    ((rank_adjoint_le hn.le).trans_lt Cardinal.natCast_lt_aleph0)

omit [CompleteSpace G] in
/-- **Horn's inequality** for an operator of finite rank on the right. -/
theorem prod_approximationNumber_comp_le_of_rank_lt (A : F →L[𝕜] G) {B : E →L[𝕜] F}
    (hB : (B : E →ₗ[𝕜] F).rank < Cardinal.aleph0) (k : ℕ) :
    ∏ j ∈ Finset.range k, (A ∘L B).approximationNumber j ≤
      (∏ j ∈ Finset.range k, A.approximationNumber j) *
        ∏ j ∈ Finset.range k, B.approximationNumber j := by
  set V := LinearMap.range ((B† : F →L[𝕜] E) : F →ₗ[𝕜] E)
  set W := LinearMap.range (B : E →ₗ[𝕜] F)
  have : FiniteDimensional 𝕜 V := finiteDimensional_range_adjoint_of_rank_lt hB
  have : FiniteDimensional 𝕜 W := finiteDimensional_range_of_rank_lt hB
  set U := LinearMap.range ((A ∘L W.subtypeL : W →L[𝕜] G) : W →ₗ[𝕜] G)
  have hV : Vᗮ ≤ LinearMap.ker (B : E →ₗ[𝕜] F) := (orthogonal_range_adjoint B).le
  have hU : LinearMap.range ((A ∘L B : E →L[𝕜] G) : E →ₗ[𝕜] G) ≤ U := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨B x, x, rfl⟩, rfl⟩
  have hVAB : Vᗮ ≤ LinearMap.ker ((A ∘L B : E →L[𝕜] G) : E →ₗ[𝕜] G) := fun x hx ↦ by
    have := hV hx
    simp only [LinearMap.mem_ker, coe_coe] at this ⊢
    simp [this]
  set X := A.compress W U
  set Y := B.compress V W
  have hXY : (A ∘L B).compress V U = X ∘L Y := by
    ext v
    have hBv : W.starProjection (B v) = B v := (starProjection_eq_self_iff (K := W)).2 ⟨v, rfl⟩
    have hBv' : (W.orthogonalProjectionOnto (B v) : F) = B v := by
      rw [← starProjection_apply, hBv]
    simp only [compress, X, Y, comp_apply, subtypeL_apply, hBv']
  have h0 : ∀ j ∈ Finset.range k, 0 ≤ (A ∘L B).approximationNumber j := fun j _ ↦
    approximationNumber_nonneg _ j
  calc ∏ j ∈ Finset.range k, (A ∘L B).approximationNumber j
      = ∏ j ∈ Finset.range k, ((X ∘L Y : V →L[𝕜] U) : V →ₗ[𝕜] U).singularValues j := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [approximationNumber_eq_compress hU hVAB, hXY, approximationNumber_eq_singularValues]
    _ ≤ (∏ j ∈ Finset.range k, (X : W →ₗ[𝕜] U).singularValues j) *
          ∏ j ∈ Finset.range k, (Y : V →ₗ[𝕜] W).singularValues j := by
        rw [toLinearMap_comp X Y]
        exact LinearMap.prod_singularValues_comp_le _ _ k
    _ ≤ (∏ j ∈ Finset.range k, A.approximationNumber j) *
          ∏ j ∈ Finset.range k, B.approximationNumber j := by
        refine mul_le_mul (Finset.prod_le_prod₀ (fun j _ ↦ LinearMap.singularValues_nonneg _ j)
          fun j _ ↦ ?_) (Finset.prod_le_prod₀ (fun j _ ↦ LinearMap.singularValues_nonneg _ j)
          fun j _ ↦ ?_) (Finset.prod_nonneg fun j _ ↦ LinearMap.singularValues_nonneg _ j)
          (Finset.prod_nonneg fun j _ ↦ approximationNumber_nonneg _ j)
        · rw [← approximationNumber_eq_singularValues]
          exact approximationNumber_compress_le A W U j
        · rw [← approximationNumber_eq_singularValues]
          exact approximationNumber_compress_le B V W j

omit [CompleteSpace G] in
/-- **Horn's inequality**: `∏_{j<k} aⱼ(A B) ≤ ∏_{j<k} aⱼ(A) ∏_{j<k} aⱼ(B)` for `B` compact
(a norm limit of operators of finite rank). -/
theorem prod_approximationNumber_comp_le (A : F →L[𝕜] G) {B : E →L[𝕜] F}
    (hB : Tendsto B.approximationNumber atTop (𝓝 0)) (k : ℕ) :
    ∏ j ∈ Finset.range k, (A ∘L B).approximationNumber j ≤
      (∏ j ∈ Finset.range k, A.approximationNumber j) *
        ∏ j ∈ Finset.range k, B.approximationNumber j := by
  obtain ⟨R, hR, hRB⟩ := exists_tendsto_of_tendsto_approximationNumber hB
  have hAR : Tendsto (fun m ↦ A ∘L R m) atTop (𝓝 (A ∘L B)) :=
    ((compL 𝕜 E F G A).continuous.tendsto B).comp hRB
  refine le_of_tendsto_of_tendsto (tendsto_finsetProd _ fun j _ ↦
    ((continuous_approximationNumber j).tendsto _).comp hAR)
    ((tendsto_finsetProd _ fun j _ ↦ tendsto_const_nhds).mul (tendsto_finsetProd _ fun j _ ↦
      ((continuous_approximationNumber j).tendsto _).comp hRB))
    (Eventually.of_forall fun m ↦ prod_approximationNumber_comp_le_of_rank_lt A (hR m) k)

/-- **Ky Fan's inequality** for operators of finite rank. -/
theorem sum_approximationNumber_add_le_of_rank_lt {A B : E →L[𝕜] F}
    (hA : (A : E →ₗ[𝕜] F).rank < Cardinal.aleph0) (hB : (B : E →ₗ[𝕜] F).rank < Cardinal.aleph0)
    (k : ℕ) :
    ∑ j ∈ Finset.range k, (A + B).approximationNumber j ≤
      ∑ j ∈ Finset.range k, A.approximationNumber j +
        ∑ j ∈ Finset.range k, B.approximationNumber j := by
  set V := LinearMap.range ((A† : F →L[𝕜] E) : F →ₗ[𝕜] E) ⊔
    LinearMap.range ((B† : F →L[𝕜] E) : F →ₗ[𝕜] E)
  set W := LinearMap.range (A : E →ₗ[𝕜] F) ⊔ LinearMap.range (B : E →ₗ[𝕜] F)
  have := finiteDimensional_range_adjoint_of_rank_lt hA
  have := finiteDimensional_range_adjoint_of_rank_lt hB
  have := finiteDimensional_range_of_rank_lt hA
  have := finiteDimensional_range_of_rank_lt hB
  have hVA : Vᗮ ≤ LinearMap.ker (A : E →ₗ[𝕜] F) :=
    (orthogonal_le le_sup_left).trans (orthogonal_range_adjoint A).le
  have hVB : Vᗮ ≤ LinearMap.ker (B : E →ₗ[𝕜] F) :=
    (orthogonal_le le_sup_right).trans (orthogonal_range_adjoint B).le
  have hWA : LinearMap.range (A : E →ₗ[𝕜] F) ≤ W := le_sup_left
  have hWB : LinearMap.range (B : E →ₗ[𝕜] F) ≤ W := le_sup_right
  have hVAB : Vᗮ ≤ LinearMap.ker ((A + B : E →L[𝕜] F) : E →ₗ[𝕜] F) := fun x hx ↦ by
    have h1 := hVA hx
    have h2 := hVB hx
    simp only [LinearMap.mem_ker, coe_coe] at h1 h2 ⊢
    simp [h1, h2]
  have hWAB : LinearMap.range ((A + B : E →L[𝕜] F) : E →ₗ[𝕜] F) ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact add_mem (hWA ⟨x, rfl⟩) (hWB ⟨x, rfl⟩)
  have hc : (A + B).compress V W = A.compress V W + B.compress V W := by
    simp only [compress, add_comp, comp_add]
  have e : ∀ (T : E →L[𝕜] F), LinearMap.range (T : E →ₗ[𝕜] F) ≤ W →
      Vᗮ ≤ LinearMap.ker (T : E →ₗ[𝕜] F) → ∀ j, T.approximationNumber j =
        ((T.compress V W : V →L[𝕜] W) : V →ₗ[𝕜] W).singularValues j := fun T hW hV j ↦ by
    rw [approximationNumber_eq_compress hW hV, approximationNumber_eq_singularValues]
  simp only [e _ hWA hVA, e _ hWB hVB, e _ hWAB hVAB, hc, toLinearMap_add]
  exact LinearMap.sum_singularValues_add_le _ _ k

/-- **Ky Fan's inequality**: `∑_{j<k} aⱼ(A + B) ≤ ∑_{j<k} aⱼ(A) + ∑_{j<k} aⱼ(B)` for compact
`A` and `B`. -/
theorem sum_approximationNumber_add_le {A B : E →L[𝕜] F}
    (hA : Tendsto A.approximationNumber atTop (𝓝 0))
    (hB : Tendsto B.approximationNumber atTop (𝓝 0)) (k : ℕ) :
    ∑ j ∈ Finset.range k, (A + B).approximationNumber j ≤
      ∑ j ∈ Finset.range k, A.approximationNumber j +
        ∑ j ∈ Finset.range k, B.approximationNumber j := by
  obtain ⟨R, hR, hRA⟩ := exists_tendsto_of_tendsto_approximationNumber hA
  obtain ⟨S, hS, hSB⟩ := exists_tendsto_of_tendsto_approximationNumber hB
  have hRS : Tendsto (fun m ↦ R m + S m) atTop (𝓝 (A + B)) := hRA.add hSB
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun j _ ↦
    ((continuous_approximationNumber j).tendsto _).comp hRS)
    ((tendsto_finsetSum _ fun j _ ↦ ((continuous_approximationNumber j).tendsto _).comp hRA).add
      (tendsto_finsetSum _ fun j _ ↦ ((continuous_approximationNumber j).tendsto _).comp hSB))
    (Eventually.of_forall fun m ↦ sum_approximationNumber_add_le_of_rank_lt (hR m) (hS m) k)

/-- `sⱼ(R† R) = sⱼ(R)²` for `R` of finite rank. -/
theorem approximationNumber_adjoint_comp_self_of_rank_lt {R : E →L[𝕜] F}
    (hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0) (j : ℕ) :
    (R† ∘L R).approximationNumber j = R.approximationNumber j ^ 2 := by
  set V := LinearMap.range ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E)
  set W := LinearMap.range (R : E →ₗ[𝕜] F)
  have : FiniteDimensional 𝕜 V := finiteDimensional_range_adjoint_of_rank_lt hR
  have : FiniteDimensional 𝕜 W := finiteDimensional_range_of_rank_lt hR
  have hV : Vᗮ ≤ LinearMap.ker (R : E →ₗ[𝕜] F) := (orthogonal_range_adjoint R).le
  have hW : LinearMap.range (R : E →ₗ[𝕜] F) ≤ W := le_rfl
  have hVV : LinearMap.range ((R† ∘L R : E →L[𝕜] E) : E →ₗ[𝕜] E) ≤ V := by
    rintro _ ⟨x, rfl⟩
    exact ⟨R x, rfl⟩
  have hVk : Vᗮ ≤ LinearMap.ker ((R† ∘L R : E →L[𝕜] E) : E →ₗ[𝕜] E) := fun x hx ↦ by
    have := hV hx
    simp only [LinearMap.mem_ker, coe_coe] at this ⊢
    simp [this]
  set R' := R.compress V W
  have hc : (R† ∘L R).compress V V = R'† ∘L R' := by
    have hadj : R'† = (R†).compress W V := by
      simp only [R', compress, adjoint_comp, Submodule.adjoint_subtypeL,
        Submodule.adjoint_orthogonalProjectionOnto, comp_assoc]
    rw [hadj]
    ext v
    have hRv : W.starProjection (R v) = R v := (starProjection_eq_self_iff (K := W)).2 ⟨v, rfl⟩
    have hRv' : (W.orthogonalProjectionOnto (R v) : F) = R v := by
      rw [← starProjection_apply, hRv]
    simp only [compress, R', comp_apply, subtypeL_apply, hRv']
  rw [approximationNumber_eq_compress hVV hVk, hc, approximationNumber_eq_singularValues,
    approximationNumber_eq_compress hW hV, approximationNumber_eq_singularValues,
    toLinearMap_comp, ← adjoint_toLinearMap, LinearMap.singularValues_adjoint_comp_self]

/-- `sⱼ(R† R) = sⱼ(R)²` for compact `R`. -/
theorem approximationNumber_adjoint_comp_self {R : E →L[𝕜] F}
    (hR : Tendsto R.approximationNumber atTop (𝓝 0)) (j : ℕ) :
    (R† ∘L R).approximationNumber j = R.approximationNumber j ^ 2 := by
  obtain ⟨S, hS, hSR⟩ := exists_tendsto_of_tendsto_approximationNumber hR
  have h1 : Tendsto (fun m ↦ (S m)† ∘L S m) atTop (𝓝 (R† ∘L R)) := by
    have hadj : Tendsto (fun m ↦ (S m)†) atTop (𝓝 (R†)) :=
      ((adjoint (𝕜 := 𝕜) (E := E) (F := F)).continuous.tendsto R).comp hSR
    exact (isBoundedBilinearMap_comp.continuous.tendsto ((R†), R)).comp
      (hadj.prodMk_nhds hSR)
  refine tendsto_nhds_unique (((continuous_approximationNumber j).tendsto _).comp h1) ?_
  have h2 := (((continuous_approximationNumber j).tendsto _).comp hSR).pow 2
  refine h2.congr fun m ↦ ?_
  exact (approximationNumber_adjoint_comp_self_of_rank_lt (hS m) j).symm

end Complete

end ContinuousLinearMap
