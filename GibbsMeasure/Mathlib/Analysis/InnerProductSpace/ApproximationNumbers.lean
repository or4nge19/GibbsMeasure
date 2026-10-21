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
* `aₙ(T†) = aₙ(T)` (`approximationNumber_adjoint`).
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

open Filter Topology Submodule Module
open scoped InnerProduct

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

end Complete

end ContinuousLinearMap
