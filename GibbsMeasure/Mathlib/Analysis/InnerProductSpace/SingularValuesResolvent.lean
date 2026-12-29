/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchattenClass

/-!
# Singular values and Schatten norms under the resolvent identity

If `T * T' = 1` and `S' * S = 1` in a ring, then `S' (1 - (T - S) T') = T'`
(`mul_one_sub_sub_mul_eq_of_mul_eq_one`). With `s_j(A B) ≤ s_j(A) ‖B‖` this compares the singular
values of two inverses:

* on a finite-dimensional inner product space, `s_j(T') ≤ (1 + ‖T - S‖ ‖T'‖) s_j(S')`
  (`LinearMap.singularValues_le_of_mul_eq_one`) and the same for every Schatten norm
  (`LinearMap.schattenNorm_le_of_mul_eq_one`);
* for bounded operators, the approximation numbers
  (`ContinuousLinearMap.approximationNumber_le_of_mul_eq_one`) and the Schatten norms
  (`ContinuousLinearMap.eSchattenNorm_le_of_mul_eq_one`, `schattenNorm_le_of_mul_eq_one`,
  `IsSchatten.of_mul_eq_one`).

Also, in finite dimensions:

* **Schatten norm by rank**: `‖T‖_p ≤ (rank T)^{1/p} ‖T‖`
  (`LinearMap.schattenNorm_le_finrank_range_rpow_mul_norm`), so `‖T‖₁ ≤ rank T · ‖T‖`
  (`LinearMap.schattenNorm_one_le_finrank_range_mul_norm`);
* `|tr (L A R)| ≤ ‖L‖ ‖A‖₁ ‖R‖` (`LinearMap.norm_trace_mul_mul_le`);
* **Hölder for a resolvent chain**: `|tr (G X₀ G X₁ ⋯ G X_k)| ≤ ‖G‖_{k+1}^{k+1} ∏ⱼ ‖Xⱼ‖`
  (`LinearMap.norm_trace_prod_ofFn_mul_le`).

These are the bounds by which a terminal Bloch inverse `G(p) = 𝒯(p)⁻¹` is compared with
`(D(p) + 1)⁻¹` and its fourth log-determinant derivative is bounded ([TP1] §4.2,
`eq:term-Bloch-Schatten`, `eq:term-Bloch-fourth`).

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), proof of Prop. 4.2, citing R. Ponge, *Singular values and Schatten classes*,
  slides 3–9 and 53–56.

## Searches

Mathlib `d13f23b7` has no singular values of operators on infinite-dimensional spaces and no
resolvent comparison of singular values. The carrier's `LinearMap.singularValues_comp_le_mul_norm`,
`LinearMap.schattenNorm_comp_le_mul_norm`, `LinearMap.norm_trace_prod_ofFn_le_prod_schattenNorm`,
`ContinuousLinearMap.approximationNumber_comp_le_mul_norm` and
`ContinuousLinearMap.eSchattenNorm_comp_le_mul_norm` are consumed.
-/

@[expose] public section

open Module Finset

/-- **The resolvent identity for one-sided inverses**: if `T * T' = 1` and `S' * S = 1`, then
`S' * (1 - (T - S) * T') = T'`. -/
theorem mul_one_sub_sub_mul_eq_of_mul_eq_one {R : Type*} [Ring R] {T T' S S' : R}
    (hT : T * T' = 1) (hS : S' * S = 1) : S' * (1 - (T - S) * T') = T' := by
  have h : S' * (1 - (T - S) * T') = S' - S' * (T * T') + S' * S * T' := by noncomm_ring
  rw [h, hT, hS, mul_one, sub_self, zero_add, one_mul]

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-! ### Singular values under the resolvent identity -/

/-- `‖1 - (T - S) T'‖ ≤ 1 + ‖T - S‖ ‖T'‖` for endomorphisms of a finite-dimensional space. -/
theorem norm_toContinuousLinearMap_one_sub_sub_mul_le (T T' S : Module.End 𝕜 E) :
    ‖toContinuousLinearMap (1 - (T - S) * T')‖ ≤
      1 + ‖toContinuousLinearMap (T - S)‖ * ‖toContinuousLinearMap T'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have h1 := (toContinuousLinearMap (T - S)).le_opNorm (T' x)
  have h2 := (toContinuousLinearMap T').le_opNorm x
  simp only [coe_toContinuousLinearMap', LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.one_apply]
    at h1 h2 ⊢
  calc ‖x - (T - S) (T' x)‖ ≤ ‖x‖ + ‖(T - S) (T' x)‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖toContinuousLinearMap (T - S)‖ * (‖toContinuousLinearMap T'‖ * ‖x‖) := by
        gcongr
        simpa using h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = _ := by ring

/-- **Singular values under the resolvent identity**: if `T'` is a right inverse of `T` and `S'`
a left inverse of `S`, then `T' = S' (1 - (T - S) T')`, so
`s_j(T') ≤ (1 + ‖T - S‖ ‖T'‖) s_j(S')`. -/
theorem singularValues_le_of_mul_eq_one {T T' S S' : Module.End 𝕜 E} (hT : T * T' = 1)
    (hS : S' * S = 1) (j : ℕ) :
    T'.singularValues j ≤
      (1 + ‖toContinuousLinearMap (T - S)‖ * ‖toContinuousLinearMap T'‖) * S'.singularValues j := by
  calc T'.singularValues j = (S' ∘ₗ (1 - (T - S) * T')).singularValues j := by
        rw [← Module.End.mul_eq_comp, mul_one_sub_sub_mul_eq_of_mul_eq_one hT hS]
    _ ≤ S'.singularValues j * ‖toContinuousLinearMap (1 - (T - S) * T')‖ :=
        singularValues_comp_le_mul_norm _ _ j
    _ ≤ S'.singularValues j *
          (1 + ‖toContinuousLinearMap (T - S)‖ * ‖toContinuousLinearMap T'‖) :=
        mul_le_mul_of_nonneg_left (norm_toContinuousLinearMap_one_sub_sub_mul_le T T' S)
          (S'.singularValues_nonneg j)
    _ = _ := mul_comm _ _

/-- **Schatten norms under the resolvent identity**: if `T * T' = 1` and `S' * S = 1`, then
`‖T'‖_p ≤ (1 + ‖T - S‖ ‖T'‖) ‖S'‖_p`. -/
theorem schattenNorm_le_of_mul_eq_one {p : ℝ} (hp : 0 < p) {T T' S S' : Module.End 𝕜 E}
    (hT : T * T' = 1) (hS : S' * S = 1) :
    T'.schattenNorm p ≤
      (1 + ‖toContinuousLinearMap (T - S)‖ * ‖toContinuousLinearMap T'‖) * S'.schattenNorm p := by
  calc T'.schattenNorm p = (S' ∘ₗ (1 - (T - S) * T')).schattenNorm p := by
        rw [← Module.End.mul_eq_comp, mul_one_sub_sub_mul_eq_of_mul_eq_one hT hS]
    _ ≤ S'.schattenNorm p * ‖toContinuousLinearMap (1 - (T - S) * T')‖ :=
        schattenNorm_comp_le_mul_norm hp _ _
    _ ≤ S'.schattenNorm p *
          (1 + ‖toContinuousLinearMap (T - S)‖ * ‖toContinuousLinearMap T'‖) :=
        mul_le_mul_of_nonneg_left (norm_toContinuousLinearMap_one_sub_sub_mul_le T T' S)
          S'.schattenNorm_nonneg
    _ = _ := mul_comm _ _

/-! ### Rank bounds and traces of products -/

/-- **Schatten norm by rank**: `‖T‖_p ≤ (rank T)^{1/p} ‖T‖`, as `‖T‖_p` sums `rank T` powers of
singular values, each at most `s₀(T) = ‖T‖`. -/
theorem schattenNorm_le_finrank_range_rpow_mul_norm (T : E →ₗ[𝕜] F) {p : ℝ} (hp : 0 < p) :
    T.schattenNorm p ≤ (finrank 𝕜 (range T) : ℝ) ^ p⁻¹ * ‖toContinuousLinearMap T‖ := by
  set N := finrank 𝕜 (range T)
  have hT := norm_nonneg (toContinuousLinearMap T)
  rw [T.schattenNorm_eq_sum_range hp.ne' le_rfl]
  calc (∑ i ∈ Finset.range N, T.singularValues i ^ p) ^ p⁻¹
      ≤ (∑ _i ∈ Finset.range N, ‖toContinuousLinearMap T‖ ^ p) ^ p⁻¹ := by
        refine Real.rpow_le_rpow (sum_nonneg fun i _ ↦
          Real.rpow_nonneg (T.singularValues_nonneg i) p) (sum_le_sum fun i _ ↦ ?_)
          (inv_nonneg.2 hp.le)
        refine Real.rpow_le_rpow (T.singularValues_nonneg i) ?_ hp.le
        rw [← singularValues_zero_eq_norm]
        exact T.singularValues_antitone (Nat.zero_le i)
    _ = (N : ℝ) ^ p⁻¹ * ‖toContinuousLinearMap T‖ := by
        rw [sum_const, card_range, nsmul_eq_mul, Real.mul_rpow (Nat.cast_nonneg N)
          (Real.rpow_nonneg hT p), Real.rpow_rpow_inv hT hp.ne']

/-- **Trace norm by rank**: `‖T‖₁ ≤ rank T · ‖T‖`. -/
theorem schattenNorm_one_le_finrank_range_mul_norm (T : E →ₗ[𝕜] F) :
    T.schattenNorm 1 ≤ finrank 𝕜 (range T) * ‖toContinuousLinearMap T‖ := by
  simpa using T.schattenNorm_le_finrank_range_rpow_mul_norm one_pos

/-- `|tr (L A R)| ≤ ‖L‖ ‖A‖₁ ‖R‖`: one factor in trace norm, the others in operator norm. -/
theorem norm_trace_mul_mul_le (L A R : Module.End 𝕜 E) :
    ‖trace 𝕜 E (L * A * R)‖ ≤
      ‖toContinuousLinearMap L‖ * A.schattenNorm 1 * ‖toContinuousLinearMap R‖ := by
  refine (norm_trace_le_schattenNorm_one _).trans ?_
  rw [mul_assoc, Module.End.mul_eq_comp, Module.End.mul_eq_comp, mul_assoc]
  exact (schattenNorm_comp_le_norm_mul one_pos L (A ∘ₗ R)).trans (mul_le_mul_of_nonneg_left
    (schattenNorm_comp_le_mul_norm one_pos A R) (norm_nonneg _))

/-- **Hölder's inequality for a resolvent chain**: with `k + 1` factors of `G`,
`|tr (G X₀ G X₁ ⋯ G X_k)| ≤ ‖G‖_{k+1}^{k+1} ∏ⱼ ‖Xⱼ‖`. -/
theorem norm_trace_prod_ofFn_mul_le {k : ℕ} (G : Module.End 𝕜 E)
    (X : Fin (k + 1) → Module.End 𝕜 E) :
    ‖trace 𝕜 E (List.ofFn fun j ↦ G * X j).prod‖ ≤
      G.schattenNorm (k + 1) ^ (k + 1) * ∏ j, ‖toContinuousLinearMap (X j)‖ := by
  refine (norm_trace_prod_ofFn_le_prod_schattenNorm _).trans ?_
  calc ∏ j, (G * X j).schattenNorm (k + 1)
      ≤ ∏ j, G.schattenNorm (k + 1) * ‖toContinuousLinearMap (X j)‖ :=
        prod_le_prod₀ (fun j _ ↦ schattenNorm_nonneg _) fun j _ ↦ by
          rw [Module.End.mul_eq_comp]
          exact schattenNorm_comp_le_mul_norm (by positivity) G (X j)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

end LinearMap

namespace ContinuousLinearMap

/-! ### Approximation numbers and Schatten classes under the resolvent identity -/

section Normed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- `‖1 - (T - S) T'‖ ≤ 1 + ‖T - S‖ ‖T'‖` for bounded operators. -/
theorem norm_one_sub_sub_mul_le (T T' S : E →L[𝕜] E) :
    ‖1 - (T - S) * T'‖ ≤ 1 + ‖T - S‖ * ‖T'‖ :=
  (norm_sub_le _ _).trans (add_le_add norm_id_le (norm_mul_le _ _))

/-- **Approximation numbers under the resolvent identity**: if `T * T' = 1` and `S' * S = 1`, then
`aₙ(T') ≤ (1 + ‖T - S‖ ‖T'‖) aₙ(S')`. -/
theorem approximationNumber_le_of_mul_eq_one {T T' S S' : E →L[𝕜] E} (hT : T * T' = 1)
    (hS : S' * S = 1) (n : ℕ) :
    T'.approximationNumber n ≤ (1 + ‖T - S‖ * ‖T'‖) * S'.approximationNumber n := by
  calc T'.approximationNumber n = (S' ∘L (1 - (T - S) * T')).approximationNumber n := by
        rw [← mul_def, mul_one_sub_sub_mul_eq_of_mul_eq_one hT hS]
    _ ≤ S'.approximationNumber n * ‖1 - (T - S) * T'‖ :=
        approximationNumber_comp_le_mul_norm _ _ n
    _ ≤ S'.approximationNumber n * (1 + ‖T - S‖ * ‖T'‖) :=
        mul_le_mul_of_nonneg_left (norm_one_sub_sub_mul_le T T' S)
          (S'.approximationNumber_nonneg n)
    _ = _ := mul_comm _ _

end Normed

section InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {p : ℝ} {T T' S S' : E →L[𝕜] E}

/-- **Schatten norms under the resolvent identity**: if `T * T' = 1` and `S' * S = 1`, then
`‖T'‖_p ≤ (1 + ‖T - S‖ ‖T'‖) ‖S'‖_p` in `[0, ∞]`. -/
theorem eSchattenNorm_le_of_mul_eq_one (hp : 0 < p) (hT : T * T' = 1) (hS : S' * S = 1) :
    T'.eSchattenNorm p ≤ ENNReal.ofReal (1 + ‖T - S‖ * ‖T'‖) * S'.eSchattenNorm p := by
  calc T'.eSchattenNorm p = (S' ∘L (1 - (T - S) * T')).eSchattenNorm p := by
        rw [← mul_def, mul_one_sub_sub_mul_eq_of_mul_eq_one hT hS]
    _ ≤ S'.eSchattenNorm p * ENNReal.ofReal ‖1 - (T - S) * T'‖ :=
        eSchattenNorm_comp_le_mul_norm hp _ _
    _ ≤ S'.eSchattenNorm p * ENNReal.ofReal (1 + ‖T - S‖ * ‖T'‖) := by
        gcongr
        exact norm_one_sub_sub_mul_le T T' S
    _ = _ := mul_comm _ _

/-- If `T * T' = 1`, `S' * S = 1` and `S' ∈ S_p`, then `T' ∈ S_p`. -/
theorem IsSchatten.of_mul_eq_one (hp : 0 < p) (hT : T * T' = 1) (hS : S' * S = 1)
    (h : S'.IsSchatten p) : T'.IsSchatten p :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h)
    (eSchattenNorm_le_of_mul_eq_one hp hT hS)

/-- The real form of `ContinuousLinearMap.eSchattenNorm_le_of_mul_eq_one`. -/
theorem schattenNorm_le_of_mul_eq_one (hp : 0 < p) (hT : T * T' = 1) (hS : S' * S = 1)
    (h : S'.IsSchatten p) :
    T'.schattenNorm p ≤ (1 + ‖T - S‖ * ‖T'‖) * S'.schattenNorm p := by
  have h0 : 0 ≤ 1 + ‖T - S‖ * ‖T'‖ := by positivity
  rw [schattenNorm, schattenNorm, ← ENNReal.toReal_ofReal h0, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h)
    (eSchattenNorm_le_of_mul_eq_one hp hT hS)

end InnerProductSpace

end ContinuousLinearMap
