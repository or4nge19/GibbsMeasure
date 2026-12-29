/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchattenClass

/-!
# Schatten norms of `T` and of `T† T`

For a bounded operator `T` between Hilbert spaces, every approximation number of `T` is controlled
by the one of `T† T`:

  `aₙ(T)² ≤ aₙ(T† T)` (`ContinuousLinearMap.approximationNumber_sq_le_adjoint_comp_self`).

If `G` has rank at most `n`, then `T` agrees with `T (1 - P)` (rank at most `n`) up to `T P`,
`P` the projection onto `ker G`, and `‖T P x‖² = re ⟪(T† T - G) P x, P x⟫ ≤ ‖T† T - G‖ ‖x‖²`.
No compactness is assumed. Hence

* `‖T‖_{2p}^{2p} ≤ ‖T† T‖_p^p` (`ContinuousLinearMap.eSchattenNorm_rpow_two_mul_le`), and
  `T ∈ S_{2p}` when `T† T ∈ S_p` or `T T† ∈ S_p`
  (`ContinuousLinearMap.IsSchatten.of_adjoint_comp_self`,
  `ContinuousLinearMap.IsSchatten.of_comp_adjoint`);
* in particular `T ∈ S₄` when `T T†` is Hilbert–Schmidt, the form in which the Schatten-four
  memberships of resolvent-times-multiplication operators are proved.

For compact `T` the inequality is an equality (`sₙ(T† T) = sₙ(T)²`,
`ContinuousLinearMap.approximationNumber_adjoint_comp_self_pow`).
-/

@[expose] public section

open Filter Topology Module Submodule
open scoped ENNReal InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

omit [CompleteSpace E] in
/-- `rank (Kᗮ projection) ≤ rank G` for `K = ker G`: `G` is injective on `Kᗮ`. -/
theorem rank_starProjection_orthogonal_ker_le (G : E →L[𝕜] E)
    [(LinearMap.ker (G : E →ₗ[𝕜] E))ᗮ.HasOrthogonalProjection] :
    (((LinearMap.ker (G : E →ₗ[𝕜] E))ᗮ.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E).rank ≤
      (G : E →ₗ[𝕜] E).rank := by
  set K := LinearMap.ker (G : E →ₗ[𝕜] E)
  set f : Kᗮ →ₗ[𝕜] E := (G : E →ₗ[𝕜] E) ∘ₗ Kᗮ.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxK : (x : E) ∈ K := hx
    have h := (Submodule.inf_orthogonal_eq_bot K).le ⟨hxK, x.2⟩
    exact Subtype.ext ((Submodule.mem_bot 𝕜).1 h)
  have h1 : LinearMap.range ((Kᗮ.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) ≤ Kᗮ := by
    rintro _ ⟨y, rfl⟩
    exact Kᗮ.starProjection_apply_mem y
  have h2 : LinearMap.range f ≤ LinearMap.range (G : E →ₗ[𝕜] E) :=
    LinearMap.range_comp_le_range _ _
  calc (((Kᗮ.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E)).rank
      ≤ Module.rank 𝕜 Kᗮ := Submodule.rank_mono h1
    _ = Module.rank 𝕜 (LinearMap.range f) := (rank_range_of_injective f hf).symm
    _ ≤ (G : E →ₗ[𝕜] E).rank := Submodule.rank_mono h2

/-- **`aₙ(T)² ≤ aₙ(T† T)`**, for every bounded `T` between Hilbert spaces. -/
theorem approximationNumber_sq_le_adjoint_comp_self (T : E →L[𝕜] F) (n : ℕ) :
    T.approximationNumber n ^ 2 ≤ (T† ∘L T).approximationNumber n := by
  refine le_approximationNumber fun G hG ↦ ?_
  set K := LinearMap.ker (G : E →ₗ[𝕜] E)
  have hKc : IsClosed (K : Set E) := G.isClosed_ker
  have : CompleteSpace K := hKc.completeSpace_coe
  set P := K.starProjection
  have hrank : ((T ∘L Kᗮ.starProjection : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ n :=
    rank_comp_le_of_le_left T ((rank_starProjection_orthogonal_ker_le G).trans hG)
  have hTP : T - T ∘L Kᗮ.starProjection = T ∘L P := by
    rw [starProjection_orthogonal, comp_sub, comp_id, sub_sub_cancel]
  set ε := ‖T† ∘L T - G‖
  have hbound : ∀ x, ‖(T ∘L P) x‖ ≤ √ε * ‖x‖ := fun x ↦ by
    have hPx : G (P x) = 0 := K.starProjection_apply_mem x
    have hsq : ‖(T ∘L P) x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
      rw [comp_apply, apply_norm_sq_eq_inner_adjoint_left]
      have e : (T† ∘L T) (P x) = (T† ∘L T - G) (P x) := by rw [sub_apply, hPx, sub_zero]
      rw [e]
      calc RCLike.re ⟪(T† ∘L T - G) (P x), P x⟫_𝕜
          ≤ ‖(T† ∘L T - G) (P x)‖ * ‖P x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ε * ‖P x‖ * ‖P x‖ := by gcongr; exact le_opNorm _ _
        _ = ε * ‖P x‖ ^ 2 := by ring
        _ ≤ ε * ‖x‖ ^ 2 := by gcongr; exact K.norm_starProjection_apply_le x
    calc ‖(T ∘L P) x‖ = √(‖(T ∘L P) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(ε * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √ε * ‖x‖ := by rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hnorm : ‖T ∘L P‖ ≤ √ε := opNorm_le_bound _ (Real.sqrt_nonneg _) hbound
  calc T.approximationNumber n ^ 2 ≤ ‖T - T ∘L Kᗮ.starProjection‖ ^ 2 :=
        pow_le_pow_left₀ (approximationNumber_nonneg _ _) (approximationNumber_le_norm_sub hrank) 2
    _ ≤ √ε ^ 2 := by rw [hTP]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ε := Real.sq_sqrt (norm_nonneg _)

/-- **`‖T‖_{2p}^{2p} ≤ ‖T† T‖_p^p`**. -/
theorem eSchattenNorm_rpow_two_mul_le {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.eSchattenNorm (2 * p) ^ (2 * p) ≤ (T† ∘L T).eSchattenNorm p ^ p := by
  rw [eSchattenNorm_rpow (by positivity), eSchattenNorm_rpow hp]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  rw [ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (approximationNumber_nonneg _ _)
    (by norm_num : (0 : ℝ) ≤ 2)]
  gcongr
  rw [Real.rpow_two]
  exact approximationNumber_sq_le_adjoint_comp_self T n

/-- `T ∈ S_{2p}` when `T† T ∈ S_p`. -/
theorem IsSchatten.of_adjoint_comp_self {p : ℝ} (hp : 0 < p) {T : E →L[𝕜] F}
    (hT : (T† ∘L T).IsSchatten p) : T.IsSchatten (2 * p) := by
  have h := eSchattenNorm_rpow_two_mul_le hp T
  have hfin : (T† ∘L T).eSchattenNorm p ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le hT
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h
  exact hfin (top_le_iff.1 h)

/-- `T ∈ S_{2p}` when `T T† ∈ S_p`. -/
theorem IsSchatten.of_comp_adjoint {p : ℝ} (hp : 0 < p) {T : E →L[𝕜] F}
    (hT : (T ∘L T†).IsSchatten p) : T.IsSchatten (2 * p) := by
  have h : (T†† ∘L T†).IsSchatten p := by rwa [adjoint_adjoint]
  have h2 := IsSchatten.of_adjoint_comp_self hp h
  rwa [IsSchatten, eSchattenNorm_adjoint] at h2

end ContinuousLinearMap
