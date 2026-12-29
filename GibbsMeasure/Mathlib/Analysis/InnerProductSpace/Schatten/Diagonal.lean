/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.LpDiagonal
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Powers

/-!
# Schatten norms of diagonal operators on `ℓ²(I; F)`

Let `F` be a finite-dimensional complex Hilbert space and `D i` a bounded family of operators on
`F`. The diagonal operator `diag D = lp.diagonal D` on `ℓ²(I; F)` (a fibrewise multiplier) has,
for every even exponent `2N`, `N ≥ 1`,

  `‖diag D‖_{2N}^{2N} = ∑ᵢ ‖D i‖_{2N}^{2N}` in `[0, ∞]` (`lp.eSchattenNorm_diagonal_rpow`),

so `diag D ∈ S_{2N}` exactly when the right side is finite (`lp.isSchatten_diagonal_iff`), and
`‖diag D‖_{2N}^{2N} ≤ dim F · ∑ᵢ ‖D i‖^{2N}` (`lp.eSchattenNorm_diagonal_rpow_le`).

* If `∑ᵢ ‖D i‖^q < ∞` for some `q > 0`, then `diag D` is compact: off the finite set of large
  blocks it is small in norm, and on that set it is Hilbert–Schmidt
  (`lp.tendsto_approximationNumber_diagonal`).
* For compact `diag D`, `‖diag D‖_{2N}^{2N} = tr ((diag D)† diag D)^N`, computed in the Hilbert
  basis `δ_i ⊗ b_k` (`ContinuousLinearMap.tsum_enorm_inner_adjoint_comp_pow_apply_eq`).
* In finite dimensions `‖T‖_p^p ≤ dim E · ‖T‖^p`
  (`ContinuousLinearMap.eSchattenNorm_rpow_le_finrank_mul`).
-/

@[expose] public section

open Filter Topology Module ENNReal ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E]

/-- `aₙ(T) = 0` for `n ≥ dim E`. -/
theorem approximationNumber_eq_zero_of_finrank_le (T : E →L[𝕜] F) {n : ℕ}
    (hn : finrank 𝕜 E ≤ n) : T.approximationNumber n = 0 := by
  refine approximationNumber_eq_zero_of_rank_le ?_
  rw [LinearMap.rank, ← finrank_eq_rank, Nat.cast_le]
  exact (LinearMap.finrank_range_le _).trans hn

/-- An operator on a finite-dimensional space is compact: `aₙ(T) = 0` for `n ≥ dim E`. -/
theorem tendsto_approximationNumber_of_finiteDimensional (T : E →L[𝕜] F) :
    Tendsto T.approximationNumber atTop (𝓝 0) :=
  tendsto_atTop_of_eventually_const (i₀ := finrank 𝕜 E) fun _ hn ↦
    T.approximationNumber_eq_zero_of_finrank_le hn

/-- **`‖T‖_p^p ≤ dim E · ‖T‖^p`** in finite dimensions. -/
theorem eSchattenNorm_rpow_le_finrank_mul {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.eSchattenNorm p ^ p ≤ finrank 𝕜 E * ENNReal.ofReal ‖T‖ ^ p := by
  rw [eSchattenNorm_rpow hp, tsum_eq_sum (s := Finset.range (finrank 𝕜 E)) fun n hn ↦ by
    rw [T.approximationNumber_eq_zero_of_finrank_le (by simpa using hn), ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hp]]
  calc ∑ n ∈ Finset.range (finrank 𝕜 E), ENNReal.ofReal (T.approximationNumber n) ^ p
      ≤ ∑ _n ∈ Finset.range (finrank 𝕜 E), ENNReal.ofReal ‖T‖ ^ p :=
        Finset.sum_le_sum fun n _ ↦ by gcongr; exact approximationNumber_le_norm T n
    _ = finrank 𝕜 E * ENNReal.ofReal ‖T‖ ^ p := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end ContinuousLinearMap

namespace lp

variable {I F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `(diag D)^N (δ_n ⊗ u) = δ_n ⊗ (D n)^N u`. -/
theorem diagonal_pow_single [DecidableEq I] (D : I → F →L[ℂ] F) {C : ℝ} (hD : ∀ i, ‖D i‖ ≤ C)
    (N : ℕ) (n : I) (u : F) :
    (diagonal D hD ^ N) (lp.single 2 n u) = lp.single 2 n ((D n ^ N) u) := by
  induction N generalizing u with
  | zero => simp
  | succ N ih => rw [pow_succ, mul_apply_eq_comp, diagonal_single, ih, pow_succ, mul_apply_eq_comp]

variable [FiniteDimensional ℂ F]

/-- **A diagonal operator with `∑ᵢ ‖D i‖^q < ∞` is compact**: `aₙ(diag D) → 0`. -/
theorem tendsto_approximationNumber_diagonal (D : I → F →L[ℂ] F) {C : ℝ}
    (hD : ∀ i, ‖D i‖ ≤ C) {q : ℝ} (hq : 0 < q)
    (hsum : ∑' i, ENNReal.ofReal ‖D i‖ ^ q ≠ ∞) :
    Tendsto (diagonal D hD).approximationNumber atTop (𝓝 0) := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (approximationNumber_nonneg _ n), fun ε hε ↦ ?_⟩
  set S := {i | ENNReal.ofReal (ε / 2) ^ q ≤ ENNReal.ofReal ‖D i‖ ^ q} with hSdef
  have hS : S.Finite := ENNReal.finite_const_le_of_tsum_ne_top hsum
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (half_pos hε)) ENNReal.ofReal_ne_top).ne'
  have hoff : ∀ i ∉ S, ‖D i‖ ≤ ε / 2 := fun i hi ↦ by
    rw [hSdef, Set.mem_ofPred_eq, not_le, ENNReal.rpow_lt_rpow_iff hq,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)] at hi
    exact hi.le
  set DS : I → F →L[ℂ] F := fun i ↦ if i ∈ S then D i else 0 with hDSdef
  set DR : I → F →L[ℂ] F := fun i ↦ if i ∈ S then 0 else D i with hDRdef
  have hDS : ∀ i, ‖DS i‖ ≤ C := fun i ↦ by
    by_cases h : i ∈ S
    · simpa [hDSdef, h] using hD i
    · simpa [hDSdef, h] using (norm_nonneg _).trans (hD i)
  have hDR : ∀ i, ‖DR i‖ ≤ ε / 2 := fun i ↦ by
    by_cases h : i ∈ S
    · simpa [hDRdef, h] using (half_pos hε).le
    · simpa [hDRdef, h] using hoff i h
  have hsplit : diagonal D hD - diagonal DS hDS = diagonal DR hDR := by
    ext a i
    simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, diagonal_apply]
    by_cases h : i ∈ S <;> simp [hDSdef, hDRdef, h]
  set b := stdOrthonormalBasis ℂ F
  have hHS : Tendsto (diagonal DS hDS).approximationNumber atTop (𝓝 0) := by
    refine tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top
      (singleHilbertBasis (I := I) b) ?_
    have hzero : ∀ i ∉ hS.toFinset,
        ∑' k, ‖diagonal DS hDS (singleHilbertBasis (I := I) b (i, k))‖ₑ ^ 2 = 0 := by
      intro i hi
      have hi' : i ∉ S := by simpa using hi
      refine ENNReal.tsum_eq_zero.2 fun k ↦ ?_
      simp [diagonal_single, hDSdef, hi']
    rw [ENNReal.tsum_prod', tsum_eq_sum hzero]
    refine ENNReal.sum_ne_top.2 fun i _ ↦ ?_
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun k _ ↦ ENNReal.pow_ne_top enorm_ne_top
  filter_upwards [hHS.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have h1 := sub_le_iff_le_add'.1 ((le_abs_self _).trans
    (abs_approximationNumber_sub_le (diagonal D hD) (diagonal DS hDS) n))
  rw [hsplit] at h1
  calc (diagonal D hD).approximationNumber n
      ≤ (diagonal DS hDS).approximationNumber n + ‖diagonal DR hDR‖ := h1
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hn (norm_diagonal_le _ _ (half_pos hε).le)
    _ = ε := add_halves ε

/-- **The Schatten norm of a diagonal operator**: `‖diag D‖_{2N}^{2N} = ∑ᵢ ‖D i‖_{2N}^{2N}` for
`N ≥ 1`, in `[0, ∞]`. -/
theorem eSchattenNorm_diagonal_rpow (D : I → F →L[ℂ] F) {C : ℝ} (hD : ∀ i, ‖D i‖ ≤ C) {N : ℕ}
    (hN : N ≠ 0) :
    (diagonal D hD).eSchattenNorm (2 * N) ^ ((2 * N : ℕ) : ℝ) =
      ∑' i, (D i).eSchattenNorm (2 * N) ^ ((2 * N : ℕ) : ℝ) := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have hp : (0 : ℝ) < 2 * N := by positivity
  by_cases hc : Tendsto (diagonal D hD).approximationNumber atTop (𝓝 0)
  · set b := stdOrthonormalBasis ℂ F
    rw [← tsum_enorm_inner_adjoint_comp_pow_apply_eq (singleHilbertBasis (I := I) b) hc hN,
      ENNReal.tsum_prod']
    refine tsum_congr fun i ↦ ?_
    rw [← tsum_enorm_inner_adjoint_comp_pow_apply_eq b.toHilbertBasis
      ((D i).tendsto_approximationNumber_of_finiteDimensional) hN]
    simp only [← mul_def]
    refine tsum_congr fun k ↦ ?_
    rw [singleHilbertBasis_apply, adjoint_diagonal, diagonal_mul_diagonal, diagonal_pow_single,
      inner_single_single, ite_eq_left rfl, OrthonormalBasis.coe_toHilbertBasis]
  · rw [eSchattenNorm_eq_top_of_not_tendsto hp hc, ENNReal.top_rpow_of_pos (by positivity)]
    refine (not_ne_iff.1 fun hfin ↦ hc (tendsto_approximationNumber_diagonal D hD hp ?_)).symm
    refine ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun i ↦ ?_)
    rw [show ((2 * N : ℕ) : ℝ) = 2 * N by norm_num]
    gcongr
    exact ofReal_norm_le_eSchattenNorm hp (D i)

/-- **`diag D ∈ S_{2N}` iff `∑ᵢ ‖D i‖_{2N}^{2N} < ∞`**, `N ≥ 1`. -/
theorem isSchatten_diagonal_iff (D : I → F →L[ℂ] F) {C : ℝ} (hD : ∀ i, ‖D i‖ ≤ C) {N : ℕ}
    (hN : N ≠ 0) :
    (diagonal D hD).IsSchatten (2 * N) ↔
      ∑' i, (D i).eSchattenNorm (2 * N) ^ ((2 * N : ℕ) : ℝ) ≠ ∞ := by
  have hp : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  rw [← eSchattenNorm_diagonal_rpow D hD hN, IsSchatten, Ne, Ne,
    ENNReal.rpow_eq_top_iff_of_pos hp]

/-- **`‖diag D‖_{2N}^{2N} ≤ dim F · ∑ᵢ ‖D i‖^{2N}`**, `N ≥ 1`. -/
theorem eSchattenNorm_diagonal_rpow_le (D : I → F →L[ℂ] F) {C : ℝ} (hD : ∀ i, ‖D i‖ ≤ C)
    {N : ℕ} (hN : N ≠ 0) :
    (diagonal D hD).eSchattenNorm (2 * N) ^ ((2 * N : ℕ) : ℝ) ≤
      finrank ℂ F * ∑' i, ENNReal.ofReal ‖D i‖ ^ ((2 * N : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  rw [eSchattenNorm_diagonal_rpow D hD hN, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i ↦ ?_
  have h := (D i).eSchattenNorm_rpow_le_finrank_mul hp
  rwa [show ((2 * N : ℕ) : ℝ) = 2 * N by norm_num] at h ⊢

end lp
