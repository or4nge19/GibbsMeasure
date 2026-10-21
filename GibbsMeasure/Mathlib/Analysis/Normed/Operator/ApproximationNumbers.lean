/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Approximation numbers of bounded operators

The `n`-th approximation number of a bounded operator `T : E →L[𝕜] F` between normed spaces is
its distance to the operators of rank at most `n`:

  `aₙ(T) = inf {‖T - R‖ : rank R ≤ n}` (`ContinuousLinearMap.approximationNumber`).

On Hilbert spaces they are the singular values. Directly from the definition:

* `a₀(T) = ‖T‖` (`approximationNumber_zero`), `n ↦ aₙ(T)` is antitone, and `|aₙ(S) - aₙ(T)| ≤
  ‖S - T‖` (`abs_approximationNumber_sub_le`, `lipschitzWith_approximationNumber`);
* **Fan's inequalities** `a_{m+n}(A + B) ≤ aₘ(A) + aₙ(B)` (`approximationNumber_add_le`) and
  `a_{m+n}(A B) ≤ aₘ(A) aₙ(B)` (`approximationNumber_comp_le`);
* the ideal property `aₙ(A T B) ≤ ‖A‖ aₙ(T) ‖B‖` (`approximationNumber_comp_le_norm_mul`,
  `approximationNumber_comp_le_mul_norm`), and `aₙ(c T) = ‖c‖ aₙ(T)`;
* `aₙ(T) → 0` exactly when `T` is a norm limit of finite-rank operators
  (`tendsto_approximationNumber_iff`); such operators are compact
  (`isCompactOperator_of_tendsto_approximationNumber`).
-/

@[expose] public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The `n`-th approximation number `inf {‖T - R‖ : rank R ≤ n}`. -/
noncomputable def approximationNumber (T : E →L[𝕜] F) (n : ℕ) : ℝ :=
  ⨅ R : {R : E →L[𝕜] F // (R : E →ₗ[𝕜] F).rank ≤ n}, ‖T - R‖

variable {T : E →L[𝕜] F}

theorem rank_zero_le (n : ℕ) : ((0 : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ n := by
  simp

instance (n : ℕ) : Nonempty {R : E →L[𝕜] F // (R : E →ₗ[𝕜] F).rank ≤ n} :=
  ⟨⟨0, rank_zero_le n⟩⟩

theorem bddBelow_range_norm_sub (T : E →L[𝕜] F) (n : ℕ) :
    BddBelow (Set.range fun R : {R : E →L[𝕜] F // (R : E →ₗ[𝕜] F).rank ≤ n} ↦ ‖T - R‖) :=
  ⟨0, by rintro _ ⟨R, rfl⟩; exact norm_nonneg _⟩

theorem approximationNumber_le_norm_sub {R : E →L[𝕜] F} {n : ℕ}
    (hR : (R : E →ₗ[𝕜] F).rank ≤ n) : T.approximationNumber n ≤ ‖T - R‖ :=
  ciInf_le (bddBelow_range_norm_sub T n) ⟨R, hR⟩

theorem approximationNumber_nonneg (T : E →L[𝕜] F) (n : ℕ) : 0 ≤ T.approximationNumber n :=
  le_ciInf fun _ ↦ norm_nonneg _

theorem le_approximationNumber {T : E →L[𝕜] F} {n : ℕ} {c : ℝ}
    (h : ∀ R : E →L[𝕜] F, (R : E →ₗ[𝕜] F).rank ≤ n → c ≤ ‖T - R‖) :
    c ≤ T.approximationNumber n :=
  le_ciInf fun R ↦ h R R.2

theorem exists_norm_sub_lt {T : E →L[𝕜] F} {n : ℕ} {c : ℝ} (h : T.approximationNumber n < c) :
    ∃ R : E →L[𝕜] F, (R : E →ₗ[𝕜] F).rank ≤ n ∧ ‖T - R‖ < c := by
  obtain ⟨R, hR⟩ := exists_lt_of_ciInf_lt h
  exact ⟨R, R.2, hR⟩

/-- `aₙ(T) = 0` once `n ≥ rank T`. -/
theorem approximationNumber_eq_zero_of_rank_le {n : ℕ} (hT : (T : E →ₗ[𝕜] F).rank ≤ n) :
    T.approximationNumber n = 0 :=
  le_antisymm ((approximationNumber_le_norm_sub hT).trans_eq (by simp))
    (approximationNumber_nonneg T n)

theorem approximationNumber_le_norm (T : E →L[𝕜] F) (n : ℕ) : T.approximationNumber n ≤ ‖T‖ := by
  simpa using approximationNumber_le_norm_sub (T := T) (rank_zero_le n)

/-- `a₀(T) = ‖T‖`: the only operator of rank zero is zero. -/
theorem approximationNumber_zero (T : E →L[𝕜] F) : T.approximationNumber 0 = ‖T‖ := by
  refine le_antisymm (T.approximationNumber_le_norm 0) (le_approximationNumber fun R hR ↦ ?_)
  have h0 : (R : E →ₗ[𝕜] F) = 0 := by
    rw [Nat.cast_zero, nonpos_iff_eq_zero, LinearMap.rank, Submodule.rank_eq_zero,
      LinearMap.range_eq_bot] at hR
    exact hR
  have : R = 0 := ContinuousLinearMap.coe_injective (by rw [h0, toLinearMap_zero])
  rw [this, sub_zero]

theorem approximationNumber_antitone (T : E →L[𝕜] F) : Antitone T.approximationNumber :=
  fun _ _ hmn ↦ le_approximationNumber fun _ hR ↦
    approximationNumber_le_norm_sub (hR.trans (Nat.cast_le.2 hmn))

/-- **Lipschitz continuity**: `|aₙ(S) - aₙ(T)| ≤ ‖S - T‖`. -/
theorem abs_approximationNumber_sub_le (S T : E →L[𝕜] F) (n : ℕ) :
    |S.approximationNumber n - T.approximationNumber n| ≤ ‖S - T‖ := by
  have key : ∀ S T : E →L[𝕜] F, S.approximationNumber n ≤ T.approximationNumber n + ‖S - T‖ :=
    fun S T ↦ by
      have : S.approximationNumber n - ‖S - T‖ ≤ T.approximationNumber n :=
        le_approximationNumber fun R hR ↦ by
          have h1 := approximationNumber_le_norm_sub (T := S) hR
          have h2 : ‖S - R‖ ≤ ‖S - T‖ + ‖T - R‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub S T R
          linarith
      linarith
  rw [abs_sub_le_iff]
  exact ⟨by linarith [key S T], by linarith [key T S, norm_sub_rev S T]⟩

theorem lipschitzWith_approximationNumber (n : ℕ) :
    LipschitzWith 1 fun T : E →L[𝕜] F ↦ T.approximationNumber n :=
  LipschitzWith.of_dist_le_mul fun S T ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_approximationNumber_sub_le S T n

theorem continuous_approximationNumber (n : ℕ) :
    Continuous fun T : E →L[𝕜] F ↦ T.approximationNumber n :=
  (lipschitzWith_approximationNumber n).continuous

theorem rank_add_le_of_le {R R' : E →L[𝕜] F} {m n : ℕ} (hR : (R : E →ₗ[𝕜] F).rank ≤ m)
    (hR' : (R' : E →ₗ[𝕜] F).rank ≤ n) : ((R + R' : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ ↑(m + n) := by
  rw [toLinearMap_add, Nat.cast_add]
  exact (LinearMap.rank_add_le _ _).trans (add_le_add hR hR')

/-- **Fan's inequality for sums**: `a_{m+n}(A + B) ≤ aₘ(A) + aₙ(B)`. -/
theorem approximationNumber_add_le (A B : E →L[𝕜] F) (m n : ℕ) :
    (A + B).approximationNumber (m + n) ≤ A.approximationNumber m + B.approximationNumber n := by
  have h : ∀ R R' : E →L[𝕜] F, (R : E →ₗ[𝕜] F).rank ≤ m → (R' : E →ₗ[𝕜] F).rank ≤ n →
      (A + B).approximationNumber (m + n) ≤ ‖A - R‖ + ‖B - R'‖ := fun R R' hR hR' ↦ by
    refine (approximationNumber_le_norm_sub (rank_add_le_of_le hR hR')).trans ?_
    rw [show A + B - (R + R') = (A - R) + (B - R') by abel]
    exact norm_add_le _ _
  have h1 : ∀ R : E →L[𝕜] F, (R : E →ₗ[𝕜] F).rank ≤ m →
      (A + B).approximationNumber (m + n) - ‖A - R‖ ≤ B.approximationNumber n := fun R hR ↦
    le_approximationNumber fun R' hR' ↦ by linarith [h R R' hR hR']
  have h2 : (A + B).approximationNumber (m + n) - B.approximationNumber n ≤
      A.approximationNumber m := le_approximationNumber fun R hR ↦ by linarith [h1 R hR]
  linarith

theorem rank_comp_le_of_le_left (A : F →L[𝕜] G) {R : E →L[𝕜] F} {n : ℕ}
    (hR : (R : E →ₗ[𝕜] F).rank ≤ n) : ((A ∘L R : E →L[𝕜] G) : E →ₗ[𝕜] G).rank ≤ n := by
  rw [toLinearMap_comp, ← Cardinal.lift_le_nat_iff]
  exact (LinearMap.lift_rank_comp_le_right _ _).trans (Cardinal.lift_le_nat_iff.2 hR)

theorem rank_comp_le_of_le_right {R : F →L[𝕜] G} (B : E →L[𝕜] F) {n : ℕ}
    (hR : (R : F →ₗ[𝕜] G).rank ≤ n) : ((R ∘L B : E →L[𝕜] G) : E →ₗ[𝕜] G).rank ≤ n := by
  rw [toLinearMap_comp]
  exact (LinearMap.rank_comp_le_left _ _).trans hR

/-- **The ideal property, left factor**: `aₙ(A T) ≤ ‖A‖ aₙ(T)`. -/
theorem approximationNumber_comp_le_norm_mul (A : F →L[𝕜] G) (T : E →L[𝕜] F) (n : ℕ) :
    (A ∘L T).approximationNumber n ≤ ‖A‖ * T.approximationNumber n := by
  rcases (norm_nonneg A).eq_or_lt with hA | hA
  · rw [← hA, zero_mul, norm_eq_zero.1 hA.symm]
    simpa using approximationNumber_le_norm ((0 : F →L[𝕜] G) ∘L T) n
  rw [← div_le_iff₀' hA]
  refine le_approximationNumber fun R hR ↦ ?_
  rw [div_le_iff₀' hA]
  refine (approximationNumber_le_norm_sub (rank_comp_le_of_le_left A hR)).trans ?_
  rw [← comp_sub]
  exact opNorm_comp_le _ _

/-- **The ideal property, right factor**: `aₙ(T B) ≤ aₙ(T) ‖B‖`. -/
theorem approximationNumber_comp_le_mul_norm (T : F →L[𝕜] G) (B : E →L[𝕜] F) (n : ℕ) :
    (T ∘L B).approximationNumber n ≤ T.approximationNumber n * ‖B‖ := by
  rcases (norm_nonneg B).eq_or_lt with hB | hB
  · rw [← hB, mul_zero, norm_eq_zero.1 hB.symm]
    simpa using approximationNumber_le_norm (T ∘L (0 : E →L[𝕜] F)) n
  rw [← div_le_iff₀ hB]
  refine le_approximationNumber fun R hR ↦ ?_
  rw [div_le_iff₀ hB]
  refine (approximationNumber_le_norm_sub (rank_comp_le_of_le_right B hR)).trans ?_
  rw [← sub_comp]
  exact opNorm_comp_le _ _

/-- **Fan's inequality for products**: `a_{m+n}(A B) ≤ aₘ(A) aₙ(B)`. -/
theorem approximationNumber_comp_le (A : F →L[𝕜] G) (B : E →L[𝕜] F) (m n : ℕ) :
    (A ∘L B).approximationNumber (m + n) ≤ A.approximationNumber m * B.approximationNumber n := by
  have key : ∀ R R' , ((R : F →L[𝕜] G) : F →ₗ[𝕜] G).rank ≤ m →
      ((R' : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ n →
      (A ∘L B).approximationNumber (m + n) ≤ ‖A - R‖ * ‖B - R'‖ := fun R R' hR hR' ↦ by
    have hrank : ((R ∘L B + (A - R) ∘L R' : E →L[𝕜] G) : E →ₗ[𝕜] G).rank ≤ ↑(m + n) :=
      rank_add_le_of_le (rank_comp_le_of_le_right B hR) (rank_comp_le_of_le_left _ hR')
    refine (approximationNumber_le_norm_sub hrank).trans ?_
    rw [show A ∘L B - (R ∘L B + (A - R) ∘L R') = (A - R) ∘L (B - R') by
      rw [comp_sub, sub_comp, sub_comp]; abel]
    exact opNorm_comp_le _ _
  set a := A.approximationNumber m
  set b := B.approximationNumber n
  have ha := A.approximationNumber_nonneg m
  have hb := B.approximationNumber_nonneg n
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := min 1 (δ / (a + b + 1))
  have hε : 0 < ε := lt_min one_pos (div_pos hδ (by linarith))
  obtain ⟨R, hR, hRa⟩ := exists_norm_sub_lt (show a < a + ε by linarith)
  obtain ⟨R', hR', hRb⟩ := exists_norm_sub_lt (show b < b + ε by linarith)
  have h1 : ε * (a + b + ε) ≤ δ := by
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ δ / (a + b + 1) := min_le_right _ _
    calc ε * (a + b + ε) ≤ ε * (a + b + 1) := by gcongr
      _ ≤ δ / (a + b + 1) * (a + b + 1) := by gcongr
      _ = δ := div_mul_cancel₀ _ (by linarith)
  calc (A ∘L B).approximationNumber (m + n) ≤ ‖A - R‖ * ‖B - R'‖ := key R R' hR hR'
    _ ≤ (a + ε) * (b + ε) := mul_le_mul hRa.le hRb.le (norm_nonneg _) (by linarith)
    _ ≤ a * b + δ := by nlinarith

theorem approximationNumber_smul (c : 𝕜) (T : E →L[𝕜] F) (n : ℕ) :
    (c • T).approximationNumber n = ‖c‖ * T.approximationNumber n := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, norm_zero, zero_mul]
    exact le_antisymm ((approximationNumber_le_norm _ n).trans_eq norm_zero)
      (approximationNumber_nonneg _ n)
  have h : ∀ (c : 𝕜) (S : E →L[𝕜] F), (c • S).approximationNumber n ≤
      ‖c‖ * S.approximationNumber n := fun c S ↦ by
    have := approximationNumber_comp_le_norm_mul (c • ContinuousLinearMap.id 𝕜 F) S n
    rw [smul_comp, id_comp] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (approximationNumber_nonneg S n))
    exact (opNorm_smul_le c _).trans (mul_le_of_le_one_right (norm_nonneg c) norm_id_le)
  refine le_antisymm (h c T) ?_
  have := h c⁻¹ (c • T)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at this
  have hc' := norm_pos_iff.2 hc
  calc ‖c‖ * T.approximationNumber n ≤ ‖c‖ * (‖c‖⁻¹ * (c • T).approximationNumber n) :=
        mul_le_mul_of_nonneg_left this hc'.le
    _ = (c • T).approximationNumber n := by rw [← mul_assoc, mul_inv_cancel₀ hc'.ne', one_mul]

theorem approximationNumber_neg (T : E →L[𝕜] F) (n : ℕ) :
    (-T).approximationNumber n = T.approximationNumber n := by
  rw [← neg_one_smul 𝕜 T, approximationNumber_smul, norm_neg, norm_one, one_mul]

/-! ### Approximable operators -/

/-- `aₙ(T) → 0` exactly when `T` is a norm limit of operators of finite rank. -/
theorem tendsto_approximationNumber_iff {T : E →L[𝕜] F} :
    Tendsto T.approximationNumber atTop (𝓝 0) ↔
      ∀ ε > 0, ∃ R : E →L[𝕜] F, (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0 ∧ ‖T - R‖ < ε := by
  constructor
  · intro h ε hε
    obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
    obtain ⟨R, hR, hRT⟩ := exists_norm_sub_lt hn
    exact ⟨R, hR.trans_lt (Cardinal.natCast_lt_aleph0), hRT⟩
  · intro h
    refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
      ha.trans_le (approximationNumber_nonneg T n), fun a ha ↦ ?_⟩
    obtain ⟨R, hR, hRT⟩ := h a ha
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hR
    refine eventually_atTop.2 ⟨n, fun k hk ↦ ?_⟩
    exact (approximationNumber_le_norm_sub (hn.le.trans (Nat.cast_le.2 hk))).trans_lt hRT

theorem exists_tendsto_of_tendsto_approximationNumber {T : E →L[𝕜] F}
    (h : Tendsto T.approximationNumber atTop (𝓝 0)) :
    ∃ R : ℕ → E →L[𝕜] F, (∀ m, (R m : E →ₗ[𝕜] F).rank < Cardinal.aleph0) ∧
      Tendsto R atTop (𝓝 T) := by
  have h' := tendsto_approximationNumber_iff.1 h
  choose R hR hRT using fun m : ℕ ↦ h' (1 / (m + 1)) Nat.one_div_pos_of_nat
  refine ⟨R, hR, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_sub_rev]
  exact (hRT m).le

/-- An operator of finite rank is compact. -/
theorem isCompactOperator_of_rank_lt_aleph0 [ProperSpace 𝕜] {R : E →L[𝕜] F}
    (hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0) : IsCompactOperator R := by
  have : FiniteDimensional 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F)) :=
    Module.rank_lt_aleph0_iff.1 hR
  have := FiniteDimensional.proper 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F))
  change IsCompactOperator (R : E →ₗ[𝕜] F)
  rw [isCompactOperator_iff_image_closedBall_subset_compact (R : E →ₗ[𝕜] F) one_pos]
  set K := (LinearMap.range (R : E →ₗ[𝕜] F)).subtype ''
    Metric.closedBall (0 : LinearMap.range (R : E →ₗ[𝕜] F)) ‖R‖
  refine ⟨K, (ProperSpace.isCompact_closedBall _ _).image
    (LinearMap.range (R : E →ₗ[𝕜] F)).subtype.continuous_of_finiteDimensional, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨R x, x, rfl⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (R.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg R) hx)

/-- A norm limit of finite-rank operators is compact. -/
theorem isCompactOperator_of_tendsto_approximationNumber [ProperSpace 𝕜] [CompleteSpace F]
    {T : E →L[𝕜] F}
    (h : Tendsto T.approximationNumber atTop (𝓝 0)) : IsCompactOperator T := by
  obtain ⟨R, hR, hRT⟩ := exists_tendsto_of_tendsto_approximationNumber h
  exact isCompactOperator_of_tendsto hRT
    (Eventually.of_forall fun m ↦ isCompactOperator_of_rank_lt_aleph0 (hR m))

end ContinuousLinearMap
