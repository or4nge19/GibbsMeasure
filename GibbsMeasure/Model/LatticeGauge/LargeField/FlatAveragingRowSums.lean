/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingDifferences

/-!
# The row sums of the flat kernel differences

YM3/YM3_main.tex @5d883a6, prop:flat-complex-averaging (iii), the third line of
eq:flat-complex-linear-kernels, `∑_b |(Q_k(𝐔) - Q_k(𝟏))(c, b)| ≤ C_av a'` (L18826–18827), proof
L19166–19170: "Their holomorphic differences from the value at `A' = 0` vanish there and are
bounded by `4` in the row norm … The Schwarz estimate on each complex line gives the other two
bounds when `C_av ≥ 4/c_av`."

* `sum_norm_measuredKernelOfCLM_sub_le_of_analyticOnNhd`: the Schwarz estimate for one row of the
  kernel of a holomorphic family of maps of forms, in the row norm `∑_b ‖K(c, b)‖` (the row read in
  `PiLp 1` along unit test vectors nearly attaining each entry's norm);
* `flatComplexAveraging_linearKernels_sum_sub`: the third line of eq:flat-complex-linear-kernels.

The source is at `d = 3`; here `d = #ι ≤ 3`.
-/

@[expose] public section

open NormedSpace Finset Metric Set

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The Schwarz estimate for one row of a kernel in the row norm**: for a family `T` of maps of
forms whose entries `x ↦ T x (δ_b v)(c)` are holomorphic on the ball `‖x‖ < R` of a complex
normed space, with row sums `∑_b ‖K(T x)(c, b)‖ ≤ M` there,
`∑_b ‖K(T x)(c, b) - K(T 0)(c, b)‖ ≤ 2M ‖x‖ / R`. -/
theorem sum_norm_measuredKernelOfCLM_sub_le_of_analyticOnNhd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (T : E → Form ι n (ι → ZMod N₁) →L[ℂ] Form ι n (ι → ZMod N₂))
    (c : LatticeLink (ι → ZMod N₂) ι) {R M : ℝ}
    (hT : ∀ (b : LatticeLink (ι → ZMod N₁) ι) (v : tracelessSubmodule n),
      AnalyticOnNhd ℂ (fun x ↦ (T x (Pi.single b v) c : Matrix n n ℂ)) (ball 0 R))
    (hM : ∀ x ∈ ball (0 : E) R,
      ∑ b, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T x).restrictScalars ℝ) c b‖ ≤ M)
    {x : E} (hx : x ∈ ball (0 : E) R) :
    ∑ b, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T x).restrictScalars ℝ) c b -
      Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T 0).restrictScalars ℝ) c b‖ ≤
        2 * M / R * ‖x‖ := by
  have hR : 0 < R := pos_of_mem_ball hx
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set nb := (Fintype.card (LatticeLink (ι → ZMod N₁) ι) : ℝ) with hnb
  have hnb0 : 0 ≤ nb := Nat.cast_nonneg _
  set ε' := ε / (nb + 1) with hε'def
  have hε' : 0 < ε' := by positivity
  have hv : ∀ b : LatticeLink (ι → ZMod N₁) ι, ∃ v : tracelessSubmodule n, ‖v‖ ≤ 1 ∧
      ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T x).restrictScalars ℝ) c b -
        Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T 0).restrictScalars ℝ) c b‖ - ε' <
      ‖(Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T x).restrictScalars ℝ) c b -
        Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T 0).restrictScalars ℝ) c b) v‖ :=
    fun b ↦ by
      obtain ⟨v, hv1, hv2⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm
        (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T x).restrictScalars ℝ) c b -
          Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T 0).restrictScalars ℝ) c b)
        (r := ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T x).restrictScalars ℝ) c b -
          Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T 0).restrictScalars ℝ) c b‖ - ε')
        (by linarith)
      exact ⟨v, hv1.le, hv2⟩
  choose v hv1 hv2 using hv
  set G : E → PiLp 1 (fun _ : LatticeLink (ι → ZMod N₁) ι ↦ Matrix n n ℂ) := fun y ↦
    WithLp.toLp 1 (fun b ↦ (T y (Pi.single b (v b)) c : Matrix n n ℂ)) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 R) := by
    have h : DifferentiableOn ℂ (fun y ↦ fun b ↦ (T y (Pi.single b (v b)) c : Matrix n n ℂ))
        (ball 0 R) := differentiableOn_pi.2 fun b ↦ (hT b (v b)).differentiableOn
    exact ((PiLp.continuousLinearEquiv 1 ℂ
      (fun _ : LatticeLink (ι → ZMod N₁) ι ↦ Matrix n n ℂ)).symm.differentiable
      ).comp_differentiableOn h
  have hval : ∀ y b, ‖(T y (Pi.single b (v b)) c : Matrix n n ℂ)‖ ≤
      ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T y).restrictScalars ℝ) c b‖ := fun y b ↦ by
    have h := (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T y).restrictScalars ℝ) c b).le_opNorm
      (v b)
    rw [measuredKernelOfCLM_one_restrictScalars_apply] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (hv1 b))
  have hGn : ∀ y ∈ ball (0 : E) R, ‖G y‖ ≤ M := fun y hy ↦ by
    rw [PiLp.norm_eq_of_L1]
    exact (Finset.sum_le_sum fun b _ ↦ hval y b).trans (hM y hy)
  have hmaps : MapsTo G (ball 0 R) (closedBall (G 0) (2 * M)) := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖G y - G 0‖ ≤ ‖G y‖ + ‖G 0‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hGn y hy) (hGn 0 (mem_ball_self hR))
      _ = 2 * M := by ring
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hGd hmaps hx
  rw [dist_zero_right, PiLp.dist_eq_of_L1] at hS
  have hD : ∀ b, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T x).restrictScalars ℝ) c b -
      Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T 0).restrictScalars ℝ) c b‖ <
      dist (G x b) (G 0 b) + ε' := fun b ↦ by
    have h2 := hv2 b
    rw [_root_.sub_apply, measuredKernelOfCLM_one_restrictScalars_apply,
      measuredKernelOfCLM_one_restrictScalars_apply] at h2
    have e : dist (G x b) (G 0 b) = ‖T x (Pi.single b (v b)) c - T 0 (Pi.single b (v b)) c‖ :=
      by rw [dist_eq_norm]; rfl
    rw [e]
    linarith
  calc ∑ b, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T x).restrictScalars ℝ) c b -
        Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T 0).restrictScalars ℝ) c b‖
      ≤ ∑ b, (dist (G x b) (G 0 b) + ε') := Finset.sum_le_sum fun b _ ↦ (hD b).le
    _ = ∑ b, dist (G x b) (G 0 b) + nb * ε' := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < 2 * M / R * ‖x‖ + ε := by
        have h1 : nb * ε' < ε := by
          rw [hε'def, mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
        linarith

variable [Nonempty n] (L : ℕ) [NeZero L]

/-- **prop:flat-complex-averaging (iii), third line of eq:flat-complex-linear-kernels** (YM3
L18826–18827, proof L19166–19170; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for `‖A'‖_∞ < c_av`,
`∑_b ‖(Q_k(e^{iηA'}) - Q_k(e^{iη·0}))(c, b)‖ ≤ C_av ‖A'‖_∞`, `Q_k = η 𝐐(W_{k-1}) ⋯ 𝐐(W_0)`. -/
theorem flatComplexAveraging_linearKernels_sum_sub (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L) (N : ℕ) [NeZero N] (m k : ℕ)
    {A' : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    ∑ b, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))).restrictScalars ℝ) c b -
      Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))))
          l : Matrix n n ℂ))).restrictScalars ℝ) c b‖ ≤
      flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖ := by
  have h := sum_norm_measuredKernelOfCLM_sub_le_of_analyticOnNhd
    (fun A'' : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
      ((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A'') l : Matrix n n ℂ))) c
    (R := flatAveragingRadius (Fintype.card ι) L) (M := 2)
    (fun b v ↦ analyticOnNhd_flatLinearization_apply L hn hL N m k c (Pi.single b v))
    (fun X hX ↦ ((flatComplexAveraging_linearKernels L hn hd hL N m k
      (mem_ball_zero_iff.1 hX)).1 c).trans (min_le_left _ _))
    (mem_ball_zero_iff.2 hA')
  refine h.trans ?_
  have hC : 4 / flatAveragingRadius (Fintype.card ι) L ≤
      flatAveragingKernelConstant (Fintype.card ι) L :=
    (le_max_right _ _).trans (le_max_left _ _)
  calc 2 * 2 / flatAveragingRadius (Fintype.card ι) L * ‖A'‖ =
        4 / flatAveragingRadius (Fintype.card ι) L * ‖A'‖ := by ring
    _ ≤ flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖ :=
        mul_le_mul_of_nonneg_right hC (norm_nonneg A')

end LatticeGauge.LargeField
