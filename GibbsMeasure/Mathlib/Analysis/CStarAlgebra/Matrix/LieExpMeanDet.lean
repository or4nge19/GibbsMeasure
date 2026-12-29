/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMean
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SeriesLogTrace
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DetExp
public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.LipschitzOnClosedBall
public import GibbsMeasure.Mathlib.Topology.Separation.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The exponential mean of special matrices is special

For matrices of size at most three with the `L²` operator norm, the existing mean
`NormedSpace.lieExpMean ⊤` of a family of units of determinant one, of relative diameter at most
`1/40` to one member, has determinant one (the `Gᶜ = SL(n, ℂ)` clause of the logarithmic mean):

* `Matrix.trace_seriesLog_mul_exp_neg_eq_zero`: on the printed `1/8` ball, a traceless `Y` and a
  special `T` with `‖T - 1‖ ≤ 1/40` give a traceless `log (T e^{-Y})`;
* `Matrix.exists_trace_eq_zero_sum_seriesLog_mul_exp_neg_eq_zero`: so the mean contraction
  `Y ↦ Y + (#ι)⁻¹ ∑ log (T_j e^{-Y})` preserves the traceless matrices of the `1/8` ball, and its
  fixed point is traceless;
* `Matrix.det_lieExpMean_top_eq_one`: `det (lieExpMean ⊤ V) = 1` (the solution of the mean
  equation is unique in the `1/8` ball, `NormedSpace.existsUnique_seriesLog_mean_eq_zero`, and
  `lieExpMean ⊤ V = e^{Y*} V_{j₀}`, `NormedSpace.exists_lieExpMean_top_eq_exp_mul`).

The size bound is the one of `Matrix.trace_seriesLog_eq_zero_of_det_eq_one`: for large sizes a
special matrix near `1` can have a logarithm of trace `2πi`.
-/

@[expose] public section

open NormedSpace Metric Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of the actual exponential mean satisfies the geometric-mean equation,
at every matrix size. This identity does not select a root of that equation. -/
theorem det_lieExpMean_top_pow_card [Fintype ι] (V : ι → (Matrix n n ℂ)ˣ) (j₀ : ι)
    (hV : ∀ j, ‖(V j : Matrix n n ℂ) * (↑(V j₀)⁻¹ : Matrix n n ℂ) - 1‖ ≤ 1 / 40) :
    (lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ))
      (fun j ↦ (V j : Matrix n n ℂ))).det ^ Fintype.card ι = ∏ j, (V j : Matrix n n ℂ).det := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp only [Matrix.det_isEmpty, one_pow, prod_const_one]
  obtain ⟨u, hu, hdist, hsum⟩ := exists_units_lieExpMean_top V j₀ le_rfl hV
  have hprod : ∏ j, ((V j : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ)).det = 1 := by
    have htr := congrArg Matrix.trace hsum
    rw [Matrix.trace_sum, Matrix.trace_zero] at htr
    have hexp := congrArg Complex.exp htr
    rw [Complex.exp_sum, Complex.exp_zero] at hexp
    convert hexp using 1
    apply prod_congr rfl
    intro j _
    exact (exp_trace_seriesLog ((hdist j).trans_lt (by norm_num))).symm
  rw [← hu]
  calc
    (u : Matrix n n ℂ).det ^ Fintype.card ι =
        ∏ j, (((V j : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ)).det *
          (u : Matrix n n ℂ).det) := by
      rw [prod_mul_distrib, hprod, one_mul, prod_const, card_univ]
    _ = ∏ j, (V j : Matrix n n ℂ).det := by
      apply prod_congr rfl
      intro j _
      rw [← Matrix.det_mul, mul_assoc, Units.inv_mul, mul_one]

/-- Along a continuous germ of the actual mean, fixing each input determinant fixes the
mean determinant locally, at every matrix size. Continuity selects the root of the
geometric-mean equation; no rank-dependent choice of logarithm is needed. -/
theorem eventually_det_lieExpMean_top_eq_of_det [Fintype ι]
    {P : Type*} [TopologicalSpace P] {p : P} (V : P → ι → (Matrix n n ℂ)ˣ) (j₀ : ι)
    (hmean : ContinuousAt (fun q ↦ lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ))
      (fun j ↦ (V q j : Matrix n n ℂ))) p)
    (hV₀ : ∀ j, ‖(V p j : Matrix n n ℂ) * (↑(V p j₀)⁻¹ : Matrix n n ℂ) - 1‖ ≤ 1 / 40)
    (hV : ∀ᶠ q in 𝓝 p, ∀ j,
      ‖(V q j : Matrix n n ℂ) * (↑(V q j₀)⁻¹ : Matrix n n ℂ) - 1‖ ≤ 1 / 40)
    (hdet : ∀ᶠ q in 𝓝 p, ∀ j, (V q j : Matrix n n ℂ).det = (V p j : Matrix n n ℂ).det) :
    ∀ᶠ q in 𝓝 p,
      (lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ))
        (fun j ↦ (V q j : Matrix n n ℂ))).det =
      (lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ))
        (fun j ↦ (V p j : Matrix n n ℂ))).det := by
  have : Nonempty ι := ⟨j₀⟩
  let av := fun q ↦ (lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ))
    (fun j ↦ (V q j : Matrix n n ℂ))).det
  have hfinite : Set.Finite {z : ℂ | z ^ Fintype.card ι = av p ^ Fintype.card ι} := by
    have hp := Polynomial.tendstoCofinite_of_natDegree_ne_zero
      ((Polynomial.X : Polynomial ℂ) ^ Fintype.card ι) (by simp [Fintype.card_ne_zero])
    have hs := (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mp hp
      (av p ^ Fintype.card ι)
    simpa only [Set.preimage, Set.mem_singleton_iff, Polynomial.eval_pow,
      Polynomial.eval_X] using hs
  have hmem : ∀ᶠ q in 𝓝 p,
      av q ∈ {z : ℂ | z ^ Fintype.card ι = av p ^ Fintype.card ι} := by
    filter_upwards [hV, hdet] with q hq hqd
    rw [det_lieExpMean_top_pow_card (V q) j₀ hq,
      det_lieExpMean_top_pow_card (V p) j₀ hV₀]
    exact prod_congr rfl fun j _ ↦ hqd j
  exact ((continuous_id.matrix_det).continuousAt.comp hmean).tendsto
    |>.eventuallyEq_const_of_eventually_mem_finite hfinite hmem

/-- **On the printed ball the logarithm of `T e^{-Y}` is traceless**: if `‖T - 1‖ ≤ 1/40`,
`‖Y‖ ≤ 1/8`, `det T = 1`, `tr Y = 0` and `#n ≤ 3`, then `tr log (T e^{-Y}) = 0`. -/
theorem trace_seriesLog_mul_exp_neg_eq_zero {T Y : Matrix n n ℂ} (hT : ‖T - 1‖ ≤ 1 / 40)
    (hY : ‖Y‖ ≤ 1 / 8) (hdet : T.det = 1) (htr : Y.trace = 0) (hn : Fintype.card n < 4) :
    (seriesLog ℂ (T * exp (-Y))).trace = 0 := by
  rcases isEmpty_or_nonempty n with hne | hne
  · simp [Matrix.trace]
  have h1 := norm_mul_exp_neg_sub_one_lt_one_sixth hT hY
  refine trace_seriesLog_eq_zero_of_det_eq_one (h1.trans (by norm_num)) ?_ hn
  simp only [Matrix.det_mul, Matrix.det_exp_l2Op, Matrix.trace_neg, htr, neg_zero,
    Complex.exp_zero, mul_one, hdet]

/-- **The mean contraction has a traceless fixed point** (special inputs, `#n ≤ 3`): if every
`T_j` has determinant one and `‖T_j - 1‖ ≤ 1/40`, some traceless `Y` with `‖Y‖ ≤ 1/8` solves
`∑_j log (T_j e^{-Y}) = 0`. -/
theorem exists_trace_eq_zero_sum_seriesLog_mul_exp_neg_eq_zero [Fintype ι] [Nonempty ι]
    (T : ι → Matrix n n ℂ) (hT : ∀ j, ‖T j - 1‖ ≤ 1 / 40) (hdet : ∀ j, (T j).det = 1)
    (hn : Fintype.card n < 4) :
    ∃ Y : Matrix n n ℂ, ‖Y‖ ≤ 1 / 8 ∧ Y.trace = 0 ∧
      ∑ j, seriesLog ℂ (T j * exp (-Y)) = 0 := by
  rcases isEmpty_or_nonempty n with hne | hne
  · exact ⟨0, by simp, by simp [Matrix.trace], Subsingleton.elim _ _⟩
  let f : Matrix n n ℂ → Matrix n n ℂ := fun Y ↦ Y + (Fintype.card ι : ℝ)⁻¹ •
    ∑ j, seriesLog ℂ (T j * exp (-Y))
  let C : Set (Matrix n n ℂ) := closedBall 0 (1 / 8) ∩ {Y | Y.trace = 0}
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : Set.MapsTo f C C := by
    intro Y hY
    refine ⟨mapsTo_seriesLog_meanMap (𝕂 := ℂ) T hT hY.1, ?_⟩
    have hY' : ‖Y‖ ≤ 1 / 8 := mem_closedBall_zero_iff.1 hY.1
    have htr : Y.trace = 0 := hY.2
    change (Y + (Fintype.card ι : ℝ)⁻¹ • ∑ j, seriesLog ℂ (T j * exp (-Y))).trace = 0
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, htr, zero_add]
    rw [Finset.sum_eq_zero fun j _ ↦ trace_seriesLog_mul_exp_neg_eq_zero (hT j) hY' (hdet j)
      htr hn, smul_zero]
  have hC : IsComplete C := by
    refine (isClosed_closedBall.inter ?_).isComplete
    exact isClosed_eq (Matrix.traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional
      continuous_const
  have h0 : (0 : Matrix n n ℂ) ∈ C := ⟨mem_closedBall_self (by norm_num), Matrix.trace_zero n ℂ⟩
  have hc : LipschitzOnWith (2 / 5) f C :=
    lipschitzOnWith_iff_norm_sub_le.2 fun Y hY Z hZ ↦ norm_seriesLog_meanMap_sub_le (𝕂 := ℂ) T hT
      (mem_closedBall_zero_iff.1 hY.1) (mem_closedBall_zero_iff.1 hZ.1)
  obtain ⟨Y, hY, hfix, -⟩ := hc.exists_unique_isFixedPt_of_mapsTo (by norm_num) hC hm h0
  refine ⟨Y, mem_closedBall_zero_iff.1 hY.1, hY.2, ?_⟩
  have hfix' : f Y = Y := hfix
  simpa only [f, add_eq_left, smul_eq_zero, inv_eq_zero, hcard, false_or] using hfix'

/-- **The mean of special matrices is special** (`#n ≤ 3`): if every member of a family of units
has determinant one and `‖V_j V_{j₀}⁻¹ - 1‖ ≤ 1/40`, then `det (lieExpMean ⊤ V) = 1`. -/
theorem det_lieExpMean_top_eq_one [Fintype ι] (V : ι → (Matrix n n ℂ)ˣ) (j₀ : ι)
    (hV : ∀ j, ‖(V j : Matrix n n ℂ) * (((V j₀)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      1 / 40)
    (hdet : ∀ j, (V j : Matrix n n ℂ).det = 1) (hn : Fintype.card n < 4) :
    (lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ)) (fun j ↦ (V j : Matrix n n ℂ))).det = 1 := by
  rcases isEmpty_or_nonempty n with hne | hne
  · exact Matrix.det_isEmpty
  have : Nonempty ι := ⟨j₀⟩
  set T : ι → Matrix n n ℂ :=
    fun j ↦ (V j : Matrix n n ℂ) * (((V j₀)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) with hTdef
  have hinv : ((((V j₀)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).det = 1 := by
    have h := congrArg Matrix.det (V j₀).mul_inv
    rw [Matrix.det_mul, hdet j₀, one_mul, Matrix.det_one] at h
    exact h
  have hTdet (j : ι) : (T j).det = 1 := by
    rw [hTdef, Matrix.det_mul, hdet j, hinv, one_mul]
  obtain ⟨Y, hY, hz, heq⟩ := exists_lieExpMean_top_eq_exp_mul V j₀ le_rfl hV
  obtain ⟨Y', hY', htr, hz'⟩ := exists_trace_eq_zero_sum_seriesLog_mul_exp_neg_eq_zero T hV
    hTdet hn
  have hYeq : Y = Y' := (existsUnique_seriesLog_mean_eq_zero (𝕂 := ℂ) T hV).unique
    ⟨hY.trans (by norm_num), hz⟩ ⟨hY', hz'⟩
  rw [heq, Matrix.det_mul, Matrix.det_exp_l2Op, hYeq, htr, Complex.exp_zero, one_mul, hdet j₀]

end Matrix
