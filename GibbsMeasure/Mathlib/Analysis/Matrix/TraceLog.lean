/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticRegulator
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Block
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SchurTriangulation
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The trace of the logarithmic series of `1 + X`

For a complex square matrix `X` of spectral radius `< 1` (`spectralRadius ℂ X < 1`), the
logarithmic series of the traces `∑_{k ≥ 1} (-1)^{k+1} tr (X^k) / k` converges absolutely and its
exponential is `det (1 + X)`: it is `tr log (1 + X)` with `log` the matrix power series. The
hypothesis holds for `‖X‖ < 1` in **every** submultiplicative norm on matrices
(`spectralRadius_le_nnnorm`, no `NormOneClass`): the `L²` operator norm (scope
`Matrix.Norms.L2Operator`), the row-sum norm `Matrix.linftyOpNormedRing` (scope
`Matrix.Norms.Operator`) and the Frobenius norm. In the `L²` operator norm the size of the sum is
controlled by the trace norm `‖X‖₁ = Matrix.traceNorm X`.

The series is indexed by `k : ℕ`; the term `k = 0` is `tr 1 / 0 = 0`, as in Mathlib's
`Complex.hasSum_taylorSeries_log`.

## Main results

* `Matrix.exists_forall_mem_spectrum_trace_pow_det_one_add`: **Schur form**: there are
  `μ : n → ℂ` in the spectrum of `X` with `tr (X^k) = ∑ i, μ i ^ k` for every `k` and
  `det (1 + X) = ∏ i, (1 + μ i)` (the diagonal of a unitarily similar upper triangular matrix).
* `Matrix.norm_lt_one_of_mem_spectrum`: `‖μ‖ < 1` on the spectrum if `spectralRadius ℂ X < 1`.
* `Matrix.l2_opNorm_pow_le`: `‖X^k‖ ≤ ‖X‖^k`; `Matrix.norm_trace_pow_le`:
  `‖tr (X^k)‖ ≤ card n · ‖X‖^k`;
  `Matrix.norm_trace_pow_succ_le`: `‖tr (X^{k+1})‖ ≤ ‖X‖₁ ‖X‖^k` (`L²` operator norm).
* `Matrix.summable_norm_trace_log`: absolute convergence for `spectralRadius ℂ X < 1`.
* `Matrix.hasSum_trace_log`, `Matrix.exp_tsum_trace_log`: for `spectralRadius ℂ X < 1`, the
  series sums to `∑ i, log (1 + μ i)` and **its exponential is `det (1 + X)`**.
* `Matrix.continuousOn_tsum_trace_log`: the sum is continuous on the open unit ball of the `L²`
  operator norm (with `Complex.analyticOnNhd_of_exp_comp_eqOn` it is then analytic there).
* `Matrix.exp_tsum_trace_log_inv_mul`: `exp (tr log (1 + D⁻¹ K)) = det (D + K) / det D` for
  `spectralRadius ℂ (D⁻¹ K) < 1`.
* `Matrix.norm_tsum_trace_log_le_tsum`: `‖∑ ...‖ ≤ ∑_k ‖X‖₁ ‖X‖^k / (k + 1)`; hence
  `Matrix.norm_tsum_trace_log_le`: `≤ ‖X‖₁ (1 - ‖X‖)⁻¹` and
  `Matrix.norm_tsum_trace_log_le_of_le_half`: **`≤ 2 log 2 · ‖X‖₁` if `‖X‖ ≤ 1/2`** (`L²`).

Searched (pin d13f23b7): Mathlib has no logarithm of a matrix or of an element of a Banach
algebra and no identity `exp (tr log (1 + X)) = det (1 + X)` (`log`, `det`, `trace` under
`Mathlib/Analysis/Matrix`, `Mathlib/Analysis/Normed/Algebra`, `Mathlib/LinearAlgebra/Matrix`);
`Matrix.det_one_add_smul`, `Matrix.det_one_add_X_smul` (`Charpoly/Coeff.lean`) are first order
only. The scalar series is `Complex.hasSum_taylorSeries_log`, and
`Real.hasSum_pow_div_log_of_abs_lt_one` gives `2 log 2`. The spectral side is Mathlib's:
`spectrum.units_conjugate`, `Matrix.charpoly_of_isUpperTriangular`,
`Matrix.mem_spectrum_of_isRoot_charpoly`, `spectrum.mem_resolventSet_of_spectralRadius_lt`,
`spectralRadius_le_nnnorm` and `quasispectrum.norm_le_norm_of_mem`. The carrier has Schur
triangulation `Matrix.exists_unitaryGroup_blockTriangular` (staged Mathlib PR #39837),
`Matrix.diag_pow_of_isUpperTriangular`, `Matrix.l2_opNorm_one_le`, and the trace norm
`Matrix.traceNorm` with `Matrix.norm_trace_mul_le_traceNorm_mul` (in
`Analysis/Fourier/MagneticRegulator.lean`). Its `localLog`
(`Analysis/Normed/Algebra/ExpBarycenter.lean`) is a local inverse of `exp` near `1` from the
inverse function theorem, without radius or trace bound, and `Matrix.hasSum_logDet_hessian`
(`Analysis/Matrix/LogDetHessian.lean`) is the second derivative of the series at a point, not its
sum. `rg "opNorm_pow"` finds only `norm_det_le_l2_opNorm_pow`; `norm_pow_le` needs
`NormOneClass`, which fails for empty `n`, hence `Matrix.l2_opNorm_pow_le`.

## References

* [RR1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`),
  Prop. 7.1 (`prop:interacting-one-cell`), proof: `g_D = tr log (1 + D⁻¹ K)` converges, its
  exponential is the determinant ratio, and it is bounded through `‖D⁻¹K‖₂ ≤ 1/2` and
  `‖D⁻¹K‖₁`.
-/

@[expose] public section

open Complex Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n]

/-- **Schur form**, for a linearly ordered index type: the diagonal `μ` of a unitarily similar
upper triangular matrix lies in the spectrum, `tr (X^k) = ∑ i, μ i ^ k` and
`det (1 + X) = ∏ i, (1 + μ i)`. -/
theorem exists_forall_mem_spectrum_trace_pow_det_one_add_of_linearOrder [LinearOrder n]
    (X : Matrix n n ℂ) :
    ∃ μ : n → ℂ, (∀ i, μ i ∈ spectrum ℂ X) ∧ (∀ k : ℕ, (X ^ k).trace = ∑ i, μ i ^ k) ∧
      (1 + X).det = ∏ i, (1 + μ i) := by
  obtain ⟨U, T, hT, hX⟩ := exists_unitaryGroup_blockTriangular X
  let u : (Matrix n n ℂ)ˣ := Unitary.toUnits U
  have hu : X = u.val * T * u⁻¹.val := hX
  refine ⟨T.diag, fun i ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [hu, spectrum.units_conjugate]
    refine mem_spectrum_of_isRoot_charpoly ?_
    rw [charpoly_of_isUpperTriangular T hT, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  · rw [hu, Units.conj_pow, trace_units_conj, trace, diag_pow_of_isUpperTriangular hT k]
    rfl
  · have h1 : 1 + X = u.val * (1 + T) * u⁻¹.val := by
      rw [hu, mul_add, add_mul, mul_one, u.mul_inv]
    rw [h1, det_units_conj, det_of_isUpperTriangular (blockTriangular_one.add hT)]
    simp

variable [DecidableEq n]

/-- **Schur form**: there are `μ : n → ℂ` in the spectrum of `X` (the diagonal of a unitarily
similar upper triangular matrix) with `tr (X^k) = ∑ i, μ i ^ k` for every `k` and
`det (1 + X) = ∏ i, (1 + μ i)`. -/
theorem exists_forall_mem_spectrum_trace_pow_det_one_add (X : Matrix n n ℂ) :
    ∃ μ : n → ℂ, (∀ i, μ i ∈ spectrum ℂ X) ∧ (∀ k : ℕ, (X ^ k).trace = ∑ i, μ i ^ k) ∧
      (1 + X).det = ∏ i, (1 + μ i) := by
  let _ : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  convert exists_forall_mem_spectrum_trace_pow_det_one_add_of_linearOrder X

/-- `‖tr (X^k)‖ ≤ card n · ‖X‖^k`. -/
theorem norm_trace_pow_le (X : Matrix n n ℂ) (k : ℕ) :
    ‖(X ^ k).trace‖ ≤ Fintype.card n * ‖X‖ ^ k := by
  obtain ⟨μ, hμ, htr, -⟩ := exists_forall_mem_spectrum_trace_pow_det_one_add X
  rw [htr k]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖μ i ^ k‖ ≤ ∑ _i : n, ‖X‖ ^ k := sum_le_sum fun i _ ↦ by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℂ X (hμ i))) k
    _ = Fintype.card n * ‖X‖ ^ k := by simp

/-- `‖X^k‖ ≤ ‖X‖^k` for the `L²` operator norm, also for `k = 0` (and empty `n`). -/
theorem l2_opNorm_pow_le {𝕜 : Type*} [RCLike 𝕜] (X : Matrix n n 𝕜) (k : ℕ) :
    ‖X ^ k‖ ≤ ‖X‖ ^ k := by
  induction k with
  | zero => simpa using l2_opNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-- `‖tr (X^{k+1})‖ ≤ ‖X‖₁ ‖X‖^k`, `‖X‖₁` the trace norm. -/
theorem norm_trace_pow_succ_le (X : Matrix n n ℂ) (k : ℕ) :
    ‖(X ^ (k + 1)).trace‖ ≤ traceNorm X * ‖X‖ ^ k := by
  rw [pow_succ']
  exact (norm_trace_mul_le_traceNorm_mul X (X ^ k)).trans
    (mul_le_mul_of_nonneg_left (l2_opNorm_pow_le X k) (traceNorm_nonneg X))

/-- The terms of the logarithmic series are bounded by `card n · ‖X‖^k`. -/
theorem norm_trace_log_term_le (X : Matrix n n ℂ) (k : ℕ) :
    ‖(-1) ^ (k + 1) * (X ^ k).trace / k‖ ≤ Fintype.card n * ‖X‖ ^ k := by
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_natCast]
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · exact (div_le_self (norm_nonneg _) (by exact_mod_cast hk)).trans (norm_trace_pow_le X k)

/-- **Absolute convergence** of the logarithmic series of the traces for spectral radius `< 1`:
its terms are bounded by `∑ i, ‖μ i‖ ^ k`, `μ` the Schur diagonal. -/
theorem summable_norm_trace_log {X : Matrix n n ℂ} (hX : spectralRadius ℂ X < 1) :
    Summable fun k : ℕ ↦ ‖(-1) ^ (k + 1) * (X ^ k).trace / k‖ := by
  obtain ⟨μ, hμ, htr, -⟩ := exists_forall_mem_spectrum_trace_pow_det_one_add X
  refine (summable_sum (s := univ) fun i _ ↦ summable_geometric_of_lt_one (norm_nonneg (μ i))
    (spectrum.norm_lt_one_of_spectralRadius_lt_one hX (hμ i))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_natCast, htr k]
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · exact (div_le_self (norm_nonneg _) (by exact_mod_cast hk)).trans
      ((norm_sum_le _ _).trans_eq (by simp only [norm_pow]))

/-- For spectral radius `< 1` the logarithmic series of the traces sums to
`∑ i, log (1 + μ i)`, `μ` as in `Matrix.exists_forall_mem_spectrum_trace_pow_det_one_add`. -/
theorem hasSum_trace_log {X : Matrix n n ℂ} (hX : spectralRadius ℂ X < 1) {μ : n → ℂ}
    (hμ : ∀ i, μ i ∈ spectrum ℂ X) (htr : ∀ k : ℕ, (X ^ k).trace = ∑ i, μ i ^ k) :
    HasSum (fun k : ℕ ↦ (-1) ^ (k + 1) * (X ^ k).trace / k) (∑ i, log (1 + μ i)) := by
  have h := hasSum_sum (s := univ) fun i _ ↦
    hasSum_taylorSeries_log (spectrum.norm_lt_one_of_spectralRadius_lt_one hX (hμ i))
  convert h using 2 with k
  rw [htr k, mul_sum, sum_div]

/-- **`exp (tr log (1 + X)) = det (1 + X)`**: for spectral radius `< 1` (e.g. `‖X‖ < 1` in any
submultiplicative norm, `spectralRadius_lt_one_of_norm_lt_one`), the exponential of the sum of
the logarithmic series `∑_k (-1)^{k+1} tr (X^k) / k` is `det (1 + X)`. -/
theorem exp_tsum_trace_log {X : Matrix n n ℂ} (hX : spectralRadius ℂ X < 1) :
    exp (∑' k : ℕ, (-1) ^ (k + 1) * (X ^ k).trace / k) = (1 + X).det := by
  obtain ⟨μ, hμ, htr, hdet⟩ := exists_forall_mem_spectrum_trace_pow_det_one_add X
  rw [(hasSum_trace_log hX hμ htr).tsum_eq, exp_sum, hdet]
  refine prod_congr rfl fun i _ ↦ exp_log fun h ↦ ?_
  have h1 : μ i = -1 := by linear_combination h
  have := spectrum.norm_lt_one_of_spectralRadius_lt_one hX (hμ i)
  simp [h1] at this

/-- The sum of the logarithmic series of the traces is continuous on the open unit ball. -/
theorem continuousOn_tsum_trace_log :
    ContinuousOn (fun X : Matrix n n ℂ ↦ ∑' k : ℕ, (-1) ^ (k + 1) * (X ^ k).trace / k)
      (Metric.ball 0 1) := by
  intro X₀ hX₀
  rw [mem_ball_zero_iff] at hX₀
  set r := (1 + ‖X₀‖) / 2
  have hr : r < 1 := by simp only [r]; linarith
  have hr₀ : ‖X₀‖ < r := by simp only [r]; linarith
  have hc : ContinuousOn (fun X : Matrix n n ℂ ↦ ∑' k : ℕ, (-1) ^ (k + 1) * (X ^ k).trace / k)
      (Metric.ball 0 r) := by
    refine continuousOn_tsum (u := fun k ↦ Fintype.card n * r ^ k) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg X₀ |>.trans hr₀.le) hr).mul_left _)
      fun k X hX ↦ ?_
    · exact (continuous_const.mul ((continuous_pow k).matrix_trace)).div_const _ |>.continuousOn
    · rw [mem_ball_zero_iff] at hX
      exact (norm_trace_log_term_le X k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hX.le k) (Nat.cast_nonneg _))
  exact (hc.continuousAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr₀)))
    |>.continuousWithinAt

/-- **The trace-norm bound**: for `‖X‖ < 1`,
`‖∑_k (-1)^{k+1} tr (X^k) / k‖ ≤ ∑_k ‖X‖₁ ‖X‖^k / (k + 1)`. -/
theorem norm_tsum_trace_log_le_tsum {X : Matrix n n ℂ} (hX : ‖X‖ < 1) :
    ‖∑' k : ℕ, (-1) ^ (k + 1) * (X ^ k).trace / k‖ ≤
      ∑' k : ℕ, traceNorm X * ‖X‖ ^ k / (k + 1) := by
  set f : ℕ → ℂ := fun k ↦ (-1) ^ (k + 1) * (X ^ k).trace / k with hf
  have h0 := traceNorm_nonneg X
  have hs : Summable fun k ↦ ‖f k‖ :=
    summable_norm_trace_log (spectralRadius_lt_one_of_norm_lt_one hX)
  have hs1 : Summable fun k ↦ ‖f (k + 1)‖ := (summable_nat_add_iff 1).2 hs
  have hb (k : ℕ) : ‖f (k + 1)‖ ≤ traceNorm X * ‖X‖ ^ k / (k + 1) := by
    have e : ‖f (k + 1)‖ = ‖(X ^ (k + 1)).trace‖ / (k + 1) := by
      simp only [hf, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      norm_cast
    rw [e]
    exact div_le_div_of_nonneg_right (norm_trace_pow_succ_le X k) (by positivity)
  have hbs : Summable fun k : ℕ ↦ traceNorm X * ‖X‖ ^ k / (k + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg X) hX).mul_left (traceNorm X)).of_nonneg_of_le
      (fun k ↦ by positivity) fun k ↦ div_le_self (by positivity) (by simp)
  have hz : f 0 = 0 := by simp [hf]
  rw [hs.of_norm.tsum_eq_zero_add, hz, zero_add]
  exact (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum hb hbs)

/-- **The trace-norm bound**: `‖∑_k (-1)^{k+1} tr (X^k) / k‖ ≤ ‖X‖₁ (1 - ‖X‖)⁻¹` for
`‖X‖ < 1`. -/
theorem norm_tsum_trace_log_le {X : Matrix n n ℂ} (hX : ‖X‖ < 1) :
    ‖∑' k : ℕ, (-1) ^ (k + 1) * (X ^ k).trace / k‖ ≤ traceNorm X * (1 - ‖X‖)⁻¹ := by
  have h0 := traceNorm_nonneg X
  have hg := (summable_geometric_of_lt_one (norm_nonneg X) hX).mul_left (traceNorm X)
  have hle (k : ℕ) : traceNorm X * ‖X‖ ^ k / (k + 1) ≤ traceNorm X * ‖X‖ ^ k :=
    div_le_self (by positivity) (by simp)
  refine (norm_tsum_trace_log_le_tsum hX).trans ?_
  rw [← tsum_geometric_of_lt_one (norm_nonneg X) hX, ← tsum_mul_left]
  exact (hg.of_nonneg_of_le (fun k ↦ by positivity) hle).tsum_le_tsum hle hg

/-- **The trace-norm bound at `‖X‖ ≤ 1/2`**:
`‖∑_k (-1)^{k+1} tr (X^k) / k‖ ≤ 2 log 2 · ‖X‖₁`. -/
theorem norm_tsum_trace_log_le_of_le_half {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1 / 2) :
    ‖∑' k : ℕ, (-1) ^ (k + 1) * (X ^ k).trace / k‖ ≤ 2 * Real.log 2 * traceNorm X := by
  have hX1 : ‖X‖ < 1 := hX.trans_lt (by norm_num)
  have h0 := traceNorm_nonneg X
  have hlog : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k / (k + 1)) (2 * Real.log 2) := by
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / 2) (by norm_num)).mul_left 2
    convert h using 1
    · ext k
      rw [pow_succ]
      ring
    · rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hb := hlog.mul_left (traceNorm X)
  have hle (k : ℕ) : traceNorm X * ‖X‖ ^ k / (k + 1) ≤ traceNorm X * ((1 / 2) ^ k / (k + 1)) := by
    rw [mul_div_assoc]
    gcongr
  refine (norm_tsum_trace_log_le_tsum hX1).trans ?_
  rw [show 2 * Real.log 2 * traceNorm X = traceNorm X * (2 * Real.log 2) by ring, ← hb.tsum_eq]
  exact (hb.summable.of_nonneg_of_le (fun k ↦ by positivity) hle).tsum_le_tsum hle hb.summable

/-- **The determinant ratio as `exp tr log`** (RRM1 (interacting-free-coarse-log)): for an
invertible `D` with `spectralRadius ℂ (D⁻¹ K) < 1`, the logarithmic series of `X = D⁻¹ K`
exponentiates to `det (D + K) / det D`. -/
theorem exp_tsum_trace_log_inv_mul {D K : Matrix n n ℂ} (hD : IsUnit D.det)
    (hX : spectralRadius ℂ (D⁻¹ * K) < 1) :
    exp (∑' k : ℕ, (-1) ^ (k + 1) * ((D⁻¹ * K) ^ k).trace / k) = (D + K).det / D.det := by
  rw [exp_tsum_trace_log hX, eq_div_iff (isUnit_iff_ne_zero.1 hD), mul_comm, ← det_mul,
    Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv D hD, Matrix.one_mul]

/-- **The determinant of a perturbed identity from below**, at `‖X‖ ≤ 1` in the `L²` operator
norm: every eigenvalue `μ` of `X` has `‖μ‖ ≤ ‖X‖`, so each factor of `det (1 + X) = ∏ (1 + μ)`
has modulus at least `1 - ‖X‖`, and `(1 - ‖X‖)^d ≤ ‖det (1 + X)‖`, `d = card n`. -/
theorem one_sub_norm_pow_card_le_norm_det_one_add {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) :
    (1 - ‖X‖) ^ Fintype.card n ≤ ‖(1 + X).det‖ := by
  obtain ⟨μ, hμ, -, hdet⟩ := exists_forall_mem_spectrum_trace_pow_det_one_add X
  rw [hdet, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.2 hX) fun i _ ↦ ?_
  have h := quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℂ X (hμ i))
  have h' := norm_sub_norm_le (1 : ℂ) (-μ i)
  rw [norm_neg, sub_neg_eq_add, norm_one] at h'
  linarith

/-- **The determinant of a perturbed identity, linear lower bound**: for `‖X‖ ≤ 1` in the
`L²` operator norm, `1 - d ‖X‖ ≤ ‖det (1 + X)‖`, `d = card n` (Bernoulli's inequality after
`one_sub_norm_pow_card_le_norm_det_one_add`). -/
theorem one_sub_card_mul_norm_le_norm_det_one_add {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) :
    1 - Fintype.card n * ‖X‖ ≤ ‖(1 + X).det‖ := by
  have h := one_add_mul_le_pow (by linarith [norm_nonneg X] : (-2 : ℝ) ≤ -‖X‖) (Fintype.card n)
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h
  exact h.trans (one_sub_norm_pow_card_le_norm_det_one_add hX)

end Matrix
