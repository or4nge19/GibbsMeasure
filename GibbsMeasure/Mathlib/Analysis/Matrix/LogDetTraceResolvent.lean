/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDet
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The logarithm of a positive determinant: resolvent trace on the real axis and power series

For a positive definite matrix `X` (Hermitian, over `ℝ` or `ℂ`) of size `N` with `X ≤ γ` in the
Loewner order, the logarithm of the Gaussian normaliser `det X^{-1/2}` is the integral of the
resolvent trace over `[0, 2γ]` and a power series in `X / 2γ`, absolutely convergent with ratio
at most `1/2`:

  `(1/2) log det X⁻¹ = (1/2) ∫₀^{2γ} Tr (X + x)⁻¹ dx - (N/2) log 2γ
    + ∑_{n ≥ 1} (-1)ⁿ / (2n) (2γ)^{-n} Tr Xⁿ`

(`Matrix.PosDef.hasSum_trace_pow_neg_half_log_det`, `Matrix.PosDef.neg_half_log_det_eq`). This
is T. Bałaban, CMP 102 (1985), 255, (63), p. 271–272, for the Gaussian integral of the positive
operator `C*Δ_k C` with the upper bound `γ₁`; the term of order zero is the constant
`-(N/2) log 2γ`. For two such matrices of the same size with a common bound the constants cancel
(`Matrix.PosDef.half_log_det_sub_half_log_det_eq`): the normalised ratio of the two Gaussian
normalisers, CMP 102 (61), is the integral of the difference of the resolvent traces and the
series of the differences of the traces of the powers. The print writes the operator `-½ C*Δ_k C`
for the term of order zero: read as `-½ Tr X`, that form holds exactly when `Tr X = N log 2γ`
(`Matrix.PosDef.neg_half_log_det_eq_sub_half_trace_iff`) and fails at `X = 1`, `N = 1`, `γ = 1`
(`Matrix.exists_posDef_not_neg_half_log_det_eq_sub_half_trace`).

* `Real.hasSum_neg_one_pow_mul_inv_pow_mul_pow`: the scalar identity at an eigenvalue
  `0 < λ ≤ γ`, from `∫₀^{2γ} (λ + x)⁻¹ dx = log ((λ + 2γ) / λ)` (`integral_inv_of_pos`) and the
  series of `log (1 + λ / 2γ)` (`Real.hasSum_pow_div_log_of_abs_lt_one`);
* `Matrix.IsHermitian.le_smul_one_iff_eigenvalues_le`: `A ≤ c` iff every eigenvalue is at most
  `c` (restaged from DeSitterObservers `ToMathlib/Analysis/Matrix/MaxRelEntropy.lean`, Axiomatic
  AI, Matteo Cipollina; from Mathlib's `le_algebraMap_iff_spectrum_le`);
* `Matrix.IsHermitian.trace_pow_eq_sum`: `Tr Aᵏ = ∑ λᵢᵏ`;
* `Matrix.PosDef.re_trace_inv_add_smul_one_eqOn`,
  `Matrix.PosDef.intervalIntegrable_re_trace_inv_add_smul_one`: on `[0, 2γ]`,
  `Re Tr (X + x)⁻¹ = ∑ (λᵢ + x)⁻¹`, integrable.

Searched (pin `d13f23b7`, Mathlib master 2026-11-11, open PRs, physlib, QuantumlibCore,
DeSitterObservers, the carrier): no logarithm of a determinant through a real-axis resolvent
integral and a power series. The carrier's `Matrix.IsHermitian.integral_trace_resolvent_eq_sum_log`
(`Analysis/Matrix/LogDet.lean`) integrates along the imaginary axis to infinity; its spectral
sums `Matrix.IsHermitian.trace_inv_add_smul_one` and `Matrix.trace_conjStarAlgAut` are consumed.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder

namespace Real

/-- **The scalar form of CMP 102 (63)**: for `0 < λ ≤ γ`,
`∑_{n ≥ 0} (-1)^{n+1} / (2 (n + 1)) (2γ)^{-(n+1)} λ^{n+1}
  = -(1/2) log λ - (1/2) ∫₀^{2γ} (λ + x)⁻¹ dx + (1/2) log 2γ`. -/
theorem hasSum_neg_one_pow_mul_inv_pow_mul_pow {l γ : ℝ} (hl : 0 < l) (hlγ : l ≤ γ) :
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * γ)⁻¹ ^ (n + 1) * l ^ (n + 1))
      (-(1 / 2) * log l - (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, (l + x)⁻¹) +
        1 / 2 * log (2 * γ)) := by
  have hγ : 0 < γ := hl.trans_le hlγ
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -(l * (2 * γ)⁻¹) := ⟨_, rfl⟩
  have hy1 : |y| < 1 := by
    rw [hy, abs_neg, abs_of_pos (by positivity), ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have h := (hasSum_pow_div_log_of_abs_lt_one hy1).mul_left (1 / 2)
  have hint : ∫ x in (0 : ℝ)..2 * γ, (l + x)⁻¹ = log ((l + 2 * γ) / l) := by
    have h1 := intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x⁻¹) l (a := 0) (b := 2 * γ)
    simp only [add_zero] at h1
    rw [h1, integral_inv_of_pos hl (by linarith)]
  have e1 : log ((l + 2 * γ) / l) = log (l + 2 * γ) - log l := log_div (by linarith) hl.ne'
  have e2 : log (1 - y) = log (l + 2 * γ) - log (2 * γ) := by
    have e3 : 1 - y = (l + 2 * γ) / (2 * γ) := by
      rw [hy, sub_neg_eq_add, add_div, div_self (by positivity), div_eq_mul_inv]
      ring
    rw [e3, log_div (by linarith) (by positivity)]
  convert h using 1
  · funext n
    rw [hy, neg_pow (l * (2 * γ)⁻¹), mul_pow]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · rw [hint, e1, e2]
    ring

end Real

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The Loewner bound `A ≤ c • 1` is spectral: it says `λ_max(A) ≤ c`. This is
**`le_algebraMap_iff_spectrum_le`** for the matrix functional calculus, whose real spectrum is
the range of `eigenvalues` (restaged from DeSitterObservers,
`ToMathlib/Analysis/Matrix/MaxRelEntropy.lean`, Axiomatic AI, Matteo Cipollina). -/
theorem IsHermitian.le_smul_one_iff_eigenvalues_le {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (c : ℝ) : A ≤ c • (1 : Matrix ι ι 𝕜) ↔ ∀ i, hA.eigenvalues i ≤ c := by
  rw [← Algebra.algebraMap_eq_smul_one, le_algebraMap_iff_spectrum_le hA.isSelfAdjoint,
    hA.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range]

/-- **The trace of a power of a Hermitian matrix** is the sum of the powers of its eigenvalues. -/
theorem IsHermitian.trace_pow_eq_sum {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    trace (A ^ k) = ∑ i, (hA.eigenvalues i : 𝕜) ^ k := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow, trace_conjStarAlgAut, diagonal_pow, trace_diagonal]
  rfl

namespace PosDef

variable {X : Matrix ι ι 𝕜} {γ : ℝ}

/-- On `[0, 2γ]`, for `X` positive definite with `X ≤ γ`, the resolvent trace is the spectral
sum: `Re Tr (X + x)⁻¹ = ∑ᵢ (λᵢ + x)⁻¹`. -/
theorem re_trace_inv_add_smul_one_eqOn (hX : X.PosDef) (hγ : X ≤ γ • (1 : Matrix ι ι 𝕜)) :
    Set.EqOn (fun x : ℝ ↦ RCLike.re (trace ((X + (x : 𝕜) • 1)⁻¹)))
      (fun x ↦ ∑ i, (hX.isHermitian.eigenvalues i + x)⁻¹) (Set.uIcc 0 (2 * γ)) := fun x hx ↦ by
  have hle := (hX.isHermitian.le_smul_one_iff_eigenvalues_le γ).1 hγ
  have hx0 : ∀ i, 0 < hX.isHermitian.eigenvalues i + x := fun i ↦ by
    have hp := hX.eigenvalues_pos i
    have hγ0 : 0 < γ := hp.trans_le (hle i)
    rw [Set.uIcc_of_le (by linarith)] at hx
    linarith [hx.1]
  simp only
  rw [hX.isHermitian.trace_inv_add_smul_one fun i ↦ by
    rw [← RCLike.ofReal_add]
    exact RCLike.ofReal_ne_zero.2 (hx0 i).ne', map_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [← RCLike.ofReal_add, ← RCLike.ofReal_inv, RCLike.ofReal_re]

/-- The spectral sum of the resolvent is continuous on `[0, 2γ]`. -/
theorem continuousOn_sum_inv_eigenvalues_add (hX : X.PosDef)
    (hγ : X ≤ γ • (1 : Matrix ι ι 𝕜)) :
    ContinuousOn (fun x : ℝ ↦ ∑ i, (hX.isHermitian.eigenvalues i + x)⁻¹)
      (Set.uIcc 0 (2 * γ)) := by
  have hle := (hX.isHermitian.le_smul_one_iff_eigenvalues_le γ).1 hγ
  refine continuousOn_finsetSum _ fun i _ ↦ ?_
  refine (continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦ ?_
  have hp := hX.eigenvalues_pos i
  have hγ0 : 0 < γ := hp.trans_le (hle i)
  rw [Set.uIcc_of_le (by linarith)] at hx
  have : 0 < hX.isHermitian.eigenvalues i + id x := by
    simp only [id]
    linarith [hx.1]
  exact this.ne'

/-- The resolvent trace is integrable on `[0, 2γ]`. -/
theorem intervalIntegrable_re_trace_inv_add_smul_one (hX : X.PosDef)
    (hγ : X ≤ γ • (1 : Matrix ι ι 𝕜)) :
    IntervalIntegrable (fun x : ℝ ↦ RCLike.re (trace ((X + (x : 𝕜) • 1)⁻¹))) volume 0
      (2 * γ) :=
  ((hX.continuousOn_sum_inv_eigenvalues_add hγ).congr
    (hX.re_trace_inv_add_smul_one_eqOn hγ)).intervalIntegrable

/-- **T. Bałaban, CMP 102 (1985), 255, (63), as a convergent series**: for `X` positive definite
of size `N` with `X ≤ γ`, the series
`∑_{n ≥ 0} (-1)^{n+1} / (2 (n + 1)) (2γ)^{-(n+1)} Re Tr X^{n+1}` converges to
`-(1/2) log det X - (1/2) ∫₀^{2γ} Re Tr (X + x)⁻¹ dx + (N/2) log 2γ`. -/
theorem hasSum_trace_pow_neg_half_log_det (hX : X.PosDef) (hγ : X ≤ γ • (1 : Matrix ι ι 𝕜)) :
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * γ)⁻¹ ^ (n + 1) *
        RCLike.re (trace (X ^ (n + 1))))
      (-(1 / 2) * Real.log (RCLike.re X.det) -
        (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, RCLike.re (trace ((X + (x : 𝕜) • 1)⁻¹))) +
        Fintype.card ι / 2 * Real.log (2 * γ)) := by
  have hpos : ∀ i, 0 < hX.isHermitian.eigenvalues i := hX.eigenvalues_pos
  have hle := (hX.isHermitian.le_smul_one_iff_eigenvalues_le γ).1 hγ
  have hlog : Real.log (RCLike.re X.det) = ∑ i, Real.log (hX.isHermitian.eigenvalues i) := by
    rw [hX.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re,
      Real.log_prod fun i _ ↦ (hpos i).ne']
  have hpow : ∀ n : ℕ, RCLike.re (trace (X ^ n)) = ∑ i, hX.isHermitian.eigenvalues i ^ n :=
    fun n ↦ by
      rw [hX.isHermitian.trace_pow_eq_sum, map_sum]
      exact sum_congr rfl fun i _ ↦ by rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hII : ∀ i ∈ (univ : Finset ι), IntervalIntegrable
      (fun x : ℝ ↦ (hX.isHermitian.eigenvalues i + x)⁻¹) volume 0 (2 * γ) := fun i _ ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦ ?_
    have hγ0 : 0 < γ := (hpos i).trans_le (hle i)
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : 0 < hX.isHermitian.eigenvalues i + id x := by
      simp only [id]
      linarith [hx.1, hpos i]
    exact this.ne'
  have hint : (∫ x in (0 : ℝ)..2 * γ, RCLike.re (trace ((X + (x : 𝕜) • 1)⁻¹))) =
      ∑ i, ∫ x in (0 : ℝ)..2 * γ, (hX.isHermitian.eigenvalues i + x)⁻¹ := by
    rw [intervalIntegral.integral_congr (hX.re_trace_inv_add_smul_one_eqOn hγ),
      intervalIntegral.integral_finsetSum hII]
  have hs := hasSum_sum fun i (_ : i ∈ (univ : Finset ι)) ↦
    Real.hasSum_neg_one_pow_mul_inv_pow_mul_pow (hpos i) (hle i)
  convert hs using 1
  · funext n
    rw [hpow (n + 1), Finset.mul_sum]
  · rw [hlog, hint]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring

/-- **T. Bałaban, CMP 102 (1985), 255, (63)**: for `X` positive definite of size `N` with
`X ≤ γ` (`γ` the upper bound `γ₁` of the print),
`-(1/2) log det X = (1/2) ∫₀^{2γ} Re Tr (X + x)⁻¹ dx - (N/2) log 2γ
  + ∑_{n ≥ 0} (-1)^{n+1} / (2 (n + 1)) (2γ)^{-(n+1)} Re Tr X^{n+1}`; the term of order zero is
the constant `-(N/2) log 2γ`. -/
theorem neg_half_log_det_eq (hX : X.PosDef) (hγ : X ≤ γ • (1 : Matrix ι ι 𝕜)) :
    -(1 / 2) * Real.log (RCLike.re X.det) =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, RCLike.re (trace ((X + (x : 𝕜) • 1)⁻¹))) -
        Fintype.card ι / 2 * Real.log (2 * γ) +
        ∑' n : ℕ, (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * γ)⁻¹ ^ (n + 1) *
          RCLike.re (trace (X ^ (n + 1))) := by
  rw [(hX.hasSum_trace_pow_neg_half_log_det hγ).tsum_eq]
  ring

/-- **The normalised ratio of two Gaussian determinants** (T. Bałaban, CMP 102 (1985), 255,
(61) with (63)): for `X`, `X₀` positive definite of the same size with the common bound
`X, X₀ ≤ γ`, the constants of (63) cancel:
`(1/2) log det X₀ - (1/2) log det X = (1/2) ∫₀^{2γ} Re Tr ((X + x)⁻¹ - (X₀ + x)⁻¹) dx
  + ∑_{n ≥ 0} (-1)^{n+1} / (2 (n + 1)) (2γ)^{-(n+1)} Re Tr (X^{n+1} - X₀^{n+1})`. -/
theorem half_log_det_sub_half_log_det_eq {X₀ : Matrix ι ι 𝕜} (hX : X.PosDef) (hX₀ : X₀.PosDef)
    (hγ : X ≤ γ • (1 : Matrix ι ι 𝕜)) (hγ₀ : X₀ ≤ γ • (1 : Matrix ι ι 𝕜)) :
    (1 / 2) * Real.log (RCLike.re X₀.det) - (1 / 2) * Real.log (RCLike.re X.det) =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * γ,
          RCLike.re (trace ((X + (x : 𝕜) • 1)⁻¹ - (X₀ + (x : 𝕜) • 1)⁻¹))) +
        ∑' n : ℕ, (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * γ)⁻¹ ^ (n + 1) *
          RCLike.re (trace (X ^ (n + 1) - X₀ ^ (n + 1))) := by
  have h := (hX.hasSum_trace_pow_neg_half_log_det hγ).sub
    (hX₀.hasSum_trace_pow_neg_half_log_det hγ₀)
  have h' : HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * γ)⁻¹ ^ (n + 1) *
      RCLike.re (trace (X ^ (n + 1) - X₀ ^ (n + 1))))
      ((-(1 / 2) * Real.log (RCLike.re X.det) -
          (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, RCLike.re (trace ((X + (x : 𝕜) • 1)⁻¹))) +
          Fintype.card ι / 2 * Real.log (2 * γ)) -
        (-(1 / 2) * Real.log (RCLike.re X₀.det) -
          (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, RCLike.re (trace ((X₀ + (x : 𝕜) • 1)⁻¹))) +
          Fintype.card ι / 2 * Real.log (2 * γ))) := by
    convert h using 1
    funext n
    rw [trace_sub, map_sub]
    ring
  rw [h'.tsum_eq]
  simp only [trace_sub, map_sub]
  rw [intervalIntegral.integral_sub (hX.intervalIntegrable_re_trace_inv_add_smul_one hγ)
    (hX₀.intervalIntegrable_re_trace_inv_add_smul_one hγ₀)]
  ring

/-- **The term of order zero of (63) as the print writes it** (T. Bałaban, CMP 102 (1985), 255,
(63): `-½ C*Δ_k C`, read as `-½ Tr X`): for `X` positive definite of size `N` with `X ≤ γ`, the
identity with `-½ Tr X` in place of `-(N/2) log 2γ` holds if and only if `Tr X = N log 2γ`; the
exact term is the constant (`Matrix.PosDef.neg_half_log_det_eq`), and the two differ for
`X = 1`, `N = 1`, `γ = 1` (`Matrix.exists_posDef_not_neg_half_log_det_eq_sub_half_trace`). -/
theorem neg_half_log_det_eq_sub_half_trace_iff (hX : X.PosDef)
    (hγ : X ≤ γ • (1 : Matrix ι ι 𝕜)) :
    -(1 / 2) * Real.log (RCLike.re X.det) =
        (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, RCLike.re (trace ((X + (x : 𝕜) • 1)⁻¹))) -
          (1 / 2) * RCLike.re (trace X) +
          ∑' n : ℕ, (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * γ)⁻¹ ^ (n + 1) *
            RCLike.re (trace (X ^ (n + 1))) ↔
      RCLike.re (trace X) = Fintype.card ι * Real.log (2 * γ) := by
  rw [hX.neg_half_log_det_eq hγ]
  constructor <;> intro h <;> linarith

end PosDef

/-- **Witness of the hypotheses of (63) and of the normalised ratio at non-constant data**: over
`ℝ`, `X = diag (1, 2)` and `X₀ = 1` are positive definite and at most `2` in the Loewner order,
and `X` is not a multiple of the identity. -/
theorem posDef_diagonal_one_two_and_le_two_smul :
    (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ≤ (2 : ℝ) • 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (2 : ℝ) • 1 ∧
      ∀ c : ℝ, (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ≠ c • 1 := by
  refine ⟨posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num, ?_, PosDef.one, ?_,
    fun c h ↦ ?_⟩
  · rw [Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    exact posSemidef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num [Pi.smul_apply]
  · rw [Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    exact posSemidef_diagonal_iff.2 fun i ↦ by norm_num [Pi.smul_apply]
  · have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp at h0 h1
    linarith

/-- **The operator form of the term of order zero of (63) fails** (T. Bałaban, CMP 102 (1985),
255, (63), with `-½ C*Δ_k C` read as `-½ Tr X`): at `X = 1` of size `1` and `γ = 1`, positive
definite and at most `γ`, the identity with `-½ Tr X` is false, since `Tr X = 1 ≠ log 2`. -/
theorem exists_posDef_not_neg_half_log_det_eq_sub_half_trace :
    ∃ X : Matrix (Fin 1) (Fin 1) ℝ, X.PosDef ∧ X ≤ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ (-(1 / 2) * Real.log (RCLike.re X.det) =
        (1 / 2) * (∫ x in (0 : ℝ)..2 * 1, RCLike.re (trace ((X + ((x : ℝ) : ℝ) • 1)⁻¹))) -
          (1 / 2) * RCLike.re (trace X) +
          ∑' n : ℕ, (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * 1)⁻¹ ^ (n + 1) *
            RCLike.re (trace (X ^ (n + 1)))) := by
  have hγ : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    le_of_eq (one_smul ℝ _).symm
  refine ⟨1, PosDef.one, hγ, fun h ↦ ?_⟩
  have h' := (PosDef.neg_half_log_det_eq_sub_half_trace_iff
    (X := (1 : Matrix (Fin 1) (Fin 1) ℝ)) PosDef.one hγ).1 h
  have h2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    linarith
  simp only [trace_one, Fintype.card_fin, Nat.cast_one, RCLike.re_to_real, one_mul,
    mul_one] at h'
  linarith

end Matrix

/-- info:
'Real.hasSum_neg_one_pow_mul_inv_pow_mul_pow' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Real.hasSum_neg_one_pow_mul_inv_pow_mul_pow

/-- info:
'Matrix.IsHermitian.le_smul_one_iff_eigenvalues_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsHermitian.le_smul_one_iff_eigenvalues_le

/-- info:
'Matrix.IsHermitian.trace_pow_eq_sum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsHermitian.trace_pow_eq_sum

/-- info:
'Matrix.PosDef.re_trace_inv_add_smul_one_eqOn' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.re_trace_inv_add_smul_one_eqOn

/-- info:
'Matrix.PosDef.continuousOn_sum_inv_eigenvalues_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.continuousOn_sum_inv_eigenvalues_add

/-- info:
'Matrix.PosDef.intervalIntegrable_re_trace_inv_add_smul_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.intervalIntegrable_re_trace_inv_add_smul_one

/-- info:
'Matrix.PosDef.hasSum_trace_pow_neg_half_log_det' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.hasSum_trace_pow_neg_half_log_det

/-- info:
'Matrix.PosDef.neg_half_log_det_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.neg_half_log_det_eq

/-- info:
'Matrix.PosDef.half_log_det_sub_half_log_det_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.half_log_det_sub_half_log_det_eq

/-- info:
'Matrix.posDef_diagonal_one_two_and_le_two_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.posDef_diagonal_one_two_and_le_two_smul

/-- info:
'Matrix.PosDef.neg_half_log_det_eq_sub_half_trace_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.neg_half_log_det_eq_sub_half_trace_iff

/-- info:
'Matrix.exists_posDef_not_neg_half_log_det_eq_sub_half_trace' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_posDef_not_neg_half_log_det_eq_sub_half_trace
