/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The determinant of a Hermitian matrix as a resolvent integral

For an invertible Hermitian matrix `H` with (real, nonzero) eigenvalues `λⱼ`, the traces of the
resolvent `(H + i y)⁻¹` along the imaginary axis are the spectral sums
`Tr (H + i y)⁻¹ = ∑ⱼ (λⱼ + i y)⁻¹` and `Tr [H (H + i y)⁻¹] = ∑ⱼ λⱼ (λⱼ + i y)⁻¹`, and their
integrals in `y` recover the determinant through the principal logarithm `Complex.log`. The
path `λ + i y`, `y ≥ 0`, stays in the closed upper half plane, on which `Complex.log` is
continuous also at the negative real axis; so `y ↦ log (λ + i y)` is an antiderivative of
`i / (λ + i y)` on `[0, ∞)` for either sign of `λ`, and `log y - log (λ + i y) → -iπ/2`.

## Main results

* `Complex.neg_I_mul_integral_inv_ofReal_add_mul_I`: for real `a ≠ 0` and `Y ≥ 0`,
  `-i ∫₀^Y dy / (a + i y) = log a - log (a + i Y)`.
* `Complex.integral_Ioi_one_inv_mul_mul_inv_sub_I_mul_integral`: for real `a ≠ 0`,
  `∫₁^∞ (dy / y) a / (a + i y) - i ∫₀¹ dy / (a + i y) = log a - iπ/2`; the integrand on
  `(1, ∞)` is integrable for every real `a`
  (`Complex.integrableOn_Ioi_inv_mul_mul_inv_ofReal_add_mul_I`).
* `Matrix.IsHermitian.inv_add_smul_one`, `Matrix.IsHermitian.trace_inv_add_smul_one`,
  `Matrix.IsHermitian.trace_mul_inv_add_smul_one`: for Hermitian `A` over `RCLike 𝕜` and
  `c : 𝕜` with every `λⱼ + c ≠ 0`, `(A + c)⁻¹ = U diag (λ + c)⁻¹ U*` (`U` the eigenvector
  unitary), and its traces are the spectral sums.
* `Matrix.IsHermitian.neg_I_mul_integral_trace_resolvent`: for invertible Hermitian `H` and
  `Y ≥ 0`, `-i ∫₀^Y Tr (H + i y)⁻¹ dy = ∑ⱼ (log λⱼ - log (λⱼ + i Y))`.
* `Matrix.IsHermitian.integral_trace_resolvent_eq_sum_log`: for invertible Hermitian `H` of
  size `N`, `∫₁^∞ (dy / y) Tr [H (H + i y)⁻¹] - i ∫₀¹ Tr (H + i y)⁻¹ dy = ∑ⱼ log λⱼ - N iπ/2`,
  the first integrand being integrable
  (`Matrix.IsHermitian.integrableOn_Ioi_inv_mul_trace_mul_resolvent`).
* `Matrix.IsHermitian.exp_integral_trace_resolvent`: the exponential of that integral is
  `det H · e^{-iπ N / 2}`.

`∑ⱼ log λⱼ` differs from `log (det H)` by a multiple of `2πi` in general, so the determinant
itself is stated through `Complex.exp`.

Searched (pin `d13f23b7`): `Matrix.IsHermitian.spectral_theorem`,
`Matrix.IsHermitian.det_eq_prod_eigenvalues` and `Unitary.conjStarAlgAut` are used here;
`Matrix.IsHermitian.trace_eq_sum_eigenvalues` is the `c`-free trace. There is no inverse or
trace formula for `(A + c)⁻¹` and no integral formula for `det` or `log det` over `ℂ`
(`resolvent`, `log_det`, `trace_inv` under `Mathlib/Analysis/Matrix` and
`Mathlib/LinearAlgebra/Matrix`: none), and no closed form of `∫ dy / (a + i y)` (`integral_inv*`
in `Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean` is real). The scalar integrals use
`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`,
`MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`, `HasDerivAt.clog_real`,
`Complex.continuousWithinAt_log_of_re_neg_of_im_zero` and `Complex.log_ofReal_mul`. The real
positive definite proper-time formula `Matrix.PosDef.log_det_sub_log_det`
(`GibbsMeasure.Mathlib.Analysis.SpecialFunctions.ProperTime`) is a heat-kernel counterpart.

## References

* [FBM1] *Chamber fermion block analysis*, §6.1 "An integral for the determinant": the case
  `H = K γ₅`, whose spectral identities and scalar integrals are the results above.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology

namespace Complex

/-- `a + y i ≠ 0` for real `a ≠ 0` and every real `y`. -/
theorem ofReal_add_mul_I_ne_zero {a : ℝ} (ha : a ≠ 0) (y : ℝ) : (a : ℂ) + y * I ≠ 0 := by
  intro h
  exact ha (by simpa using congrArg re h)

/-- `a + y i ≠ 0` for every real `a` and real `y ≠ 0`. -/
theorem ofReal_add_mul_I_ne_zero_of_ne_zero (a : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (a : ℂ) + y * I ≠ 0 := by
  intro h
  exact hy (by simpa using congrArg im h)

/-- The derivative of `y ↦ a + y i` is `i`. -/
theorem hasDerivAt_ofReal_add_mul_I (a y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a : ℂ) + t * I) I y := by
  simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (a : ℂ)

/-- The derivative of `y ↦ log (a + y i)` is `i / (a + y i)` wherever `a + y i` lies in the
slit plane, i.e. for `0 < a` or `y ≠ 0`. -/
theorem hasDerivAt_log_ofReal_add_mul_I {a y : ℝ} (h : 0 < a ∨ y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ log (a + t * I)) (I * ((a : ℂ) + y * I)⁻¹) y := by
  have hs : (a : ℂ) + y * I ∈ slitPlane := mem_slitPlane_iff.2 (by simpa using h)
  simpa [div_eq_mul_inv] using (hasDerivAt_ofReal_add_mul_I a y).clog_real hs

/-- Along `y ≥ 0`, `y ↦ log (a + y i)` is continuous for real `a ≠ 0`: the path stays in the
closed upper half plane, on which `Complex.log` is continuous at the negative real axis. -/
theorem continuousOn_log_ofReal_add_mul_I {a : ℝ} (ha : a ≠ 0) :
    ContinuousOn (fun t : ℝ ↦ log (a + t * I)) (Ici 0) := by
  intro t ht
  have hc : Continuous fun t : ℝ ↦ (a : ℂ) + t * I := by fun_prop
  by_cases h : 0 < a ∨ t ≠ 0
  · exact (hasDerivAt_log_ofReal_add_mul_I h).continuousAt.continuousWithinAt
  · push Not at h
    obtain ⟨ha', rfl⟩ := h
    have hw := continuousWithinAt_log_of_re_neg_of_im_zero (z := (a : ℂ) + ((0 : ℝ) : ℂ) * I)
      (by simpa using lt_of_le_of_ne ha' ha) (by simp)
    exact hw.comp (f := fun t : ℝ ↦ (a : ℂ) + t * I) hc.continuousWithinAt
      (fun s hs ↦ by simpa using hs)

/-- `y ↦ (a + y i)⁻¹` is continuous for real `a ≠ 0`. -/
theorem continuous_inv_ofReal_add_mul_I {a : ℝ} (ha : a ≠ 0) :
    Continuous fun y : ℝ ↦ ((a : ℂ) + y * I)⁻¹ :=
  (by fun_prop : Continuous fun y : ℝ ↦ (a : ℂ) + y * I).inv₀ (ofReal_add_mul_I_ne_zero ha)

/-- **The resolvent integral of a real number**: for real `a ≠ 0` and `Y ≥ 0`,
`-i ∫₀^Y dy / (a + i y) = log a - log (a + i Y)`, with the principal logarithm. -/
theorem neg_I_mul_integral_inv_ofReal_add_mul_I {a : ℝ} (ha : a ≠ 0) {Y : ℝ} (hY : 0 ≤ Y) :
    -I * ∫ y in (0 : ℝ)..Y, ((a : ℂ) + y * I)⁻¹ = log a - log (a + Y * I) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ I * ((a : ℂ) + t * I)⁻¹) volume 0 Y := by
    exact (continuous_const.mul (continuous_inv_ofReal_add_mul_I ha)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hY
    ((continuousOn_log_ofReal_add_mul_I ha).mono Icc_subset_Ici_self)
    (fun t ht ↦ hasDerivAt_log_ofReal_add_mul_I (Or.inr ht.1.ne')) hint
  rw [intervalIntegral.integral_const_mul] at h
  simp only [ofReal_zero, zero_mul, add_zero] at h
  rw [neg_mul, h, neg_sub]

/-- `‖y⁻¹ · a (a + i y)⁻¹‖ ≤ |a| y⁻²` for `y > 0`, since `‖a + i y‖ ≥ y`. -/
theorem norm_inv_mul_mul_inv_ofReal_add_mul_I_le (a : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ)⁻¹ * (a * ((a : ℂ) + y * I)⁻¹)‖ ≤ |a| * y ^ (-2 : ℝ) := by
  have hle : y ≤ ‖(a : ℂ) + y * I‖ := by
    simpa [abs_of_pos hy] using abs_im_le_norm ((a : ℂ) + y * I)
  have hinv : ‖(a : ℂ) + y * I‖⁻¹ ≤ y⁻¹ := inv_anti₀ hy hle
  rw [rpow_neg hy.le, rpow_two, norm_mul, norm_mul, norm_inv, norm_inv, norm_real,
    norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy, pow_two, mul_inv]
  calc y⁻¹ * (|a| * ‖(a : ℂ) + y * I‖⁻¹) ≤ y⁻¹ * (|a| * y⁻¹) := by gcongr
    _ = |a| * (y⁻¹ * y⁻¹) := by ring

/-- `y ↦ y⁻¹ · a (a + i y)⁻¹` is integrable on `(1, ∞)` for every real `a`. -/
theorem integrableOn_Ioi_inv_mul_mul_inv_ofReal_add_mul_I (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ * (a * ((a : ℂ) + y * I)⁻¹)) (Ioi 1) := by
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
    zero_lt_one).const_mul |a|) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
  exact norm_inv_mul_mul_inv_ofReal_add_mul_I_le a (zero_lt_one.trans hy)

/-- `log y - log (a + i y) → -iπ/2` as `y → ∞`, for every real `a`. -/
theorem tendsto_log_ofReal_sub_log_ofReal_add_mul_I (a : ℝ) :
    Tendsto (fun y : ℝ ↦ log y - log (a + y * I)) atTop (𝓝 (-(π / 2 * I))) := by
  have h0 : Tendsto (fun y : ℝ ↦ ((a / y : ℝ) : ℂ) + I) atTop (𝓝 I) := by
    simpa using ((continuous_ofReal.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_id)).add_const I
  have h1 := ((continuousAt_clog (mem_slitPlane_iff.2 (by simp))).tendsto.comp h0).neg
  rw [log_I] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hne : ((a / y : ℝ) : ℂ) + I ≠ 0 := by
    simpa [mul_comm] using ofReal_add_mul_I_ne_zero_of_ne_zero (a / y) one_ne_zero
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hy)
  have hmul : (a : ℂ) + y * I = y * (((a / y : ℝ) : ℂ) + I) := by
    push_cast
    field_simp
  rw [Function.comp_apply, hmul, log_ofReal_mul hy hne, ← ofReal_log hy.le]
  ring

/-- **The improper resolvent integral of a real number**: for real `a ≠ 0`,
`∫₁^∞ (dy / y) a / (a + i y) - i ∫₀¹ dy / (a + i y) = log a - iπ/2`, with the principal
logarithm. -/
theorem integral_Ioi_one_inv_mul_mul_inv_sub_I_mul_integral {a : ℝ} (ha : a ≠ 0) :
    (∫ y in Ioi (1 : ℝ), (y : ℂ)⁻¹ * (a * ((a : ℂ) + y * I)⁻¹)) -
      I * ∫ y in (0 : ℝ)..1, ((a : ℂ) + y * I)⁻¹ = log a - π / 2 * I := by
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ log t - log (a + t * I))
      ((y : ℂ)⁻¹ * (a * ((a : ℂ) + y * I)⁻¹)) y := by
    intro y hy
    have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hy)
    have hne := ofReal_add_mul_I_ne_zero ha y
    refine (((hasDerivAt_id y).ofReal_comp.clog_real (ofReal_mem_slitPlane.2 hy)).sub
      (hasDerivAt_log_ofReal_add_mul_I (Or.inr (ne_of_gt hy)))).congr_deriv ?_
    simp only [id, ofReal_one]
    field_simp
    ring
  have hIoi := integral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv 1 one_pos).continuousAt.continuousWithinAt
    (fun y hy ↦ hderiv y (zero_lt_one.trans hy))
    (integrableOn_Ioi_inv_mul_mul_inv_ofReal_add_mul_I a)
    (tendsto_log_ofReal_sub_log_ofReal_add_mul_I a)
  have h01 := neg_I_mul_integral_inv_ofReal_add_mul_I ha zero_le_one
  rw [hIoi]
  simp only [ofReal_one, log_one, one_mul, zero_sub] at h01 ⊢
  linear_combination h01

end Complex

/-! ### Resolvent traces of a Hermitian matrix -/

namespace Matrix

open Unitary

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The trace is invariant under unitary conjugation. -/
theorem trace_conjStarAlgAut {R : Type*} [CommSemiring R] [StarRing R]
    (U : unitary (Matrix ι ι R)) (X : Matrix ι ι R) :
    trace (conjStarAlgAut R _ U X) = trace X := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

namespace IsHermitian

variable {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
include hA

/-- `A + c = U (diag (λ + c)) U*`, `U` the eigenvector unitary of a Hermitian `A`. -/
theorem add_smul_one_eq_conjStarAlgAut (c : 𝕜) :
    A + c • 1 = conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
      (diagonal fun j ↦ (hA.eigenvalues j : 𝕜) + c) := by
  rw [← diagonal_add, ← smul_one_eq_diagonal, map_add, map_smul, map_one]
  conv_lhs => rw [hA.spectral_theorem]
  rfl

/-- **The resolvent of a Hermitian matrix**: `(A + c)⁻¹ = U (diag (λ + c)⁻¹) U*` whenever no
`λ_j + c` vanishes. -/
theorem inv_add_smul_one {c : 𝕜} (hc : ∀ j, (hA.eigenvalues j : 𝕜) + c ≠ 0) :
    (A + c • 1)⁻¹ = conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
      (diagonal fun j ↦ ((hA.eigenvalues j : 𝕜) + c)⁻¹) := by
  refine inv_eq_left_inv ?_
  rw [hA.add_smul_one_eq_conjStarAlgAut, ← map_mul, diagonal_mul_diagonal, ← map_one
    (conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary), ← diagonal_one]
  congr 2
  funext j
  exact inv_mul_cancel₀ (hc j)

/-- **The trace of the resolvent**: `Tr (A + c)⁻¹ = ∑_j (λ_j + c)⁻¹`. -/
theorem trace_inv_add_smul_one {c : 𝕜} (hc : ∀ j, (hA.eigenvalues j : 𝕜) + c ≠ 0) :
    trace ((A + c • 1)⁻¹) = ∑ j, ((hA.eigenvalues j : 𝕜) + c)⁻¹ := by
  rw [hA.inv_add_smul_one hc, trace_conjStarAlgAut, trace_diagonal]

/-- `Tr [A (A + c)⁻¹] = ∑_j λ_j (λ_j + c)⁻¹`. -/
theorem trace_mul_inv_add_smul_one {c : 𝕜} (hc : ∀ j, (hA.eigenvalues j : 𝕜) + c ≠ 0) :
    trace (A * (A + c • 1)⁻¹) =
      ∑ j, (hA.eigenvalues j : 𝕜) * ((hA.eigenvalues j : 𝕜) + c)⁻¹ := by
  have key : A * (A + c • 1)⁻¹ = conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
        diagonal fun j ↦ ((hA.eigenvalues j : 𝕜) + c)⁻¹) := by
    rw [map_mul, ← hA.spectral_theorem, hA.inv_add_smul_one hc]
  rw [key, trace_conjStarAlgAut, diagonal_mul_diagonal, trace_diagonal]
  rfl

end IsHermitian

end Matrix

/-! ### The determinant as a resolvent integral -/

namespace Matrix.IsHermitian

open Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
include hH

/-- An invertible Hermitian matrix has nonzero eigenvalues. -/
theorem eigenvalues_ne_zero_of_det_ne_zero (hdet : H.det ≠ 0) (j : ι) :
    hH.eigenvalues j ≠ 0 := by
  rw [hH.det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff] at hdet
  exact fun h ↦ hdet j (Finset.mem_univ j) (by simp [h])

/-- `Tr (H + i y)⁻¹ = ∑_j (λ_j + i y)⁻¹` for an invertible Hermitian `H` and real `y`. -/
theorem trace_resolvent (hdet : H.det ≠ 0) (y : ℝ) :
    trace ((H + ((y : ℂ) * I) • 1)⁻¹) = ∑ j, ((hH.eigenvalues j : ℂ) + y * I)⁻¹ :=
  hH.trace_inv_add_smul_one fun j ↦
    ofReal_add_mul_I_ne_zero (hH.eigenvalues_ne_zero_of_det_ne_zero hdet j) y

/-- `Tr [H (H + i y)⁻¹] = ∑_j λ_j (λ_j + i y)⁻¹` for an invertible Hermitian `H` and real
`y`. -/
theorem trace_mul_resolvent (hdet : H.det ≠ 0) (y : ℝ) :
    trace (H * (H + ((y : ℂ) * I) • 1)⁻¹) =
      ∑ j, (hH.eigenvalues j : ℂ) * ((hH.eigenvalues j : ℂ) + y * I)⁻¹ :=
  hH.trace_mul_inv_add_smul_one fun j ↦
    ofReal_add_mul_I_ne_zero (hH.eigenvalues_ne_zero_of_det_ne_zero hdet j) y

/-- `y ↦ Tr (H + i y)⁻¹` is interval integrable for an invertible Hermitian `H`. -/
theorem intervalIntegrable_trace_resolvent (hdet : H.det ≠ 0) (s t : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ trace ((H + ((y : ℂ) * I) • 1)⁻¹)) volume s t := by
  simp only [hH.trace_resolvent hdet]
  exact (continuous_finsetSum _ fun j _ ↦ continuous_inv_ofReal_add_mul_I
    (hH.eigenvalues_ne_zero_of_det_ne_zero hdet j)).intervalIntegrable _ _

/-- `y ↦ y⁻¹ Tr [H (H + i y)⁻¹]` is integrable on `(1, ∞)` for an invertible Hermitian `H`. -/
theorem integrableOn_Ioi_inv_mul_trace_mul_resolvent (hdet : H.det ≠ 0) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ * trace (H * (H + ((y : ℂ) * I) • 1)⁻¹)) (Ioi 1) := by
  simp only [hH.trace_mul_resolvent hdet, Finset.mul_sum]
  exact integrable_finsetSum _ fun j _ ↦
    integrableOn_Ioi_inv_mul_mul_inv_ofReal_add_mul_I (hH.eigenvalues j)

/-- **The resolvent integral of an invertible Hermitian matrix**: for `Y ≥ 0`,
`-i ∫₀^Y Tr (H + i y)⁻¹ dy = ∑_j (log λ_j - log (λ_j + i Y))`, with the principal
logarithm. -/
theorem neg_I_mul_integral_trace_resolvent (hdet : H.det ≠ 0) {Y : ℝ} (hY : 0 ≤ Y) :
    -I * ∫ y in (0 : ℝ)..Y, trace ((H + ((y : ℂ) * I) • 1)⁻¹) =
      ∑ j, (Complex.log (hH.eigenvalues j) - Complex.log (hH.eigenvalues j + Y * I)) := by
  simp only [hH.trace_resolvent hdet]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (continuous_inv_ofReal_add_mul_I
    (hH.eigenvalues_ne_zero_of_det_ne_zero hdet j)).intervalIntegrable _ _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    neg_I_mul_integral_inv_ofReal_add_mul_I (hH.eigenvalues_ne_zero_of_det_ne_zero hdet j) hY

/-- **The logarithm of the determinant as a resolvent integral**: for an invertible Hermitian
`H` of size `N`,
`∫₁^∞ (dy / y) Tr [H (H + i y)⁻¹] - i ∫₀¹ Tr (H + i y)⁻¹ dy = ∑_j log λ_j - N iπ/2`,
with the principal logarithm of the eigenvalues `λ_j`. -/
theorem integral_trace_resolvent_eq_sum_log (hdet : H.det ≠ 0) :
    (∫ y in Ioi (1 : ℝ), (y : ℂ)⁻¹ * trace (H * (H + ((y : ℂ) * I) • 1)⁻¹)) -
        I * ∫ y in (0 : ℝ)..1, trace ((H + ((y : ℂ) * I) • 1)⁻¹) =
      ∑ j, Complex.log (hH.eigenvalues j) - Fintype.card ι * (π / 2 * I) := by
  have hev := hH.eigenvalues_ne_zero_of_det_ne_zero hdet
  simp only [hH.trace_mul_resolvent hdet, hH.trace_resolvent hdet, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ ↦
      integrableOn_Ioi_inv_mul_mul_inv_ofReal_add_mul_I (hH.eigenvalues j),
    intervalIntegral.integral_finsetSum fun j _ ↦
      (continuous_inv_ofReal_add_mul_I (hev j)).intervalIntegrable _ _,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun j _ ↦
    integral_Ioi_one_inv_mul_mul_inv_sub_I_mul_integral (hev j)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The determinant as a resolvent integral**: for an invertible Hermitian `H` of size `N`,
`exp (∫₁^∞ (dy / y) Tr [H (H + i y)⁻¹] - i ∫₀¹ Tr (H + i y)⁻¹ dy) = det H · e^{-iπ N / 2}`. -/
theorem exp_integral_trace_resolvent (hdet : H.det ≠ 0) :
    Complex.exp ((∫ y in Ioi (1 : ℝ), (y : ℂ)⁻¹ * trace (H * (H + ((y : ℂ) * I) • 1)⁻¹)) -
        I * ∫ y in (0 : ℝ)..1, trace ((H + ((y : ℂ) * I) • 1)⁻¹)) =
      H.det * Complex.exp (-(π / 2 * I) * Fintype.card ι) := by
  have hev := hH.eigenvalues_ne_zero_of_det_ne_zero hdet
  rw [hH.integral_trace_resolvent_eq_sum_log hdet, sub_eq_add_neg, Complex.exp_add,
    Complex.exp_sum, hH.det_eq_prod_eigenvalues]
  congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ Complex.exp_log (ofReal_ne_zero.2 (hev j))
  · ring_nf

end Matrix.IsHermitian
