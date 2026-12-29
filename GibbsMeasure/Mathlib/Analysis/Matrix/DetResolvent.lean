/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Det
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The determinant through the resolvent trace along the imaginary axis

For a complex square matrix `H` with `H + i y` invertible for `y ≥ 0`, Jacobi's formula
`(det (H + i y))' = i det (H + i y) Tr (H + i y)⁻¹` integrates, with no logarithm and no
spectral hypothesis, to

  `exp (-i ∫₀^Y Tr (H + i y)⁻¹ dy) · det (H + i Y) = det H`
  (`Matrix.exp_neg_I_mul_integral_trace_inv_mul_det`).

As `Y → ∞`, `det (H + i Y) / (i Y)^N → 1` (`Matrix.tendsto_det_add_mul_I_smul_one_div_pow`), so
for two such matrices of the same size `N`

  `exp (-i ∫₀^∞ Tr [(H + i y)⁻¹ - (H₀ + i y)⁻¹] dy) = det H / det H₀`
  (`Matrix.exp_neg_I_mul_integral_trace_inv_sub`),

the integrand being integrable (`Matrix.integrableOn_Ioi_trace_inv_sub`), and

  `exp (∫₁^∞ (dy / y) Tr [H (H + i y)⁻¹] - i ∫₀¹ Tr (H + i y)⁻¹ dy) = (-i)^N det H`
  (`Matrix.exp_integral_inv_mul_trace_mul_inv_sub`).

With a spin involution `S` (`S² = 1`) and `H = K S`, `S (K + i y S)⁻¹ = (K S + i y)⁻¹`
(`Matrix.mul_inv_add_smul_of_mul_self`): these are FBM1's (determinant-integral-positive-level)
and (determinant-integral-level-zero) for an operator `K` with `K + i γ₅ y` invertible,
`Matrix.exp_neg_I_mul_integral_trace_mul_inv_sub` and
`Matrix.exp_integral_inv_mul_trace_mul_inv_sub_of_mul_self`. Nothing is assumed about the
spectrum of `K`; for real connections `K γ₅` is Hermitian, which is the setting of
`GibbsMeasure/Mathlib/Analysis/Matrix/LogDet.lean`, whose `Matrix.IsHermitian` identities are
the special case of invertible Hermitian `H`.

For the integrands: `Matrix.norm_trace_mul_le` (`|Tr (A B)| ≤ (∑ᵢⱼ |Aᵢⱼ|) max |B|`),
`integral_Ioi_inv_sq_add_sq` (`∫₀^∞ (b² + y²)⁻¹ dy = π / (2 b)`),
`integral_Ioi_one_inv_mul_inv_one_add` and `integral_zero_one_inv_one_add` (both `log 2`), and
`MeasureTheory.integrableOn_Ioi_of_continuousOn_of_norm_le_inv_sq`. The reference determinant:
`Matrix.IsHermitian.det_smul_one_add_smul_of_mul_self`, `det (b + c P) = b^(N - r) (b + c)^r` for
an orthogonal projection `P` of rank `r`.

Searched (pin `d13f23b7`): `HasDerivAt.matrix_det_of_isUnit` (Jacobi's formula,
`GibbsMeasure/Mathlib/Analysis/Calculus/Deriv/Det.lean`), `continuousAt_matrix_inv`,
`Matrix.det_smul`, `intervalIntegral.integral_hasDerivAt_right`,
`constant_of_has_deriv_right_zero`, `intervalIntegral_tendsto_integral_Ioi`,
`integrableOn_Ioi_rpow_of_lt` and `integral_Ioi_inv_one_add_sq` are consumed. There is no
determinant identity for a non-Hermitian matrix through resolvent integrals (`resolvent`,
`trace_inv`, `log_det` under `Mathlib/Analysis/Matrix`, `Mathlib/LinearAlgebra/Matrix`: none).

## References

* [FBM1] *Chamber fermion locality and local integration*, §6.1 "An integral for the
  determinant".
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `(c A)⁻¹ = c⁻¹ A⁻¹` for a nonzero scalar `c` over a field, invertible or not. -/
theorem inv_smul_of_ne_zero {K : Type*} [Field K] (A : Matrix n n K) {c : K} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · have h := inv_smul' A (Units.mk0 c hc) hA
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at h
    exact h
  · have hcA : ¬IsUnit (c • A).det := by
      rw [det_smul, IsUnit.mul_iff, not_and_or]
      exact Or.inr hA
    rw [nonsing_inv_apply_not_isUnit _ hA, nonsing_inv_apply_not_isUnit _ hcA, smul_zero]

section Line

variable (H : Matrix n n ℂ)

omit [Fintype n] in
theorem continuous_add_mul_I_smul_one :
    Continuous fun y : ℝ ↦ H + ((y : ℂ) * I) • (1 : Matrix n n ℂ) :=
  continuous_const.add ((continuous_ofReal.mul continuous_const).smul continuous_const)

theorem continuous_det_add_mul_I_smul_one :
    Continuous fun y : ℝ ↦ (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det :=
  (continuous_add_mul_I_smul_one H).matrix_det

theorem isOpen_setOf_det_add_mul_I_smul_one_ne_zero :
    IsOpen {y : ℝ | (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0} :=
  isOpen_ne_fun (continuous_det_add_mul_I_smul_one H) continuous_const

/-- The resolvent `(H + i y)⁻¹` is continuous where `H + i y` is invertible. -/
theorem continuousAt_inv_add_mul_I_smul_one {y : ℝ}
    (hy : (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ (H + ((t : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹) y := by
  refine (continuousAt_matrix_inv _ ?_).comp (continuous_add_mul_I_smul_one H).continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hy

theorem continuousAt_trace_inv_add_mul_I_smul_one {y : ℝ}
    (hy : (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ ((H + ((t : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace) y :=
  (continuous_id.matrix_trace).continuousAt.comp (continuousAt_inv_add_mul_I_smul_one H hy)

/-- **Jacobi's formula along the imaginary axis**:
`(det (H + i y))' = i det (H + i y) Tr (H + i y)⁻¹`. -/
theorem hasDerivAt_det_add_mul_I_smul_one {y : ℝ}
    (hy : (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (H + ((t : ℂ) * I) • (1 : Matrix n n ℂ)).det)
      (I * (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det *
        ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace) y := by
  have hT : HasDerivAt (fun z : ℂ ↦ H + (z * I) • (1 : Matrix n n ℂ))
      (I • (1 : Matrix n n ℂ)) (y : ℂ) := by
    refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
    simpa using (((hasDerivAt_id (y : ℂ)).mul_const I).mul_const
      ((1 : Matrix n n ℂ) i j)).const_add (H i j)
  have h := (hT.matrix_det_of_isUnit (isUnit_iff_ne_zero.2 hy)).comp_ofReal
  convert h using 1
  rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
  ring

/-- **The determinant through the integrated resolvent trace**: if `H + i y` is invertible for
`0 ≤ y ≤ Y`, then `exp (-i ∫₀^Y Tr (H + i y)⁻¹ dy) det (H + i Y) = det H`. -/
theorem exp_neg_I_mul_integral_trace_inv_mul_det {Y : ℝ} (hY : 0 ≤ Y)
    (hH : ∀ y ∈ Icc 0 Y, (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0) :
    exp (-I * ∫ y in (0 : ℝ)..Y, ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace) *
        (H + ((Y : ℂ) * I) • (1 : Matrix n n ℂ)).det = H.det := by
  set f : ℝ → ℂ := fun y ↦ ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace with hfdef
  set D : ℝ → ℂ := fun y ↦ (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det with hDdef
  set U : Set ℝ := {y | D y ≠ 0}
  have hU : IsOpen U := isOpen_setOf_det_add_mul_I_smul_one_ne_zero H
  have hfU : ContinuousOn f U := fun y hy ↦
    (continuousAt_trace_inv_add_mul_I_smul_one H hy).continuousWithinAt
  have hfI : ContinuousOn f (Icc 0 Y) := hfU.mono fun y hy ↦ hH y hy
  set g : ℝ → ℂ := fun t ↦ exp (-I * ∫ y in (0 : ℝ)..t, f y) * D t with hgdef
  have hprim : ContinuousOn (fun t ↦ ∫ y in (0 : ℝ)..t, f y) (Icc 0 Y) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := Y)
      (f := f) (by rw [uIcc_of_le hY]; exact hfI.integrableOn_Icc)
    rwa [uIcc_of_le hY] at h
  have hg : ∀ t ∈ Icc 0 Y, g t = g 0 := by
    refine constant_of_has_deriv_right_zero ?_ fun t ht ↦ ?_
    · exact (continuous_exp.comp_continuousOn (continuousOn_const.mul hprim)).mul
        (continuous_det_add_mul_I_smul_one H).continuousOn
    · have htU : t ∈ U := hH t (Ico_subset_Icc_self ht)
      have hint : HasDerivAt (fun u ↦ ∫ y in (0 : ℝ)..u, f y) (f t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hfI.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1)
          (hfU.stronglyMeasurableAtFilter hU t htU)
          (continuousAt_trace_inv_add_mul_I_smul_one H htU)
      have h := ((hint.const_mul (-I)).cexp).mul (hasDerivAt_det_add_mul_I_smul_one H htU)
      convert h.hasDerivWithinAt using 1
      simp only [hfdef]
      ring
  have h := hg Y ⟨hY, le_rfl⟩
  simpa [hgdef, hDdef] using h

/-- **The determinant grows like `(i Y)^N`**: `det (H + i Y) / (i Y)^N → 1` as `Y → ∞`. -/
theorem tendsto_det_add_mul_I_smul_one_div_pow :
    Tendsto (fun Y : ℝ ↦ (H + ((Y : ℂ) * I) • (1 : Matrix n n ℂ)).det /
      ((Y : ℂ) * I) ^ Fintype.card n) atTop (𝓝 1) := by
  have hε : Tendsto (fun Y : ℝ ↦ ((Y : ℂ) * I)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
    exact tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop
  have hc : Continuous fun z : ℂ ↦ ((1 : Matrix n n ℂ) + z • H).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have h1 := (hc.tendsto 0).comp hε
  simp only [zero_smul, add_zero, det_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  have hYI : (Y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hY.ne') I_ne_zero
  have hsplit : H + ((Y : ℂ) * I) • (1 : Matrix n n ℂ) =
      ((Y : ℂ) * I) • ((1 : Matrix n n ℂ) + ((Y : ℂ) * I)⁻¹ • H) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hYI, one_smul, add_comm]
  rw [Function.comp_apply, hsplit, det_smul, mul_div_cancel_left₀ _ (pow_ne_zero _ hYI)]

omit [Fintype n] in
/-- `H + i y = (i y) (1 + (i y)⁻¹ H)` for `y ≠ 0`. -/
theorem add_mul_I_smul_one_eq_smul {y : ℝ} (hy : y ≠ 0) :
    H + ((y : ℂ) * I) • (1 : Matrix n n ℂ) =
      ((y : ℂ) * I) • ((1 : Matrix n n ℂ) + ((y : ℂ) * I)⁻¹ • H) := by
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hy) I_ne_zero
  rw [smul_add, smul_smul, mul_inv_cancel₀ hyI, one_smul, add_comm]

/-- The resolvent through `ε = (i y)⁻¹`: `(H + i y)⁻¹ = ε (1 + ε H)⁻¹` for `y ≠ 0`. -/
theorem inv_add_mul_I_smul_one_eq {y : ℝ} (hy : y ≠ 0) :
    (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹ =
      ((y : ℂ) * I)⁻¹ • ((1 : Matrix n n ℂ) + ((y : ℂ) * I)⁻¹ • H)⁻¹ := by
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hy) I_ne_zero
  rw [add_mul_I_smul_one_eq_smul H hy, inv_smul_of_ne_zero _ hyI]

end Line

/-! ### Integrability -/

/-- **A continuous function with `O(y⁻²)` decay is integrable at infinity**: continuous on
`[a, ∞)` with `‖f y‖ ≤ C (y²)⁻¹` for `y > R > 0`, `f` is integrable on `(a, ∞)`. -/
theorem _root_.MeasureTheory.integrableOn_Ioi_of_continuousOn_of_norm_le_inv_sq
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a R C : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Ici a)) (hle : ∀ y, R < y → ‖f y‖ ≤ C * (y ^ 2)⁻¹) :
    IntegrableOn f (Ioi a) := by
  set b := max a R
  have hb : 0 < b := lt_of_lt_of_le hR (le_max_right a R)
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left a R)]
  refine IntegrableOn.union ?_ ?_
  · exact ((hf.mono (show Icc a b ⊆ Ici a from fun _ hy ↦ hy.1)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  · have hg : IntegrableOn (fun y : ℝ ↦ C * y ^ (-2 : ℝ)) (Ioi b) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hb).const_mul C
    refine hg.mono' ((hf.mono (show Ioi b ⊆ Ici a from fun y hy ↦
      (le_max_left a R).trans (le_of_lt hy))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
    have hy0 : 0 < y := hb.trans hy
    rw [Real.rpow_neg hy0.le, Real.rpow_two]
    exact hle y (lt_of_le_of_lt (le_max_right a R) hy)

/-- A function continuous at `0` is bounded near `0`: there is `R > 0` with
`‖φ ε‖ ≤ ‖φ 0‖ + 1` for `‖ε‖ < R⁻¹`. -/
theorem _root_.ContinuousAt.exists_norm_le_add_one {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {φ : E → F} (hφ : ContinuousAt φ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε, ‖ε‖ < R⁻¹ → ‖φ ε‖ ≤ ‖φ 0‖ + 1 := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hφ 1 one_pos
  refine ⟨δ⁻¹, inv_pos.2 hδ, fun ε hε ↦ ?_⟩
  rw [inv_inv] at hε
  have := h (by simpa using hε)
  rw [dist_eq_norm] at this
  linarith [norm_le_norm_add_norm_sub' (φ ε) (φ 0)]

section Improper

variable (H H₀ : Matrix n n ℂ)

/-- `ε ↦ (1 + ε H)⁻¹` is continuous at `0`. -/
theorem continuousAt_inv_one_add_smul :
    ContinuousAt (fun ε : ℂ ↦ ((1 : Matrix n n ℂ) + ε • H)⁻¹) 0 := by
  have hc : Continuous fun ε : ℂ ↦ (1 : Matrix n n ℂ) + ε • H :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine (continuousAt_matrix_inv _ ?_).comp hc.continuousAt
  simp only [zero_smul, add_zero, det_one]
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ one_ne_zero

/-- **The resolvent traces of two matrices differ by `O(y⁻²)`**, so their difference is integrable
on `(0, ∞)` when both resolvents exist for `y ≥ 0`. -/
theorem integrableOn_Ioi_trace_inv_sub
    (hH : ∀ y : ℝ, 0 ≤ y → (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0)
    (hH₀ : ∀ y : ℝ, 0 ≤ y → (H₀ + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0) :
    IntegrableOn (fun y : ℝ ↦ ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹ -
      (H₀ + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace) (Ioi 0) := by
  set φ : ℂ → ℂ := fun ε ↦ (((1 : Matrix n n ℂ) + ε • H)⁻¹ * (H₀ - H) *
    ((1 : Matrix n n ℂ) + ε • H₀)⁻¹).trace with hφdef
  have hφ : ContinuousAt φ 0 :=
    (continuous_id.matrix_trace).continuousAt.comp
      (((continuousAt_inv_one_add_smul H).mul continuousAt_const).mul
        (continuousAt_inv_one_add_smul H₀))
  obtain ⟨R, hR, hφR⟩ := hφ.exists_norm_le_add_one
  refine integrableOn_Ioi_of_continuousOn_of_norm_le_inv_sq (C := ‖φ 0‖ + 1) hR ?_
    fun y hy ↦ ?_
  · intro y hy
    exact ((continuous_id.matrix_trace).continuousAt.comp
      ((continuousAt_inv_add_mul_I_smul_one H (hH y hy)).sub
        (continuousAt_inv_add_mul_I_smul_one H₀ (hH₀ y hy)))).continuousWithinAt
  · have hy0 : 0 < y := hR.trans hy
    set ε : ℂ := ((y : ℂ) * I)⁻¹ with hεdef
    have hεn : ‖ε‖ = y⁻¹ := by
      simp [hεdef, norm_inv, abs_of_pos hy0]
    have hA : IsUnit ((1 : Matrix n n ℂ) + ε • H).det := by
      have h := hH y hy0.le
      rw [add_mul_I_smul_one_eq_smul H hy0.ne', det_smul] at h
      exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h)
    have hB : IsUnit ((1 : Matrix n n ℂ) + ε • H₀).det := by
      have h := hH₀ y hy0.le
      rw [add_mul_I_smul_one_eq_smul H₀ hy0.ne', det_smul] at h
      exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h)
    have hres : ((1 : Matrix n n ℂ) + ε • H)⁻¹ - ((1 : Matrix n n ℂ) + ε • H₀)⁻¹ =
        ε • (((1 : Matrix n n ℂ) + ε • H)⁻¹ * (H₀ - H) * ((1 : Matrix n n ℂ) + ε • H₀)⁻¹) := by
      have h1 := nonsing_inv_mul _ hA
      have h2 := mul_nonsing_inv _ hB
      calc ((1 : Matrix n n ℂ) + ε • H)⁻¹ - ((1 : Matrix n n ℂ) + ε • H₀)⁻¹
          = ((1 : Matrix n n ℂ) + ε • H)⁻¹ * (((1 : Matrix n n ℂ) + ε • H₀) -
              ((1 : Matrix n n ℂ) + ε • H)) * ((1 : Matrix n n ℂ) + ε • H₀)⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_one,
              h1, Matrix.one_mul]
        _ = _ := by
            rw [add_sub_add_left_eq_sub, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]
    have heq : ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹ -
        (H₀ + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace = ε ^ 2 * φ ε := by
      rw [inv_add_mul_I_smul_one_eq H hy0.ne', inv_add_mul_I_smul_one_eq H₀ hy0.ne', ← smul_sub,
        hres, smul_smul, trace_smul, smul_eq_mul, sq]
    rw [heq, norm_mul, norm_pow, hεn, mul_comm, inv_pow]
    gcongr
    exact hφR ε (by rw [hεn]; exact inv_strictAnti₀ hR hy)

/-- **The determinant ratio as an integrated resolvent trace** (FBM1
(determinant-integral-positive-level)): if `H + i y` and `H₀ + i y` are invertible for
`y ≥ 0`, then `exp (-i ∫₀^∞ Tr [(H + i y)⁻¹ - (H₀ + i y)⁻¹] dy) = det H / det H₀`. -/
theorem exp_neg_I_mul_integral_trace_inv_sub
    (hH : ∀ y : ℝ, 0 ≤ y → (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0)
    (hH₀ : ∀ y : ℝ, 0 ≤ y → (H₀ + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0) :
    exp (-I * ∫ y in Ioi (0 : ℝ), ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹ -
      (H₀ + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace) = H.det / H₀.det := by
  have hII : ∀ (K : Matrix n n ℂ), (∀ y : ℝ, 0 ≤ y →
      (K + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0) → ∀ Y : ℝ, 0 ≤ Y → IntervalIntegrable
        (fun y : ℝ ↦ ((K + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace) volume 0 Y := by
    intro K hK Y hY
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    rw [uIcc_of_le hY] at hy
    exact (continuousAt_trace_inv_add_mul_I_smul_one K (hK y hy.1)).continuousWithinAt
  have hint := integrableOn_Ioi_trace_inv_sub H H₀ hH hH₀
  have h1 := ((continuous_exp.tendsto _).comp
    ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul (-I)))
  have h2 := ((tendsto_det_add_mul_I_smul_one_div_pow H₀).div
    (tendsto_det_add_mul_I_smul_one_div_pow H) one_ne_zero).const_mul (H.det / H₀.det)
  rw [div_one, mul_one] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with Y hY
  have hd := hH Y hY.le
  have hd₀ := hH₀ Y hY.le
  have hp : ((Y : ℂ) * I) ^ Fintype.card n ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (ofReal_ne_zero.2 hY.ne') I_ne_zero)
  have hdet₀ : H₀.det ≠ 0 := by simpa using hH₀ 0 le_rfl
  have ea := exp_neg_I_mul_integral_trace_inv_mul_det H hY.le fun y hy ↦ hH y hy.1
  have eb := exp_neg_I_mul_integral_trace_inv_mul_det H₀ hY.le fun y hy ↦ hH₀ y hy.1
  rw [← eq_div_iff hd] at ea
  rw [← eq_div_iff hd₀] at eb
  have hsplit : (fun y : ℝ ↦ ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹ -
      (H₀ + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace) =
      fun y : ℝ ↦ ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace -
        ((H₀ + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace :=
    funext fun y ↦ trace_sub _ _
  simp only [Function.comp_apply, id, Pi.div_apply]
  rw [hsplit, intervalIntegral.integral_sub (hII H hH Y hY.le) (hII H₀ hH₀ Y hY.le), mul_sub,
    exp_sub, ea, eb]
  field_simp

/-- `y⁻¹ Tr [H (H + i y)⁻¹] = N y⁻¹ - i Tr (H + i y)⁻¹` where `H + i y` is invertible. -/
theorem inv_mul_trace_mul_inv_add_mul_I_smul_one {y : ℝ} (hy : y ≠ 0)
    (hd : (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0) :
    (y : ℂ)⁻¹ * (H * (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace =
      Fintype.card n * (y : ℂ)⁻¹ - I * ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace := by
  have h1 : H * (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹ =
      1 - ((y : ℂ) * I) • (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹ := by
    have hm := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hm
    rw [eq_sub_iff_add_eq]
    exact hm
  rw [h1, trace_sub, trace_one, trace_smul, smul_eq_mul]
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy
  field_simp

/-- The level-zero integrand `y⁻¹ Tr [H (H + i y)⁻¹]` is integrable on `(1, ∞)` when `H + i y`
is invertible for `y ≥ 0`. -/
theorem integrableOn_Ioi_inv_mul_trace_mul_inv
    (hH : ∀ y : ℝ, 0 ≤ y → (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ * (H * (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace)
      (Ioi 1) := by
  set ψ : ℂ → ℂ := fun ε ↦ (H * ((1 : Matrix n n ℂ) + ε • H)⁻¹).trace with hψdef
  have hψ : ContinuousAt ψ 0 :=
    (continuous_id.matrix_trace).continuousAt.comp
      (continuousAt_const.mul (continuousAt_inv_one_add_smul H))
  obtain ⟨R, hR, hψR⟩ := hψ.exists_norm_le_add_one
  refine integrableOn_Ioi_of_continuousOn_of_norm_le_inv_sq (C := ‖ψ 0‖ + 1) hR ?_
    fun y hy ↦ ?_
  · intro y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [show (1 : ℝ) ≤ y from hy])
    exact (((continuous_ofReal.continuousAt).inv₀ hy0).mul
      ((continuous_id.matrix_trace).continuousAt.comp (continuousAt_const.mul
        (continuousAt_inv_add_mul_I_smul_one H (hH y (by linarith [show (1 : ℝ) ≤ y from hy])))))
      ).continuousWithinAt
  · have hy0 : 0 < y := hR.trans hy
    set ε : ℂ := ((y : ℂ) * I)⁻¹ with hεdef
    have hεn : ‖ε‖ = y⁻¹ := by simp [hεdef, norm_inv, abs_of_pos hy0]
    have heq : (y : ℂ)⁻¹ * (H * (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace =
        (y : ℂ)⁻¹ * ε * ψ ε := by
      rw [inv_add_mul_I_smul_one_eq H hy0.ne', Matrix.mul_smul, trace_smul, smul_eq_mul,
        mul_assoc]
    have hb := hψR ε (by rw [hεn]; exact inv_strictAnti₀ hR hy)
    rw [heq, norm_mul, norm_mul, hεn, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    calc y⁻¹ * y⁻¹ * ‖ψ ε‖ = ‖ψ ε‖ * (y ^ 2)⁻¹ := by rw [sq, mul_inv]; ring
      _ ≤ (‖ψ 0‖ + 1) * (y ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hb (by positivity)

/-- **The determinant as a self-normalized resolvent integral** (FBM1
(determinant-integral-level-zero)): if `H + i y` is invertible for `y ≥ 0`, then
`exp (∫₁^∞ (dy / y) Tr [H (H + i y)⁻¹] - i ∫₀¹ Tr (H + i y)⁻¹ dy) = (-i)^N det H`. -/
theorem exp_integral_inv_mul_trace_mul_inv_sub
    (hH : ∀ y : ℝ, 0 ≤ y → (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0) :
    exp ((∫ y in Ioi (1 : ℝ), (y : ℂ)⁻¹ *
        (H * (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace) -
      I * ∫ y in (0 : ℝ)..1, ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace) =
      (-I) ^ Fintype.card n * H.det := by
  set g : ℝ → ℂ := fun y ↦ (y : ℂ)⁻¹ * (H * (H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace
  set f : ℝ → ℂ := fun y ↦ ((H + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace
  have hfc : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable f volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    have hy0 : 0 ≤ y := by
      rcases le_total a b with h | h
      · rw [uIcc_of_le h] at hy; exact ha.trans hy.1
      · rw [uIcc_of_ge h] at hy; exact hb.trans hy.1
    exact (continuousAt_trace_inv_add_mul_I_smul_one H (hH y hy0)).continuousWithinAt
  have hint := integrableOn_Ioi_inv_mul_trace_mul_inv H hH
  have h1 := (continuous_exp.tendsto _).comp
    (((intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).sub_const
      (I * ∫ y in (0 : ℝ)..1, f y)))
  have h2 := ((tendsto_det_add_mul_I_smul_one_div_pow H).inv₀ one_ne_zero).const_mul
    ((-I) ^ Fintype.card n * H.det)
  rw [inv_one, mul_one] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop 1] with Y hY
  have hY0 : 0 < Y := one_pos.trans hY
  have hd := hH Y hY0.le
  have hYI : (Y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hY0.ne') I_ne_zero
  have ea := exp_neg_I_mul_integral_trace_inv_mul_det H hY0.le fun y hy ↦ hH y hy.1
  rw [← eq_div_iff hd] at ea
  have hg : ∫ y in (1 : ℝ)..Y, g y =
      Fintype.card n * (Real.log Y : ℂ) - I * ∫ y in (1 : ℝ)..Y, f y := by
    have hcongr : ∫ y in (1 : ℝ)..Y, g y =
        ∫ y in (1 : ℝ)..Y, ((Fintype.card n : ℂ) * ((y : ℂ)⁻¹) - I * f y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hY.le] at hy
      have hy0 : 0 < y := one_pos.trans_le hy.1
      exact inv_mul_trace_mul_inv_add_mul_I_smul_one H hy0.ne' (hH y hy0.le)
    have hinv : IntervalIntegrable (fun y : ℝ ↦ ((y : ℂ))⁻¹) volume 1 Y := by
      refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
      rw [uIcc_of_le hY.le] at hy
      exact ((continuous_ofReal.continuousAt).inv₀
        (ofReal_ne_zero.2 (one_pos.trans_le hy.1).ne')).continuousWithinAt
    rw [hcongr, intervalIntegral.integral_sub (hinv.const_mul _)
      ((hfc 1 Y zero_le_one hY0.le).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    congr 2
    have := intervalIntegral.integral_ofReal (μ := volume) (a := 1) (b := Y)
      (f := fun y : ℝ ↦ y⁻¹)
    simp only [ofReal_inv] at this
    rw [this, integral_inv_of_pos one_pos hY0, div_one]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hfc 0 1 le_rfl zero_le_one)
    (hfc 1 Y zero_le_one hY0.le)
  simp only [Function.comp_apply, id]
  have hE : (Fintype.card n : ℂ) * (Real.log Y : ℂ) - I * (∫ y in (1 : ℝ)..Y, f y) -
      I * (∫ y in (0 : ℝ)..1, f y) = (Fintype.card n : ℂ) * (Real.log Y : ℂ) +
        -I * ∫ y in (0 : ℝ)..Y, f y := by rw [← hadd]; ring
  rw [hg, hE, exp_add, exp_nat_mul, ← ofReal_exp, Real.exp_log hY0, ea]
  have hkey : (-I) ^ Fintype.card n * ((Y : ℂ) * I) ^ Fintype.card n =
      (Y : ℂ) ^ Fintype.card n := by
    rw [← mul_pow]
    congr 1
    ring_nf
    rw [I_sq]
    ring
  field_simp
  rw [← hkey]
  ring

end Improper

/-! ### A spin involution -/

section Involution

variable {K K₀ S : Matrix n n ℂ}

/-- `K + c S = (K S + c) S` for an involution `S`. -/
theorem add_smul_eq_mul_of_mul_self (hS : S * S = 1) (c : ℂ) :
    K + c • S = (K * S + c • (1 : Matrix n n ℂ)) * S := by
  rw [Matrix.add_mul, Matrix.mul_assoc, hS, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]

/-- **The spin-weighted resolvent**: `S (K + c S)⁻¹ = (K S + c)⁻¹` for an involution `S`. -/
theorem mul_inv_add_smul_of_mul_self (hS : S * S = 1) (c : ℂ) :
    S * (K + c • S)⁻¹ = (K * S + c • (1 : Matrix n n ℂ))⁻¹ := by
  rw [add_smul_eq_mul_of_mul_self hS, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    inv_eq_left_inv hS, hS, Matrix.one_mul]

/-- `K (K + c S)⁻¹ = (K S) (K S + c)⁻¹` for an involution `S`. -/
theorem mul_inv_add_smul_eq_of_mul_self (hS : S * S = 1) (c : ℂ) :
    K * (K + c • S)⁻¹ = K * S * (K * S + c • (1 : Matrix n n ℂ))⁻¹ := by
  rw [Matrix.mul_assoc K S, ← mul_inv_add_smul_of_mul_self hS c, ← Matrix.mul_assoc S S, hS,
    Matrix.one_mul]

theorem det_add_smul_of_mul_self (hS : S * S = 1) (c : ℂ) :
    (K + c • S).det = (K * S + c • (1 : Matrix n n ℂ)).det * S.det := by
  rw [add_smul_eq_mul_of_mul_self hS, det_mul]

theorem det_ne_zero_of_mul_self (hS : S * S = 1) : S.det ≠ 0 := by
  intro h
  have := congrArg det hS
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this

/-- **FBM1 (determinant-integral-positive-level)**: for an involution `S` and `K + i y S`,
`K₀ + i y S` invertible for `y ≥ 0`, the integrand `Tr [S ((K + i y S)⁻¹ - (K₀ + i y S)⁻¹)]` is
integrable on `(0, ∞)` and
`exp (-i ∫₀^∞ Tr [S ((K + i y S)⁻¹ - (K₀ + i y S)⁻¹)] dy) = det K / det K₀`. -/
theorem exp_neg_I_mul_integral_trace_mul_inv_sub (hS : S * S = 1)
    (hK : ∀ y : ℝ, 0 ≤ y → (K + ((y : ℂ) * I) • S).det ≠ 0)
    (hK₀ : ∀ y : ℝ, 0 ≤ y → (K₀ + ((y : ℂ) * I) • S).det ≠ 0) :
    IntegrableOn (fun y : ℝ ↦ (S * ((K + ((y : ℂ) * I) • S)⁻¹ -
        (K₀ + ((y : ℂ) * I) • S)⁻¹)).trace) (Ioi 0) ∧
      exp (-I * ∫ y in Ioi (0 : ℝ), (S * ((K + ((y : ℂ) * I) • S)⁻¹ -
        (K₀ + ((y : ℂ) * I) • S)⁻¹)).trace) = K.det / K₀.det := by
  have hfun : (fun y : ℝ ↦ (S * ((K + ((y : ℂ) * I) • S)⁻¹ - (K₀ + ((y : ℂ) * I) • S)⁻¹)).trace) =
      fun y : ℝ ↦ ((K * S + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹ -
        (K₀ * S + ((y : ℂ) * I) • (1 : Matrix n n ℂ))⁻¹).trace := by
    funext y
    rw [Matrix.mul_sub, mul_inv_add_smul_of_mul_self hS, mul_inv_add_smul_of_mul_self hS]
  have hH : ∀ y : ℝ, 0 ≤ y → (K * S + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0 :=
    fun y hy h ↦ hK y hy (by rw [det_add_smul_of_mul_self hS, h, zero_mul])
  have hH₀ : ∀ y : ℝ, 0 ≤ y → (K₀ * S + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0 :=
    fun y hy h ↦ hK₀ y hy (by rw [det_add_smul_of_mul_self hS, h, zero_mul])
  rw [hfun]
  refine ⟨integrableOn_Ioi_trace_inv_sub _ _ hH hH₀, ?_⟩
  rw [exp_neg_I_mul_integral_trace_inv_sub _ _ hH hH₀, det_mul, det_mul]
  exact mul_div_mul_right _ _ (det_ne_zero_of_mul_self hS)

/-- **FBM1 (determinant-integral-level-zero)**: for an involution `S` and `K + i y S` invertible
for `y ≥ 0`, with `N` the size,
`exp (∫₁^∞ (dy / y) Tr [K (K + i y S)⁻¹] - i ∫₀¹ Tr [S (K + i y S)⁻¹] dy) = (-i)^N det K det S`,
the first integrand being integrable on `(1, ∞)`. -/
theorem exp_integral_inv_mul_trace_mul_inv_sub_of_mul_self (hS : S * S = 1)
    (hK : ∀ y : ℝ, 0 ≤ y → (K + ((y : ℂ) * I) • S).det ≠ 0) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ * (K * (K + ((y : ℂ) * I) • S)⁻¹).trace) (Ioi 1) ∧
      exp ((∫ y in Ioi (1 : ℝ), (y : ℂ)⁻¹ * (K * (K + ((y : ℂ) * I) • S)⁻¹).trace) -
        I * ∫ y in (0 : ℝ)..1, (S * (K + ((y : ℂ) * I) • S)⁻¹).trace) =
        (-I) ^ Fintype.card n * (K.det * S.det) := by
  have hH : ∀ y : ℝ, 0 ≤ y → (K * S + ((y : ℂ) * I) • (1 : Matrix n n ℂ)).det ≠ 0 :=
    fun y hy h ↦ hK y hy (by rw [det_add_smul_of_mul_self hS, h, zero_mul])
  simp only [mul_inv_add_smul_eq_of_mul_self hS, mul_inv_add_smul_of_mul_self hS]
  exact ⟨integrableOn_Ioi_inv_mul_trace_mul_inv _ hH, by
    rw [exp_integral_inv_mul_trace_mul_inv_sub _ hH, det_mul]⟩

end Involution

/-! ### Bounds for the integrands -/

/-! ### The reference determinant -/

/-- The determinant is invariant under unitary conjugation. -/
theorem det_conjStarAlgAut (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U X).det = X.det := by
  rw [Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul,
    Unitary.coe_star_mul_self, det_one, one_mul]

/-- **The determinant of `b + c P` for an orthogonal projection `P` of rank `r`**:
`det (b + c P) = b^(N - r) (b + c)^r` (FBM1's `exp (c_k^d n_k)` for `P = P_L`). -/
theorem IsHermitian.det_smul_one_add_smul_of_mul_self {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) (b c : ℂ) :
    (b • (1 : Matrix n n ℂ) + c • P).det =
      b ^ (Fintype.card n - P.rank) * (b + c) ^ P.rank := by
  set U := hP.eigenvectorUnitary
  have hD := hP.conjStarAlgAut_star_eigenvectorUnitary
  have hev : ∀ j, hP.eigenvalues j = 0 ∨ hP.eigenvalues j = 1 := by
    intro j
    have h := congrArg (Unitary.conjStarAlgAut ℂ _ (star U)) hPP
    rw [map_mul, hD, diagonal_mul_diagonal] at h
    have hj := congrFun (congrFun h j) j
    simp only [diagonal_apply_eq, Function.comp_apply] at hj
    have hj' : hP.eigenvalues j * hP.eigenvalues j = hP.eigenvalues j := by exact_mod_cast hj
    rcases mul_eq_zero.1 (show hP.eigenvalues j * (hP.eigenvalues j - 1) = 0 by linarith)
      with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hdet : (b • (1 : Matrix n n ℂ) + c • P).det = ∏ j, (b + c * hP.eigenvalues j) := by
    rw [← det_conjStarAlgAut (star U), map_add, map_smul, map_smul, map_one, hD,
      smul_one_eq_diagonal, ← diagonal_smul, diagonal_add, det_diagonal]
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rfl
  have hA := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j ↦ hP.eigenvalues j ≠ 0)
  rw [hdet, hP.rank_eq_card_non_zero_eigs, Fintype.card_subtype, Finset.card_univ.symm, ← hA,
    Nat.add_sub_cancel_left, ← Finset.prod_const, ← Finset.prod_const,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ hP.eigenvalues j ≠ 0),
    mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, not_not] at hj
    simp [hj.2]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter] at hj
    rcases hev j with h | h
    · exact absurd h hj.2
    · simp [h]

omit [DecidableEq n] in
/-- `‖Tr (A B)‖ ≤ (∑ᵢⱼ ‖Aᵢⱼ‖) β` when every entry of `B` has norm at most `β`. -/
theorem norm_trace_mul_le {m R : Type*} [Fintype m] [SeminormedRing R] (A : Matrix n m R)
    (B : Matrix m n R) {β : ℝ} (hB : ∀ i j, ‖B i j‖ ≤ β) :
    ‖(A * B).trace‖ ≤ (∑ i, ∑ j, ‖A i j‖) * β := by
  rw [trace, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB j i) (norm_nonneg _))

end Matrix

theorem integrableOn_Ioi_inv_sq_add_sq {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ ↦ (b ^ 2 + y ^ 2)⁻¹) (Ioi 0) := by
  have h : (fun y : ℝ ↦ (b ^ 2 + y ^ 2)⁻¹) = fun y ↦ (b ^ 2)⁻¹ * (1 + (b⁻¹ * y) ^ 2)⁻¹ := by
    funext y
    field_simp
  rw [h]
  exact ((integrable_inv_one_add_mul_sq (inv_ne_zero hb.ne')).const_mul _).integrableOn

/-- `∫₀^∞ (b² + y²)⁻¹ dy = π / (2 b)` for `b > 0`. -/
theorem integral_Ioi_inv_sq_add_sq {b : ℝ} (hb : 0 < b) :
    ∫ y in Ioi (0 : ℝ), (b ^ 2 + y ^ 2)⁻¹ = Real.pi / (2 * b) := by
  have h : (fun y : ℝ ↦ (b ^ 2 + y ^ 2)⁻¹) = fun y ↦ (b ^ 2)⁻¹ * (1 + (b⁻¹ * y) ^ 2)⁻¹ := by
    funext y
    field_simp
  rw [h, integral_const_mul,
    integral_comp_mul_left_Ioi (fun x ↦ (1 + x ^ 2)⁻¹) 0 (inv_pos.2 hb), mul_zero,
    integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul, inv_inv]
  field_simp

theorem integrableOn_Ioi_one_inv_mul_inv_one_add :
    IntegrableOn (fun y : ℝ ↦ y⁻¹ * (1 + y)⁻¹) (Ioi 1) := by
  refine integrableOn_Ioi_of_continuousOn_of_norm_le_inv_sq (C := 1) one_pos ?_
    fun y hy ↦ ?_
  · intro y hy
    have hy0 : 0 < y := one_pos.trans_le hy
    have h1 : (1 : ℝ) + y ≠ 0 := by linarith
    exact ((continuousAt_inv₀ hy0.ne').mul
      ((continuousAt_const.add continuousAt_id).inv₀ h1)).continuousWithinAt
  · have hy0 : 0 < y := one_pos.trans hy
    rw [Real.norm_of_nonneg (by positivity), one_mul, sq, ← mul_inv]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hy0.le)

/-- `∫₁^∞ dy / (y (1 + y)) = log 2`. -/
theorem integral_Ioi_one_inv_mul_inv_one_add :
    ∫ y in Ioi (1 : ℝ), y⁻¹ * (1 + y)⁻¹ = Real.log 2 := by
  have hderiv : ∀ y ∈ Ioi (1 : ℝ),
      HasDerivAt (fun t ↦ -Real.log (1 + t⁻¹)) (y⁻¹ * (1 + y)⁻¹) y := by
    intro y hy
    have hy0 : 0 < y := one_pos.trans hy
    have h1 : 0 < 1 + y⁻¹ := by positivity
    have h := (((hasDerivAt_inv hy0.ne').const_add 1).log h1.ne').neg
    convert h using 1
    field_simp
    ring
  have htend : Tendsto (fun t : ℝ ↦ -Real.log (1 + t⁻¹)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ 1 + t⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1
    have h := ((Real.continuousAt_log (one_ne_zero (α := ℝ))).tendsto.comp h0).neg
    simpa using h
  have h1 : ContinuousWithinAt (fun t : ℝ ↦ -Real.log (1 + t⁻¹)) (Ici 1) 1 :=
    ((Real.continuousAt_log (by norm_num)).comp
      (continuousAt_const.add (continuousAt_inv₀ one_ne_zero))).neg.continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto h1 hderiv integrableOn_Ioi_one_inv_mul_inv_one_add
    htend]
  norm_num

/-- `∫₀¹ dy / (1 + y) = log 2`. -/
theorem integral_zero_one_inv_one_add : ∫ y in (0 : ℝ)..1, (1 + y)⁻¹ = Real.log 2 := by
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x⁻¹) 1, add_zero,
    integral_inv_of_pos one_pos (by norm_num : (0 : ℝ) < 1 + 1)]
  norm_num
