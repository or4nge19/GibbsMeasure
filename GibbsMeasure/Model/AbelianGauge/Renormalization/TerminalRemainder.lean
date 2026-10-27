/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianExponential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Normalized terminal remainders

The terminal density identity of [TP1, Proposition 5.1] (`TPM1.tex`, lines 1699--1839) is a
normalization around its nonzero Gaussian prefactor.  This file gives that normalization for an
arbitrary normed field: `terminalRemainder Y a = Y / a - 1`, so
`Y = a * (1 + terminalRemainder Y a)`.  A relative error estimate for `Y - a` becomes the same
bound on the normalized remainder.

After the substitution `Ψ ↦ C Ψ` the Gaussian of covariance `C` becomes the unit-covariance
partial integral `WeightedEven.gaussianIntegralExp` of `exp V` (`terminalIntegral`); it is
continuous in `V` and its normalized remainder is at most `2 ‖V‖` on the unit ball. The terminal
function `Y_*` itself, with the actual coarse operator and its Gaussian completion, is
`AffineSignedPerm.terminalDensity` (`TerminalDensity.lean`). Finally, `terminalSmallFieldMass`
integrates a bounded real remainder against the small-field cutoff and gives the two-sided
bounds used after the terminal Grassmann integration.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra

namespace AbelianGauge

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The terminal remainder after dividing by the nonzero reference prefactor. -/
def terminalRemainder (Y a : 𝕜) : 𝕜 :=
  Y / a - 1

/-- The exact terminal density identity `Y = a (1 + r)`. -/
theorem eq_mul_one_add_terminalRemainder (Y : 𝕜) {a : 𝕜} (ha : a ≠ 0) :
    Y = a * (1 + terminalRemainder Y a) := by
  rw [terminalRemainder]
  field_simp
  ring

/-- A relative estimate `‖Y-a‖ ≤ ε‖a‖` yields `‖r‖ ≤ ε`. -/
theorem norm_terminalRemainder_le (Y : 𝕜) {a : 𝕜} (ha : a ≠ 0) {ε : ℝ}
    (h : ‖Y - a‖ ≤ ε * ‖a‖) : ‖terminalRemainder Y a‖ ≤ ε := by
  rw [terminalRemainder, div_sub_one ha, norm_div, div_le_iff₀ (norm_pos_iff.2 ha)]
  exact h

end AbelianGauge

namespace AbelianGauge

variable {κ N J : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)]
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]

/-- A scalar prefactor times the unit-covariance Gaussian partial integral of `exp V` (the form of
the terminal integral after the covariance substitution; `Y_*` itself is
`AffineSignedPerm.terminalDensity`). -/
def terminalIntegral (prefactor : ℂ)
    (V : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) : WeightedEven b₂ w :=
  prefactor • WeightedEven.gaussianIntegralExp b₂ w wW ν V

/-- The normalized terminal Grassmann remainder after the free/vacuum prefactor is removed. -/
def terminalGrassmannRemainder
    (V : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) : WeightedEven b₂ w :=
  WeightedEven.gaussianIntegralExp b₂ w wW ν V - 1

omit [Fact (∀ j, 0 < w j)] in
/-- Exact terminal density factorization `Y_* = prefactor • (1 + r_*)`. -/
theorem terminalIntegral_eq_smul_one_add (prefactor : ℂ)
    (V : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :
    terminalIntegral b₂ w wW ν prefactor V =
      prefactor • (1 + terminalGrassmannRemainder b₂ w wW ν V) := by
  simp [terminalIntegral, terminalGrassmannRemainder]

/-- The interaction estimate implies the terminal remainder bound in the actual weighted
Grassmann algebra. -/
theorem norm_terminalGrassmannRemainder_le (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2)
    {V : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))} {ε : ℝ}
    (hV : ‖V‖ ≤ 1) (hε : 2 * ‖V‖ ≤ ε) :
    ‖terminalGrassmannRemainder b₂ w wW ν V‖ ≤ ε := by
  exact (WeightedEven.norm_gaussianIntegralExp_sub_one_le_two_mul
    b₂ w wW ν hwW hν hV).trans hε

/-- The terminal Grassmann integral is continuous in the interaction. -/
theorem continuous_terminalIntegral (prefactor : ℂ) :
    Continuous (terminalIntegral b₂ w wW ν prefactor) := by
  exact (WeightedEven.continuous_gaussianIntegralExp b₂ w wW ν).const_smul prefactor

/-- The terminal integral is continuous along continuous prefactors and interactions. -/
theorem continuous_terminalIntegral_comp {Θ : Type*} [TopologicalSpace Θ]
    {prefactor : Θ → ℂ}
    {V : Θ → WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))}
    (hprefactor : Continuous prefactor) (hV : Continuous V) :
    Continuous (fun θ ↦ terminalIntegral b₂ w wW ν (prefactor θ) (V θ)) := by
  exact hprefactor.smul
    ((WeightedEven.continuous_gaussianIntegralExp b₂ w wW ν).comp hV)

end AbelianGauge

open MeasureTheory

namespace AbelianGauge

variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- The normalized small-field mass after the pointwise terminal Gaussian integral has been
written as `1 + r`. -/
noncomputable def terminalSmallFieldMass (μ : Measure Ω) (χ r : Ω → ℝ) : ℝ :=
  ∫ x, χ x * (1 + r x) ∂μ

/-- Splitting the normalized small-field mass into its cutoff mass and its remainder. -/
theorem terminalSmallFieldMass_sub_integral (μ : Measure Ω) (χ r : Ω → ℝ)
    (hχ : Integrable χ μ) (hr : Integrable (fun x ↦ χ x * r x) μ) :
    terminalSmallFieldMass μ χ r - ∫ x, χ x ∂μ = ∫ x, χ x * r x ∂μ := by
  rw [terminalSmallFieldMass]
  simp_rw [mul_add, mul_one]
  rw [integral_add hχ hr]
  ring

/-- A uniform remainder bound gives the corresponding relative error in small-field mass. -/
theorem abs_terminalSmallFieldMass_sub_integral_le (μ : Measure Ω) (χ r : Ω → ℝ)
    (hχ0 : ∀ᵐ x ∂μ, 0 ≤ χ x) (hχ : Integrable χ μ)
    (hr : Integrable (fun x ↦ χ x * r x) μ) {ε : ℝ}
    (hε : ∀ᵐ x ∂μ, |r x| ≤ ε) :
    |terminalSmallFieldMass μ χ r - ∫ x, χ x ∂μ| ≤ ε * ∫ x, χ x ∂μ := by
  rw [terminalSmallFieldMass_sub_integral μ χ r hχ hr]
  calc
    |∫ x, χ x * r x ∂μ| ≤ ∫ x, |χ x * r x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ε * χ x ∂μ := by
      refine integral_mono_ae (hr.norm) (hχ.const_mul ε) ?_
      filter_upwards [hχ0, hε] with x hx hxr
      rw [abs_mul, abs_of_nonneg hx]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hxr hx
    _ = ε * ∫ x, χ x ∂μ := by rw [integral_const_mul]

/-- **Two-sided small-field mass bounds** from [TP1, Proposition 5.2]
(`TPM1.tex`, lines 1857--1887).  If the cutoff has mass between `1 - ε₄` and one and the
pointwise normalized remainder is bounded by `ε ≤ 1`, its mass lies between
`(1 - ε)(1 - ε₄)` and `1 + ε`. -/
theorem terminalSmallFieldMass_bounds (μ : Measure Ω) (χ r : Ω → ℝ)
    (hχ0 : ∀ᵐ x ∂μ, 0 ≤ χ x) (hχ : Integrable χ μ)
    (hr : Integrable (fun x ↦ χ x * r x) μ) {ε ε₄ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε : ∀ᵐ x ∂μ, |r x| ≤ ε)
    (hlower : 1 - ε₄ ≤ ∫ x, χ x ∂μ) (hupper : ∫ x, χ x ∂μ ≤ 1) :
    (1 - ε) * (1 - ε₄) ≤ terminalSmallFieldMass μ χ r ∧
      terminalSmallFieldMass μ χ r ≤ 1 + ε := by
  have hm0 : 0 ≤ ∫ x, χ x ∂μ := integral_nonneg_of_ae hχ0
  have h := abs_terminalSmallFieldMass_sub_integral_le μ χ r hχ0 hχ hr hε
  rw [abs_le] at h
  constructor
  · calc
      (1 - ε) * (1 - ε₄) ≤ (1 - ε) * ∫ x, χ x ∂μ :=
        mul_le_mul_of_nonneg_left hlower (sub_nonneg.2 hε1)
      _ ≤ terminalSmallFieldMass μ χ r := by linarith
  · calc
      terminalSmallFieldMass μ χ r ≤ (1 + ε) * ∫ x, χ x ∂μ := by linarith
      _ ≤ (1 + ε) * 1 := mul_le_mul_of_nonneg_left hupper (by linarith)
      _ = 1 + ε := mul_one _

variable [TopologicalSpace Θ] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

/-- The normalized small-field mass is continuous when the cutoff and the parameterized
remainder are jointly continuous on a compact field space. -/
theorem continuous_terminalSmallFieldMass [FirstCountableTopology Θ]
    [LocallyCompactSpace Θ] [CompactSpace Ω] [SecondCountableTopologyEither Ω ℝ]
    {μ : Measure Ω} [IsLocallyFiniteMeasure μ] {χ : Ω → ℝ} {r : Θ → Ω → ℝ}
    (hχ : Continuous χ) (hr : Continuous r.uncurry) :
    Continuous (fun θ ↦ terminalSmallFieldMass μ χ (r θ)) := by
  have hcont : Continuous (fun p : Θ × Ω ↦ χ p.2 * (1 + r p.1 p.2)) := by
    fun_prop
  have h := continuous_parametric_integral_of_continuous (X := Θ) (Y := Ω) (E := ℝ)
    (μ := μ) (f := fun θ x ↦ χ x * (1 + r θ x)) hcont
    (isCompact_univ : IsCompact (Set.univ : Set Ω))
  simpa [terminalSmallFieldMass] using h

end AbelianGauge

namespace AbelianGauge

/-- If the normalized terminal integral is the exponential of an interaction `V`, the terminal
remainder is exactly `exp V - 1`. -/
theorem terminalRemainder_mul_exp (a V : ℂ) (ha : a ≠ 0) :
    terminalRemainder (a * Complex.exp V) a = Complex.exp V - 1 := by
  rw [terminalRemainder, mul_div_cancel_left₀ _ ha]

/-- The analytic exponential construction gives the remainder estimate used in
[TP1, Proposition 5.1] (`TPM1.tex`, lines 1824--1831): if `‖V‖ ≤ 1` and
`2 ‖V‖ ≤ ε`, then the normalized remainder has norm at most `ε`. -/
theorem norm_terminalRemainder_mul_exp_le (a V : ℂ) (ha : a ≠ 0) {ε : ℝ}
    (hV : ‖V‖ ≤ 1) (hε : 2 * ‖V‖ ≤ ε) :
    ‖terminalRemainder (a * Complex.exp V) a‖ ≤ ε := by
  rw [terminalRemainder_mul_exp a V ha]
  exact (Complex.norm_exp_sub_one_le hV).trans hε

end AbelianGauge
