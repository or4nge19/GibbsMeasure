/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Unitary
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The exponential gauge-fixing weight of a lattice renormalization transformation

For `n × n` matrices and `α > 0`, the **exponential gauge-fixing weight** is
`gaugeFixingWeight α g = exp (-(1 - Re tr g) / α)`, with `tr` the normalised trace, `tr 1 = 1`
(T. Bałaban, CMP 109 (1987), (0.2), (0.14)). It is continuous and positive
(`continuous_gaugeFixingWeight`, `gaugeFixingWeight_pos`), equal to `1` at `1`, at most `1` on
unitary matrices (`gaugeFixingWeight_le_one`), and for unitaries it is the Gaussian
`exp (-|g - 1|² / (2 α))` in the normalised Hilbert–Schmidt norm `|a|² = tr (a⋆ a)`
(`gaugeFixingWeight_eq_exp_normSq`, (0.14)).

**Normalisation** (0.15). For a finite measure `ν` positive on open sets (a Haar probability on
`U(n)` or `SU(n)`, compact groups by `Matrix.isCompact_unitaryGroup` and
`Matrix.isCompact_specialUnitaryGroup`) the weight restricted to `|g - 1| < ε₀` has positive
integral `z` (`gaugeFixingNormalizer`, positive by `gaugeFixingNormalizer_pos` on every submonoid
of `U(n)`, from `integral_indicator_norm_sub_one_lt_pos` for any continuous positive bounded
weight and any continuous map to an algebra taking the value `1`).

**Gauge fixing with the weight** (0.15)–(0.16). For `U(n)`-valued fields, the
renormalization transformations with the block averages (0.4) and (0.12) are unchanged when the
density is multiplied by the normalised product `∏_x f (𝐔(y, x)) / z` of the gauge-fixing
function `f = χ(|g - 1| < ε₀) exp (-(1 - Re tr g) / α)` of the averaged contour variables
(`eventually_torusBlockTransform_prod_gaugeFixing_mul`,
`eventually_torusBarycentricBlockTransform_prod_gaugeFixing_mul`). The Haar probability of the
compact group `U(n)` (`haarMeasure ⊤`) is such a measure.

The lattice gauge fields here take values in the unitaries of a C⋆-algebra and the gauge
transformations range over all of them; for `SU(n)`-valued fields the block transforms with gauge
group `SU(n)` are not formalised, so for `SU(n)` only the normalisation is stated.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **Positive normalisation of a gauge-fixing function** (CMP 109 (0.15)): for a finite measure
`ν` positive on open sets, a continuous map `φ` to a normed ring taking the value `1`, and a
continuous weight `0 < w ≤ C`, the weight restricted to `‖φ g - 1‖ < ε₀` has positive
integral. -/
theorem integral_indicator_norm_sub_one_lt_pos {G A : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [NormedRing A] (ν : Measure G)
    [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] {φ : G → A} (hφ : Continuous φ) {g₀ : G}
    (hg₀ : φ g₀ = 1) {w : G → ℝ} (hw : Continuous w) (hw₀ : ∀ g, 0 < w g) {C : ℝ}
    (hwC : ∀ g, w g ≤ C) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    0 < ∫ g, {g : G | ‖φ g - 1‖ < ε₀}.indicator w g ∂ν := by
  set O := {g : G | ‖φ g - 1‖ < ε₀}
  have hO : IsOpen O := isOpen_lt (hφ.sub continuous_const).norm continuous_const
  have hO₁ : g₀ ∈ O := by simp [O, hg₀, hε₀]
  have hint : Integrable (O.indicator w) ν :=
    (Integrable.of_bound hw.aestronglyMeasurable C
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (hw₀ g).le]; exact hwC g)).indicator hO.measurableSet
  rw [integral_pos_iff_support_of_nonneg (fun g ↦ Set.indicator_nonneg (fun g _ ↦ (hw₀ g).le) g)
    hint]
  have hsupp : Function.support (O.indicator w) = O := by
    rw [Set.support_indicator, Function.support_eq_univ fun g ↦ (hw₀ g).ne', Set.inter_univ]
  rw [hsupp]
  exact hO.measure_pos ν ⟨g₀, hO₁⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The exponential gauge-fixing weight** (CMP 109 (0.14)): `exp (-(1 - Re tr g) / α)`, with
`tr` the normalised trace, `tr 1 = 1`. -/
noncomputable def gaugeFixingWeight (α : ℝ) (g : Matrix n n ℂ) : ℝ :=
  Real.exp (-(1 - ((Fintype.card n : ℂ)⁻¹ * g.trace).re) / α)

omit [DecidableEq n] in
theorem gaugeFixingWeight_pos (α : ℝ) (g : Matrix n n ℂ) : 0 < gaugeFixingWeight α g :=
  Real.exp_pos _

omit [DecidableEq n] in
theorem continuous_gaugeFixingWeight (α : ℝ) :
    Continuous (gaugeFixingWeight (n := n) α) := by
  unfold gaugeFixingWeight
  fun_prop

theorem gaugeFixingWeight_one [Nonempty n] (α : ℝ) :
    gaugeFixingWeight α (1 : Matrix n n ℂ) = 1 := by
  simp [gaugeFixingWeight, Matrix.trace_one]

theorem re_normalizedTrace_le_one (g : Matrix.unitaryGroup n ℂ) :
    ((Fintype.card n : ℂ)⁻¹ * (g : Matrix n n ℂ).trace).re ≤ 1 := by
  have h := Matrix.UnitaryGroup.abs_re_trace_le_card g
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rcases (Fintype.card n).eq_zero_or_pos with h0 | h0
  · simp [h0]
  · have h0' : (0 : ℝ) < Fintype.card n := by exact_mod_cast h0
    rw [inv_mul_le_iff₀ h0', mul_one]
    exact (le_abs_self _).trans (by simpa using h)

/-- The weight is at most `1` on unitary matrices. -/
theorem gaugeFixingWeight_le_one {α : ℝ} (hα : 0 < α) (g : Matrix.unitaryGroup n ℂ) :
    gaugeFixingWeight α (g : Matrix n n ℂ) ≤ 1 := by
  rw [gaugeFixingWeight, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [re_normalizedTrace_le_one g]) hα.le

/-- **(0.14)**: on unitary matrices the weight is the Gaussian `exp (-|g - 1|² / (2 α))` in the
normalised Hilbert–Schmidt norm, `|g - 1|² = tr ((g - 1)⋆ (g - 1)) = 2 (1 - Re tr g)`. -/
theorem gaugeFixingWeight_eq_exp_normSq [Nonempty n] (α : ℝ) (g : Matrix.unitaryGroup n ℂ) :
    gaugeFixingWeight α (g : Matrix n n ℂ) = Real.exp (-((Fintype.card n : ℂ)⁻¹ *
      (((g : Matrix n n ℂ) - 1)ᴴ * ((g : Matrix n n ℂ) - 1)).trace).re / (2 * α)) := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hg : (g : Matrix n n ℂ)ᴴ * g = 1 := Matrix.UnitaryGroup.star_mul_self g
  have htr : (((g : Matrix n n ℂ) - 1)ᴴ * ((g : Matrix n n ℂ) - 1)).trace =
      2 * Fintype.card n - star (g : Matrix n n ℂ).trace - (g : Matrix n n ℂ).trace := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, mul_sub, hg,
      mul_one, one_mul, mul_one, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_one, Matrix.trace_conjTranspose]
    ring
  rw [gaugeFixingWeight, htr]
  congr 1
  have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hre (z : ℂ) : ((Fintype.card n : ℂ)⁻¹ * z).re = (Fintype.card n : ℝ)⁻¹ * z.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hsum : (2 * (Fintype.card n : ℂ) - star (g : Matrix n n ℂ).trace -
      (g : Matrix n n ℂ).trace).re = 2 * Fintype.card n - 2 * ((g : Matrix n n ℂ).trace).re := by
    simp only [Complex.sub_re, Complex.star_def, Complex.conj_re]
    rw [show (2 * (Fintype.card n : ℂ)).re = 2 * Fintype.card n by simp]
    ring
  rw [hre, hre, hsum]
  field_simp

/-! ### Normalisation and gauge fixing -/

section Gauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The gauge-fixing function** `χ(|g - 1| < ε₀) exp (-(1 - Re tr g) / α)` of CMP 109 (0.15),
on matrices; on `U(n)` and `SU(n)` it is composed with the inclusion. -/
noncomputable def gaugeFixing (α ε₀ : ℝ) (g : Matrix n n ℂ) : ℝ :=
  {g : Matrix n n ℂ | ‖g - 1‖ < ε₀}.indicator (gaugeFixingWeight α) g

theorem measurable_gaugeFixing (α ε₀ : ℝ) : Measurable (gaugeFixing (n := n) α ε₀) :=
  (continuous_gaugeFixingWeight α).measurable.indicator
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet

theorem gaugeFixing_nonneg (α ε₀ : ℝ) (g : Matrix n n ℂ) : 0 ≤ gaugeFixing α ε₀ g :=
  Set.indicator_nonneg (fun _ _ ↦ (gaugeFixingWeight_pos α _).le) g

theorem gaugeFixing_comp_eq_indicator {G : Type*} (φ : G → Matrix n n ℂ) (α ε₀ : ℝ) :
    (fun g ↦ gaugeFixing α ε₀ (φ g)) =
      {g : G | ‖φ g - 1‖ < ε₀}.indicator fun g ↦ gaugeFixingWeight α (φ g) := by
  ext g
  by_cases h : ‖φ g - 1‖ < ε₀ <;> simp [gaugeFixing, Set.indicator, h]

variable (α ε₀ : ℝ) in
/-- **The normalisation `z` of the gauge-fixing function** (CMP 109 (0.15)):
`z = ∫ χ(|g - 1| < ε₀) exp (-(1 - Re tr g) / α) dν(g)` for a measure `ν` on a submonoid `S` of
the matrices (the Haar probability of `U(n)` or `SU(n)`). The one-link normalisation `z_j` of
rs20 (R8.22) is `gaugeFixingNormalizer ν (g_j ^ 2) ε₀`. -/
noncomputable def gaugeFixingNormalizer {S : Submonoid (Matrix n n ℂ)} (ν : Measure S) : ℝ :=
  ∫ g, gaugeFixing α ε₀ (g : Matrix n n ℂ) ∂ν

/-- **The normalisation `z` of the gauge-fixing function is positive** (CMP 109 (0.15)) for a
finite measure positive on open sets on a submonoid of `U(n)`, such as the Haar probability of
`U(n)` or `SU(n)`. -/
theorem gaugeFixingNormalizer_pos {S : Submonoid (Matrix n n ℂ)}
    (hS : S ≤ Matrix.unitaryGroup n ℂ) (ν : Measure S) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    {α ε₀ : ℝ} (hα : 0 < α) (hε₀ : 0 < ε₀) : 0 < gaugeFixingNormalizer α ε₀ ν := by
  rw [gaugeFixingNormalizer, gaugeFixing_comp_eq_indicator]
  exact integral_indicator_norm_sub_one_lt_pos ν (continuous_subtype_val (p := (· ∈ S)))
    (g₀ := 1) (OneMemClass.coe_one _)
    ((continuous_gaugeFixingWeight α).comp (continuous_subtype_val (p := (· ∈ S))))
    (fun _ ↦ gaugeFixingWeight_pos α _)
    (fun g ↦ gaugeFixingWeight_le_one hα ⟨(g : Matrix n n ℂ), hS g.2⟩) hε₀

/-- **The normalisation `z` of the gauge-fixing function is positive** (CMP 109 (0.15)) for a
finite measure on `U(n)` positive on open sets, such as its Haar probability. -/
theorem integral_gaugeFixing_pos (ν : Measure (Matrix.unitaryGroup n ℂ)) [IsFiniteMeasure ν]
    [ν.IsOpenPosMeasure] {α ε₀ : ℝ} (hα : 0 < α) (hε₀ : 0 < ε₀) :
    0 < ∫ g, gaugeFixing α ε₀ (g : Matrix n n ℂ) ∂ν :=
  gaugeFixingNormalizer_pos le_rfl ν hα hε₀

/-- **The normalisation on `SU(n)`** (CMP 109 (0.15)) for a finite measure on `SU(n)` positive
on open sets, such as its Haar probability. -/
theorem integral_gaugeFixing_specialUnitary_pos (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
    [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] {α ε₀ : ℝ} (hα : 0 < α) (hε₀ : 0 < ε₀) :
    0 < ∫ g, gaugeFixing α ε₀ (g : Matrix n n ℂ) ∂ν :=
  gaugeFixingNormalizer_pos Matrix.specialUnitaryGroup_le_unitaryGroup ν hα hε₀

variable (ν : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
  [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

/-- **Gauge fixing with the exponential weight and the averaged contour variables in the
renormalization transformation (0.4)** (CMP 109 (0.15)–(0.16)), for `U(n)`-valued fields. -/
theorem eventually_torusBlockTransform_prod_gaugeFixing_mul {α ε₀ : ℝ} (hα : 0 < α)
    (hε₀ : 0 < ε₀) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.unitaryGroup n ℂ) → ℝ≥0∞},
      Measurable ρ →
      (∀ u : (ι → ZMod (L * N)) → Matrix.unitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
          ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ρ U) →
      torusBlockTransform (A := Matrix n n ℂ) ν L N (fun U ↦ ENNReal.ofReal
          (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ,
            gaugeFixing α ε₀ ((contourBarycenter (A := Matrix n n ℂ) r ε
              (Pi.single · (1 : ZMod (L * N))) U
              (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) :
                Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) /
                ∫ g, gaugeFixing α ε₀ (g : Matrix n n ℂ) ∂ν) * ρ U) =
        torusBlockTransform (A := Matrix n n ℂ) ν L N ρ := by
  filter_upwards [eventually_torusBlockTransform_prod_contourBarycenter_mul (ι := ι)
    (L := L) (N := N) ν] with r hr
  filter_upwards [hr] with ε h ρ hρ hρu
  exact h ((measurable_gaugeFixing α ε₀).comp measurable_subtype_coe)
    (fun g ↦ gaugeFixing_nonneg α ε₀ _) (integral_gaugeFixing_pos ν hα hε₀).ne' hρ hρu

/-- **Gauge fixing with the exponential weight and the averaged contour variables in the
renormalization transformation (0.12)** (CMP 109 (0.12), (0.15)–(0.16)), for `U(n)`-valued
fields. -/
theorem eventually_torusBarycentricBlockTransform_prod_gaugeFixing_mul {α ε₀ : ℝ} (hα : 0 < α)
    (hε₀ : 0 < ε₀) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.unitaryGroup n ℂ) → ℝ≥0∞},
      Measurable ρ →
      (∀ u : (ι → ZMod (L * N)) → Matrix.unitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
          ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ρ U) →
      torusBarycentricBlockTransform (A := Matrix n n ℂ) r ε ν L N (fun U ↦ ENNReal.ofReal
          (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ,
            gaugeFixing α ε₀ ((contourBarycenter (A := Matrix n n ℂ) r ε
              (Pi.single · (1 : ZMod (L * N))) U
              (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) :
                Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) /
                ∫ g, gaugeFixing α ε₀ (g : Matrix n n ℂ) ∂ν) * ρ U) =
        torusBarycentricBlockTransform (A := Matrix n n ℂ) r ε ν L N ρ := by
  filter_upwards [eventually_torusBarycentricBlockTransform_prod_contourBarycenter_mul (ι := ι)
    (L := L) (N := N) ν] with r hr
  filter_upwards [hr] with ε h ρ hρ hρu
  exact h ((measurable_gaugeFixing α ε₀).comp measurable_subtype_coe)
    (fun g ↦ gaugeFixing_nonneg α ε₀ _) (integral_gaugeFixing_pos ν hα hε₀).ne' hρ hρu

end Gauge

/-! ### The Haar probability of `U(n)` -/

/-- **The Haar probability of the compact group `U(n)`** is a probability, invariant on both
sides and positive on open sets: a prior for which the gauge-fixing statements hold. -/
theorem haarMeasure_top_unitaryGroup :
    IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
      (Matrix.unitaryGroup n ℂ))) ∧
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
        (Matrix.unitaryGroup n ℂ))).IsMulRightInvariant := by
  refine ⟨⟨?_⟩, inferInstance⟩
  have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.unitaryGroup n ℂ)))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h

end LatticeGauge
