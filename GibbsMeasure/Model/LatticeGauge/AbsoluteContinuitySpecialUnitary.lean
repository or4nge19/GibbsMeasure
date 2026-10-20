/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity
public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary

/-!
# Absolute continuity of the renormalization transformation of special unitary fields

For fields with values in `SU(n)` with plaquette holonomies within `ε` of `1`, every loop of the
double-contour average (0.4) of T. Bałaban, CMP 109 (1987), is special unitary and within
`((d + 1) L)² ε` of `1` (`norm_loopTransport_sub_one_le`), so for small `ε` its argument is
traceless (`Matrix.exists_trace_argSelfAdjoint_eq_zero`) and so is the generator
(`eventually_trace_torusSpecialUnitaryBlockGenerator_eq_zero`). Hence **on small fields the coarse
field is the double-contour average, and it is special unitary**
(`eventually_toUnitary_torusSpecialUnitaryBlockAverageMap`).

With the exponential chart of `SU(n)` on the traceless self-adjoint matrices
(`GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary`), the theorem for fields in a
subgroup of the unitary group (`eventually_blockTransform_absolutelyContinuous_of_isEmbedding`)
applies: for blocks of side `L ≥ 2` in dimension at least `2`, a bi-invariant probability `ν` on
`SU(n)` positive on open sets (its Haar probability), and all small `ε`, the transformation
`torusSpecialUnitaryBlockTransform ν L N ρ` of every density vanishing off the small fields is
absolutely continuous with respect to `ν^{coarse}`
(`eventually_torusSpecialUnitaryBlockTransform_absolutelyContinuous`), with density
`exp A_{k+1}` (`eventually_torusSpecialUnitaryBlockTransform_eq_withDensity`).
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **On small fields the generator of a special unitary field is traceless**: its loops are
special unitary within `((d + 1) L)² ε` of `1`, so their arguments are traceless. -/
theorem eventually_trace_torusSpecialUnitaryBlockGenerator_eq_zero {L N : ℕ} [NeZero L]
    [NeZero N] :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
      toUnitaryField U ∈ smallPlaquetteSet (A := Matrix n n ℂ) (Pi.single · (1 : ZMod (L * N))) ε →
        ∀ c, ((torusSpecialUnitaryBlockGenerator L N U c : selfAdjoint (Matrix n n ℂ)) :
          Matrix n n ℂ).trace = 0 := by
  obtain ⟨r₀, hr₀, h⟩ := Matrix.exists_trace_argSelfAdjoint_eq_zero (n := n)
  have hC : 0 < (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr₀ hC)] with ε hε U hU c
  obtain ⟨hε0, hεlt⟩ := hε
  have hb : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε < r₀ := by
    rw [lt_div_iff₀ hC] at hεlt
    nlinarith
  rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator_eq_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [Matrix.trace_smul, h _ ?_ ?_, smul_zero]
  · rw [pathHolonomy_toUnitaryField]
    exact (pathHolonomy _ U _ _).2
  · exact (norm_loopTransport_sub_one_le hε0.le hU c.site c.dir ht).trans_lt hb

/-- **On small fields the special unitary coarse field is the double-contour average (0.4)**: the
double-contour average of a special unitary field with small plaquettes is special unitary. -/
theorem eventually_toUnitary_torusSpecialUnitaryBlockAverageMap {L N : ℕ} [NeZero L] [NeZero N] :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
      toUnitaryField U ∈ smallPlaquetteSet (A := Matrix n n ℂ) (Pi.single · (1 : ZMod (L * N))) ε →
        ∀ c, Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L N U c) =
          torusBlockAverageMap (A := Matrix n n ℂ) L N (toUnitaryField U) c := by
  filter_upwards [eventually_trace_torusSpecialUnitaryBlockGenerator_eq_zero (ι := ι) (n := n)
    (L := L) (N := N)] with ε h U hU c
  exact toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero U c (h U hU c)

variable [Nontrivial ι]

/-- **The renormalization transformation of special unitary fields is absolutely continuous on
small fields** (T. Bałaban, CMP 109 (1987), (0.4), (0.13), (1.2), `G = SU(n)`): for blocks of
side `L ≥ 2`, in dimension at least `2`, for a bi-invariant probability `ν` on `SU(n)` positive
on open sets (its Haar probability), and for all small `ε`, the renormalization transformation of
every density `ρ` vanishing off the fields with plaquette holonomies within `ε` of `1` is
absolutely continuous with respect to the product `ν^{coarse}`. -/
theorem eventually_torusSpecialUnitaryBlockTransform_absolutelyContinuous {L N : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    [ν.IsOpenPosMeasure] :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞,
        (∀ U, toUnitaryField U ∉
          smallPlaquetteSet (A := Matrix n n ℂ) (Pi.single · (1 : ZMod (L * N))) ε → ρ U = 0) →
          torusSpecialUnitaryBlockTransform ν L N ρ ≪ Measure.pi fun _ ↦ ν := by
  obtain ⟨r₀, hr₀, harg⟩ :=
    Matrix.specialUnitaryGroup.exists_tracelessToSelfAdjoint_tracelessPart_argSelfAdjoint (n := n)
  filter_upwards [eventually_blockTransform_absolutelyContinuous_of_isEmbedding (ι := ι) (L := L)
    (N := N) (A := Matrix n n ℂ) (G := Matrix.specialUnitaryGroup n ℂ)
    Matrix.specialUnitaryGroup.toUnitary (Matrix.tracelessToSelfAdjoint n)
    (Matrix.tracelessPart n) hL Matrix.specialUnitaryGroup.isEmbedding_toUnitary
    Matrix.tracelessPart_tracelessToSelfAdjoint
    Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary ⟨r₀, hr₀, harg⟩ ν
    (aemeasurable_torusSpecialUnitaryBlockAverageMap _)
    eventually_toUnitary_torusSpecialUnitaryBlockAverageMap] with ε h ρ hρ
  exact h ρ hρ

/-- **The effective action of special unitary fields on small fields** (CMP 109 (0.13), (0.17),
`G = SU(n)`): for all small `ε` and every measurable density `ρ` of finite integral on the domain
vanishing off the fields with plaquette holonomies within `ε` of `1`, the renormalization
transformation has the density `exp A_{k+1}` with respect to `ν^{coarse}`,
`A_{k+1} = log (d(Tρ)/dν^{coarse})`. -/
theorem eventually_torusSpecialUnitaryBlockTransform_eq_withDensity {L N : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    [ν.IsOpenPosMeasure] :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞,
        Measurable ρ →
        ∫⁻ U in torusSpecialUnitaryBlockAverageDomain L N, ρ U ∂(Measure.pi fun _ ↦ ν) ≠ ∞ →
        (∀ U, toUnitaryField U ∉
          smallPlaquetteSet (A := Matrix n n ℂ) (Pi.single · (1 : ZMod (L * N))) ε → ρ U = 0) →
          torusSpecialUnitaryBlockTransform ν L N ρ = (Measure.pi fun _ ↦ ν).withDensity fun V ↦
            EReal.exp (blockTransformAction ν ν (torusSpecialUnitaryBlockAverageDomain L N)
              (torusSpecialUnitaryBlockAverageMap L N) ρ V) := by
  filter_upwards [eventually_torusSpecialUnitaryBlockTransform_absolutelyContinuous (ι := ι)
    (N := N) hL ν] with ε hε ρ hρm hfin hρ
  have := isFiniteMeasure_blockTransform (ν := ν)
    (aemeasurable_torusSpecialUnitaryBlockAverageMap _) hρm hfin
  exact blockTransform_eq_withDensity_density ν ν (hε ρ hρ)

end LatticeGauge
