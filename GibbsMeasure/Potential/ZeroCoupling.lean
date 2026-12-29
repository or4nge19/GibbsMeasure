/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Potential.Summable
public import GibbsMeasure.Specification.KolmogorovZeroOne

/-!
# Gibbs measures at zero coupling

At `β = 0` the Boltzmann factor of every absolutely summable potential is `1`, so its Gibbsian
specification is the independent specification of the prior
(`Potential.gibbsSpecificationOfAbsolutelySummable_zero`), whose unique Gibbs measure is the
product of the prior (Georgii Example (7.14), `GibbsMeasure.G_isssd_eq_singleton`): a probability
measure is a Gibbs measure at `β = 0` iff it is `ν^S` (`Potential.mem_GP_zero_iff`).

This is the first sentence of the `β = 0` case of YM4/LP Theorem `lp:thm-all-mirrors`
(`YM4/LP/YM4_LP.tex` L1130–1132, upstream `58f1e2e`): "the DLR equation on each finite bond set
forces its marginal to be product Haar. Hence the state is the unique product-Haar law."
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure
open scoped ENNReal

namespace Potential

variable {S E : Type*} [Countable S] [MeasurableSpace E] {Φ : Potential S E} [IsPotential Φ]
  [IsAbsolutelySummable Φ] (ν : Measure E) [IsProbabilityMeasure ν]

/-- **At `β = 0` the Gibbsian specification is the independent specification** of the prior. -/
theorem gibbsSpecificationOfAbsolutelySummable_zero :
    gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν 0 = Specification.isssd ν := by
  have hb : ∀ Λ : Finset S, Φ.boltzmannFactor 0 Λ = 1 := fun Λ ↦ by
    funext x
    simp [boltzmannFactor]
  have h : Specification.premodifierNorm (S := S) (E := E) ν (Φ.boltzmannFactor 0) = 1 := by
    funext Λ η
    simp only [Specification.premodifierNorm, Specification.relNorm, Specification.relZ, hb,
      Pi.one_apply, lintegral_const, measure_univ, mul_one, div_one]
  unfold gibbsSpecificationOfAbsolutelySummable
  conv_rhs => rw [← Specification.modification_one (Specification.isssd (S := S) ν)]
  congr 1

/-- **The Gibbs measures at `β = 0`** (YM4/LP L1130–1132): a probability measure is a Gibbs
measure of `Φ` at `β = 0` iff it is the product `ν^S` of the prior. -/
theorem mem_GP_zero_iff (μ : ProbabilityMeasure (S → E)) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν 0) ↔
      (μ : Measure (S → E)) = Measure.infinitePi fun _ : S ↦ ν := by
  rw [gibbsSpecificationOfAbsolutelySummable_zero]
  exact Specification.isGibbsMeasure_isssd_iff ν (μ : Measure (S → E))

/-- **Witness**: the product of the prior is a Gibbs measure at `β = 0`. -/
theorem infinitePi_mem_GP_zero :
    (⟨Measure.infinitePi fun _ : S ↦ ν, inferInstance⟩ : ProbabilityMeasure (S → E)) ∈
      GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν 0) :=
  (mem_GP_zero_iff ν _).2 rfl

end Potential
