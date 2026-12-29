/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTraceSigma
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Separable
public import GibbsMeasure.Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The collar space of a slab chain has a countable Hilbert basis

The space `L²(Z × J)` of the collar variables `Z = Σ q, CollarCellVar (ofs q)` of finitely many
classes of offsets, with the disjoint-union measure of `σ`-finite measures on countably generated
spaces and the counting measure on a countable mode set `J`, is separable: `Z × J` is countably
generated and the measure `s`-finite. Hence it has a countable Hilbert basis
(`exists_countable_hilbertBasis_sigmaCollar`), the basis in which the slab traces of
`ChainTraceSigma` are taken.
-/

@[expose] public section

open MeasureTheory

namespace CubicalCochain

variable {X ι : Type*} [AddCommGroup X] {h : X →+ ℤ} (e : ι → X) [Fintype ι]
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) {M₁ M₂ : Type*} [MeasurableSpace M₁]
  [MeasurableSpace M₂] [MeasurableSpace.CountablyGenerated M₁]
  [MeasurableSpace.CountablyGenerated M₂] (k : ℕ) {O : Type*} [Finite O] (ofs : O → ℤ)
  (μ₁ : Measure M₁) (μ₂ : Measure M₂) [SigmaFinite μ₁] [SigmaFinite μ₂] (J : Type*)
  [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- **The collar space of a slab chain has a countable Hilbert basis**: `L²(Z × J)` is separable,
`Z × J` being countably generated and the measure `s`-finite. -/
theorem exists_countable_hilbertBasis_sigmaCollar :
    ∃ (w : Set (Lp ℂ 2 ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod
      (Measure.count : Measure J)))) (_ : Countable w),
      Nonempty (HilbertBasis w ℂ (Lp ℂ 2 ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod
        (Measure.count : Measure J)))) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℂ 2 ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod
      (Measure.count : Measure J))) :=
    Lp.SecondCountableTopology
  exact exists_countable_hilbertBasis ℂ _

end CubicalCochain
