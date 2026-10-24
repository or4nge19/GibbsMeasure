/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Positive skeletons: the zero/positive dichotomy of densities on a fixed measure

A family of measures `κ.withDensity (w z)`, with a fixed **skeleton** `κ` and densities `w z`
which are `κ`-a.e. nonzero, is either nonzero for every parameter `z` or zero for every `z`: the
densities do not change the null sets (`withDensity_eq_zero_iff_of_ae_ne_zero`). For a finite
sum over labels `h` this is the fixed-skeleton positivity dichotomy of the large-field operation
(`sum_withDensity_apply_univ_pos_or_forall_eq_zero`): either every total mass is positive, or
every skeleton vanishes, and then every integral against the skeletons, with real or complex
weights, is zero (`sum_integral_eq_zero_of_forall_eq_zero`). No lower bound on the densities is
used, only their a.e. strict positivity.

The skeletons are built from kernels: a cutoff restriction of the composition `μ ⊗ₘ κ` of a
finite measure with a kernel of mass at most `C` has mass at most `C μ(univ)`
(`compProd_restrict_apply_univ_le_mul`), and integrals against it are iterated integrals with the
cutoff inside (`lintegral_restrict_compProd`), so iterating flattens a history of constrained
integrations into one finite skeleton. Dirac and gauge-slice constraints are kernels here, never
densities with respect to an ambient Haar measure.

This is the measure-theoretic content of Theorem 1 and Lemma 1.1 of the research note RS4 on
CMP 122 (1989) 355, p. 380 ("`𝐓′_k(X, (U, 0)) 1` is obviously positive"), where the
zero-skeleton alternative was missing.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **A density which is a.e. nonzero does not change the null measure**: `μ.withDensity w = 0`
iff `μ = 0`. -/
theorem withDensity_eq_zero_iff_of_ae_ne_zero {μ : Measure Ω} {w : Ω → ℝ≥0∞}
    (hw : AEMeasurable w μ) (h : ∀ᵐ x ∂μ, w x ≠ 0) : μ.withDensity w = 0 ↔ μ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, withDensity_zero_left]⟩
  have hac := withDensity_absolutelyContinuous' hw h
  rw [h0] at hac
  exact absolutelyContinuous_zero_iff.1 hac

/-- **Positive total mass**: for an a.e. nonzero density, `0 < (μ.withDensity w) univ` iff
`μ ≠ 0`. -/
theorem withDensity_apply_univ_pos_iff {μ : Measure Ω} {w : Ω → ℝ≥0∞} (hw : AEMeasurable w μ)
    (h : ∀ᵐ x ∂μ, w x ≠ 0) : 0 < μ.withDensity w univ ↔ μ ≠ 0 := by
  rw [measure_univ_pos, Ne, Ne, withDensity_eq_zero_iff_of_ae_ne_zero hw h]

/-- **The fixed-skeleton positivity dichotomy** (RS4 Theorem 1, on CMP 122 (1989) 355, p. 380).
Let `μ h` be the skeletons of finitely many labels `h ∈ s` and `w h z` densities, depending on a
parameter `z`, which are `μ h`-a.e. nonzero for every label `h ∈ s` and every `z`. Then either
the total mass of `∑_h (μ h).withDensity (w h z)` is positive for **every** `z`, or every skeleton
is zero. -/
theorem sum_withDensity_apply_univ_pos_or_forall_eq_zero {H Z : Type*} (s : Finset H)
    (μ : H → Measure Ω) (w : H → Z → Ω → ℝ≥0∞) (hw : ∀ h ∈ s, ∀ z, AEMeasurable (w h z) (μ h))
    (hne : ∀ h ∈ s, ∀ z, ∀ᵐ x ∂μ h, w h z x ≠ 0) :
    (∀ z, 0 < (∑ h ∈ s, (μ h).withDensity (w h z)) univ) ∨ ∀ h ∈ s, μ h = 0 := by
  by_cases hall : ∀ h ∈ s, μ h = 0
  · exact Or.inr hall
  · push Not at hall
    obtain ⟨h, hs, hμ⟩ := hall
    refine Or.inl fun z ↦ ?_
    rw [finsetSum_apply]
    exact ((withDensity_apply_univ_pos_iff (hw h hs z) (hne h hs z)).2 hμ).trans_le
      (Finset.single_le_sum (f := fun h ↦ (μ h).withDensity (w h z) univ)
        (fun _ _ ↦ zero_le) hs)

/-- **The zero alternative kills every integral**: if every skeleton vanishes, every weighted
integral against them vanishes, whatever the (real or complex) weights. -/
theorem sum_integral_eq_zero_of_forall_eq_zero {H E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset H) (μ : H → Measure Ω) (F : H → Ω → E)
    (h : ∀ h ∈ s, μ h = 0) : ∑ h ∈ s, ∫ x, F h x ∂μ h = 0 :=
  Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, integral_zero_measure]

/-! ### Flattening constrained integrations -/

variable {β : Type*} [MeasurableSpace β]

/-- **A kernel of bounded mass composed with a measure**: if `κ a univ ≤ C` for every `a`, then
`(μ ⊗ₘ κ) univ ≤ C μ(univ)`. -/
theorem compProd_apply_univ_le_mul (μ : Measure Ω) [SFinite μ] (κ : ProbabilityTheory.Kernel Ω β)
    [ProbabilityTheory.IsSFiniteKernel κ] {C : ℝ≥0∞} (hκ : ∀ a, κ a univ ≤ C) :
    (μ ⊗ₘ κ) univ ≤ C * μ univ := by
  rw [compProd_apply MeasurableSet.univ]
  simp only [preimage_univ]
  calc ∫⁻ a, κ a univ ∂μ ≤ ∫⁻ _, C ∂μ := lintegral_mono hκ
    _ = C * μ univ := lintegral_const C

/-- **A cutoff after a constrained integration** (RS4 Lemma 1.1, finiteness): restricting
`μ ⊗ₘ κ` to a cutoff event keeps the mass at most `C μ(univ)`. -/
theorem compProd_restrict_apply_univ_le_mul (μ : Measure Ω) [SFinite μ]
    (κ : ProbabilityTheory.Kernel Ω β) [ProbabilityTheory.IsSFiniteKernel κ] {C : ℝ≥0∞}
    (hκ : ∀ a, κ a univ ≤ C) (S : Set (Ω × β)) :
    ((μ ⊗ₘ κ).restrict S) univ ≤ C * μ univ :=
  (restrict_apply_le _ _).trans (compProd_apply_univ_le_mul μ κ hκ)

/-- **Integrals against a cutoff composition are iterated integrals** (RS4 (1.5d)):
`∫ f d((μ ⊗ₘ κ)|_S) = ∫ μ(da) ∫ 1_S(a, b) f(a, b) κ(a, db)`. -/
theorem lintegral_restrict_compProd (μ : Measure Ω) [SFinite μ]
    (κ : ProbabilityTheory.Kernel Ω β) [ProbabilityTheory.IsSFiniteKernel κ]
    {S : Set (Ω × β)} (hS : MeasurableSet S) {f : Ω × β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(μ ⊗ₘ κ).restrict S = ∫⁻ a, ∫⁻ b, S.indicator f (a, b) ∂κ a ∂μ := by
  rw [← lintegral_indicator hS, lintegral_compProd (hf.indicator hS)]

end MeasureTheory.Measure
