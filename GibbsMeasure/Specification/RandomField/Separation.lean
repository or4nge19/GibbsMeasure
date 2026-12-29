/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.GaussianDomination
public import GibbsMeasure.Specification.RandomField.ReflectionPositivity
public import GibbsMeasure.Mathlib.Analysis.Convex.ClosedConvexHullPi
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Separation of a law from a compact convex class of laws

Let `R` be a compact convex set of laws on `S → ℝ`, `S` countable. If a law `ν` is dominated on
every real trigonometric polynomial by *some* member of `R`, `ν(O) ≤ μ_O(O)`, then `ν ∈ R`
(`mem_of_forall_exists_le`). The proof embeds the laws in the product space `𝒯 → ℝ` by their
integrals of real trigonometric polynomials (`trigMoments`, continuous and injective); the image of
`R` is compact and convex, membership of its closed convex hull is decided on finitely many
coordinates, and there a separating functional is the integral of one real trigonometric
polynomial.

The class `reflectionPositiveLaws C θ P` of Gaussian dominated laws that are invariant and
reflection positive at a mirror is compact and convex (`isCompact_reflectionPositiveLaws`,
`isMixtureClosed_reflectionPositiveLaws`), so `mem_reflectionPositiveLaws_of_forall_exists_le`
is [M] Lemma 5.3, in full.

## Main definitions

* `IsMixtureClosed R`: `R` contains every law that is a mixture `a • μ + b • ν`, `a + b = 1`, of
  two of its members.
* `trigMoments ν`: the integrals `O ↦ ∫ O dν` of the real trigonometric polynomials.
* `reflectionPositiveLaws C θ P`.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definition 5.2,
  Lemma 5.3, Propositions 10.1, 10.2, 10.7, Lemmas 10.4–10.6, Theorems 11.8, 12.8, 13.1, Lemma
  14.1, Theorem 14.2.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

open scoped ENNReal NNReal BoundedContinuousFunction

namespace RandomField

section Mixture

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A set of laws is **closed under mixtures** if it contains every probability measure equal to
`a • μ + b • ν` with `μ, ν` in the set and `a + b = 1`. -/
def IsMixtureClosed (R : Set (ProbabilityMeasure Ω)) : Prop :=
  ∀ μ ∈ R, ∀ ν ∈ R, ∀ a b : ℝ≥0, a + b = 1 → ∀ ρ : ProbabilityMeasure Ω,
    (ρ : Measure Ω) = a • (μ : Measure Ω) + b • (ν : Measure Ω) → ρ ∈ R

/-- The mixture `a • μ + b • ν`, `a + b = 1`, of two laws, as a law. -/
noncomputable def mixture (μ ν : ProbabilityMeasure Ω) {a b : ℝ≥0} (hab : a + b = 1) :
    ProbabilityMeasure Ω :=
  ⟨a • (μ : Measure Ω) + b • (ν : Measure Ω), ⟨by simp [← ENNReal.coe_add, hab]⟩⟩

@[simp]
theorem toMeasure_mixture (μ ν : ProbabilityMeasure Ω) {a b : ℝ≥0} (hab : a + b = 1) :
    (mixture μ ν hab : Measure Ω) = a • (μ : Measure Ω) + b • (ν : Measure Ω) :=
  rfl

end Mixture

variable {S : Type*} [Countable S]

/-- The **trigonometric moments** of a law: its integrals of the real trigonometric polynomials, a
point of the product space `𝒯 → ℝ`. -/
noncomputable def trigMoments (ν : ProbabilityMeasure (S → ℝ)) : realTrigPolynomial S → ℝ :=
  fun O ↦ ∫ F, (O : (S → ℝ) →ᵇ ℝ) F ∂ν

theorem continuous_trigMoments : Continuous (trigMoments (S := S)) :=
  continuous_pi fun _ ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction _

/-- A law is determined by its trigonometric moments. -/
theorem trigMoments_injective : Function.Injective (trigMoments (S := S)) := fun _ _ h ↦
  ProbabilityMeasure.toMeasure_injective <|
    ext_of_forall_integral_realTrigPolynomial_eq fun O hO ↦ congrFun h ⟨O, hO⟩

theorem trigMoments_mixture (μ ν : ProbabilityMeasure (S → ℝ)) {a b : ℝ≥0} (hab : a + b = 1) :
    trigMoments (mixture μ ν hab) = (a : ℝ) • trigMoments μ + (b : ℝ) • trigMoments ν := by
  funext O
  simp only [trigMoments, toMeasure_mixture, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  · simp [NNReal.smul_def]
  · exact ((O : (S → ℝ) →ᵇ ℝ).integrable _).smul_measure ENNReal.coe_ne_top
  · exact ((O : (S → ℝ) →ᵇ ℝ).integrable _).smul_measure ENNReal.coe_ne_top

theorem convex_image_trigMoments {R : Set (ProbabilityMeasure (S → ℝ))}
    (hR : IsMixtureClosed R) : Convex ℝ (trigMoments '' R) := by
  rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
  set a' : ℝ≥0 := ⟨a, ha⟩
  set b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := NNReal.eq hab
  exact ⟨mixture μ ν hab', hR μ hμ ν hν _ _ hab' _ rfl, trigMoments_mixture μ ν hab'⟩

/-- **Separation by trigonometric polynomials**: a law dominated on every real trigonometric
polynomial by some member of a compact, mixture-closed set of laws belongs to the set. -/
theorem mem_of_forall_exists_le {R : Set (ProbabilityMeasure (S → ℝ))} (hRc : IsCompact R)
    (hR : IsMixtureClosed R) {ν : ProbabilityMeasure (S → ℝ)}
    (h : ∀ O ∈ realTrigPolynomial S, ∃ μ ∈ R, ∫ F, O F ∂ν ≤ ∫ F, O F ∂μ) : ν ∈ R := by
  classical
  set K := trigMoments '' R
  have hKc : IsCompact K := hRc.image continuous_trigMoments
  have hKconv : Convex ℝ K := convex_image_trigMoments hR
  suffices hν : trigMoments ν ∈ closedConvexHull ℝ K by
    obtain ⟨μ, hμ, hμν⟩ := closedConvexHull_min subset_rfl hKconv hKc.isClosed hν
    rwa [← trigMoments_injective hμν]
  refine mem_closedConvexHull_pi_of_forall_finset fun s ↦ subset_closedConvexHull ?_
  -- on finitely many coordinates, a separating functional is a trigonometric polynomial
  set r : (realTrigPolynomial S → ℝ) →ₗ[ℝ] (s → ℝ) :=
    LinearMap.funLeft ℝ ℝ (Subtype.val : s → realTrigPolynomial S)
  have hr : ∀ v, s.restrict v = r v := fun _ ↦ rfl
  have hKs : (s.restrict : (realTrigPolynomial S → ℝ) → s → ℝ) '' K = r '' K := by
    ext; simp [hr]
  rw [hKs]
  have hKsc : IsCompact (r '' K) :=
    hKc.image (continuous_pi fun i ↦ continuous_apply (i : realTrigPolynomial S))
  by_contra hy
  obtain ⟨f, u, hfu, hfb⟩ := geometric_hahn_banach_point_closed (hKconv.linear_image r)
    hKsc.isClosed hy
  set c : s → ℝ := fun O ↦ f fun j ↦ if O = j then 1 else 0
  have hf : ∀ v, f (r v) = ∑ O : s, v O * c O := fun v ↦ by
    rw [← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    simp [c, r, smul_eq_mul]
  set Ostar : (S → ℝ) →ᵇ ℝ := -∑ O : s, c O • ((O : realTrigPolynomial S) : (S → ℝ) →ᵇ ℝ)
  have hOstar : Ostar ∈ realTrigPolynomial S :=
    neg_mem (sum_mem fun O _ ↦ Submodule.smul_mem _ _ (O : realTrigPolynomial S).2)
  have hint (μ : ProbabilityMeasure (S → ℝ)) : ∫ F, Ostar F ∂μ = -f (r (trigMoments μ)) := by
    have hsum : ∫ F, ∑ O : s, c O * ((O : realTrigPolynomial S) : (S → ℝ) →ᵇ ℝ) F
        ∂(μ : Measure (S → ℝ)) = ∑ O : s, c O *
          ∫ F, ((O : realTrigPolynomial S) : (S → ℝ) →ᵇ ℝ) F ∂(μ : Measure (S → ℝ)) := by
      rw [integral_finsetSum]
      · simp only [integral_const_mul]
      · intro O _
        exact (((O : realTrigPolynomial S) : (S → ℝ) →ᵇ ℝ).integrable _).const_mul _
    rw [hf]
    simp only [Ostar, BoundedContinuousFunction.coe_neg, BoundedContinuousFunction.coe_sum,
      BoundedContinuousFunction.coe_smul, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul,
      trigMoments]
    rw [integral_neg, hsum]
    simp only [mul_comm]
  obtain ⟨μ, hμ, hle⟩ := h Ostar hOstar
  rw [hint, hint] at hle
  have := hfb _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
  rw [hr] at hfu
  linarith

/-! ### The compact convex class of reflection positive laws -/

/-- **The reflection positive laws at a mirror**: Gaussian dominated with constant `C`, invariant
under the mirror `θ`, and reflection positive at it with positive half `P`. -/
def reflectionPositiveLaws (C : ℝ≥0) (θ : (S → ℝ) → S → ℝ) (P : Set S) :
    Set (ProbabilityMeasure (S → ℝ)) :=
  {ν | IsGaussianDominated C (ν : Measure (S → ℝ)) ∧
    MeasurePreserving θ (ν : Measure (S → ℝ)) ν ∧ IsReflectionPositive (ν : Measure (S → ℝ)) θ P}

variable {C : ℝ≥0} {θ : (S → ℝ) → S → ℝ} {P : Set S}

theorem isClosed_reflectionPositiveLaws (hθ : Continuous θ) :
    IsClosed (reflectionPositiveLaws C θ P) := by
  refine isClosed_iff_clusterPt.2 fun ν hν ↦ ?_
  have hne : (𝓝[reflectionPositiveLaws C θ P] ν).NeBot := hν
  have hlim : Tendsto id (𝓝[reflectionPositiveLaws C θ P] ν) (𝓝 ν) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hev : ∀ᶠ μ in 𝓝[reflectionPositiveLaws C θ P] ν, μ ∈ reflectionPositiveLaws C θ P :=
    self_mem_nhdsWithin
  have hinv : MeasurePreserving θ (ν : Measure (S → ℝ)) ν :=
    measurePreserving_of_tendsto hlim hθ (hev.mono fun _ h ↦ h.2.1)
  refine ⟨IsGaussianDominated.of_tendsto hlim fun β ↦ hev.mono fun μ h ↦ h.1 β, hinv,
    IsReflectionPositive.of_tendsto hlim hθ hinv fun Λ hΛ ↦ hev.mono fun μ h ↦ h.2.2 Λ hΛ⟩

theorem isCompact_reflectionPositiveLaws (hθ : Continuous θ) :
    IsCompact (reflectionPositiveLaws C θ P) :=
  isCompact_of_isClosed_of_subset (isClosed_reflectionPositiveLaws hθ) fun _ h ↦ h.1

omit [Countable S] in
theorem isMixtureClosed_reflectionPositiveLaws (hθ : Measurable θ) :
    IsMixtureClosed (reflectionPositiveLaws C θ P) := by
  rintro μ ⟨hμ₁, hμ₂, hμ₃⟩ ν ⟨hν₁, hν₂, hν₃⟩ a b hab ρ hρ
  refine ⟨?_, ⟨hθ, ?_⟩, ?_⟩
  · rw [hρ]
    exact hμ₁.add_measure (le_of_eq hab) hν₁
  · rw [hρ, Measure.map_add _ _ hθ, Measure.map_smul _ hθ.aemeasurable,
      Measure.map_smul _ hθ.aemeasurable, hμ₂.map_eq, hν₂.map_eq]
  · rw [hρ]
    exact hμ₃.add_measure hθ hν₃ a b

/-- **[M] Lemma 5.3**: a law dominated on every real trigonometric polynomial by a Gaussian
dominated law that is invariant and reflection positive at a mirror is itself Gaussian dominated,
invariant and reflection positive at that mirror. -/
theorem mem_reflectionPositiveLaws_of_forall_exists_le (hθ : Continuous θ)
    {ν : ProbabilityMeasure (S → ℝ)}
    (h : ∀ O ∈ realTrigPolynomial S, ∃ μ ∈ reflectionPositiveLaws C θ P,
      ∫ F, O F ∂ν ≤ ∫ F, O F ∂μ) :
    ν ∈ reflectionPositiveLaws C θ P :=
  mem_of_forall_exists_le (isCompact_reflectionPositiveLaws hθ)
    (isMixtureClosed_reflectionPositiveLaws hθ.measurable) h

end RandomField
