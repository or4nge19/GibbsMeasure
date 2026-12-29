/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.Separation
public import GibbsMeasure.Topology.LocalConvergence

/-!
# Separation by continuous local tests, and reflection positivity by domination

`RandomField.mem_of_forall_exists_le` separates a law on `S → ℝ` from a compact mixture-closed
class by real trigonometric polynomials. The argument needs only a linear space `𝒯` of bounded
continuous tests whose integrals determine the law
(`RandomField.mem_of_forall_exists_le_of_injective`). On a configuration space `S → E` over a
countable `S` and a Polish `E` the **continuous local tests** — bounded continuous real functions
of finitely many coordinates (`RandomField.localContinuous`) — determine the laws
(`RandomField.eq_of_forall_integral_localContinuous_eq`: the finite-dimensional marginals are
determined by bounded continuous functions, and the cylinders determine the law).

**Reflection positivity by domination** (`RandomField.measurePreserving_isReflectionPositive_of_
forall_exists_le`): let `K` be a weakly compact mixture-closed class of laws and `θ` a continuous
map. If for every bounded Borel local real test `A` and every `ν ∈ K` there is `ρ ∈ K`, invariant
under `θ` and reflection positive on the continuous tests of the finite parts of the positive half
`P`, with `ν(A) ≤ ρ(A)`, then every `ν ∈ K` is invariant under `θ` and reflection positive on the
bounded Borel observables of the finite parts of `P`. This is the separation step of the
all-mirror theorem of YM4/LP (`lp:thm-all-mirrors`, `YM4/LP/YM4_LP.tex` L1127–1146, upstream
`58f1e2e`: "If `ν ∈ K ∖ K_c`, a weak neighborhood of `ν` defined by finitely many real continuous
local tests is disjoint from `K_c` … This contradicts Lemma `lp:lem-fold-domination`, so
`K = K_c`"), with the Borel completion of Lemma `lem:lp-borel-rp`
(`isReflectionPositiveOn_of_boundedContinuous`).
-/

@[expose] public section

open MeasureTheory Filter Set Topology

open scoped ENNReal NNReal BoundedContinuousFunction ComplexOrder ComplexConjugate

namespace RandomField

/-! ### Separation by a determining space of tests -/

section Separation

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

/-- **Separation by a determining space of tests**: let `𝒯` be a linear space of bounded
continuous real tests whose integrals determine the laws. A law dominated on every test of `𝒯` by
some member of a compact, mixture-closed set of laws belongs to the set. -/
theorem mem_of_forall_exists_le_of_injective (𝒯 : Submodule ℝ (Ω →ᵇ ℝ))
    (hinj : ∀ μ ν : ProbabilityMeasure Ω,
      (∀ O ∈ 𝒯, ∫ x, O x ∂(μ : Measure Ω) = ∫ x, O x ∂(ν : Measure Ω)) → μ = ν)
    {R : Set (ProbabilityMeasure Ω)} (hRc : IsCompact R) (hR : IsMixtureClosed R)
    {ν : ProbabilityMeasure Ω} (h : ∀ O ∈ 𝒯, ∃ μ ∈ R, ∫ x, O x ∂ν ≤ ∫ x, O x ∂μ) : ν ∈ R := by
  classical
  set T : ProbabilityMeasure Ω → 𝒯 → ℝ := fun μ O ↦ ∫ x, (O : Ω →ᵇ ℝ) x ∂μ with hT
  have hTc : Continuous T :=
    continuous_pi fun O ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction _
  have hTinj : Function.Injective T := fun μ μ' hμ ↦
    hinj μ μ' fun O hO ↦ congrFun hμ ⟨O, hO⟩
  have hTmix : ∀ (μ μ' : ProbabilityMeasure Ω) {a b : ℝ≥0} (hab : a + b = 1),
      T (mixture μ μ' hab) = (a : ℝ) • T μ + (b : ℝ) • T μ' := fun μ μ' a b hab ↦ by
    funext O
    simp only [hT, toMeasure_mixture, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    · simp [NNReal.smul_def]
    · exact ((O : Ω →ᵇ ℝ).integrable _).smul_measure ENNReal.coe_ne_top
    · exact ((O : Ω →ᵇ ℝ).integrable _).smul_measure ENNReal.coe_ne_top
  set K := T '' R
  have hKc : IsCompact K := hRc.image hTc
  have hKconv : Convex ℝ K := by
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨μ', hμ', rfl⟩ a b ha hb hab
    set a' : ℝ≥0 := ⟨a, ha⟩
    set b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    exact ⟨mixture μ μ' hab', hR μ hμ μ' hμ' _ _ hab' _ rfl, hTmix μ μ' hab'⟩
  suffices hν : T ν ∈ closedConvexHull ℝ K by
    obtain ⟨μ, hμ, hμν⟩ := closedConvexHull_min subset_rfl hKconv hKc.isClosed hν
    rwa [← hTinj hμν]
  refine mem_closedConvexHull_pi_of_forall_finset fun s ↦ subset_closedConvexHull ?_
  set r : (𝒯 → ℝ) →ₗ[ℝ] (s → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : s → 𝒯)
  have hr : ∀ v, s.restrict v = r v := fun _ ↦ rfl
  have hKs : (s.restrict : (𝒯 → ℝ) → s → ℝ) '' K = r '' K := by
    ext; simp [hr]
  rw [hKs]
  have hKsc : IsCompact (r '' K) :=
    hKc.image (continuous_pi fun i ↦ continuous_apply (i : 𝒯))
  by_contra hy
  obtain ⟨f, u, hfu, hfb⟩ := geometric_hahn_banach_point_closed (hKconv.linear_image r)
    hKsc.isClosed hy
  set c : s → ℝ := fun O ↦ f fun j ↦ if O = j then 1 else 0
  have hf : ∀ v, f (r v) = ∑ O : s, v O * c O := fun v ↦ by
    rw [← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    simp [c, r, smul_eq_mul]
  set Ostar : Ω →ᵇ ℝ := -∑ O : s, c O • ((O : 𝒯) : Ω →ᵇ ℝ)
  have hOstar : Ostar ∈ 𝒯 :=
    neg_mem (sum_mem fun O _ ↦ Submodule.smul_mem _ _ (O : 𝒯).2)
  have hint (μ : ProbabilityMeasure Ω) : ∫ x, Ostar x ∂μ = -f (r (T μ)) := by
    have hsum : ∫ x, ∑ O : s, c O * ((O : 𝒯) : Ω →ᵇ ℝ) x ∂(μ : Measure Ω) =
        ∑ O : s, c O * ∫ x, ((O : 𝒯) : Ω →ᵇ ℝ) x ∂(μ : Measure Ω) := by
      rw [integral_finsetSum]
      · simp only [integral_const_mul]
      · intro O _
        exact (((O : 𝒯) : Ω →ᵇ ℝ).integrable _).const_mul _
    rw [hf]
    simp only [Ostar, BoundedContinuousFunction.coe_neg, BoundedContinuousFunction.coe_sum,
      BoundedContinuousFunction.coe_smul, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul, hT]
    rw [integral_neg, hsum]
    simp only [mul_comm]
  obtain ⟨μ, hμ, hle⟩ := h Ostar hOstar
  rw [hint, hint] at hle
  have := hfb _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
  rw [hr] at hfu
  linarith

end Separation

/-! ### The continuous local tests determine the laws -/

section Local

variable {S E : Type*} [Countable S] [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E]
  [BorelSpace E]

variable (S E) in
/-- **The continuous local tests**: the bounded continuous real functions on `S → E` depending on
finitely many coordinates. -/
def localContinuous : Submodule ℝ ((S → E) →ᵇ ℝ) where
  carrier := {O | ∃ Λ : Finset S, DependsOn O (Λ : Set S)}
  add_mem' := by
    classical
    rintro O O' ⟨Λ, hΛ⟩ ⟨Λ', hΛ'⟩
    refine ⟨Λ ∪ Λ', fun x y hxy ↦ ?_⟩
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
    rw [hΛ fun i hi ↦ hxy i (by simp [hi]), hΛ' fun i hi ↦ hxy i (by simp [hi])]
  zero_mem' := ⟨∅, fun _ _ _ ↦ rfl⟩
  smul_mem' c O := by
    rintro ⟨Λ, hΛ⟩
    exact ⟨Λ, fun x y hxy ↦ by simp only [BoundedContinuousFunction.coe_smul, Pi.smul_apply, hΛ hxy]⟩

omit [Countable S] [MeasurableSpace E] [PolishSpace E] [BorelSpace E] in
theorem mem_localContinuous {O : (S → E) →ᵇ ℝ} :
    O ∈ localContinuous S E ↔ ∃ Λ : Finset S, DependsOn O (Λ : Set S) :=
  Iff.rfl

/-- **The continuous local tests determine the laws** on `S → E`, `S` countable, `E` Polish: the
finite-dimensional marginals are determined by their integrals of bounded continuous functions,
and the cylinders form a generating π-system. -/
theorem eq_of_forall_integral_localContinuous_eq {μ ν : ProbabilityMeasure (S → E)}
    (h : ∀ O ∈ localContinuous S E,
      ∫ x, O x ∂(μ : Measure (S → E)) = ∫ x, O x ∂(ν : Measure (S → E))) : μ = ν := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hmarg : ∀ Λ : Finset S, (μ : Measure (S → E)).map Λ.restrict =
      (ν : Measure (S → E)).map Λ.restrict := fun Λ ↦ by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    have hm := (Finset.continuous_restrict (A := fun _ : S ↦ E) Λ).measurable
    rw [integral_map hm.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hm.aemeasurable g.continuous.aestronglyMeasurable]
    exact h (g.compContinuous ⟨Λ.restrict, Finset.continuous_restrict Λ⟩)
      ⟨Λ, fun x y hxy ↦ by
        simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
        congr 1
        funext i
        exact hxy i i.2⟩
  refine ext_of_generate_finite (measurableCylinders fun _ : S ↦ E)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun A hA ↦ ?_)
    (by simp)
  obtain ⟨Λ, B, hB, rfl⟩ := (mem_measurableCylinders A).1 hA
  change (μ : Measure (S → E)) (Λ.restrict ⁻¹' B) = (ν : Measure (S → E)) (Λ.restrict ⁻¹' B)
  rw [← Measure.map_apply (Finset.measurable_restrict Λ) hB, hmarg Λ,
    Measure.map_apply (Finset.measurable_restrict Λ) hB]

/-! ### Reflection positivity by domination -/

/-- The laws invariant under a continuous `θ` and reflection positive at it form a closed set. -/
theorem isClosed_setOf_measurePreserving_isReflectionPositive {θ : (S → E) → S → E}
    (hθ : Continuous θ) (P : Set S) :
    IsClosed {ρ : ProbabilityMeasure (S → E) | MeasurePreserving θ (ρ : Measure (S → E)) ρ ∧
      IsReflectionPositive (ρ : Measure (S → E)) θ P} := by
  refine isClosed_iff_clusterPt.2 fun ν hν ↦ ?_
  set C := {ρ : ProbabilityMeasure (S → E) | MeasurePreserving θ (ρ : Measure (S → E)) ρ ∧
    IsReflectionPositive (ρ : Measure (S → E)) θ P}
  have hne : (𝓝[C] ν).NeBot := hν
  have hlim : Tendsto id (𝓝[C] ν) (𝓝 ν) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hev : ∀ᶠ μ in 𝓝[C] ν, μ ∈ C := self_mem_nhdsWithin
  have hinv : MeasurePreserving θ (ν : Measure (S → E)) ν :=
    measurePreserving_of_tendsto hlim hθ (hev.mono fun _ h ↦ h.1)
  exact ⟨hinv, IsReflectionPositive.of_tendsto hlim hθ hinv fun Λ hΛ ↦
    hev.mono fun μ h ↦ h.2 Λ hΛ⟩

omit [Countable S] [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
/-- The laws invariant under a measurable `θ` and reflection positive at it are mixture-closed. -/
theorem isMixtureClosed_setOf_measurePreserving_isReflectionPositive {θ : (S → E) → S → E}
    (hθ : Measurable θ) (P : Set S) :
    IsMixtureClosed {ρ : ProbabilityMeasure (S → E) |
      MeasurePreserving θ (ρ : Measure (S → E)) ρ ∧
        IsReflectionPositive (ρ : Measure (S → E)) θ P} := by
  rintro μ ⟨hμ₁, hμ₂⟩ ν ⟨hν₁, hν₂⟩ a b _ ρ hρ
  refine ⟨⟨hθ, ?_⟩, ?_⟩
  · rw [hρ, Measure.map_add _ _ hθ, Measure.map_smul _ hθ.aemeasurable,
      Measure.map_smul _ hθ.aemeasurable, hμ₁.map_eq, hν₁.map_eq]
  · rw [hρ]
    exact hμ₂.add_measure hθ hν₂ a b

/-- **Reflection positivity by domination** (the separation step of YM4/LP `lp:thm-all-mirrors`,
L1127–1146, with Lemma `lem:lp-borel-rp`). Let `K` be a compact mixture-closed class of laws on
`S → E` and `θ` continuous. If for every bounded Borel local real test `A` and every `ν ∈ K` there
is `ρ ∈ K`, invariant under `θ` and reflection positive on the continuous tests of the finite
parts of `P`, with `ν(A) ≤ ρ(A)`, then every member of `K` is invariant under `θ` and reflection
positive on the bounded Borel observables of the finite parts of `P`. -/
theorem measurePreserving_isReflectionPositive_of_forall_exists_le
    {K : Set (ProbabilityMeasure (S → E))} (hKc : IsCompact K) (hKm : IsMixtureClosed K)
    {θ : (S → E) → S → E} (hθ : Continuous θ) {P : Set S}
    (hdom : ∀ A : (S → E) → ℝ, (∃ Λ : Finset S, Measurable[cylinderEvents (Λ : Set S)] A) →
      (∃ C, ∀ F, |A F| ≤ C) → ∀ ν ∈ K, ∃ ρ ∈ K, MeasurePreserving θ (ρ : Measure (S → E)) ρ ∧
        (∀ Λ : Finset S, (Λ : Set S) ⊆ P → ∀ g : (Λ → E) →ᵇ ℂ,
          0 ≤ ∫ F, conj (g (Λ.restrict (θ F))) * g (Λ.restrict F) ∂(ρ : Measure (S → E))) ∧
        ∫ F, A F ∂(ν : Measure (S → E)) ≤ ∫ F, A F ∂(ρ : Measure (S → E)))
    {ν : ProbabilityMeasure (S → E)} (hν : ν ∈ K) :
    MeasurePreserving θ (ν : Measure (S → E)) ν ∧
      IsReflectionPositive (ν : Measure (S → E)) θ P := by
  set C := {ρ : ProbabilityMeasure (S → E) | MeasurePreserving θ (ρ : Measure (S → E)) ρ ∧
    IsReflectionPositive (ρ : Measure (S → E)) θ P}
  have hKC : IsCompact (K ∩ C) :=
    hKc.inter_right (isClosed_setOf_measurePreserving_isReflectionPositive hθ P)
  have hKCm : IsMixtureClosed (K ∩ C) := fun μ hμ μ' hμ' a b hab ρ hρ ↦
    ⟨hKm μ hμ.1 μ' hμ'.1 a b hab ρ hρ,
      isMixtureClosed_setOf_measurePreserving_isReflectionPositive hθ.measurable P μ hμ.2 μ'
        hμ'.2 a b hab ρ hρ⟩
  refine (mem_of_forall_exists_le_of_injective (localContinuous S E)
    (fun _ _ ↦ eq_of_forall_integral_localContinuous_eq) hKC hKCm fun O hO ↦ ?_).2
  obtain ⟨Λ, hΛ⟩ := hO
  obtain ⟨ρ, hρK, hρθ, hρP, hle⟩ := hdom O
    ⟨Λ, O.continuous.measurable.cylinderEvents_of_dependsOn hΛ⟩
    ⟨‖O‖, fun F ↦ by simpa [Real.norm_eq_abs] using O.norm_coe_le_norm F⟩ ν hν
  exact ⟨ρ, ⟨hρK, hρθ, fun Λ' hΛ' ↦ isReflectionPositiveOn_of_boundedContinuous hρθ
    (hρP Λ' hΛ')⟩, hle⟩

end Local

end RandomField
