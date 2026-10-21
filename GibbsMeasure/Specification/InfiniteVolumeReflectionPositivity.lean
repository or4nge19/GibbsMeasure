/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ComparisonState

/-!
# Reflection positivity of infinite-volume limits at every mirror of a family

Let `ν` be a weak limit of torus laws `μC i` of a real random field on a countable set `S` of
lattice cells (the cubic tori of a lattice field, pushed to the infinite lattice by periodic
extension). This file assembles [M] Theorem 14.2 from three mechanisms, each a
theorem on general laws:

* **direct mirrors** (`mem_reflectionPositiveLaws_of_tendsto`): mirrors at which the torus laws are
  invariant and reflection positive on every finite part of the positive half, eventually in the
  volume (on cubic tori, the coordinate mirrors). Gaussian domination, invariance and positivity
  pass to the limit;
* **comparison mirrors** (`mem_reflectionPositiveLaws_of_isComparisonFamily`): mirrors not carried
  by the cubic tori (the diagonal ones), reached through comparison families (`IsComparisonFamily`:
  folded perturbations on adapted tori, compared with the cubic laws on a translate of each real
  trigonometric polynomial) and the separation theorem;
* **conjugate mirrors** (`mem_reflectionPositiveLaws.conj`): images of a mirror under a symmetry
  of the limit (the cubic group carries one diagonal family to the six).

`forall_mem_reflectionPositiveLaws` combines them for a family of mirrors and a set of symmetries;
`exists_ultrafilter_tendsto_of_lintegral_exp_abs_le` gives the limit points (Prokhorov), and
`measure_eq_one_of_tendsto` keeps a closed support (the closed cochains).

## The comparison family

`IsComparisonFamily L μC C θ P O v Θs μ` collects the finite-volume properties of the folded
perturbations `μ i k` (volume `i`, strength `k`) that the manuscript's Proposition 10.7, Theorem
13.1 and Lemma 14.1 use, for one observable `O` translated by `v`:

* `tight`: a uniform bound on `∫⁻ e^{|F σ|}` ([M] Lemma 10.6 with a single-cell exponential);
* `gaussian`: Gaussian domination up to `K_β (t k + Δ i)`, `t k → 0`, `Δ i → 0` ([M] Lemma 10.6);
* `invariant`, `reflectionPositive`: invariance and positivity at the wall `(θ, P)` ([M]
  Proposition 10.2: `IsReflectionPositive.tilted`, `MeasurePreserving.tilted` from the adapted
  torus);
* `comparison`: `∫ O ∘ v dμC i ≤ ∫ O ∘ v dμ i k + ε i / t k`, `ε i → 0` ([LP1,
  prop:fold-any-side], for cubic sides of any parity: `integral_le_integral_tilted_add_log_div`
  with `R` and `N` copies and `εᵢ = |Q| Δ'ᵢ`, `RandomField.exists_tendsto_le_add_div_of_anySide`;
  [M] Proposition 10.1 is the case of divisible sides);
* `approx`: approximate invariance on characters under the generators `Θs` of the translation `v`
  ([M] Theorems 11.8 and 12.8: `eventually_eventually_reflectionDefect_le`,
  `reflectionDefect_integral`).

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definition 5.2,
  Lemma 5.3, Propositions 10.1, 10.2, 10.7, Lemmas 10.4–10.6, Theorems 11.8, 12.8, 13.1, Lemma
  14.1, Theorem 14.2.
* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), Theorem A and §10 (comparison for arbitrary cubic sides).
-/

@[expose] public section

open MeasureTheory Filter Set Topology

open scoped ENNReal NNReal BoundedContinuousFunction

namespace RandomField

variable {S : Type*} [Countable S] {C : ℝ≥0}

/-- **Limit points exist**: laws with eventually uniform exponential moments of the coordinates
have a weak limit along an ultrafilter finer than `atTop` (Prokhorov's theorem). Theorem 14.2 is
stated for every such limit point. -/
theorem exists_ultrafilter_tendsto_of_lintegral_exp_abs_le
    {μC : ℕ → ProbabilityMeasure (S → ℝ)} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h : ∀ᶠ i in atTop, ∀ σ : S, ∫⁻ (F : S → ℝ), ENNReal.ofReal (Real.exp |F σ|) ∂μC i ≤ B) :
    ∃ (𝒰 : Ultrafilter ℕ) (ν : ProbabilityMeasure (S → ℝ)),
      (𝒰 : Filter ℕ) ≤ atTop ∧ Tendsto μC 𝒰 (𝓝 ν) := by
  set T : Set (ProbabilityMeasure (S → ℝ)) := μC '' {i | ∀ σ : S,
    ∫⁻ (F : S → ℝ), ENNReal.ofReal (Real.exp |F σ|) ∂μC i ≤ B}
  have hT : IsTightMeasureSet {x | ∃ ρ ∈ T, (ρ : Measure (S → ℝ)) = x} :=
    isTightMeasureSet_of_lintegral_exp_abs_le hB fun _ ⟨_, ⟨i, hi, hρ⟩, hx⟩ σ ↦ by
      rw [← hx, ← hρ]
      exact hi σ
  have hK := isCompact_closure_of_isTightMeasureSet hT
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ν, -, hν⟩ := hK.ultrafilter_le_nhds (Ultrafilter.map μC 𝒰) (by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact Filter.mem_of_superset (Ultrafilter.of_le _ h) fun i hi ↦ subset_closure ⟨i, hi, rfl⟩)
  exact ⟨𝒰, ν, Ultrafilter.of_le _, hν⟩

omit [Countable S] in
/-- **A closed support passes to weak limits**: if the laws are eventually carried by a closed
set, so is the limit (the closed cochains `dF = 0`, for periodic extensions of torus fields). -/
theorem measure_eq_one_of_tendsto {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} (hν : Tendsto μs L (𝓝 ν))
    {K : Set Ω} (hK : IsClosed K) (h : ∀ᶠ i in L, (μs i : Measure Ω) K = 1) :
    (ν : Measure Ω) K = 1 := by
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = L.limsup fun i ↦ (μs i : Measure Ω) K := by
        rw [limsup_congr h, limsup_const]
    _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hK

/-- **Direct mirrors**: if torus laws `μC i → ν` are, eventually in the volume, Gaussian dominated
on each cochain, invariant under a continuous mirror `θ` and reflection positive on each finite
part of its positive half, then `ν` is Gaussian dominated, `θ`-invariant and reflection positive
at `(θ, P)`. -/
theorem mem_reflectionPositiveLaws_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {μC : ι → ProbabilityMeasure (S → ℝ)} {ν : ProbabilityMeasure (S → ℝ)}
    (hν : Tendsto μC L (𝓝 ν))
    (hGD : ∀ β : S →₀ ℝ, ∀ᶠ i in L, ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂μC i ≤
      ENNReal.ofReal (Real.exp (C * normSq β)))
    {θ : (S → ℝ) → S → ℝ} (hθ : Continuous θ)
    (hinv : ∀ᶠ i in L, MeasurePreserving θ (μC i : Measure (S → ℝ)) (μC i)) {P : Set S}
    (hRP : ∀ Λ : Finset S, (Λ : Set S) ⊆ P →
      ∀ᶠ i in L, IsReflectionPositiveOn (μC i : Measure (S → ℝ)) θ Λ) :
    ν ∈ reflectionPositiveLaws C θ P := by
  have h₀ := measurePreserving_of_tendsto hν hθ hinv
  exact ⟨IsGaussianDominated.of_tendsto hν hGD, h₀, IsReflectionPositive.of_tendsto hν hθ h₀ hRP⟩

omit [Countable S] in
/-- **Conjugate mirrors**: a symmetry `τ` of a law in `reflectionPositiveLaws C θ P` carries it to
`reflectionPositiveLaws C θ' P'` for the conjugate mirror `θ' = τ θ τ⁻¹`, when `τ` pulls the
positive half `P'` back into `P`. -/
theorem mem_reflectionPositiveLaws.conj {ν : ProbabilityMeasure (S → ℝ)}
    {θ : (S → ℝ) → S → ℝ} {P : Set S} (h : ν ∈ reflectionPositiveLaws C θ P)
    {τ : GibbsMeasure.Transformation S ℝ} (hτ : MeasurePreserving τ.toFun (ν : Measure (S → ℝ)) ν)
    {θ' : (S → ℝ) → S → ℝ} (hθ'm : Measurable θ') (hθ' : ∀ F, θ' (τ.toFun F) = τ.toFun (θ F))
    {P' : Set S} (hP : τ.sites ⁻¹' P' ⊆ P) : ν ∈ reflectionPositiveLaws C θ' P' := by
  obtain ⟨hGD, hθ, hRP⟩ := h
  refine ⟨hGD, ⟨hθ'm, ?_⟩, hRP.conj hτ hθ'm hθ' hP⟩
  have hτ' : MeasurePreserving τ.toMeasurableEquiv (ν : Measure (S → ℝ)) ν := hτ
  have hinv := hτ'.symm
  have heq : θ' = τ.toFun ∘ θ ∘ τ.toMeasurableEquiv.symm := by
    funext F
    have := hθ' (τ.toMeasurableEquiv.symm F)
    rw [show τ.toFun (τ.toMeasurableEquiv.symm F) = F from τ.toMeasurableEquiv.apply_symm_apply F]
      at this
    exact this
  rw [heq]
  exact (hτ.comp (hθ.comp hinv)).map_eq

/-- **A comparison family** for the observable `O`, translated by `v`, at the wall `(θ, P)`,
relative to the cubic laws `μC` along `L`: the folded perturbations `μ i k` (volume `i`, strength
`k`) satisfy the finite-volume properties used by [M] Proposition 10.7, Theorem
13.1 and Lemma 14.1. Every field is a property of the finite-volume laws. -/
structure IsComparisonFamily (L : Filter ℕ) (μC : ℕ → ProbabilityMeasure (S → ℝ)) (C : ℝ≥0)
    (θ : (S → ℝ) → S → ℝ) (P : Set S) (O : (S → ℝ) →ᵇ ℝ) (v : (S → ℝ) → S → ℝ)
    (Θs : Set (Function.End (S → ℝ))) (μ : ℕ → ℕ → ProbabilityMeasure (S → ℝ)) : Prop where
  continuous_shift : Continuous v
  shift_mem_closure : (v : Function.End (S → ℝ)) ∈ Submonoid.closure Θs
  continuous_of_mem : ∀ θ' ∈ Θs, Continuous θ'
  tight : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∃ s ∈ L, ∀ i ∈ s, ∀ k, ∀ σ : S,
    ∫⁻ (F : S → ℝ), ENNReal.ofReal (Real.exp |F σ|) ∂μ i k ≤ B
  gaussian : ∃ t Δ : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ Tendsto Δ atTop (𝓝 0) ∧
    ∀ β : S →₀ ℝ, ∃ K : ℝ, ∀ᶠ i in atTop, ∀ k,
      ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂μ i k ≤
        ENNReal.ofReal (Real.exp (C * normSq β + K * (t k + Δ i)))
  invariant : ∀ᶠ i in atTop, ∀ k, MeasurePreserving θ (μ i k : Measure (S → ℝ)) (μ i k)
  reflectionPositive : ∀ Λ : Finset S, (Λ : Set S) ⊆ P →
    ∀ᶠ i in atTop, ∀ k, IsReflectionPositiveOn (μ i k : Measure (S → ℝ)) θ Λ
  comparison : ∃ ε t : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ k, ∀ᶠ i in atTop, ∫ F, O (v F) ∂μC i ≤ ∫ F, O (v F) ∂μ i k + ε i / t k
  approx : ∀ θ' ∈ Θs, ∀ β : S →₀ ℝ, ∀ δ > 0, ∀ᶠ k in atTop, ∀ᶠ i in atTop,
    ‖∫ F, char β (θ' F) ∂μ i k - ∫ F, char β F ∂μ i k‖ ≤ δ

variable {L : Filter ℕ} {μC : ℕ → ProbabilityMeasure (S → ℝ)} {ν : ProbabilityMeasure (S → ℝ)}

/-- **[M] Lemma 14.1**: a comparison family for `O` gives a Gaussian dominated, `θ`-invariant,
`θ`-reflection positive law dominating the cubic limit on `O`. -/
theorem IsComparisonFamily.exists_mem_integral_le [L.NeBot] (hL : L ≤ atTop)
    (hν : Tendsto μC L (𝓝 ν)) {θ : (S → ℝ) → S → ℝ} (hθ : Continuous θ) {P : Set S}
    {O : (S → ℝ) →ᵇ ℝ} {v : (S → ℝ) → S → ℝ} {Θs : Set (Function.End (S → ℝ))}
    {μ : ℕ → ℕ → ProbabilityMeasure (S → ℝ)} (h : IsComparisonFamily L μC C θ P O v Θs μ)
    (hvν : MeasurePreserving v (ν : Measure (S → ℝ)) ν) :
    ∃ ν₀ ∈ reflectionPositiveLaws C θ P, ∫ F, O F ∂ν ≤ ∫ F, O F ∂ν₀ := by
  obtain ⟨B, hB, s, hs, htight⟩ := h.tight
  obtain ⟨t, Δ, ht, hΔ, hexp⟩ := h.gaussian
  obtain ⟨ε, t', hε, hcomp⟩ := h.comparison
  exact exists_mem_reflectionPositiveLaws_integral_le (t := t) (Δ := Δ) hL hν O
    h.continuous_shift hvν ht hΔ hε hB hs htight hexp hθ h.invariant h.reflectionPositive hcomp
    h.continuous_of_mem h.approx h.shift_mem_closure

/-- **Comparison mirrors** ([M] Theorem 14.2, the diagonal family): if for every real
trigonometric polynomial `O` there is a symmetry `v` of `ν` and a comparison family for `O`
translated by `v`, then `ν` is Gaussian dominated, `θ`-invariant and reflection positive at
`(θ, P)`. -/
theorem mem_reflectionPositiveLaws_of_isComparisonFamily [L.NeBot] (hL : L ≤ atTop)
    (hν : Tendsto μC L (𝓝 ν)) {θ : (S → ℝ) → S → ℝ} (hθ : Continuous θ) {P : Set S}
    (h : ∀ O ∈ realTrigPolynomial S, ∃ (v : (S → ℝ) → S → ℝ) (Θs : Set (Function.End (S → ℝ)))
      (μ : ℕ → ℕ → ProbabilityMeasure (S → ℝ)),
      MeasurePreserving v (ν : Measure (S → ℝ)) ν ∧ IsComparisonFamily L μC C θ P O v Θs μ) :
    ν ∈ reflectionPositiveLaws C θ P :=
  mem_reflectionPositiveLaws_of_forall_exists_le hθ fun O hO ↦ by
    obtain ⟨v, Θs, μ, hvν, hfam⟩ := h O hO
    exact hfam.exists_mem_integral_le hL hν hθ hvν

/-- `(θ', P')` is the **conjugate** of the mirror `(θ, P)` by `τ`: `θ' ∘ τ = τ ∘ θ`, and `τ` pulls
`P'` back into `P`. -/
def IsConjugateMirror (τ : GibbsMeasure.Transformation S ℝ)
    (m m' : ((S → ℝ) → S → ℝ) × Set S) : Prop :=
  Measurable m'.1 ∧ (∀ F, m'.1 (τ.toFun F) = τ.toFun (m.1 F)) ∧ τ.sites ⁻¹' m'.2 ⊆ m.2

/-- **[M] Theorem 14.2, abstract**: let torus laws `μC i → ν` along `L ≤ atTop` be eventually
Gaussian dominated on each cochain and invariant under a set `𝓖` of continuous symmetries. Let
every mirror of `𝓓` be carried by the torus laws (invariant and reflection positive eventually),
and every mirror of `𝓒` be reached by comparison families. Then `ν` is Gaussian dominated,
invariant under `𝓖`, and reflection positive, with invariance, at every mirror of `𝓓 ∪ 𝓒` and at
every conjugate of one by an element of `𝓖`. -/
theorem forall_mem_reflectionPositiveLaws [L.NeBot] (hL : L ≤ atTop) (hν : Tendsto μC L (𝓝 ν))
    (hGD : ∀ β : S →₀ ℝ, ∀ᶠ i in L, ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂μC i ≤
      ENNReal.ofReal (Real.exp (C * normSq β)))
    {𝓖 : Set (GibbsMeasure.Transformation S ℝ)} (h𝓖c : ∀ τ ∈ 𝓖, Continuous τ.toFun)
    (h𝓖 : ∀ τ ∈ 𝓖, ∀ᶠ i in L, MeasurePreserving τ.toFun (μC i : Measure (S → ℝ)) (μC i))
    {𝓓 𝓒 : Set (((S → ℝ) → S → ℝ) × Set S)} (hc : ∀ m ∈ 𝓓 ∪ 𝓒, Continuous m.1)
    (h𝓓inv : ∀ m ∈ 𝓓, ∀ᶠ i in L, MeasurePreserving m.1 (μC i : Measure (S → ℝ)) (μC i))
    (h𝓓 : ∀ m ∈ 𝓓, ∀ Λ : Finset S, (Λ : Set S) ⊆ m.2 →
      ∀ᶠ i in L, IsReflectionPositiveOn (μC i : Measure (S → ℝ)) m.1 Λ)
    (h𝓒 : ∀ m ∈ 𝓒, ∀ O ∈ realTrigPolynomial S, ∃ (v : (S → ℝ) → S → ℝ)
      (Θs : Set (Function.End (S → ℝ))) (μ : ℕ → ℕ → ProbabilityMeasure (S → ℝ)),
      MeasurePreserving v (ν : Measure (S → ℝ)) ν ∧ IsComparisonFamily L μC C m.1 m.2 O v Θs μ) :
    IsGaussianDominated C (ν : Measure (S → ℝ)) ∧
      (∀ τ ∈ 𝓖, MeasurePreserving τ.toFun (ν : Measure (S → ℝ)) ν) ∧
      (∀ m ∈ 𝓓 ∪ 𝓒, ν ∈ reflectionPositiveLaws C m.1 m.2) ∧
      ∀ m ∈ 𝓓 ∪ 𝓒, ∀ τ ∈ 𝓖, ∀ m', IsConjugateMirror τ m m' →
        ν ∈ reflectionPositiveLaws C m'.1 m'.2 := by
  have hsym : ∀ τ ∈ 𝓖, MeasurePreserving τ.toFun (ν : Measure (S → ℝ)) ν := fun τ hτ ↦
    measurePreserving_of_tendsto hν (h𝓖c τ hτ) (h𝓖 τ hτ)
  have hmem : ∀ m ∈ 𝓓 ∪ 𝓒, ν ∈ reflectionPositiveLaws C m.1 m.2 := by
    rintro m (hm | hm)
    · exact mem_reflectionPositiveLaws_of_tendsto hν hGD (hc m (Or.inl hm)) (h𝓓inv m hm)
        (h𝓓 m hm)
    · exact mem_reflectionPositiveLaws_of_isComparisonFamily hL hν (hc m (Or.inr hm)) (h𝓒 m hm)
  refine ⟨IsGaussianDominated.of_tendsto hν hGD, hsym, hmem, fun m hm τ hτ m' hm' ↦ ?_⟩
  exact mem_reflectionPositiveLaws.conj (hmem m hm) (hsym τ hτ) hm'.1 hm'.2.1 hm'.2.2

end RandomField
