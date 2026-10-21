/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.Separation
public import Mathlib.Probability.Martingale.Convergence

/-!
# Reflection positivity on the whole positive half

`IsReflectionPositive μ θ P` asks `0 ≤ ∫ conj (G ∘ θ) G dμ` for the bounded observables of every
finite part of the positive half `P`. For a `θ`-invariant finite law on a countable set of sites
this extends to every square-integrable observable measurable for the whole half,
`G ∈ L²(Σ_P, μ)` ([LP1, par:side-density], the class of [LP1, Theorem A (iii)]).

## Main results

* `IsReflectionPositive.integral_conj_mul_nonneg_of_bounded`: bounded observables measurable
  for `Σ_P`. Enumerate `P` by finite sets `Λ_m`; the conditional expectations on
  `Σ_{Λ_m}` (real and imaginary parts, clamped) converge to `G` in `L¹` (Lévy's upward theorem,
  `Integrable.tendsto_eLpNorm_condExp`), and invariance controls the reflected factor.
* `IsReflectionPositive.integral_conj_mul_nonneg_of_memLp` ([LP1, par:side-density]):
  observables in `L²(Σ_P, μ)`. Clamp `G` at height `K` and let `K → ∞` by dominated convergence,
  with the integrable bound `4 ‖G ∘ θ‖ ‖G‖` (Cauchy–Schwarz and invariance).
* `integral_conj_mul_nonneg_of_mem_reflectionPositiveLaws`: the class `reflectionPositiveLaws`
  (Gaussian dominated, invariant, reflection positive) is reflection positive on `L²(Σ_P, ν)`,
  the form of [LP1, Theorem A (iii)].
* `IsReflectionPositive.integral_conj_mul_nonneg_of_memLp_comp`: the other side. For an
  involution `θ`, `G` with `G ∘ θ ∈ L²(Σ_P, μ)` has `∫ conj (G ∘ θ) G = conj (∫ conj G (G ∘ θ))`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), Theorem A (iii) and the paragraph `par:side-density` of the proof of the coordinate part.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

open scoped ENNReal NNReal ComplexOrder ComplexConjugate

namespace RandomField

variable {S E : Type*} [MeasurableSpace E] {μ : Measure (S → E)} {θ : (S → E) → S → E}

/-- A finite exhaustion of a nonempty countable set of sites, increasing. -/
theorem exists_finset_exhaustion [Countable S] {P : Set S} (hP : P.Nonempty) :
    ∃ Λ : ℕ → Finset S, Monotone Λ ∧ (∀ m, (Λ m : Set S) ⊆ P) ∧ ⋃ m, (Λ m : Set S) = P := by
  classical
  obtain ⟨f, hf⟩ := (Set.to_countable P).exists_eq_range hP
  refine ⟨fun m ↦ (Finset.range m).image f, fun m m' hmm' ↦ ?_, fun m ↦ ?_, ?_⟩
  · exact Finset.image_subset_image (Finset.range_subset_range.2 hmm')
  · intro s hs
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
    rw [hf]
    exact ⟨k, rfl⟩
  · ext s
    simp only [mem_iUnion, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
    constructor
    · rintro ⟨m, k, -, rfl⟩
      rw [hf]
      exact ⟨k, rfl⟩
    · intro hs
      rw [hf] at hs
      obtain ⟨k, rfl⟩ := hs
      exact ⟨k + 1, k, Nat.lt_succ_self k, rfl⟩

/-- The reflected forms of two observables bounded by `C` differ by at most `3 C` times their
`L¹` distance, for a `θ`-invariant law. -/
theorem norm_integral_conj_mul_sub_le [IsFiniteMeasure μ] (hθ : MeasurePreserving θ μ μ)
    {G G' : (S → E) → ℂ} (hG : Measurable G) (hG' : Measurable G') {C : ℝ}
    (hC : ∀ F, ‖G F‖ ≤ C) (hC' : ∀ F, ‖G' F‖ ≤ 2 * C) :
    ‖∫ F, conj (G (θ F)) * G F ∂μ - ∫ F, conj (G' (θ F)) * G' F ∂μ‖ ≤
      3 * C * ∫ F, ‖G F - G' F‖ ∂μ := by
  have hθm := hθ.measurable
  have hIG := integrable_conj_comp_mul (μ := μ) hθm hG hC
  have hIG' := integrable_conj_comp_mul (μ := μ) hθm hG' hC'
  have hd₁ : Integrable (fun F ↦ ‖G F - G' F‖) μ :=
    .of_bound (hG.sub hG').norm.aestronglyMeasurable (C + 2 * C) (ae_of_all _ fun F ↦ by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hC F) (hC' F)))
  have hd₂ : Integrable (fun F ↦ ‖G (θ F) - G' (θ F)‖) μ := hθ.integrable_comp_of_integrable hd₁
  have hdθ : ∫ F, ‖G (θ F) - G' (θ F)‖ ∂μ = ∫ F, ‖G F - G' F‖ ∂μ := by
    have := integral_map (μ := μ) hθm.aemeasurable (f := fun F ↦ ‖G F - G' F‖)
      (by rw [hθ.map_eq]; exact (hG.sub hG').norm.aestronglyMeasurable)
    rw [hθ.map_eq] at this
    exact this.symm
  calc ‖∫ F, conj (G (θ F)) * G F ∂μ - ∫ F, conj (G' (θ F)) * G' F ∂μ‖
      = ‖∫ F, (conj (G (θ F)) * G F - conj (G' (θ F)) * G' F) ∂μ‖ := by
        rw [integral_sub hIG hIG']
    _ ≤ ∫ F, ‖conj (G (θ F)) * G F - conj (G' (θ F)) * G' F‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ F, (C * ‖G (θ F) - G' (θ F)‖ + 2 * C * ‖G F - G' F‖) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((hd₂.const_mul C).add (hd₁.const_mul (2 * C))) (ae_of_all _ fun F ↦ ?_)
        refine (norm_conj_mul_sub_conj_mul_le _ _ _ _).trans ?_
        have h1 := norm_nonneg (G (θ F) - G' (θ F))
        nlinarith [hC F, hC' (θ F), norm_nonneg (G F - G' F)]
    _ = 3 * C * ∫ F, ‖G F - G' F‖ ∂μ := by
        rw [integral_add (hd₂.const_mul C) (hd₁.const_mul (2 * C)), integral_const_mul,
          integral_const_mul, hdθ]
        ring

/-- **Bounded observables of the whole positive half**: for a `θ`-invariant finite law on a
countable set of sites, reflection positivity on the finite parts of `P` gives
`0 ≤ ∫ conj (G ∘ θ) G` for every bounded `G` measurable for `Σ_P`. -/
theorem IsReflectionPositive.integral_conj_mul_nonneg_of_bounded [Countable S]
    [IsFiniteMeasure μ] (hθ : MeasurePreserving θ μ μ) {P : Set S}
    (h : IsReflectionPositive μ θ P) {G : (S → E) → ℂ} (hG : Measurable[cylinderEvents P] G)
    {C : ℝ} (hC : ∀ F, ‖G F‖ ≤ C) : 0 ≤ ∫ F, conj (G (θ F)) * G F ∂μ := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · exact h ∅ (by simp) G (by rwa [Finset.coe_empty]) ⟨C, hC⟩
  replace hC : ∀ F, ‖G F‖ ≤ max C 0 := fun F ↦ (hC F).trans (le_max_left _ _)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  generalize max C 0 = C at hC hC0
  have hGm : Measurable G := hG.mono cylinderEvents_le_pi le_rfl
  obtain ⟨Λ, hmono, hsub, hunion⟩ := exists_finset_exhaustion hP
  let ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (S → E)) :=
    ⟨fun m ↦ cylinderEvents (Λ m : Set S), fun m m' h ↦ cylinderEvents_mono (hmono h),
      fun _ ↦ cylinderEvents_le_pi⟩
  have hsup : ⨆ m, ℱ m = cylinderEvents P := by
    rw [← hunion, cylinderEvents_iUnion]
  set u : (S → E) → ℝ := fun F ↦ (G F).re
  set v : (S → E) → ℝ := fun F ↦ (G F).im
  have hu : Measurable[cylinderEvents P] u := Complex.measurable_re.comp hG
  have hv : Measurable[cylinderEvents P] v := Complex.measurable_im.comp hG
  have hub : ∀ F, ‖u F‖ ≤ C := fun F ↦ (Complex.abs_re_le_norm _).trans (hC F)
  have hvb : ∀ F, ‖v F‖ ≤ C := fun F ↦ (Complex.abs_im_le_norm _).trans (hC F)
  have hui : Integrable u μ := .of_bound (hu.mono cylinderEvents_le_pi le_rfl).aestronglyMeasurable
    C (ae_of_all _ hub)
  have hvi : Integrable v μ := .of_bound (hv.mono cylinderEvents_le_pi le_rfl).aestronglyMeasurable
    C (ae_of_all _ hvb)
  have hu' := hui.tendsto_eLpNorm_condExp (ℱ := ℱ) (by rw [hsup]; exact hu.stronglyMeasurable)
  have hv' := hvi.tendsto_eLpNorm_condExp (ℱ := ℱ) (by rw [hsup]; exact hv.stronglyMeasurable)
  -- the clamped conditional expectations
  set G' : ℕ → (S → E) → ℂ := fun m F ↦
    clampC C ((μ[u | ℱ m] F : ℂ) + (μ[v | ℱ m] F : ℂ) * Complex.I)
  have hG'm : ∀ m, Measurable[cylinderEvents (Λ m : Set S)] (G' m) := fun m ↦
    (continuous_clampC C).measurable.comp
      ((Complex.measurable_ofReal.comp (stronglyMeasurable_condExp (m := ℱ m)).measurable).add
        ((Complex.measurable_ofReal.comp
          (stronglyMeasurable_condExp (m := ℱ m)).measurable).mul_const _))
  have hG'b : ∀ m F, ‖G' m F‖ ≤ 2 * C := fun m F ↦ norm_clampC_le hC0 _
  have hpos : ∀ m, 0 ≤ ∫ F, conj (G' m (θ F)) * G' m F ∂μ := fun m ↦
    h (Λ m) (hsub m) (G' m) (hG'm m) ⟨2 * C, hG'b m⟩
  have hdist : ∀ m, ∫ F, ‖G F - G' m F‖ ∂μ ≤
      2 * (∫ F, ‖μ[u | ℱ m] F - u F‖ ∂μ + ∫ F, ‖μ[v | ℱ m] F - v F‖ ∂μ) := fun m ↦ by
    have hcu : Integrable (μ[u | ℱ m]) μ := integrable_condExp
    have hcv : Integrable (μ[v | ℱ m]) μ := integrable_condExp
    rw [← integral_add (f := fun F ↦ ‖μ[u | ℱ m] F - u F‖) (g := fun F ↦ ‖μ[v | ℱ m] F - v F‖)
      (hcu.sub hui).norm (hcv.sub hvi).norm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (((hcu.sub hui).norm.add (hcv.sub hvi).norm).const_mul 2) (ae_of_all _ fun F ↦ ?_)
    have h1 := norm_clampC_sub_le (hC F) ((μ[u | ℱ m] F : ℂ) + (μ[v | ℱ m] F : ℂ) * Complex.I)
    rw [norm_sub_rev] at h1
    refine h1.trans ?_
    have hz : (μ[u | ℱ m] F : ℂ) + (μ[v | ℱ m] F : ℂ) * Complex.I - G F =
        ((μ[u | ℱ m] F - u F : ℝ) : ℂ) + ((μ[v | ℱ m] F - v F : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [u, v]
    rw [hz]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) zero_le_two
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
  -- the `L¹` errors tend to zero
  have hL1 : ∀ {w : (S → E) → ℝ}, Integrable w μ →
      Tendsto (fun n ↦ eLpNorm (μ[w | ℱ n] - w) 1 μ) atTop (𝓝 0) →
      Tendsto (fun n ↦ ∫ F, ‖μ[w | ℱ n] F - w F‖ ∂μ) atTop (𝓝 0) := fun {w} hw hlim ↦ by
    have : ∀ n, ∫ F, ‖μ[w | ℱ n] F - w F‖ ∂μ = (eLpNorm (μ[w | ℱ n] - w) 1 μ).toReal :=
      fun n ↦ by
        have hae : AEStronglyMeasurable (μ[w | ℱ n] - w) μ :=
          (integrable_condExp.sub hw).aestronglyMeasurable
        change ∫ F, ‖(μ[w | ℱ n] - w) F‖ ∂μ = _
        rw [integral_norm_eq_lintegral_enorm hae, eLpNorm_one_eq_lintegral_enorm hae]
    simp_rw [this]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have hlimu := hL1 hui hu'
  have hlimv := hL1 hvi hv'
  refine Complex.nonneg_of_forall_exists_nonneg_norm_sub_le fun ε hε ↦ ?_
  have hev := ((hlimu.add hlimv).const_mul (6 * C)).eventually
    (Iio_mem_nhds (show 6 * C * (0 + 0) < ε by simpa using hε))
  obtain ⟨m, hm⟩ := hev.exists
  refine ⟨_, hpos m, ?_⟩
  refine (norm_integral_conj_mul_sub_le hθ hGm (hG'm m |>.mono cylinderEvents_le_pi le_rfl) hC
    (hG'b m)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hdist m) (by positivity)).trans ?_
  have := hm.le
  linarith

/-- **[LP1, par:side-density]: reflection positivity on `L²(Σ_P, μ)`**. For a `θ`-invariant
finite law on a countable set of sites, reflection positivity on the bounded observables of the
finite parts of `P` gives `0 ≤ ∫ conj (G ∘ θ) G dμ` for every square-integrable `G` measurable for
the coordinates in `P`. -/
theorem IsReflectionPositive.integral_conj_mul_nonneg_of_memLp [Countable S] [IsFiniteMeasure μ]
    (hθ : MeasurePreserving θ μ μ) {P : Set S} (h : IsReflectionPositive μ θ P)
    {G : (S → E) → ℂ} (hG : Measurable[cylinderEvents P] G) (hG2 : MemLp G 2 μ) :
    0 ≤ ∫ F, conj (G (θ F)) * G F ∂μ := by
  have hθm := hθ.measurable
  have hGm : Measurable G := hG.mono cylinderEvents_le_pi le_rfl
  set G' : ℕ → (S → E) → ℂ := fun K F ↦ clampC K (G F)
  have hpos : ∀ K : ℕ, 0 ≤ ∫ F, conj (G' K (θ F)) * G' K F ∂μ := fun K ↦
    h.integral_conj_mul_nonneg_of_bounded hθ ((continuous_clampC _).measurable.comp hG)
      (fun F ↦ norm_clampC_le (Nat.cast_nonneg K) (G F))
  have hle : ∀ (K : ℕ) (z : ℂ), ‖clampC K z‖ ≤ 2 * ‖z‖ := fun K z ↦ by
    simpa using norm_clampC_sub_le (C := K) (w := 0) (by simp) z
  have heq : ∀ z : ℂ, ∀ᶠ K : ℕ in atTop, clampC K z = z := fun z ↦ by
    filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with K hK
    have := norm_clampC_sub_le (C := K) (w := z) ((Nat.le_ceil _).trans (by exact_mod_cast hK)) z
    simpa [sub_eq_zero] using this
  have hbound : Integrable (fun F ↦ 4 * (‖G (θ F)‖ * ‖G F‖)) μ :=
    (((hG2.comp_measurePreserving hθ).norm.integrable_mul hG2.norm (p := 2) (q := 2))).const_mul 4
  have hlim : Tendsto (fun K : ℕ ↦ ∫ F, conj (G' K (θ F)) * G' K F ∂μ) atTop
      (𝓝 (∫ F, conj (G (θ F)) * G F ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun F ↦ 4 * (‖G (θ F)‖ * ‖G F‖))
      (fun K ↦ ((Complex.continuous_conj.measurable.comp
        (((continuous_clampC _).measurable.comp hGm).comp hθm)).mul
          ((continuous_clampC _).measurable.comp hGm)).aestronglyMeasurable) hbound
      (fun K ↦ ae_of_all _ fun F ↦ ?_) (ae_of_all _ fun F ↦ ?_)
    · rw [norm_mul, Complex.norm_conj]
      have h1 := hle K (G (θ F))
      have h2 := hle K (G F)
      have := norm_nonneg (G' K F)
      nlinarith [norm_nonneg (G (θ F)), norm_nonneg (G F)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [heq (G (θ F)), heq (G F)] with K h1 h2
      simp only [G', h1, h2]
  exact isClosed_Ici.mem_of_tendsto hlim (Eventually.of_forall hpos)

/-- **The other side** ([LP1, par:side-density]): for an involution `θ`, the reflected form of `G`
is the conjugate of that of `G ∘ θ`, so `0 ≤ ∫ conj (G ∘ θ) G dμ` whenever `G ∘ θ ∈ L²(Σ_P, μ)`. -/
theorem IsReflectionPositive.integral_conj_mul_nonneg_of_memLp_comp [Countable S]
    [IsFiniteMeasure μ] (hθ : MeasurePreserving θ μ μ) (hθθ : ∀ F, θ (θ F) = F) {P : Set S}
    (h : IsReflectionPositive μ θ P) {G : (S → E) → ℂ}
    (hG : Measurable[cylinderEvents P] (fun F ↦ G (θ F))) (hG2 : MemLp G 2 μ) :
    0 ≤ ∫ F, conj (G (θ F)) * G F ∂μ := by
  have h' := h.integral_conj_mul_nonneg_of_memLp hθ hG (hG2.comp_measurePreserving hθ)
  simp only [hθθ] at h'
  have hconj : ∫ F, conj (G F) * G (θ F) ∂μ = conj (∫ F, conj (G (θ F)) * G F ∂μ) := by
    rw [← integral_conj]
    congr 1
    funext F
    simp [mul_comm]
  rw [hconj, Complex.nonneg_iff] at h'
  obtain ⟨h1, h2⟩ := h'
  simp only [Complex.conj_re, Complex.conj_im] at h1 h2
  exact Complex.nonneg_iff.2 ⟨h1, by linarith⟩

/-- **[LP1, Theorem A (iii)], the reflection-positive class**: a law of the class
`reflectionPositiveLaws C θ P` (Gaussian dominated, `θ`-invariant, reflection positive on the
finite parts of `P`) has `0 ≤ ∫ conj (A ∘ θ) A dν` for every `A ∈ L²(Σ_P, ν)`. -/
theorem integral_conj_mul_nonneg_of_mem_reflectionPositiveLaws [Countable S] {C : ℝ≥0}
    {θ : (S → ℝ) → S → ℝ} {P : Set S} {ν : ProbabilityMeasure (S → ℝ)}
    (hν : ν ∈ reflectionPositiveLaws C θ P) {A : (S → ℝ) → ℂ}
    (hA : Measurable[cylinderEvents P] A) (hA2 : MemLp A 2 (ν : Measure (S → ℝ))) :
    0 ≤ ∫ F, conj (A (θ F)) * A F ∂(ν : Measure (S → ℝ)) :=
  hν.2.2.integral_conj_mul_nonneg_of_memLp hν.2.1 hA hA2

end RandomField
