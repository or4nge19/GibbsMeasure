/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.Character
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Gaussian domination of a real random field, and the compactness of dominated laws

A law `μ` on `S → ℝ` is **Gaussian dominated** with constant `C` when
`∫⁻ e^{⟨β, F⟩} dμ ≤ e^{C ‖β‖²}` for every finitely supported real cochain `β`
(`IsGaussianDominated`; `C = 1/2` is the lattice condition `(G_lat)` of [M], and
the same convention as the continuum `EuclideanField` laws). The lower integral `∫⁻` keeps the
condition meaningful for non-integrable exponentials.

## Main results

* `lintegral_le_of_tendsto`, `isClosed_setOf_lintegral_le`: for a continuous `f ≥ 0`, the laws
  with `∫⁻ f ≤ b` form a closed set of probability measures, so eventual bounds `b n → b₀` pass
  to weak limits. The proof truncates `f` at every level, as in the manuscript.
* `isTightMeasureSet_of_forall_measure_lt_abs_le`: on a countable index set, measures with a
  common coordinate tail bound tending to zero form a tight set (a product of intervals).
* `isTightMeasureSet_of_lintegral_exp_abs_le`: common bounds on `∫⁻ e^{|F σ|}` give tightness.
* `IsGaussianDominated.of_tendsto`, `isClosed_setOf_isGaussianDominated`,
  `isCompact_setOf_isGaussianDominated`: dominated laws are closed and compact for the weak
  topology, and `IsGaussianDominated.add_measure` gives their convexity ([M] Lemma 5.3, first
  assertion).

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definition 5.2,
  Lemma 5.3, Propositions 10.1, 10.2, 10.7, Lemmas 10.4–10.6, Theorems 11.8, 12.8, 13.1, Lemma
  14.1, Theorem 14.2.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

open scoped ENNReal NNReal BoundedContinuousFunction

namespace RandomField

section Closed

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

/-- The truncation `min f L` of a continuous function as a bounded continuous function, for
`f ≥ 0`. -/
noncomputable def truncate {f : Ω → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f) (L : ℕ) : Ω →ᵇ ℝ :=
  .mkOfBound ⟨fun x ↦ min (f x) L, hf.min continuous_const⟩ L fun x y ↦ by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have hx : 0 ≤ min (f x) L := le_min (hf0 x) (Nat.cast_nonneg L)
    have hy : 0 ≤ min (f y) L := le_min (hf0 y) (Nat.cast_nonneg L)
    have hx' : min (f x) L ≤ L := min_le_right _ _
    have hy' : min (f y) L ≤ L := min_le_right _ _
    rw [abs_le]
    constructor <;> linarith

theorem lintegral_ofReal_eq_iSup_truncate {f : Ω → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f)
    (μ : Measure Ω) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ =
      ⨆ L : ℕ, ∫⁻ x, ENNReal.ofReal (truncate hf hf0 L x) ∂μ := by
  rw [← lintegral_iSup]
  · refine lintegral_congr fun x ↦ ?_
    refine le_antisymm ?_ (iSup_le fun L ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨L, hL⟩ := exists_nat_ge (f x)
    exact le_iSup_of_le L (ENNReal.ofReal_le_ofReal (le_min le_rfl hL))
  · exact fun L ↦ ENNReal.measurable_ofReal.comp (truncate hf hf0 L).continuous.measurable
  · intro L L' hLL' x
    refine ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_)
    exact_mod_cast hLL'

/-- **The laws with `∫⁻ f ≤ b` are closed**, for a continuous `f ≥ 0`: the lower integral is the
supremum of the integrals of the bounded continuous truncations `min f L`. -/
theorem isClosed_setOf_lintegral_le {f : Ω → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f) (b : ℝ≥0∞) :
    IsClosed {ν : ProbabilityMeasure Ω | ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ b} := by
  have hset : {ν : ProbabilityMeasure Ω | ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ b} =
      ⋂ L : ℕ, (fun ν : ProbabilityMeasure Ω ↦ ∫ x, truncate hf hf0 L x ∂ν) ⁻¹'
        {y : ℝ | ENNReal.ofReal y ≤ b} := by
    ext ν
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, lintegral_ofReal_eq_iSup_truncate hf hf0,
      iSup_le_iff]
    refine forall_congr' fun L ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal ((truncate hf hf0 L).integrable _)]
    exact ae_of_all _ fun x ↦ le_min (hf0 x) (Nat.cast_nonneg L)
  rw [hset]
  exact isClosed_iInter fun L ↦ (isClosed_le ENNReal.continuous_ofReal continuous_const).preimage
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _)

/-- **Eventual bounds pass to weak limits**: if `∫⁻ f dμᵢ ≤ bᵢ` eventually and `bᵢ → b₀`, then
`∫⁻ f dν ≤ b₀` for the limit `ν`, for a continuous `f ≥ 0`. -/
theorem lintegral_le_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} (hμ : Tendsto μ L (𝓝 ν))
    {f : Ω → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f) {b : ι → ℝ≥0∞} {b₀ : ℝ≥0∞}
    (hb : Tendsto b L (𝓝 b₀)) (hle : ∀ᶠ i in L, ∫⁻ x, ENNReal.ofReal (f x) ∂μ i ≤ b i) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ b₀ := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
  refine (isClosed_setOf_lintegral_le hf hf0 a).mem_of_tendsto hμ ?_
  filter_upwards [hle, hb.eventually (gt_mem_nhds ha)] with i hi hi'
  exact hi.trans hi'.le

end Closed

section Tight

variable {S : Type*} [Countable S]

/-- **A common coordinate tail bound gives tightness** on a countable product of lines: if
`μ {F | r < |F σ|} ≤ b r` for every coordinate `σ` and every member `μ`, with `b r → 0`, then the
set is tight. The compact set is a product of intervals `∏ₛ [-r_σ, r_σ]`, with summable tails. -/
theorem isTightMeasureSet_of_forall_measure_lt_abs_le {M : Set (Measure (S → ℝ))}
    {b : ℝ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
    (hM : ∀ μ ∈ M, ∀ σ r, μ {F | r < |F σ|} ≤ b r) : IsTightMeasureSet M := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' S
  have hr : ∀ σ, ∃ r : ℝ, b r ≤ ε' σ := fun σ ↦
    ((hb.eventually (gt_mem_nhds (ENNReal.coe_pos.2 (hε'0 σ)))).exists).imp fun _ h ↦ h.le
  choose r hr using hr
  refine ⟨univ.pi fun σ ↦ Icc (-r σ) (r σ), isCompact_univ_pi fun σ ↦ isCompact_Icc,
    fun μ hμ ↦ ?_⟩
  have hsub : (univ.pi fun σ ↦ Icc (-r σ) (r σ))ᶜ ⊆ ⋃ σ, {F : S → ℝ | r σ < |F σ|} := by
    intro F hF
    simp only [mem_compl_iff, mem_univ_pi, mem_Icc, not_forall] at hF
    obtain ⟨σ, hσ⟩ := hF
    refine mem_iUnion.2 ⟨σ, ?_⟩
    simp only [mem_ofPred_eq]
    by_contra h
    exact hσ (abs_le.1 (not_lt.1 h))
  calc μ (univ.pi fun σ ↦ Icc (-r σ) (r σ))ᶜ ≤ μ (⋃ σ, {F : S → ℝ | r σ < |F σ|}) :=
        measure_mono hsub
    _ ≤ ∑' σ, μ {F : S → ℝ | r σ < |F σ|} := measure_iUnion_le _
    _ ≤ ∑' σ, (ε' σ : ℝ≥0∞) := ENNReal.tsum_le_tsum fun σ ↦ (hM μ hμ σ (r σ)).trans (hr σ)
    _ ≤ ε := hε'.le

omit [Countable S] in
/-- Markov's inequality for `e^{|F σ|}`: `μ {r < |F σ|} ≤ e^{-r} ∫⁻ e^{|F σ|}`. -/
theorem measure_lt_abs_le (μ : Measure (S → ℝ)) (σ : S) (r : ℝ) :
    μ {F | r < |F σ|} ≤
      ENNReal.ofReal (Real.exp (-r)) * ∫⁻ F, ENNReal.ofReal (Real.exp |F σ|) ∂μ := by
  have hmeas : AEMeasurable (fun F : S → ℝ ↦ ENNReal.ofReal (Real.exp |F σ|)) μ :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (continuous_abs.measurable.comp (measurable_pi_apply σ)))).aemeasurable
  have hM := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (Real.exp r))
  have hsub : {F : S → ℝ | r < |F σ|} ⊆
      {F | ENNReal.ofReal (Real.exp r) ≤ ENNReal.ofReal (Real.exp |F σ|)} := fun F hF ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_lt hF))
  have hexp : ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal (Real.exp r) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc μ {F | r < |F σ|}
      = ENNReal.ofReal (Real.exp (-r)) * (ENNReal.ofReal (Real.exp r) * μ {F | r < |F σ|}) := by
        rw [← mul_assoc, hexp, one_mul]
    _ ≤ _ := by
        gcongr
        calc ENNReal.ofReal (Real.exp r) * μ {F | r < |F σ|}
            ≤ ENNReal.ofReal (Real.exp r) *
              μ {F | ENNReal.ofReal (Real.exp r) ≤ ENNReal.ofReal (Real.exp |F σ|)} := by
              gcongr
          _ ≤ _ := hM

/-- **Common exponential moments of the coordinates give tightness.** -/
theorem isTightMeasureSet_of_lintegral_exp_abs_le {M : Set (Measure (S → ℝ))} {B : ℝ≥0∞}
    (hB : B ≠ ∞) (hM : ∀ μ ∈ M, ∀ σ, ∫⁻ F, ENNReal.ofReal (Real.exp |F σ|) ∂μ ≤ B) :
    IsTightMeasureSet M := by
  refine isTightMeasureSet_of_forall_measure_lt_abs_le (b := fun r ↦
    ENNReal.ofReal (Real.exp (-r)) * B) ?_ fun μ hμ σ r ↦
      (measure_lt_abs_le μ σ r).trans (by gcongr; exact hM μ hμ σ)
  have h : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-r))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero)
  simpa using ENNReal.Tendsto.mul_const h (Or.inr hB)

end Tight

section Domination

variable {S : Type*}

/-- **Gaussian domination** with constant `C`: `∫⁻ e^{⟨β, F⟩} dμ ≤ e^{C ‖β‖²}` for every finitely
supported real cochain `β`. -/
def IsGaussianDominated (C : ℝ≥0) (μ : Measure (S → ℝ)) : Prop :=
  ∀ β : S →₀ ℝ, ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂μ ≤
    ENNReal.ofReal (Real.exp (C * normSq β))

variable {C : ℝ≥0}

/-- **Chernoff bound for a linear pairing.** A Gaussian-dominated law satisfies
`μ {F | a ≤ ⟨β, F⟩} ≤ exp (C ‖β‖² - a)`. -/
theorem IsGaussianDominated.measure_le_exp_sub_of_le_pairing {μ : Measure (S → ℝ)}
    (h : IsGaussianDominated C μ) (β : S →₀ ℝ) (a : ℝ) :
    μ {F | a ≤ pairing β F} ≤ ENNReal.ofReal (Real.exp (C * normSq β - a)) := by
  have hmeas : AEMeasurable
      (fun F : S → ℝ ↦ ENNReal.ofReal (Real.exp (pairing β F))) μ :=
    (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_pairing β))).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (Real.exp a))
  have hset : {F : S → ℝ | a ≤ pairing β F} ⊆
      {F | ENNReal.ofReal (Real.exp a) ≤
        ENNReal.ofReal (Real.exp (pairing β F))} := fun F hF ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hF)
  have hcancel : ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp a) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc
    μ {F | a ≤ pairing β F} = ENNReal.ofReal (Real.exp (-a)) *
        (ENNReal.ofReal (Real.exp a) * μ {F | a ≤ pairing β F}) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-a)) *
        ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂μ := by
      gcongr
      calc
        ENNReal.ofReal (Real.exp a) * μ {F | a ≤ pairing β F} ≤
            ENNReal.ofReal (Real.exp a) *
              μ {F | ENNReal.ofReal (Real.exp a) ≤
                ENNReal.ofReal (Real.exp (pairing β F))} := by
          gcongr
        _ ≤ _ := hmarkov
    _ ≤ ENNReal.ofReal (Real.exp (-a)) *
        ENNReal.ofReal (Real.exp (C * normSq β)) := by
      gcongr
      exact h β
    _ = ENNReal.ofReal (Real.exp (C * normSq β - a)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring

/-- A Gaussian dominated law has `∫⁻ e^{|F σ|} ≤ 2 e^C`: test against `±δ_σ`. -/
theorem IsGaussianDominated.lintegral_exp_abs_le {μ : Measure (S → ℝ)}
    (h : IsGaussianDominated C μ) (σ : S) :
    ∫⁻ F, ENNReal.ofReal (Real.exp |F σ|) ∂μ ≤ 2 * ENNReal.ofReal (Real.exp C) := by
  have h1 := h (Finsupp.single σ 1)
  have h2 := h (Finsupp.single σ (-1))
  simp only [pairing_single, one_mul, normSq_single, one_pow, mul_one, neg_mul, neg_one_sq]
    at h1 h2
  calc ∫⁻ F, ENNReal.ofReal (Real.exp |F σ|) ∂μ
      ≤ ∫⁻ F, (ENNReal.ofReal (Real.exp (F σ)) + ENNReal.ofReal (Real.exp (-F σ))) ∂μ := by
        refine lintegral_mono fun F ↦ ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases abs_choice (F σ) with hF | hF <;> rw [hF] <;> linarith [Real.exp_pos (F σ),
          Real.exp_pos (-F σ)]
    _ = ∫⁻ F, ENNReal.ofReal (Real.exp (F σ)) ∂μ + ∫⁻ F, ENNReal.ofReal (Real.exp (-F σ)) ∂μ :=
        lintegral_add_left (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_pi_apply σ))) _
    _ ≤ ENNReal.ofReal (Real.exp C) + ENNReal.ofReal (Real.exp C) := add_le_add h1 h2
    _ = 2 * ENNReal.ofReal (Real.exp C) := (two_mul _).symm

/-- **[M] Lemma 5.3, tightness**: on a countable index set the Gaussian dominated laws with a
fixed constant form a tight set. -/
theorem isTightMeasureSet_setOf_isGaussianDominated [Countable S] :
    IsTightMeasureSet {μ : Measure (S → ℝ) | IsGaussianDominated C μ} :=
  isTightMeasureSet_of_lintegral_exp_abs_le (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    ENNReal.ofReal_ne_top) fun _ hμ σ ↦ IsGaussianDominated.lintegral_exp_abs_le hμ σ

variable [Countable S]

/-- **Gaussian domination passes to weak limits** of laws dominated eventually for each `β`
(on a torus only cochains whose support embeds are dominated). -/
theorem IsGaussianDominated.of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {μ : ι → ProbabilityMeasure (S → ℝ)} {ν : ProbabilityMeasure (S → ℝ)}
    (hμ : Tendsto μ L (𝓝 ν))
    (h : ∀ β : S →₀ ℝ, ∀ᶠ i in L, ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂μ i ≤
      ENNReal.ofReal (Real.exp (C * normSq β))) :
    IsGaussianDominated C (ν : Measure (S → ℝ)) := fun β ↦
  lintegral_le_of_tendsto hμ (Real.continuous_exp.comp (continuous_pairing β))
    (fun _ ↦ (Real.exp_pos _).le) tendsto_const_nhds (h β)

/-- The Gaussian dominated laws form a closed set. -/
theorem isClosed_setOf_isGaussianDominated :
    IsClosed {ν : ProbabilityMeasure (S → ℝ) | IsGaussianDominated C (ν : Measure (S → ℝ))} := by
  have : {ν : ProbabilityMeasure (S → ℝ) | IsGaussianDominated C (ν : Measure (S → ℝ))} =
      ⋂ β : S →₀ ℝ, {ν : ProbabilityMeasure (S → ℝ) |
        ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂ν ≤
          ENNReal.ofReal (Real.exp (C * normSq β))} := by
    ext ν
    simp [IsGaussianDominated]
  rw [this]
  exact isClosed_iInter fun β ↦ isClosed_setOf_lintegral_le
    (Real.continuous_exp.comp (continuous_pairing β)) (fun _ ↦ (Real.exp_pos _).le) _

/-- **[M] Lemma 5.3, compactness**: a closed set of Gaussian dominated laws is compact
(Prokhorov's theorem on the Polish space `S → ℝ`). -/
theorem isCompact_of_isClosed_of_subset {R : Set (ProbabilityMeasure (S → ℝ))}
    (hR : IsClosed R) (hRC : ∀ ν ∈ R, IsGaussianDominated C (ν : Measure (S → ℝ))) :
    IsCompact R := by
  have ht : IsTightMeasureSet {x | ∃ μ ∈ R, (μ : Measure (S → ℝ)) = x} :=
    isTightMeasureSet_setOf_isGaussianDominated.subset fun _ ⟨μ, hμ, hx⟩ ↦ hx ▸ hRC μ hμ
  simpa [hR.closure_eq] using isCompact_closure_of_isTightMeasureSet ht

theorem isCompact_setOf_isGaussianDominated :
    IsCompact {ν : ProbabilityMeasure (S → ℝ) | IsGaussianDominated C (ν : Measure (S → ℝ))} :=
  isCompact_of_isClosed_of_subset isClosed_setOf_isGaussianDominated fun _ h ↦ h

omit [Countable S] in
/-- Gaussian domination is preserved by sums of measures with weights summing to at most one;
with `smul_measure`, the dominated laws are convex. -/
theorem IsGaussianDominated.add_measure {μ ν : Measure (S → ℝ)} {a b : ℝ≥0} (hab : a + b ≤ 1)
    (hμ : IsGaussianDominated C μ) (hν : IsGaussianDominated C ν) :
    IsGaussianDominated C (a • μ + b • ν) := fun β ↦ by
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  calc a • ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂μ +
        b • ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂ν
      ≤ a • ENNReal.ofReal (Real.exp (C * normSq β)) +
        b • ENNReal.ofReal (Real.exp (C * normSq β)) := by gcongr; exacts [hμ β, hν β]
    _ = ((a + b : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (C * normSq β)) := by
        simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_add, add_mul]
    _ ≤ 1 * ENNReal.ofReal (Real.exp (C * normSq β)) := by gcongr; exact_mod_cast hab
    _ = _ := one_mul _

end Domination

end RandomField
