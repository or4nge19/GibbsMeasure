/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.Separation
public import GibbsMeasure.Specification.ApproximateReflection
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Comparison states: iterated limits of folded perturbations

A reflection that is not a symmetry of a torus law can still be reached in infinite volume: the
cubic-torus law of a lattice field is compared, observable by observable, with laws perturbed by a
folded source on tori adapted to the reflection, and the perturbation is removed after the volume
limit. This file owns the measure-theoretic part of that argument ([M] §§10, 13
and Lemma 14.1), for general laws; the finite-volume inputs are hypotheses on the torus laws.

## Main results

* `integral_le_integral_tilted_add_log_div` ([LP1, prop:fold-any-side], normalized comparison for
  arbitrary sides): if a law `μC` is invariant under translations `τ j` (`A` copies), a law `μD`
  under wall reflections `g l` (`B` copies), the folded source `∑ₗ O ∘ g l` is wall invariant,
  and the chessboard inequality `∫ e^{t ∑ O ∘ τ j} dμC ≤ ρ (∫ e^{t ∑ O ∘ g l} dμD)^{A/B}` holds,
  then `∫ O dμC ≤ ∫ O dμ^t + log ρ / (t A)` for the perturbed law `μ^t = μD.tilted (t ∑ O ∘ g l)`.
  Two Jensen inequalities, one on each side. The case `A = B`
  (`integral_le_integral_tilted_add_log_div_of_card_eq`) is [LP1, prop:slab-finite-fold] ([M]
  Proposition 10.1), where the original side is divisible; `RandomField.AnySide` supplies `ρ` and
  the error `|Q| Δ'(n, m, h) / t` for arbitrary sides.
* `lintegral_tilted_le_of_chessboard` ([M] Lemmas 10.4–10.6, the reduction): a chessboard bound
  on the perturbed law and a cross-frame bound on the unperturbed one give the domination of local
  exponentials, `∫⁻ G dμ^t ≤ e^{c + (2M + log ρ)/m}`.
* `IsIteratedLimit`: limits along a nontrivial filter in the volume for every perturbation
  strength, then along a nontrivial filter in the strength; `exists_isIteratedLimit` (Prokhorov,
  and one ultrafilter for all strengths, so no diagonal extraction).
* `IsIteratedLimit.measurePreserving`, `IsIteratedLimit.isReflectionPositive`,
  `IsIteratedLimit.isGaussianDominated`, `IsIteratedLimit.integral_le`: invariance, reflection
  positivity at the walls, Gaussian domination (the extensive errors vanish in the volume limit and
  the perturbation in the strength limit) and the comparison `ν(O) ≤ ν₀(O)` pass to iterated
  limits ([M] Proposition 10.7).
* `IsIteratedLimit.measurePreserving_of_forall_char` ([M] Theorem 13.1, abstract): approximate
  invariance on characters in the ordered limit gives exact invariance of the iterated limit;
  `measurePreserving_of_mem_closure` composes such invariances (two link-plane
  reflections give a translation).
* `exists_mem_reflectionPositiveLaws_integral_le` ([M] Lemma 14.1, abstract): the cubic limit `ν`
  is dominated on `O` by a Gaussian dominated law that is invariant and reflection positive at the
  wall, once `O` is translated into a cell by a symmetry of `ν` reached by the approximate
  invariances.
* `reflectionDefect_integral`: for a functional extending integration, the reflection defect of a
  bosonic observable is the non-invariance of the law, so the approximate reflection identity of
  `ApproximateReflection` is the approximate invariance used here.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definition 5.2,
  Lemma 5.3, Propositions 10.1, 10.2, 10.7, Lemmas 10.4–10.6, Theorems 11.8, 12.8, 13.1, Lemma
  14.1, Theorem 14.2.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

open scoped ENNReal NNReal BoundedContinuousFunction ComplexConjugate

namespace RandomField

/-! ### The normalized comparison -/

section Comparison

variable {Ω : Type*} [MeasurableSpace Ω]

theorem integrable_of_measurable_of_abs_le {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

/-- **Jensen's inequality for the exponential**: `∫ f dμ ≤ log ∫ e^f dμ` for a bounded measurable
`f` and a probability measure `μ`. -/
theorem integral_le_log_integral_exp {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂μ ≤ Real.log (∫ x, Real.exp (f x) ∂μ) := by
  have hexp : ∀ x, |Real.exp (f x)| ≤ Real.exp C := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (le_of_abs_le (hC x))
  have hint := integrable_of_measurable_of_abs_le (μ := μ) hf hC
  have hint' := integrable_of_measurable_of_abs_le (μ := μ) (Real.measurable_exp.comp hf) hexp
  rw [Real.le_log_iff_exp_le (integral_exp_pos hint')]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hint hint'

/-- **Jensen's inequality for an exponential tilt**: `log ∫ e^f dμ ≤ ∫ f d(μ.tilted f)`. -/
theorem log_integral_exp_le_integral_tilted {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Real.log (∫ x, Real.exp (f x) ∂μ) ≤ ∫ x, f x ∂(μ.tilted f) := by
  have hexp : ∀ x, |Real.exp (f x)| ≤ Real.exp C := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (le_of_abs_le (hC x))
  have hint' := integrable_of_measurable_of_abs_le (μ := μ) (Real.measurable_exp.comp hf) hexp
  have hZ := integral_exp_pos (μ := μ) hint'
  have := isProbabilityMeasure_tilted hint'
  have hneg : ∀ x, |-f x| ≤ C := fun x ↦ by rw [abs_neg]; exact hC x
  have hJ := integral_le_log_integral_exp (μ := μ.tilted f) hf.neg hneg
  have hval : ∫ x, Real.exp (-f x) ∂(μ.tilted f) = (∫ x, Real.exp (f x) ∂μ)⁻¹ := by
    rw [integral_exp_tilted]
    simp
  simp only [Pi.neg_apply] at hJ
  rw [hval, Real.log_inv, integral_neg] at hJ
  linarith

/-- **Copies by measure-preserving maps have the same integral**:
`∫ ∑ⱼ O ∘ h j dμ = card ζ · ∫ O dμ`. -/
theorem integral_sum_comp_eq {ζ : Type*} [Fintype ζ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {O : Ω → ℝ} (hO : Measurable O) {c : ℝ} (hc : ∀ x, |O x| ≤ c) {h : ζ → Ω → Ω}
    (hh : ∀ j, MeasurePreserving (h j) μ μ) :
    ∫ x, ∑ j, O (h j x) ∂μ = (Fintype.card ζ : ℝ) * ∫ x, O x ∂μ := by
  have hOint : Integrable O μ := integrable_of_measurable_of_abs_le hO hc
  rw [integral_finsetSum (f := fun j x ↦ O (h j x)) _ fun j _ ↦
    (hh j).integrable_comp_of_integrable hOint]
  have : ∀ j, ∫ x, O (h j x) ∂μ = ∫ x, O x ∂μ := fun j ↦ by
    rw [← integral_map (hh j).measurable.aemeasurable hO.aestronglyMeasurable, (hh j).map_eq]
  simp [this]

/-- **The normalized comparison with unequal numbers of copies** ([LP1, prop:fold-any-side], the
Jensen–chessboard–convexity step; [LP1, prop:slab-finite-fold] and [M] Proposition 10.1 are the
case of equal numbers of copies). `μC` is invariant under the translations `τ j`, `j : ι`, carrying
`O` to `A = card ι` unfolded copies; `μD` is invariant under the wall elements `g l`, `l : κ`,
carrying `O` to `B = card κ` folded copies, whose sum is invariant under every `g l`. If the
chessboard comparison bounds the unfolded exponential by `ρ` times the `A/B`-th power of the folded
one, then `∫ O dμC ≤ ∫ O dμ^t + log ρ / (t A)` for the perturbed law `μ^t`. -/
theorem integral_le_integral_tilted_add_log_div {μC μD : Measure Ω} [IsProbabilityMeasure μC]
    [IsProbabilityMeasure μD] {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {O : Ω → ℝ} (hO : Measurable O) {c : ℝ} (hc : ∀ x, |O x| ≤ c) {τ : ι → Ω → Ω}
    {g : κ → Ω → Ω} (hτ : ∀ j, MeasurePreserving (τ j) μC μC)
    (hg : ∀ l, MeasurePreserving (g l) μD μD)
    (hfold : ∀ j x, ∑ l, O (g l (g j x)) = ∑ l, O (g l x)) {t : ℝ} (ht : 0 < t) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hchess : ∫ x, Real.exp (t * ∑ j, O (τ j x)) ∂μC ≤
      ρ * (∫ x, Real.exp (t * ∑ l, O (g l x)) ∂μD) ^
        ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ))) :
    ∫ x, O x ∂μC ≤
      ∫ x, O x ∂(μD.tilted fun x ↦ t * ∑ l, O (g l x)) +
        Real.log ρ / (t * (Fintype.card ι : ℝ)) := by
  set A : ℝ := (Fintype.card ι : ℝ)
  set B : ℝ := (Fintype.card κ : ℝ)
  have hA : 0 < A := Nat.cast_pos.2 Fintype.card_pos
  have hB : 0 < B := Nat.cast_pos.2 Fintype.card_pos
  set f : Ω → ℝ := fun x ↦ t * ∑ l, O (g l x)
  have hfm : Measurable f :=
    (Finset.measurable_sum _ fun l _ ↦ hO.comp (hg l).measurable).const_mul t
  have hfb : ∀ x, |f x| ≤ t * (B * c) := fun x ↦ by
    simp only [f, abs_mul, abs_of_pos ht]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) ht.le
    calc ∑ l, |O (g l x)| ≤ ∑ _l : κ, c := Finset.sum_le_sum fun l _ ↦ hc _
      _ = B * c := by simp [B]
  set fC : Ω → ℝ := fun x ↦ t * ∑ j, O (τ j x)
  have hfCm : Measurable fC :=
    (Finset.measurable_sum _ fun j _ ↦ hO.comp (hτ j).measurable).const_mul t
  have hfCb : ∀ x, |fC x| ≤ t * (A * c) := fun x ↦ by
    simp only [fC, abs_mul, abs_of_pos ht]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) ht.le
    calc ∑ j, |O (τ j x)| ≤ ∑ _j : ι, c := Finset.sum_le_sum fun j _ ↦ hc _
      _ = A * c := by simp [A]
  -- the perturbed law is wall invariant
  have hexpf : Integrable (fun x ↦ Real.exp (f x)) μD :=
    integrable_of_measurable_of_abs_le (Real.measurable_exp.comp hfm) fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (le_of_abs_le (hfb x))
  have := isProbabilityMeasure_tilted hexpf
  have hgt : ∀ l, MeasurePreserving (g l) (μD.tilted f) (μD.tilted f) := fun l ↦
    (hg l).tilted hfm fun x ↦ by simp only [f, hfold]
  have hJC := integral_le_log_integral_exp (μ := μC) hfCm hfCb
  have hJD := log_integral_exp_le_integral_tilted (μ := μD) hfm hfb
  have hfC : ∫ x, fC x ∂μC = t * (A * ∫ x, O x ∂μC) := by
    simp only [fC]
    rw [integral_const_mul, integral_sum_comp_eq hO hc hτ]
  have hfD : ∫ x, f x ∂(μD.tilted f) = t * (B * ∫ x, O x ∂(μD.tilted f)) := by
    simp only [f]
    rw [integral_const_mul, integral_sum_comp_eq hO hc hgt]
  have hexpC : Integrable (fun x ↦ Real.exp (fC x)) μC :=
    integrable_of_measurable_of_abs_le (Real.measurable_exp.comp hfCm) fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (le_of_abs_le (hfCb x))
  have hZD := integral_exp_pos hexpf
  have hlog : Real.log (∫ x, Real.exp (fC x) ∂μC) ≤
      Real.log ρ + A / B * Real.log (∫ x, Real.exp (f x) ∂μD) := by
    rw [← Real.log_rpow hZD, ← Real.log_mul hρ.ne' (Real.rpow_pos_of_pos hZD _).ne']
    exact Real.log_le_log (integral_exp_pos hexpC) hchess
  have hAB : A / B * (t * (B * ∫ x, O x ∂(μD.tilted f))) =
      t * A * ∫ x, O x ∂(μD.tilted f) := by
    field_simp
  have hmain : t * A * ∫ x, O x ∂μC ≤ t * A * ∫ x, O x ∂(μD.tilted f) + Real.log ρ := by
    have h1 : A / B * Real.log (∫ x, Real.exp (f x) ∂μD) ≤
        A / B * (t * (B * ∫ x, O x ∂(μD.tilted f))) :=
      mul_le_mul_of_nonneg_left (hfD ▸ hJD) (div_nonneg hA.le hB.le)
    nlinarith [hJC, hlog, hfC, h1, hAB]
  have htA : 0 < t * A := mul_pos ht hA
  have : ∫ x, O x ∂μC - ∫ x, O x ∂(μD.tilted f) ≤ Real.log ρ / (t * A) := by
    rw [le_div_iff₀ htA]
    nlinarith [hmain]
  linarith

/-- **Equal numbers of copies** ([LP1, prop:slab-finite-fold]; [M] Proposition 10.1): the
comparison of `integral_le_integral_tilted_add_log_div` when the chessboard comparison is between
the same number of unfolded and folded copies. -/
theorem integral_le_integral_tilted_add_log_div_of_card_eq {μC μD : Measure Ω}
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μD] {ι : Type*} [Fintype ι] [Nonempty ι]
    {O : Ω → ℝ} (hO : Measurable O) {c : ℝ} (hc : ∀ x, |O x| ≤ c) {τ g : ι → Ω → Ω}
    (hτ : ∀ j, MeasurePreserving (τ j) μC μC) (hg : ∀ j, MeasurePreserving (g j) μD μD)
    (hfold : ∀ j x, ∑ l, O (g l (g j x)) = ∑ l, O (g l x)) {t : ℝ} (ht : 0 < t) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hchess : ∫ x, Real.exp (t * ∑ j, O (τ j x)) ∂μC ≤ ρ * ∫ x, Real.exp (t * ∑ j, O (g j x)) ∂μD) :
    ∫ x, O x ∂μC ≤
      ∫ x, O x ∂(μD.tilted fun x ↦ t * ∑ j, O (g j x)) +
        Real.log ρ / (t * (Fintype.card ι : ℝ)) := by
  refine integral_le_integral_tilted_add_log_div hO hc hτ hg hfold ht hρ ?_
  have hA : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rwa [div_self hA, Real.rpow_one]

/-- A tilt by a function bounded by `M` multiplies lower integrals by at most `e^{2M}`. -/
theorem lintegral_tilted_le {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (g : Ω → ℝ≥0∞) :
    ∫⁻ x, g x ∂(μ.tilted f) ≤ ENNReal.ofReal (Real.exp (2 * M)) * ∫⁻ x, g x ∂μ := by
  have hexp : ∀ x, |Real.exp (f x)| ≤ Real.exp M := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (le_of_abs_le (hM x))
  have hint := integrable_of_measurable_of_abs_le (μ := μ) (Real.measurable_exp.comp hf) hexp
  have hZ : Real.exp (-M) ≤ ∫ x, Real.exp (f x) ∂μ := by
    have : ∫ _x, Real.exp (-M) ∂μ ≤ ∫ x, Real.exp (f x) ∂μ :=
      integral_mono (integrable_const _) hint fun x ↦ Real.exp_le_exp.2 (by
        have := hM x
        rw [abs_le] at this
        linarith)
    simpa using this
  rw [lintegral_tilted, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ mul_le_mul_left ?_ _
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ ((Real.exp_pos _).trans_le hZ)]
  calc Real.exp (f x) ≤ Real.exp M := Real.exp_le_exp.2 (le_of_abs_le (hM x))
    _ = Real.exp (2 * M) * Real.exp (-M) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (2 * M) * ∫ x, Real.exp (f x) ∂μ :=
        mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le

/-- **[M] Lemmas 10.4–10.6, the reduction to the chessboard and Gaussian domination**: if the
chessboard estimate on the perturbed law gives `(∫⁻ G dμ^t)^m ≤ ∫⁻ H dμ^t` (`H` the fold of `m`
copies of `G`), the source `f` is bounded by `M`, and the cross-frame comparison with Gaussian
domination bounds `∫⁻ H dμ ≤ e^{m c} ρ`, then `∫⁻ G dμ^t ≤ e^{c + (2M + log ρ)/m}`. With
`c = ‖β‖²/2`, `M = t |O|₁ V/|Q|`, `m = V/(|Q| k³)` and `log ρ ≤ V Δ` this is the bound
`e^{‖β‖²/2} e^{2t|O|₁k³ + |Q|k³Δ}` of the folded perturbation. -/
theorem lintegral_tilted_le_of_chessboard {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) {G H : Ω → ℝ≥0∞} {m : ℕ}
    (hm : 0 < m) (hchess : (∫⁻ x, G x ∂(μ.tilted f)) ^ m ≤ ∫⁻ x, H x ∂(μ.tilted f)) {c ρ : ℝ}
    (hρ : 0 < ρ) (hcross : ∫⁻ x, H x ∂μ ≤ ENNReal.ofReal (Real.exp (m * c) * ρ)) :
    ∫⁻ x, G x ∂(μ.tilted f) ≤ ENNReal.ofReal (Real.exp (c + (2 * M + Real.log ρ) / m)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hbound : (∫⁻ x, G x ∂(μ.tilted f)) ^ m ≤
      ENNReal.ofReal (Real.exp (c + (2 * M + Real.log ρ) / m)) ^ m := by
    refine hchess.trans ((lintegral_tilted_le hf hM H).trans ?_)
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    calc ENNReal.ofReal (Real.exp (2 * M)) * ∫⁻ x, H x ∂μ
        ≤ ENNReal.ofReal (Real.exp (2 * M)) * ENNReal.ofReal (Real.exp (m * c) * ρ) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (↑m * (c + (2 * M + Real.log ρ) / ↑m))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          rw [mul_add, mul_div_cancel₀ _ hm', Real.exp_add, Real.exp_add, Real.exp_log hρ]
          ring
  have h := ENNReal.rpow_le_rpow hbound (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
  rwa [ENNReal.pow_rpow_inv_natCast hm.ne', ENNReal.pow_rpow_inv_natCast hm.ne'] at h

end Comparison

/-! ### Iterated limits -/

section IteratedLimit

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

/-- **Iterated limit** of doubly indexed laws `μ i k` (volume `i`, perturbation strength `k`)
relative to a filter `L` of volumes: there are nontrivial filters `𝒰 ≤ L ⊓ atTop` and `𝒱 ≤ atTop`
on `ℕ` and laws `ν k` with `μ i k → ν k` along `𝒰` for every `k`, and `ν k → ν₀` along `𝒱`. A
comparison state is an iterated limit of folded perturbations. -/
def IsIteratedLimit (L : Filter ℕ) (μ : ℕ → ℕ → ProbabilityMeasure Ω)
    (ν₀ : ProbabilityMeasure Ω) : Prop :=
  ∃ (𝒰 𝒱 : Filter ℕ) (ν : ℕ → ProbabilityMeasure Ω), 𝒰.NeBot ∧ 𝒱.NeBot ∧ 𝒰 ≤ L ∧
    𝒰 ≤ atTop ∧ 𝒱 ≤ atTop ∧ (∀ k, Tendsto (fun i ↦ μ i k) 𝒰 (𝓝 (ν k))) ∧ Tendsto ν 𝒱 (𝓝 ν₀)

/-- **Comparison states exist** ([M] Proposition 10.7, existence): if the laws `μ i k`, `i` in a
set of `L`, `k` arbitrary, form a tight set, there is an iterated limit. One ultrafilter in the
volume serves all strengths at once (Prokhorov's theorem gives a compact closure). -/
theorem exists_isIteratedLimit [T2Space Ω] [BorelSpace Ω] {L : Filter ℕ} [L.NeBot]
    (hL : L ≤ atTop) {μ : ℕ → ℕ → ProbabilityMeasure Ω} {s : Set ℕ} (hs : s ∈ L)
    (ht : IsTightMeasureSet {x | ∃ i ∈ s, ∃ k, (μ i k : Measure Ω) = x}) :
    ∃ ν₀, IsIteratedLimit L μ ν₀ := by
  set T : Set (ProbabilityMeasure Ω) := {ρ | ∃ i ∈ s, ∃ k, μ i k = ρ}
  have hT : IsTightMeasureSet {x | ∃ ρ ∈ T, (ρ : Measure Ω) = x} := ht.subset fun x ⟨ρ, ⟨i, hi,
    k, hk⟩, hx⟩ ↦ ⟨i, hi, k, by rw [hk, hx]⟩
  have hK := isCompact_closure_of_isTightMeasureSet hT
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of L
  have h𝒰 : (𝒰 : Filter ℕ) ≤ L := Ultrafilter.of_le L
  have hlim : ∀ k, ∃ ν ∈ closure T, Tendsto (fun i ↦ μ i k) 𝒰 (𝓝 ν) := fun k ↦ by
    obtain ⟨ν, hν, h⟩ := hK.ultrafilter_le_nhds (Ultrafilter.map (fun i ↦ μ i k) 𝒰) (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      exact Filter.mem_of_superset (h𝒰 hs) fun i hi ↦ subset_closure ⟨i, hi, k, rfl⟩)
    exact ⟨ν, hν, h⟩
  choose ν hνK hν using hlim
  set 𝒱 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ν₀, -, h₀⟩ := hK.ultrafilter_le_nhds (Ultrafilter.map ν 𝒱) (by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact univ_mem' fun k ↦ hνK k)
  exact ⟨ν₀, 𝒰, 𝒱, ν, inferInstance, inferInstance, h𝒰, h𝒰.trans hL, Ultrafilter.of_le _, hν, h₀⟩

variable {L : Filter ℕ} {μ : ℕ → ℕ → ProbabilityMeasure Ω} {ν₀ : ProbabilityMeasure Ω}

/-- **Invariance passes to iterated limits.** -/
theorem IsIteratedLimit.measurePreserving [BorelSpace Ω] [HasOuterApproxClosed Ω]
    (h : IsIteratedLimit L μ ν₀) {g : Ω → Ω} (hg : Continuous g)
    (hinv : ∀ᶠ i in atTop, ∀ k, MeasurePreserving g (μ i k : Measure Ω) (μ i k)) :
    MeasurePreserving g (ν₀ : Measure Ω) ν₀ := by
  obtain ⟨𝒰, 𝒱, ν, h𝒰, h𝒱, -, h𝒰t, -, hμν, hν⟩ := h
  exact measurePreserving_of_tendsto hν hg (Eventually.of_forall fun k ↦
    measurePreserving_of_tendsto (hμν k) hg ((hinv.filter_mono h𝒰t).mono fun _ hi ↦ hi k))

/-- **The comparison passes to iterated limits** ([M] Proposition 10.7, last assertion): if the
cubic laws `μC i → ν` along `L` and `∫ O dμC i ≤ ∫ O dμ i k + ε i / t k` eventually in the volume
for every strength, with `ε i → 0`, then `∫ O dν ≤ ∫ O dν₀`. -/
theorem IsIteratedLimit.integral_le (h : IsIteratedLimit L μ ν₀)
    {μC : ℕ → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} (hν : Tendsto μC L (𝓝 ν))
    (O : Ω →ᵇ ℝ) {ε t : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hcomp : ∀ k, ∀ᶠ i in atTop, ∫ x, O x ∂μC i ≤ ∫ x, O x ∂μ i k + ε i / t k) :
    ∫ x, O x ∂ν ≤ ∫ x, O x ∂ν₀ := by
  obtain ⟨𝒰, 𝒱, ν', h𝒰, h𝒱, h𝒰L, h𝒰t, -, hμν, hν'⟩ := h
  have hk : ∀ k, ∫ x, O x ∂ν ≤ ∫ x, O x ∂ν' k := fun k ↦ by
    have h1 := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).1 (hν.mono_left h𝒰L)) O
    have h2 := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).1 (hμν k)) O
    have h3 : Tendsto (fun i ↦ ε i / t k) 𝒰 (𝓝 0) := by
      simpa using (hε.mono_left h𝒰t).div_const (t k)
    have h4 := h2.add h3
    rw [add_zero] at h4
    exact le_of_tendsto_of_tendsto h1 h4 ((hcomp k).filter_mono h𝒰t)
  exact ge_of_tendsto ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).1 hν' O)
    (Eventually.of_forall hk)

/-- An ordered-limit bound on the difference of two bounded continuous observables passes to an
iterated limit. -/
theorem IsIteratedLimit.norm_integral_sub_le (h : IsIteratedLimit L μ ν₀) (f f' : Ω →ᵇ ℂ)
    {δ : ℝ} (hδ : ∀ᶠ k in atTop, ∀ᶠ i in atTop,
      ‖∫ x, f x ∂μ i k - ∫ x, f' x ∂μ i k‖ ≤ δ) :
    ‖∫ x, f x ∂ν₀ - ∫ x, f' x ∂ν₀‖ ≤ δ := by
  obtain ⟨𝒰, 𝒱, ν, h𝒰, h𝒱, -, h𝒰t, h𝒱t, hμν, hν⟩ := h
  have hlim (ρ : ℕ → ProbabilityMeasure Ω) (F : Filter ℕ) (ρ₀ : ProbabilityMeasure Ω)
      (hρ : Tendsto ρ F (𝓝 ρ₀)) :
      Tendsto (fun i ↦ ‖∫ x, f x ∂ρ i - ∫ x, f' x ∂ρ i‖) F
        (𝓝 ‖∫ x, f x ∂ρ₀ - ∫ x, f' x ∂ρ₀‖) :=
    (((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hρ f).sub
      (((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hρ f'))).norm
  refine le_of_tendsto (hlim ν 𝒱 ν₀ hν) ((hδ.filter_mono h𝒱t).mono fun k hk ↦ ?_)
  exact le_of_tendsto (hlim (fun i ↦ μ i k) 𝒰 (ν k) (hμν k)) (hk.filter_mono h𝒰t)

end IteratedLimit

/-! ### Iterated limits of random fields -/

section RandomField

variable {S : Type*} [Countable S] {L : Filter ℕ} {μ : ℕ → ℕ → ProbabilityMeasure (S → ℝ)}
  {ν₀ : ProbabilityMeasure (S → ℝ)}

/-- **Reflection positivity at a wall passes to iterated limits** of invariant laws reflection
positive eventually in the volume, uniformly in the strength. -/
theorem IsIteratedLimit.isReflectionPositive (h : IsIteratedLimit L μ ν₀)
    {θ : (S → ℝ) → S → ℝ} (hθ : Continuous θ)
    (hinv : ∀ᶠ i in atTop, ∀ k, MeasurePreserving θ (μ i k : Measure (S → ℝ)) (μ i k)) {P : Set S}
    (hRP : ∀ Λ : Finset S, (Λ : Set S) ⊆ P →
      ∀ᶠ i in atTop, ∀ k, IsReflectionPositiveOn (μ i k : Measure (S → ℝ)) θ Λ) :
    IsReflectionPositive (ν₀ : Measure (S → ℝ)) θ P := by
  have h₀ := h.measurePreserving hθ hinv
  obtain ⟨𝒰, 𝒱, ν, h𝒰, h𝒱, -, h𝒰t, -, hμν, hν⟩ := h
  have hνk : ∀ k, MeasurePreserving θ (ν k : Measure (S → ℝ)) (ν k) := fun k ↦
    measurePreserving_of_tendsto (hμν k) hθ ((hinv.filter_mono h𝒰t).mono fun _ hi ↦ hi k)
  exact IsReflectionPositive.of_tendsto hν hθ h₀ fun Λ hΛ ↦ Eventually.of_forall fun k ↦
    IsReflectionPositiveOn.of_tendsto (hμν k) hθ (hνk k)
      (((hRP Λ hΛ).filter_mono h𝒰t).mono fun _ hi ↦ hi k)

/-- **Gaussian domination passes to iterated limits** ([M] Proposition 10.7): if
`∫⁻ e^{⟨β,F⟩} dμ i k ≤ e^{C ‖β‖² + K_β (t k + Δ i)}` eventually in the volume, uniformly in the
strength, with `t k → 0` and `Δ i → 0`, the iterated limit is Gaussian dominated with
constant `C`. -/
theorem IsIteratedLimit.isGaussianDominated (h : IsIteratedLimit L μ ν₀) {C : ℝ≥0}
    {t Δ : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hΔ : Tendsto Δ atTop (𝓝 0))
    (hexp : ∀ β : S →₀ ℝ, ∃ K : ℝ, ∀ᶠ i in atTop, ∀ k,
      ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂μ i k ≤
        ENNReal.ofReal (Real.exp (C * normSq β + K * (t k + Δ i)))) :
    IsGaussianDominated C (ν₀ : Measure (S → ℝ)) := by
  obtain ⟨𝒰, 𝒱, ν, h𝒰, h𝒱, -, h𝒰t, h𝒱t, hμν, hν⟩ := h
  intro β
  obtain ⟨K, hK⟩ := hexp β
  have hcont : Continuous fun F : S → ℝ ↦ Real.exp (pairing β F) :=
    Real.continuous_exp.comp (continuous_pairing β)
  have hb (a : ℕ → ℝ) (F : Filter ℕ) (a₀ : ℝ) (ha : Tendsto a F (𝓝 a₀)) :
      Tendsto (fun i ↦ ENNReal.ofReal (Real.exp (C * normSq β + K * a i))) F
        (𝓝 (ENNReal.ofReal (Real.exp (C * normSq β + K * a₀)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add (ha.const_mul K)))
  have hk : ∀ k, ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂ν k ≤
      ENNReal.ofReal (Real.exp (C * normSq β + K * t k)) := fun k ↦ by
    have := lintegral_le_of_tendsto (hμν k) hcont (fun _ ↦ (Real.exp_pos _).le)
      (b := fun i ↦ ENNReal.ofReal (Real.exp (C * normSq β + K * (t k + Δ i))))
      (b₀ := ENNReal.ofReal (Real.exp (C * normSq β + K * (t k + 0))))
      (hb _ 𝒰 _ (tendsto_const_nhds.add (hΔ.mono_left h𝒰t)))
      ((hK.filter_mono h𝒰t).mono fun _ hi ↦ hi k)
    simpa using this
  have := lintegral_le_of_tendsto hν hcont (fun _ ↦ (Real.exp_pos _).le)
    (b₀ := ENNReal.ofReal (Real.exp (C * normSq β + K * 0))) (hb t 𝒱 0 (ht.mono_left h𝒱t))
    (Eventually.of_forall hk)
  simpa using this

/-- **[M] Theorem 13.1, abstract**: if the laws `μ i k` are approximately invariant under a
continuous map `θ` on every character, in the ordered limit (volume first, strength second), every
iterated limit is `θ`-invariant. For comparison states, the approximate invariance at a coordinate
link plane is the approximate reflection identity (`eventually_eventually_reflectionDefect_le`,
`reflectionDefect_integral`). -/
theorem IsIteratedLimit.measurePreserving_of_forall_char (h : IsIteratedLimit L μ ν₀)
    {θ : (S → ℝ) → S → ℝ} (hθ : Continuous θ)
    (happrox : ∀ β : S →₀ ℝ, ∀ δ > 0, ∀ᶠ k in atTop, ∀ᶠ i in atTop,
      ‖∫ F, char β (θ F) ∂μ i k - ∫ F, char β F ∂μ i k‖ ≤ δ) :
    MeasurePreserving θ (ν₀ : Measure (S → ℝ)) ν₀ := by
  refine ⟨hθ.measurable, ext_of_forall_integral_char_eq fun β ↦ ?_⟩
  rw [integral_map hθ.measurable.aemeasurable (char β).continuous.aestronglyMeasurable]
  set f : (S → ℝ) →ᵇ ℂ := (char β).compContinuous ⟨θ, hθ⟩
  have hle : ∀ δ > 0, ‖∫ F, f F ∂ν₀ - ∫ F, char β F ∂ν₀‖ ≤ δ := fun δ hδ ↦
    h.norm_integral_sub_le f (char β) (happrox β δ hδ)
  have h0 : ‖∫ F, f F ∂ν₀ - ∫ F, char β F ∂ν₀‖ = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by simpa using hle δ hδ) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

omit [Countable S] in
/-- Invariances of a law compose: every element of the monoid generated by maps preserving `ν₀`
preserves it (two link-plane reflections give a translation). -/
theorem measurePreserving_of_mem_closure {ν : Measure (S → ℝ)}
    {Θs : Set (Function.End (S → ℝ))} (hΘs : ∀ θ ∈ Θs, MeasurePreserving θ ν ν)
    {v : Function.End (S → ℝ)} (hv : v ∈ Submonoid.closure Θs) : MeasurePreserving v ν ν := by
  let M : Submonoid (Function.End (S → ℝ)) :=
    { carrier := {g | MeasurePreserving g ν ν}
      mul_mem' := fun {a b} ha hb ↦ ha.comp hb
      one_mem' := MeasurePreserving.id ν }
  exact (Submonoid.closure_le (S := M)).2 hΘs hv

/-- **[M] Lemma 14.1, abstract: domination by a reflection positive law.** Let the cubic laws
`μC i → ν` along `L ≤ atTop`, and let `v` be a continuous symmetry of `ν` moving `O` into a cell,
generated by maps `Θs` under which the perturbed laws `μ i k` are approximately invariant on
characters. If the perturbed laws are uniformly tight, Gaussian dominated up to vanishing errors,
`θ`-invariant and reflection positive at the wall `(θ, P)`, and compare with the cubic laws on
`O ∘ v`, then some Gaussian dominated, `θ`-invariant, `θ`-reflection positive law `ν₀` satisfies
`∫ O dν ≤ ∫ O dν₀`. -/
theorem exists_mem_reflectionPositiveLaws_integral_le [L.NeBot] (hL : L ≤ atTop)
    {μC : ℕ → ProbabilityMeasure (S → ℝ)} {ν : ProbabilityMeasure (S → ℝ)}
    (hν : Tendsto μC L (𝓝 ν)) (O : (S → ℝ) →ᵇ ℝ) {v : (S → ℝ) → S → ℝ} (hvc : Continuous v)
    (hvν : MeasurePreserving v (ν : Measure (S → ℝ)) ν) {C : ℝ≥0} {t Δ ε : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hΔ : Tendsto Δ atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ∞) {s : Set ℕ} (hs : s ∈ L)
    (htight : ∀ i ∈ s, ∀ k, ∀ σ : S, ∫⁻ (F : S → ℝ), ENNReal.ofReal (Real.exp |F σ|) ∂μ i k ≤ B)
    (hexp : ∀ β : S →₀ ℝ, ∃ K : ℝ, ∀ᶠ i in atTop, ∀ k,
      ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂μ i k ≤
        ENNReal.ofReal (Real.exp (C * normSq β + K * (t k + Δ i))))
    {θ : (S → ℝ) → S → ℝ} (hθ : Continuous θ)
    (hinv : ∀ᶠ i in atTop, ∀ k, MeasurePreserving θ (μ i k : Measure (S → ℝ)) (μ i k)) {P : Set S}
    (hRP : ∀ Λ : Finset S, (Λ : Set S) ⊆ P →
      ∀ᶠ i in atTop, ∀ k, IsReflectionPositiveOn (μ i k : Measure (S → ℝ)) θ Λ)
    {r : ℕ → ℝ}
    (hcomp : ∀ k, ∀ᶠ i in atTop, ∫ F, O (v F) ∂μC i ≤ ∫ F, O (v F) ∂μ i k + ε i / r k)
    {Θs : Set (Function.End (S → ℝ))} (hΘc : ∀ θ' ∈ Θs, Continuous θ')
    (happrox : ∀ θ' ∈ Θs, ∀ β : S →₀ ℝ, ∀ δ > 0, ∀ᶠ k in atTop, ∀ᶠ i in atTop,
      ‖∫ F, char β (θ' F) ∂μ i k - ∫ F, char β F ∂μ i k‖ ≤ δ)
    (hv : (v : Function.End (S → ℝ)) ∈ Submonoid.closure Θs) :
    ∃ ν₀ ∈ reflectionPositiveLaws C θ P, ∫ F, O F ∂ν ≤ ∫ F, O F ∂ν₀ := by
  have ht' : IsTightMeasureSet {x | ∃ i ∈ s, ∃ k, (μ i k : Measure (S → ℝ)) = x} :=
    isTightMeasureSet_of_lintegral_exp_abs_le hB fun _ ⟨i, hi, k, hx⟩ σ ↦ hx ▸ htight i hi k σ
  obtain ⟨ν₀, h₀⟩ := exists_isIteratedLimit hL hs ht'
  have hv₀ : MeasurePreserving v (ν₀ : Measure (S → ℝ)) ν₀ :=
    measurePreserving_of_mem_closure (fun θ' hθ' ↦
      h₀.measurePreserving_of_forall_char (hΘc θ' hθ') (happrox θ' hθ')) hv
  refine ⟨ν₀, ⟨h₀.isGaussianDominated ht hΔ hexp, h₀.measurePreserving hθ hinv,
    h₀.isReflectionPositive hθ hinv hRP⟩, ?_⟩
  set Ov : (S → ℝ) →ᵇ ℝ := O.compContinuous ⟨v, hvc⟩
  have hle := h₀.integral_le hν Ov hε hcomp
  have hshift (ρ : ProbabilityMeasure (S → ℝ)) (hρ : MeasurePreserving v (ρ : Measure (S → ℝ)) ρ) :
      ∫ F, Ov F ∂ρ = ∫ F, O F ∂ρ := by
    change ∫ F, O (v F) ∂(ρ : Measure (S → ℝ)) = _
    rw [← integral_map hρ.measurable.aemeasurable O.continuous.aestronglyMeasurable, hρ.map_eq]
  rwa [hshift ν hvν, hshift ν₀ hv₀] at hle

end RandomField

/-! ### Reflection defects of bosonic observables -/

/-- For a functional extending integration against a probability measure on bosonic observables,
and a reflection acting on them by `Θ φ = conj ∘ φ ∘ θ`, the **reflection defect of a bosonic
observable is the non-invariance of the law**: `‖ℓ (Θ φ) - conj (ℓ φ)‖ = ‖∫ φ ∘ θ - ∫ φ‖`. -/
theorem reflectionDefect_integral {Ω V : Type*} [MeasurableSpace Ω] [AddCommGroup V]
    [Module ℂ V] (Θ : V →ₗ⋆[ℂ] V) (ℓ : V →ₗ[ℂ] ℂ) {ρ : Measure Ω} {θ : Ω → Ω} {φ : Ω → ℂ}
    {v : V} (hv : ℓ v = ∫ x, φ x ∂ρ) (hΘ : ℓ (Θ v) = ∫ x, conj (φ (θ x)) ∂ρ) :
    reflectionDefect Θ ℓ v = ‖∫ x, φ (θ x) ∂ρ - ∫ x, φ x ∂ρ‖ := by
  unfold reflectionDefect
  rw [hΘ, hv, integral_conj, ← map_sub, Complex.norm_conj]

end RandomField
