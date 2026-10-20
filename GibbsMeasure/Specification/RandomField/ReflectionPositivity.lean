/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.Cylinders
public import GibbsMeasure.Prereqs.Transformation
public import GibbsMeasure.Specification.RandomField.Character
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Reflection positivity of a random field, and its stability

A law `μ` on `S → E` is reflection positive for a map `θ` of configurations (a lattice mirror
acting on the field) on the observables of a set `Λ` of coordinates if
`0 ≤ ∫ conj (G (θ F)) G F dμ` for every bounded `G` measurable for the coordinates in `Λ`
(`IsReflectionPositiveOn`); at a mirror with open positive half `P`, reflection positivity is
this for every finite `Λ ⊆ P` (`IsReflectionPositive`, [M] Definition 5.2). The
inequality is in `ℂ` with its order: the reflected form is real and nonnegative.

## Main results

* `isReflectionPositiveOn_of_boundedContinuous`: for a `θ`-invariant finite law, positivity on
  the bounded *continuous* functions of finitely many coordinates gives positivity on all bounded
  Borel ones. The proof approximates in `L¹` of the finite-dimensional marginal and uses the
  invariance for the reflected factor ([M] Lemma 5.3, the density step).
* `IsReflectionPositiveOn.of_tendsto`, `IsReflectionPositive.of_tendsto`,
  `measurePreserving_of_tendsto`: reflection positivity, held eventually on each finite set, and
  invariance pass to weak limits; positivity needs the invariance of the limit.
* `IsReflectionPositive.tilted`: tilting by `e^{H + H ∘ θ}`, `H` a bounded function of finitely
  many positive-side coordinates, preserves reflection positivity, and
  `MeasurePreserving.tilted` preserves invariance under a `θ` fixing the tilt ([M] Proposition
  10.2: the folded source).
* `IsReflectionPositive.conj`: a symmetry of the law carries reflection positivity at a mirror to
  the conjugate mirror ([M] Theorem 14.2, the six diagonal families from one).
* `IsReflectionPositiveOn.add_measure`, `IsReflectionPositiveOn.smul_measure`: convexity.
* `IsReflectionPositiveOn.of_map`: positivity of an image law (a torus law pushed to the infinite
  lattice) from positivity of the pulled-back observables.
* `IsReflectionPositive.sum_mul_integral_char_nonneg`: the kernel form
  `∑ conj zₐ z_b ∫ conj (φ_{βₐ} ∘ θ) φ_{β_b} ≥ 0` on characters of the positive half, the form in
  which reflection positivity of a continuum law is stated on characteristic functionals.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definition 5.2,
  Lemma 5.3, Propositions 10.1, 10.2, 10.7, Lemmas 10.4–10.6, Theorems 11.8, 12.8, 13.1, Lemma
  14.1, Theorem 14.2.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

open scoped ENNReal NNReal ComplexOrder ComplexConjugate BoundedContinuousFunction

namespace RandomField

variable {S E : Type*} [MeasurableSpace E]

/-- **Reflection positivity on the observables of `Λ`**: `0 ≤ ∫ conj (G (θ F)) G F dμ` for every
bounded `G` measurable for the coordinates in `Λ`. -/
def IsReflectionPositiveOn (μ : Measure (S → E)) (θ : (S → E) → S → E) (Λ : Set S) : Prop :=
  ∀ G : (S → E) → ℂ, Measurable[cylinderEvents Λ] G → (∃ C, ∀ F, ‖G F‖ ≤ C) →
    0 ≤ ∫ F, conj (G (θ F)) * G F ∂μ

/-- **Reflection positivity** at a mirror `θ` with open positive half `P`: on the observables of
every finite part of `P` ([M] Definition 5.2). -/
def IsReflectionPositive (μ : Measure (S → E)) (θ : (S → E) → S → E) (P : Set S) : Prop :=
  ∀ Λ : Finset S, (Λ : Set S) ⊆ P → IsReflectionPositiveOn μ θ Λ

variable {μ : Measure (S → E)} {θ : (S → E) → S → E}

theorem IsReflectionPositiveOn.mono {Λ Λ' : Set S} (h : IsReflectionPositiveOn μ θ Λ)
    (hΛ : Λ' ⊆ Λ) : IsReflectionPositiveOn μ θ Λ' := fun G hG hb ↦
  h G (hG.mono (cylinderEvents_mono hΛ) le_rfl) hb

theorem IsReflectionPositive.mono {P P' : Set S} (h : IsReflectionPositive μ θ P)
    (hP : P' ⊆ P) : IsReflectionPositive μ θ P' := fun Λ hΛ ↦ h Λ (hΛ.trans hP)

/-- The reflected product of a bounded measurable observable is integrable. -/
theorem integrable_conj_comp_mul [IsFiniteMeasure μ] (hθ : Measurable θ) {G : (S → E) → ℂ}
    (hG : Measurable G) {C : ℝ} (hC : ∀ F, ‖G F‖ ≤ C) :
    Integrable (fun F ↦ conj (G (θ F)) * G F) μ :=
  .of_bound ((Complex.continuous_conj.measurable.comp (hG.comp hθ)).mul hG).aestronglyMeasurable
    (C * C) (ae_of_all _ fun F ↦ by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC F)))

/-- **Reflection positivity of an image law**: if `Φ` intertwines a reflection `θX` of a
configuration space `X` (a torus) with `θ` (`θ ∘ Φ = Φ ∘ θX`), positivity of the reflected forms of
the observables `G ∘ Φ` under `μ` is positivity of the image law `μ.map Φ` on `Λ`. This is how a
torus law, pushed to the infinite lattice by periodic extension, inherits finite-volume positivity
on observables of cells that lie in a torus half. -/
theorem IsReflectionPositiveOn.of_map {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {Φ : X → S → E} (hΦ : Measurable Φ) (hθ : Measurable θ) {θX : X → X}
    (hint : ∀ x, θ (Φ x) = Φ (θX x)) {Λ : Set S}
    (h : ∀ G : (S → E) → ℂ, Measurable[cylinderEvents Λ] G → (∃ C, ∀ F, ‖G F‖ ≤ C) →
      0 ≤ ∫ x, conj (G (Φ (θX x))) * G (Φ x) ∂ρ) :
    IsReflectionPositiveOn (ρ.map Φ) θ Λ := by
  intro G hG hb
  have hGm : Measurable G := hG.mono cylinderEvents_le_pi le_rfl
  have := integral_map (μ := ρ) hΦ.aemeasurable (f := fun F ↦ conj (G (θ F)) * G F)
    ((Complex.continuous_conj.measurable.comp (hGm.comp hθ)).mul hGm).aestronglyMeasurable
  rw [this]
  simpa only [hint] using h G hG hb

/-! ### From continuous to Borel observables -/

/-- A complex number within every `ε > 0` of the nonnegative ones is nonnegative. -/
theorem _root_.Complex.nonneg_of_forall_exists_nonneg_norm_sub_le {z : ℂ}
    (h : ∀ ε > 0, ∃ w : ℂ, 0 ≤ w ∧ ‖z - w‖ ≤ ε) : 0 ≤ z := by
  have hz : z ∈ closure {w : ℂ | 0 ≤ w} := Metric.mem_closure_iff.2 fun ε hε ↦ by
    obtain ⟨w, hw, hzw⟩ := h (ε / 2) (half_pos hε)
    exact ⟨w, hw, by rw [dist_eq_norm]; linarith⟩
  exact (isClosed_Ici (a := (0 : ℂ))).closure_subset hz

/-- The clamp `max (-C) (min C a)` is no farther from a point of `[-C, C]` than `a` is. -/
theorem abs_clamp_sub_le {a b C : ℝ} (hb : |b| ≤ C) : |max (-C) (min C a) - b| ≤ |a - b| := by
  rw [abs_le] at hb
  rcases le_total a C with h1 | h1 <;> rcases le_total (-C) a with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2]
  · rw [min_eq_right h1, max_eq_left h2]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_left h1, max_eq_right (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have hC : C = 0 := by linarith
    have ha : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    subst hC ha hb'
    simp

/-- Clamping the real and imaginary parts of a complex number to `[-C, C]`. -/
noncomputable def clampC (C : ℝ) (z : ℂ) : ℂ :=
  ((max (-C) (min C z.re) : ℝ) : ℂ) + ((max (-C) (min C z.im) : ℝ) : ℂ) * Complex.I

@[simp]
theorem clampC_re (C : ℝ) (z : ℂ) : (clampC C z).re = max (-C) (min C z.re) := by
  simp [clampC]

@[simp]
theorem clampC_im (C : ℝ) (z : ℂ) : (clampC C z).im = max (-C) (min C z.im) := by
  simp [clampC]

theorem continuous_clampC (C : ℝ) : Continuous (clampC C) := by
  unfold clampC
  fun_prop

theorem norm_clampC_le {C : ℝ} (hC : 0 ≤ C) (z : ℂ) : ‖clampC C z‖ ≤ 2 * C := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h (a : ℝ) : |max (-C) (min C a)| ≤ C := abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith) (min_le_left _ _)⟩
  rw [clampC_re, clampC_im]
  linarith [h z.re, h z.im]

/-- Clamping moves a complex number by at most twice its distance to any point of norm at most
`C`. -/
theorem norm_clampC_sub_le {C : ℝ} {w : ℂ} (hw : ‖w‖ ≤ C) (z : ℂ) :
    ‖clampC C z - w‖ ≤ 2 * ‖z - w‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_clamp_sub_le (a := z.re) ((Complex.abs_re_le_norm w).trans hw)
  have h2 := abs_clamp_sub_le (a := z.im) ((Complex.abs_im_le_norm w).trans hw)
  have h3 := Complex.abs_re_le_norm (z - w)
  have h4 := Complex.abs_im_le_norm (z - w)
  simp only [Complex.sub_re, Complex.sub_im, clampC_re, clampC_im] at h1 h2 h3 h4 ⊢
  linarith

/-- The bounded continuous function `clampC C ∘ g`. -/
noncomputable def clampBCF {X : Type*} [TopologicalSpace X] {C : ℝ} (hC : 0 ≤ C) (g : X →ᵇ ℂ) :
    X →ᵇ ℂ :=
  .mkOfBound ⟨fun x ↦ clampC C (g x), (continuous_clampC C).comp g.continuous⟩ (4 * C)
    fun x y ↦ by
      refine (dist_le_norm_add_norm _ _).trans ?_
      simp only [ContinuousMap.coe_mk]
      linarith [norm_clampC_le hC (g x), norm_clampC_le hC (g y)]

theorem norm_clampBCF_le {X : Type*} [TopologicalSpace X] {C : ℝ} (hC : 0 ≤ C) (g : X →ᵇ ℂ)
    (x : X) : ‖clampBCF hC g x‖ ≤ 2 * C :=
  norm_clampC_le hC (g x)

theorem clampBCF_apply {X : Type*} [TopologicalSpace X] {C : ℝ} (hC : 0 ≤ C) (g : X →ᵇ ℂ)
    (x : X) : clampBCF hC g x = clampC C (g x) :=
  rfl

/-- The pointwise estimate behind the density step: the reflected products of two bounded
observables differ by at most `‖a - a'‖ ‖b‖ + ‖a'‖ ‖b - b'‖`. -/
theorem norm_conj_mul_sub_conj_mul_le (a a' b b' : ℂ) :
    ‖conj a * b - conj a' * b'‖ ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := by
  have : conj a * b - conj a' * b' = conj (a - a') * b + conj a' * (b - b') := by
    simp only [map_sub]
    ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

/-- **Positivity on continuous observables gives positivity on Borel ones** for a `θ`-invariant
finite law: a bounded Borel function of the coordinates in a finite `Λ` is an `L¹` limit of
bounded continuous ones of the same coordinates, clamped to a common bound; invariance controls
the reflected factor ([M] Lemma 5.3). -/
theorem isReflectionPositiveOn_of_boundedContinuous [IsFiniteMeasure μ]
    (hθ : MeasurePreserving θ μ μ) {Λ : Finset S}
    (h : ∀ g : (Λ → E) →ᵇ ℂ, 0 ≤ ∫ F, conj (g (Λ.restrict (θ F))) * g (Λ.restrict F) ∂μ) :
    IsReflectionPositiveOn μ θ Λ := by
  intro G hG ⟨C₀, hC₀⟩
  set C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ F, ‖G F‖ ≤ C := fun F ↦ (hC₀ F).trans (le_max_left _ _)
  have hGm : Measurable G := hG.mono cylinderEvents_le_pi le_rfl
  -- Doob–Dynkin: `G` is a function of the coordinates in `Λ`
  rw [cylinderEvents_eq_comap_finsetRestrict] at hG
  obtain ⟨h₀, hh₀, hG₀⟩ := hG.exists_eq_measurable_comp
  set h₁ : (Λ → E) → ℂ := fun y ↦ if ‖h₀ y‖ ≤ C then h₀ y else 0
  have hh₁ : Measurable h₁ :=
    Measurable.ite (measurableSet_le hh₀.norm measurable_const) hh₀ measurable_const
  have hh₁C : ∀ y, ‖h₁ y‖ ≤ C := fun y ↦ by
    simp only [h₁]
    split_ifs with hy
    · exact hy
    · simpa using hC0
  have hGh : ∀ F, G F = h₁ (Λ.restrict F) := fun F ↦ by
    have hF : G F = h₀ (Λ.restrict F) := congrFun hG₀ F
    simp only [h₁, ← hF, hC F, ite_true]
  set r : (S → E) → Λ → E := Λ.restrict
  have hr : Measurable r := Finset.measurable_restrict Λ
  have hθm : Measurable θ := hθ.measurable
  set ν : Measure (Λ → E) := μ.map r
  have hint₁ : Integrable h₁ ν := .of_bound hh₁.aestronglyMeasurable C (ae_of_all _ hh₁C)
  refine Complex.nonneg_of_forall_exists_nonneg_norm_sub_le fun ε hε ↦ ?_
  obtain ⟨g, hg, -⟩ := hint₁.exists_boundedContinuous_integral_sub_le
    (div_pos hε (by positivity : (0 : ℝ) < 6 * (C + 1)))
  set g' := clampBCF hC0 g
  refine ⟨_, h g', ?_⟩
  -- the distance of `G` and the clamped approximation, on `μ` and on its reflection
  have hdist : ∫ F, ‖G F - g' (r F)‖ ∂μ ≤ 2 * (ε / (6 * (C + 1))) := by
    have hmeas : Measurable fun y ↦ ‖h₁ y - g' y‖ := (hh₁.sub g'.continuous.measurable).norm
    calc ∫ F, ‖G F - g' (r F)‖ ∂μ = ∫ y, ‖h₁ y - g' y‖ ∂ν := by
          rw [integral_map hr.aemeasurable hmeas.aestronglyMeasurable]
          simp only [hGh, r]
      _ ≤ ∫ y, 2 * ‖h₁ y - g y‖ ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ?_
            (ae_of_all _ fun y ↦ ?_)
          · exact ((hint₁.sub (g.integrable ν)).norm).const_mul 2
          · dsimp only
            rw [clampBCF_apply]
            have := norm_clampC_sub_le (hh₁C y) (g y)
            rwa [← norm_neg, neg_sub, ← norm_neg (g y - h₁ y), neg_sub] at this
      _ = 2 * ∫ y, ‖h₁ y - g y‖ ∂ν := integral_const_mul _ _
      _ ≤ 2 * (ε / (6 * (C + 1))) := by gcongr
  have hdistθ : ∫ F, ‖G (θ F) - g' (r (θ F))‖ ∂μ = ∫ F, ‖G F - g' (r F)‖ ∂μ := by
    have hmeas : Measurable fun F ↦ ‖G F - g' (r F)‖ :=
      (hGm.sub (g'.continuous.measurable.comp hr)).norm
    have := integral_map (μ := μ) hθm.aemeasurable (f := fun F ↦ ‖G F - g' (r F)‖)
      (by rw [hθ.map_eq]; exact hmeas.aestronglyMeasurable)
    rw [hθ.map_eq] at this
    exact this.symm
  have hIG := integrable_conj_comp_mul (μ := μ) hθm hGm hC
  have hIg : Integrable (fun F ↦ conj (g' (r (θ F))) * g' (r F)) μ :=
    integrable_conj_comp_mul (μ := μ) (G := fun F ↦ g' (r F)) hθm
      (g'.continuous.measurable.comp hr)
    (fun F ↦ norm_clampBCF_le hC0 g (r F))
  have hd₁ : Integrable (fun F ↦ ‖G F - g' (r F)‖) μ :=
    .of_bound ((hGm.sub (g'.continuous.measurable.comp hr)).norm.aestronglyMeasurable) (C + 2 * C)
      (ae_of_all _ fun F ↦ by
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add (hC F) (norm_clampBCF_le hC0 g _)))
  have hd₂ : Integrable (fun F ↦ ‖G (θ F) - g' (r (θ F))‖) μ :=
    hθ.integrable_comp_of_integrable hd₁
  calc ‖∫ F, conj (G (θ F)) * G F ∂μ - ∫ F, conj (g' (r (θ F))) * g' (r F) ∂μ‖
      = ‖∫ F, (conj (G (θ F)) * G F - conj (g' (r (θ F))) * g' (r F)) ∂μ‖ := by
        rw [integral_sub hIG hIg]
    _ ≤ ∫ F, ‖conj (G (θ F)) * G F - conj (g' (r (θ F))) * g' (r F)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ F, (C * ‖G (θ F) - g' (r (θ F))‖ + 2 * C * ‖G F - g' (r F)‖) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((hd₂.const_mul C).add (hd₁.const_mul (2 * C))) (ae_of_all _ fun F ↦ ?_)
        refine (norm_conj_mul_sub_conj_mul_le _ _ _ _).trans ?_
        have h1 := norm_nonneg (G (θ F) - g' (r (θ F)))
        nlinarith [hC F, norm_clampBCF_le hC0 g (r (θ F)), norm_nonneg (G F - g' (r F))]
    _ = C * ∫ F, ‖G F - g' (r F)‖ ∂μ + 2 * C * ∫ F, ‖G F - g' (r F)‖ ∂μ := by
        rw [integral_add (hd₂.const_mul C) (hd₁.const_mul (2 * C)), integral_const_mul,
          integral_const_mul, hdistθ]
    _ ≤ C * (2 * (ε / (6 * (C + 1)))) + 2 * C * (2 * (ε / (6 * (C + 1)))) := by gcongr
    _ ≤ ε := by
        rw [show C * (2 * (ε / (6 * (C + 1)))) + 2 * C * (2 * (ε / (6 * (C + 1)))) =
          ε * (C / (C + 1)) by field_simp; ring]
        exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

/-! ### Tilting, symmetries and mixtures -/

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
/-- **Tilting by a reflected source preserves reflection positivity** ([M] Proposition 10.2): if
`μ` is reflection positive at `θ` with positive half `P`, and `f = H + H ∘ θ` a.e. with `H` a
bounded function of the coordinates in a finite `Λ₀ ⊆ P`, then `μ.tilted f` is reflection
positive at `θ`: the weight `e^{H + H ∘ θ}` splits as the reflected product of `e^H`, which
multiplies the observable without leaving the positive half. -/
theorem IsReflectionPositive.tilted [IsFiniteMeasure μ] {P : Set S}
    (h : IsReflectionPositive μ θ P) {Λ₀ : Finset S} (hΛ₀ : (Λ₀ : Set S) ⊆ P)
    {H : (S → E) → ℝ} (hH : Measurable[cylinderEvents Λ₀] H) {C : ℝ} (hC : ∀ F, |H F| ≤ C)
    {f : (S → E) → ℝ} (hf : f =ᵐ[μ] fun F ↦ H F + H (θ F)) :
    IsReflectionPositive (μ.tilted f) θ P := by
  classical
  rw [tilted_congr hf]
  intro Λ hΛ G hG ⟨CG, hCG⟩
  rw [integral_tilted]
  set Z := ∫ F, Real.exp (H F + H (θ F)) ∂μ
  set G' : (S → E) → ℂ := fun F ↦ (Real.exp (H F) : ℂ) * G F
  have hG' : Measurable[cylinderEvents ((Λ ∪ Λ₀ : Finset S) : Set S)] G' := by
    rw [Finset.coe_union]
    exact (Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp
      (hH.mono (cylinderEvents_mono subset_union_right) le_rfl))).mul
      (hG.mono (cylinderEvents_mono subset_union_left) le_rfl)
  have hbd : ∀ F, ‖G' F‖ ≤ Real.exp C * CG := fun F ↦ by
    simp only [G', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.2 (le_of_abs_le (hC F))) (hCG F) (norm_nonneg _)
      (Real.exp_pos _).le
  have hpos := h (Λ ∪ Λ₀) (by rw [Finset.coe_union]; exact union_subset hΛ hΛ₀) G' hG'
    ⟨_, hbd⟩
  have heq : ∀ F, (Real.exp (H F + H (θ F)) / Z) • (conj (G (θ F)) * G F) =
      ((Z⁻¹ : ℝ) : ℂ) * (conj (G' (θ F)) * G' F) := fun F ↦ by
    simp only [G', map_mul, Complex.conj_ofReal, Complex.real_smul, Real.exp_add, div_eq_mul_inv,
      Complex.ofReal_mul]
    ring
  simp_rw [heq]
  rw [integral_const_mul]
  refine mul_nonneg ?_ hpos
  exact_mod_cast inv_nonneg.2 (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
/-- **Tilting by an invariant function preserves invariance.** -/
theorem _root_.MeasureTheory.MeasurePreserving.tilted {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} {g : Ω → Ω} (hg : MeasurePreserving g ρ ρ) {f : Ω → ℝ} (hf : Measurable f)
    (hfg : ∀ x, f (g x) = f x) : MeasurePreserving g (ρ.tilted f) (ρ.tilted f) := by
  refine ⟨hg.measurable, Measure.ext fun s hs ↦ ?_⟩
  have hd : Measurable fun x ↦ ENNReal.ofReal (Real.exp (f x) / ∫ x, Real.exp (f x) ∂ρ) :=
    ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp hf).div_const _)
  rw [Measure.map_apply hg.measurable hs, tilted_apply' _ _ (hg.measurable hs),
    tilted_apply' _ _ hs]
  have key := setLIntegral_map (μ := ρ) hs hd hg.measurable
  rw [hg.map_eq] at key
  rw [key]
  simp only [hfg]

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
/-- **A symmetry of the law transports reflection positivity** to the conjugate mirror: if `τ`
preserves `μ`, `θ' ∘ τ = τ ∘ θ`, and `τ` pulls the positive half `P'` back into `P`, then
reflection positivity at `(θ, P)` gives it at `(θ', P')`. -/
theorem IsReflectionPositive.conj {τ : GibbsMeasure.Transformation S E}
    (hτ : MeasurePreserving τ.toFun μ μ) {P P' : Set S} (h : IsReflectionPositive μ θ P)
    {θ' : (S → E) → S → E} (hθ'm : Measurable θ') (hθ' : ∀ F, θ' (τ.toFun F) = τ.toFun (θ F))
    (hP : τ.sites ⁻¹' P' ⊆ P) : IsReflectionPositive μ θ' P' := by
  intro Λ' hΛ' G hG hb
  have hGτ := τ.measurable_comp_cylinderEvents hG
  rw [GibbsMeasure.Transformation.sites_preimage_coe] at hGτ
  have hsub : ((Λ'.map τ.sites.symm.toEmbedding : Finset S) : Set S) ⊆ P := by
    rw [← GibbsMeasure.Transformation.sites_preimage_coe]
    exact (preimage_mono hΛ').trans hP
  obtain ⟨C, hC⟩ := hb
  have hpos := h _ hsub (G ∘ τ.toFun) hGτ ⟨C, fun F ↦ hC _⟩
  have hGm : Measurable G := hG.mono cylinderEvents_le_pi le_rfl
  have hmeas : AEStronglyMeasurable (fun F ↦ conj (G (θ' F)) * G F) (μ.map τ.toFun) :=
    ((Complex.continuous_conj.measurable.comp (hGm.comp hθ'm)).mul hGm).aestronglyMeasurable
  rw [← hτ.map_eq, integral_map τ.measurable_toFun.aemeasurable hmeas]
  simpa only [Function.comp_apply, hθ'] using hpos

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
theorem IsReflectionPositiveOn.add_measure {μ' : Measure (S → E)} [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] (hθ : Measurable θ) {Λ : Set S} (h : IsReflectionPositiveOn μ θ Λ)
    (h' : IsReflectionPositiveOn μ' θ Λ) : IsReflectionPositiveOn (μ + μ') θ Λ := by
  intro G hG hb
  obtain ⟨C, hC⟩ := hb
  have hGm : Measurable G := hG.mono cylinderEvents_le_pi le_rfl
  rw [integral_add_measure (integrable_conj_comp_mul hθ hGm hC)
    (integrable_conj_comp_mul hθ hGm hC)]
  exact add_nonneg (h G hG ⟨C, hC⟩) (h' G hG ⟨C, hC⟩)

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
theorem IsReflectionPositiveOn.smul_measure (c : ℝ≥0) {Λ : Set S}
    (h : IsReflectionPositiveOn μ θ Λ) : IsReflectionPositiveOn (c • μ) θ Λ := by
  intro G hG hb
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  exact mul_nonneg (by exact_mod_cast c.2) (h G hG hb)

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
/-- **The reflection positive laws are convex.** -/
theorem IsReflectionPositive.add_measure {μ' : Measure (S → E)} [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] (hθ : Measurable θ) {P : Set S} (h : IsReflectionPositive μ θ P)
    (h' : IsReflectionPositive μ' θ P) (a b : ℝ≥0) :
    IsReflectionPositive (a • μ + b • μ') θ P := fun Λ hΛ ↦
  ((h Λ hΛ).smul_measure a).add_measure hθ ((h' Λ hΛ).smul_measure b)

/-! ### Weak limits -/

/-- **Invariance passes to weak limits**: if `θ` is continuous and preserves `μᵢ` eventually, it
preserves the limit. -/
theorem measurePreserving_of_tendsto {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [BorelSpace Ω] [HasOuterApproxClosed Ω] {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} (hμ : Tendsto μs L (𝓝 ν))
    {g : Ω → Ω} (hg : Continuous g)
    (h : ∀ᶠ i in L, MeasurePreserving g (μs i : Measure Ω) (μs i : Measure Ω)) :
    MeasurePreserving g (ν : Measure Ω) (ν : Measure Ω) := by
  refine ⟨hg.measurable, ?_⟩
  have hT := ((ProbabilityMeasure.continuous_map hg).tendsto ν).comp hμ
  have hT' : Tendsto μs L (𝓝 (ν.map g)) := by
    refine hT.congr' (h.mono fun i hi ↦ ?_)
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map, hi.map_eq]
  have := tendsto_nhds_unique hT' hμ
  rw [← ProbabilityMeasure.toMeasure_map, this]

variable [Countable S]

/-- **Reflection positivity passes to weak limits**: if `μᵢ → ν`, `θ` is continuous and preserves
`ν`, and `μᵢ` is eventually reflection positive on the observables of a finite `Λ`, so is `ν`.
Continuous observables pass by weak convergence, Borel ones by
`isReflectionPositiveOn_of_boundedContinuous`. -/
theorem IsReflectionPositiveOn.of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure (S → E)} {ν : ProbabilityMeasure (S → E)}
    (hμ : Tendsto μs L (𝓝 ν)) (hθc : Continuous θ)
    (hθ : MeasurePreserving θ (ν : Measure (S → E)) ν) {Λ : Finset S}
    (h : ∀ᶠ i in L, IsReflectionPositiveOn (μs i : Measure (S → E)) θ Λ) :
    IsReflectionPositiveOn (ν : Measure (S → E)) θ Λ := by
  refine isReflectionPositiveOn_of_boundedContinuous hθ fun g ↦ ?_
  set g₁ : (S → E) →ᵇ ℂ := g.compContinuous ⟨Λ.restrict, Finset.continuous_restrict Λ⟩
  set g₂ : (S → E) →ᵇ ℂ :=
    g.compContinuous ⟨fun F ↦ Λ.restrict (θ F), (Finset.continuous_restrict Λ).comp hθc⟩
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hμ
    (star g₂ * g₁)
  simp only [BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_star,
    Pi.mul_apply, Pi.star_apply, RCLike.star_def, g₁, g₂,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at hlim
  refine ge_of_tendsto hlim (h.mono fun i hi ↦ hi (fun F ↦ g (Λ.restrict F)) ?_ ⟨‖g‖, fun F ↦
    g.norm_coe_le_norm _⟩)
  rw [cylinderEvents_eq_comap_finsetRestrict]
  exact g.continuous.measurable.comp (comap_measurable _)

/-- **Reflection positivity at a mirror passes to weak limits** of laws that are reflection
positive eventually on each finite part of the positive half. -/
theorem IsReflectionPositive.of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {μs : ι → ProbabilityMeasure (S → E)} {ν : ProbabilityMeasure (S → E)}
    (hμ : Tendsto μs L (𝓝 ν)) (hθc : Continuous θ)
    (hθ : MeasurePreserving θ (ν : Measure (S → E)) ν) {P : Set S}
    (h : ∀ Λ : Finset S, (Λ : Set S) ⊆ P →
      ∀ᶠ i in L, IsReflectionPositiveOn (μs i : Measure (S → E)) θ Λ) :
    IsReflectionPositive (ν : Measure (S → E)) θ P := fun Λ hΛ ↦
  IsReflectionPositiveOn.of_tendsto hμ hθc hθ (h Λ hΛ)

/-! ### The kernel form on characters -/

section Kernel

variable {S : Type*} {μ : Measure (S → ℝ)} {θ : (S → ℝ) → S → ℝ}

/-- A character reads only the coordinates of its support. -/
theorem measurable_char_cylinderEvents (β : S →₀ ℝ) {Δ : Set S} (hβ : (β.support : Set S) ⊆ Δ) :
    Measurable[cylinderEvents Δ] (char β) := by
  have hp : Measurable[cylinderEvents Δ] (pairing β) := by
    unfold pairing Finsupp.sum
    exact Finset.measurable_sum _ fun s hs ↦
      (measurable_cylinderEvent_apply (X := fun _ : S ↦ ℝ) (hβ hs)).const_mul _
  exact (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hp).mul
    measurable_const))

/-- **The kernel form of reflection positivity on characters**: for finitely many cochains
supported in the positive half and complex weights,
`0 ≤ ∑ₐ ∑_b conj zₐ z_b ∫ conj (φ_{βₐ} (θ F)) φ_{β_b} (F) dμ`. -/
theorem IsReflectionPositive.sum_mul_integral_char_nonneg [Countable S] [IsFiniteMeasure μ]
    (hθ : Measurable θ)
    {P : Set S} (h : IsReflectionPositive μ θ P) {m : ℕ} (z : Fin m → ℂ) (β : Fin m → S →₀ ℝ)
    (hβ : ∀ a, ((β a).support : Set S) ⊆ P) :
    0 ≤ ∑ a, ∑ b, conj (z a) * z b * ∫ F, conj (char (β a) (θ F)) * char (β b) F ∂μ := by
  classical
  set Λ : Finset S := Finset.univ.biUnion fun a ↦ (β a).support
  have hΛ : (Λ : Set S) ⊆ P := by
    intro s hs
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hs
    exact hβ a ha
  set G : (S → ℝ) → ℂ := fun F ↦ ∑ b, z b * char (β b) F
  have hG : Measurable[cylinderEvents (Λ : Set S)] G := Finset.measurable_sum _ fun b _ ↦
    measurable_const.mul (measurable_char_cylinderEvents (β b) fun s hs ↦
      Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hs⟩)
  have hGb : ∃ C, ∀ F, ‖G F‖ ≤ C := ⟨∑ b, ‖z b‖, fun F ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ ↦ by rw [norm_mul, norm_char_apply, mul_one])⟩
  have hpos := h Λ hΛ G hG hGb
  have hint : ∀ a b, Integrable (fun F ↦ conj (char (β a) (θ F)) * char (β b) F) μ := fun a b ↦
    .of_bound ((Complex.continuous_conj.measurable.comp ((char (β a)).continuous.measurable.comp
      hθ)).mul (char (β b)).continuous.measurable).aestronglyMeasurable 1
      (ae_of_all _ fun F ↦ by simp)
  have hexp : ∀ F, conj (G (θ F)) * G F =
      ∑ a, ∑ b, conj (z a) * z b * (conj (char (β a) (θ F)) * char (β b) F) := fun F ↦ by
    simp only [G, map_sum, map_mul, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hexp] at hpos
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hint a b).const_mul _]
    at hpos
  simp_rw [integral_finsetSum _ fun b _ ↦ (hint _ b).const_mul _, integral_const_mul] at hpos
  exact hpos

end Kernel

end RandomField
