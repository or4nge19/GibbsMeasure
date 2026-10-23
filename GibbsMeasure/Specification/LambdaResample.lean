/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.FiniteSites

/-!
# Resampling one volume with a reference density

For a σ-finite single-site measure `ν`, a finite volume `Λ` and a measurable reference density
`h ≥ 0` on `S → E`, Georgii's normalised λ-modification at `Λ` of the constant family `h`
(`sigmaFinitePremodifierKernel ν (fun _ ↦ h)`, a premodifier by `IsPremodifier.const`) is the
kernel

  `κ_Λ(dξ | η) = Z_Λ(η)⁻¹ h(ξ) λ_Λ(dξ | η)`,  `Z_Λ(η) = ∫ h dλ_Λ(· | η)`,

with `λ_Λ(· | η) = ν^Λ × δ_{η_{S∖Λ}}` (`sigmaFiniteLambdaFun`). It resamples the configuration in
`Λ` with the law proportional to `h`, the exterior frozen. **`lambdaResample ν h Λ μ = μ κ_Λ`**
(`Measure.bind`) replaces the conditional law of `μ` inside `Λ` by this normalised reference law
and keeps the law of the exterior.

This is T. Bałaban's large-field operation `𝐑` on one term of an effective density, CMP 122
(1989) 175, p. 176, (0.3): `(𝐑ρ)(V) = ρ(Z″, V) ∫ dV|_{Z′} ρ(Z, V) / ∫ dV|_{Z′} ρ(Z″, V)`, the
reference density `h = ρ(Z″, ·)` normalised over the variables `V|_{Z′}` of the volume `Λ = Z′`
(and its actual form (1.100), p. 201, with the Wilson reference density of (1.100)–(1.101)).

* `lambdaResample_apply`: `(μ κ_Λ)(A) = ∫ Z_Λ(η)⁻¹ ∫_A h dλ_Λ(· | η) dμ(η)`;
* `lambdaResample_apply_univ`: **the normalisation property** CMP 122a (0.4), (1.102):
  `∫ 𝐑ρ = ∫ ρ`, whenever `0 < Z_Λ < ∞` `μ`-almost everywhere;
* `lambdaResample_apply_of_measurableSet`: the law of the exterior is unchanged, for every event
  of `cylinderEvents Λᶜ` (CMP 122a p. 201: "the `ℝ′`-operation changes essentially the initial
  density `ρ_k` only in a neighbourhood of the large field region");
* `lambdaResample_add`, `lambdaResample_finset_sum`: `𝐑` acts term by term on a sum over
  histories;
* `lambdaResample_withDensity_pi`: **(0.3)** on a finite set of sites with a probability `ν`: the
  resampled measure of `ν^S` with density `ρ` has the density
  `h(ξ) Z_Λ(ξ)⁻¹ ∫ ρ dλ_Λ(· | ξ)`;
* `sigmaFiniteLambdaZ_pos_of_isOpen`, `sigmaFiniteLambdaZ_le`: **positivity and finiteness of
  the reference normalisations** (CMP 122a p. 176, "we will prove that ... the denominators are
  positive"; announced, not proved there): if `ν` charges open sets and `h ∘ juxt` is positive on
  a nonempty open set of `Λ`-configurations then `Z_Λ > 0`; if `h ≤ C` then
  `Z_Λ ≤ C ν(E)^{#Λ}`.

The reference law of a second-class component of CMP 122b (1.102) lives on a gauge-fixing slice
and is singular for Haar measure; on first-class components the gauge fixing is removed (CMP 122b
p. 378), and their reference law is of the present form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace Specification

variable {S E : Type*} [MeasurableSpace E]

/-- A single density, the same for every volume, is a premodifier. -/
lemma IsPremodifier.const {h : (S → E) → ℝ≥0∞} (hh : Measurable h) :
    IsPremodifier fun _ : Finset S ↦ h :=
  ⟨fun _ ↦ hh, fun _ _ _ _ _ _ ↦ rfl⟩

variable (ν : Measure E) [SigmaFinite ν] (h : (S → E) → ℝ≥0∞) (hh : Measurable h)
  (Λ : Finset S)

/-- **Resampling the volume `Λ` with the reference density `h`**: `μ κ_Λ`, the kernel
`κ_Λ(dξ | η) = Z_Λ(η)⁻¹ h(ξ) λ_Λ(dξ | η)` of the normalised λ-modification. T. Bałaban's
operation `𝐑` on one term, CMP 122 (1989) 175, (0.3). -/
def lambdaResample (μ : Measure (S → E)) : Measure (S → E) :=
  μ.bind (sigmaFinitePremodifierKernel ν (fun _ ↦ h) (.const hh) Λ)

variable {ν h hh Λ}

/-- The normalised kernel of a single reference density on a measurable set. -/
lemma sigmaFinitePremodifierKernel_const_apply {A : Set (S → E)} (hA : MeasurableSet A)
    (η : S → E) :
    sigmaFinitePremodifierKernel ν (fun _ ↦ h) (.const hh) Λ η A =
      (sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η)⁻¹ *
        ∫⁻ x in A, h x ∂(sigmaFiniteLambdaFun ν Λ η) :=
  withDensity_sigmaFinitePremodifierNorm_apply ν (.const hh) hA η

/-- The normalised kernel of a single reference density has total mass `1` wherever the
normalisation `Z_Λ(η)` is positive and finite. -/
lemma sigmaFinitePremodifierKernel_const_apply_univ {η : S → E}
    (hZ : sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η ≠ 0)
    (hZ' : sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η ≠ ⊤) :
    sigmaFinitePremodifierKernel ν (fun _ ↦ h) (.const hh) Λ η univ = 1 := by
  rw [sigmaFinitePremodifierKernel_const_apply (hh := hh) MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hZ hZ'

lemma measurable_sigmaFinitePremodifierKernel :
    Measurable (fun η ↦ sigmaFinitePremodifierKernel ν (fun _ ↦ h) (.const hh) Λ η) :=
  (sigmaFinitePremodifierKernel ν (fun _ ↦ h) (.const hh) Λ).measurable.mono
    cylinderEvents_le_pi le_rfl

/-- **The resampled measure of a measurable set**:
`(μ κ_Λ)(A) = ∫ Z_Λ(η)⁻¹ ∫_A h dλ_Λ(· | η) dμ(η)`. -/
lemma lambdaResample_apply (μ : Measure (S → E)) {A : Set (S → E)} (hA : MeasurableSet A) :
    lambdaResample ν h hh Λ μ A =
      ∫⁻ η, (sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η)⁻¹ *
        ∫⁻ x in A, h x ∂(sigmaFiniteLambdaFun ν Λ η) ∂μ := by
  rw [lambdaResample,
    Measure.bind_apply hA (measurable_sigmaFinitePremodifierKernel (hh := hh)).aemeasurable]
  exact lintegral_congr fun η ↦ sigmaFinitePremodifierKernel_const_apply (hh := hh) hA η

/-- **The normalisation property** (T. Bałaban, CMP 122 (1989) 175, (0.4), (1.102)):
resampling a volume preserves the total mass, provided the reference normalisations are positive
and finite almost everywhere. -/
theorem lambdaResample_apply_univ (μ : Measure (S → E))
    (hZ : ∀ᵐ η ∂μ, sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η ≠ 0 ∧
      sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η ≠ ⊤) :
    lambdaResample ν h hh Λ μ univ = μ univ := by
  rw [lambdaResample, Measure.bind_apply MeasurableSet.univ
    (measurable_sigmaFinitePremodifierKernel (hh := hh)).aemeasurable, ← lintegral_one]
  refine lintegral_congr_ae ?_
  filter_upwards [hZ] with η hη
  exact sigmaFinitePremodifierKernel_const_apply_univ (hh := hh) hη.1 hη.2

/-- **Resampling `Λ` does not change the law of the exterior**: every event of the exterior
σ-algebra `cylinderEvents Λᶜ` has the same measure, provided the reference normalisations are
positive and finite almost everywhere (CMP 122 (1989) 175, p. 201). -/
theorem lambdaResample_apply_of_measurableSet (μ : Measure (S → E)) {B : Set (S → E)}
    (hB : MeasurableSet[cylinderEvents (Λ : Set S)ᶜ] B)
    (hZ : ∀ᵐ η ∂μ, sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η ≠ 0 ∧
      sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η ≠ ⊤) :
    lambdaResample ν h hh Λ μ B = μ B := by
  have hB' : MeasurableSet B := cylinderEvents_le_pi _ hB
  rw [lambdaResample,
    Measure.bind_apply hB' (measurable_sigmaFinitePremodifierKernel (hh := hh)).aemeasurable,
    ← lintegral_indicator_one hB']
  refine lintegral_congr_ae ?_
  filter_upwards [hZ] with η hη
  rw [(isProper_sigmaFinitePremodifierKernel ν (.const hh) Λ).apply_eq_indicator_mul_univ
    cylinderEvents_le_pi hB η,
    sigmaFinitePremodifierKernel_const_apply_univ (hh := hh) hη.1 hη.2, mul_one]

/-- `𝐑` acts term by term: it is additive. -/
lemma lambdaResample_add (μ₁ μ₂ : Measure (S → E)) :
    lambdaResample ν h hh Λ (μ₁ + μ₂) =
      lambdaResample ν h hh Λ μ₁ + lambdaResample ν h hh Λ μ₂ :=
  Measure.bind_add μ₁ μ₂ _ (measurable_sigmaFinitePremodifierKernel (hh := hh))

/-- `𝐑` acts term by term on a finite sum over histories. -/
lemma lambdaResample_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure (S → E)) :
    lambdaResample ν h hh Λ (∑ i ∈ s, μ i) = ∑ i ∈ s, lambdaResample ν h hh Λ (μ i) :=
  Measure.bind_finset_sum s μ _ (measurable_sigmaFinitePremodifierKernel (hh := hh))

/-! ### Positivity and finiteness of the reference normalisations -/

/-- The reference normalisation integrates `h` over the configurations in `Λ`, the exterior
frozen: `Z_Λ(η) = ∫ h(ζ_Λ η_{S∖Λ}) dν^Λ(ζ)`. -/
lemma sigmaFiniteLambdaZ_const_eq (hh : Measurable h) (η : S → E) :
    sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η =
      ∫⁻ ζ, h (juxt (Λ : Set S) η ζ) ∂(Measure.pi fun _ : Λ ↦ ν) := by
  rw [sigmaFiniteLambdaZ, sigmaFiniteLambdaFun_apply_eq_map, lintegral_map hh Measurable.juxt]
  rfl

/-- **Positivity of the reference normalisations** (CMP 122 (1989) 175, p. 176: "the
denominators are positive", announced there): if `ν` charges every nonempty open set and the
reference density is positive at the configurations `ζ_Λ η_{S∖Λ}` with `ζ` in a nonempty open set
of configurations of `Λ`, then `Z_Λ(η) > 0`. For T. Bałaban's reference density
`χ(Λ) e^{-g⁻² A}` of CMP 122a (1.100)–(1.101) the open set is the window
`{|(1/i) log V′(b)| < M₀ ε_k}` around the minimiser, and the exponential is positive. -/
theorem sigmaFiniteLambdaZ_pos [TopologicalSpace E] [ν.IsOpenPosMeasure] (hh : Measurable h)
    {η : S → E}
    {U : Set (Λ → E)} (hU : IsOpen U) (hUne : U.Nonempty)
    (hpos : ∀ ζ ∈ U, 0 < h (juxt (Λ : Set S) η ζ)) :
    0 < sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η := by
  rw [sigmaFiniteLambdaZ_const_eq hh]
  refine (lintegral_pos_iff_support (f := fun ζ : Λ → E ↦ h (juxt (Λ : Set S) η ζ))
    (hh.comp Measurable.juxt)).2 ?_
  exact (hU.measure_pos _ hUne).trans_le
    (measure_mono fun ζ hζ ↦ (hpos ζ hζ).ne')

/-- **Finiteness of the reference normalisations**: a reference density bounded by `C` has
`Z_Λ(η) ≤ C ν(E)^{#Λ}`. For T. Bałaban's reference density `χ(Λ) e^{-g⁻² A}` with `A ≥ 0` and a
Haar probability `ν`, `Z_Λ ≤ 1`. -/
theorem sigmaFiniteLambdaZ_le (hh : Measurable h) {C : ℝ≥0∞} (hC : ∀ x, h x ≤ C)
    (η : S → E) :
    sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ η ≤ C * ν univ ^ Λ.card := by
  rw [sigmaFiniteLambdaZ_const_eq hh]
  calc ∫⁻ ζ, h (juxt (Λ : Set S) η ζ) ∂(Measure.pi fun _ : Λ ↦ ν)
      ≤ ∫⁻ _, C ∂(Measure.pi fun _ : Λ ↦ ν) := lintegral_mono fun ζ ↦ hC _
    _ = C * ν univ ^ Λ.card := by
      rw [lintegral_const, Measure.pi_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe]

/-! ### The density form on a finite set of sites -/

section Pi

variable [Fintype S] [IsProbabilityMeasure ν]

/-- On a finite set of sites, the product of a probability single-site law is invariant under
resampling any volume from the reference kernel: `ν^S λ_Λ = ν^S`. -/
lemma pi_bind_sigmaFiniteLambdaFun (Λ : Finset S) :
    (Measure.pi fun _ : S ↦ ν).bind (sigmaFiniteLambdaFun ν Λ) = Measure.pi fun _ : S ↦ ν := by
  rcases isEmpty_or_nonempty (S → E) with hE | hne
  · exact Subsingleton.elim _ _
  obtain ⟨η⟩ := hne
  have h := (isssd (S := S) ν).bind (Finset.subset_univ Λ) η
  rw [isssd_apply_univ] at h
  rwa [sigmaFiniteLambdaFun_eq_isssdFun]

lemma lintegral_lintegral_sigmaFiniteLambdaFun (Λ : Finset S) {F : (S → E) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ η, ∫⁻ x, F x ∂(sigmaFiniteLambdaFun ν Λ η) ∂(Measure.pi fun _ : S ↦ ν) =
      ∫⁻ x, F x ∂(Measure.pi fun _ : S ↦ ν) := by
  rw [← Measure.lintegral_bind ((sigmaFiniteLambdaFun ν Λ).measurable.mono
    cylinderEvents_le_pi le_rfl).aemeasurable hF.aemeasurable, pi_bind_sigmaFiniteLambdaFun]

/-- **T. Bałaban's formula** CMP 122 (1989) 175, (0.3), on a finite set of sites: resampling the
volume `Λ` with the reference density `h` turns the measure `ν^S` with density `ρ` into the measure
`ν^S` with density `h(ξ) Z_Λ(ξ)⁻¹ ∫ ρ dλ_Λ(· | ξ)`, where `∫ ρ dλ_Λ(· | ξ)` integrates `ρ` over
the variables in `Λ` (Bałaban's `∫ dV|_{Z′} ρ(Z, V)`) and `Z_Λ(ξ)` is the same integral of `h`
(his `∫ dV|_{Z′} ρ(Z″, V)`). -/
theorem lambdaResample_withDensity_pi {ρ : (S → E) → ℝ≥0∞} (hρ : Measurable ρ) :
    lambdaResample ν h hh Λ ((Measure.pi fun _ : S ↦ ν).withDensity ρ) =
      (Measure.pi fun _ : S ↦ ν).withDensity fun ξ ↦ h ξ *
        ((sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ ξ)⁻¹ *
          ∫⁻ x, ρ x ∂(sigmaFiniteLambdaFun ν Λ ξ)) := by
  set P : Measure (S → E) := Measure.pi fun _ : S ↦ ν
  set Z := sigmaFiniteLambdaZ ν (fun _ ↦ h) Λ
  set R : (S → E) → ℝ≥0∞ := fun ξ ↦ ∫⁻ x, ρ x ∂(sigmaFiniteLambdaFun ν Λ ξ)
  have hprop := isProper_sigmaFiniteLambdaFun (S := S) ν Λ
  have hZm : Measurable[cylinderEvents (Λ : Set S)ᶜ] Z := hh.lintegral_kernel
  have hRm : Measurable[cylinderEvents (Λ : Set S)ᶜ] R := hρ.lintegral_kernel
  ext A hA
  have hhA : Measurable (A.indicator h) := hh.indicator hA
  have hHm : Measurable[cylinderEvents (Λ : Set S)ᶜ]
      (fun η ↦ ∫⁻ x, A.indicator h x ∂(sigmaFiniteLambdaFun ν Λ η)) := hhA.lintegral_kernel
  have hG : Measurable[cylinderEvents (Λ : Set S)ᶜ]
      (fun η ↦ (Z η)⁻¹ * ∫⁻ x, A.indicator h x ∂(sigmaFiniteLambdaFun ν Λ η)) :=
    hZm.inv.mul hHm
  set G : (S → E) → ℝ≥0∞ :=
    fun η ↦ (Z η)⁻¹ * ∫⁻ x, A.indicator h x ∂(sigmaFiniteLambdaFun ν Λ η)
  set W : (S → E) → ℝ≥0∞ := fun ξ ↦ (Z ξ)⁻¹ * R ξ
  have hWm : Measurable[cylinderEvents (Λ : Set S)ᶜ] W := hZm.inv.mul hRm
  have hGpi : Measurable G := hG.mono cylinderEvents_le_pi le_rfl
  have h₁ : ∫⁻ η, ρ η * G η ∂P = ∫⁻ η, ∫⁻ x, G x * ρ x ∂(sigmaFiniteLambdaFun ν Λ η) ∂P := by
    rw [lintegral_lintegral_sigmaFiniteLambdaFun (F := fun x ↦ G x * ρ x) Λ (hGpi.mul hρ)]
    exact lintegral_congr fun η ↦ mul_comm _ _
  have h₂ : ∀ η, ∫⁻ x, G x * ρ x ∂(sigmaFiniteLambdaFun ν Λ η) =
      ∫⁻ x, W x * A.indicator h x ∂(sigmaFiniteLambdaFun ν Λ η) := fun η ↦ by
    rw [hprop.lintegral_mul cylinderEvents_le_pi hρ hG η,
      hprop.lintegral_mul cylinderEvents_le_pi hhA hWm η]
    simp only [G, W, R]
    ring
  have h₃ : ∫⁻ η, ∫⁻ x, W x * A.indicator h x ∂(sigmaFiniteLambdaFun ν Λ η) ∂P =
      ∫⁻ x, W x * A.indicator h x ∂P :=
    lintegral_lintegral_sigmaFiniteLambdaFun (F := fun x ↦ W x * A.indicator h x) Λ
      ((hWm.mono cylinderEvents_le_pi le_rfl).mul hhA)
  have h₀ : lambdaResample ν h hh Λ (P.withDensity ρ) A = ∫⁻ η, G η ∂(P.withDensity ρ) := by
    rw [lambdaResample_apply _ hA]
    exact lintegral_congr fun η ↦ by simp only [G, Z, lintegral_indicator hA]
  rw [h₀, lintegral_withDensity_eq_lintegral_mul _ hρ hGpi, withDensity_apply _ hA,
    ← lintegral_indicator hA]
  change ∫⁻ η, ρ η * G η ∂P = _
  rw [h₁, lintegral_congr h₂, h₃]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx, W, R, mul_comm]

end Pi

end Specification
