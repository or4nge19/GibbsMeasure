/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Independence.Integration

/-!
# Functions of disjoint sets of coordinates under a product measure

Under a product `Measure.pi μ` of probability measures on `Π b, Ω b`, measurable functions of
the configuration that depend (`DependsOn`) on disjoint finite sets of coordinates are independent
(`ProbabilityTheory.indepFun_pi_of_dependsOn`), and the integral of a finite product of such
functions is the product of their integrals
(`MeasureTheory.integral_finset_prod_pi_of_dependsOn`). This is the factorization of the
activities of a polymer gas over a compatible family of polymers. A density squeezed between
multiples of a function of the complementary coordinates of a finite set `I` changes the
probability of events read on `I` by at most the ratio of the multiples
(`ProbabilityTheory.mul_setLIntegral_le_of_dependsOn`).

## Provenance

Ported from scottnarmstrong/balaban-lean `ed64dadd`, `Balaban/Polymer/Mayer.lean` (section
`Independence`: `indepFun_of_depOn` ↦ `ProbabilityTheory.indepFun_pi_of_dependsOn`,
`integral_prod_depOn` ↦ `MeasureTheory.integral_finset_prod_pi_of_dependsOn`). The origin's
predicate `DepOn S F` is Mathlib's `DependsOn F S`; the codomains are generalized from `ℂ` to
measurable spaces (independence) and to complete normed commutative `ℝ`-algebras (integrals, for
integrable strongly measurable functions, through `IndepFun.integral_bilin` with the
multiplication), which contain `ℂ`, every `RCLike` field and the commutative Grassmann Banach
algebras of the fermion integration.

Searched (pin `d13f23b7`): `Mathlib/Probability/Independence/Integration.lean` has
`IndepFun.integral_bilin`, `IndepFun.integrable_bilin` (bilinear, Banach-valued) and
`IndepFun.integral_fun_mul_eq_mul_integral` (`RCLike`); there is no finite-product factorization
over coordinate blocks of a product measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

variable {B : Type*} [Fintype B] {Ω : B → Type*} [∀ b, MeasurableSpace (Ω b)]
  {μ : ∀ b, Measure (Ω b)} [∀ b, IsProbabilityMeasure (μ b)]

namespace ProbabilityTheory

/-- **Functions of disjoint sets of coordinates are independent** under a product of probability
measures. -/
theorem indepFun_pi_of_dependsOn {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {S T : Finset B} (hST : Disjoint S T) {F : (∀ b, Ω b) → β} {G : (∀ b, Ω b) → γ}
    (hF : Measurable F) (hG : Measurable G) (hFS : DependsOn F (S : Set B))
    (hGT : DependsOn G (T : Set B)) : IndepFun F G (Measure.pi μ) := by
  classical
  have : ∀ b, Nonempty (Ω b) := fun b => nonempty_of_isProbabilityMeasure (μ b)
  let Φ₀ : ∀ b, Ω b := fun b => Classical.arbitrary _
  -- the extension of a configuration on `S` by `Φ₀`
  let ext : (S' : Finset B) → (∀ i : S', Ω i) → ∀ b, Ω b := fun S' x b =>
    if h : b ∈ S' then x ⟨b, h⟩ else Φ₀ b
  have hext : ∀ S' : Finset B, Measurable (ext S') := fun S' => by
    refine measurable_pi_iff.mpr fun b => ?_
    by_cases h : b ∈ S'
    · simp only [ext, h, dite_true]
      exact measurable_pi_apply (⟨b, h⟩ : S')
    · simp only [ext, h, dite_false]
      exact measurable_const
  have hext_eq : ∀ (S' : Finset B) (Φ : ∀ b, Ω b) (b : B), b ∈ (S' : Set B) →
      Φ b = ext S' (fun i : S' => Φ i) b := fun S' Φ b hb => by
    simp [ext, Finset.mem_coe.mp hb]
  have hFeq : F = (fun x => F (ext S x)) ∘ fun Φ (i : S) => Φ i :=
    funext fun Φ => hFS (hext_eq S Φ)
  have hGeq : G = (fun x => G (ext T x)) ∘ fun Φ (i : T) => Φ i :=
    funext fun Φ => hGT (hext_eq T Φ)
  have hind : iIndepFun (fun (b : B) (Φ : ∀ b, Ω b) => Φ b) (Measure.pi μ) :=
    iIndepFun_pi (X := fun b => id) fun b => aemeasurable_id
  have h := (hind.indepFun_finset S T hST fun b => measurable_pi_apply b).comp
    (φ := fun x => F (ext S x)) (ψ := fun x => G (ext T x)) (hF.comp (hext S))
    (hG.comp (hext T))
  rwa [← hFeq, ← hGeq] at h

/-- **A density comparable to a function of the complementary coordinates.** Under the product
`ν^ι` of copies of a probability measure, `ι` finite: if `a h ≤ f ≤ b h` pointwise, with `h`
reading only the coordinates outside `I`, then for every event `V` read on `I`,
`a ∫_V f ≤ b ν^ι(V) ∫ f` (`V` and `h` are independent, `indepFun_pi_of_dependsOn`). -/
theorem mul_setLIntegral_le_of_dependsOn {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (I : Finset ι) {V : Set (ι → E)}
    (hV : MeasurableSet V) (hVI : DependsOn (· ∈ V) (I : Set ι)) {f h : (ι → E) → ENNReal}
    (hh : Measurable h) (hhI : DependsOn h ((Iᶜ : Finset ι) : Set ι)) {a b : ENNReal}
    (hfa : ∀ U, a * h U ≤ f U) (hfb : ∀ U, f U ≤ b * h U) :
    a * ∫⁻ U in V, f U ∂Measure.pi (fun _ ↦ ν) ≤
      b * Measure.pi (fun _ ↦ ν) V * ∫⁻ U, f U ∂Measure.pi (fun _ ↦ ν) := by
  classical
  have hind : IndepFun (V.indicator (1 : (ι → E) → ENNReal)) h (Measure.pi fun _ : ι ↦ ν) := by
    refine indepFun_pi_of_dependsOn disjoint_compl_right (measurable_one.indicator hV) hh
      (fun U U' hUU' ↦ ?_) hhI
    have hUV : (U ∈ V) = (U' ∈ V) := hVI hUU'
    by_cases hU : U ∈ V
    · have hU' : U' ∈ V := cast hUV hU
      simp [hU, hU']
    · have hU' : U' ∉ V := fun h ↦ hU (cast hUV.symm h)
      simp [hU, hU']
  have hsplit : ∫⁻ U in V, h U ∂Measure.pi (fun _ ↦ ν) =
      Measure.pi (fun _ ↦ ν) V * ∫⁻ U, h U ∂Measure.pi (fun _ ↦ ν) := by
    rw [← lintegral_indicator hV, ← lintegral_indicator_one hV,
      ← lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (measurable_one.indicator hV) hh hind]
    congr 1
    funext U
    by_cases hU : U ∈ V <;> simp [hU]
  calc a * ∫⁻ U in V, f U ∂Measure.pi (fun _ ↦ ν)
      ≤ a * ∫⁻ U in V, b * h U ∂Measure.pi (fun _ ↦ ν) :=
        mul_le_mul' le_rfl (lintegral_mono fun U ↦ hfb U)
    _ = b * Measure.pi (fun _ ↦ ν) V * ∫⁻ U, a * h U ∂Measure.pi (fun _ ↦ ν) := by
        rw [lintegral_const_mul _ hh, lintegral_const_mul _ hh, hsplit]
        ring
    _ ≤ b * Measure.pi (fun _ ↦ ν) V * ∫⁻ U, f U ∂Measure.pi (fun _ ↦ ν) :=
        mul_le_mul' le_rfl (lintegral_mono fun U ↦ hfa U)

end ProbabilityTheory

namespace MeasureTheory

/-- **Factorization of the integral of a product of functions of disjoint sets of coordinates**
under a product of probability measures, for integrable strongly measurable functions with values
in a complete normed commutative `ℝ`-algebra (`ℝ`, `ℂ`, a commutative Grassmann Banach algebra):
the product is integrable and its integral is the product of the integrals. -/
theorem integrable_and_integral_finset_prod_pi_of_dependsOn {𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {ι : Type*} (Γ : Finset ι) (S : ι → Finset B)
    (F : ι → (∀ b, Ω b) → 𝔸) (hdisj : ∀ i ∈ Γ, ∀ j ∈ Γ, i ≠ j → Disjoint (S i) (S j))
    (hdep : ∀ i ∈ Γ, DependsOn (F i) (S i : Set B))
    (hmeas : ∀ i ∈ Γ, StronglyMeasurable (F i))
    (hint : ∀ i ∈ Γ, Integrable (F i) (Measure.pi μ)) :
    Integrable (fun Φ ↦ ∏ i ∈ Γ, F i Φ) (Measure.pi μ) ∧
      ∫ Φ, ∏ i ∈ Γ, F i Φ ∂(Measure.pi μ) = ∏ i ∈ Γ, ∫ Φ, F i Φ ∂(Measure.pi μ) := by
  classical
  borelize 𝔸
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert i Γ hi ih =>
    have hdisj' : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → Disjoint (S a) (S b) := fun a ha b hb hab =>
      hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
    have hdep' : ∀ a ∈ Γ, DependsOn (F a) (S a : Set B) := fun a ha =>
      hdep a (Finset.mem_insert_of_mem ha)
    have hmeas' : ∀ a ∈ Γ, StronglyMeasurable (F a) := fun a ha =>
      hmeas a (Finset.mem_insert_of_mem ha)
    have hint' : ∀ a ∈ Γ, Integrable (F a) (Measure.pi μ) := fun a ha =>
      hint a (Finset.mem_insert_of_mem ha)
    obtain ⟨ihi, ihe⟩ := ih hdisj' hdep' hmeas' hint'
    have hT : DependsOn (fun Φ => ∏ j ∈ Γ, F j Φ) (Γ.biUnion S : Set B) := fun Φ Φ' hΦ =>
      Finset.prod_congr rfl fun j hj => hdep' j hj fun b hb =>
        hΦ b (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_coe.mp hb⟩))
    have hdisjT : Disjoint (S i) (Γ.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj => hdisj i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        fun h => hi (h ▸ hj)
    have hmi := (hmeas i (Finset.mem_insert_self _ _)).measurable
    have hmT : Measurable fun Φ => ∏ j ∈ Γ, F j Φ :=
      (Finset.stronglyMeasurable_fun_prod _ hmeas').measurable
    have hind := indepFun_pi_of_dependsOn (μ := μ) hdisjT hmi hmT
      (hdep i (Finset.mem_insert_self _ _)) hT
    have hii := hint i (Finset.mem_insert_self _ _)
    simp_rw [Finset.prod_insert hi]
    refine ⟨hind.integrable_bilin hii ihi (ContinuousLinearMap.mul ℝ 𝔸), ?_⟩
    rw [← ihe]
    exact hind.integral_bilin hii ihi (ContinuousLinearMap.mul ℝ 𝔸)

/-- **Factorization of the integral of a product of functions of disjoint sets of coordinates**
(`integrable_and_integral_finset_prod_pi_of_dependsOn`). -/
theorem integral_finset_prod_pi_of_dependsOn {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {ι : Type*} (Γ : Finset ι) (S : ι → Finset B) (F : ι → (∀ b, Ω b) → 𝔸)
    (hdisj : ∀ i ∈ Γ, ∀ j ∈ Γ, i ≠ j → Disjoint (S i) (S j))
    (hdep : ∀ i ∈ Γ, DependsOn (F i) (S i : Set B)) (hmeas : ∀ i ∈ Γ, StronglyMeasurable (F i))
    (hint : ∀ i ∈ Γ, Integrable (F i) (Measure.pi μ)) :
    ∫ Φ, ∏ i ∈ Γ, F i Φ ∂(Measure.pi μ) = ∏ i ∈ Γ, ∫ Φ, F i Φ ∂(Measure.pi μ) :=
  (integrable_and_integral_finset_prod_pi_of_dependsOn Γ S F hdisj hdep hmeas hint).2

end MeasureTheory
