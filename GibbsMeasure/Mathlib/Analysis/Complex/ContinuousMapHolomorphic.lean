/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood

/-!
# Holomorphy into the Banach space of continuous maps on a compact space

Let `X` be compact and `F` a complex Banach space. A family `Ψ z ∈ C(X, F)` depending on a
parameter `z` of an open subset `U` of a finite-dimensional complex normed space is holomorphic
into the Banach space `C(X, F)` (supremum norm) as soon as it is locally bounded in that norm and
every evaluation `z ↦ Ψ z x` is holomorphic. In particular a family jointly continuous on
`U × X` and holomorphic in the parameter is holomorphic into `C(X, F)`.

* `Complex.differentiableOn_of_locallyBounded_of_differentiableOn_apply`: one complex variable;
  the functionals `ℓ ∘ eval x`, `‖ℓ‖ ≤ 1`, form a norming family of `C(X, F)` (Hahn–Banach), so
  `differentiableOn_of_norming_family` applies.
* `analyticOnNhd_of_locallyBounded_of_differentiableOn_apply`,
  `differentiableOn_of_locallyBounded_of_differentiableOn_apply`: several variables; on every
  complex line the one-variable statement applies, and Osgood's lemma for locally bounded maps
  (`analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul`) concludes.
* `analyticOnNhd_of_continuousOn_uncurry_of_differentiableOn_apply`,
  `differentiableOn_of_continuousOn_uncurry_of_differentiableOn_apply`: joint continuity on
  `U × X` makes `Ψ` continuous into `C(X, F)`
  (`ContinuousMap.continuousOn_of_continuousOn_uncurry`), hence locally bounded.

## Implementation notes

Searched at the pin (`d13f23b7`): Mathlib has the Weierstrass theorem for `ℂ`-valued locally
uniform limits (`TendstoLocallyUniformlyOn.differentiableOn`) and `ContinuousMap.curry`, and no
statement that a pointwise holomorphic family is holomorphic into `C(X, F)`. The staged
`GibbsMeasure/Mathlib/Analysis/Complex/Osgood.lean` has the continuous one-variable case
`Complex.differentiableOn_of_continuousOn_of_differentiableOn_apply`. Home of this file:
`Mathlib/Analysis/Complex/Osgood.lean`, after that theorem, which becomes the continuous case of
`Complex.differentiableOn_of_locallyBounded_of_differentiableOn_apply`.
-/

@[expose] public section

open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {X : Type*} [TopologicalSpace X] [CompactSpace X]

namespace Complex

/-- **Holomorphy into `C(X, F)` from local boundedness and pointwise holomorphy** (one complex
variable). For `X` compact, a family `Ψ : ℂ → C(X, F)` bounded in the supremum norm near every
point of an open set `U`, all of whose evaluations `z ↦ Ψ z x` are holomorphic on `U`, is
holomorphic on `U`: the functionals `ℓ ∘ eval x`, `‖ℓ‖ ≤ 1`, form a norming family of `C(X, F)`
(**exists_dual_vector''**), and **differentiableOn_of_norming_family** applies. -/
theorem differentiableOn_of_locallyBounded_of_differentiableOn_apply {Ψ : ℂ → C(X, F)}
    {U : Set ℂ} (hU : IsOpen U) (hb : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖Ψ w‖ ≤ M)
    (hd : ∀ x, DifferentiableOn ℂ (fun z ↦ Ψ z x) U) : DifferentiableOn ℂ Ψ U := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have h : Ψ = fun _ ↦ 0 := funext fun z ↦ ContinuousMap.ext fun x ↦ isEmptyElim x
    rw [h]
    exact differentiableOn_const _
  refine differentiableOn_of_norming_family
    (φ := fun i : X × {ℓ : StrongDual ℂ F // ‖ℓ‖ ≤ 1} ↦
      (i.2 : StrongDual ℂ F).comp (ContinuousMap.evalCLM ℂ i.1)) (C := 1)
    (fun i ↦ ?_) (fun g K hK ↦ ?_) hU (fun z hz ↦ ?_) (fun i ↦ ?_)
  · refine ((i.2 : StrongDual ℂ F).opNorm_comp_le _).trans ?_
    calc ‖(i.2 : StrongDual ℂ F)‖ * ‖ContinuousMap.evalCLM ℂ i.1‖ ≤ 1 * 1 := by
          refine mul_le_mul i.2.2 (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            fun g ↦ ?_) (norm_nonneg _) zero_le_one
          simpa using g.norm_coe_le_norm i.1
      _ = 1 := one_mul 1
  · have hK0 : 0 ≤ K := by simpa using hK (x₀, ⟨0, by simp⟩)
    rw [one_mul, ContinuousMap.norm_le g hK0]
    intro x
    obtain ⟨ℓ, hℓ, hℓx⟩ := exists_dual_vector'' ℂ (g x)
    simpa [hℓx] using hK (x, ⟨ℓ, hℓ⟩)
  · obtain ⟨M, hM⟩ := hb z hz
    exact isBoundedUnder_of_eventually_le hM
  · exact (i.2 : StrongDual ℂ F).differentiable.comp_differentiableOn (hd i.1)

end Complex

variable [FiniteDimensional ℂ E]

/-- **Holomorphy into `C(X, F)` from local boundedness and pointwise holomorphy** (several
variables, analytic form). For `X` compact and `E` finite dimensional, a family `Ψ : E → C(X, F)`
bounded in the supremum norm near every point of an open set `U`, all of whose evaluations
`z ↦ Ψ z x` are holomorphic on `U`, is analytic on `U`: on every complex line through a point of
`U` it is holomorphic (**Complex.differentiableOn_of_locallyBounded_of_differentiableOn_apply**),
and Osgood's lemma for locally bounded maps
(**analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul**) concludes. -/
theorem analyticOnNhd_of_locallyBounded_of_differentiableOn_apply {Ψ : E → C(X, F)} {U : Set E}
    (hU : IsOpen U) (hb : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖Ψ w‖ ≤ M)
    (hd : ∀ x, DifferentiableOn ℂ (fun z ↦ Ψ z x) U) : AnalyticOnNhd ℂ Ψ U := by
  refine analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul hU hb fun z hz v ↦ ?_
  have hl : Differentiable ℂ fun t : ℂ ↦ z + t • v :=
    (differentiable_const z).add (differentiable_id.smul_const v)
  have hV : IsOpen {t : ℂ | z + t • v ∈ U} := hU.preimage hl.continuous
  have h0 : (0 : ℂ) ∈ {t : ℂ | z + t • v ∈ U} := by simpa using hz
  refine (Complex.differentiableOn_of_locallyBounded_of_differentiableOn_apply hV
    (fun t ht ↦ ?_) (fun x ↦ ?_)).differentiableAt (hV.mem_nhds h0)
  · obtain ⟨M, hM⟩ := hb _ ht
    exact ⟨M, (hl.continuous.tendsto t).eventually hM⟩
  · exact (hd x).comp hl.differentiableOn fun t ht ↦ ht

/-- **Holomorphy into `C(X, F)` from local boundedness and pointwise holomorphy** (several
variables): the differentiable form of
**analyticOnNhd_of_locallyBounded_of_differentiableOn_apply**. -/
theorem differentiableOn_of_locallyBounded_of_differentiableOn_apply {Ψ : E → C(X, F)}
    {U : Set E} (hU : IsOpen U) (hb : ∀ z ∈ U, ∃ M, ∀ᶠ w in 𝓝 z, ‖Ψ w‖ ≤ M)
    (hd : ∀ x, DifferentiableOn ℂ (fun z ↦ Ψ z x) U) : DifferentiableOn ℂ Ψ U :=
  (analyticOnNhd_of_locallyBounded_of_differentiableOn_apply hU hb hd).differentiableOn

/-- **A family jointly continuous on `U × X` and holomorphic in the parameter is analytic into
`C(X, F)`** (`X` compact, `E` finite dimensional): joint continuity makes `Ψ` continuous into
`C(X, F)` (**ContinuousMap.continuousOn_of_continuousOn_uncurry**), hence locally bounded, and
**analyticOnNhd_of_locallyBounded_of_differentiableOn_apply** applies. -/
theorem analyticOnNhd_of_continuousOn_uncurry_of_differentiableOn_apply {Ψ : E → C(X, F)}
    {U : Set E} (hU : IsOpen U)
    (hc : ContinuousOn (Function.uncurry fun z x ↦ Ψ z x) (U ×ˢ univ))
    (hd : ∀ x, DifferentiableOn ℂ (fun z ↦ Ψ z x) U) : AnalyticOnNhd ℂ Ψ U := by
  have hΨ : ContinuousOn Ψ U := ContinuousMap.continuousOn_of_continuousOn_uncurry Ψ hc
  refine analyticOnNhd_of_locallyBounded_of_differentiableOn_apply hU (fun z hz ↦ ?_) hd
  refine ⟨‖Ψ z‖ + 1, ?_⟩
  exact ((hΨ.continuousAt (hU.mem_nhds hz)).norm.eventually
    (gt_mem_nhds (lt_add_one ‖Ψ z‖))).mono fun _ h ↦ h.le

/-- **A family jointly continuous on `U × X` and holomorphic in the parameter is holomorphic
into `C(X, F)`** (`X` compact, `E` finite dimensional): the differentiable form of
**analyticOnNhd_of_continuousOn_uncurry_of_differentiableOn_apply**. -/
theorem differentiableOn_of_continuousOn_uncurry_of_differentiableOn_apply {Ψ : E → C(X, F)}
    {U : Set E} (hU : IsOpen U)
    (hc : ContinuousOn (Function.uncurry fun z x ↦ Ψ z x) (U ×ˢ univ))
    (hd : ∀ x, DifferentiableOn ℂ (fun z ↦ Ψ z x) U) : DifferentiableOn ℂ Ψ U :=
  (analyticOnNhd_of_continuousOn_uncurry_of_differentiableOn_apply hU hc hd).differentiableOn
