/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.ConstraintCriticalityCover

/-!
# Critical configurations in submersion charts, along maps, and along finite covers

`IsCriticalConfiguration` (stationarity along every curve of the class and the fibre of the data,
with differentiable coordinates) read through charts and transported along maps:

* `IsCriticalConfiguration.apply_eq_zero_of_submersion`: in a chart `Ψ` in which the fibre of the
  data near the configuration is a level set of a constraint `G` with surjective strict derivative
  `G'`, the derivative of the action vanishes on `ker G'` (every vector of `ker G'` is tangent to a
  curve of the level set; the nonlinear form of `IsCriticalConfiguration.apply_eq_zero_of_chart`);
* `isCriticalConfiguration_of_apply_eq_zero`: conversely, in a chart read off the coordinates in
  which the fibre lies in a level set of `G`, the vanishing of the derivative of the action on
  `ker G'` gives criticality;
* `IsCriticalConfiguration.of_comp`: criticality pulls back along a map of configurations that
  sends the class and the fibre into a class and a fibre, multiplies the action by a constant
  `c ≠ 0` and keeps differentiable coordinates (translations and gauge transformations, `c = 1`;
  the pull-back to a finite cover of the torus, `c` the degree);
* `isCriticalConfiguration_of_cover`: the criticality of a configuration `U'` of a cover read in a
  chart, from the criticality of a configuration `U` downstairs read in a submersion chart, when a
  finite group acts on the chart of `U'` with an equivariant constraint and an invariant action
  whose invariant vectors come from the chart of `U`, and the derivative of the constraint of `U'`
  is onto: the averaging lemmas `ContinuousLinearMap.surjective_of_sum` and
  `ContinuousLinearMap.apply_eq_zero_of_sum_of_apply_eq_zero`. On a cover of the torus the group is
  the deck group, and this is the step "every critical configuration downstairs lifts to a critical
  configuration of the cover" of the descent of the variational problem of CMP 102 (1985) 277,
  Theorem 1, from large tori to all tori; its instance needs the charts of the data map at the
  pulled-back configuration and the surjectivity of its derivative there.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

/-- **A critical configuration is critical on the fibre of a submersion chart** (the nonlinear
form of `IsCriticalConfiguration.apply_eq_zero_of_chart`): let `U = Ψ x₀` be a critical
configuration of `S` in the class `R` with the data `V` (coordinates `j`), let the chart
`Ψ : X → C` map the points `x` near `x₀` of the level set `G x = G x₀` into `R` and the fibre
`M = V`, with `j ∘ Ψ` differentiable at `x₀`, and let `G` have a surjective strict derivative `G'`
at `x₀` (`X` complete, `Y` finite-dimensional). If `S ∘ Ψ` has the derivative `φ` at `x₀`, then
`φ` vanishes on `ker G'`: every `v ∈ ker G'` is the tangent of a curve in the level set
(`HasStrictFDerivAt.exists_hasDerivAt_eventually_eq_of_apply_eq_zero`), whose image under `Ψ` is
a curve of the class and the fibre. -/
theorem IsCriticalConfiguration.apply_eq_zero_of_submersion {C D E X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {j : C → E} {S : C → ℝ} {M : C → D} {R : Set C} {V : D} {U : C}
    (hU : IsCriticalConfiguration j S M R V U) {Ψ : X → C} {x₀ : X} (hΨ : Ψ x₀ = U)
    {G : X → Y} {G' : X →L[ℝ] Y} (hG : HasStrictFDerivAt G G' x₀) (hG' : G'.range = ⊤)
    (hfib : ∀ᶠ x in 𝓝 x₀, G x = G x₀ → Ψ x ∈ R ∧ M (Ψ x) = V)
    (hj : DifferentiableAt ℝ (fun x ↦ j (Ψ x)) x₀) {φ : X →L[ℝ] ℝ}
    (hS : HasFDerivAt (fun x ↦ S (Ψ x)) φ x₀) (v : X) (hv : G' v = 0) : φ v = 0 := by
  obtain ⟨γ, hγ0, hγ, hγG⟩ := hG.exists_hasDerivAt_eventually_eq_of_apply_eq_zero hG' hv
  have hc : Tendsto γ (𝓝 0) (𝓝 x₀) := by
    have h := hγ.continuousAt.tendsto
    rwa [hγ0] at h
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), Ψ (γ t) ∈ R ∧ M (Ψ (γ t)) = V := by
    filter_upwards [hc.eventually hfib, hγG] with t ht hGt
    exact ht hGt
  have hj' : DifferentiableAt ℝ (fun x ↦ j (Ψ x)) (γ 0) := by
    rw [hγ0]
    exact hj
  have hS' : HasFDerivAt (fun x ↦ S (Ψ x)) φ (γ 0) := by
    rw [hγ0]
    exact hS
  have h1 : HasDerivAt (fun t ↦ S (Ψ (γ t))) 0 0 :=
    hU.2.2 (fun t ↦ Ψ (γ t)) (by rw [hγ0, hΨ]) hev (hj'.comp (0 : ℝ) hγ.differentiableAt)
  exact (hS'.comp_hasDerivAt (0 : ℝ) hγ).unique h1

/-- **Criticality from the vanishing of the derivative on the kernel of the constraint**, in a
chart read off the coordinates (the converse of
`IsCriticalConfiguration.apply_eq_zero_of_submersion`): let `U ∈ R` with `M U = V`, let
`κ : E → X` be differentiable at `j U`, let `G : X → Y` and `f : X → ℝ` have the derivatives `G'`
and `φ` at `κ (j U)`, and on a neighbourhood `O` of `j U` let the action be `S W = f (κ (j W))`
and the configurations of the class `R` in the fibre `M = V` satisfy `G (κ (j W)) = G (κ (j U))`.
If `φ` vanishes on `ker G'`, then `U` is critical: along a curve of the class and the fibre with
differentiable coordinates, `G ∘ κ ∘ j` is constant near `0`, so its tangent `w` lies in `ker G'`,
and the derivative of the action is `φ w = 0`. -/
theorem isCriticalConfiguration_of_apply_eq_zero {C D E X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {j : C → E} {S : C → ℝ} {M : C → D} {R : Set C} {V : D} {U : C}
    (hUR : U ∈ R) (hMU : M U = V) {κ : E → X} (hκ : DifferentiableAt ℝ κ (j U)) {G : X → Y}
    {G' : X →L[ℝ] Y} (hG : HasFDerivAt G G' (κ (j U))) {f : X → ℝ} {φ : X →L[ℝ] ℝ}
    (hf : HasFDerivAt f φ (κ (j U))) {O : Set E} (hO : O ∈ 𝓝 (j U))
    (hSO : ∀ W, j W ∈ O → S W = f (κ (j W)))
    (hMO : ∀ W, j W ∈ O → W ∈ R → M W = V → G (κ (j W)) = G (κ (j U)))
    (hφ : ∀ v, G' v = 0 → φ v = 0) : IsCriticalConfiguration j S M R V U := by
  refine ⟨hUR, hMU, fun γ hγ0 hγ hjγ ↦ ?_⟩
  have hκ' : HasFDerivAt κ (fderiv ℝ κ (j U)) (j (γ 0)) := by
    rw [hγ0]
    exact hκ.hasFDerivAt
  have hξ := hκ'.comp_hasDerivAt (0 : ℝ) hjγ.hasDerivAt
  have hjc : Tendsto (fun t ↦ j (γ t)) (𝓝 0) (𝓝 (j U)) := by
    have h := hjγ.continuousAt.tendsto
    rwa [hγ0] at h
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), j (γ t) ∈ O ∧ γ t ∈ R ∧ M (γ t) = V :=
    (hjc.eventually (Filter.mem_of_superset hO fun _ h ↦ h)).and hγ
  have hG' : HasFDerivAt G G' (κ (j (γ 0))) := by
    rw [hγ0]
    exact hG
  have hf' : HasFDerivAt f φ (κ (j (γ 0))) := by
    rw [hγ0]
    exact hf
  have h2 := hG'.comp_hasDerivAt (0 : ℝ) hξ
  have h3 : HasDerivAt (fun t ↦ G (κ (j (γ t)))) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (G (κ (j U)))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    exact hMO (γ t) ht.1 ht.2.1 ht.2.2
  have hw := hφ _ (h2.unique h3)
  have h4 := (hf'.comp_hasDerivAt (0 : ℝ) hξ).congr_of_eventuallyEq
    (f := fun t ↦ f (κ (j (γ t)))) (f₁ := fun t ↦ S (γ t)) (by
      filter_upwards [hev] with t ht
      exact hSO (γ t) ht.1)
  rw [hw] at h4
  exact h4

/-- **Criticality pulls back along a map of configurations that scales the action** (the
symmetries and the covers of the variational problem): let `F : C → C'` send the configurations
of the class `R` in the fibre `M = V` into the class `R'` in the fibre `M' = V'`, with
`S' ∘ F = c S` for a constant `c ≠ 0`, and send curves with differentiable coordinates to curves
with differentiable coordinates. If `F U` is critical and `U ∈ R` with `M U = V`, then `U` is
critical: along a curve `γ` of the class and the fibre, `S' (F (γ t)) = c S (γ t)` is stationary
at `0`. -/
theorem IsCriticalConfiguration.of_comp {C D E C' D' E' : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] {j : C → E}
    {S : C → ℝ} {M : C → D} {R : Set C} {V : D} {U : C} {j' : C' → E'} {S' : C' → ℝ}
    {M' : C' → D'} {R' : Set C'} {V' : D'} {F : C → C'}
    (hU : IsCriticalConfiguration j' S' M' R' V' (F U)) (hUR : U ∈ R) (hMU : M U = V) {c : ℝ}
    (hc : c ≠ 0) (hS : ∀ W, S' (F W) = c * S W)
    (hRM : ∀ W, W ∈ R → M W = V → F W ∈ R' ∧ M' (F W) = V')
    (hj : ∀ γ : ℝ → C, DifferentiableAt ℝ (fun t ↦ j (γ t)) 0 →
      DifferentiableAt ℝ (fun t ↦ j' (F (γ t))) 0) : IsCriticalConfiguration j S M R V U := by
  refine ⟨hUR, hMU, fun γ hγ0 hγ hjγ ↦ ?_⟩
  have h1 := hU.2.2 (fun t ↦ F (γ t)) (by rw [hγ0]) (hγ.mono fun t ht ↦ hRM _ ht.1 ht.2) (hj γ hjγ)
  have h2 : HasDerivAt (fun t ↦ c⁻¹ * S' (F (γ t))) (c⁻¹ * 0) 0 := h1.const_mul c⁻¹
  simp only [hS, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, mul_zero] at h2
  exact h2

/-- **The criticality lift along a finite cover** (the criticality of the pull-back of a critical
configuration, reduced to its chart data): let `U` be a critical configuration of `S` in `R` with
the data `V`, read in a submersion chart `Ψ` at `x₀` (constraint `G` with strict derivative `G₀`,
`φ` the derivative of `S ∘ Ψ`); let `U'` lie in `R'` with `M' U' = V'`, read in a coordinate chart
`κ` (constraint `G'` with derivative `G₀'`, action `f` with derivative `φ'`) on a neighbourhood of
`j' U'`; let a finite group `H` act on the chart spaces of `U'` with `G₀'` equivariant and `φ'`
invariant, the invariant vectors being the image of `J`, with `G₀' ∘ J = J_D ∘ G₀` (`J_D`
injective, its image fixed by the action) and `φ' ∘ J = c φ`. If `G₀'` is onto, then `U'` is
critical: `G₀` is onto (`ContinuousLinearMap.surjective_of_sum`), `φ` vanishes on `ker G₀`
(`IsCriticalConfiguration.apply_eq_zero_of_submersion`), hence `φ'` on `ker G₀'`
(`ContinuousLinearMap.apply_eq_zero_of_sum_of_apply_eq_zero`), and `U'` is critical
(`isCriticalConfiguration_of_apply_eq_zero`). -/
theorem isCriticalConfiguration_of_cover {C D E X Y C' D' E' X' Y' H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [AddGroup H] [Finite H]
    {j : C → E} {S : C → ℝ} {M : C → D} {R : Set C} {V : D} {U : C}
    (hU : IsCriticalConfiguration j S M R V U) {Ψ : X → C} {x₀ : X} (hΨ : Ψ x₀ = U)
    {G : X → Y} {G₀ : X →L[ℝ] Y} (hG : HasStrictFDerivAt G G₀ x₀)
    (hfib : ∀ᶠ x in 𝓝 x₀, G x = G x₀ → Ψ x ∈ R ∧ M (Ψ x) = V)
    (hj : DifferentiableAt ℝ (fun x ↦ j (Ψ x)) x₀) {φ : X →L[ℝ] ℝ}
    (hS : HasFDerivAt (fun x ↦ S (Ψ x)) φ x₀)
    {j' : C' → E'} {S' : C' → ℝ} {M' : C' → D'} {R' : Set C'} {V' : D'} {U' : C'}
    (hUR' : U' ∈ R') (hMU' : M' U' = V') {κ : E' → X'} (hκ : DifferentiableAt ℝ κ (j' U'))
    {G' : X' → Y'} {G₀' : X' →L[ℝ] Y'} (hG' : HasFDerivAt G' G₀' (κ (j' U'))) {f : X' → ℝ}
    {φ' : X' →L[ℝ] ℝ} (hf : HasFDerivAt f φ' (κ (j' U'))) {O : Set E'} (hO : O ∈ 𝓝 (j' U'))
    (hSO : ∀ W, j' W ∈ O → S' W = f (κ (j' W)))
    (hMO : ∀ W, j' W ∈ O → W ∈ R' → M' W = V' → G' (κ (j' W)) = G' (κ (j' U')))
    (T : H → X' →L[ℝ] X') (hT : ∀ g h, T (g + h) = (T g).comp (T h)) (T' : H → Y' →L[ℝ] Y')
    (hGT : ∀ h, G₀'.comp (T h) = (T' h).comp G₀') (J : X →L[ℝ] X') (JD : Y →L[ℝ] Y')
    (hJD : Function.Injective JD) (hGJ : G₀'.comp J = JD.comp G₀)
    (hfix : ∀ x', (∀ h, T h x' = x') → ∃ x, J x = x') (hT'JD : ∀ h, (T' h).comp JD = JD)
    (hφT : ∀ h, φ'.comp (T h) = φ') (c : ℝ) (hφJ : φ'.comp J = c • φ)
    (hsurj : Function.Surjective G₀') : IsCriticalConfiguration j' S' M' R' V' U' := by
  have hG₀ : G₀.range = ⊤ := LinearMap.range_eq_top.2
    (ContinuousLinearMap.surjective_of_sum T hT T' hGT J JD hJD hGJ hfix hT'JD hsurj)
  exact isCriticalConfiguration_of_apply_eq_zero hUR' hMU' hκ hG' hf hO hSO hMO
    (ContinuousLinearMap.apply_eq_zero_of_sum_of_apply_eq_zero T hT T' hGT J JD hJD hGJ hfix hφT
      c hφJ (hU.apply_eq_zero_of_submersion hΨ hG hG₀ hfib hj hS))

/-- **Witness of the hypotheses of `isCriticalConfiguration_of_cover`**, all together, with the
group `ℤ/2` acting by the swap of two copies. Downstairs: configurations `c ∈ ℝ²`, the action and
the data `c₁ + c₂` (the data `1`), the configuration `U = (1/2, 1/2)` (minimal, hence critical:
the action is constant on the fibre), the identity chart, `φ = dc₁ + dc₂`. Cover: two copies
of `ℝ²`, the action `a₁ + a₂ + b₁ + b₂`, the data of both copies, `U' = (U, U)`; `J` and `J_D` are
the diagonals and `c = 2`.
Exercises: (i) premise satisfiability only (the premises hold jointly; the conclusion is not
claimed to be beyond an elementary argument). -/
example : IsCriticalConfiguration (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w)
    (fun w ↦ (w.1.1 + w.1.2) + (w.2.1 + w.2.2)) (fun w ↦ (w.1.1 + w.1.2, w.2.1 + w.2.2))
    Set.univ ((1 : ℝ), (1 : ℝ)) (((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 / 2 : ℝ), (1 / 2 : ℝ))) := by
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℝ × ℝ →L[ℝ] ℝ, ∀ c, G₀ c = c.1 + c.2 :=
    ⟨ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ, fun _ ↦ rfl⟩
  obtain ⟨sw, hsw⟩ : ∃ sw : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ), ∀ w, sw w = (w.2, w.1) :=
    ⟨(ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).prod
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)), fun _ ↦ rfl⟩
  obtain ⟨sw', hsw'⟩ : ∃ sw' : ℝ × ℝ →L[ℝ] ℝ × ℝ, ∀ y, sw' y = (y.2, y.1) :=
    ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ), fun _ ↦ rfl⟩
  obtain ⟨G₀', hG₀'⟩ : ∃ G₀' : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ × ℝ, ∀ w, G₀' w = (G₀ w.1, G₀ w.2) :=
    ⟨(G₀.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
      (G₀.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))), fun _ ↦ rfl⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ, ∀ w, φ' w = G₀ w.1 + G₀ w.2 :=
    ⟨G₀.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
      G₀.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)), fun _ ↦ rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ), ∀ x, J x = (x, x) :=
    ⟨(ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)), fun _ ↦ rfl⟩
  obtain ⟨JD, hJD⟩ : ∃ JD : ℝ →L[ℝ] ℝ × ℝ, ∀ y, JD y = (y, y) :=
    ⟨(ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ), fun _ ↦ rfl⟩
  have h2 : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let T : ZMod 2 → (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := fun h ↦
    if h = 0 then ContinuousLinearMap.id ℝ _ else sw
  let T' : ZMod 2 → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun h ↦
    if h = 0 then ContinuousLinearMap.id ℝ _ else sw'
  have hU : IsCriticalConfiguration (fun c : ℝ × ℝ ↦ c) (fun c ↦ G₀ c) (fun c ↦ G₀ c) Set.univ
      (1 : ℝ) ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
    have hmin : IsMinimalConfiguration (fun c ↦ G₀ c) (fun c ↦ G₀ c) Set.univ (1 : ℝ)
        ((1 / 2 : ℝ), (1 / 2 : ℝ)) :=
      ⟨Set.mem_univ _, by simp only [hG₀]; norm_num, fun c _ hc ↦ by
        simp only [hG₀] at hc ⊢
        rw [hc]
        norm_num⟩
    exact hmin.isCriticalConfiguration (S' := fun c ↦ G₀ c) (fun _ ↦ rfl)
      G₀.differentiableAt
  have hT : ∀ g h, T (g + h) = (T g).comp (T h) := by
    intro g h
    rcases h2 g with rfl | rfl <;> rcases h2 h with rfl | rfl <;>
      exact ContinuousLinearMap.ext fun w ↦ by simp [T, h11, h10, hsw]
  have hGT : ∀ h, G₀'.comp (T h) = (T' h).comp G₀' := by
    intro h
    rcases h2 h with rfl | rfl <;>
      exact ContinuousLinearMap.ext fun w ↦ by simp [T, T', h10, hsw, hsw', hG₀']
  have hfix : ∀ x', (∀ h, T h x' = x') → ∃ x, J x = x' := by
    intro x' hx'
    have h1 := hx' 1
    simp only [T, h10, ite_false, hsw] at h1
    exact ⟨x'.1, by rw [hJ]; exact Prod.ext rfl (congrArg Prod.fst h1).symm⟩
  have hT'JD : ∀ h, (T' h).comp JD = JD := by
    intro h
    rcases h2 h with rfl | rfl <;>
      exact ContinuousLinearMap.ext fun y ↦ by simp [T', h10, hsw', hJD]
  have hφT : ∀ h, φ'.comp (T h) = φ' := by
    intro h
    rcases h2 h with rfl | rfl <;>
      exact ContinuousLinearMap.ext fun w ↦ by simp [T, h10, hsw, hφ', add_comm]
  have hφJ : φ'.comp J = (2 : ℝ) • G₀ :=
    ContinuousLinearMap.ext fun x ↦ by simp [hφ', hJ]; ring
  have hsurj : Function.Surjective G₀' := fun y ↦
    ⟨((y.1, 0), (y.2, 0)), by simp [hG₀', hG₀]⟩
  have hGJ : G₀'.comp J = JD.comp G₀ :=
    ContinuousLinearMap.ext fun x ↦ by simp [hG₀', hJ, hJD]
  have hS' : ∀ W : (ℝ × ℝ) × (ℝ × ℝ), (W.1.1 + W.1.2) + (W.2.1 + W.2.2) = φ' W := fun W ↦ by
    rw [hφ', hG₀, hG₀]
  have hM' : ∀ W : (ℝ × ℝ) × (ℝ × ℝ), W ∈ Set.univ →
      (W.1.1 + W.1.2, W.2.1 + W.2.2) = ((1 : ℝ), (1 : ℝ)) →
      G₀' W = G₀' (((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 / 2 : ℝ), (1 / 2 : ℝ))) := fun W _ hW ↦ by
    simp only [hG₀', hG₀]
    rw [hW]
    norm_num
  exact isCriticalConfiguration_of_cover hU (Ψ := fun c ↦ c) rfl G₀.hasStrictFDerivAt
    (Filter.Eventually.of_forall fun x hx ↦ ⟨Set.mem_univ _, hx.trans (by rw [hG₀]; norm_num)⟩)
    differentiableAt_id G₀.hasFDerivAt (Set.mem_univ _) (by norm_num) (κ := fun w ↦ w)
    differentiableAt_id G₀'.hasFDerivAt φ'.hasFDerivAt Filter.univ_mem (fun W _ ↦ hS' W)
    (fun W _ hR hW ↦ hM' W hR hW) T hT T' hGT J JD
    (fun a b h ↦ by have := congrArg Prod.fst h; rwa [hJD, hJD] at this) hGJ hfix hT'JD hφT 2
    hφJ hsurj

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.IsCriticalConfiguration.apply_eq_zero_of_submersion' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsCriticalConfiguration.apply_eq_zero_of_submersion

/-- info:
'LatticeGauge.isCriticalConfiguration_of_apply_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_of_apply_eq_zero

/-- info:
'LatticeGauge.IsCriticalConfiguration.of_comp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsCriticalConfiguration.of_comp

/-- info:
'LatticeGauge.isCriticalConfiguration_of_cover' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_of_cover
