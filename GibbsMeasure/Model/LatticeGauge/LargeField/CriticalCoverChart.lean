/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalCover
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryChart

/-!
# Criticality along finite covers in the exponential charts of `SU(n)`

The chart data that `isCriticalConfiguration_of_cover` consumes, for `SU(n)`-valued fields on
finite index sets: the exponential chart `x ↦ (exp (i x l) U l)_l` on the traceless self-adjoint
fields, its local inverse on the link matrices, and the logarithmic chart
`D ↦ ((-i log (V(b)⋆ D(b)))₀)_b` of the data.

* `HasStrictFDerivAt.of_comp_eq_comp`: a strict derivative descends along an injective map of the
  values with a continuous linear left inverse;
* `eventually_mem_and_eq_of_tracelessPart_seriesLog_eq`: near a configuration of the class, the
  level set of the logarithmic chart of the data is the fibre of the data.
-/

@[expose] public section

open Filter Topology Matrix.specialUnitaryGroup
open scoped Matrix.Norms.L2Operator

/-- **A strict derivative descends along an injective map of the values**: if `G' (J x) = JD (G x)`,
`JI ∘ JD = id` and `G'` has the strict derivative `G₀'` at `J x₀`, then `G` has the strict
derivative `JI ∘ G₀' ∘ J` at `x₀`, and `G₀' ∘ J = JD ∘ JI ∘ G₀' ∘ J`. -/
theorem HasStrictFDerivAt.of_comp_eq_comp {𝕜 E E' F F' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {G : E → F} {G' : E' → F'} {J : E →L[𝕜] E'} {JD : F →L[𝕜] F'} {JI : F' →L[𝕜] F}
    {G₀' : E' →L[𝕜] F'} {x₀ : E} (hG' : HasStrictFDerivAt G' G₀' (J x₀))
    (hJI : ∀ y, JI (JD y) = y) (hGJ : ∀ x, G' (J x) = JD (G x)) :
    HasStrictFDerivAt G (JI.comp (G₀'.comp J)) x₀ ∧
      G₀'.comp J = JD.comp (JI.comp (G₀'.comp J)) := by
  have hGe : G = fun x ↦ JI (G' (J x)) := funext fun x ↦ by rw [hGJ, hJI]
  have hG : HasStrictFDerivAt G (JI.comp (G₀'.comp J)) x₀ := by
    rw [hGe]
    exact JI.hasStrictFDerivAt.comp x₀ (hG'.comp x₀ J.hasStrictFDerivAt)
  refine ⟨hG, ?_⟩
  have h1 := hG'.hasFDerivAt.comp x₀ J.hasFDerivAt
  have h2 := JD.hasFDerivAt.comp x₀ hG.hasFDerivAt
  have e : G' ∘ J = JD ∘ G := funext hGJ
  rw [e] at h1
  exact h1.unique h2

namespace LatticeGauge

/-- **The level set of the logarithmic chart of the data is the fibre of the data near a
configuration of the class**: if `Ψ x₀ = U`, `R` is a neighbourhood of `U`, `M U = V` and the data
`M (Ψ x)` are continuous at `x₀`, then near `x₀` every `x` with
`G x = G x₀`, `G x b = (-i log (V(b)⋆ M (Ψ x) b))₀`, has `Ψ x ∈ R` and `M (Ψ x) = V`
(`Matrix.specialUnitaryGroup.eq_of_tracelessPart_selfAdjointPartL_seriesLog_star_mul_eq_zero`). -/
theorem eventually_mem_and_eq_of_tracelessPart_seriesLog_eq {n X Λ κ : Type*} [Fintype n]
    [DecidableEq n] [TopologicalSpace X] {β : κ → Type*} [Finite κ] [∀ i, Finite (β i)]
    {Ψ : X → Λ → Matrix.specialUnitaryGroup n ℂ} {x₀ : X} {U : Λ → Matrix.specialUnitaryGroup n ℂ}
    (hΨc : ContinuousAt Ψ x₀) (hΨ0 : Ψ x₀ = U) {R : Set (Λ → Matrix.specialUnitaryGroup n ℂ)}
    (hRU : R ∈ 𝓝 U)
    {M : (Λ → Matrix.specialUnitaryGroup n ℂ) → ∀ i, β i → Matrix.specialUnitaryGroup n ℂ}
    {V : ∀ i, β i → Matrix.specialUnitaryGroup n ℂ} (hMU : M U = V)
    (hMc : ∀ i b, ContinuousAt (fun x ↦ (M (Ψ x) i b : Matrix n n ℂ)) x₀)
    {G : X → ∀ i, β i → Matrix.tracelessSelfAdjoint n}
    (hG : ∀ x i b, G x i b = Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
      ((-Complex.I) • NormedSpace.seriesLog ℂ
        (star (V i b : Matrix n n ℂ) * (M (Ψ x) i b : Matrix n n ℂ))))) :
    ∀ᶠ x in 𝓝 x₀, G x = G x₀ → Ψ x ∈ R ∧ M (Ψ x) = V := by
  have hst : ∀ v : Matrix.specialUnitaryGroup n ℂ, star (v : Matrix n n ℂ) * v = 1 := fun v ↦
    Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.1 v.2).1
  have hR0 : ∀ᶠ x in 𝓝 x₀, Ψ x ∈ R := by
    have h := hΨc.tendsto
    rw [hΨ0] at h
    exact h.eventually hRU
  have hnear : ∀ᶠ x in 𝓝 x₀, ∀ i b, ‖star (V i b : Matrix n n ℂ) *
      (M (Ψ x) i b : Matrix n n ℂ) - 1‖ < 2 / (5 * (Fintype.card n + 1)) := by
    refine Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun b ↦ ?_
    have hc : ContinuousAt (fun x ↦ ‖star (V i b : Matrix n n ℂ) *
        (M (Ψ x) i b : Matrix n n ℂ) - 1‖) x₀ :=
      ((continuousAt_const.mul (hMc i b)).sub continuousAt_const).norm
    have h0 : ‖star (V i b : Matrix n n ℂ) * (M (Ψ x₀) i b : Matrix n n ℂ) - 1‖ <
        2 / (5 * (Fintype.card n + 1)) := by
      rw [hΨ0, hMU, hst, sub_self, norm_zero]
      positivity
    exact hc.eventually (gt_mem_nhds h0)
  have hG0 : G x₀ = 0 := by
    funext i b
    rw [hG, hΨ0, hMU, hst, NormedSpace.seriesLog_one, smul_zero, map_zero, map_zero]
    rfl
  filter_upwards [hR0, hnear] with x hxR hxn hGx
  refine ⟨hxR, funext fun i ↦ funext fun b ↦ ?_⟩
  have h := congrFun (congrFun (hGx.trans hG0) i) b
  rw [hG] at h
  exact eq_of_tracelessPart_selfAdjointPartL_seriesLog_star_mul_eq_zero (hxn i b) h

/-- **Criticality lifts along a finite cover, in the exponential charts of `SU(n)`** (the chart
data of `isCriticalConfiguration_of_cover`): let `p : Λ' → Λ` have a section `sΛ`, let a finite
group `H` act on `Λ'` by `τ` over `p`, transitively on the fibres, and let the data indices be
related by `q` with a section `sβ` and an action `σ` of `H` over `q`. Let `S' (W ∘ p) = c S W`,
`S'` be `H`-invariant and a function `F` of the matrices differentiable at `U ∘ p`, let the data
maps be natural under `p` and `H`-equivariant, and let the class `R`, a neighbourhood of `U`, pull
back into `R'`. If `U` is critical, then `U ∘ p` is critical, provided the data map of the cover
in the exponential chart at `U ∘ p` has a strict derivative `D₀` at `0` with `x ↦ (-i V'⋆ D₀ x)₀`
onto. Charts: `Ψ x = (exp (i x l) U l)_l` downstairs, the local inverse of the exponential chart
upstairs (`exists_localInverse_expTracelessPart_mul`), the logarithmic charts of the data as
constraints. -/
theorem isCriticalConfiguration_comp_of_specialUnitary_cover {n Λ Λ' κ H : Type*} [Fintype n]
    [DecidableEq n] {β β' : κ → Type*} [Finite Λ] [Finite Λ'] [Finite κ]
    [∀ i, Finite (β i)] [∀ i, Finite (β' i)] [AddGroup H] [Finite H] {p : Λ' → Λ}
    {sΛ : Λ → Λ'} (hpsΛ : ∀ l, p (sΛ l) = l) {τ : H → Λ' → Λ'}
    (hτ : ∀ g h l, τ (g + h) l = τ h (τ g l)) (hτp : ∀ h l, p (τ h l) = p l)
    (horb : ∀ l₁ l₂, p l₁ = p l₂ → ∃ h, τ h l₁ = l₂) {q : ∀ i, β' i → β i}
    {sβ : ∀ i, β i → β' i} (hqs : ∀ i b, q i (sβ i b) = b) {σ : H → ∀ i, β' i → β' i}
    (hσq : ∀ h i b, q i (σ h i b) = q i b) {S : (Λ → Matrix.specialUnitaryGroup n ℂ) → ℝ}
    {M : (Λ → Matrix.specialUnitaryGroup n ℂ) → ∀ i, β i → Matrix.specialUnitaryGroup n ℂ}
    {R : Set (Λ → Matrix.specialUnitaryGroup n ℂ)}
    {V : ∀ i, β i → Matrix.specialUnitaryGroup n ℂ}
    {S' : (Λ' → Matrix.specialUnitaryGroup n ℂ) → ℝ}
    {M' : (Λ' → Matrix.specialUnitaryGroup n ℂ) → ∀ i, β' i → Matrix.specialUnitaryGroup n ℂ}
    {R' : Set (Λ' → Matrix.specialUnitaryGroup n ℂ)}
    {V' : ∀ i, β' i → Matrix.specialUnitaryGroup n ℂ} (hV' : ∀ i b, V' i b = V i (q i b))
    {c : ℝ} (hc : c ≠ 0) (hS : ∀ W, S' (fun l ↦ W (p l)) = c * S W)
    (hSτ : ∀ h W, S' (fun l ↦ W (τ h l)) = S' W)
    (hM : ∀ W, M' (fun l ↦ W (p l)) = fun i b ↦ M W i (q i b))
    (hMτ : ∀ h W, M' (fun l ↦ W (τ h l)) = fun i b ↦ M' W i (σ h i b))
    (hR : ∀ W, W ∈ R → (fun l ↦ W (p l)) ∈ R') {U : Λ → Matrix.specialUnitaryGroup n ℂ}
    (hU : IsCriticalConfiguration (fun (W : Λ → Matrix.specialUnitaryGroup n ℂ) l ↦
      (W l : Matrix n n ℂ)) S M R V U) (hRU : R ∈ 𝓝 U)
    {F : (Λ' → Matrix n n ℂ) → ℝ} (hSF : ∀ W, S' W = F fun l ↦ (W l : Matrix n n ℂ))
    (hF : DifferentiableAt ℝ F fun l ↦ (U (p l) : Matrix n n ℂ))
    (hsurj : ∃ D₀ : (Λ' → Matrix.tracelessSelfAdjoint n) →L[ℝ] ((i : κ) → β' i → Matrix n n ℂ),
      HasStrictFDerivAt (fun (x : Λ' → Matrix.tracelessSelfAdjoint n) i b ↦
        (M' (fun l ↦ expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U (p l)) i b :
          Matrix n n ℂ)) D₀ 0 ∧
      Function.Surjective fun (x : Λ' → Matrix.tracelessSelfAdjoint n) (i : κ) (b : β' i) ↦
        Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
          ((-Complex.I) • (star (V' i b : Matrix n n ℂ) * D₀ x i b)))) :
    IsCriticalConfiguration (fun (W : Λ' → Matrix.specialUnitaryGroup n ℂ) l ↦
      (W l : Matrix n n ℂ)) S' M' R' V' fun l ↦ U (p l) := by
  have := Fintype.ofFinite Λ
  have := Fintype.ofFinite Λ'
  have := Fintype.ofFinite κ
  have : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  have : ∀ i, Fintype (β' i) := fun i ↦ Fintype.ofFinite (β' i)
  have : CompleteSpace (Matrix.tracelessSelfAdjoint n) := FiniteDimensional.complete ℝ _
  obtain ⟨D₀, hD, hD₀⟩ := hsurj
  have hE0 : ∀ u : Matrix.specialUnitaryGroup n ℂ,
      expTracelessPart (Matrix.tracelessToSelfAdjoint n 0) * u = u := fun u ↦ by
    rw [map_zero, expTracelessPart_zero, one_mul]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Λ → Matrix.tracelessSelfAdjoint n) → Λ → Matrix.specialUnitaryGroup n ℂ,
      ∀ x l, Ψ x l = expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨Ψ', hΨ'⟩ : ∃ Ψ' : (Λ' → Matrix.tracelessSelfAdjoint n) → Λ' →
      Matrix.specialUnitaryGroup n ℂ,
      ∀ x l, Ψ' x l = expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U (p l) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hΨ0 : Ψ 0 = U := funext fun l ↦ by rw [hΨ, Pi.zero_apply, hE0]
  have hΨ'0 : Ψ' 0 = fun l ↦ U (p l) := funext fun l ↦ by rw [hΨ', Pi.zero_apply, hE0]
  have hMU' : M' (fun l ↦ U (p l)) = V' := by
    rw [hM, hU.2.1]
    funext i b
    exact (hV' i b).symm
  -- the logarithmic chart of the data of the cover
  have hDΨ : (fun (x : Λ' → Matrix.tracelessSelfAdjoint n) i b ↦ (M' (fun l ↦ expTracelessPart
      (Matrix.tracelessToSelfAdjoint n (x l)) * U (p l)) i b : Matrix n n ℂ)) =
      fun x i b ↦ (M' (Ψ' x) i b : Matrix n n ℂ) := by
    funext x i b
    rw [show Ψ' x = fun l ↦ expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U (p l)
      from funext (hΨ' x)]
  rw [hDΨ] at hD
  obtain ⟨G₀', hG₀', hG's⟩ := hD.exists_tracelessPart_selfAdjointPartL_seriesLog_star_mul_pi
    (V := V') fun i b ↦ by simp only [hΨ'0, hMU']
  obtain ⟨G', hG'⟩ : ∃ G' : (Λ' → Matrix.tracelessSelfAdjoint n) →
      (i : κ) → β' i → Matrix.tracelessSelfAdjoint n, ∀ x i b, G' x i b =
        Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) ((-Complex.I) •
          NormedSpace.seriesLog ℂ
            (star (V' i b : Matrix n n ℂ) * (M' (Ψ' x) i b : Matrix n n ℂ)))) :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hG's' : HasStrictFDerivAt G' G₀' 0 := by
    have e : G' = fun x i b ↦ Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
        ((-Complex.I) • NormedSpace.seriesLog ℂ
          (star (V' i b : Matrix n n ℂ) * (M' (Ψ' x) i b : Matrix n n ℂ)))) :=
      funext fun x ↦ funext fun i ↦ funext fun b ↦ hG' x i b
    rw [e]
    exact hG's
  have hsurj' : Function.Surjective G₀' := fun y ↦ (hD₀ y).imp fun x hx ↦ by
    funext i b
    rw [hG₀']
    exact congrFun (congrFun hx i) b
  -- the local inverse of the exponential chart of the cover, and the action in it
  obtain ⟨ch, O, hchd, hch0, hO, hΨch⟩ := exists_localInverse_expTracelessPart_mul fun l ↦ U (p l)
  have hΨch' : ∀ W, (fun l ↦ (W l : Matrix n n ℂ)) ∈ O →
      Ψ' (ch fun l ↦ (W l : Matrix n n ℂ)) = W := fun W hW ↦
    (funext fun l ↦ hΨ' _ l).trans (hΨch W hW)
  obtain ⟨f, hf⟩ : ∃ f : (Λ' → Matrix.tracelessSelfAdjoint n) → ℝ, ∀ x, f x = S' (Ψ' x) :=
    ⟨_, fun _ ↦ rfl⟩
  have hfd : DifferentiableAt ℝ f 0 := by
    have hc := differentiableAt_coe_expTracelessPart_mul_zero fun l ↦ U (p l)
    have hc0 : (fun (x : Λ' → Matrix.tracelessSelfAdjoint n) (l : Λ') ↦
        ((expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U (p l) :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) 0 =
        fun l ↦ (U (p l) : Matrix n n ℂ) := funext fun l ↦ by simp only [Pi.zero_apply, hE0]
    have hF0 : DifferentiableAt ℝ F ((fun (x : Λ' → Matrix.tracelessSelfAdjoint n) (l : Λ') ↦
        ((expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U (p l) :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) 0) := by
      rw [hc0]
      exact hF
    have h := hF0.comp (0 : Λ' → Matrix.tracelessSelfAdjoint n) hc
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, hf, hSF, hΨ']
  have hf0 : HasFDerivAt f (fderiv ℝ f 0) 0 := hfd.hasFDerivAt
  have hfch : HasFDerivAt f (fderiv ℝ f 0) (ch fun l ↦ (U (p l) : Matrix n n ℂ)) := by
    rw [hch0]
    exact hf0
  have hSO : ∀ W, (fun l ↦ (W l : Matrix n n ℂ)) ∈ O →
      S' W = f (ch fun l ↦ (W l : Matrix n n ℂ)) := fun W hW ↦ by rw [hf, hΨch' W hW]
  have hG'ch : HasFDerivAt G' G₀' (ch fun l ↦ (U (p l) : Matrix n n ℂ)) := by
    rw [hch0]
    exact hG's'.hasFDerivAt
  have hMO : ∀ W, (fun l ↦ (W l : Matrix n n ℂ)) ∈ O → W ∈ R' → M' W = V' →
      G' (ch fun l ↦ (W l : Matrix n n ℂ)) = G' (ch fun l ↦ (U (p l) : Matrix n n ℂ)) :=
    fun W hW _ hMW ↦ by
      rw [hch0]
      funext i b
      rw [hG', hG', hΨch' W hW, hΨ'0, hMW, hMU']
  -- the continuous linear maps of the cover and of the deck group
  obtain ⟨J, hJ⟩ : ∃ J : (Λ → Matrix.tracelessSelfAdjoint n) →L[ℝ]
      (Λ' → Matrix.tracelessSelfAdjoint n), ∀ x l, J x l = x (p l) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ContinuousLinearMap.proj (R := ℝ) (p l), fun _ _ ↦ rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : H → (Λ' → Matrix.tracelessSelfAdjoint n) →L[ℝ]
      (Λ' → Matrix.tracelessSelfAdjoint n), ∀ h x l, T h x l = x (τ h l) :=
    ⟨fun h ↦ ContinuousLinearMap.pi fun l ↦ ContinuousLinearMap.proj (R := ℝ) (τ h l),
      fun _ _ _ ↦ rfl⟩
  obtain ⟨JD, hJD⟩ : ∃ JD : ((i : κ) → β i → Matrix.tracelessSelfAdjoint n) →L[ℝ]
      ((i : κ) → β' i → Matrix.tracelessSelfAdjoint n), ∀ y i b, JD y i b = y i (q i b) :=
    ⟨ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun b ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Matrix.tracelessSelfAdjoint n)
        (q i b)).comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun i ↦ β i → Matrix.tracelessSelfAdjoint n) i), fun _ _ _ ↦ rfl⟩
  obtain ⟨JI, hJI⟩ : ∃ JI : ((i : κ) → β' i → Matrix.tracelessSelfAdjoint n) →L[ℝ]
      ((i : κ) → β i → Matrix.tracelessSelfAdjoint n), ∀ y i b, JI y i b = y i (sβ i b) :=
    ⟨ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun b ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Matrix.tracelessSelfAdjoint n)
        (sβ i b)).comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun i ↦ β' i → Matrix.tracelessSelfAdjoint n) i), fun _ _ _ ↦ rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : H → ((i : κ) → β' i → Matrix.tracelessSelfAdjoint n) →L[ℝ]
      ((i : κ) → β' i → Matrix.tracelessSelfAdjoint n), ∀ h y i b, T' h y i b = y i (σ h i b) :=
    ⟨fun h ↦ ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun b ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Matrix.tracelessSelfAdjoint n)
        (σ h i b)).comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun i ↦ β' i → Matrix.tracelessSelfAdjoint n) i), fun _ _ _ _ ↦ rfl⟩
  have hΨJ : ∀ x, Ψ' (J x) = fun l ↦ Ψ x (p l) := fun x ↦ funext fun l ↦ by
    simp only [hΨ', hJ, hΨ]
  have hΨT : ∀ h x, Ψ' (T h x) = fun l ↦ Ψ' x (τ h l) := fun h x ↦ funext fun l ↦ by
    simp only [hΨ', hT, hτp]
  have hTadd : ∀ g h, T (g + h) = (T g).comp (T h) := fun g h ↦
    ContinuousLinearMap.ext fun x ↦ funext fun l ↦ by
      rw [ContinuousLinearMap.comp_apply, hT, hT, hT, hτ]
  have hGT : ∀ h, G₀'.comp (T h) = (T' h).comp G₀' := fun h ↦ by
    have hG0 : HasFDerivAt G' G₀' (T h 0) := by
      rw [map_zero]
      exact hG's'.hasFDerivAt
    have h1 := hG0.comp (0 : Λ' → Matrix.tracelessSelfAdjoint n) (T h).hasFDerivAt
    have h2 := (T' h).hasFDerivAt.comp (0 : Λ' → Matrix.tracelessSelfAdjoint n) hG's'.hasFDerivAt
    have e : G' ∘ T h = T' h ∘ G' := funext fun x ↦ by
      funext i b
      simp only [Function.comp_apply, hT', hG', hΨT, hMτ h (Ψ' x), hV', hσq]
    rw [e] at h1
    exact h1.unique h2
  have hφT : ∀ h, (fderiv ℝ f 0).comp (T h) = fderiv ℝ f 0 := fun h ↦ by
    have hf0' : HasFDerivAt f (fderiv ℝ f 0) (T h 0) := by
      rw [map_zero]
      exact hf0
    have h1 := hf0'.comp (0 : Λ' → Matrix.tracelessSelfAdjoint n) (T h).hasFDerivAt
    have e : f ∘ T h = f := funext fun x ↦ by
      simp only [Function.comp_apply, hf, hΨT, hSτ h (Ψ' x)]
    rw [e] at h1
    exact h1.unique hf0
  have hT'JD : ∀ h, (T' h).comp JD = JD := fun h ↦ ContinuousLinearMap.ext fun y ↦ by
    funext i b
    simp only [ContinuousLinearMap.comp_apply, hT', hJD, hσq]
  have hJIJD : ∀ y, JI (JD y) = y := fun y ↦ by
    funext i b
    simp only [hJI, hJD, hqs]
  have hfix : ∀ x', (∀ h, T h x' = x') → ∃ x, J x = x' := fun x' hx' ↦
    ⟨fun l ↦ x' (sΛ l), funext fun l ↦ by
      obtain ⟨h, hh⟩ := horb l (sΛ (p l)) (hpsΛ (p l)).symm
      rw [hJ, ← hh, ← hT h x' l, hx' h]⟩
  -- the logarithmic chart of the data downstairs
  obtain ⟨G, hG⟩ : ∃ G : (Λ → Matrix.tracelessSelfAdjoint n) →
      (i : κ) → β i → Matrix.tracelessSelfAdjoint n, ∀ x i b, G x i b =
        Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) ((-Complex.I) •
          NormedSpace.seriesLog ℂ (star (V i b : Matrix n n ℂ) * (M (Ψ x) i b : Matrix n n ℂ)))) :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hGJ' : ∀ x, G' (J x) = JD (G x) := fun x ↦ by
    funext i b
    simp only [hG', hΨJ, hM (Ψ x), hJD, hG, hV']
  have hG0' : HasStrictFDerivAt G' G₀' (J 0) := by
    rw [map_zero]
    exact hG's'
  obtain ⟨hGs, hGJ⟩ := hG0'.of_comp_eq_comp hJIJD hGJ'
  have hΨc : ContinuousAt Ψ 0 := by
    have e : Ψ = fun x l ↦ expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l :=
      funext fun x ↦ funext (hΨ x)
    rw [e]
    exact (continuous_pi fun l ↦ (continuous_expTracelessPart.comp
      ((Matrix.tracelessToSelfAdjoint n).continuous.comp (continuous_apply l))).mul
        continuous_const).continuousAt
  have hMc : ∀ i b, ContinuousAt (fun x ↦ (M (Ψ x) i b : Matrix n n ℂ)) 0 := fun i b ↦ by
    have hc0 : ContinuousAt (fun x i b ↦ (M' (Ψ' x) i b : Matrix n n ℂ)) (J 0) := by
      rw [map_zero]
      exact hD.continuousAt
    have h1 := ((continuous_apply (A := fun _ : β' i ↦ Matrix n n ℂ) (sβ i b)).comp
      (continuous_apply (A := fun i ↦ β' i → Matrix n n ℂ) i)).continuousAt.comp
        (hc0.comp J.continuous.continuousAt)
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, hΨJ, hM (Ψ x), hqs]
  have hfib := eventually_mem_and_eq_of_tracelessPart_seriesLog_eq hΨc hΨ0 hRU hU.2.1 hMc hG
  -- the action downstairs
  have hSΨ : HasFDerivAt (fun x ↦ S (Ψ x)) (c⁻¹ • (fderiv ℝ f 0).comp J) 0 := by
    have hf0' : HasFDerivAt f (fderiv ℝ f 0) (J 0) := by
      rw [map_zero]
      exact hf0
    have h := (hf0'.comp (0 : Λ → Matrix.tracelessSelfAdjoint n) J.hasFDerivAt).const_mul c⁻¹
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, hf, hΨJ, hS (Ψ x), ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hφJ : (fderiv ℝ f 0).comp J = c • c⁻¹ • (fderiv ℝ f 0).comp J := by
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hj : DifferentiableAt ℝ (fun x l ↦ (Ψ x l : Matrix n n ℂ)) 0 := by
    have e : (fun x l ↦ (Ψ x l : Matrix n n ℂ)) = fun (x : Λ → Matrix.tracelessSelfAdjoint n) l ↦
        ((expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) :=
      funext fun x ↦ funext fun l ↦ by rw [hΨ]
    rw [e]
    exact differentiableAt_coe_expTracelessPart_mul_zero U
  exact isCriticalConfiguration_of_cover hU hΨ0 hGs hfib hj hSΨ (hR U hU.1) hMU' hchd hG'ch hfch
    hO hSO hMO T hTadd T' hGT J JD (Function.LeftInverse.injective hJIJD) hGJ hfix hT'JD hφT c hφJ
    hsurj'

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'HasStrictFDerivAt.of_comp_eq_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasStrictFDerivAt.of_comp_eq_comp

/-- info:
'LatticeGauge.eventually_mem_and_eq_of_tracelessPart_seriesLog_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventually_mem_and_eq_of_tracelessPart_seriesLog_eq

/-- info:
'LatticeGauge.isCriticalConfiguration_comp_of_specialUnitary_cover'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_comp_of_specialUnitary_cover
