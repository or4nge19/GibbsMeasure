/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.CommonFibre
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiWithDensity
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Local fibre charts from a change of variables

The constrained kernels of a nonlinear average `M : X → Y` are read off a local chart
`(y, ξ) ↦ Θ(y, ξ)` with `M ∘ Θ = fst` (`MeasureTheory.Measure.IsLocalFibreChart`). This file
builds such a chart from three pieces of data, each of which is a separate theorem for the
special unitary block average:

* **a change of variables** `G : P → E` between real spaces of the same dimension, differentiable
  and injective on `s` with injective derivative: `λ_E|_{G(s)} = G_*((λ_P|_s).withDensity j)` with
  `j ≠ 0` a.e. (`exists_restrict_image_eq_map_withDensity`; Mathlib's
  `map_withDensity_abs_det_fderiv_eq_addHaar`, transported along a linear equivalence `P ≃ E`
  with the Haar scalar factor);
* **exponential coordinates on `X`**: `μ|_{exp(T)} = exp_*((λ_E|_T).withDensity ρ_X)`; composed
  with the change of variables this is `μ|_{exp(G(s))} = (exp ∘ G)_*((λ_P|_s).withDensity
  (j · ρ_X ∘ G))` (`restrict_image_comp_eq_map_withDensity`);
* **exponential coordinates on `Y`** with `0 < ρ_Y < ∞` a.e. and the **fibre relation**
  `M(Γ(b, ξ)) = exp_Y(b)` on `A' × S`: then `Θ(y, ξ) = Γ(log_Y y, ξ)` is a local fibre chart over
  `exp_Y(A')` with skeleton `λ_K|_S` and Jacobian `j_Γ / ρ_Y` (`isLocalFibreChart_of_density`).
-/

@[expose] public section

open MeasureTheory Measure Set Module
open scoped ENNReal NNReal

/-- **An injective endomorphism of a finite-dimensional space has nonzero determinant.** -/
theorem ContinuousLinearMap.det_ne_zero_of_injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E →L[ℝ] E} (hf : Function.Injective f) :
    f.det ≠ 0 :=
  ((LinearMap.isUnit_iff_isUnit_det _).1
    ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hf))).ne_zero

/-- **An endomorphism with nonzero determinant is injective.** -/
theorem ContinuousLinearMap.injective_of_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E →L[ℝ] E} (hf : f.det ≠ 0) :
    Function.Injective f :=
  LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hf)))

namespace MeasureTheory

/-! ### Change of variables between spaces of the same dimension -/

section ChangeOfVariables

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

/-- **Change of variables between spaces of the same dimension**: a map `g : P → E`,
differentiable and injective on a measurable `s` with injective derivative, pushes
`(λ_P|_s).withDensity j` to `λ_E|_{g(s)}` for a measurable Jacobian `j ≠ 0` a.e. -/
theorem exists_restrict_image_eq_map_withDensity (lamE : Measure E) [lamE.IsAddHaarMeasure]
    (lamP : Measure P) [lamP.IsAddHaarMeasure] (hdim : finrank ℝ P = finrank ℝ E)
    {g : P → E} (hg : Measurable g) {g' : P → P →L[ℝ] E} {s : Set P} (hs : MeasurableSet s)
    (hg' : ∀ p ∈ s, HasFDerivWithinAt g (g' p) s p) (hinj : InjOn g s)
    (hg'inj : ∀ p ∈ s, Function.Injective (g' p)) :
    ∃ j : P → ℝ≥0∞, Measurable j ∧ (∀ᵐ p ∂lamP.restrict s, j p ≠ 0) ∧
      lamE.restrict (g '' s) = ((lamP.restrict s).withDensity j).map g := by
  set T : P ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hdim
  have hT : Measurable T := T.continuous.measurable
  set t : Set E := T.symm ⁻¹' s
  have ht : MeasurableSet t := T.symm.continuous.measurable hs
  set f : E → E := g ∘ T.symm
  set f' : E → E →L[ℝ] E := fun y ↦ (g' (T.symm y)).comp (T.symm : E →L[ℝ] P)
  have hf' : ∀ y ∈ t, HasFDerivWithinAt f (f' y) t y := fun y hy ↦
    HasFDerivWithinAt.comp y (hg' _ hy) T.symm.hasFDerivAt.hasFDerivWithinAt
      (fun z hz ↦ hz)
  have hfinj : InjOn f t := fun y hy z hz h ↦ T.symm.injective (hinj hy hz h)
  have himage : f '' t = g '' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨T p, by simpa [t] using hp, by simp [f]⟩
  have hcv := map_withDensity_abs_det_fderiv_eq_addHaar lamE ht.nullMeasurableSet hf' hfinj
  rw [himage] at hcv
  obtain ⟨D, hDm, hDeq⟩ : ∃ D : E → ℝ≥0∞, Measurable D ∧
      (fun y ↦ ENNReal.ofReal |(f' y).det|) =ᵐ[lamE.restrict t] D :=
    let hD := aemeasurable_ofReal_abs_det_fderivWithin lamE ht hf'
    ⟨hD.mk _, hD.measurable_mk, hD.ae_eq_mk⟩
  rw [withDensity_congr_ae hDeq] at hcv
  -- the Haar scalar factor of the transported measure
  have : (lamP.map T).IsAddHaarMeasure := T.isAddHaarMeasure_map lamP
  set c : ℝ≥0 := addHaarScalarFactor (lamP.map T) lamE
  have hc : c ≠ 0 := (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hmap : lamP.map T = c • lamE := isAddLeftInvariant_eq_smul _ _
  have hlamE : lamE.restrict t = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) • (lamP.restrict s).map T := by
    rw [← ENNReal.smul_def]
    have h1 : (lamP.restrict s).map T = (lamP.map T).restrict t := by
      rw [Measure.restrict_map hT ht]
      congr 2
      ext p
      simp [t]
    rw [h1, hmap, Measure.restrict_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  set j : P → ℝ≥0∞ := fun p ↦ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * D (T p)
  have hmeasD : MeasurableSet {y | D y ≠ 0} := hDm (measurableSet_singleton 0).compl
  refine ⟨j, measurable_const.mul (hDm.comp hT), ?_, ?_⟩
  · -- the Jacobian is a.e. nonzero
    have h1 : ∀ᵐ y ∂lamE.restrict t, D y ≠ 0 := by
      filter_upwards [hDeq, ae_restrict_mem ht] with y hy hyt
      rw [← hy, ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos]
      refine ContinuousLinearMap.det_ne_zero_of_injective ?_
      exact (hg'inj _ hyt).comp T.symm.injective
    have hc' : ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (inv_ne_zero hc)
    rw [hlamE, ae_ennreal_smul_measure_iff hc'] at h1
    have h2 := (ae_map_iff hT.aemeasurable hmeasD).1 h1
    filter_upwards [h2] with p hp
    exact (ENNReal.mul_pos hc' hp).ne'
  · have hf : Measurable f := hg.comp T.symm.continuous.measurable
    have hfT : f ∘ T = g := by
      funext p
      simp [f]
    rw [← hcv, hlamE, withDensity_smul_measure, ← map_withDensity_comp _ hT hDm,
      Measure.map_smul _ hf.aemeasurable, Measure.map_map hf hT, hfT,
      ← Measure.map_smul _ hg.aemeasurable,
      ← withDensity_smul _ (f := fun x ↦ D (T x)) (hDm.comp hT)]
    rfl

end ChangeOfVariables

/-! ### Composition with exponential coordinates -/

section Compose

variable {X E P : Type*} [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace P]

/-- **A change of variables composed with exponential coordinates**: if
`μ|_{exp(T)} = exp_*((λ_E|_T).withDensity ρ)` with `exp` injective on `T`, and
`λ_E|_{G(s)} = G_*((λ_P|_s).withDensity j)` with `G(s) ⊆ T`, then
`μ|_{exp(G(s))} = (exp ∘ G)_*((λ_P|_s).withDensity (j · ρ ∘ G))`. -/
theorem restrict_image_comp_eq_map_withDensity {μ : Measure X} {lamE : Measure E}
    {lamP : Measure P} {ex : E → X} (hex : Measurable ex) {T : Set E} (hexT : InjOn ex T)
    {ρ : E → ℝ≥0∞} (hρ : Measurable ρ)
    (hμ : μ.restrict (ex '' T) = ((lamE.restrict T).withDensity ρ).map ex)
    {G : P → E} (hG : Measurable G) {s : Set P} (hGs : G '' s ⊆ T)
    (hmeas : MeasurableSet (ex '' (G '' s))) {j : P → ℝ≥0∞} (hj : Measurable j)
    (hlam : lamE.restrict (G '' s) = ((lamP.restrict s).withDensity j).map G) :
    μ.restrict (ex '' (G '' s)) =
      ((lamP.restrict s).withDensity (fun p ↦ j p * ρ (G p))).map (ex ∘ G) := by
  have hsub : ex '' (G '' s) ⊆ ex '' T := image_mono hGs
  have hpre : T ∩ ex ⁻¹' (ex '' (G '' s)) = G '' s := by
    ext x
    constructor
    · rintro ⟨hxT, y, hy, hxy⟩
      rwa [← hexT (hGs hy) hxT hxy]
    · intro hx
      exact ⟨hGs hx, x, hx, rfl⟩
  rw [← Measure.restrict_restrict_of_subset hsub, hμ, Measure.restrict_map hex hmeas,
    restrict_withDensity (hex hmeas), Measure.restrict_restrict (hex hmeas), inter_comm, hpre,
    hlam, ← map_withDensity_comp _ hG hρ, Measure.map_map hex hG,
    ← withDensity_mul _ hj (g := fun p ↦ ρ (G p)) (hρ.comp hG)]
  rfl

end Compose

/-! ### The local fibre chart -/

section FibreChart

variable {X Y F K : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace F]
  [MeasurableSpace K]

open Classical in
/-- **A local fibre chart from densities in exponential coordinates**: if
`μ|_{Γ(A' × S)} = Γ_*(((λ_F ⊗ λ_K)|_{A' × S}).withDensity j_Γ)` with `j_Γ ≠ 0` a.e.,
`ν|_{exp_Y(A')} = (exp_Y)_*((λ_F|_{A'}).withDensity ρ_Y)` with `0 < ρ_Y < ∞` a.e.,
`log_Y ∘ exp_Y = id` on `A'` and `M(Γ(b, ξ)) = exp_Y(b)` on `A' × S`, then
`Θ(y, ξ) = Γ(log_Y y, ξ)` (with `ξ` replaced by a point `ξ₀ ∈ S` off `S`) is a local fibre chart
of `M` over `exp_Y(A')` with skeleton `λ_K|_S` and Jacobian `j_Γ(log_Y y, ξ) / ρ_Y(log_Y y)`. -/
theorem isLocalFibreChart_of_density {M : X → Y} {μ : Measure X} {ν : Measure Y}
    {lamF : Measure F} [SFinite lamF] {lamK : Measure K} [SFinite lamK]
    {Γ : F × K → X} (hΓ : Measurable Γ) {jΓ : F × K → ℝ≥0∞} (hjΓ : Measurable jΓ)
    {A' : Set F} (hA' : MeasurableSet A') {S : Set K} (hS : MeasurableSet S) {ξ₀ : K}
    (hξ₀ : ξ₀ ∈ S)
    (hμ : μ.restrict (Γ '' (A' ×ˢ S)) =
      (((lamF.prod lamK).restrict (A' ×ˢ S)).withDensity jΓ).map Γ)
    (hjΓ0 : ∀ᵐ p ∂(lamF.prod lamK).restrict (A' ×ˢ S), jΓ p ≠ 0)
    {expY : F → Y} (hexpY : Measurable expY) {logY : Y → F} (hlogY : Measurable logY)
    (hlog : ∀ b ∈ A', logY (expY b) = b) {ρY : F → ℝ≥0∞} (hρY : Measurable ρY)
    (hν : ν.restrict (expY '' A') = ((lamF.restrict A').withDensity ρY).map expY)
    (hρY0 : ∀ᵐ b ∂lamF.restrict A', ρY b ≠ 0) (hρYtop : ∀ᵐ b ∂lamF.restrict A', ρY b ≠ ∞)
    (hfib : ∀ b ∈ A', ∀ ξ ∈ S, M (Γ (b, ξ)) = expY b) :
    Measure.IsLocalFibreChart M μ ν (expY '' A') (Γ '' (A' ×ˢ S))
      (fun q ↦ Γ (logY q.1, if q.2 ∈ S then q.2 else ξ₀)) (lamK.restrict S)
      (fun q ↦ jΓ (logY q.1, q.2) / ρY (logY q.1)) := by
  set Θ : Y × K → X := fun q ↦ Γ (logY q.1, if q.2 ∈ S then q.2 else ξ₀) with hΘ_def
  set J : Y × K → ℝ≥0∞ := fun q ↦ jΓ (logY q.1, q.2) / ρY (logY q.1) with hJ_def
  have hpiece : Measurable fun ξ : K ↦ if ξ ∈ S then ξ else ξ₀ :=
    Measurable.ite hS measurable_id measurable_const
  have hΘ : Measurable Θ :=
    hΓ.comp ((hlogY.comp measurable_fst).prodMk (hpiece.comp measurable_snd))
  have hJ : Measurable J :=
    (hjΓ.comp ((hlogY.comp measurable_fst).prodMk measurable_snd)).div
      (hρY.comp (hlogY.comp measurable_fst))
  set Λ := (lamF.prod lamK).restrict (A' ×ˢ S)
  have hφ : Measurable (Prod.map expY (id : K → K)) := hexpY.prodMap measurable_id
  -- the base measure is a push-forward of `Λ`
  have hbase : (ν.restrict (expY '' A')).prod (lamK.restrict S) =
      (Λ.withDensity fun p ↦ ρY p.1).map (Prod.map expY id) := by
    rw [hν, ← Measure.map_id (μ := lamK.restrict S),
      Measure.map_prod_map _ _ hexpY measurable_id, prod_withDensity_left hρY,
      Measure.prod_restrict]
  have hfst : ∀ {Q : F → Prop}, (∀ᵐ b ∂lamF.restrict A', Q b) →
      ∀ᵐ p ∂(lamF.restrict A').prod (lamK.restrict S), Q p.1 := fun h ↦
    Measure.quasiMeasurePreserving_fst.ae h
  have hΛ : Λ = (lamF.restrict A').prod (lamK.restrict S) := (Measure.prod_restrict _ _).symm
  have hmem : ∀ᵐ p ∂Λ, p ∈ A' ×ˢ S := ae_restrict_mem (hA'.prod hS)
  have hρ0 : ∀ᵐ p ∂Λ, ρY p.1 ≠ 0 := by rw [hΛ]; exact hfst hρY0
  have hρtop : ∀ᵐ p ∂Λ, ρY p.1 ≠ ∞ := by rw [hΛ]; exact hfst hρYtop
  have hρfst : Measurable fun p : F × K ↦ ρY p.1 := hρY.comp measurable_fst
  have hJφ : Measurable fun x : F × K ↦ J (Prod.map expY id x) := hJ.comp hφ
  refine ⟨hΘ, hJ, ?_, ?_, ?_⟩
  · rw [hbase, ← map_withDensity_comp _ hφ hJ, ← withDensity_mul _ hρfst hJφ,
      Measure.map_map hΘ hφ, hμ]
    have hdens : (fun p : F × K ↦ ρY p.1 * J (Prod.map expY id p)) =ᵐ[Λ] jΓ := by
      filter_upwards [hmem, hρ0, hρtop] with p hp h0 htop
      simp only [hJ_def, Prod.map_fst, Prod.map_snd, id, hlog p.1 hp.1]
      rw [ENNReal.mul_div_cancel h0 htop]
    rw [show ((fun p : F × K ↦ ρY p.1) * fun x ↦ J (Prod.map expY id x)) =
      fun p ↦ ρY p.1 * J (Prod.map expY id p) from rfl, withDensity_congr_ae hdens]
    refine Measure.map_congr ?_
    filter_upwards [(withDensity_absolutelyContinuous Λ jΓ).ae_le hmem] with p hp
    simp only [hΘ_def, Function.comp_apply, Prod.map_fst, Prod.map_snd, id, hlog p.1 hp.1,
      ite_eq_left_iff.2 fun h ↦ absurd hp.2 h]
  · rintro y ⟨b, hb, rfl⟩ ξ
    simp only [hΘ_def, hlog b hb]
    split_ifs with hξ
    · exact hfib b hb ξ hξ
    · exact hfib b hb ξ₀ hξ₀
  · rw [hbase]
    refine (ae_map_iff hφ.aemeasurable (hJ (measurableSet_singleton 0).compl)).2 ?_
    refine (withDensity_absolutelyContinuous Λ _).ae_le ?_
    filter_upwards [hmem, hjΓ0, hρtop] with p hp hj htop
    simp only [hJ_def, Prod.map_fst, Prod.map_snd, id, hlog p.1 hp.1]
    exact ENNReal.div_ne_zero.2 ⟨hj, htop⟩

end FibreChart

end MeasureTheory
