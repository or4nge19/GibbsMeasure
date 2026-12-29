/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMean

/-!
# Nondegenerate exponential barycenters: the mean is analytic there

T. Bałaban, CMP 109 (1987), §0 before (0.5) and at (0.10): the mean `M({U_j})` is an analytic
operation on its domain. `NormedSpace.lieExpMean 𝔤` is defined on every family with a barycenter
in `𝔤` which is the only one within its own radius, with no smallness
(`NormedSpace.lieExpMeanDomain`). This file proves that the mean is analytic at every family at
which the barycenter equation is nondegenerate, off the diagonal as well as on it:

* `NormedSpace.expBarycenterMap`: `Θ (X, V) = ((j ↦ exp (X j) * V), ∑ j, X j)`; the barycenters
  `V` of `U` with logarithms `X` are the points with `Θ (X, V) = (U, 0)`
  (`NormedSpace.expBarycenterMap_eq_iff`); `Θ` is analytic
  (`NormedSpace.analyticAt_expBarycenterMap`);
* `NormedSpace.IsNondegenerateLieExpBarycenter 𝕂 𝔤 r U X V`: `(X, V)` is a barycenter of `U` in
  `𝔤` within `r` with logarithms `X`, the only such pair within `r`, and the derivative of `Θ` at
  `(X, V)` is invertible; then `U` is in the domain of the mean and `V` is its mean;
* `NormedSpace.eventually_mem_of_forall_unique` (upper semicontinuity of the barycenter pairs): in
  a proper space, for `𝔤` closed and `r₁ < r`, the barycenter pairs within `r₁` of every family
  near `U` lie in any given neighbourhood of the unique pair within `r` of `U`;
* `NormedSpace.IsNondegenerateLieExpBarycenter.exists_analyticAt`: near a nondegenerate family,
  the barycenter pair is the analytic local inverse `ψ` of `Θ` (inverse function theorem), the
  only pair within a fixed radius `r₁ < r`, and nondegenerate;
* `NormedSpace.IsNondegenerateLieExpBarycenter.eventually_lieExpMean_eq`: near a nondegenerate
  family, wherever the logarithms of `ψ` lie in `𝔤` the family is nondegenerate, in the domain,
  and its mean is the analytic function `(ψ ·).2`;
* `NormedSpace.IsNondegenerateLieExpBarycenter.eventually_analyticAt_lieExpMean_top`: at `𝔤 = ⊤`
  the nondegenerate families form an open set on which `lieExpMean ⊤` is analytic.

Witness: in a finite-dimensional algebra the constant family of a unit `V` is nondegenerate, with
logarithms `0` and mean `V`, within every small radius
(`NormedSpace.eventually_isNondegenerateLieExpBarycenter_const`).
-/

@[expose] public section

open Filter Topology Metric

namespace NormedSpace

variable {A ι : Type*} [Fintype ι]

section Map

variable [NormedRing A]

/-- **The barycenter map** `Θ (X, V) = ((j ↦ exp (X j) * V), ∑ j, X j)`: `V` is a barycenter of `U`
with logarithms `X` iff `Θ (X, V) = (U, 0)` (`expBarycenterMap_eq_iff`). -/
noncomputable def expBarycenterMap (p : (ι → A) × A) : (ι → A) × A :=
  (fun j ↦ exp (p.1 j) * p.2, ∑ j, p.1 j)

theorem expBarycenterMap_eq_iff {X U : ι → A} {V : A} :
    expBarycenterMap (X, V) = (U, 0) ↔ (∀ j, U j = exp (X j) * V) ∧ ∑ j, X j = 0 := by
  simp only [expBarycenterMap, Prod.mk.injEq, funext_iff]
  exact and_congr_left' (forall_congr' fun _ ↦ eq_comm)

end Map

section Banach

variable {𝕂 R : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
  [Semiring R] [Module R A]

variable (𝕂) in
/-- **The barycenter map is analytic.** -/
theorem analyticAt_expBarycenterMap (p : (ι → A) × A) :
    AnalyticAt 𝕂 (expBarycenterMap (ι := ι) (A := A)) p := by
  have hfst (j : ι) : AnalyticAt 𝕂 (fun q : (ι → A) × A ↦ q.1 j) p :=
    ((ContinuousLinearMap.proj (R := 𝕂) (φ := fun _ : ι ↦ A) j).comp
      (ContinuousLinearMap.fst 𝕂 (ι → A) A)).analyticAt p
  unfold expBarycenterMap
  refine AnalyticAt.prod (AnalyticAt.pi fun j ↦ ?_) (Finset.analyticAt_fun_sum _ fun j _ ↦ hfst j)
  exact (AnalyticAt.comp (g := exp) (f := fun q : (ι → A) × A ↦ q.1 j) (exp_analytic _)
    (hfst j)).mul analyticAt_snd

variable (𝕂) in
/-- `(X, V)` is a **nondegenerate barycenter of `U` in `𝔤` within `r`**: `U j = exp (X j) * V`
with `X j ∈ 𝔤`, `‖X j‖ < r` and `∑ j, X j = 0`; it is the only such pair `(X, V)` within `r`; and
the derivative of the barycenter map at `(X, V)` is invertible (the linearisation of
`∑ j, log (U j V⁻¹) = 0` is nonsingular). -/
def IsNondegenerateLieExpBarycenter (𝔤 : Submodule R A) (r : ℝ) (U X : ι → A) (V : A) : Prop :=
  ((∀ j, X j ∈ 𝔤) ∧ (∀ j, ‖X j‖ < r) ∧ (∀ j, U j = exp (X j) * V) ∧ ∑ j, X j = 0) ∧
    (∀ (X' : ι → A) (V' : A), (∀ j, X' j ∈ 𝔤) → (∀ j, ‖X' j‖ < r) →
      (∀ j, U j = exp (X' j) * V') → ∑ j, X' j = 0 → X' = X ∧ V' = V) ∧
    (fderiv 𝕂 (expBarycenterMap (ι := ι) (A := A)) (X, V)).IsInvertible

variable {𝔤 : Submodule R A} {r : ℝ} {U X : ι → A} {V : A}

omit [CompleteSpace A] in
theorem IsNondegenerateLieExpBarycenter.isLieExpBarycenter
    (h : IsNondegenerateLieExpBarycenter 𝕂 𝔤 r U X V) : IsLieExpBarycenter 𝔤 r U V :=
  ⟨X, h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩

omit [CompleteSpace A] in
/-- **A nondegenerate barycenter is the mean**: the family is in the domain of the mean and its
mean is `V`. -/
theorem IsNondegenerateLieExpBarycenter.mem_lieExpMeanDomain_and_lieExpMean_eq
    (h : IsNondegenerateLieExpBarycenter 𝕂 𝔤 r U X V) :
    U ∈ lieExpMeanDomain 𝔤 ∧ lieExpMean 𝔤 U = V := by
  have hu : ∀ W, IsLieExpBarycenter 𝔤 r U W → W = V := fun W ⟨X', hg, hX', hU', hs'⟩ ↦
    (h.2.1 X' W hg hX' hU' hs').2
  exact ⟨mem_lieExpMeanDomain_of_unique h.isLieExpBarycenter hu,
    lieExpMean_eq_of_unique h.isLieExpBarycenter hu⟩

variable (𝕂) in
include 𝕂 in
/-- **Upper semicontinuity of the barycenter pairs.** In a proper space, for a closed `𝔤`: if
`(X₀, V₀)` is the only barycenter pair in `𝔤` of `U₀` within `r`, then for `r₁ < r` and every
open `S ∋ (X₀, V₀)`, every barycenter pair in `𝔤` within `r₁` (non-strict) of every family near
`U₀` lies in `S`. The pairs `(U, X)` with `‖U - U₀‖ ≤ 1`, `‖X j‖ ≤ r₁` (then
`V = exp (-X j₀) * U j₀`) and `(X, V) ∉ S` form a compact set whose projection misses `U₀`. -/
theorem eventually_mem_of_forall_unique [ProperSpace A] [Nonempty ι] (h𝔤 : IsClosed (𝔤 : Set A))
    {r₁ : ℝ} (hr₁ : r₁ < r) {U₀ X₀ : ι → A} {V₀ : A}
    (hu : ∀ (X : ι → A) (V : A), (∀ j, X j ∈ 𝔤) → (∀ j, ‖X j‖ < r) →
      (∀ j, U₀ j = exp (X j) * V) → ∑ j, X j = 0 → X = X₀ ∧ V = V₀)
    {S : Set ((ι → A) × A)} (hS : IsOpen S) (hS₀ : (X₀, V₀) ∈ S) :
    ∀ᶠ U in 𝓝 U₀, ∀ (X : ι → A) (V : A), (∀ j, X j ∈ 𝔤) → (∀ j, ‖X j‖ ≤ r₁) →
      (∀ j, U j = exp (X j) * V) → ∑ j, X j = 0 → (X, V) ∈ S := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hV {U X : ι → A} {V : A} (h : U j₀ = exp (X j₀) * V) : exp (-X j₀) * U j₀ = V := by
    rw [h, ← mul_assoc, ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
      exp_zero, one_mul]
  let K : Set ((ι → A) × (ι → A)) := {q | q ∈ closedBall U₀ 1 ×ˢ closedBall 0 r₁ ∧
    (∀ j, q.2 j ∈ 𝔤) ∧ (∀ j, q.1 j = exp (q.2 j) * (exp (-q.2 j₀) * q.1 j₀)) ∧
    ∑ j, q.2 j = 0 ∧ (q.2, exp (-q.2 j₀) * q.1 j₀) ∉ S}
  have hK : IsCompact K := by
    refine ((isCompact_closedBall U₀ 1).prod (isCompact_closedBall 0 r₁)).of_isClosed_subset ?_
      fun q hq ↦ hq.1
    have h1 : IsClosed {q : (ι → A) × (ι → A) | ∀ j, q.2 j ∈ 𝔤} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦ h𝔤.preimage (by fun_prop)
    have h2 : IsClosed {q : (ι → A) × (ι → A) |
        ∀ j, q.1 j = exp (q.2 j) * (exp (-q.2 j₀) * q.1 j₀)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop)
    have h3 : IsClosed {q : (ι → A) × (ι → A) | ∑ j, q.2 j = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have h4 : IsClosed {q : (ι → A) × (ι → A) | (q.2, exp (-q.2 j₀) * q.1 j₀) ∉ S} :=
      (hS.preimage (by fun_prop)).isClosed_compl
    exact (isClosed_closedBall.prod isClosed_closedBall).inter (h1.inter (h2.inter (h3.inter h4)))
  have hU₀ : U₀ ∉ Prod.fst '' K := by
    rintro ⟨q, ⟨⟨-, hq2⟩, hg, hUq, hs, hnot⟩, rfl⟩
    have hr (j : ι) : ‖q.2 j‖ < r :=
      ((norm_le_pi_norm q.2 j).trans (mem_closedBall_zero_iff.1 hq2)).trans_lt hr₁
    obtain ⟨h1, h2⟩ := hu q.2 _ hg hr hUq hs
    exact hnot (by rw [h2, h1]; exact hS₀)
  filter_upwards [(hK.image continuous_fst).isClosed.isOpen_compl.mem_nhds hU₀,
    ball_mem_nhds U₀ one_pos] with U hU hU1 X V hg hX hUV hs
  by_contra hnot
  have hr₁0 : 0 ≤ r₁ := (norm_nonneg _).trans (hX j₀)
  refine hU ⟨(U, X), ⟨⟨mem_closedBall.2 (mem_ball.1 hU1).le,
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hr₁0).2 hX)⟩, hg, fun j ↦ ?_, hs, ?_⟩,
      rfl⟩
  · change U j = exp (X j) * (exp (-X j₀) * U j₀)
    rw [hV (hUV j₀)]
    exact hUV j
  · change (X, exp (-X j₀) * U j₀) ∉ S
    rw [hV (hUV j₀)]
    exact hnot

/-- **Near a nondegenerate family the barycenter pair is analytic and unique** (CMP 109 §0: the
mean is an analytic operation). If `(X₀, V₀)` is a nondegenerate barycenter of `U₀` in a closed
`𝔤` within `r`, in a proper space, there are an analytic `ψ` with `ψ U₀ = (X₀, V₀)` and a radius
`r₁ < r` such that every family `U` near `U₀` has the barycenter pair `ψ U` within `r₁`
(`exp ((ψ U).1 j) * (ψ U).2 = U j`, `∑ j, (ψ U).1 j = 0`), at which the derivative of the
barycenter map is invertible, and every barycenter pair of `U` in `𝔤` within `r₁` is `ψ U`.
`ψ` is the analytic local inverse of the barycenter map at `(X₀, V₀)`
(`OpenPartialHomeomorph.analyticAt_symm'`); the pairs within `r₁` lie in its source
(`eventually_mem_of_forall_unique`), where the map is injective. -/
theorem IsNondegenerateLieExpBarycenter.exists_analyticAt [ProperSpace A] [Nonempty ι]
    (h𝔤 : IsClosed (𝔤 : Set A)) {U₀ X₀ : ι → A} {V₀ : A}
    (h : IsNondegenerateLieExpBarycenter 𝕂 𝔤 r U₀ X₀ V₀) :
    ∃ ψ : (ι → A) → (ι → A) × A, ψ U₀ = (X₀, V₀) ∧ ∃ r₁ < r, ∀ᶠ U in 𝓝 U₀,
      AnalyticAt 𝕂 ψ U ∧ expBarycenterMap (ψ U) = (U, 0) ∧ (∀ j, ‖(ψ U).1 j‖ < r₁) ∧
        (fderiv 𝕂 (expBarycenterMap (ι := ι) (A := A)) (ψ U)).IsInvertible ∧
        ∀ (X : ι → A) (V : A), (∀ j, X j ∈ 𝔤) → (∀ j, ‖X j‖ < r₁) →
          (∀ j, U j = exp (X j) * V) → ∑ j, X j = 0 → (X, V) = ψ U := by
  obtain ⟨⟨-, hXr, hUV, hs⟩, hu, e, he⟩ := h
  have han (p : (ι → A) × A) := analyticAt_expBarycenterMap 𝕂 (ι := ι) (A := A) p
  have hd : HasStrictFDerivAt (expBarycenterMap (ι := ι) (A := A))
      (e : ((ι → A) × A) →L[𝕂] (ι → A) × A) (X₀, V₀) := by
    rw [he]
    exact (han _).hasStrictFDerivAt
  set Φ := hd.toOpenPartialHomeomorph _ with hΦ
  have ha : (X₀, V₀) ∈ Φ.source := hd.mem_toOpenPartialHomeomorph_source
  have hΦa : Φ (X₀, V₀) = (U₀, 0) := expBarycenterMap_eq_iff.2 ⟨hUV, hs⟩
  let ψ : (ι → A) → (ι → A) × A := fun U ↦ Φ.symm (U, 0)
  have hψ₀ : ψ U₀ = (X₀, V₀) := by
    change Φ.symm (U₀, 0) = _
    rw [← hΦa]
    exact Φ.left_inv ha
  have hψan : AnalyticAt 𝕂 ψ U₀ := by
    have h1 := Φ.analyticAt_symm' ha (han _) he.symm
    rw [hΦa] at h1
    exact h1.comp (f := fun U : ι → A ↦ (U, (0 : A))) (analyticAt_id.prod analyticAt_const)
  obtain ⟨r₁, hr₁, hr₁r⟩ : ∃ r₁, (∀ j, ‖X₀ j‖ < r₁) ∧ r₁ < r := by
    obtain ⟨j, -, hj⟩ :=
      Finset.exists_max_image Finset.univ (fun j ↦ ‖X₀ j‖) Finset.univ_nonempty
    obtain ⟨r₁, h1, h2⟩ := exists_between (hXr j)
    exact ⟨r₁, fun k ↦ (hj k (Finset.mem_univ k)).trans_lt h1, h2⟩
  have hT : ∀ᶠ U in 𝓝 U₀, (U, (0 : A)) ∈ Φ.target :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds (hΦa ▸ Φ.map_source ha))
  have hnorm : ∀ᶠ U in 𝓝 U₀, ∀ j, ‖(ψ U).1 j‖ < r₁ := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    have h1 : ContinuousAt (fun p : (ι → A) × A ↦ p.1 j) (ψ U₀) :=
      ((continuous_apply j).comp continuous_fst).continuousAt
    have hc : ContinuousAt (fun U ↦ ‖(ψ U).1 j‖) U₀ := (h1.comp hψan.continuousAt).norm
    exact hc.eventually_lt continuousAt_const (by simpa [hψ₀] using hr₁ j)
  have hinv : ∀ᶠ U in 𝓝 U₀,
      (fderiv 𝕂 (expBarycenterMap (ι := ι) (A := A)) (ψ U)).IsInvertible := by
    have hcd : ContDiff 𝕂 1 (expBarycenterMap (ι := ι) (A := A)) :=
      AnalyticOnNhd.contDiff fun p _ ↦ han p
    have hc : ContinuousAt (fun U ↦ fderiv 𝕂 (expBarycenterMap (ι := ι) (A := A)) (ψ U)) U₀ :=
      (hcd.continuous_fderiv one_ne_zero).continuousAt.comp hψan.continuousAt
    have hO : fderiv 𝕂 (expBarycenterMap (ι := ι) (A := A)) (ψ U₀) ∈
        Set.range ((↑) : (((ι → A) × A) ≃L[𝕂] (ι → A) × A) → _ →L[𝕂] _) :=
      ⟨e, by rw [hψ₀, he]⟩
    filter_upwards [hc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hO)] with U hU
    obtain ⟨M, hM⟩ := hU
    exact ⟨M, hM⟩
  have hsrc := eventually_mem_of_forall_unique 𝕂 h𝔤 hr₁r hu Φ.open_source ha
  refine ⟨ψ, hψ₀, r₁, hr₁r, ?_⟩
  filter_upwards [hψan.eventually_analyticAt, hT, hnorm, hinv, hsrc] with U hUan hUT hUn hUi hUs
  have hΦψ : Φ (ψ U) = (U, 0) := Φ.right_inv hUT
  refine ⟨hUan, hΦψ, hUn, hUi, fun X V hg hX hUV' hs' ↦ ?_⟩
  exact Φ.injOn (hUs X V hg (fun j ↦ (hX j).le) hUV' hs') (Φ.map_target hUT)
    ((expBarycenterMap_eq_iff.2 ⟨hUV', hs'⟩).trans hΦψ.symm)

/-- **Right covariance of nondegeneracy** (CMP 109 (0.6), right factor): if `(X, V)` is a
nondegenerate barycenter of `U` in `𝔤` within `r`, then `(X, V * g)` is one of `U * g` for every
unit `g`, with the same logarithms. The barycenter map intertwines right multiplication by `g` on
the second factor with right multiplication by `g` on the family, so the derivatives at `(X, V)`
and `(X, V * g)` differ by invertible factors. -/
theorem IsNondegenerateLieExpBarycenter.mul_right
    (h : IsNondegenerateLieExpBarycenter 𝕂 𝔤 r U X V) (g : Aˣ) :
    IsNondegenerateLieExpBarycenter 𝕂 𝔤 r (fun j ↦ U j * g) X (V * g) := by
  obtain ⟨⟨hg, hX, hUV, hs⟩, hu, hinv⟩ := h
  let Mg : A ≃L[𝕂] A := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.mul 𝕂 A).flip (g : A)) ((ContinuousLinearMap.mul 𝕂 A).flip
      ((g⁻¹ : Aˣ) : A)) (fun y ↦ by simp [mul_assoc]) (fun y ↦ by simp [mul_assoc])
  let R : ((ι → A) × A) ≃L[𝕂] (ι → A) × A := (ContinuousLinearEquiv.refl 𝕂 (ι → A)).prodCongr Mg
  let S : ((ι → A) × A) ≃L[𝕂] (ι → A) × A :=
    (ContinuousLinearEquiv.piCongrRight fun _ : ι ↦ Mg).prodCongr (ContinuousLinearEquiv.refl 𝕂 A)
  have hcomm : (expBarycenterMap (ι := ι) (A := A)) ∘
      ⇑(R : ((ι → A) × A) →L[𝕂] (ι → A) × A) =
        ⇑(S : ((ι → A) × A) →L[𝕂] (ι → A) × A) ∘ expBarycenterMap := by
    funext p
    refine Prod.ext (funext fun j ↦ ?_) rfl
    simp [expBarycenterMap, R, S, Mg, mul_assoc]
  have hR : R (X, V) = (X, V * g) := by simp [R, Mg]
  have han (p : (ι → A) × A) := analyticAt_expBarycenterMap 𝕂 (ι := ι) (A := A) p
  have hD := (han (X, V)).differentiableAt.hasFDerivAt
  have hD' := (han (R (X, V))).differentiableAt.hasFDerivAt
  have h1 := hD'.comp (X, V) (R : ((ι → A) × A) →L[𝕂] (ι → A) × A).hasFDerivAt
  have h2 := (S : ((ι → A) × A) →L[𝕂] (ι → A) × A).hasFDerivAt.comp (X, V) hD
  rw [← hcomm] at h2
  have heq := h1.unique h2
  have hD'eq : fderiv 𝕂 (expBarycenterMap (ι := ι) (A := A)) (R (X, V)) =
      ((S : ((ι → A) × A) →L[𝕂] (ι → A) × A).comp
        (fderiv 𝕂 (expBarycenterMap (ι := ι) (A := A)) (X, V))).comp
          (R.symm : ((ι → A) × A) →L[𝕂] (ι → A) × A) := by
    rw [← heq]
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp
  refine ⟨⟨hg, hX, fun j ↦ ?_, hs⟩, fun X' V' hg' hX' hUV' hs' ↦ ?_, ?_⟩
  · change U j * (g : A) = exp (X j) * (V * g)
    rw [hUV j, mul_assoc]
  · have hUV'' (j : ι) : U j * (g : A) = exp (X' j) * V' := hUV' j
    have hU' (j : ι) : U j = exp (X' j) * (V' * ((g⁻¹ : Aˣ) : A)) := by
      rw [← mul_assoc, ← hUV'' j, mul_assoc, Units.mul_inv, mul_one]
    obtain ⟨h1', h2'⟩ := hu X' _ hg' hX' hU' hs'
    refine ⟨h1', ?_⟩
    rw [← h2', mul_assoc, Units.inv_mul, mul_one]
  · rw [← hR, hD'eq]
    exact (ContinuousLinearMap.IsInvertible.comp ContinuousLinearMap.isInvertible_equiv hinv).comp
      ContinuousLinearMap.isInvertible_equiv

/-- **(M2) at every nondegenerate family** (CMP 109 §0, (0.10)): near a nondegenerate barycenter
of `U₀` in a closed `𝔤` within `r` (proper space) there are an analytic `ψ` with
`ψ U₀ = (X₀, V₀)` and a radius `r₁ < r` such that every family `U` near `U₀` has the barycenter
pair `ψ U` (`expBarycenterMap (ψ U) = (U, 0)`), and every such family whose logarithms
`(ψ U).1` lie in `𝔤` has the nondegenerate barycenter `(ψ U).2` in `𝔤` within `r₁`; so it is in
the domain of the mean and its mean is the analytic function `(ψ U).2`
(`IsNondegenerateLieExpBarycenter.exists_analyticAt`). -/
theorem IsNondegenerateLieExpBarycenter.eventually_lieExpMean_eq [ProperSpace A] [Nonempty ι]
    (h𝔤 : IsClosed (𝔤 : Set A)) {U₀ X₀ : ι → A} {V₀ : A}
    (h : IsNondegenerateLieExpBarycenter 𝕂 𝔤 r U₀ X₀ V₀) :
    ∃ ψ : (ι → A) → (ι → A) × A, ψ U₀ = (X₀, V₀) ∧ ∃ r₁ < r, ∀ᶠ U in 𝓝 U₀,
      AnalyticAt 𝕂 ψ U ∧ expBarycenterMap (ψ U) = (U, 0) ∧ ((∀ j, (ψ U).1 j ∈ 𝔤) →
        IsNondegenerateLieExpBarycenter 𝕂 𝔤 r₁ U (ψ U).1 (ψ U).2 ∧
          U ∈ lieExpMeanDomain 𝔤 ∧ lieExpMean 𝔤 U = (ψ U).2) := by
  obtain ⟨ψ, hψ₀, r₁, hr₁, hev⟩ := h.exists_analyticAt h𝔤
  refine ⟨ψ, hψ₀, r₁, hr₁, ?_⟩
  filter_upwards [hev] with U ⟨han, hΘ, hn, hi, hu⟩
  refine ⟨han, hΘ, fun hg ↦ ?_⟩
  have hΘ' : expBarycenterMap ((ψ U).1, (ψ U).2) = (U, 0) := hΘ
  obtain ⟨hUV, hs⟩ := expBarycenterMap_eq_iff.1 hΘ'
  have hN : IsNondegenerateLieExpBarycenter 𝕂 𝔤 r₁ U (ψ U).1 (ψ U).2 :=
    ⟨⟨hg, hn, hUV, hs⟩, fun X V hg' hX hUV' hs' ↦ Prod.ext_iff.1 (hu X V hg' hX hUV' hs'), hi⟩
  exact ⟨hN, hN.mem_lieExpMeanDomain_and_lieExpMean_eq⟩

/-- **(M2) at `𝔤 = ⊤`: the mean is analytic on the nondegenerate families, an open set** (proper
space): near a nondegenerate family every family is nondegenerate and `lieExpMean ⊤` is analytic
there (`IsNondegenerateLieExpBarycenter.eventually_lieExpMean_eq`). -/
theorem IsNondegenerateLieExpBarycenter.eventually_analyticAt_lieExpMean_top [ProperSpace A]
    [Nonempty ι] {U₀ X₀ : ι → A} {V₀ : A}
    (h : IsNondegenerateLieExpBarycenter 𝕂 (⊤ : Submodule R A) r U₀ X₀ V₀) :
    ∀ᶠ U in 𝓝 U₀, (∃ (r' : ℝ) (X : ι → A) (V : A),
      IsNondegenerateLieExpBarycenter 𝕂 (⊤ : Submodule R A) r' U X V) ∧
        AnalyticAt 𝕂 (lieExpMean (⊤ : Submodule R A)) U := by
  obtain ⟨ψ, -, r₁, -, hev⟩ := h.eventually_lieExpMean_eq (by simp)
  have hev' : ∀ᶠ U in 𝓝 U₀, AnalyticAt 𝕂 ψ U ∧
      IsNondegenerateLieExpBarycenter 𝕂 (⊤ : Submodule R A) r₁ U (ψ U).1 (ψ U).2 ∧
        lieExpMean (⊤ : Submodule R A) U = (ψ U).2 :=
    hev.mono fun U hU ↦ ⟨hU.1, (hU.2.2 fun _ ↦ Submodule.mem_top).1,
      (hU.2.2 fun _ ↦ Submodule.mem_top).2.2⟩
  filter_upwards [hev'.eventually_nhds] with U hU
  obtain ⟨han, hN, -⟩ := hU.self_of_nhds
  refine ⟨⟨r₁, _, _, hN⟩, ?_⟩
  exact (analyticAt_snd.comp han).congr (hU.mono fun _ hU' ↦ hU'.2.2.symm)

variable (𝕂) in
/-- **The derivative of the barycenter map at `(0, V)`** is
`(δX, δV) ↦ ((j ↦ δV + δX j * V), ∑ j, δX j)` (`exp` has derivative `id` at `0`). -/
theorem hasFDerivAt_expBarycenterMap_zero (V : A) :
    HasFDerivAt (expBarycenterMap (ι := ι) (A := A))
      ((ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.snd 𝕂 (ι → A) A +
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A)).smulRight V).prod
        (∑ j, (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A)))
      ((0 : ι → A), V) := by
  have hL (j : ι) : HasFDerivAt (fun q : (ι → A) × A ↦ q.1 j)
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A)) ((0 : ι → A), V) :=
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A)).hasFDerivAt
  have hj (j : ι) : HasFDerivAt (fun q : (ι → A) × A ↦ exp (q.1 j) * q.2)
      (ContinuousLinearMap.snd 𝕂 (ι → A) A +
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A)).smulRight V)
      ((0 : ι → A), V) := by
    have ha : HasFDerivAt (fun q : (ι → A) × A ↦ exp (q.1 j))
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕂 (ι → A) A))
        ((0 : ι → A), V) := by
      have h := (hasFDerivAt_exp_zero (𝕂 := 𝕂) (𝔸 := A)).comp ((0 : ι → A), V) (hL j)
      rwa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h
    convert ha.fun_mul' hasFDerivAt_snd using 1
    ext v <;> simp [exp_zero]
  unfold expBarycenterMap
  exact (hasFDerivAt_pi.2 hj).prodMk (HasFDerivAt.fun_sum fun j _ ↦ hL j)

variable (𝕂) in
/-- **Witness: constant families are nondegenerate.** In a finite-dimensional algebra, for every
`𝔤` and every unit `V`, the constant family of `V` has the nondegenerate barycenter `V` with
logarithms `0` within every small radius: small logarithms are determined by their exponentials
(`localLog_spec`), and the derivative `(δX, δV) ↦ ((j ↦ δV + δX j * V), ∑ j, δX j)` of the
barycenter map at `(0, V)` (`hasFDerivAt_expBarycenterMap_zero`) is injective. -/
theorem eventually_isNondegenerateLieExpBarycenter_const [FiniteDimensional 𝕂 A] [Nonempty ι]
    (𝔤 : Submodule R A) (V : Aˣ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsNondegenerateLieExpBarycenter 𝕂 𝔤 r (fun _ : ι ↦ (V : A)) 0 V := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hcard : (Fintype.card ι : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨-, -, -, hleft, -⟩ := localLog_spec 𝕂 A
  obtain ⟨δ, hδ, hδl⟩ := Metric.eventually_nhds_iff.1 hleft
  have hD := hasFDerivAt_expBarycenterMap_zero 𝕂 (ι := ι) (V : A)
  have hinj : Function.Injective (fderiv 𝕂 (expBarycenterMap (ι := ι) (A := A))
      ((0 : ι → A), (V : A))) := by
    rw [hD.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    simp only [ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero, funext_iff, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply,
      FunLike.coe_sum, Finset.sum_apply] at hv
    obtain ⟨h1, h2⟩ := hv
    have h3 : (Fintype.card ι : 𝕂) • v.2 = 0 := by
      have h := Finset.sum_eq_zero (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦ h1 j
      rwa [Finset.sum_add_distrib, ← Finset.sum_mul, h2, zero_mul, add_zero, Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕂] at h
    have hv2 : v.2 = 0 := (smul_eq_zero.1 h3).resolve_left hcard
    have hv1 : v.1 = 0 := funext fun j ↦ by
      have h := h1 j
      rwa [hv2, zero_add, V.isUnit.mul_left_eq_zero] at h
    exact Prod.ext hv1 hv2
  have hinv : (fderiv 𝕂 (expBarycenterMap (ι := ι) (A := A))
      ((0 : ι → A), (V : A))).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, rfl⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  refine ⟨⟨fun _ ↦ zero_mem _, fun _ ↦ by simpa using hr.1, fun _ ↦ by simp, by simp⟩,
    fun X' V' _ hX' hUV hs ↦ ?_, hinv⟩
  have hU (j : ι) : (V : A) = exp (X' j) * V' := hUV j
  have hV' : IsUnit V' := by
    have h : exp (-X' j₀) * (V : A) = V' := by
      rw [hU j₀, ← mul_assoc, ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
        exp_zero, one_mul]
    rw [← h]
    exact (isUnit_exp _).mul V.isUnit
  have hlog (j : ι) : localLog 𝕂 A (exp (X' j)) = X' j :=
    hδl (by simpa using (hX' j).trans hr.2)
  have heq (j : ι) : X' j = X' j₀ := by
    have h : exp (X' j) = exp (X' j₀) := hV'.mul_left_inj.1 ((hUV j).symm.trans (hUV j₀))
    rw [← hlog j, ← hlog j₀, h]
  have h0 : X' j₀ = 0 := by
    have h := hs
    rw [Finset.sum_congr rfl fun j _ ↦ heq j, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul 𝕂] at h
    exact (smul_eq_zero.1 h).resolve_left hcard
  have hX0 : X' = 0 := funext fun j ↦ (heq j).trans h0
  refine ⟨hX0, ?_⟩
  have h := hUV j₀
  rw [hX0, Pi.zero_apply, exp_zero, one_mul] at h
  exact h.symm

end Banach

end NormedSpace
