/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapSlice
public import GibbsMeasure.Mathlib.Analysis.Calculus.EnergyConvexReal
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalSolutionSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauIdentitySubspace

/-!
# The minimum of the action on the Landau slice of a colour subspace

T. Bałaban, CMP 102 (1985), 277, Propositions 5, 6 and the minimality in Proposition 7, pp.
294–299, on the configurations `exp(i A) U₀` with the data of `U₀`: at a real subspace `𝔤` of the
self-adjoint elements invariant under the conjugations, for every `L ≥ 2`, the slice of the
`𝔤`-valued `A` in the Landau gauge of `U₀` with zero logarithmic averages has on a ball fixed before
the volume exactly one critical point of the action, and it is the minimum there.

AGAINST THE PRINT. The print finds the critical configuration by (111) and shows on p. 299 that it
is a minimum by repeating the construction at the critical configuration, where the second
differential is positive. Here the functional is shown to be convex on the whole ball of real
constrained fields: `V″(x)` is small as an operator from the norm (43) to `|·|₍₋₃₎`, by (98) and
Cauchy's estimate, so `𝔊₀ V″(x)` is small in the norm (43); it is symmetric for `Δ_π`, and a
symmetric operator is bounded in the energy by its norm for any norm. No second construction is
used, and Propositions 5 and 6 in the form of the print (`CriticalSolutionSubspace`) are not used.
The datum is zero (`B = 0` in (20)), as for the `U₀` of (13), p. 280. The minimum is on a ball of
the slice: that every configuration of the space (6) has a representative there (Proposition 2), and
that `exp(i y₀) U₀` is regular ((136)–(140)), are not part of the statement. The other readings are
those of `exists_norm_ofFun_pullbackGauge_constrainedGreen_le_subrepresentation`.

* `exists_minimum_of_chart_of_inverse_on_constrained`: from an inverse on the constrained fields;
* `exists_minimum_landauSlice_subrepresentation`: at `𝔤`;
* `exists_critical_minimum_landauSlice_subrepresentation`: the minimum is inside the ball, critical.
-/

@[expose] public section

open Finset Matrix Metric Filter Topology
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- **A minimum on a ball of a class is critical in the class** if it lies inside the ball. -/
theorem isCriticalConfiguration_of_forall_norm_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {𝒜 : E → ℝ} {T : Set E} {y₀ : E} {r : ℝ} (hy₀ : y₀ ∈ T) (hr : ‖y₀‖ < r)
    (hmin : ∀ y ∈ T, ‖y‖ < r → 𝒜 y₀ ≤ 𝒜 y) (hd : DifferentiableAt ℝ 𝒜 y₀) :
    IsCriticalConfiguration id 𝒜 (fun _ ↦ ()) T () y₀ := by
  refine ⟨hy₀, rfl, fun γ hγ hev hγd ↦ ?_⟩
  have hγd' : DifferentiableAt ℝ γ 0 := hγd
  rw [← hγ] at hd
  have h := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd'.hasDerivAt
  have hloc : IsLocalMin (𝒜 ∘ γ) 0 := by
    filter_upwards [hev, hγd'.continuousAt.norm.eventually_lt continuousAt_const
      ((congrArg norm hγ).trans_lt hr)] with t ht htr
    rw [Function.comp_apply, Function.comp_apply, hγ]
    exact hmin _ ht.1 htr
  rw [hloc.hasDerivAt_eq_zero h] at h
  exact h

/-- The real part of the action is differentiable on the fields with a scaled norm. -/
theorem differentiableAt_re_weightedWilsonActionC_toFun {A X ι η : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] [PartialOrder A] [StarOrderedRing A] [AddCommGroup X] [Fintype X]
    [Fintype ι] [LinearOrder ι] {e : ι → X} [Fintype η]
    (S : ScaledSupData ℂ (LatticeLink X ι) η A) (τ : A →ₚ[ℂ] ℂ)
    (W : LatticeLink X ι → unitary A) (y : ScaledSup S) :
    DifferentiableAt ℝ (fun y : ScaledSup S ↦ (weightedWilsonActionC e
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W (ScaledSup.toFun y)).re)
      y := by
  have h := (analyticAt_weightedWilsonActionC e (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
    (fun _ ↦ 1) W ((ScaledSup.equiv S) y)).differentiableAt.comp y
      (ScaledSup.equiv S : ScaledSup S →L[ℂ] (LatticeLink X ι → A)).differentiableAt
  exact Complex.reCLM.differentiableAt.comp y (h.restrictScalars ℝ)

/-- `isCriticalConfiguration_of_forall_norm_lt` for the action on the fields with a scaled norm. -/
theorem isCriticalConfiguration_re_weightedWilsonActionC_of_forall_norm_lt {A X ι η : Type*}
    [CStarAlgebra A] [FiniteDimensional ℂ A] [PartialOrder A] [StarOrderedRing A] [AddCommGroup X]
    [Fintype X] [Fintype ι] [LinearOrder ι] {e : ι → X} [Fintype η]
    (S : ScaledSupData ℂ (LatticeLink X ι) η A) (τ : A →ₚ[ℂ] ℂ) (W : LatticeLink X ι → unitary A)
    {T : Set (ScaledSup S)} {y₀ : ScaledSup S} {r : ℝ} (hy₀ : y₀ ∈ T) (hr : ‖y₀‖ < r)
    (hmin : ∀ y ∈ T, ‖y‖ < r →
      (weightedWilsonActionC e (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
        (ScaledSup.toFun y₀)).re ≤ (weightedWilsonActionC e
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
            (ScaledSup.toFun y)).re) :
    IsCriticalConfiguration id (fun y : ScaledSup S ↦ (weightedWilsonActionC e
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W (ScaledSup.toFun y)).re)
      (fun _ ↦ ()) T () y₀ :=
  isCriticalConfiguration_of_forall_norm_lt hy₀ hr hmin
    (differentiableAt_re_weightedWilsonActionC_toFun S τ W y₀)

section Abstract

variable {A κ Λ η₁ η₂ Y : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A] [Fintype κ] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]
  [Fintype η₁] [Fintype η₂] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {𝔤 : Submodule ℝ A}
  (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
  (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0)
  (S : ScaledSupData ℂ Λ η₁ A) (T : ScaledSupData ℂ Λ η₂ A)

local notation "gradB" => ScaledSup.dualGradient S T (fun i ↦ (b i : A))

/-- **The minimum through a chart**: under the hypotheses of
`exists_real_add_mul_apply_sub_le_of_fderiv_eq` let `χ` map the real points of `𝒞` in the ball of
radius `r₁` into a set `T'`, `‖χ x‖ ≤ 2 ‖x‖`, with `𝒜 (χ x) = re G x`, and let every point of `T'`
of norm `< r₀` be `χ x` for such an `x`, `‖x‖ ≤ 2 ‖y‖`. Then there is `y₀` in `T'`,
`‖y₀‖ ≤ 4 C ‖w 0‖`, with `𝒜 y₀ ≤ 𝒜 y` for the points `y` of `T'` of norm `< r₀`, equality only at
`y₀`; a point of this ball critical for `𝒜` in the class `T'` is `y₀`; and `re G'` vanishes on the
real directions of `𝒞` at every point `x` with `χ x = y₀`. The point `y₀` is in the ball of radius
`r₀` if `4 C ‖w 0‖ < r₀`; without this the ball may contain no minimum and no critical point. -/
theorem exists_minimum_of_real_chart {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {σ : E →L[ℝ] E} (hσσ : ∀ x, σ (σ x) = x) (hσn : ∀ x, ‖σ x‖ ≤ ‖x‖) {𝒞 : Submodule ℂ E}
    (h𝒞 : ∀ x ∈ 𝒞, σ x ∈ 𝒞) {P : E →L[ℂ] E →L[ℂ] ℂ} (hP : ∀ x y, P x y = P y x)
    (hPσ : ∀ x y, P (σ x) (σ y) = starRingEnd ℂ (P x y))
    (hpos : ∀ x ∈ 𝒞, σ x = x → x ≠ 0 → 0 < (P x x).re) {𝔊 : Z →L[ℂ] E} (h𝔊 : ∀ z, 𝔊 z ∈ 𝒞)
    {C : ℝ} (hC : ‖𝔊‖ ≤ C) {G : E → ℂ} {w : E → Z} {r₁ : ℝ}
    (hG : ∀ x ∈ ball (0 : E) r₁, DifferentiableAt ℂ G x)
    (hGd : ∀ x ∈ 𝒞, x ∈ ball (0 : E) r₁ → ∀ δ ∈ 𝒞, fderiv ℂ G x δ = P δ (x + 𝔊 (w x)))
    (hw : ∀ x ∈ ball (0 : E) r₁, DifferentiableAt ℂ w x)
    (hq : ∀ x ∈ ball (0 : E) r₁, C * ‖fderiv ℂ w x‖ ≤ 1 / 4) (hr : 2 * (C * ‖w 0‖) < r₁)
    {T' : Set E} {𝒜 : E → ℝ} {χ : E → E} {r₀ : ℝ}
    (hχ : ∀ x ∈ ball (0 : E) r₁, DifferentiableAt ℂ χ x)
    (hχT : ∀ x ∈ 𝒞, σ x = x → x ∈ ball (0 : E) r₁ →
      χ x ∈ T' ∧ ‖χ x‖ ≤ 2 * ‖x‖ ∧ 𝒜 (χ x) = (G x).re)
    (hχs : ∀ y ∈ T', ‖y‖ < r₀ → ∃ x ∈ 𝒞, σ x = x ∧ ‖x‖ ≤ 2 * ‖y‖ ∧ χ x = y)
    (hr₀ : 2 * r₀ ≤ r₁) :
    ∃ y₀ ∈ T', ‖y₀‖ ≤ 4 * (C * ‖w 0‖) ∧
      (∀ y ∈ T', ‖y‖ < r₀ → 𝒜 y₀ ≤ 𝒜 y ∧ (𝒜 y ≤ 𝒜 y₀ → y = y₀)) ∧
      (∀ y ∈ T', ‖y‖ < r₀ → IsCriticalConfiguration id 𝒜 (fun _ ↦ ()) T' () y → y = y₀) ∧
      ∀ x ∈ 𝒞, σ x = x → x ∈ ball (0 : E) r₁ → χ x = y₀ →
        ∀ δ ∈ 𝒞, σ δ = δ → (fderiv ℂ G x δ).re = 0 := by
  obtain ⟨x₀, hx₀, hx₀σ, hx₀n, hx₀c, hmin, hcr⟩ :=
    exists_real_add_mul_apply_sub_le_of_fderiv_eq hσσ hσn h𝒞 hP hPσ hpos h𝔊 hC hG hGd hw hq hr
  have hx₀r : x₀ ∈ ball (0 : E) r₁ := mem_ball_zero_iff.2 (hx₀n.trans_lt hr)
  obtain ⟨h1, h2, h3⟩ := hχT x₀ hx₀ hx₀σ hx₀r
  have hpre (y : E) (hy : y ∈ T') (hyr : ‖y‖ < r₀) :
      ∃ x ∈ 𝒞, σ x = x ∧ x ∈ ball (0 : E) r₁ ∧ χ x = y := by
    obtain ⟨x, hx, hxσ, hxn, hxy⟩ := hχs y hy hyr
    exact ⟨x, hx, hxσ, mem_ball_zero_iff.2 (by linarith), hxy⟩
  refine ⟨χ x₀, h1, by linarith, fun y hy hyr ↦ ?_, fun y hy hyr hyc ↦ ?_,
    fun x hx hxσ hxr hxy ↦ ?_⟩
  · obtain ⟨x, hx, hxσ, hxr, rfl⟩ := hpre y hy hyr
    have h4 := hmin x hx hxσ hxr
    rw [h3, (hχT x hx hxσ hxr).2.2]
    rcases eq_or_ne x x₀ with rfl | hne
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
    · have h5 := hpos (x - x₀) (𝒞.sub_mem hx hx₀) (by rw [map_sub, hxσ, hx₀σ])
        (sub_ne_zero.2 hne)
      exact ⟨by linarith, fun h ↦ absurd h (not_le.2 (by linarith))⟩
  · obtain ⟨x, hx, hxσ, hxr, rfl⟩ := hpre y hy hyr
    refine congrArg χ (hcr x hx hxσ hxr fun δ hδ hδσ ↦ ?_)
    -- the curve `χ (x + t δ)` stays in the class
    have hl : HasDerivAt (fun t : ℝ ↦ x + t • δ) δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add x
    have hx0 : x + (0 : ℝ) • δ = x := by rw [zero_smul, add_zero]
    have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • δ ∈ ball (0 : E) r₁ :=
      hl.continuousAt.eventually_mem (by rw [hx0]; exact isOpen_ball.mem_nhds hxr)
    have hmem (t : ℝ) : x + t • δ ∈ 𝒞 ∧ σ (x + t • δ) = x + t • δ :=
      ⟨𝒞.add_mem hx (by rw [← Complex.coe_smul]; exact 𝒞.smul_mem _ hδ), by
        rw [map_add, map_smul, hxσ, hδσ]⟩
    have hd : HasDerivAt (fun t : ℝ ↦ χ (x + t • δ)) (fderiv ℂ χ x δ) 0 := by
      have h4 := (hχ x hxr).hasFDerivAt.restrictScalars ℝ
      rw [← hx0] at h4
      have h5 := h4.comp_hasDerivAt (0 : ℝ) hl
      rw [hx0] at h5
      exact h5
    have h4 := hyc.2.2 (fun t : ℝ ↦ χ (x + t • δ)) (congrArg χ hx0)
      (hev.mono fun t ht ↦ ⟨(hχT _ (hmem t).1 (hmem t).2 ht).1, rfl⟩) hd.differentiableAt
    have h5 : HasDerivAt (fun t : ℝ ↦ (G (x + t • δ)).re) (fderiv ℂ G x δ).re 0 := by
      have h6 := (hG x hxr).hasFDerivAt.restrictScalars ℝ
      rw [← hx0] at h6
      have h7 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h6.comp_hasDerivAt (0 : ℝ) hl)
      rw [hx0] at h7
      exact h7
    exact h5.unique (h4.congr_of_eventuallyEq
      (hev.mono fun t ht ↦ (hχT _ (hmem t).1 (hmem t).2 ht).2.2.symm))
  · have h4 := hmin x hx hxσ hxr
    rw [← h3, ← (hχT x hx hxσ hxr).2.2, hxy] at h4
    have h5 : x = x₀ := by
      by_contra hne
      have h6 := hpos (x - x₀) (𝒞.sub_mem hx hx₀) (by rw [map_sub, hxσ, hx₀σ])
        (sub_ne_zero.2 hne)
      linarith
    rw [h5]
    exact hx₀c

include h𝔤 htr hb in
/-- **The minimum from an inverse on the constrained fields**: let `𝒞` be a space of fields with
values in the complex span of `𝔤`, stable under a conjugation `σ`, `P` a symmetric real form,
positive definite on the real points of `𝒞`, and `𝔊₀` an operator into `𝒞` which inverts `P` there
for the trace pairing, `‖𝔊₀ w‖ ≤ C₀ ‖w‖`. Consider
`G x = c + J x + ½ (P (x, x) - J' (Q (x, x))) + V x`, where `Ξ` represents the form of `J' ∘ Q`,
`‖Ξ x‖ ≤ k₀ ‖x‖`, and `V` is analytic with `‖∇V(x)‖ ≤ Cg ‖x‖²`. If
`C₀ (k₀ + 4 Cg r₁) ≤ 1/4` and `2 C₀ ‖∇J‖ < r₁`, then for a chart `χ` as in
`exists_minimum_of_real_chart` there is `y₀` in the image, `‖y₀‖ ≤ 4 C₀ ‖∇J‖`, where the action
`𝒜 (χ x) = re G x` is at most its value at every point of norm `< r₀`, and which is the only
possible critical point of norm `< r₀`. It is `χ 0` only if `re J` vanishes on the real points of
`𝒞`. -/
theorem exists_minimum_of_chart_of_inverse_on_constrained
    {σ : ScaledSup S →L[ℝ] ScaledSup S} (hσσ : ∀ x, σ (σ x) = x) (hσn : ∀ x, ‖σ x‖ ≤ ‖x‖)
    {𝒞 : Submodule ℂ (ScaledSup S)} (h𝒞 : ∀ x ∈ 𝒞, σ x ∈ 𝒞)
    (h𝒞s : ∀ x ∈ 𝒞, ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A))
    {P : ScaledSup S →L[ℂ] ScaledSup S →L[ℂ] ℂ} (hP : ∀ x y, P x y = P y x)
    (hPσ : ∀ x y, P (σ x) (σ y) = starRingEnd ℂ (P x y))
    (hpos : ∀ x ∈ 𝒞, σ x = x → x ≠ 0 → 0 < (P x x).re)
    {𝔊₀ : ScaledSup T →L[ℂ] ScaledSup S} (h𝔊c : ∀ w, 𝔊₀ w ∈ 𝒞)
    (h𝔊 : ∀ δ ∈ 𝒞, ∀ w, P δ (𝔊₀ w) = ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (h𝔊n : ∀ w, ‖𝔊₀ w‖ ≤ C₀ * ‖w‖)
    (J' : Y →L[ℂ] ℂ) (Q : ScaledSup S →L[ℂ] ScaledSup S →L[ℂ] Y)
    {Ξ : ScaledSup S →ₗ[ℂ] ScaledSup T}
    (hΞ : ∀ δ x, ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun (Ξ x) l) =
      (1 / 2 : ℂ) * J' (Q x δ + Q δ x)) {k₀ : ℝ} (hΞn : ∀ x, ‖Ξ x‖ ≤ k₀ * ‖x‖) (hk₀ : 0 ≤ k₀)
    (c : ℂ) (J : ScaledSup S →L[ℂ] ℂ) {V : ScaledSup S → ℂ} {a Cg r₁ : ℝ}
    (hV : AnalyticOnNhd ℂ V (ball 0 a)) (hCg : 0 ≤ Cg)
    (hgrad : ∀ x ∈ ball (0 : ScaledSup S) a, ‖gradB (fderiv ℂ V x)‖ ≤ Cg * ‖x‖ ^ 2)
    (hr₁ : 0 < r₁) (hr₁a : 2 * r₁ ≤ a) (hsmall : C₀ * (k₀ + 4 * Cg * r₁) ≤ 1 / 4)
    (hJ : 2 * (C₀ * ‖gradB J‖) < r₁)
    {T' : Set (ScaledSup S)} {𝒜 : ScaledSup S → ℝ} {χ : ScaledSup S → ScaledSup S} {r₀ : ℝ}
    (hχ : ∀ x ∈ ball (0 : ScaledSup S) r₁, DifferentiableAt ℂ χ x)
    (hχT : ∀ x ∈ 𝒞, σ x = x → x ∈ ball (0 : ScaledSup S) r₁ →
      χ x ∈ T' ∧ ‖χ x‖ ≤ 2 * ‖x‖ ∧
        𝒜 (χ x) = (c + J x + (1 / 2 : ℂ) * (P x x - J' (Q x x)) + V x).re)
    (hχs : ∀ y ∈ T', ‖y‖ < r₀ → ∃ x ∈ 𝒞, σ x = x ∧ ‖x‖ ≤ 2 * ‖y‖ ∧ χ x = y)
    (hr₀ : 2 * r₀ ≤ r₁) :
    ∃ y₀ ∈ T', ‖y₀‖ ≤ 4 * (C₀ * ‖gradB J‖) ∧
      (∀ y ∈ T', ‖y‖ < r₀ → 𝒜 y₀ ≤ 𝒜 y ∧ (𝒜 y ≤ 𝒜 y₀ → y = y₀)) ∧
      (∀ y ∈ T', ‖y‖ < r₀ → IsCriticalConfiguration id 𝒜 (fun _ ↦ ()) T' () y → y = y₀) ∧
      (χ 0 = y₀ → ∀ δ ∈ 𝒞, σ δ = δ → (J δ).re = 0) := by
  let Ξc : ScaledSup S →L[ℂ] ScaledSup T := LinearMap.toContinuousLinearMap Ξ
  have hΞc (x : ScaledSup S) : Ξc x = Ξ x := rfl
  have hba : ball (0 : ScaledSup S) r₁ ⊆ ball 0 a := ball_subset_ball (by linarith)
  -- the gradient of `V` and its derivative
  have hVg : AnalyticOnNhd ℂ (fun x ↦ gradB (fderiv ℂ V x)) (ball 0 a) :=
    (ContinuousLinearMap.analyticOnNhd gradB Set.univ).comp hV.fderiv (Set.mapsTo_univ _ _)
  have hVg' (x : ScaledSup S) (hx : x ∈ ball (0 : ScaledSup S) r₁) :
      ‖fderiv ℂ (fun x ↦ gradB (fderiv ℂ V x)) x‖ ≤ 4 * Cg * r₁ := by
    refine (norm_fderiv_le_of_ball_zero (R := 2 * r₁) (M := Cg * (2 * r₁) ^ 2) (by positivity)
      (hVg.mono (ball_subset_ball hr₁a)).differentiableOn (fun z hz ↦ ?_) (by
        rw [mul_div_cancel_left₀ _ two_ne_zero]
        exact (mem_ball_zero_iff.1 hx).le)).trans_eq (by field_simp; ring)
    refine (hgrad z (ball_subset_ball hr₁a hz)).trans (mul_le_mul_of_nonneg_left ?_ hCg)
    exact pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le 2
  obtain ⟨w, hwd⟩ : ∃ w : ScaledSup S → ScaledSup T,
      w = fun x ↦ gradB J - Ξc x + gradB (fderiv ℂ V x) := ⟨_, rfl⟩
  have hw (x : ScaledSup S) (hx : x ∈ ball (0 : ScaledSup S) r₁) : HasFDerivAt w
      (0 - Ξc + fderiv ℂ (fun x ↦ gradB (fderiv ℂ V x)) x) x := by
    rw [hwd]
    exact ((hasFDerivAt_const _ x).sub Ξc.hasFDerivAt).add
      (hVg x (hba hx)).differentiableAt.hasFDerivAt
  have hw0 : w 0 = gradB J := by
    have h1 : gradB (fderiv ℂ V 0) = 0 := norm_le_zero_iff.1
      ((hgrad 0 (mem_ball_self (by linarith))).trans_eq (by
        rw [norm_zero, zero_pow two_ne_zero, mul_zero]))
    rw [hwd]
    simp only [map_zero, sub_zero, h1, add_zero]
  have hΞcn : ‖Ξc‖ ≤ k₀ := ContinuousLinearMap.opNorm_le_bound _ hk₀ hΞn
  -- the derivative of the functional
  have hGf (x : ScaledSup S) (hx : x ∈ ball (0 : ScaledSup S) r₁) :=
    hasFDerivAt_add_half_sub_add c J P J' Q (hV x (hba hx)).differentiableAt.hasFDerivAt
  have hGd : ∀ x ∈ 𝒞, x ∈ ball (0 : ScaledSup S) r₁ → ∀ δ ∈ 𝒞,
      fderiv ℂ (fun B ↦ c + J B + (1 / 2 : ℂ) * (P B B - J' (Q B B)) + V B) x δ =
        P δ (x + 𝔊₀ (w x)) := by
    intro x _ hx δ hδ
    have h1 := sum_trace_mul_toFun_dualGradient_of_mem_span b h𝔤 τ htr hb S T J δ (h𝒞s δ hδ)
    have h2 := sum_trace_mul_toFun_dualGradient_of_mem_span b h𝔤 τ htr hb S T (fderiv ℂ V x) δ
      (h𝒞s δ hδ)
    have h3 : ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun (w x) l) =
        J δ - (1 / 2 : ℂ) * J' (Q x δ + Q δ x) + fderiv ℂ V x δ := by
      rw [← h1, ← h2, ← hΞ, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hwd]
      simp only [ScaledSup.toFun_add, ScaledSup.toFun_sub, Pi.add_apply, Pi.sub_apply, mul_add,
        mul_sub, map_add, map_sub, hΞc]
    rw [(hGf x hx).fderiv, map_add, h𝔊 δ hδ, h3]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hP x δ]
    ring
  have h := exists_minimum_of_real_chart (T' := T') (𝒜 := 𝒜) hσσ hσn h𝒞 hP hPσ hpos h𝔊c
    (ContinuousLinearMap.opNorm_le_bound _ hC₀ h𝔊n) (w := w)
    (fun x hx ↦ (hGf x hx).differentiableAt) hGd (fun x hx ↦ (hw x hx).differentiableAt)
    (fun x hx ↦ ?_) (by rw [hw0]; exact hJ) hχ hχT hχs hr₀
  · rw [hw0] at h
    obtain ⟨y₀, hy₀, hyn, hmin, hcr, h0⟩ := h
    refine ⟨y₀, hy₀, hyn, hmin, hcr, fun hχ0 δ hδ hδσ ↦ ?_⟩
    have h1 := h0 0 𝒞.zero_mem (map_zero σ) (mem_ball_self hr₁) hχ0 δ hδ hδσ
    rw [hGd 0 𝒞.zero_mem (mem_ball_self hr₁) δ hδ, zero_add, hw0, h𝔊 δ hδ,
      sum_trace_mul_toFun_dualGradient_of_mem_span b h𝔤 τ htr hb S T J δ (h𝒞s δ hδ)] at h1
    exact h1
  · rw [(hw x hx).fderiv, zero_sub]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ (hVg' x hx)))
      hC₀).trans hsmall
    rw [norm_neg]
    exact hΞcn

end Abstract

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The minimum of the action on the Landau slice of a colour subspace, every `L ≥ 2`** (T.
Bałaban, CMP 102 (1985), 277, Propositions 5, 6 and 7, pp. 294–299, at the datum `B = 0` of (13)):
`𝔤` is a real subspace of the self-adjoint elements invariant under the conjugations. There are
`r₀ > 0`, `B ≥ 0`, `α_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume, the depth, the domain
sequence and the background, with the following property at every background `W` of the class of
(14), p. 280, `α ≤ α_*`, on a domain sequence whose first domain is the torus. Let `T` be the set of
the `𝔤`-valued fields `y` with zero logarithmic averages `Φ(y)` and `R Dᴴ c(y) = 0` (the Landau
gauge (21) of `W`), with the norm (43), and `𝒜(y)` the action of `exp(i y) W`. There is `y₀` in `T`,
`‖y₀‖ ≤ B α`, with `𝒜(y₀) ≤ 𝒜(y)` for every `y` in `T` with `‖y‖ < r₀`, and equality only at `y₀`; a
point of `T` with `‖y‖ < r₀` which is critical for `𝒜` in the class `T` is `y₀`. If `y₀ = 0`, then
`𝒜′(0)` vanishes on the tangent fields of the slice at `0`. That `‖y₀‖ < r₀` and that `y₀` is
critical are in `exists_critical_minimum_landauSlice_subrepresentation`. -/
theorem exists_minimum_landauSlice_subrepresentation [Nontrivial A] [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ r₀ B αs ϱs : ℝ, ∃ νs : ℕ, 0 < r₀ ∧ 0 ≤ B ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
    let 𝒜 : ScaledSup S → ℝ := fun y ↦ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W (ScaledSup.toFun y)).re
    let T : Set (ScaledSup S) := {y | (∀ l, ScaledSup.toFun y l ∈ 𝔤) ∧ Φ y = 0 ∧
      (R * Dᴴ) *ᵥ c (ScaledSup.toFun y) = 0}
    ∃ y₀ ∈ T, ‖y₀‖ ≤ B * α ∧ (∀ y ∈ T, ‖y‖ < r₀ → 𝒜 y₀ ≤ 𝒜 y ∧ (𝒜 y ≤ 𝒜 y₀ → y = y₀)) ∧
      (∀ y ∈ T, ‖y‖ < r₀ → IsCriticalConfiguration id 𝒜 (fun _ ↦ ()) T () y → y = y₀) ∧
      (y₀ = 0 → ∀ x : ScaledSup S, (∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)) →
        fderiv ℂ Φ 0 x = 0 → (R * Dᴴ) *ᵥ c (ScaledSup.toFun x) = 0 →
          fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
              (ScaledSup.toFun x) = 0) := by
  obtain ⟨a₃, C₄, η₁, δ₀, α₁, ϱ₁, ν₁, ha₃, hC₄, hη₁, hδ₀, hα₁, H1⟩ :=
    exists_completedLift_remainder_spec_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨C₀, α₂, ϱ₂, ν₂, hC₀, hα₂, hα₂1, H2⟩ :=
    exists_constrainedGreen_lift_norm_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨η, _, _, B₀, hB₀⟩ := selfAdjoint.exists_basis_of_trace_mul_self_pos (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hτ0
  obtain ⟨K₀, α₃, ϱ₃, ν₃, hK₀, hα₃, H3⟩ :=
    exists_currentSecondJet_trace_and_norm_le_of_kernel (ι := ι) B₀ τ htr hB₀ hL hδ₀ hη₁.le
  obtain ⟨CJ, hCJ, H4⟩ :=
    exists_norm_dualGradient_fderiv_weightedWilsonActionC_le (ι := ι) τ htr b
  obtain ⟨ε₀, ϱ₅, ν₅, hε₀, H5⟩ :=
    exists_pullbackGauge_constrained_spec_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨α₆, hα₆, ρ₆, hρ₆, M, hM, ν₆, H6⟩ :=
    LatticeGauge.exists_structureNewCoordC_star_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₇, hα₇, ν₇, ϱ₇, H7⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₈, hα₈, ν₈, ϱ₈, H8⟩ :=
    exists_mulVec_eq_zero_iff_fderiv_structureNewCoordC_eq_zero_subrepresentation (ι := ι) b τ htr
      hb h𝔤 hτ0 hL
  obtain ⟨α₉, hα₉, ρ₉, hρ₉, M₉, -, ν₉, H9⟩ :=
    exists_structureNewCoordC_mem_of_layer (ι := ι) (A := A) hL
  -- the constants
  obtain ⟨Cg, hCg⟩ : ∃ Cg : ℝ, Cg = C₄ * ∑ i, ‖(b i : A)‖ ^ 2 := ⟨_, rfl⟩
  have hCg0 : 0 ≤ Cg := by rw [hCg]; positivity
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = min ρ₆ ρ₉ := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; exact lt_min hρ₆ hρ₉
  have hM0 : 0 ≤ M := hM
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = min (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η₁ + 1)))
    (1 / (4 * η₁ * (2 * (24 * M / ρ ^ 2)) + 1)) := ⟨_, rfl⟩
  have hb₁0 : 0 < b₁ := by
    rw [hb₁]
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = min (min (a₃ / 2) (b₁ / 8)) (1 / (32 * (C₀ * Cg) + 1)) :=
    ⟨_, rfl⟩
  have hr₁0 : 0 < r₁ := by
    rw [hr₁]
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hr₁a : 2 * r₁ ≤ a₃ := by
    have : r₁ ≤ a₃ / 2 := by rw [hr₁]; exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr₁b : 8 * r₁ ≤ b₁ := by
    have : r₁ ≤ b₁ / 8 := by rw [hr₁]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr₁c : r₁ * (32 * (C₀ * Cg) + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (by rw [hr₁]; exact min_le_right _ _)
  refine ⟨r₁ / 2, 4 * (C₀ * CJ),
    min (min (min α₁ α₂) (min α₃ ε₀)) (min (min (min α₆ α₇) (min α₈ α₉))
      (min (1 / (8 * (C₀ * K₀) + 1)) (r₁ / (4 * (C₀ * CJ) + 1)))),
    max (max (max ϱ₁ ϱ₂) (max ϱ₃ ϱ₅)) (max (max ϱ₇ ϱ₈) (2 * (Fintype.card ι + 1) * L)),
    max (max (max ν₁ ν₂) (max ν₃ ν₅)) (max (max ν₆ ν₇) (max ν₈ ν₉)), by positivity, by positivity,
    lt_min (lt_min (lt_min hα₁ hα₂) (lt_min hα₃ hε₀)) (lt_min (lt_min (lt_min hα₆ hα₇)
      (lt_min hα₈ hα₉)) (lt_min (by positivity) (by positivity))),
    fun N K Mc _ hN ϱ Ω hΩ hΩ0 hϱ W α hα hαs hW ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨⟨⟨hα1, hα2⟩, hα3, hαε⟩, ⟨⟨hα6, hα7⟩, hα8, hα9⟩, hαK, hαJ⟩ := hαs
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  obtain ⟨Hl, hHc, hHf, hHn, hHs, hHa, hHk, -, -, hVf⟩ :=
    H1 N K Mc hN.1.1.1 ϱ Ω hΩ hϱ.1.1.1 W α hα hα1 hW _ rfl
  obtain ⟨𝔊₀, hcon, hinv, -, hn₀⟩ := H2 N K Mc hN.1.1.2 ϱ Ω hΩ hϱ.1.1.2 W α hα hα2 hW _ rfl
  obtain ⟨hQr, hsymm, hRr, -, -, -, -, hposm, -, hRM, -⟩ :=
    H5 N K Ω hΩ.isMultiscaleGeometry hN.1.2.2 ϱ hϱ.1.2.2 hΩ.separated_of_one_le W
      (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hαε (sq_nonneg _))) _ rfl
  intro Q' D R S c Φ 𝒜 T
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  obtain ⟨Ξ, hΞ, hΞn⟩ := H3 N K Mc hN.1.2.1 ϱ Ω hΩ hϱ.1.2.1 W α hα hα3 hW S hSw Hl hHs hHk
  have hJb := H4 L N K Ω W α hα (hα2.trans hα₂1) hW S
  obtain ⟨σ, hσ, hσn, -, hσi⟩ := ScaledSup.exists_starCLM (S := S)
    fun Z ↦ (LatticeGauge.norm_ofFun_star_covariantGradScaling _ W Z).le
  obtain ⟨hΦan, hΦ0, hΦb, hΦs⟩ := H6 N K Mc hN.2.1.1 ϱ Ω hΩ hϱ.2.2 W α hα hα6 hWp _ S hSw
    fun Z ↦ (LatticeGauge.norm_ofFun_star_covariantGradScaling _ W Z).le
  have hΦa := H7 N K Mc hN.2.1.2 ϱ Ω hΩ hϱ.2.1.1 W α hα hα7 hWp _ S
  have hΦQ := H8 N K Mc hN.2.2.1 ϱ Ω hΩ hΩ0 hϱ.2.1.2 W α hα hα8 hWp S hSw
  obtain ⟨-, -, -, hΦm⟩ := H9 N K Mc hN.2.2.2 ϱ Ω hΩ hϱ.2.2 W α hα hα9 hWp _ S hSw
  -- the spans
  have hcl : IsClosed (Submodule.span ℂ (𝔤 : Set A) : Set A) :=
    Submodule.isClosed_of_finiteDimensional _
  have hu : ∀ u : unitary A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A),
      (u : A) * n * star (u : A) ∈ Submodule.span ℂ (𝔤 : Set A) :=
    fun u n hn ↦ Submodule.IsUnitaryConjInvariant.unitary_conj_mem_span u hn
  have hl : ∀ a : A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A), ⁅a, n⁆ ∈ Submodule.span ℂ (𝔤 : Set A) :=
    fun a n hn ↦ Submodule.lie_mem_of_unitary_conj_mem hcl hu a hn
  have hm := hΦm _ hl fun g n hn ↦ Submodule.units_conj_mem_of_unitary hcl hl hu g hn
  let 𝒮 : Submodule ℂ (ScaledSup S) :=
    { carrier := {x | ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)}
      add_mem' := fun hx hy l ↦ Submodule.add_mem _ (hx l) (hy l)
      zero_mem' := fun _ ↦ Submodule.zero_mem _
      smul_mem' := fun t _ hx l ↦ Submodule.smul_mem _ t (hx l) }
  let 𝒮' : Submodule ℂ ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :=
    { carrier := {X | ∀ j i, X j i ∈ Submodule.span ℂ (𝔤 : Set A)}
      add_mem' := fun hx hy j i ↦ Submodule.add_mem _ (hx j i) (hy j i)
      zero_mem' := fun _ _ ↦ Submodule.zero_mem _
      smul_mem' := fun t _ hx j i ↦ Submodule.smul_mem _ t (hx j i) }
  -- the coordinates and the gauge condition
  let cl : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →ₗ[ℂ]
      (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) :=
    { toFun := c
      map_add' := fun x y ↦ funext fun p ↦ by simp only [c, Pi.add_apply, mul_add, map_add]
      map_smul' := fun t x ↦ funext fun p ↦ by
        simp only [c, Pi.smul_apply, mul_smul_comm, map_smul, RingHom.id_apply] }
  let U : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) := ScaledSup.equiv S
  let ℓ : ScaledSup S →L[ℂ] ({x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) :=
    (LinearMap.toContinuousLinearMap ((R * Dᴴ).mulVecLin ∘ₗ cl)).comp U
  have hℓ (x : ScaledSup S) : ℓ x = (R * Dᴴ) *ᵥ c (ScaledSup.toFun x) := rfl
  have hright : ∀ w, fderiv ℂ Φ 0 (Hl w) = w := fun w ↦
    (hΦa (Hl w)).trans (funext fun j ↦ funext fun i ↦ hHa w j i)
  have hℓH : ∀ w, ℓ (Hl w) = 0 := fun w ↦ by
    rw [hℓ, show c (ScaledSup.toFun (Hl w)) = _ from funext fun p ↦ hHc w p, mulVec_mulVec,
      ← Matrix.mul_assoc]
    have h1 : ∀ (X : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ)
        (g : ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) →
          LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ),
        R * Dᴴ * X = 0 → R * Dᴴ * X.submatrix id g = 0 := fun X g h ↦ by
      have h2 : R * Dᴴ * X.submatrix id g = (R * Dᴴ * X).submatrix id g := rfl
      rw [h2, h, submatrix_zero]
      rfl
    rw [h1 _ _ hRM, Matrix.zero_mul, zero_mulVec]
  have hF1 : ∀ v ∈ 𝒮, fderiv ℂ Φ 0 v ∈ 𝒮' := fun v hv ↦ (hm v hv).2.1
  have hsub₆ : ball (0 : ScaledSup S) ρ ⊆ ball 0 ρ₆ :=
    ball_subset_ball (by rw [hρd]; exact min_le_left _ _)
  have hsub₉ : ball (0 : ScaledSup S) ρ ⊆ ball 0 ρ₉ :=
    ball_subset_ball (by rw [hρd]; exact min_le_right _ _)
  have hhS : ∀ w ∈ 𝒮', Hl w ∈ 𝒮 := fun X hX l ↦ by
    rw [hHf X hX]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)
  -- the chart of the slice
  obtain ⟨hχan, hχ1, hχ2⟩ := linearizingMap_slice_of_fderiv Hl hρ (hΦan.mono hsub₆)
    (fun z hz ↦ hΦb z (hsub₆ hz)) hΦ0 hright hHn (hr₁b.trans hb₁.le) σ
    (starL' ℝ : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) ≃L[ℝ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A)).toContinuousLinearMap hσn
    (fun y ↦ norm_star y) (fun z hz ↦ by rw [hσ]; exact hΦs z (hsub₆ hz))
    (fun w ↦ by rw [hσ, ← hHs w]; rfl) (𝒮 := 𝒮) (𝒮' := 𝒮')
    𝒮'.isClosed_of_finiteDimensional hF1 (fun v hv hvρ ↦ (hm v hv).1 (hsub₉ hvρ)) hhS ℓ hℓH
  -- the constrained fields
  let 𝒞 : Submodule ℂ (ScaledSup S) :=
    𝒮 ⊓ LinearMap.ker (fderiv ℂ Φ 0).toLinearMap ⊓ LinearMap.ker ℓ.toLinearMap
  have h𝒞 (x : ScaledSup S) : x ∈ 𝒞 ↔ x ∈ 𝒮 ∧ fderiv ℂ Φ 0 x = 0 ∧ ℓ x = 0 := by
    simp only [𝒞, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, and_assoc]
  have hcon' (x : ScaledSup S) : x ∈ 𝒞 ↔
      levelBondAverageMatrix b τᵣ h𝔤 W K Ω *ᵥ c (ScaledSup.toFun x) = 0 ∧
        (R * Dᴴ) *ᵥ c (ScaledSup.toFun x) = 0 ∧
          ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A) :=
    (h𝒞 x).trans ⟨fun h ↦ ⟨(hΦQ x h.1).2 h.2.1, h.2.2, h.1⟩,
      fun h ↦ ⟨h.2.2, (hΦQ x h.2.2).1 h.1, h.2.1⟩⟩
  -- the conjugation
  have hτs : ∀ u : A, τ (star u) = starRingEnd ℂ (τ u) :=
    map_star_of_forall_mul_star_nonneg τ fun y ↦ map_nonneg τ (mul_star_self_nonneg y)
  have hbs (i : κ) : star (b i : A) = b i := h𝔤 (b i).2
  have hcs (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) : c (star Z) = star (c Z) :=
    funext fun p ↦ by
      have h1 := hτs ((b p.2 : A) * Z ⟨p.1.1, p.1.2⟩)
      rw [star_mul, hbs, htr] at h1
      exact h1
  have hσf (x : ScaledSup S) : ScaledSup.toFun (σ x) = star (ScaledSup.toFun x) := by
    rw [hσ, ScaledSup.toFun_ofFun]
  have hreal (y : ScaledSup S) (hy : σ y = y) (l) :
      star (ScaledSup.toFun y l) = ScaledSup.toFun y l :=
    congrFun ((hσf y).symm.trans (congrArg ScaledSup.toFun hy)) l
  have h𝒞σ : ∀ x ∈ 𝒞, σ x ∈ 𝒞 := fun x hx ↦ by
    obtain ⟨h1, h2, h3⟩ := (hcon' x).1 hx
    refine (hcon' _).2 ⟨?_, ?_, fun l ↦ ?_⟩
    · rw [hσf, hcs, mulVec_star_of_map_starRingEnd_eq hQr, h1, star_zero]
    · rw [hσf, hcs, mulVec_star_of_map_starRingEnd_eq hRr, h2, star_zero]
    · rw [hσf, Pi.star_apply, ← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
        (fun i j ↦ htr (b i) (b j)) hb (h3 l), star_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [star_smul, hbs]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)
  -- the form of `Δ_π`
  obtain ⟨Δπ, hΔd⟩ : ∃ Δπ, Δπ = (1 - D * multiscaleLandauGauge univ L K Ω
      (fun l ↦ ρ𝔤 (W l)) Q' a)ᴴ * torusHessianMatrixOfFamily
        (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W * (1 - D * multiscaleLandauGauge univ L K Ω
          (fun l ↦ ρ𝔤 (W l)) Q' a) := ⟨_, rfl⟩
  have hΔr : Δπ.map (starRingEnd ℂ) = Δπ := by
    have h1 : Δπᴴ = Δπ := by
      rw [hΔd]
      exact isHermitian_conjTranspose_mul_mul _ (isHermitian_torusHessianMatrixOfFamily _ τᵣ univ W)
    have h2 : Δπᵀ = Δπ := by
      rw [hΔd]
      exact hsymm
    ext i j
    have h3 := congrFun (congrFun h1 j) i
    have h4 := congrFun (congrFun h2 i) j
    rw [conjTranspose_apply] at h3
    exact h3.trans h4
  obtain ⟨P, hP⟩ := exists_clm_bilinear_eq_dotProduct_mulVec cl Δπ
  have hP' (Z Z') : P Z Z' = c Z ⬝ᵥ (Δπ *ᵥ c Z') := hP Z Z'
  obtain ⟨hPs, -, hVan, hVb⟩ := hVf P fun Z Z' ↦ by
    rw [hP', hΔd]
  have hPσ (Z Z') : P (star Z) (star Z') = starRingEnd ℂ (P Z Z') := by
    rw [hP', hP', hcs, hcs, mulVec_star_of_map_starRingEnd_eq hΔr, star_dotProduct_star,
      dotProduct_comm]
    rfl
  have hpos : ∀ x ∈ 𝒞, σ x = x → x ≠ 0 →
      0 < (P (ScaledSup.toFun x) (ScaledSup.toFun x)).re := fun x hx hxσ hx0 ↦ by
    obtain ⟨h1, h2, h3⟩ := (hcon' x).1 hx
    have h4 : c (ScaledSup.toFun x) ≠ 0 := fun h ↦ hx0 ((ScaledSup.equiv S).injective
      (funext fun l ↦ by
        rw [map_zero, Pi.zero_apply]
        refine (PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
          (fun i j ↦ htr (b i) (b j)) hb (h3 l)).symm.trans (Finset.sum_eq_zero fun i _ ↦ ?_)
        rw [show τ ((b i : A) * ScaledSup.toFun x l) = 0 from congrFun h ((l.site, l.dir), i),
          zero_smul]))
    have h5 := hposm _ h1 h2 h4
    have h6 : star (c (ScaledSup.toFun x)) = c (ScaledSup.toFun x) := by
      rw [← hcs, ← hσf, hxσ]
    rw [hP', hΔd]
    exact (Complex.pos_iff.1 (h5.trans_eq (congrArg (· ⬝ᵥ _) h6))).1
  have hgrad := norm_dualGradient_fderiv_le S
    (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) (fun i ↦ (b i : A)) hC₄ hVb
  rw [← hCg] at hgrad
  -- the action through the chart
  have alg : ∀ A0 J1 P1 Ax A2 J0 P0 J3 : ℂ, A2 = P1 → Ax = A0 + J0 + (1 / 2 : ℂ) * (P0 - J3) +
      (A0 + J1 + (1 / 2 : ℂ) * P1 + (Ax - A0 - J1 - (1 / 2 : ℂ) * A2) - A0 - J0 -
        (1 / 2 : ℂ) * (P0 - J3)) := by
    rintro A0 J1 P1 Ax A2 J0 P0 J3 rfl
    ring
  have hr₁K : C₀ * (α * K₀ + 4 * Cg * r₁) ≤ 1 / 4 := by
    have h1 := (le_div_iff₀ (by positivity)).1 hαK
    linarith
  have hr₁J : 2 * (C₀ * (CJ * α)) < r₁ := by
    have h1 := (le_div_iff₀ (by positivity)).1 hαJ
    linarith
  obtain ⟨y₀, hy₀, hyn, hmin, hcr, hy₀0⟩ := exists_minimum_of_chart_of_inverse_on_constrained b h𝔤
    τ htr hb S _ (σ := σ) hσi (fun x ↦ (hσn x).le) (𝒞 := 𝒞) h𝒞σ (fun x hx ↦ ((h𝒞 x).1 hx).1)
    (P := P.bilinearComp U U) (fun x y ↦ hPs _ _)
    (fun x y ↦ by
      change P (ScaledSup.toFun (σ x)) (ScaledSup.toFun (σ y)) = _
      rw [hσf, hσf]
      exact hPσ _ _) hpos (𝔊₀ := 𝔊₀) (fun w ↦ (hcon' _).2 (hcon w))
    (fun δ hδ w ↦ by
      change P (ScaledSup.toFun δ) (ScaledSup.toFun (𝔊₀ w)) = _
      rw [hP', hΔd]
      exact hinv δ ((hcon' δ).1 hδ) w) hC₀ hn₀
    ((fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0).comp (U.comp Hl))
    (fderiv ℂ (fderiv ℂ Φ) 0) (Ξ := Ξ) hΞ (k₀ := α * K₀) hΞn (by positivity)
    (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W 0)
    ((fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0).comp U)
    hVan hCg0 hgrad hr₁0 hr₁a hr₁K
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJb hC₀) zero_le_two).trans_lt hr₁J)
    (T' := T) (𝒜 := 𝒜) (r₀ := r₁ / 2) (fun x hx ↦ (hχan x hx).differentiableAt)
    (fun x hx hxσ hxr ↦ by
      obtain ⟨h1, h2, h3⟩ := (h𝒞 x).1 hx
      obtain ⟨k1, k2, k3, k4, k5⟩ := hχ1 x hxr h1 hxσ h2 h3
      have hg := fun l ↦ Submodule.mem_of_mem_span_complex_of_star_eq b h𝔤 τ htr hb (k1 l)
        (hreal _ k2 l)
      refine ⟨⟨hg, k3, k4⟩, k5, congrArg Complex.re (alg _ _ _ _ _ _ _ _ ?_)⟩
      refine (fderiv_fderiv_wilsonActionC_zero_apply_self_eq_of_landau_subrepresentation b τ htr hb
        h𝔤 L K Ω W Q' a _ hg k4).trans (Eq.trans ?_ (hP' _ _).symm)
      rw [hΔd]
      rfl)
    (fun y hy hyr ↦ by
      obtain ⟨g1, g2, g3⟩ := hy
      have hyσ : σ y = y := by
        rw [hσ, show star (ScaledSup.toFun y) = ScaledSup.toFun y from funext fun l ↦ h𝔤 (g1 l),
          ScaledSup.ofFun_toFun]
      obtain ⟨x, hx, hxσ, hx0, hxℓ, hxn, hxy⟩ := hχ2 y (mem_ball_zero_iff.2 (by linarith))
        (fun l ↦ Submodule.subset_span (g1 l)) hyσ g2 g3
      exact ⟨x, (h𝒞 x).2 ⟨hx, hx0, hxℓ⟩, hxσ, hxn, hxy⟩) (by linarith)
  refine ⟨y₀, hy₀, hyn.trans ?_, hmin, hcr, fun h0 x hx1 hx2 hx3 ↦ ?_⟩
  · calc 4 * (C₀ * _) ≤ 4 * (C₀ * (CJ * α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJb hC₀) (by norm_num)
      _ = 4 * (C₀ * CJ) * α := by ring
  · -- the real and the imaginary part of a tangent field are tangent
    have hx : x ∈ 𝒞 := (h𝒞 x).2 ⟨hx1, hx2, hx3⟩
    have hχ0 := (hχ1 0 (mem_ball_self hr₁0) 𝒮.zero_mem (map_zero σ) (map_zero _)
      (map_zero ℓ)).2.2.2.2
    rw [norm_zero, mul_zero] at hχ0
    have hJ0 := hy₀0 ((norm_le_zero_iff.1 hχ0).trans h0.symm)
    obtain ⟨j, hj⟩ : ∃ j : ScaledSup S →L[ℂ] ℂ, j = (fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0).comp U := ⟨_, rfl⟩
    rw [← hj] at hJ0
    have hjd : HasFDerivAt (fun z : ScaledSup S ↦ weightedWilsonActionC
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W (U z)) j 0 := by
      have h1 := (analyticAt_weightedWilsonActionC
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          (U 0)).differentiableAt.hasFDerivAt.comp 0 U.hasFDerivAt
      rw [map_zero] at h1
      rw [hj]
      exact h1
    have hjσ (z : ScaledSup S) : (j (σ z)).re = (j z).re := by
      have h1 := fderiv_apply_conj_of_eventually σ Complex.conjCLE.toContinuousLinearMap
        hjd.differentiableAt (Eventually.of_forall fun z ↦ by
          change weightedWilsonActionC _ _ _ W (ScaledSup.toFun (σ z)) = _
          rw [hσf]
          exact (LatticeGauge.weightedWilsonActionC_unitary_star
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) hτs (fun _ ↦ 1)
            (fun _ ↦ map_one _) W (ScaledSup.toFun z)).trans (Complex.conjCLE_apply _).symm) z
      rw [hjd.fderiv] at h1
      exact (congrArg Complex.re h1).trans (Complex.conj_re _)
    have hre (z : ScaledSup S) (hz : z ∈ 𝒞) : (j z).re = 0 := by
      have h1 := hJ0 (z + σ z) (𝒞.add_mem hz (h𝒞σ z hz)) (by rw [map_add, hσi, add_comm])
      rw [map_add, Complex.add_re, hjσ] at h1
      linarith
    have h1 := hre x hx
    have h2 := hre (Complex.I • x) (𝒞.smul_mem _ hx)
    rw [map_smul, smul_eq_mul, Complex.I_mul_re, neg_eq_zero] at h2
    have h3 : j x = 0 := Complex.ext h1 h2
    rw [hj] at h3
    exact h3

/-- **The critical minimum on the Landau slice of a colour subspace, every `L ≥ 2`**: the field `y₀`
of `exists_minimum_landauSlice_subrepresentation`, with a smaller `α_*`, so that moreover
`‖y₀‖ < r₀` and `y₀` is critical for `𝒜` in the class `T`. So on the ball `‖y‖ < r₀` of the slice
the action has exactly one critical point, and it is the minimum there. -/
theorem exists_critical_minimum_landauSlice_subrepresentation [Nontrivial A] [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ r₀ B αs ϱs : ℝ, ∃ νs : ℕ, 0 < r₀ ∧ 0 ≤ B ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
    let 𝒜 : ScaledSup S → ℝ := fun y ↦ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W (ScaledSup.toFun y)).re
    let T : Set (ScaledSup S) := {y | (∀ l, ScaledSup.toFun y l ∈ 𝔤) ∧ Φ y = 0 ∧
      (R * Dᴴ) *ᵥ c (ScaledSup.toFun y) = 0}
    ∃ y₀ ∈ T, ‖y₀‖ ≤ B * α ∧ ‖y₀‖ < r₀ ∧
      IsCriticalConfiguration id 𝒜 (fun _ ↦ ()) T () y₀ ∧
      (∀ y ∈ T, ‖y‖ < r₀ → 𝒜 y₀ ≤ 𝒜 y ∧ (𝒜 y ≤ 𝒜 y₀ → y = y₀)) ∧
      ∀ y ∈ T, ‖y‖ < r₀ → IsCriticalConfiguration id 𝒜 (fun _ ↦ ()) T () y → y = y₀ := by
  obtain ⟨r₀, B, α₁, ϱs, νs, hr₀, hB, hα₁, H⟩ :=
    exists_minimum_landauSlice_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  refine ⟨r₀, B, min α₁ (r₀ / (2 * (B + 1))), ϱs, νs, hr₀, hB, lt_min hα₁ (by positivity),
    fun N K Mc _ hN ϱ Ω hΩ hΩ0 hϱ W α hα hαs hW ↦ ?_⟩
  obtain ⟨hα1, hα2⟩ := le_min_iff.1 hαs
  obtain ⟨y₀, hy₀, hn, hmin, hcr, -⟩ := H N K Mc hN ϱ Ω hΩ hΩ0 hϱ W α hα hα1 hW
  have hlt : ‖y₀‖ < r₀ := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (B + 1))).1 hα2
    nlinarith [mul_nonneg hB hα]
  have hc := isCriticalConfiguration_re_weightedWilsonActionC_of_forall_norm_lt
    _ τ W hy₀ hlt fun y hy h ↦ (hmin y hy h).1
  exact ⟨y₀, hy₀, hn, hlt, hc, hmin, hcr⟩

end LatticeGauge.Multiscale
