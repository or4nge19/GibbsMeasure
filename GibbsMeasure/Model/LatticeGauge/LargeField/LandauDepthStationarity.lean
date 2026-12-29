/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.RealForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRetraction
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstraintFibre

/-!
# The Wilson equation in coordinates on the full fibre

After retraction one can test the action along every real line of the
linearised fibre. The holomorphic action agrees with the real action there.
Consequently the entire complex derivative vanishes in each real direction.
The kernel is stable under conjugation, so these tests imply the complex
equation with both penalty terms, in the coordinates used by the Green bound.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex

namespace LatticeGauge

variable {X ι A E B : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Y" => LatticeLink X ι → selfAdjoint A
local notation "Z" => LatticeLink X ι → A

/-- A real variation in the fibre annihilates the complex derivative. The
variation only has to be real and admissible along the one line being tested. -/
theorem IsCriticalConfiguration.fderiv_wilsonActionC_comp_eq_zero
    (e : ι → X) (W : LatticeLink X ι → unitary A) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a, τ (star a) = star (τ a)) {Q : Y → B} {C : Set Y} {y : Y}
    (hc : IsCriticalConfiguration id (fun v ↦ plaquetteAction e
      (reCLM ∘L τ.restrictScalars ℝ) univ (twistField W v)) Q C (Q y) y)
    (χ : E → Z) {x : E} (hχ : DifferentiableAt ℂ χ x)
    (hx : χ x = fun a ↦ (y a : A)) (d : E)
    (hd : ∀ᶠ t : ℝ in 𝓝 0, ∃ v ∈ C, Q v = Q y ∧
      χ (x + (t : ℂ) • d) = fun a ↦ (v a : A)) :
    fderiv ℂ (fun w ↦ weightedWilsonActionC e τ (fun _ ↦ 1) W (χ w)) x d = 0 := by
  let F := fun w ↦ wilsonActionC e τ W (χ w)
  let g := fun t : ℝ ↦ x + (t : ℂ) • d
  let P : Z →L[ℝ] Y := ContinuousLinearMap.pi fun a ↦
    (selfAdjointPartL ℝ A).comp (.proj a)
  let γ := fun t ↦ P (χ (g t))
  have hg : HasDerivAt g d 0 := by
    simpa [g] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const d).const_add x
  have hg₀ : g 0 = x := by simp [g]
  have hP (v : Y) : P (fun a ↦ (v a : A)) = v := funext fun a ↦ selfAdjointPartL_coe (v a)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ C ∧ Q (γ t) = Q y ∧
      F (g t) = (plaquetteAction e (reCLM ∘L τ.restrictScalars ℝ) univ
        (twistField W (γ t)) : ℂ) := by
    filter_upwards [hd] with t ht
    obtain ⟨v, hv, hq, hv'⟩ := ht
    change χ (g t) = _ at hv'
    have hγ : γ t = v := by rw [show γ t = P (χ (g t)) from rfl, hv', hP]
    rw [hγ]
    refine ⟨hv, hq, ?_⟩
    unfold F
    rw [hv']
    simpa only [one_smul] using
      wilsonActionC_smul_coe_eq_plaquetteAction_twistField e τ hτ W v 1
  have hγ₀ : γ 0 = y := by unfold γ; rw [hg₀, hx, hP]
  have hγ : DifferentiableAt ℝ γ 0 := by
    refine DifferentiableAt.comp (𝕜 := ℝ) (g := ⇑P) (f := χ ∘ g) 0 ?_ ?_
    · exact P.differentiableAt
    · exact ((hχ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hg hg₀.symm).differentiableAt
  have hs := hc.2.2 γ hγ₀ (he.mono fun _ h ↦ ⟨h.1, h.2.1⟩) hγ
  have hF : DifferentiableAt ℂ F x :=
    (analyticAt_wilsonActionC e τ W (χ x)).differentiableAt.comp x hχ
  have h₁ : HasDerivAt (fun t ↦ F (g t)) (fderiv ℂ F x d) 0 :=
    (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hg hg₀.symm
  have h₂ : HasDerivAt (fun t ↦ F (g t)) ((0 : ℝ) : ℂ) 0 :=
    hs.ofReal_comp.congr_of_eventuallyEq (he.mono fun _ h ↦ h.2.2)
  change fderiv ℂ F x d = 0
  simpa only [Complex.ofReal_zero] using h₁.unique h₂

/-- The full constrained equation in bond coordinates. Only real directions
of the constraint kernel have to give admissible curves. The source is the
chart derivative minus the Hessian term, without a reality premise on it. -/
theorem IsCriticalConfiguration.star_dotProduct_wilsonActionC_eq_zero
    {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    (e : ι → X) (W : LatticeLink X ι → unitary A) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a, τ (star a) = star (τ a)) {Q : Y → B} {C : Set Y} {y : Y}
    (hc : IsCriticalConfiguration id (fun v ↦ plaquetteAction e
      (reCLM ∘L τ.restrictScalars ℝ) univ (twistField W v)) Q C (Q y) y)
    (χ : E → Z) {x : E} (hχ : DifferentiableAt ℂ χ x)
    (hx : χ x = fun a ↦ (y a : A)) (v : (I → ℂ) →ₗ[ℂ] E)
    (P : Matrix J I ℂ) (hP : ∀ d, P *ᵥ d = 0 → P *ᵥ star d = 0)
    (hline : ∀ d, P *ᵥ d = 0 → star d = d → ∀ᶠ t : ℝ in 𝓝 0,
      ∃ w ∈ C, Q w = Q y ∧ χ (x + (t : ℂ) • v d) = fun a ↦ (w a : A))
    (M : Matrix I I ℂ) (D : Matrix I K ℂ) (R : Matrix K K ℂ) (U : Matrix J J ℂ)
    (z : I → ℂ) (hz : R *ᵥ (Dᴴ *ᵥ z) = 0) :
    let F := fun w ↦ weightedWilsonActionC e τ (fun _ ↦ 1) W (χ w)
    let f := fun i ↦ fderiv ℂ F x (v (Pi.single i 1)) - (M *ᵥ z) i
    ∀ d, P *ᵥ d = 0 → star d ⬝ᵥ ((M + D * R * Dᴴ + Pᴴ * U * P) *ᵥ z + f) = 0 := by
  intro F f
  let g : (I → ℂ) →ₗ[ℂ] ℂ := (fderiv ℂ F x).toLinearMap.comp v
  have hreal (d) (hd : P *ᵥ d = 0) (hr : star d = d) : g d = 0 :=
    hc.fderiv_wilsonActionC_comp_eq_zero e W τ hτ χ hχ hx (v d) (hline d hd hr)
  have hall (d) (hd : P *ᵥ d = 0) : g d = 0 := by
    have h₁ := hreal (d + star d) (by rw [mulVec_add, hd, hP d hd, add_zero])
      (by rw [star_add, star_star, add_comm])
    have h₂ := hreal (Complex.I • (d - star d))
      (by rw [mulVec_smul, mulVec_sub, hd, hP d hd, sub_self, smul_zero])
      (by rw [star_smul, star_sub, star_star, Complex.star_def, conj_I, neg_smul,
            ← smul_neg, neg_sub])
    rw [map_add] at h₁
    rw [map_smul, map_sub, smul_eq_mul] at h₂
    have hh := (mul_eq_zero.mp h₂).resolve_left I_ne_zero
    linear_combination h₁ / 2 + hh / 2
  intro d hd
  have hg : g (star d) = star d ⬝ᵥ fun i ↦ g (Pi.single i 1) := by
    have he : ∑ i, star d i • (Pi.single i (1 : ℂ) : I → ℂ) = star d := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← he, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
  have hf : M *ᵥ z + f = fun i ↦ g (Pi.single i 1) := by
    funext i
    change (M *ᵥ z) i + (g (Pi.single i 1) - (M *ᵥ z) i) = _
    abel
  rw [add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hz, mulVec_zero,
    add_zero, ← mulVec_mulVec, ← mulVec_mulVec, add_right_comm, hf, dotProduct_add,
    star_dotProduct_conjTranspose_mulVec_eq_zero hd, add_zero, ← hg]
  exact hall _ (hP d hd)

end LatticeGauge
