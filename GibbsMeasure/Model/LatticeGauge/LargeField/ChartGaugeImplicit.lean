/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauSolve
public import GibbsMeasure.Mathlib.Analysis.Analytic.Implicit

/-!
# Analytic perturbations of the multiscale Landau equations

Apply the inhomogeneous Landau solver to the two right hand sides, including
the nonlinear remainders. This gives an equation on precisely the site space.
The right hand sides may have arbitrary first derivatives in the data.
-/

@[expose] public section

open Finset Matrix Filter Topology

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- The local analytic solution and its graph for two coupled Landau equations
with analytic right hand sides stationary in the unknown at the base point.
The first right hand side is projected, the second is in cell-sum units. -/
theorem exists_analyticAt_multiscaleLandauSystem (S : Finset (ι → ZMod n))
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a))
    {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    let Y := {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ
    let Z := CornerIndex L k Ω S κ → ℂ
    let P := multiscaleLandauProjection S L k Ω U Q a
    let D := laplacianOn S U
    let C := averageOn S L k Ω Q
    ∀ B : E × Y → Y × Z, AnalyticAt 𝕜 B 0 → B 0 = 0 →
    HasFDerivAt (fun l ↦ B (0, l)) (0 : Y →L[𝕜] Y × Z) 0 →
    let eqn := fun p : E × Y ↦
      P *ᵥ (D *ᵥ p.2) = P *ᵥ (B p).1 ∧ C *ᵥ p.2 = (B p).2
    ∃ ψ : E → Y, ψ 0 = 0 ∧ AnalyticAt 𝕜 ψ 0 ∧
      (∀ᶠ x in 𝓝 0, eqn (x, ψ x)) ∧ ∀ᶠ p in 𝓝 0, eqn p ↔ ψ p.1 = p.2 := by
  intro Y Z P D C B ha hb hd eqn
  let G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  let H := multiscaleLandauMinimizer S L k Ω U Q a
  let V := cornerWeight (κ := κ) S L k Ω a
  let T : (Y × Z) →ₗ[ℂ] Y :=
    { toFun := fun b ↦ G *ᵥ (P *ᵥ b.1) + H *ᵥ b.2 + G *ᵥ (P *ᵥ (Cᴴ *ᵥ (V *ᵥ b.2)))
      map_add' := fun b c ↦ by
        dsimp only [Prod.fst_add, Prod.snd_add]
        rw [mulVec_add, mulVec_add, mulVec_add, mulVec_add, mulVec_add, mulVec_add, mulVec_add]
        abel
      map_smul' := fun t b ↦ by
        dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        rw [mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul,
          mulVec_smul, mulVec_smul, smul_add, smul_add] }
  let R := T.toContinuousLinearMap.restrictScalars 𝕜
  let F := fun p : E × Y ↦ p.2 - R (B p)
  have han : AnalyticAt 𝕜 F 0 := analyticAt_snd.sub ((R.analyticAt _).comp ha)
  have hpart : fderiv 𝕜 F 0 ∘L ContinuousLinearMap.inr 𝕜 E Y = ContinuousLinearMap.id 𝕜 Y := by
    rw [← han.eventually_fderiv_partial_eq.self_of_nhds]
    have h := (hasFDerivAt_id (𝕜 := 𝕜) (0 : Y)).sub (R.hasFDerivAt.comp _ hd)
    simpa only [ContinuousLinearMap.comp_zero, sub_zero] using! h.fderiv
  have he (p : E × Y) : eqn p ↔ F p = F 0 := by
    have hP : P *ᵥ (P *ᵥ (B p).1) = P *ᵥ (B p).1 := by
      rw [mulVec_mulVec, (isStarProjection_multiscaleLandauProjection S hK).isIdempotentElem.eq]
    have h₀ : F 0 = 0 := by simp [F, hb]
    rw [h₀, show F p = p.2 - R (B p) from rfl, sub_eq_zero]
    exact multiscaleLandauSystem_eq_iff S hgeom hsupp hS hB hK _ hP _ _
  obtain ⟨ψ, h₀, hψ, _, hsol, huniq⟩ := han.exists_implicitFunction
    (by rw [hpart]; exact ⟨ContinuousLinearEquiv.refl 𝕜 Y, rfl⟩)
  refine ⟨ψ, h₀, hψ, ?_, ?_⟩
  · filter_upwards [hsol] with x hx
    exact (he _).mpr hx
  · filter_upwards [huniq] with p hp
    exact (he p).trans hp

end LatticeGauge.Multiscale
