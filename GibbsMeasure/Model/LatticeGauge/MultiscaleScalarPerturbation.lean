/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichlet
public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreen

/-!
# Scalar multiscale perturbations with complete cell reads

The local defect of the actual scalar operator includes both neighbouring links and
both changing site-mean factors. It applies to arbitrary fields, hence also to the
zero-extended Dirichlet solution. No exterior entering link is removed.

This is an input to research reconstruction rs60 (3.6), not the source comparison
(9.1). REG-X still owes its weighted scalar bootstrap, squared-Gram assembly and
source common-read/boundary specialization.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The scalar operator defect at one site, retaining the complete cell in the mass term.
The value and difference hypotheses read the zero-extended field on both sides of every
link. The smallness conditions here are local analytic inputs, not a source-instance claim. -/
theorem norm_euclideanField_multiscaleOperatorW_sub_flat_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼)
    (hM : ∀ c y, ‖M c y‖ ≤ 1) (W : (ι → ZMod n) → ℝ)
    (v : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n)
    {α β δ A B : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hU : ∀ μ, ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α ∧
      ‖(U ⟨x - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hdiv : ‖divergence (Pi.single · 1) (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x‖ ≤ β)
    (hv : ‖euclideanField v x‖ ≤ A)
    (hv' : ∀ μ, ‖euclideanField v (x - Pi.single μ 1)‖ ≤ A)
    (hDv : ∀ μ, ‖euclideanField v (x + Pi.single μ 1) - euclideanField v x‖ ≤ B ∧
      ‖euclideanField v (x - Pi.single μ 1) - euclideanField v x‖ ≤ B)
    (hMP : ∀ y, layerCorner L k Ω y = layerCorner L k Ω x →
      ‖M (layerCorner L k Ω x) y - 1‖ ≤ δ) :
    ‖euclideanField (multiscaleOperatorW U (cellKernelMatrix L k Ω M) W *ᵥ v) x -
      euclideanField (multiscaleOperatorW 1
        (cellKernelMatrix L k Ω (fun _ _ ↦ 1)) W *ᵥ v) x‖ ≤
      β * A + Fintype.card ι * (2 * α * B + α ^ 2 * A) +
        2 * δ * |W (layerCorner L k Ω x)| *
          ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
            ‖euclideanField v y‖ := by
  have hflat : euclideanField (((torusDiffMatrix
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
        torusDiffMatrix 1) *ᵥ v) x =
      LatticeResolvent.latticeLaplacianCLM 𝔼 (Pi.single · 1) 1 (euclideanField v) x := by
    have h := euclideanField_covariantLaplacian_sub_eq (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) v x
    apply sub_eq_zero.1
    simpa [divergence_apply] using h
  have hΔ := norm_euclideanField_covariantLaplacian_sub_le
    (Pi.single · 1) U v x hα hU hdiv hv hv' hDv
  rw [← hflat] at hΔ
  have hmass := norm_euclideanField_cellKernelMatrix_mass_sub_le hM
    (P := fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼)) (fun _ _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun z ↦ by simp) W v x hδ hMP
  have hadd (V : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) :
      euclideanField (multiscaleOperatorW V Q W *ᵥ v) x =
        euclideanField (((torusDiffMatrix V)ᴴ * torusDiffMatrix V) *ᵥ v) x +
          euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ v) x := by
    ext i
    simp only [multiscaleOperatorW, add_mulVec, euclideanField, Pi.add_apply, PiLp.add_apply]
  rw [hadd, hadd, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hΔ hmass)

end LatticeGauge.Multiscale
