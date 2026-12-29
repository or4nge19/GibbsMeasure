/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCovariantHolder

/-!
# A curved joint witness of the first entry of (3.43) for `G`

A WITNESS,
`smul_grad_inv_gaugeComplementHessian_add_sub_le_curved_witness`, gives the hypotheses of the
first entry jointly at a curved background with a nonzero source on one cell, and its conclusion
there.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **A curved joint witness of
`exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_add_sub_le`**: at the complex
`2 × 2` matrices, depth `K = k = 1` and the curved background of
`exists_curved_plaquette_current_depth_one`, with a nonzero source `f` on the links based in the
cell of a corner, the hypotheses hold together and the conclusion holds.

Exercises: (i) premise satisfiability, jointly, at one curved background with a nonzero source in
the cell of a corner; (iii) non-degeneracy: the curvature, `ε > 0`, a coarse bond and `f ≠ 0` are
stated in the same example. Not (ii). NOT shown: `ε_J > 0` with a nonzero current, `𝒲 ≠ 0` at
this background, or `G f ≠ 0`. -/
theorem smul_grad_inv_gaugeComplementHessian_add_sub_le_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∃ (Cβ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∃ (c : ι → ZMod (towerSize L (N + 1) 1))
          (f : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ),
        layerCorner L 1 Ω c = c ∧ f ≠ 0 ∧ ∀ q, f q ≠ 0 → layerCorner L 1 Ω q.1.1 = c) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (c : ι → ZMod (towerSize L (N + 1) 1)), layerCorner L 1 Ω c = c →
      ∀ f : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L 1 Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ζ : (ι → ZMod (towerSize L (N + 1) 1)) → ℂ)
        (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L 1 Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L 1 Ω y →
          layerScale L 1 Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L (N + 1) 1)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
                ((gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
                ((gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cβ β * H * (Zβ + Z) * layerScale L 1 Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω y) c)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_add_sub_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj R).elim fun Cβ h ↦ h.elim fun δ h ↦ h.elim fun εs h ↦
      h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.2.1 proj
  have hc : layerCorner L 1 Ω (layerCorner L 1 Ω 0) = layerCorner L 1 Ω 0 :=
    layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block 0
  refine ⟨Cβ, δ, H.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    ⟨layerCorner L 1 Ω 0, fun q ↦ if q.1.1 = layerCorner L 1 Ω 0 then (1 : ℂ) else 0, hc,
      fun h ↦ ?_, fun q hq ↦ ?_⟩,
    H.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ _) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ hJ0
      hJs hJ⟩
  · have h0 := congrFun h ((layerCorner L 1 Ω 0, μ₀), Classical.arbitrary κ)
    simp at h0
  · have hq' : q.1.1 = layerCorner L 1 Ω 0 := by
      by_contra h
      exact hq (by simp [h])
    rw [hq']
    exact hc

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.smul_grad_inv_gaugeComplementHessian_add_sub_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.smul_grad_inv_gaugeComplementHessian_add_sub_le_curved_witness
