/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletWardCorrectionGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectContractionWitness

/-!
# A curved witness of the Ward correction at the Green function of a domain

The hypotheses of `exists_norm_wardCorrection_on_inv_torusHessianMatrixOn_le` and of
`exists_norm_pathHolonomy_on_inv_torusHessianMatrixOn_le` hold together on a
domain `S ≠ univ` at the datum of `exists_curved_domain_datum_current_le`: `2 × 2` matrices with the
adjoint representation, the depth-one geometry whose `Ω₁` is the block of side `L` of the origin, a
centred box `S` far from `Ω₁`, a curved background with a small nonzero current, `Ξ = η · 1` with a
small `η`, and `Q`, `G = (Δ_a↾S)⁻¹` named by their equations.

## Main statements

* `norm_torusDiff_on_inv_torusHessianMatrixOn_witness`,
  `norm_wardCorrection_on_inv_torusHessianMatrixOn_witness`: the joint witnesses of the values of
  `A_S t` and `G 𝒲_S t` (the a priori bound is
  `norm_le_two_mul_of_eq_add_gaugeDefect_on_inv_torusHessianMatrixOn_witness`).
* `norm_pathHolonomy_on_inv_torusHessianMatrixOn_witness`: that of the transported Hölder bound.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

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

/-- **The joint witness of `A_S t` on the solutions of `t = s + Θ_S t` with Dirichlet
conditions at the Green function of the `1`-forms of a domain `S ≠ univ`, at a current-carrying
curved background**: the hypotheses of `exists_norm_wardCorrection_on_inv_torusHessianMatrixOn_le`
(radius `r = 1`) hold together at the datum of `exists_curved_domain_datum_current_le` with
`Ξ = η · 1`, `η > 0`, `e = η L²`, the current small enough for `θ ≤ 1/2`, and `Q`,
`G = (Δ_a↾S)⁻¹` named by their equations; its second conclusion (the value of `A_S t`) is stated
for every ordering, contour choice, rate, source and solution.

Exercises: (i) premise satisfiability, jointly, including `θ ≤ 1/2` (regime-dependent: met by the
smallness of `ε_J` and `η`); (iii) `S ≠ univ` with `Ω₁` nonempty and inside `S`, the curvature at
every plaquette of the `(μ₀, ν₀)` planes, `ε > 0`, `ε_J > 0`, the current nonzero at every link
along `μ₀`, `Ξ ≠ 0` and `e > 0` are stated in the same example. Not (ii). NOT shown: a solution
`t ≠ 0`; `G ≠ 0`; a lower bound of `A_S t`. -/
theorem norm_torusDiff_on_inv_torusHessianMatrixOn_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) :
    ∃ (C₁ C₁Ξ C₂ C₂Ξ C₃ C₄ C₄Ξ CG lam₀ ϱ₀ η : ℝ) (N : ℕ)
      (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧ 0 ≤ C₂Ξ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₄Ξ ∧ 0 ≤ CG ∧ 0 < lam₀ ∧
      0 < η ∧ 0 < ε ∧ 0 < εJ ∧
      IsMultiscaleGeometry L 1 Ω ∧
      (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      ((η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)).IsHermitian ∧
      (η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) ≠ 0 ∧
      (∀ (v : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L (N + 1) 1)) × ι),
        ‖euclideanField (((η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)) *ᵥ v) x‖ ≤
          η * (L : ℝ) ^ 2 / layerScale L 1 Ω x.1 ^ 2 *
            ⨆ y : {y : (ι → ZMod (towerSize L (N + 1) 1)) × ι // ((SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist
                y.1 x.1 : ℝ) ≤ 1 * layerScale L 1 Ω x.1}, ‖euclideanField v y.1‖) ∧
      (∀ r₀ : ℝ, 0 ≤ r₀ → r₀ ≤ lam₀ →
        (C₁ * εJ + C₁Ξ * (η * (L : ℝ) ^ 2)) * (1 + (C₂ * εJ + C₂Ξ * (η * (L : ℝ) ^ 2)) *
          (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2) ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ Q : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) W +
            (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω
                  (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W c z 𝒜)) a *
              ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L 1 Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ))⁻¹ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (r₀ : ℝ), 0 ≤ r₀ → r₀ ≤ lam₀ →
      ∀ (t s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ) (A' : ℝ),
      t = s + Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
              c z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                  c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                        c z 𝒜)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                        c z 𝒜)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                        t y.1))))) -
          multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
              c z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                  c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                (T *ᵥ
                  (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                      (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                    (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                      (Subtype.val : BondOn S κ → _)
                      (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} →
                        _)) *ᵥ
                    ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                          c z 𝒜)) a)⁻¹ *ᵥ
                      (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                          c z 𝒜)) a *ᵥ
                        fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                          t y.1)))))))
          0 →
      (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L 1 Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
        ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix (Subtype.val : BondOn S κ → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _) *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                  c z 𝒜)) a)⁻¹ *ᵥ
              (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                  c z 𝒜)) a *ᵥ
                fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦ t y.1))) 0)
            (x, μ)‖ ≤
          C₃ * (2 * A') * layerScale L 1 Ω x ^ (p + 1) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine (exists_norm_wardCorrection_on_inv_torusHessianMatrixOn_le b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj zero_le_one p).elim fun C₁ hK ↦ hK.elim fun C₁Ξ hK ↦ hK.elim fun C₂ hK ↦
      hK.elim fun C₂Ξ hK ↦ hK.elim fun C₃ hK ↦ hK.elim fun C₄ hK ↦ hK.elim fun C₄Ξ hK ↦
        hK.elim fun CG hK ↦ hK.elim fun lam₀ hK ↦ hK.elim fun ϱ₀ hK ↦ hK.elim fun ε₂ hK ↦
          hK.elim fun ν₁ hK ↦ ?_
  have hC₁ := hK.1
  have hC₁Ξ := hK.2.1
  have hC₂ := hK.2.2.1
  have hC₂Ξ := hK.2.2.2.1
  have hC₃ := hK.2.2.2.2.1
  have hC₄ := hK.2.2.2.2.2.1
  have hC₄Ξ := hK.2.2.2.2.2.2.1
  have hCG := hK.2.2.2.2.2.2.2.1
  have hlam₀ := hK.2.2.2.2.2.2.2.2.1
  have hε₂ := hK.2.2.2.2.2.2.2.2.2.1
  have H := hK.2.2.2.2.2.2.2.2.2.2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp ((lam₀ + lam₀) * Fintype.card ι) * CG := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 1 + (C₂ + C₂Ξ) * M := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (Real.exp_pos _).le hCG
  have hK₂1 : 1 ≤ K₂ := by
    have h := mul_nonneg (add_nonneg hC₂ hC₂Ξ) hM0
    rw [hK₂]
    linarith only [h]
  have hK₂0 : 0 < K₂ := by linarith only [hK₂1]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = 1 / (4 * (C₁ + C₁Ξ + 1) * K₂) := ⟨_, rfl⟩
  have ht₀0 : 0 < t₀ := by
    rw [ht₀]
    have h1 : 0 < C₁ + C₁Ξ + 1 := by linarith only [hC₁, hC₁Ξ]
    exact div_pos one_pos (mul_pos (mul_pos four_pos h1) hK₂0)
  have ht₀1 : t₀ ≤ 1 := by
    have h4 : 1 ≤ 4 * (C₁ + C₁Ξ + 1) * K₂ :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hC₁, hC₁Ξ]) hK₂1
    rw [ht₀, div_le_one (by linarith only [h4])]
    exact h4
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU, hcurv, hJ, hcur,
      hεJt⟩ :=
    exists_curved_domain_datum_current_le b τ hb (L := L) hμν proj hproj ϱ₀
      (lt_min hε₂ (div_pos ht₀0 hLpos)) ν₁
  have hεε' : ε ≤ ε₂ := hεε.trans (min_le_left _ _)
  have hεJ' : εJ ≤ t₀ := hεJt.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _)
    hLpos.le).trans_eq (div_mul_cancel₀ t₀ hLpos.ne'))
  have he : t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2 = t₀ := div_mul_cancel₀ t₀ (pow_pos hLpos 2).ne'
  have hη : 0 < t₀ / (L : ℝ) ^ 2 := div_pos ht₀0 (pow_pos hLpos 2)
  have hθ : ∀ r₀ : ℝ, r₀ ≤ lam₀ →
      (C₁ * εJ + C₁Ξ * (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
        (1 + (C₂ * εJ + C₂Ξ * (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
          (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2 := by
    intro r₀ hr₀
    rw [he]
    have hm : Real.exp ((r₀ + r₀) * Fintype.card ι) * CG ≤ M := by
      rw [hM]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (add_le_add hr₀ hr₀) (Nat.cast_nonneg _)))
        hCG
    have hm0 : 0 ≤ Real.exp ((r₀ + r₀) * Fintype.card ι) * CG :=
      mul_nonneg (Real.exp_pos _).le hCG
    have hX : C₁ * εJ + C₁Ξ * t₀ ≤ (C₁ + C₁Ξ) * t₀ :=
      (add_le_add (mul_le_mul_of_nonneg_left hεJ' hC₁) le_rfl).trans_eq (by ring)
    have hY : C₂ * εJ + C₂Ξ * t₀ ≤ C₂ + C₂Ξ :=
      (add_le_add (mul_le_mul_of_nonneg_left (hεJ'.trans ht₀1) hC₂)
        (mul_le_mul_of_nonneg_left ht₀1 hC₂Ξ)).trans_eq (by ring)
    have h1 : 1 + (C₂ * εJ + C₂Ξ * t₀) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) ≤ K₂ := by
      rw [hK₂]
      exact add_le_add le_rfl (mul_le_mul hY hm hm0 (add_nonneg hC₂ hC₂Ξ))
    have hX0 : 0 ≤ C₁ * εJ + C₁Ξ * t₀ :=
      add_nonneg (mul_nonneg hC₁ hεJ.le) (mul_nonneg hC₁Ξ ht₀0.le)
    have hY0 : 0 ≤ 1 + (C₂ * εJ + C₂Ξ * t₀) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) :=
      add_nonneg zero_le_one (mul_nonneg (add_nonneg (mul_nonneg hC₂ hεJ.le)
        (mul_nonneg hC₂Ξ ht₀0.le)) hm0)
    refine (mul_le_mul hX h1 hY0 (mul_nonneg (add_nonneg hC₁ hC₁Ξ) ht₀0.le)).trans ?_
    rw [ht₀, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (mul_pos (mul_pos four_pos
      (by linarith only [hC₁, hC₁Ξ] : (0 : ℝ) < C₁ + C₁Ξ + 1)) hK₂0)]
    nlinarith only [hK₂0, hC₁, hC₁Ξ]
  have hℓ : ∀ (Ω' : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (x : ι → ZMod (towerSize L (N + 1) 1)), layerScale L 1 Ω' x ^ 2 ≤ (L : ℝ) ^ 2 :=
    fun Ω' x ↦ pow_le_pow_left₀ (layerScale_pos hL0 x).le
      ((pow_le_pow_right₀ hL1R (layer_le 1 Ω' x)).trans_eq (pow_one _)) 2
  have hL1 : 1 ≤ L := by omega
  have hBS : Nonempty (BondOn S κ) := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    exact ⟨⟨((y, μ₀), i), Or.inl (hΩS hy)⟩⟩
  have hΞh : (((t₀ / (L : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix
      (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
      (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal (t₀ / (L : ℝ) ^ 2))
  refine ⟨C₁, C₁Ξ, C₂, C₂Ξ, C₃, C₄, C₄Ξ, CG, lam₀, ϱ₀, t₀ / (L : ℝ) ^ 2, N, S, W, ε, εJ, hC₁,
    hC₁Ξ, hC₂, hC₂Ξ, hC₃, hC₄, hC₄Ξ, hCG, hlam₀, hη, hε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU,
    hcurv, hJ, hcur, hΞh,
    smul_ne_zero (Complex.ofReal_ne_zero.2 hη.ne') one_ne_zero,
    norm_euclideanField_smul_one_mulVec_le_iSup hL0 zero_le_one hη.le (hℓ _),
    fun r₀ _ hr₀l ↦ hθ r₀ hr₀l, fun o ho ho' F hF Q hQ T hT c₀ r₀ hr₀ hr₀l t s A' hts hs ↦ ?_⟩
  have key := H (N + 1) 1 1 _ hgeom le_rfl hνN
    (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) S hsepS o ho ho' F hF W ε hε.le hεε' hU
    εJ hεJ.le hJ _ (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2) hΞh (mul_nonneg hη.le (pow_pos hLpos 2).le)
    (norm_euclideanField_smul_one_mulVec_le_iSup hL0 zero_le_one hη.le (hℓ _)) Q hQ T hT c₀ r₀
    hr₀ hr₀l (hθ r₀ hr₀l) t s A' hts hs
  exact fun x μ ↦ (key.2 x μ).1

/-- **The joint witness of `G 𝒲_S t` on the solutions of `t = s + Θ_S t` with Dirichlet
conditions at the Green function of the `1`-forms of a domain `S ≠ univ`, at a current-carrying
curved background**: the hypotheses of `exists_norm_wardCorrection_on_inv_torusHessianMatrixOn_le`
(radius `r = 1`) hold together at the datum of `exists_curved_domain_datum_current_le` with
`Ξ = η · 1`, `η > 0`, `e = η L²`, the current small enough for `θ ≤ 1/2`, and `Q`,
`G = (Δ_a↾S)⁻¹` named by their equations; its third conclusion (the value of `G 𝒲_S t`) is stated
for every ordering, contour choice, rate, source and solution.

Exercises: (i) premise satisfiability, jointly, including `θ ≤ 1/2` (regime-dependent: met by the
smallness of `ε_J` and `η`); (iii) `S ≠ univ` with `Ω₁` nonempty and inside `S`, the curvature at
every plaquette of the `(μ₀, ν₀)` planes, `ε > 0`, `ε_J > 0`, the current nonzero at every link
along `μ₀`, `Ξ ≠ 0` and `e > 0` are stated in the same example. Not (ii). NOT shown: a solution
`t ≠ 0`; `G ≠ 0`; a lower bound of `G 𝒲_S t`. -/
theorem norm_wardCorrection_on_inv_torusHessianMatrixOn_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) :
    ∃ (C₁ C₁Ξ C₂ C₂Ξ C₃ C₄ C₄Ξ CG lam₀ ϱ₀ η : ℝ) (N : ℕ)
      (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧ 0 ≤ C₂Ξ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₄Ξ ∧ 0 ≤ CG ∧ 0 < lam₀ ∧
      0 < η ∧ 0 < ε ∧ 0 < εJ ∧
      IsMultiscaleGeometry L 1 Ω ∧
      (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      ((η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)).IsHermitian ∧
      (η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) ≠ 0 ∧
      (∀ (v : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L (N + 1) 1)) × ι),
        ‖euclideanField (((η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)) *ᵥ v) x‖ ≤
          η * (L : ℝ) ^ 2 / layerScale L 1 Ω x.1 ^ 2 *
            ⨆ y : {y : (ι → ZMod (towerSize L (N + 1) 1)) × ι // ((SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist
                y.1 x.1 : ℝ) ≤ 1 * layerScale L 1 Ω x.1}, ‖euclideanField v y.1‖) ∧
      (∀ r₀ : ℝ, 0 ≤ r₀ → r₀ ≤ lam₀ →
        (C₁ * εJ + C₁Ξ * (η * (L : ℝ) ^ 2)) * (1 + (C₂ * εJ + C₂Ξ * (η * (L : ℝ) ^ 2)) *
          (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2) ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ Q : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) W +
            (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω
                  (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W c z 𝒜)) a *
              ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L 1 Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ))⁻¹ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (r₀ : ℝ), 0 ≤ r₀ → r₀ ≤ lam₀ →
      ∀ (t s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ) (A' : ℝ),
      t = s + Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
              c z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                  c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                        c z 𝒜)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                        c z 𝒜)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                        t y.1))))) -
          multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
              c z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                  c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                (T *ᵥ
                  (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                      (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                    (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                      (Subtype.val : BondOn S κ → _)
                      (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} →
                        _)) *ᵥ
                    ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                          c z 𝒜)) a)⁻¹ *ᵥ
                      (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                          c z 𝒜)) a *ᵥ
                        fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                          t y.1)))))))
          0 →
      (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L 1 Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
        ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (T *ᵥ
            (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
              (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                (Subtype.val : BondOn S κ → _)
                (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _)) *ᵥ
              ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                  (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                    c z 𝒜)) a)⁻¹ *ᵥ
                (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                  (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                    c z 𝒜)) a *ᵥ
                  fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦ t y.1)))) 0)
            (x, μ)‖ ≤
          Real.exp ((r₀ + r₀) * Fintype.card ι) * CG *
            ((C₄ * εJ + C₄Ξ * (η * (L : ℝ) ^ 2)) * (2 * A')) * layerScale L 1 Ω x ^ (p + 1) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine (exists_norm_wardCorrection_on_inv_torusHessianMatrixOn_le b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj zero_le_one p).elim fun C₁ hK ↦ hK.elim fun C₁Ξ hK ↦ hK.elim fun C₂ hK ↦
      hK.elim fun C₂Ξ hK ↦ hK.elim fun C₃ hK ↦ hK.elim fun C₄ hK ↦ hK.elim fun C₄Ξ hK ↦
        hK.elim fun CG hK ↦ hK.elim fun lam₀ hK ↦ hK.elim fun ϱ₀ hK ↦ hK.elim fun ε₂ hK ↦
          hK.elim fun ν₁ hK ↦ ?_
  have hC₁ := hK.1
  have hC₁Ξ := hK.2.1
  have hC₂ := hK.2.2.1
  have hC₂Ξ := hK.2.2.2.1
  have hC₃ := hK.2.2.2.2.1
  have hC₄ := hK.2.2.2.2.2.1
  have hC₄Ξ := hK.2.2.2.2.2.2.1
  have hCG := hK.2.2.2.2.2.2.2.1
  have hlam₀ := hK.2.2.2.2.2.2.2.2.1
  have hε₂ := hK.2.2.2.2.2.2.2.2.2.1
  have H := hK.2.2.2.2.2.2.2.2.2.2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp ((lam₀ + lam₀) * Fintype.card ι) * CG := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 1 + (C₂ + C₂Ξ) * M := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (Real.exp_pos _).le hCG
  have hK₂1 : 1 ≤ K₂ := by
    have h := mul_nonneg (add_nonneg hC₂ hC₂Ξ) hM0
    rw [hK₂]
    linarith only [h]
  have hK₂0 : 0 < K₂ := by linarith only [hK₂1]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = 1 / (4 * (C₁ + C₁Ξ + 1) * K₂) := ⟨_, rfl⟩
  have ht₀0 : 0 < t₀ := by
    rw [ht₀]
    have h1 : 0 < C₁ + C₁Ξ + 1 := by linarith only [hC₁, hC₁Ξ]
    exact div_pos one_pos (mul_pos (mul_pos four_pos h1) hK₂0)
  have ht₀1 : t₀ ≤ 1 := by
    have h4 : 1 ≤ 4 * (C₁ + C₁Ξ + 1) * K₂ :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hC₁, hC₁Ξ]) hK₂1
    rw [ht₀, div_le_one (by linarith only [h4])]
    exact h4
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU, hcurv, hJ, hcur,
      hεJt⟩ :=
    exists_curved_domain_datum_current_le b τ hb (L := L) hμν proj hproj ϱ₀
      (lt_min hε₂ (div_pos ht₀0 hLpos)) ν₁
  have hεε' : ε ≤ ε₂ := hεε.trans (min_le_left _ _)
  have hεJ' : εJ ≤ t₀ := hεJt.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _)
    hLpos.le).trans_eq (div_mul_cancel₀ t₀ hLpos.ne'))
  have he : t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2 = t₀ := div_mul_cancel₀ t₀ (pow_pos hLpos 2).ne'
  have hη : 0 < t₀ / (L : ℝ) ^ 2 := div_pos ht₀0 (pow_pos hLpos 2)
  have hθ : ∀ r₀ : ℝ, r₀ ≤ lam₀ →
      (C₁ * εJ + C₁Ξ * (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
        (1 + (C₂ * εJ + C₂Ξ * (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
          (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2 := by
    intro r₀ hr₀
    rw [he]
    have hm : Real.exp ((r₀ + r₀) * Fintype.card ι) * CG ≤ M := by
      rw [hM]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (add_le_add hr₀ hr₀) (Nat.cast_nonneg _)))
        hCG
    have hm0 : 0 ≤ Real.exp ((r₀ + r₀) * Fintype.card ι) * CG :=
      mul_nonneg (Real.exp_pos _).le hCG
    have hX : C₁ * εJ + C₁Ξ * t₀ ≤ (C₁ + C₁Ξ) * t₀ :=
      (add_le_add (mul_le_mul_of_nonneg_left hεJ' hC₁) le_rfl).trans_eq (by ring)
    have hY : C₂ * εJ + C₂Ξ * t₀ ≤ C₂ + C₂Ξ :=
      (add_le_add (mul_le_mul_of_nonneg_left (hεJ'.trans ht₀1) hC₂)
        (mul_le_mul_of_nonneg_left ht₀1 hC₂Ξ)).trans_eq (by ring)
    have h1 : 1 + (C₂ * εJ + C₂Ξ * t₀) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) ≤ K₂ := by
      rw [hK₂]
      exact add_le_add le_rfl (mul_le_mul hY hm hm0 (add_nonneg hC₂ hC₂Ξ))
    have hX0 : 0 ≤ C₁ * εJ + C₁Ξ * t₀ :=
      add_nonneg (mul_nonneg hC₁ hεJ.le) (mul_nonneg hC₁Ξ ht₀0.le)
    have hY0 : 0 ≤ 1 + (C₂ * εJ + C₂Ξ * t₀) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) :=
      add_nonneg zero_le_one (mul_nonneg (add_nonneg (mul_nonneg hC₂ hεJ.le)
        (mul_nonneg hC₂Ξ ht₀0.le)) hm0)
    refine (mul_le_mul hX h1 hY0 (mul_nonneg (add_nonneg hC₁ hC₁Ξ) ht₀0.le)).trans ?_
    rw [ht₀, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (mul_pos (mul_pos four_pos
      (by linarith only [hC₁, hC₁Ξ] : (0 : ℝ) < C₁ + C₁Ξ + 1)) hK₂0)]
    nlinarith only [hK₂0, hC₁, hC₁Ξ]
  have hℓ : ∀ (Ω' : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (x : ι → ZMod (towerSize L (N + 1) 1)), layerScale L 1 Ω' x ^ 2 ≤ (L : ℝ) ^ 2 :=
    fun Ω' x ↦ pow_le_pow_left₀ (layerScale_pos hL0 x).le
      ((pow_le_pow_right₀ hL1R (layer_le 1 Ω' x)).trans_eq (pow_one _)) 2
  have hL1 : 1 ≤ L := by omega
  have hBS : Nonempty (BondOn S κ) := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    exact ⟨⟨((y, μ₀), i), Or.inl (hΩS hy)⟩⟩
  have hΞh : (((t₀ / (L : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix
      (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
      (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal (t₀ / (L : ℝ) ^ 2))
  refine ⟨C₁, C₁Ξ, C₂, C₂Ξ, C₃, C₄, C₄Ξ, CG, lam₀, ϱ₀, t₀ / (L : ℝ) ^ 2, N, S, W, ε, εJ, hC₁,
    hC₁Ξ, hC₂, hC₂Ξ, hC₃, hC₄, hC₄Ξ, hCG, hlam₀, hη, hε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU,
    hcurv, hJ, hcur, hΞh,
    smul_ne_zero (Complex.ofReal_ne_zero.2 hη.ne') one_ne_zero,
    norm_euclideanField_smul_one_mulVec_le_iSup hL0 zero_le_one hη.le (hℓ _),
    fun r₀ _ hr₀l ↦ hθ r₀ hr₀l, fun o ho ho' F hF Q hQ T hT c₀ r₀ hr₀ hr₀l t s A' hts hs ↦ ?_⟩
  have key := H (N + 1) 1 1 _ hgeom le_rfl hνN
    (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) S hsepS o ho ho' F hF W ε hε.le hεε' hU
    εJ hεJ.le hJ _ (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2) hΞh (mul_nonneg hη.le (pow_pos hLpos 2).le)
    (norm_euclideanField_smul_one_mulVec_le_iSup hL0 zero_le_one hη.le (hℓ _)) Q hQ T hT c₀ r₀
    hr₀ hr₀l (hθ r₀ hr₀l) t s A' hts hs
  exact fun x μ ↦ (key.2 x μ).2

/-- **The joint witness of the transported Hölder bound of the solutions of `t = s + Θ_S t` with
Dirichlet conditions at the Green function of the `1`-forms of a domain `S ≠ univ`, at a
current-carrying curved background**: the hypotheses of
`exists_norm_pathHolonomy_on_inv_torusHessianMatrixOn_le` (radius `r = 1`) hold together at the
datum of `exists_curved_domain_datum_current_le` with `Ξ = η · 1`, `η > 0`, `e = η L²`, the current
small enough for `θ ≤ 1/2`, and `Q`, `G = (Δ_a↾S)⁻¹` named by their equations; the conclusion is
stated for every ordering, contour choice, rate, source with a transported Hölder bound, and
solution.

Exercises: (i) premise satisfiability, jointly, including `θ ≤ 1/2` (regime-dependent: met by the
smallness of `ε_J` and `η`); (iii) `S ≠ univ` with `Ω₁` nonempty and inside `S`, the curvature at
every plaquette of the `(μ₀, ν₀)` planes, `ε > 0`, `ε_J > 0`, the current nonzero at every link
along `μ₀`, `Ξ ≠ 0` and `e > 0` are stated in the same example. Not (ii). NOT shown: a solution
`t ≠ 0`; `G ≠ 0`; a lower bound of the differences of `t`. -/
theorem norm_pathHolonomy_on_inv_torusHessianMatrixOn_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ (C₁ C₁Ξ C₂ C₂Ξ C₃ C₄ C₄Ξ C₆ C₆Ξ CG lam₀ ϱ₀ η : ℝ) (N : ℕ)
      (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧ 0 ≤ C₂Ξ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₄Ξ ∧ 0 ≤ C₆ ∧ 0 ≤ C₆Ξ ∧
      0 ≤ CG ∧ 0 < lam₀ ∧
      0 < η ∧ 0 < ε ∧ 0 < εJ ∧
      IsMultiscaleGeometry L 1 Ω ∧
      (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      ((η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)).IsHermitian ∧
      (η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) ≠ 0 ∧
      (∀ (v : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L (N + 1) 1)) × ι),
        ‖euclideanField (((η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)) *ᵥ v) x‖ ≤
          η * (L : ℝ) ^ 2 / layerScale L 1 Ω x.1 ^ 2 *
            ⨆ y : {y : (ι → ZMod (towerSize L (N + 1) 1)) × ι // ((SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist
                y.1 x.1 : ℝ) ≤ 1 * layerScale L 1 Ω x.1}, ‖euclideanField v y.1‖) ∧
      (∀ r₀ : ℝ, 0 ≤ r₀ → r₀ ≤ lam₀ →
        (C₁ * εJ + C₁Ξ * (η * (L : ℝ) ^ 2)) * (1 + (C₂ * εJ + C₂Ξ * (η * (L : ℝ) ^ 2)) *
          (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2) ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ Q : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) W +
            (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω
                  (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W c z 𝒜)) a *
              ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L 1 Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ))⁻¹ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (r₀ : ℝ), 0 ≤ r₀ → r₀ ≤ lam₀ →
      ∀ (t s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ) (A' : ℝ),
      t = s + Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
              c z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                  c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                        c z 𝒜)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                        c z 𝒜)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                        t y.1))))) -
          multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
              c z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                  c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                (T *ᵥ
                  (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                      (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                    (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                      (Subtype.val : BondOn S κ → _)
                      (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} →
                        _)) *ᵥ
                    ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                          c z 𝒜)) a)⁻¹ *ᵥ
                      (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 F 1 Ω W
                          c z 𝒜)) a *ᵥ
                        fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                          t y.1)))))))
          0 →
      (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L 1 Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
      ∀ (A₁ β : ℝ), 0 ≤ β → β ≤ β₀ →
      (∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L 1 Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1))
              (fun l ↦ 𝒜 (W l)) y w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField s
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) y w)) -
          euclideanField s y‖ ≤
        A₁ * layerScale L 1 Ω y ^ p * ((w.length : ℝ) / layerScale L 1 Ω y) ^ β *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
      ∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L 1 Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1))
              (fun l ↦ 𝒜 (W l)) y w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField t
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) y w)) -
          euclideanField t y‖ ≤
        (A₁ + (C₆ * εJ + C₆Ξ * (η * (L : ℝ) ^ 2)) *
          ((C₃ + Real.exp ((r₀ + r₀) * Fintype.card ι) * CG *
            (C₄ * εJ + C₄Ξ * (η * (L : ℝ) ^ 2))) * (2 * A'))) *
          layerScale L 1 Ω y ^ p * ((w.length : ℝ) / layerScale L 1 Ω y) ^ β *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine (exists_norm_pathHolonomy_on_inv_torusHessianMatrixOn_le b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj zero_le_one p hβ₀).elim fun C₁ hK ↦ hK.elim fun C₁Ξ hK ↦ hK.elim fun C₂ hK ↦
      hK.elim fun C₂Ξ hK ↦ hK.elim fun C₃ hK ↦ hK.elim fun C₄ hK ↦ hK.elim fun C₄Ξ hK ↦
        hK.elim fun C₆ hK ↦ hK.elim fun C₆Ξ hK ↦ hK.elim fun CG hK ↦ hK.elim fun lam₀ hK ↦
          hK.elim fun ϱ₀ hK ↦ hK.elim fun ε₂ hK ↦ hK.elim fun ν₁ hK ↦ ?_
  have hC₁ := hK.1
  have hC₁Ξ := hK.2.1
  have hC₂ := hK.2.2.1
  have hC₂Ξ := hK.2.2.2.1
  have hC₃ := hK.2.2.2.2.1
  have hC₄ := hK.2.2.2.2.2.1
  have hC₄Ξ := hK.2.2.2.2.2.2.1
  have hC₆ := hK.2.2.2.2.2.2.2.1
  have hC₆Ξ := hK.2.2.2.2.2.2.2.2.1
  have hCG := hK.2.2.2.2.2.2.2.2.2.1
  have hlam₀ := hK.2.2.2.2.2.2.2.2.2.2.1
  have hε₂ := hK.2.2.2.2.2.2.2.2.2.2.2.1
  have H := hK.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp ((lam₀ + lam₀) * Fintype.card ι) * CG := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 1 + (C₂ + C₂Ξ) * M := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (Real.exp_pos _).le hCG
  have hK₂1 : 1 ≤ K₂ := by
    have h := mul_nonneg (add_nonneg hC₂ hC₂Ξ) hM0
    rw [hK₂]
    linarith
  have hK₂0 : 0 < K₂ := by linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = 1 / (4 * (C₁ + C₁Ξ + 1) * K₂) := ⟨_, rfl⟩
  have ht₀0 : 0 < t₀ := by
    rw [ht₀]
    have : 0 < C₁ + C₁Ξ + 1 := by linarith
    positivity
  have ht₀1 : t₀ ≤ 1 := by
    have h4 : 1 ≤ 4 * (C₁ + C₁Ξ + 1) * K₂ :=
      one_le_mul_of_one_le_of_one_le (by linarith) hK₂1
    rw [ht₀, div_le_one (by linarith)]
    exact h4
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU, hcurv, hJ, hcur,
      hεJt⟩ :=
    exists_curved_domain_datum_current_le b τ hb (L := L) hμν proj hproj ϱ₀
      (lt_min hε₂ (div_pos ht₀0 hLpos)) ν₁
  have hεε' : ε ≤ ε₂ := hεε.trans (min_le_left _ _)
  have hεJ' : εJ ≤ t₀ := hεJt.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _)
    hLpos.le).trans_eq (div_mul_cancel₀ t₀ hLpos.ne'))
  have he : t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2 = t₀ := div_mul_cancel₀ t₀ (pow_pos hLpos 2).ne'
  have hη : 0 < t₀ / (L : ℝ) ^ 2 := div_pos ht₀0 (pow_pos hLpos 2)
  have hθ : ∀ r₀ : ℝ, r₀ ≤ lam₀ →
      (C₁ * εJ + C₁Ξ * (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
        (1 + (C₂ * εJ + C₂Ξ * (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
          (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2 := by
    intro r₀ hr₀
    rw [he]
    have hm : Real.exp ((r₀ + r₀) * Fintype.card ι) * CG ≤ M := by
      rw [hM]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) hCG
    have hm0 : 0 ≤ Real.exp ((r₀ + r₀) * Fintype.card ι) * CG :=
      mul_nonneg (Real.exp_pos _).le hCG
    have hX : C₁ * εJ + C₁Ξ * t₀ ≤ (C₁ + C₁Ξ) * t₀ :=
      (add_le_add (mul_le_mul_of_nonneg_left hεJ' hC₁) le_rfl).trans_eq (by ring)
    have hY : C₂ * εJ + C₂Ξ * t₀ ≤ C₂ + C₂Ξ :=
      (add_le_add (mul_le_mul_of_nonneg_left (hεJ'.trans ht₀1) hC₂)
        (mul_le_mul_of_nonneg_left ht₀1 hC₂Ξ)).trans_eq (by ring)
    have h1 : 1 + (C₂ * εJ + C₂Ξ * t₀) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) ≤ K₂ := by
      rw [hK₂]
      exact add_le_add le_rfl (mul_le_mul hY hm hm0 (add_nonneg hC₂ hC₂Ξ))
    have hX0 : 0 ≤ C₁ * εJ + C₁Ξ * t₀ :=
      add_nonneg (mul_nonneg hC₁ hεJ.le) (mul_nonneg hC₁Ξ ht₀0.le)
    have hY0 : 0 ≤ 1 + (C₂ * εJ + C₂Ξ * t₀) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) :=
      add_nonneg zero_le_one (mul_nonneg (add_nonneg (mul_nonneg hC₂ hεJ.le)
        (mul_nonneg hC₂Ξ ht₀0.le)) hm0)
    refine (mul_le_mul hX h1 hY0 (mul_nonneg (add_nonneg hC₁ hC₁Ξ) ht₀0.le)).trans ?_
    rw [ht₀, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hK₂0, hC₁, hC₁Ξ]
  have hℓ : ∀ (Ω' : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (x : ι → ZMod (towerSize L (N + 1) 1)), layerScale L 1 Ω' x ^ 2 ≤ (L : ℝ) ^ 2 :=
    fun Ω' x ↦ pow_le_pow_left₀ (layerScale_pos hL0 x).le
      ((pow_le_pow_right₀ hL1R (layer_le 1 Ω' x)).trans_eq (pow_one _)) 2
  have hL1 : 1 ≤ L := by omega
  have hBS : Nonempty (BondOn S κ) := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    exact ⟨⟨((y, μ₀), i), Or.inl (hΩS hy)⟩⟩
  have hΞh : (((t₀ / (L : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix
      (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
      (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal (t₀ / (L : ℝ) ^ 2))
  exact ⟨C₁, C₁Ξ, C₂, C₂Ξ, C₃, C₄, C₄Ξ, C₆, C₆Ξ, CG, lam₀, ϱ₀, t₀ / (L : ℝ) ^ 2, N, S, W, ε, εJ,
    hC₁, hC₁Ξ, hC₂, hC₂Ξ, hC₃, hC₄, hC₄Ξ, hC₆, hC₆Ξ, hCG, hlam₀, hη, hε, hεJ, hgeom, hne, hΩS,
    hSne, hsepS, hU,
    hcurv, hJ, hcur, hΞh,
    smul_ne_zero (Complex.ofReal_ne_zero.2 hη.ne') one_ne_zero,
    norm_euclideanField_smul_one_mulVec_le_iSup hL0 zero_le_one hη.le (hℓ _),
    fun r₀ _ hr₀l ↦ hθ r₀ hr₀l,
    fun o ho ho' F hF Q hQ T hT c₀ r₀ hr₀ hr₀l t s A' hts hs A₁ β hβ hββ₀ hH y w hw ↦
      H (N + 1) 1 1 _ hgeom le_rfl
      hνN (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) S hsepS o ho ho'
      F hF W ε hε.le hεε' hU εJ hεJ.le hJ _ (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2) hΞh
      (mul_nonneg hη.le (pow_pos hLpos 2).le)
      (norm_euclideanField_smul_one_mulVec_le_iSup hL0 zero_le_one hη.le (hℓ _)) Q hQ T hT c₀ r₀
      hr₀ hr₀l (hθ r₀ hr₀l) t s A' hts hs A₁ β hβ hββ₀ hH y w hw⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_torusDiff_on_inv_torusHessianMatrixOn_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_torusDiff_on_inv_torusHessianMatrixOn_witness

/-- info:
'LatticeGauge.Multiscale.norm_wardCorrection_on_inv_torusHessianMatrixOn_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_wardCorrection_on_inv_torusHessianMatrixOn_witness

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_on_inv_torusHessianMatrixOn_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_on_inv_torusHessianMatrixOn_witness
