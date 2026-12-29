/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementValue

/-!
# Curved joint witnesses of `N₀`, `G₀` and `𝒲ᴴ` in weighted sup norms

* `mulVec_mulVec_le_two_mul_of_sub_mul_eq_curved_witness`: the hypotheses of
  `exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq` and a two-sided `N₀` together at a
  curved background of `2 × 2` unitaries, at `p = 0`;
* `exists_norm_inv_hessianCurlDefect_mulVec_le_zpow_curved_witness`,
  `exists_norm_inv_torusHessian_add_codiff_le_curved_witness`,
  `exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette_curved_witness`: the hypotheses of
  the three theorems of `MultiscaleGaugeComplementValueGreen` together at a curved background of
  `2 × 2` unitaries.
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

/-- **A curved joint witness of `exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq`** at
`p = 0`: at the complex `2 × 2` matrices, depth `K = k = 1` and the curved background of
`exists_curved_plaquette_current_depth_one`, the hypotheses hold together, a two-sided `N₀` exists
and the conclusion holds.

Exercises: (i) premise satisfiability, jointly, at one curved background, with the existence of
`N₀` (a premise whose satisfiability depends on the regime) compiled at the same instance; (iii)
non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example. Not (ii).
NOT shown: `ε_J > 0`, `Θ₀ ≠ 0` at this background, or a source with `R x ≠ 0`. -/
theorem mulVec_mulVec_le_two_mul_of_sub_mul_eq_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ : ℝ, 0 < μ ∧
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
      ∀ P : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      P = D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      (∃ N₀ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ ∧
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ) ∧
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1))
        (x : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} → ℂ) (A' : ℝ),
        (∀ y, ‖euclideanField (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
            (Rℓ *ᵥ x) ⟨w, mem_univ _⟩) y‖ ≤ A' * layerScale L 1 Ω y ^ (0 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
        ∀ z, ‖euclideanField (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
            (N₀ *ᵥ (Rℓ *ᵥ x)) ⟨w, mem_univ _⟩) z‖ ≤ 2 * A' * layerScale L 1 Ω z ^ (0 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γΦ, εΦ, ϱΦ, hγΦ, hεΦ, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hCΦ : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
      (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  refine (exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq b τ htr hb (by omega) ha hΦ hγΦ
    hεΦ hCΦ proj hproj 0 (by decide) (2 * (Fintype.card ι + 1) * L) hR hKQ).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun q₀ h' ↦
    h'.elim fun νs H ↦ ?_
  obtain ⟨ϱ', ε', q', ν', hε', hq', H₀⟩ :=
    exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette b τ htr hb (by omega) ha hΦ hγΦ
      hεΦ hCΦ (2 * (Fintype.card ι + 1) * L)
  have hm : 0 < min q' q₀ := lt_min hq' H.2.1
  obtain ⟨α₁, ϱ₂, ν₂, hα₁, HQ'⟩ := HQ (min q' q₀) hm
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν (max νs (ν' + ν₂))
      (lt_min H.1 (lt_min hε' hα₁)) proj
  refine ⟨μ, h.1, max νs (ν' + ν₂), Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    fun Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT ↦ ?_⟩
  have hN : ν' + ν₂ ≤ max νs (ν' + ν₂) + 1 := (le_max_right _ _).trans (Nat.le_succ _)
  have hrows := HQ' (max νs (ν' + ν₂) + 1) 1 1 Ω hgeom le_rfl ((Nat.le_add_left _ _).trans hN)
    (max ϱs (max ϱ' ϱ₂)) ((le_max_right _ _).trans (le_max_right _ _)) (hsep _) univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
      (hεs.trans ((min_le_right _ _).trans (min_le_right _ _))) (sq_nonneg _))) Qb hQb
  refine ⟨?_, ?_⟩
  · exact (H₀ (max νs (ν' + ν₂) + 1) 1 ((Nat.le_add_right _ _).trans hN) 1 Ω le_rfl hgeom
      (max ϱs (max ϱ' ϱ₂)) ((le_max_left _ _).trans (le_max_right _ _)) (hsep _) univ.toList
          (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
      contourFamily isContourChoice_contourFamily W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
        (hεs.trans ((min_le_right _ _).trans (min_le_left _ _))) (sq_nonneg _))) (min q' q₀) KQ
      ((abs_of_pos hm).le.trans (min_le_left _ _)) Qb hrows Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT).1
  · exact H.2.2 (max νs (ν' + ν₂) + 1) 1 1 Ω hgeom le_rfl
      ((le_max_left νs (ν' + ν₂)).trans (Nat.le_succ _))
      (max ϱs (max ϱ' ϱ₂)) (le_max_left _ _) (hsep _) univ.toList (nodup_toList _)
          (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
      isContourChoice_contourFamily W ε hε.le (hεs.trans (min_le_left _ _)) hW εJ hJ0
      (hJs.trans (min_le_left _ _)) hJ (min q' q₀) ((abs_of_pos hm).le.trans (min_le_right _ _)) Qb
      hrows Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT

/-- **A curved joint witness of `exists_norm_inv_hessianCurlDefect_mulVec_le_zpow`**: at the complex
`2 × 2` matrices, depth `K = k = 1` and the curved background of
`towerLevelLineSum_rows_of_plaquette_witness`, the hypotheses hold together and the conclusion
holds for every `|p| ≤ 3`.

Exercises: (i) premise satisfiability, jointly, at one curved background (the theorem's numeric
regime is compiled in its proof); (iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond
are stated in the same example. Not (ii). NOT shown: a nonzero source. -/
theorem exists_norm_inv_hessianCurlDefect_mulVec_le_zpow_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ μ C : ℝ, 0 < μ ∧ 0 ≤ C ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
        Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) :
                ℝ) : ℂ))) →
      ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L (N + 1) 1))
        (f : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → ℂ) (B r₁ : ℝ),
        μ / 8 / 32 ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L (N + 1) 1)) (ν₂ : ι),
          ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
            B * layerScale L 1 Ω z ^ p *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω z) c))) →
        ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν₁ : ι),
        ‖euclideanField (fun b' ↦ ((multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)
            ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
          C * (L : ℝ) ^ p.natAbs * B * layerScale L 1 Ω x ^ (p + 2) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x) c)) ∧
        ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ ((multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)
            ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          C * (L : ℝ) ^ p.natAbs * B * layerScale L 1 Ω x ^ (p + 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x) c)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γΦ, εΦ, ϱΦ, hγΦ, hεΦ, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hCΦ : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
      (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  refine (exists_norm_inv_hessianCurlDefect_mulVec_le_zpow b τ htr hb (by omega) ha hΦ hγΦ hεΦ hCΦ
    (2 * (Fintype.card ι + 1) * L) hR hKQ).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun C h' ↦ h'.elim fun εs h' ↦ h'.elim fun ϱs h' ↦
    h'.elim fun q₀ h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ H.2.2.1
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := Unit) (L := L) hμν (νs + ν₁)
      (lt_min H.2.1 hα₁) one_pos
  exact ⟨μ, C, h.1, H.1, νs + ν₁, Ω, W, min εs α₁, hcurv, hne, hgeom, lt_min H.2.1 hα₁, hW,
    fun Qb hQb ↦ H.2.2.2 (νs + ν₁ + 1) 1 1 Ω hgeom le_rfl (by omega) (max ϱs ϱ₂) (le_max_left _ _)
      (hsep _) univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
          isContourChoice_contourFamily W
      (min εs α₁) (lt_min H.2.1 hα₁).le (min_le_left _ _) hW q₀ (abs_of_pos H.2.2.1).le Qb
      (HQ' (νs + ν₁ + 1) 1 1 Ω hgeom le_rfl (by omega) (max ϱs ϱ₂) (le_max_right _ _) (hsep _)
        univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
        (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb
        hQb)⟩

/-- **A curved joint witness of `exists_norm_inv_torusHessian_add_codiff_le`**: at the complex
`2 × 2` matrices, depth `K = k = 1` and the curved background of
`towerLevelLineSum_rows_of_plaquette_witness`, the hypotheses hold together and the conclusion
holds.

Exercises: (i) premise satisfiability, jointly, at one curved background (the theorem's numeric
regime is compiled in its proof); (iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond
are stated in the same example. Not (ii). NOT shown: a nonzero source `J`. -/
theorem exists_norm_inv_torusHessian_add_codiff_le_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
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
      ∀ T : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
        T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
        ∀ (c : ι → ZMod (towerSize L (N + 1) 1)), layerCorner L 1 Ω c = c →
        ∀ J : ι × (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) → ℂ,
        (∀ q, J q ≠ 0 → layerCorner L 1 Ω q.2.1.1 = c) →
        ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
        ∀ (ν' : ι) (x : ι → ZMod (towerSize L (N + 1) 1)),
          ‖euclideanField (fun s ↦ (T⁻¹ *ᵥ
            ((of fun (r : ι × (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ))
                (q' : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ↦
              if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
                Matrix _ _ ℂ)ᴴ *ᵥ J)) ((s.1, ν'), s.2)) x‖ ≤
          C * H * layerScale L 1 Ω x *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x) c)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γΦ, εΦ, ϱΦ, hγΦ, hεΦ, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hCΦ : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
      (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨C, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, HV⟩ :=
    exists_norm_inv_torusHessian_add_codiff_le b τ htr hb (by omega) ha hΦ hγΦ hεΦ hCΦ
      (2 * (Fintype.card ι + 1) * L) hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := Unit) (L := L) hμν (νs + ν₁)
      (lt_min hεs hα₁) one_pos
  exact ⟨C, δ₀, hδ₀, νs + ν₁, Ω, W, min εs α₁, hcurv, hne, hgeom, lt_min hεs hα₁, hW,
    fun Qb hQb ↦ HV (νs + ν₁ + 1) 1 1 Ω hgeom le_rfl (by omega) (max ϱs ϱ₂) (le_max_left _ _)
      (hsep _) univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
      isContourChoice_contourFamily W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) q₀
      (abs_of_pos hq₀).le Qb
      (HQ' (νs + ν₁ + 1) 1 1 Ω hgeom le_rfl (by omega) (max ϱs ϱ₂) (le_max_right _ _) (hsep _)
        univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
        (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb
        hQb)⟩

/-- **A curved joint witness of `exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette`**: at
the complex `2 × 2` matrices, depth `K = k = 1`, the curved background of
`exists_curved_plaquette_current_depth_one` and every integer `q`, the hypotheses hold together
and the conclusion holds.

Exercises: (i) premise satisfiability, jointly, at one curved background (the theorem's numeric
regime is compiled in its proof); (iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond
are stated in the same example. Not (ii). NOT shown: `ε_J > 0` or a nonzero source. -/
theorem exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) :
    ∃ C lam : ℝ, 0 ≤ C ∧ 0 < lam ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1))
        (s : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ) (A' : ℝ),
      (∀ l : (ι → ZMod (towerSize L (N + 1) 1)) × ι, ‖euclideanField s l‖ ≤
        A' * layerScale L 1 Ω l.1 ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω l.1 c₀))) →
      ∀ z : ι → ZMod (towerSize L (N + 1) 1),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          (multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ
            fun y ↦ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ s)) y.1)
            ⟨w, mem_univ _⟩) z‖ ≤
        C * εJ * A' * layerScale L 1 Ω z ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj p).elim fun C h ↦ h.elim fun lam₀ h ↦ h.elim fun εs h ↦
      h.elim fun ϱs h ↦ h.elim fun νs HW ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, -, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs HW.2.2.1 proj
  exact ⟨C, lam₀, HW.1, HW.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    HW.2.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ _) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ
      hJ0 hJ lam₀ HW.2.1.le le_rfl⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mulVec_mulVec_le_two_mul_of_sub_mul_eq_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mulVec_mulVec_le_two_mul_of_sub_mul_eq_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_inv_hessianCurlDefect_mulVec_le_zpow_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_inv_hessianCurlDefect_mulVec_le_zpow_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_inv_torusHessian_add_codiff_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_inv_torusHessian_add_codiff_le_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette_curved_witness
