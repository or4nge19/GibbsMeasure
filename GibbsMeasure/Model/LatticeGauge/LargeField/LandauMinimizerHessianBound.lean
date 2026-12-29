/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerCurrentWitness

/-!
# `Δ_π H`, `Δ H` and `D*D H` on the print's `H`

T. Bałaban, CMP 102 (1985), 277, (137)–(140), pp. 298–299, with the readings of
`LandauMinimizerLaplacian` (first domain `Ω₀ = T_η`): the print's
`H = G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹` of (47) has
`|Δ_π H B|_{(-3)}`, `|Δ H B|_{(-3)}` and `|D*D H B|_{(-3)}` at most `K |B|`.

## Main results

* `exists_norm_gaugeComplementHessian_pullbackGauge_normalized_le_of_sup`: (137) at the print's
  normalisation, from (137) for `Δ_π H_π` at `v = m^d B`.
* `exists_norm_torusHessianMatrix_pullbackGauge_normalized_le_of_sup`: the second bound of (139),
  `|Δ H B|_{(-3)} ≤ K |B|`, from `Δ = Δ_π + Δ'_π`.
* `exists_norm_conjTranspose_mul_covariantCurlMatrix_normalized_le_of_sup`: the bound
  `|D*D H B|_{(-3)} ≤ K |B|` stated before (140), from `Δ = D*D + Δ'`, `D*D = ½ Cᴴ C`.
* `torusHessianMatrix_pullbackGauge_normalized_of_sup_current_witness`: the joint witness of the
  three at a curved background with a nonzero current.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **(137) at the print's normalisation**: `|Δ_π H B|_{(-3)} ≤ K |B|` for the print's `H` of (47).
At plaquettes within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`, `ε, ε_J ≤ ε_*`,
`‖(Δ_π (H B))(x, μ)‖ ≤ K ℓ(x)⁻³ β` for every coarse field `B` whose colour vectors have norm at
most `β`; the constants are fixed before the volume, the depth, the geometry and the background.
Proof: `H B = H_π v` with `v = m^d B`
(`constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds`) and (137) for
`Δ_π H_π` (`exists_norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_of_plaquette`). -/
theorem exists_norm_gaugeComplementHessian_pullbackGauge_normalized_le_of_sup [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        Kc * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  have key : ∀ X c Kc β : ℝ, 0 < c → c * X ≤ Kc * β → X ≤ Kc * c⁻¹ * β :=
    fun X c Kc β hc h ↦ by
      rw [mul_right_comm, ← div_eq_mul_inv]
      exact (le_div_iff₀ hc).2 ((mul_comm X c).trans_le h)
  refine (exists_norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_of_plaquette b τ
    htr hb (ι := ι) (κ := κ) hL ha proj hproj).elim fun Kc h ↦ ?_
  refine h.2.elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  refine ⟨Kc, h.1, εs, ϱs, νs, H.1, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0
    hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB x μ ↦ ?_⟩
  have hv : ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
      √(∑ i, ‖(diagonal
        (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *ᵥ
        fun r ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r)
          (c, i)‖ ^ 2) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β := by
    intro c
    have hm : 0 ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := pow_nonneg (Nat.cast_nonneg L) _
    have he : ∀ i, ‖(diagonal
        (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *ᵥ
        fun r ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r)
          (c, i)‖ ^ 2 = (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι) ^ 2 * ‖B (c, i)‖ ^ 2 :=
      fun i ↦ by
        simp only [mulVec_diagonal]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hm,
          Real.norm_of_nonneg (pow_nonneg hm _), ← mul_assoc,
          mul_pow_sub_one (Fintype.card_ne_zero (α := ι)), mul_pow]
    rw [Fintype.sum_congr _ _ he, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hm _)]
    exact mul_le_mul_of_nonneg_left (hB c) (pow_nonneg hm _)
  have h1 := H.2 N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ (diagonal
      (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *ᵥ
      fun r ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r) β hβ hv x μ
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds b hkK W hQb hQp]
  generalize constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
      D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = Hπ at h1 ⊢
  generalize diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = dg at h1 ⊢
  generalize gaugeComplementHessian L k Ω b τ htr hb W Q' a = Δπ at h1 ⊢
  rw [← mulVec_mulVec] at h1
  rw [← mulVec_mulVec]
  exact key _ _ Kc β (pow_pos (layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x) 3) h1

/-- **(139), second bound**: `|Δ H B|_{(-3)} ≤ K |B|` for the print's `H` of (47), `Δ` the Hessian
matrix. At plaquettes within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`, `ε, ε_J ≤ ε_*`,
`‖(Δ (H B))(x, μ)‖ ≤ K ℓ(x)⁻³ β` for every coarse field `B` whose colour vectors have norm at
most `β`; the constants are fixed before the volume, the depth, the geometry and the background.
Proof: `Δ = Δ_π + Δ'_π`, (137)
(`exists_norm_gaugeComplementHessian_pullbackGauge_normalized_le_of_sup`) and the first bound of
(139) (`exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup`). -/
theorem exists_norm_torusHessianMatrix_pullbackGauge_normalized_le_of_sup [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (torusHessianMatrix b τᵣ W *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        Kc * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  have key : ∀ X Y K₁ e e' c β : ℝ, 0 ≤ c * β → e ≤ e' → X ≤ K₁ * c * β → Y ≤ e * c * β →
      X + Y ≤ (K₁ + e') * c * β := fun X Y K₁ e e' c β hcβ he hX hY ↦ by
    have h3 : e * c * β ≤ e' * c * β := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right he hcβ
    calc X + Y ≤ K₁ * c * β + e' * c * β := add_le_add hX (hY.trans h3)
      _ = (K₁ + e') * c * β := by ring
  obtain ⟨K₁, hK₁, ε₁, ϱ₁, ν₁, hε₁, H₁⟩ :=
    exists_norm_gaugeComplementHessian_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨C₀, C₁, hC₀, hC₁, ε₂, εJ₂, ϱ₂, ν₂, hε₂, hεJ₂, H₂⟩ :=
    exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  have hm : 0 < min ε₁ (min ε₂ εJ₂) := lt_min hε₁ (lt_min hε₂ hεJ₂)
  refine ⟨K₁ + (C₀ + C₁ * min ε₁ (min ε₂ εJ₂)) * min ε₁ (min ε₂ εJ₂),
    add_nonneg hK₁ (mul_nonneg (add_nonneg hC₀ (mul_nonneg hC₁ hm.le)) hm.le),
    min ε₁ (min ε₂ εJ₂), max ϱ₁ ϱ₂, max ν₁ ν₂, hm, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0
      hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB x μ ↦ ?_⟩
  have h1 := H₁ N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ)
    hsep W ε hε0 (hεs.trans (min_le_left _ _)) hW εJ hεJ0 (hεJs.trans (min_le_left _ _)) hJ Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB x μ
  have h2 := H₂ N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ ((le_max_right _ _).trans hϱ)
    hsep W ε hε0 (hεs.trans ((min_le_right _ _).trans (min_le_left _ _))) hW εJ hεJ0
    (hεJs.trans ((min_le_right _ _).trans (min_le_right _ _))) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ Qp hQp B β hβ hB x μ
  have hJm : (C₀ + C₁ * εJ) * εJ ≤ (C₀ + C₁ * min ε₁ (min ε₂ εJ₂)) * min ε₁ (min ε₂ εJ₂) :=
    mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεJs hC₁)) hεJs hεJ0
      (add_nonneg hC₀ (mul_nonneg hC₁ hm.le))
  have hcβ : 0 ≤ (layerScale L k Ω x ^ 3)⁻¹ * β := mul_nonneg
    (inv_nonneg.2 (pow_nonneg (layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x).le 3)) hβ
  rw [show torusHessianMatrix b τᵣ W = gaugeComplementHessian L k Ω b τ htr hb W Q' a +
      hessianGaugeDefect L k Ω b τ htr hb W Q' a from (add_sub_cancel _ _).symm, add_mulVec,
    euclideanField_add]
  exact (norm_add_le _ _).trans (key _ _ _ _ _ _ _ hcβ hJm h1 h2)

/-- **The bound of `D*D H` stated before (140)**: `|D*D H B|_{(-3)} ≤ K |B|` for the print's `H` of
(47), `D*D = ½ Cᴴ C` with `C` the covariant curl (`Δ = D*D + Δ'`, (3.10) of CMP 99, read as in
`hessianCurlDefect`). At plaquettes within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`,
`ε, ε_J ≤ ε_*`, `‖(D*D (H B))(x, μ)‖ ≤ K ℓ(x)⁻³ β` for every coarse field `B` whose colour vectors
have norm at most `β`; the constants are fixed before the volume, the depth, the geometry and the
background. Proof: `D*D = Δ - Δ'`, the second bound of (139)
(`exists_norm_torusHessianMatrix_pullbackGauge_normalized_le_of_sup`) and the bound of `Δ' H B`
(`exists_norm_hessianCurlDefect_pullbackGauge_normalized_le_of_sup`). -/
theorem exists_norm_conjTranspose_mul_covariantCurlMatrix_normalized_le_of_sup [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        Kc * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  have key : ∀ X Y K₁ e e' c β : ℝ, 0 ≤ c * β → e ≤ e' → X ≤ K₁ * c * β → Y ≤ e * c * β →
      X + Y ≤ (K₁ + e') * c * β := fun X Y K₁ e e' c β hcβ he hX hY ↦ by
    have h3 : e * c * β ≤ e' * c * β := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right he hcβ
    calc X + Y ≤ K₁ * c * β + e' * c * β := add_le_add hX (hY.trans h3)
      _ = (K₁ + e') * c * β := by ring
  obtain ⟨K₂, hK₂, ε₂, ϱ₂, ν₂, hε₂, H₂⟩ :=
    exists_norm_torusHessianMatrix_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨C₀, C₁, hC₀, hC₁, ε₃, εJ₃, ϱ₃, ν₃, hε₃, hεJ₃, H₃⟩ :=
    exists_norm_hessianCurlDefect_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  have hm : 0 < min ε₂ (min ε₃ εJ₃) := lt_min hε₂ (lt_min hε₃ hεJ₃)
  refine ⟨K₂ + (C₀ + C₁ * min ε₂ (min ε₃ εJ₃)) * min ε₂ (min ε₃ εJ₃),
    add_nonneg hK₂ (mul_nonneg (add_nonneg hC₀ (mul_nonneg hC₁ hm.le)) hm.le),
    min ε₂ (min ε₃ εJ₃), max ϱ₂ ϱ₃, max ν₂ ν₃, hm, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0
      hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB x μ ↦ ?_⟩
  have h1 := H₂ N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ)
    hsep W ε hε0 (hεs.trans (min_le_left _ _)) hW εJ hεJ0 (hεJs.trans (min_le_left _ _)) hJ Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB x μ
  have h2 := H₃ N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ ((le_max_right _ _).trans hϱ)
    hsep W ε hε0 (hεs.trans ((min_le_right _ _).trans (min_le_left _ _))) hW εJ hεJ0
    (hεJs.trans ((min_le_right _ _).trans (min_le_right _ _))) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ Qp hQp B β hβ hB x μ
  have hJm : (C₀ + C₁ * εJ) * ε ≤ (C₀ + C₁ * min ε₂ (min ε₃ εJ₃)) * min ε₂ (min ε₃ εJ₃) :=
    mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεJs hC₁)) hεs hε0
      (add_nonneg hC₀ (mul_nonneg hC₁ hm.le))
  have hcβ : 0 ≤ (layerScale L k Ω x ^ 3)⁻¹ * β := mul_nonneg
    (inv_nonneg.2 (pow_nonneg (layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x).le 3)) hβ
  rw [show ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
      covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l))) =
      torusHessianMatrix b τᵣ W - hessianCurlDefect b τ htr hb W from (sub_sub_cancel _ _).symm,
    sub_mulVec, euclideanField_sub]
  exact (norm_sub_le _ _).trans (key _ _ _ _ _ _ _ hcβ hJm h1 h2)

end Regime

section Witness

open scoped Real Matrix.Norms.L2Operator MatrixOrder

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

open _root_.Matrix in
/-- The hypotheses of `exists_norm_gaugeComplementHessian_pullbackGauge_normalized_le_of_sup`,
`exists_norm_torusHessianMatrix_pullbackGauge_normalized_le_of_sup` and
`exists_norm_conjTranspose_mul_covariantCurlMatrix_normalized_le_of_sup` hold together at the
background of `exists_curved_plaquette_current_ne_depth_one` (`2 × 2` matrices, depth `1`), with
`ε_J > 0` and a current nonzero at every link along `μ₀`, and the three conclusions hold there for
every coarse field `B`.
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorem; (iii) the curvature, `ε > 0`, `ε_J > 0`, the nonzero current and a coarse bond
are stated in the same example. Not (ii). NOT shown: a nonzero left-hand side, or a lower bound of
either side. -/
theorem torusHessianMatrix_pullbackGauge_normalized_of_sup_current_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ K₁ K₂ K₃ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 < εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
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
      ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b 1)
        (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
      ‖euclideanField (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        K₁ * (layerScale L 1 Ω x ^ 3)⁻¹ * β ∧
      ‖euclideanField (torusHessianMatrix b τᵣ W *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        K₂ * (layerScale L 1 Ω x ^ 3)⁻¹ * β ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        K₃ * (layerScale L 1 Ω x ^ 3)⁻¹ * β := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨K₁, hK₁, ε₁, ϱ₁, ν₁, hε₁, H₁⟩ :=
    exists_norm_gaugeComplementHessian_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨K₂, hK₂, ε₂, ϱ₂, ν₂, hε₂, H₂⟩ :=
    exists_norm_torusHessianMatrix_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨K₃, hK₃, ε₃, ϱ₃, ν₃, hε₃, H₃⟩ :=
    exists_norm_conjTranspose_mul_covariantCurlMatrix_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne, hcur⟩ :=
    exists_curved_plaquette_current_ne_depth_one b τ hb (L := L) hμν (max ν₁ (max ν₂ ν₃))
      (lt_min hε₁ (lt_min hε₂ hε₃)) proj hproj
  refine ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, max ν₁ (max ν₂ ν₃), Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0,
    hW, hJ, hcur, fun Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB x μ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact H₁ (max ν₁ (max ν₂ ν₃) + 1) 1 1 Ω hgeom le_rfl ((le_max_left _ _).trans (Nat.le_succ _))
      ϱ₁ le_rfl (hsep ϱ₁) W ε hε.le (hεs'.trans (min_le_left _ _)) hW εJ hJ0.le
      (hJs'.trans (min_le_left _ _)) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB x μ
  · exact H₂ (max ν₁ (max ν₂ ν₃) + 1) 1 1 Ω hgeom le_rfl
      (((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)) ϱ₂ le_rfl (hsep ϱ₂) W ε
      hε.le (hεs'.trans ((min_le_right _ _).trans (min_le_left _ _))) hW εJ hJ0.le
      (hJs'.trans ((min_le_right _ _).trans (min_le_left _ _))) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ
      hRℓ Qp hQp B β hβ hB x μ
  · exact H₃ (max ν₁ (max ν₂ ν₃) + 1) 1 1 Ω hgeom le_rfl
      (((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)) ϱ₃ le_rfl (hsep ϱ₃) W ε
      hε.le (hεs'.trans ((min_le_right _ _).trans (min_le_right _ _))) hW εJ hJ0.le
      (hJs'.trans ((min_le_right _ _).trans (min_le_right _ _))) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ
      hRℓ Qp hQp B β hβ hB x μ

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_gaugeComplementHessian_pullbackGauge_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_gaugeComplementHessian_pullbackGauge_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusHessianMatrix_pullbackGauge_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusHessianMatrix_pullbackGauge_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.exists_norm_conjTranspose_mul_covariantCurlMatrix_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_conjTranspose_mul_covariantCurlMatrix_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.torusHessianMatrix_pullbackGauge_normalized_of_sup_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusHessianMatrix_pullbackGauge_normalized_of_sup_current_witness
