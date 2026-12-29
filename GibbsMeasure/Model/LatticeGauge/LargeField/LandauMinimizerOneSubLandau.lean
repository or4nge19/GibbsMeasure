/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerLaplacian
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumnGradient

/-!
# `D P D*` on the print's `H`

T. Bałaban, CMP 102 (1985), 277, after (140), p. 299: `D P D*`, `P = 1 - R`, is a bounded operator
on `H B`, `H = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹` of (47), `G⁻¹ = Δ_π + D R D* + Q* a Q`. Here
`|D P D* H B|_{(-3)} ≤ (C₀ + C₁ ε_J) |B|` at `η = 1`, read through the covariant differences of
the columns of `H` (as for `H₀` in `CriticalFibreMinimizer`), with the readings of
`LandauMinimizerLaplacian`.

## Main results

* `exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le_of_sup`.
* `torusDiff_one_sub_landau_pullbackGauge_normalized_of_sup_curved_witness`: its joint witness.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section PrintObjects

open scoped ComplexOrder Real

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- `D P D*` on the print's `H` at one coarse bond `u`, `P = 1 - R`:
`‖(D P D* (H B))(x, μ)‖ ≤ (C₀ + C₁ ε_J) ℓ(x)⁻² m_u⁻¹ e^{-λ D(r(x), a_u)} ‖B‖`, from the covariant
differences of the columns of `H`
(`exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`) and
`exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad` at the weight `-1`. -/
theorem exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ lam C₀ C₁ : ℝ, 0 < lam ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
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
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, B r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField ((D * (1 - Rℓ) * Dᴴ) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * (layerScale L k Ω x ^ 2)⁻¹ * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖B r‖ ^ 2) := by
  have key : ∀ C s e C₀ C₁ εJ m S ℓ2 X : ℝ, m ≠ 0 →
      C * (s * (C₀ + C₁ * εJ) * (m ^ Fintype.card ι)⁻¹ * (m ^ (Fintype.card ι - 1) * S)) * ℓ2 *
        (e * X) = (C * s * e * C₀ + C * s * e * C₁ * εJ) * ℓ2 * m⁻¹ * X * S :=
    fun C s e C₀ C₁ εJ m S ℓ2 X hm ↦ by
      rw [← mul_pow_sub_one Fintype.card_ne_zero m, mul_inv]
      have h1 : (m ^ (Fintype.card ι - 1))⁻¹ * m ^ (Fintype.card ι - 1) = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ hm)
      linear_combination (C * s * (C₀ + C₁ * εJ) * m⁻¹ * S * ℓ2 * e * X) * h1
  refine (exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ₀ hG ↦ ?_
  refine (exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad b τ htr hb
    (ι := ι) (κ := κ) (by omega : 2 ≤ L) ha (-1)).elim fun C h ↦ h.elim fun lam₀ h ↦
      h.elim fun εs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ HP ↦ ?_
  obtain ⟨μr, hμdef⟩ : ∃ μr : ℝ, μr = min μ₀ (256 * lam₀) := ⟨_, rfl⟩
  have hμ : 0 < μr := by
    rw [hμdef]
    exact lt_min hG.1 (mul_pos (by norm_num) HP.2.1)
  have hμ₀ : μr ≤ μ₀ := by
    rw [hμdef]
    exact min_le_left _ _
  have hμ₁ : μr ≤ 256 * lam₀ := by
    rw [hμdef]
    exact min_le_right _ _
  refine (hG.2 μr hμ hμ₀).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun εs₁ h ↦
    h.elim fun εJs h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ HG ↦ ?_
  have hlam : 0 < μr / 8 / 32 := div_pos (div_pos hμ (by norm_num)) (by norm_num)
  have hlamle : μr / 8 / 32 ≤ lam₀ := by linarith only [hμ₁]
  have hE : 0 ≤ C * √(Fintype.card κ) * Real.exp (μr / 8 / 32 * Fintype.card ι) :=
    mul_nonneg (mul_nonneg HP.1 (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  refine ⟨μr / 8 / 32, _ * C₀, _ * C₁, hlam, mul_nonneg hE HG.1, mul_nonneg hE HG.2.1,
    min εs₁ εs₂, εJs, max ϱs₁ ϱs₂, max νs₁ νs₂, lt_min HG.2.2.1 HP.2.2.1, HG.2.2.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hJ0 hJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ Qp hQp u B hB x μ ↦ ?_⟩
  have h1 : ∀ (i : κ) (y : ι → ZMod (towerSize L N K)) (ν μ₁ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
        fun s : (ι → ZMod (towerSize L N K)) × κ ↦
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single (u, i) 1) ((s.1, ν), s.2))
          (y, μ₁)‖ ≤
        (C₀ + C₁ * εJ) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          (layerScale L k Ω y)⁻¹ *
          Real.exp (-(μr / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) :=
    fun i y ν μ₁ ↦ HG.2.2.2.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ
      ((le_max_left _ _).trans hϱ) hsep W ε hε0 (hε.trans (min_le_left _ _)) hW εJ hJ0 hJs hJ
      Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ (u, i) y ν μ₁
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds b hkK W hQb hQp]
  generalize constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
      D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = Hm at h1 ⊢
  generalize (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) = au at h1 ⊢
  subst hRℓ hQ' hD
  have hg : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r ≠ 0 → r.1 = u :=
    fun r hr ↦ hB r (right_ne_zero_of_mul hr)
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hnorm : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2 =
        (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1)) ^ 2 * ‖B r‖ ^ 2 := fun r ↦ by
    by_cases h0 : B r = 0
    · rw [h0, mul_zero, _root_.norm_zero]
      ring
    · rw [hB r h0, norm_mul, Complex.norm_of_nonneg (pow_nonneg hm.le _), mul_pow]
  have hsum : √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) *
      B r‖ ^ 2) = ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) * √(∑ r, ‖B r‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun r _ ↦ hnorm r, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hm.le _)]
  have hC : 0 ≤ C₀ + C₁ * εJ := add_nonneg HG.1 (mul_nonneg HG.2.1 hJ0)
  have hmd : 0 ≤ (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ :=
    inv_nonneg.2 (pow_nonneg hm.le _)
  have hA' : 0 ≤ √(Fintype.card κ) * (C₀ + C₁ * εJ) *
      (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) hmd) (Real.sqrt_nonneg _)
  have hv : ∀ (y : ι → ZMod (towerSize L N K)) (ν μ₁ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
        fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (Hm *ᵥ fun r ↦
          ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r) ((s.1, ν), s.2))
          (y, μ₁)‖ ≤
      √(Fintype.card κ) * (C₀ + C₁ * εJ) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2) *
        layerScale L k Ω y ^ (-1 : ℤ) *
        Real.exp (-(μr / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y au)) :=
    fun y ν μ₁ ↦ by
      have hM : ∀ v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
          (torusDiffMatrix (fun l ↦ 𝒜 (W l)) * Hm.submatrix
            (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((s.1, ν), s.2)) id) *ᵥ v =
          torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s : (ι → ZMod (towerSize L N K)) × κ ↦
            (Hm *ᵥ v) ((s.1, ν), s.2) := fun v ↦ (mulVec_mulVec _ _ _).symm
      have hℓy := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) y
      have hK : ∀ i : κ, ‖euclideanField ((torusDiffMatrix (fun l ↦ 𝒜 (W l)) * Hm.submatrix
            (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((s.1, ν), s.2)) id) *ᵥ
            Pi.single (u, i) 1) (y, μ₁)‖ ≤
          (C₀ + C₁ * εJ) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            (layerScale L k Ω y)⁻¹ *
            Real.exp (-(μr / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y au)) := fun i ↦ by
        rw [hM]
        exact h1 i y ν μ₁
      have hy := norm_euclideanField_mulVec_le_of_single _ (y, μ₁) u
        (mul_nonneg (mul_nonneg (mul_nonneg hC hmd) (inv_nonneg.2 hℓy.le)) (Real.exp_pos _).le)
        hK _ hg
      rw [hM] at hy
      refine hy.trans (le_of_eq ?_)
      rw [_root_.zpow_neg_one]
      ring
  have hℓx := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
  have hP := HP.2.2.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
    ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hε.trans (min_le_right _ _)) hW (μr / 8 / 32)
    hlam.le hlamle au (Hm *ᵥ fun r ↦
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r) _ hA' hv x μ
  have hℓ : layerScale L k Ω x ^ ((-1 : ℤ) - 1) = (layerScale L k Ω x ^ 2)⁻¹ := by
    rw [show ((-1 : ℤ) - 1) = -2 by norm_num, _root_.zpow_neg, zpow_two, sq]
  rw [hℓ] at hP
  have hcx := (exp_layerDist_layerCorner_le_mul hgeom (-(μr / 8 / 32)) au x).2
  rw [abs_neg, abs_of_nonneg hlam.le, neg_mul, neg_mul] at hcx
  refine hP.trans ((mul_le_mul_of_nonneg_left hcx ?_).trans (le_of_eq ?_))
  · exact mul_nonneg (mul_nonneg HP.1 hA') (inv_nonneg.2 (pow_nonneg hℓx.le 2))
  · rw [hsum]
    exact key _ _ _ _ _ _ _ _ _ _ hm.ne'

open scoped Matrix.Norms.L2Operator in
/-- `|D P D* H B|_{(-3)} ≤ K |B|` for the print's `H` (the bounded operator `D P D*` used after
(140)): at plaquettes within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`,
`‖(D P D* (H B))(x, μ)‖ ≤ (C₀ + C₁ ε_J) ℓ(x)⁻³ β` for every coarse field `B` whose colour vectors
have norm at most `β`; the constants are fixed before the volume, the depth, the geometry and the
background. -/
theorem exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le_of_sup [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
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
      ‖euclideanField ((D * (1 - Rℓ) * Dᴴ) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  obtain ⟨lam, C₀, C₁, hlam, hC₀, hC₁, εs, εJs, ϱs, νs, hεs, hεJs, H⟩ :=
    exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le b τ htr hb (ι := ι) (κ := κ)
      hL ha proj hproj
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd : (2 : ℝ) ≤ 8 * Fintype.card ι := by
    have h1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    linarith only [h1]
  have hq2 : 2 * Real.log L / lam ≤ 8 * Fintype.card ι * Real.log L / lam :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hlog) hlam.le
  have hlq : lam / 2 / 2 * (8 * Fintype.card ι * Real.log L / lam) =
      lam / lam * (2 * Fintype.card ι * Real.log L) := by ring
  rw [div_self hlam.ne', one_mul] at hlq
  have hE : 0 ≤ L * Real.exp (lam / 2 * Fintype.card ι) *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (lam / 2)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Real.exp_pos _).le)
      (mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _))
  have key : ∀ c m E a b E' S : ℝ, 0 ≤ c → 0 ≤ S → m * E ≤ a * b * E' →
      c * m * E * S ≤ c * a * b * E' * S := fun c m E a b E' S hc hS h ↦ by
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc) hS
    calc c * m * E * S = c * (m * E) * S := by ring
      _ ≤ c * (a * b * E') * S := h'
      _ = c * a * b * E' * S := by ring
  refine ⟨_ * C₀, _ * C₁, mul_nonneg hE hC₀, mul_nonneg hE hC₁, εs, εJs,
    max ϱs (2 + 8 * Fintype.card ι * Real.log L / lam), νs, hεs, hεJs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hJ0 hJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ Qp hQp B β hβ0 hβ x μ ↦ ?_⟩
  have hϱ₀ := (le_max_right _ _).trans hϱ
  have hϱ2 : 2 + 2 * Real.log L / lam ≤ ϱ := by linarith only [hϱ₀, hq2]
  have hϱ1 : 1 < ϱ := by
    linarith only [hϱ2, div_nonneg (mul_nonneg zero_le_two hlog) hlam.le]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1) :=
    hlq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hϱ₀])
      (div_nonneg (div_nonneg hlam.le zero_le_two) zero_le_two))
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
  have hc : 0 ≤ (C₀ + C₁ * εJ) * (layerScale L k Ω x ^ 2)⁻¹ :=
    mul_nonneg (add_nonneg hC₀ (mul_nonneg hC₁ hJ0)) (inv_nonneg.2 (pow_nonneg hℓ.le 2))
  have hK' : ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) →
      ‖euclideanField ((D * (1 - Rℓ) * Dᴴ) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * (layerScale L k Ω x ^ 2)⁻¹ *
          (L * Real.exp (lam / 2 * Fintype.card ι)) * (layerScale L k Ω x)⁻¹ *
          Real.exp (-(lam / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := fun u g hg ↦ by
    have hℓa : layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) = (L : ℝ) ^ (u.1.1.1 : ℕ) := by
      rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
    have hkey := inv_layerScale_mul_exp_neg_layerDist_le hgeom hsep hlam hϱ2
      (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) x
    rw [hℓa] at hkey
    exact (H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW εJ hJ0 hJs hJ
      Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp u g hg x μ).trans
      (key _ _ _ _ _ _ _ hc (Real.sqrt_nonneg _) hkey)
  have hΨ : ∀ g₁ g₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
      euclideanField ((D * (1 - Rℓ) * Dᴴ) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ (g₁ + g₂))) (x, μ) =
      euclideanField ((D * (1 - Rℓ) * Dᴴ) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g₁)) (x, μ) +
      euclideanField ((D * (1 - Rℓ) * Dᴴ) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g₂)) (x, μ) := fun g₁ g₂ ↦ by
    rw [mulVec_add, mulVec_add]
    rfl
  have h := norm_le_of_anchor_decay hgeom hϱ1 hsep (half_pos hlam) hcond
    (fun g ↦ euclideanField ((D * (1 - Rℓ) * Dᴴ) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g)) (x, μ)) hΨ (layerCorner L k Ω x)
    (mul_nonneg (mul_nonneg hc (mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (Real.exp_pos (lam / 2 * Fintype.card ι)).le)) (inv_nonneg.2 hℓ.le)) hK' B hβ0 hβ
  exact h.trans_eq (by ring)

end PrintObjects

section Witness

open scoped ComplexOrder Real Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The hypotheses of `exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le_of_sup` hold
together at the curved background of `exists_curved_plaquette_current_depth_one` (the `2 × 2`
matrices, depth `1`, every domain the torus) with the current bound, and its conclusion holds there
for every coarse field `B`.
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorem; (iii) the curvature, `ε > 0` and a coarse bond are stated in the same example,
the coarse field arbitrary. Not (ii). NOT shown: `ε_J > 0`, a nonzero left-hand side, or a lower
bound of either side. -/
theorem torusDiff_one_sub_landau_pullbackGauge_normalized_of_sup_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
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
      ‖euclideanField ((D * (1 - Rℓ) * Dᴴ) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * (layerScale L 1 Ω x ^ 3)⁻¹ * β := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C₀, C₁, hC₀, hC₁, εs, εJs, ϱs, νs, hεs, hεJs, H⟩ :=
    exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min hεs hεJs) proj
  exact ⟨C₀, C₁, hC₀, hC₁, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs'.trans (min_le_left _ _)) hW εJ hJ0 (hJs'.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.torusDiff_one_sub_landau_pullbackGauge_normalized_of_sup_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusDiff_one_sub_landau_pullbackGauge_normalized_of_sup_curved_witness
