/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerHessianBound

/-!
# `H B` and `Δ_{U₀} H B` on the print's `H`

T. Bałaban, CMP 102 (1985), 277, (46), p. 285, and (135), (140), pp. 298–299, with the readings of
`LandauMinimizerLaplacian` (first domain `Ω₀ = T_η`): the print's
`H = G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹` of (47) has
`|H B|_{(-1)} ≤ K |B|` and `|Δ_{U₀} H B|_{(-3)} ≤ K |B|`.

## Main results

* `exists_norm_pullbackGauge_normalized_le`: the value half of (46) on one coarse bond.
* `exists_norm_pullbackGauge_normalized_le_of_sup`: the value half of (46), `|H B|_{(-1)} ≤ K |B|`.
* `conjTranspose_torusDiffMatrix_mul_mulVec_apply_eq_of_landau`: (140) with (135), an identity.
* `exists_norm_covariantLaplacian_pullbackGauge_normalized_le_of_sup`: `|Δ_{U₀} H B|_{(-3)} ≤ K|B|`.
* `covariantLaplacian_pullbackGauge_normalized_of_sup_current_witness`: the joint witness of the
  two bounds at a curved background with a nonzero current.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

section Splitting

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **(140) with (135)**: if `R D* v = 0`, the covariant Laplacian of the component `ν` of `v` is
`(D*D v)_ν + (D P D* v)_ν - (𝒦 v)_ν`, `D*D = ½ Cᴴ C`, `P = 1 - R` (T. Bałaban, CMP 102 (1985),
277, pp. 298–299: `D*D v = (D*D + D R D*) v = (D*D + D D*) v - D P D* v` and (135)). -/
theorem conjTranspose_torusDiffMatrix_mul_mulVec_apply_eq_of_landau
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    {v : ((ι → ZMod n) × ι) × κ → ℂ}
    (hv : multiscaleLandauProjection univ L k Ω U Q' a *ᵥ
      (((torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ))ᴴ *ᵥ v) = 0)
    (x : ι → ZMod n) (ν : ι) :
    euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ fun r ↦ v ((r.1, ν), r.2)) x =
      euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U)) *ᵥ v) (x, ν) +
        euclideanField (((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ) *ᵥ v) (x, ν) -
        euclideanField (curvatureTerm (Pi.single · 1) U (fun μ r ↦ v ((r.1, μ), r.2)) ν) x := by
  ext i
  have h := half_curl_add_add_torusDiff_landau_mulVec_apply (L := L) (k := k) (Ω := Ω) U Q' a 0 v
    x ν i
  have hR : ((torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ) * multiscaleLandauProjection univ L k Ω U Q' a *
      ((torusDiffMatrix U).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ))ᴴ) *ᵥ v = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero]
  simp only [add_zero, zero_sub, add_mulVec, neg_mulVec, Pi.add_apply, Pi.neg_apply, hR,
    Pi.zero_apply] at h
  simp only [euclideanField, PiLp.toLp_apply, PiLp.add_apply, PiLp.sub_apply]
  linear_combination -h

end Splitting

section Regime

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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

open scoped Matrix.Norms.L2Operator in
/-- **The value half of (46) on one coarse bond** for the print's `H` of (47): for `B` living on
one coarse bond `u`, `‖(H B)(x, μ)‖ ≤ (C₀ + C₁ ε_J) m_u⁻¹ e^{-λ D(r(x), a_u)} ‖B‖`, `m = L^j`.
Proof: the columns `exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`,
`H B = H_π diag(m) (m^{d-1} B)` and the decay read at the corner of the cell of `x`. -/
theorem exists_norm_pullbackGauge_normalized_le [Nonempty ι] [Nonempty κ]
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
      ‖euclideanField ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖B r‖ ^ 2) := by
  have key : ∀ s e C₀ C₁ εJ m S E : ℝ, m ≠ 0 →
      s * ((C₀ + C₁ * εJ) * (m ^ Fintype.card ι)⁻¹ * (e * E)) *
        (m ^ (Fintype.card ι - 1) * S) = (s * e * C₀ + s * e * C₁ * εJ) * m⁻¹ * E * S :=
    fun s e C₀ C₁ εJ m S E hm ↦ by
      rw [← mul_pow_sub_one Fintype.card_ne_zero m, mul_inv]
      have h1 : (m ^ (Fintype.card ι - 1))⁻¹ * m ^ (Fintype.card ι - 1) = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ hm)
      linear_combination (s * (C₀ + C₁ * εJ) * m⁻¹ * e * E * S) * h1
  refine (exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ₀ h ↦ ?_
  refine (h.2 μ₀ h.1 le_rfl).elim fun C₀ h' ↦ h'.elim fun C₁ h' ↦ h'.elim fun εs h' ↦
    h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  have hμ : 0 < μ₀ / 8 / 32 := div_pos (div_pos h.1 (by norm_num)) (by norm_num)
  have hE : 0 ≤ √(Fintype.card κ) * Real.exp (μ₀ / 8 / 32 * Fintype.card ι) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  refine ⟨μ₀ / 8 / 32, _ * C₀, _ * C₁, hμ, mul_nonneg hE H.1, mul_nonneg hE H.2.1, εs, εJs, ϱs,
    νs, H.2.2.1, H.2.2.2.1, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hJ0 hJs hJ Qb
      hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp u B hB x μ ↦ ?_⟩
  have h1 : ∀ i : κ,
      ‖euclideanField ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single (u, i) 1) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(μ₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) :=
    fun i ↦ H.2.2.2.2 N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hJ0 hJs hJ Qb hQb Wb hWb
      Q' hQ' D hD Rℓ hRℓ (u, i) x μ
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds b hkK W hQb hQp]
  generalize constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
      D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = Hm at h1 ⊢
  generalize (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) = au at h1 ⊢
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
  have hC : 0 ≤ C₀ + C₁ * εJ := add_nonneg H.1 (mul_nonneg H.2.1 hJ0)
  have hmd : 0 ≤ (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ :=
    inv_nonneg.2 (pow_nonneg hm.le _)
  have hy := norm_euclideanField_mulVec_le_of_single Hm (x, μ) u
    (mul_nonneg (mul_nonneg hC hmd) (Real.exp_pos _).le) h1 _ hg
  rw [hsum] at hy
  have hcx := (exp_layerDist_layerCorner_le_mul hgeom (-(μ₀ / 8 / 32)) au x).2
  rw [abs_neg, abs_of_nonneg hμ.le, neg_mul, neg_mul] at hcx
  refine hy.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcx (mul_nonneg hC hmd)) (Real.sqrt_nonneg _))
    (mul_nonneg (pow_nonneg hm.le _) (Real.sqrt_nonneg _))).trans_eq ?_)
  exact key _ _ _ _ _ _ _ _ hm.ne'

/-- **The value half of (46)**, `|H B|_{(-1)} ≤ K |B|`, for the print's `H` of (47): at plaquettes
within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`, `ε ≤ ε_*`, `ε_J ≤ ε_J*`,
`‖(H B)(x, μ)‖ ≤ (C₀ + C₁ ε_J) ℓ(x)⁻¹ β` for every coarse field `B` whose colour vectors have norm
at most `β`; the constants are fixed before the volume, the depth, the geometry and the
background. Proof: `exists_norm_pullbackGauge_normalized_le` on each coarse bond, summed by
`norm_euclideanField_mulVec_le_of_inv_pow_anchor_decay` at `ϱ_* ≥ 2 + 8 d log L / λ`. -/
theorem exists_norm_pullbackGauge_normalized_le_of_sup [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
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
      ‖euclideanField ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * (layerScale L k Ω x)⁻¹ * β := by
  obtain ⟨lam, C₀, C₁, hlam, hC₀, hC₁, εs, εJs, ϱs, νs, hεs, hεJs, H⟩ :=
    exists_norm_pullbackGauge_normalized_le b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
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
  refine ⟨_ * C₀, _ * C₁, mul_nonneg hE hC₀, mul_nonneg hE hC₁, εs, εJs,
    max ϱs (2 + 8 * Fintype.card ι * Real.log L / lam), νs, hεs, hεJs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hJ0 hJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ Qp hQp B β hβ0 hβ x μ ↦ ?_⟩
  have hϱ₀ := (le_max_right _ _).trans hϱ
  have hϱ2 : 2 + 2 * Real.log L / lam ≤ ϱ := by linarith only [hϱ₀, hq2]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1) :=
    hlq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hϱ₀])
      (div_nonneg (div_nonneg hlam.le zero_le_two) zero_le_two))
  have hK := fun u g hg ↦ H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0
    hε hW εJ hJ0 hJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp u g hg x μ
  generalize constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
      D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) = Hn at hK ⊢
  have h := norm_euclideanField_mulVec_le_of_inv_pow_anchor_decay hgeom hsep hlam hϱ2 hcond
    (Hn.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) id)
    x μ (add_nonneg hC₀ (mul_nonneg hC₁ hJ0)) hK B hβ0 hβ
  exact h.trans_eq (by ring)

/-- **`𝒦` from the weight `-1` to `-3` at `Ad W`**: on a geometry separated at `ϱ ≥ 2`, at
plaquettes of `W` within `ε ℓ(p)⁻²` of `1`, if `‖v(y, μ)‖ ≤ V ℓ(y)⁻¹` everywhere then
`‖(𝒦 v)_ν(x)‖ ≤ d (L e^{log L}) (L³ e^{3 log L}) c_b ε V ℓ(x)⁻³`,
`c_b = 4 ∑_{i, j} ‖τ‖ ‖b_i‖ ‖b_j‖` (`norm_euclideanField_curvatureTerm_le_of_zpow` at `p = -1`,
`λ = 0`, and `norm_plaquetteHolonomy_adjointColour_comp_sub_one_le`). -/
theorem norm_euclideanField_curvatureTerm_adjointColour_le_of_inv {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 2 ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {ε : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω p.site ^ 2)
    {V : ℝ} (hV : 0 ≤ V) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ (y : ι → ZMod n) (μ : ι), ‖euclideanField v (y, μ)‖ ≤ V * (layerScale L k Ω y)⁻¹)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (curvatureTerm (Pi.single · 1) (fun l ↦ 𝒜 (W l))
        (fun μ r ↦ v ((r.1, μ), r.2)) ν) x‖ ≤
      Fintype.card ι * ((L : ℝ) * Real.exp (Real.log L)) *
        ((L : ℝ) ^ 3 * Real.exp (3 * Real.log L)) *
        ((4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ε) * V *
        (layerScale L k Ω x ^ 3)⁻¹ := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hgeom.one_le)
  have hθ : Real.log L / (ϱ - 1) ≤ Real.log L :=
    div_le_self hlog (by linarith only [hϱ])
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hU : ∀ pl : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) pl :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ε / layerScale L k Ω pl.site ^ 2 :=
    fun pl ↦ norm_plaquetteHolonomy_adjointColour_comp_sub_one_le b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb hW pl
  have hK0 := norm_euclideanField_curvatureTerm_le_of_zpow hgeom (by linarith only [hϱ]) hsep
    (mul_nonneg hcb hε) hU (-1) (le_refl (0 : ℝ)) hV x v
    (fun y μ ↦ (hv y μ).trans_eq (by rw [zero_mul, neg_zero, Real.exp_zero, mul_one,
      _root_.zpow_neg_one])) x ν
  have hℓ3 : layerScale L k Ω x ^ ((-1 : ℤ) - 2) = (layerScale L k Ω x ^ 3)⁻¹ := by
    rw [show ((-1 : ℤ) - 2) = -((3 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, _root_.zpow_natCast]
  rw [hℓ3, zero_mul, neg_zero, Real.exp_zero, mul_one] at hK0
  have e1 : (-1 : ℤ).natAbs = 1 := by decide
  have e3 : ((-1 : ℤ) - 2).natAbs = 3 := by decide
  have hc1 : (L : ℝ) ^ (-1 : ℤ).natAbs *
      Real.exp (((-1 : ℤ).natAbs : ℝ) * (Real.log L / (ϱ - 1)) + 0) ≤
      (L : ℝ) * Real.exp (Real.log L) := by
    rw [e1, pow_one, Nat.cast_one, one_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hθ) hL0
  have hc3 : (L : ℝ) ^ ((-1 : ℤ) - 2).natAbs *
      Real.exp ((((-1 : ℤ) - 2).natAbs : ℝ) * (Real.log L / (ϱ - 1)) + 0) ≤
      (L : ℝ) ^ 3 * Real.exp (3 * Real.log L) := by
    rw [e3, Nat.cast_ofNat, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hθ (by norm_num))) (pow_nonneg hL0 3)
  have hmK := mul_le_mul (mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg (Fintype.card ι))) hc3
    (mul_nonneg (pow_nonneg hL0 _) (Real.exp_pos _).le)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hL0 (Real.exp_pos _).le))
  have hR : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ε * V *
      (layerScale L k Ω x ^ 3)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg hcb hε) hV)
      (inv_nonneg.2 (pow_nonneg (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le 3))
  exact hK0.trans (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right hmK hR).trans_eq
    (by ring)))

/-- **`|Δ_{U₀} H B|_{(-3)} ≤ K |B|`** for the print's `H` of (47) (T. Bałaban, CMP 102 (1985), 277,
after (140), p. 299), `Δ_{U₀} = Dᴴ D` on each component, `D` the covariant differences at `Ad W`:
at plaquettes within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`, `ε, ε_J ≤ ε_*`,
`‖(Δ_{U₀} (H B)_ν)(x)‖ ≤ K ℓ(x)⁻³ β` for every coarse field `B` whose colour vectors have norm at
most `β`; the constants are fixed before the volume, the depth, the geometry and the background.
Proof: (140) with (135) (`conjTranspose_torusDiffMatrix_mul_mulVec_apply_eq_of_landau`) at
`R D* H = 0`, the bound before (140), the bound of `D P D*`, and `𝒦` on `|H B|_{(-1)}`. -/
theorem exists_norm_covariantLaplacian_pullbackGauge_normalized_le_of_sup [Nonempty ι]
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
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
          torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B) ((s.1, ν), s.2)) x‖ ≤
        Kc * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  obtain ⟨K₃, hK₃, ε₃, ϱ₃, ν₃, hε₃, H₃⟩ :=
    exists_norm_conjTranspose_mul_covariantCurlMatrix_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨C₀, C₁, hC₀, hC₁, ε₄, εJ₄, ϱ₄, ν₄, hε₄, hεJ₄, H₄⟩ :=
    exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨V₀, V₁, hV₀, hV₁, ε₅, εJ₅, ϱ₅, ν₅, hε₅, hεJ₅, H₅⟩ :=
    exists_norm_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨ϱ₆, ε₆, ν₆, hε₆, H₆⟩ :=
    exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = min (min ε₃ ε₄) (min (min εJ₄ ε₅) (min εJ₅ ε₆)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hmd]
    exact lt_min (lt_min hε₃ hε₄) (lt_min (lt_min hεJ₄ hε₅) (lt_min hεJ₅ hε₆))
  have hm3 : m ≤ ε₃ := by
    rw [hmd]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hm4 : m ≤ ε₄ := by
    rw [hmd]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hmJ4 : m ≤ εJ₄ := by
    rw [hmd]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm5 : m ≤ ε₅ := by
    rw [hmd]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmJ5 : m ≤ εJ₅ := by
    rw [hmd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm6 : m ≤ ε₆ := by
    rw [hmd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hdC : (0 : ℝ) ≤ Fintype.card ι * ((L : ℝ) * Real.exp (Real.log L)) *
      ((L : ℝ) ^ 3 * Real.exp (3 * Real.log L)) := by positivity
  refine ⟨K₃ + (C₀ + C₁ * m) + Fintype.card ι * ((L : ℝ) * Real.exp (Real.log L)) *
      ((L : ℝ) ^ 3 * Real.exp (3 * Real.log L)) *
      ((4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * m) * (V₀ + V₁ * m),
    add_nonneg (add_nonneg hK₃ (add_nonneg hC₀ (mul_nonneg hC₁ hm0.le)))
      (mul_nonneg (mul_nonneg hdC (mul_nonneg hcb hm0.le))
        (add_nonneg hV₀ (mul_nonneg hV₁ hm0.le))),
    m, max (max ϱ₃ ϱ₄) (max ϱ₅ (max ϱ₆ 2)), max (max ν₃ ν₄) (max ν₅ ν₆), hm0,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ Qp hQp B β hβ hB x ν ↦ ?_⟩
  have hϱ₃ : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ₄ : ϱ₄ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ₅ : ϱ₅ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ₆ : ϱ₆ ≤ ϱ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hϱ
  have hϱ2 : 2 ≤ ϱ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hϱ
  have hN₃ : ν₃ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN₄ : ν₄ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN₅ : ν₅ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN₆ : ν₆ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have h3 := H₃ N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 (hεs.trans hm3) hW εJ hεJ0
    (hεJs.trans hm3) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB x ν
  have h4 := H₄ N K k Ω hgeom hkK hN₄ ϱ hϱ₄ hsep W ε hε0 (hεs.trans hm4) hW εJ hεJ0
    (hεJs.trans hmJ4) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB x ν
  have h5 := fun y μ ↦ H₅ N K k Ω hgeom hkK hN₅ ϱ hϱ₅ hsep W ε hε0 (hεs.trans hm5) hW εJ hεJ0
    (hεJs.trans hmJ5) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB y μ
  have h0 := (H₆ N K hN₆ k Ω hkK hgeom ϱ hϱ₆ hsep W (fun p ↦ (hW p).trans
    (div_le_div_of_nonneg_right (hεs.trans hm6) (sq_nonneg _))) Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ).2.2
  have hv : Rℓ *ᵥ (Dᴴ *ᵥ ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) = 0 := by
    rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds b hkK W hQb hQp,
      mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, h0, Matrix.zero_mul, zero_mulVec]
  generalize ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B) = v at h3 h4 h5 hv ⊢
  subst hD hRℓ
  have hid := conjTranspose_torusDiffMatrix_mul_mulVec_apply_eq_of_landau (L := L) (k := k)
    (Ω := Ω) (fun l ↦ 𝒜 (W l)) Q' a hv x ν
  have hVm : V₀ + V₁ * εJ ≤ V₀ + V₁ * m := add_le_add le_rfl (mul_le_mul_of_nonneg_left hεJs hV₁)
  have hK := norm_euclideanField_curvatureTerm_adjointColour_le_of_inv b τ htr hb hgeom hϱ2 hsep W
    hε0 hW (mul_nonneg (add_nonneg hV₀ (mul_nonneg hV₁ hm0.le)) hβ) v (fun y μ ↦ (h5 y μ).trans
      (le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVm
        (inv_nonneg.2 (layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) y).le)) hβ) (by ring)))
    x ν
  have hc : 0 ≤ (layerScale L k Ω x ^ 3)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x).le 3)
  have hJm : (C₀ + C₁ * εJ) * (layerScale L k Ω x ^ 3)⁻¹ * β ≤
      (C₀ + C₁ * m) * (layerScale L k Ω x ^ 3)⁻¹ * β :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεJs hC₁)) hc) hβ
  have hεm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεs hcb) hdC)
    (mul_nonneg (add_nonneg hV₀ (mul_nonneg hV₁ hm0.le)) hβ)) hc
  rw [hid]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  exact le_of_le_of_eq (add_le_add (add_le_add h3 (h4.trans hJm)) (hK.trans hεm)) (by ring)

end Regime

section Witness

open scoped Real Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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
/-- The hypotheses of `exists_norm_pullbackGauge_normalized_le_of_sup` and
`exists_norm_covariantLaplacian_pullbackGauge_normalized_le_of_sup` hold together at the
background of `exists_curved_plaquette_current_ne_depth_one` (`2 × 2` matrices, depth `1`), with
`ε_J > 0` and a current nonzero at every link along `μ₀`, and both conclusions hold there for every
coarse field `B`.
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorems; (iii) the curvature, `ε > 0`, `ε_J > 0`, the nonzero current and a coarse bond
are stated in the same example. Not (ii). NOT shown: a nonzero left-hand side, or a lower bound of
either side. -/
theorem covariantLaplacian_pullbackGauge_normalized_of_sup_current_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ V₀ V₁ K₂ : ℝ, 0 ≤ V₀ ∧ 0 ≤ V₁ ∧ 0 ≤ K₂ ∧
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
      ∀ (x : (ι → ZMod (towerSize L (N + 1) 1))) (ν : ι),
      ‖euclideanField ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B) (x, ν)‖ ≤
        (V₀ + V₁ * εJ) * (layerScale L 1 Ω x)⁻¹ * β ∧
      ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
          torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦
        ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B) ((s.1, ν), s.2)) x‖ ≤
        K₂ * (layerScale L 1 Ω x ^ 3)⁻¹ * β := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨V₀, V₁, hV₀, hV₁, ε₁, εJ₁, ϱ₁, ν₁, hε₁, hεJ₁, H₁⟩ :=
    exists_norm_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨K₂, hK₂, ε₂, ϱ₂, ν₂, hε₂, H₂⟩ :=
    exists_norm_covariantLaplacian_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne, hcur⟩ :=
    exists_curved_plaquette_current_ne_depth_one b τ hb (L := L) hμν (max ν₁ ν₂)
      (lt_min hε₁ (lt_min hεJ₁ hε₂)) proj hproj
  refine ⟨V₀, V₁, K₂, hV₀, hV₁, hK₂, max ν₁ ν₂, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    hcur, fun Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp B β hβ hB x ν ↦ ⟨?_, ?_⟩⟩
  · exact H₁ (max ν₁ ν₂ + 1) 1 1 Ω hgeom le_rfl ((le_max_left _ _).trans (Nat.le_succ _)) ϱ₁
      le_rfl (hsep ϱ₁) W ε hε.le (hεs'.trans (min_le_left _ _)) hW εJ hJ0.le
      (hJs'.trans ((min_le_right _ _).trans (min_le_left _ _))) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ
      hRℓ Qp hQp B β hβ hB x ν
  · exact H₂ (max ν₁ ν₂ + 1) 1 1 Ω hgeom le_rfl ((le_max_right _ _).trans (Nat.le_succ _)) ϱ₂
      le_rfl (hsep ϱ₂) W ε hε.le (hεs'.trans ((min_le_right _ _).trans (min_le_right _ _))) hW εJ
      hJ0.le (hJs'.trans ((min_le_right _ _).trans (min_le_right _ _))) hJ Qb hQb Wb hWb Q' hQ'
      D hD Rℓ hRℓ Qp hQp B β hβ hB x ν

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pullbackGauge_normalized_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pullbackGauge_normalized_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pullbackGauge_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pullbackGauge_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.conjTranspose_torusDiffMatrix_mul_mulVec_apply_eq_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_torusDiffMatrix_mul_mulVec_apply_eq_of_landau

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_curvatureTerm_adjointColour_le_of_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_curvatureTerm_adjointColour_le_of_inv

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_pullbackGauge_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_covariantLaplacian_pullbackGauge_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.covariantLaplacian_pullbackGauge_normalized_of_sup_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.covariantLaplacian_pullbackGauge_normalized_of_sup_current_witness
