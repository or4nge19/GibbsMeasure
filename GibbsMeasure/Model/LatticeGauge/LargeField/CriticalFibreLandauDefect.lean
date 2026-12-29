/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreMinimizerCurl

/-!
# Gauge directions of the linear minimizer

T. Bałaban, CMP 102 (1985), 277, pp. 297–299. In passing from (129) to (135), retain
the derivative of the action along gauge directions. The normal equation tested on
`D V` gives the negative adjoint of this derivative on the minimizer. Here `V` is the
scalar Landau gauge of a one-form. This also records the line constraint with both
normalizations of the tower averages.

## Main results

* `exists_torusDiff_landau_constrainedMinimizer_eq_neg` identifies `D R D* H₀ B` and
  gives the line constraint on every level.
* `exists_norm_half_curl_constrainedMinimizer_le` bounds the gauge term and the curl
  separately in weight `-3`. The current term vanishes at a stationary background.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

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

/-- The two equations for the minimizer in (129). Along a gauge variation preserving
the averages the gauge term cancels the Ward defect. At a row of scale `m`, the unnormalized
line sum is `m · m^{d-1} B`. -/
theorem exists_torusDiff_landau_constrainedMinimizer_eq_neg
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      let v := fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩
      let U := fun l ↦ 𝒜 (W l)
      let D := (torusDiffMatrix U).submatrix id
        (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _)
      let R := multiscaleLandauProjection univ L k Ω U
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
      let V := multiscaleLandauGauge univ L k Ω U
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
      (D * R * Dᴴ) *ᵥ v = -((torusHessianMatrix b τᵣ W * D * V)ᴴ *ᵥ v) ∧
      ∀ r, (Qb *ᵥ v) r = (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ) *
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r) := by
  obtain ⟨ϱ₀, ε₀, ν₀, hε₀, H⟩ :=
    exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette b τ htr hb (ι := ι) hL ha
  refine ⟨ε₀, ϱ₀, ν₀, hε₀, ?_⟩
  intro N K _ k Ω hg hk hN ϱ hϱ hs W ε _ he hW Qb hQb Qp hQp B v U D R V
  have hp := H N K hN k Ω hk hg ϱ hϱ hs W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right he (sq_nonneg _))) Qb hQb
  let T := torusHessianMatrix b τᵣ W + D * R * Dᴴ +
    Qbᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb
  have ht := hp.2.2.2 T rfl
  have spec := fun w ↦ multiscaleLandauGauge_mulVec_spec hg
    (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) univ (fun _ _ ↦ mem_univ _) hp.1 hp.2.1 w
  have hQA : Qb * (D * V) = 0 := by
    refine Matrix.ext_iff_mulVec.2 fun w ↦ ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact hp.2.2.1 _ (spec w).1
  have hDV : Dᴴ * (D * V) = R * Dᴴ := by
    rw [← Matrix.mul_assoc]
    refine Matrix.ext_iff_mulVec.2 fun w ↦ ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec _ R]
    have h := (spec w).2
    rw [laplacianOn_eq_conjTranspose_mul] at h
    exact h
  have hRp := isStarProjection_multiscaleLandauProjection univ hp.2.1
  have hR : Rᴴ = R := hRp.isSelfAdjoint
  have hRR : R * R = R := hRp.isIdempotentElem.eq
  have hTA : T * (D * V) = torusHessianMatrix b τᵣ W * (D * V) + (D * R * Dᴴ)ᴴ := by
    unfold T
    rw [Matrix.add_mul, Matrix.mul_assoc _ Qb (D * V), hQA, Matrix.mul_zero, add_zero,
      Matrix.add_mul, Matrix.mul_assoc _ Dᴴ (D * V), hDV, ← Matrix.mul_assoc (D * R) R,
      Matrix.mul_assoc D R R, hRR, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_mul, hR, Matrix.mul_assoc D R Dᴴ]
  have hBH := Matrix.mul_constrainedMinimizer_inv_eq_neg
    ((Matrix.isUnit_iff_isUnit_det _).1 ht.1.isUnit) ht.1.isHermitian.eq hQA hTA
  let m := fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
    (L : ℝ) ^ (r.1.1.1.1 : ℕ)
  let g := fun r ↦ (((m r ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r)
  have heq := (submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq
    b τ htr hb Ω W (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a m).2
  have hv : v = (constrainedMinimizer T⁻¹ Qb * diagonal (fun r ↦ (m r : ℂ))) *ᵥ g := by
    funext p
    unfold v
    rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq b hk W hQb hQp]
    exact congrFun (congrArg (fun M ↦ M *ᵥ g) heq) p
  rw [hv, ← mulVec_mulVec _ (constrainedMinimizer T⁻¹ Qb)]
  constructor
  · rw [mulVec_mulVec, hBH, neg_mulVec, ← mulVec_mulVec,
      Matrix.mul_assoc (torusHessianMatrix b τᵣ W) D V]
  · intro r
    rw [Matrix.mulVec_constrainedMinimizer_mulVec ht.2, mulVec_diagonal]

/-- The curl estimate at (129) with the current of (14). Its contribution is linear in
`εJ`, with no current smallness required for the Ward identity. In the small-field range
`εJ ≤ εs` this gives a single constant fixed before the volume, geometry and data. -/
theorem exists_norm_half_curl_constrainedMinimizer_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kc KJ : ℝ, 0 ≤ Kc ∧ 0 ≤ KJ ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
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
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      let v := fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩
      let U := fun l ↦ 𝒜 (W l)
      let D := (torusDiffMatrix U).submatrix id
        (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _)
      let R := multiscaleLandauProjection univ L k Ω U
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
      let C := covariantCurlMatrix (Pi.single · 1) U
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField ((D * R * Dᴴ) *ᵥ v) (x, ν)‖ ≤
          KJ * εJ * (layerScale L k Ω x ^ 3)⁻¹ * β ∧
        ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) (x, ν)‖ ≤
          (Kc + KJ * εJ) * (layerScale L k Ω x ^ 3)⁻¹ * β ∧
        (εJ ≤ εs →
          ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) (x, ν)‖ ≤
            (Kc + KJ * εs) * (layerScale L k Ω x ^ 3)⁻¹ * β) := by
  obtain ⟨Kc, hc, εc, ϱc, νc, hεc, Hc⟩ :=
    exists_norm_half_curl_add_landau_constrainedMinimizer_le b τ htr hb (ι := ι) hL ha
  obtain ⟨Kv, hv, εv, ϱv, νv, hεv, Hv⟩ :=
    exists_norm_constrainedMinimizer_normalized_le_of_sup b τ htr hb (ι := ι) hL ha
  obtain ⟨εd, ϱd, νd, hεd, Hd⟩ :=
    exists_torusDiff_landau_constrainedMinimizer_eq_neg b τ htr hb (ι := ι) hL ha
  have hL2 : 2 ≤ L := by omega
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC0 : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨CW, lam₀, ϱW, εW, νW, hCW, hlam₀, hεW, HP⟩ :=
    hΦ.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le
      b (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC0 hL2 ha (-1)
  let εs := min (min εc εv) (min εd εW)
  have hKJ := mul_nonneg hCW hv
  refine ⟨Kc, CW * Kv, hc, hKJ, εs, max (max ϱc ϱv) (max ϱd ϱW),
    max (max νc νv) (max νd νW), lt_min (lt_min hεc hεv) (lt_min hεd hεW), ?_⟩
  intro N K _ k Ω hg hk hN ϱ hϱ hs W ε hε he hW εJ hJ0 hJ Qb hQb Qp hQp B β hβ hB v U D R C x ν
  simp only [max_le_iff] at hN hϱ
  simp only [εs, le_min_iff] at he
  have hc' := (Hc N K k Ω hg hk hN.1.1 ϱ hϱ.1.1 hs W ε hε he.1.1 hW
    Qb hQb Qp hQp B β hβ hB x ν).1
  have hv' := Hv N K k Ω hg hk hN.1.2 ϱ hϱ.1.2 hs W ε hε he.1.2 hW Qb hQb Qp hQp B β hβ hB
  have hd := (Hd N K k Ω hg hk hN.2.1 ϱ hϱ.2.1 hs W ε hε he.2.1 hW Qb hQb Qp hQp B).1
  have hP := HP N K k Ω hg hk (Nat.zero_le _) hN.2.2
    (fun j hj hjk y hy z hz ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ.2.2
      (pow_nonneg (Nat.cast_nonneg L) j)) (hs j hj hjk y hy z hz))
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε he.2.2 hW εJ hJ0 hJ 0 le_rfl hlam₀.le x v (Kv * β)
    (fun r ↦ (hv' r.1 r.2).trans_eq (by
      rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg_one, mul_right_comm])) x ν
  rw [show (-1 : ℤ) - 2 = -((3 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast,
    zero_mul, neg_zero, Real.exp_zero, mul_one] at hP
  have hD : ‖euclideanField ((D * R * Dᴴ) *ᵥ v) (x, ν)‖ ≤
      CW * Kv * εJ * (layerScale L k Ω x ^ 3)⁻¹ * β := by
    have hn (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) :
        euclideanField (-w) (x, ν) = -euclideanField w (x, ν) := rfl
    rw [hd, hn, norm_neg, conjTranspose_mul_multiscaleLandauGauge_univ_mulVec _ _ _
      (isHermitian_torusHessianMatrix b τᵣ W)]
    exact hP.trans_eq (by ring)
  rw [add_mulVec, euclideanField_add] at hc'
  have bound := (norm_sub_le _ _).trans (add_le_add hc' hD)
  rw [add_sub_cancel_right, ← add_mul, ← add_mul] at bound
  refine ⟨hD, bound, fun hJ' ↦ bound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ' hKJ))
    (inv_nonneg.2 (pow_nonneg (layerScale_pos (NeZero.pos L) x).le _))) hβ

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_torusDiff_landau_constrainedMinimizer_eq_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_torusDiff_landau_constrainedMinimizer_eq_neg

/-- info:
'LatticeGauge.Multiscale.exists_norm_half_curl_constrainedMinimizer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_half_curl_constrainedMinimizer_le
