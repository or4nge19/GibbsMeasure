/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerLaplacian

/-!
# `Δ'_π` on the print's `H`

T. Bałaban, CMP 102 (1985), 277, (138)–(139), p. 299, with the readings of
`LandauMinimizerLaplacian`. Since `R D* H = 0`, `Δ'_π H = (𝒦' 𝖵)ᴴ H` with `𝖵 = G' R D*` and
`𝒦' = T D`, `T` the Hessian matrix (the matrix form of (138) on all links of the torus; the
print's entrywise reading through the current `J` is not stated here), and
`(𝒦' 𝖵)ᴴ = D R G' (T D)ᴴ` carries the factor `ε_J`: `|Δ'_π H B|_{(-3)} ≤ (C₀ + C₁ ε_J) ε_J |B|`,
the first bound of (139), stronger than the printed `O(1)|B|` by that factor. Its second bound,
for `Δ H B`, needs (137).

## Main results

* `exists_hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_eq`: (138).
* `conjTranspose_mul_multiscaleLandauGauge_univ_mulVec`: `(T D 𝖵)ᴴ = D R G' (T D)ᴴ`.
* `exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup`: the first bound of (139).
* `hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_curved_witness`,
  `hessianGaugeDefect_pullbackGauge_normalized_of_sup_curved_witness`: joint witnesses.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Gauge

omit [LinearOrder ι] in
/-- `(T D 𝖵)ᴴ = D R G' (T D)ᴴ` on the whole torus for a Hermitian `T`, `𝖵 = G' R D*` the Landau
gauge function, with `G'` read on all the sites. -/
theorem conjTranspose_mul_multiscaleLandauGauge_univ_mulVec [DecidableEq ι] {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    {T : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} (hT : T.IsHermitian)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    (T * (torusDiffMatrix U).submatrix id Subtype.val *
        multiscaleLandauGauge univ L k Ω U Q a)ᴴ *ᵥ w =
      torusDiffMatrix U *ᵥ fun p ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ
        fun y ↦ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ ((T * torusDiffMatrix U)ᴴ *ᵥ w)) y.1)
          ⟨p, mem_univ _⟩ := by
  have hR : (multiscaleLandauProjection univ L k Ω U Q a)ᴴ =
      multiscaleLandauProjection univ L k Ω U Q a :=
    (isStarProjection_multiscaleLandauProjection' univ U Q a).isSelfAdjoint
  have hG : ((multiscaleOperatorOn univ L k Ω U Q a)⁻¹)ᴴ =
      (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ :=
    (isHermitian_multiscaleOperatorOn (U := U) (Q := Q) (a := a) univ).inv.eq
  simp only [multiscaleLandauGauge, conjTranspose_mul, conjTranspose_conjTranspose, hR, hG, hT.eq,
    ← mulVec_mulVec]
  have hD : ((torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ *ᵥ
        (T *ᵥ w) = fun y ↦ ((torusDiffMatrix U)ᴴ *ᵥ (T *ᵥ w)) y.1 := by
    rw [conjTranspose_submatrix]
    rfl
  rw [hD, inv_multiscaleOperatorOn_univ_mulVec U Q a ((torusDiffMatrix U)ᴴ *ᵥ (T *ᵥ w))]
  let e : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ≃
      (ι → ZMod n) × κ := Equiv.subtypeUnivEquiv (fun x ↦ mem_univ x.1)
  change ((torusDiffMatrix U).submatrix id e) *ᵥ _ = _
  rw [submatrix_mulVec_equiv]
  rfl

end Gauge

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

/-- The matrix form of (138): `Δ'_π H = (𝒦' 𝖵)ᴴ H` for the print's `H = H_π`, `𝖵 = G' R D*`,
`𝒦' = T D` (`T` the Hessian matrix), in the regime of
`exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette`, where `R D* H = 0` gives
`(1 - D 𝖵) H = H` in `Δ'_π = T - (1 - D 𝖵)ᴴ T (1 - D 𝖵)`. -/
theorem exists_hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_eq
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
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
      hessianGaugeDefect L k Ω b τ htr hb W Q' a *
          Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb =
        (torusHessianMatrix b τᵣ W * D *
            multiscaleLandauGauge univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)ᴴ *
          Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ :=
    exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  refine ⟨ϱ₀, ε₁, ν₀, hε₁, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ ↦ ?_⟩
  have h0 := (H N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ).2.2
  generalize Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
      D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = Hπ at h0 ⊢
  have hV : multiscaleLandauGauge univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a * Hπ = 0 := by
    rw [multiscaleLandauGauge, ← hRℓ, ← hD, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Rℓ, h0, Matrix.mul_zero]
  have hH : (torusHessianMatrix b τᵣ W)ᴴ = torusHessianMatrix b τᵣ W :=
    isHermitian_torusHessianMatrix b τᵣ W
  unfold hessianGaugeDefect gaugeComplementHessian
  rw [← hD, Matrix.mul_assoc (torusHessianMatrix b τᵣ W) D]
  generalize multiscaleLandauGauge univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a = V at hV ⊢
  generalize torusHessianMatrix b τᵣ W = T at hH ⊢
  have hS : (1 - D * V) * Hπ = Hπ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_zero, sub_zero]
  generalize D * V = M at hS ⊢
  have key : T - (1 - M)ᴴ * T = (T * M)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hH]
    noncomm_ring
  rw [Matrix.sub_mul, Matrix.mul_assoc ((1 - M)ᴴ * T), hS, ← Matrix.sub_mul, key]

open scoped Matrix.Norms.L2Operator in
/-- `Δ'_π` on the print's `H` at one coarse bond `u`:
`‖(Δ'_π (H B))(x, μ)‖ ≤ (C₀ + C₁ ε_J) ε_J ℓ(x)⁻² m_u⁻¹ e^{-λ D(r(x), a_u)} ‖B‖`, from (138), the
columns `exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le` and
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le` at the
weight `0` and the contour frame. -/
theorem exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le [Nonempty ι] [Nonempty κ]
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
      ‖euclideanField (hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * εJ * (layerScale L k Ω x ^ 2)⁻¹ * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖B r‖ ^ 2) := by
  have key : ∀ CW s e C₀ C₁ εJ m S ℓ2 X : ℝ, m ≠ 0 →
      CW * εJ * (s * (C₀ + C₁ * εJ) * (m ^ Fintype.card ι)⁻¹ * (m ^ (Fintype.card ι - 1) * S)) *
        ℓ2 * (e * X) = (CW * s * e * C₀ + CW * s * e * C₁ * εJ) * εJ * ℓ2 * m⁻¹ * X * S :=
    fun CW s e C₀ C₁ εJ m S ℓ2 X hm ↦ by
      rw [← mul_pow_sub_one Fintype.card_ne_zero m, mul_inv]
      have h1 : (m ^ (Fintype.card ι - 1))⁻¹ * m ^ (Fintype.card ι - 1) = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ hm)
      linear_combination (CW * εJ * s * (C₀ + C₁ * εJ) * m⁻¹ * S * ℓ2 * e * X) * h1
  refine (exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ₀ hG ↦ ?_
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
      b (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC0 hL2 ha 0
  obtain ⟨ϱ₃, ε₃, ν₃, hε₃, H3⟩ :=
    exists_hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_eq b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨μr, hμdef⟩ : ∃ μr : ℝ, μr = min μ₀ (256 * lam₀) := ⟨_, rfl⟩
  have hμ : 0 < μr := by
    rw [hμdef]
    exact lt_min hG.1 (mul_pos (by norm_num) hlam₀)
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
  have hE : 0 ≤ CW * √(Fintype.card κ) * Real.exp (μr / 8 / 32 * Fintype.card ι) :=
    mul_nonneg (mul_nonneg hCW (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  refine ⟨μr / 8 / 32, _ * C₀, _ * C₁, hlam, mul_nonneg hE HG.1, mul_nonneg hE HG.2.1,
    min εs₁ (min εW ε₃), εJs, max ϱs₁ (max ϱW ϱ₃), max νs₁ (max νW ν₃),
    lt_min HG.2.2.1 (lt_min hεW hε₃), HG.2.2.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hJ0 hJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ Qp hQp u B hB x μ ↦ ?_⟩
  have hε₁ : ε ≤ εs₁ := hε.trans (min_le_left _ _)
  have hεW' : ε ≤ εW := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ ε₃ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱ₁ : ϱs₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱW : ϱW ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ₃ : ϱ₃ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hN₁ : νs₁ ≤ N := (le_max_left _ _).trans hN
  have hNW : νW ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN₃ : ν₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have h1 : ∀ (i : κ) (y : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single (u, i) 1) (y, ν)‖ ≤
        (C₀ + C₁ * εJ) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(μr / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) :=
    fun i y ν ↦ HG.2.2.2.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hJ0 hJs hJ
      Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ (u, i) y ν
  have h138 := H3 N K hN₃ k Ω hkK hgeom ϱ hϱ₃ hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε₃' (sq_nonneg _)))
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds b hkK W hQb hQp]
  generalize constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
      D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = Hπ at h1 h138 ⊢
  generalize diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = dg at h1 ⊢
  have hΔ : ∀ v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
      hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ ((Hπ * dg) *ᵥ v) =
        (torusHessianMatrix b τᵣ W * D *
          multiscaleLandauGauge univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)ᴴ *ᵥ ((Hπ * dg) *ᵥ v) :=
    fun v ↦ by
      rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, h138]
      exact congrArg (· *ᵥ v) (Matrix.mul_assoc _ _ _)
  rw [hΔ]
  generalize (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) = au at h1 ⊢
  subst hRℓ hQ' hD
  rw [conjTranspose_mul_multiscaleLandauGauge_univ_mulVec _ _ _
    (isHermitian_torusHessianMatrix b τᵣ W)]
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
  have hv : ∀ l : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField ((Hπ * dg) *ᵥ fun r ↦
          ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r) l‖ ≤
      √(Fintype.card κ) * (C₀ + C₁ * εJ) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2) *
        layerScale L k Ω l.1 ^ (0 : ℤ) *
        Real.exp (-(μr / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 au)) :=
    fun l ↦ by
      have hy := norm_euclideanField_mulVec_le_of_single (Hπ * dg) l u
        (mul_nonneg (mul_nonneg hC hmd) (Real.exp_pos _).le) (fun i ↦ h1 i l.1 l.2) _ hg
      refine hy.trans (le_of_eq ?_)
      rw [zpow_zero]
      ring
  have hℓx := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
  have hP := HP N K k Ω hgeom hkK (Nat.zero_le _) hNW
    (fun j hj hjk y hy z hz ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱW
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk y hy z hz))
    univ.toList (nodup_toList _) (fun ν ↦ mem_toList.2 (mem_univ ν)) contourFamily
    isContourChoice_contourFamily W ε hε0 hεW' hW εJ hJ0 hJ (μr / 8 / 32) hlam.le hlamle au _ _
    hv x μ
  have hℓ : layerScale L k Ω x ^ ((0 : ℤ) - 2) = (layerScale L k Ω x ^ 2)⁻¹ := by
    rw [show ((0 : ℤ) - 2) = -2 by norm_num, _root_.zpow_neg, zpow_two, sq]
  rw [hℓ] at hP
  have hcx := (exp_layerDist_layerCorner_le_mul hgeom (-(μr / 8 / 32)) au x).2
  rw [abs_neg, abs_of_nonneg hlam.le, neg_mul, neg_mul] at hcx
  refine hP.trans ((mul_le_mul_of_nonneg_left hcx ?_).trans (le_of_eq ?_))
  · exact mul_nonneg (mul_nonneg (mul_nonneg hCW hJ0) hA') (inv_nonneg.2 (pow_nonneg hℓx.le 2))
  · rw [hsum]
    exact key _ _ _ _ _ _ _ _ _ _ hm.ne'

open scoped Matrix.Norms.L2Operator in
/-- `|Δ'_π H B|_{(-3)} ≤ (C₀ + C₁ ε_J) ε_J |B|` for the print's `H`: the first bound of (139) with
the extra factor `ε_J`, stronger than the printed `O(1)|B|` (CMP 102, p. 299); the factor is proved,
not assumed. At plaquettes within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`,
`‖(Δ'_π (H B))(x, μ)‖ ≤ (C₀ + C₁ ε_J) ε_J ℓ(x)⁻³ β` for every coarse field `B` whose colour vectors
have norm at most `β`; the constants are fixed before the volume, the depth, the geometry and the
background. -/
theorem exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup [Nonempty ι] [Nonempty κ]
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
      ‖euclideanField (hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * εJ * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  obtain ⟨lam, C₀, C₁, hlam, hC₀, hC₁, εs, εJs, ϱs, νs, hεs, hεJs, H⟩ :=
    exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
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
  have hc : 0 ≤ (C₀ + C₁ * εJ) * εJ * (layerScale L k Ω x ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (add_nonneg hC₀ (mul_nonneg hC₁ hJ0)) hJ0)
      (inv_nonneg.2 (pow_nonneg hℓ.le 2))
  have hK' : ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) →
      ‖euclideanField (hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * εJ * (layerScale L k Ω x ^ 2)⁻¹ *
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
      euclideanField (hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ (g₁ + g₂))) (x, μ) =
      euclideanField (hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g₁)) (x, μ) +
      euclideanField (hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g₂)) (x, μ) := fun g₁ g₂ ↦ by
    rw [mulVec_add, mulVec_add]
    rfl
  have h := norm_le_of_anchor_decay hgeom hϱ1 hsep (half_pos hlam) hcond
    (fun g ↦ euclideanField (hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g)) (x, μ)) hΨ (layerCorner L k Ω x)
    (mul_nonneg (mul_nonneg hc (mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (Real.exp_pos (lam / 2 * Fintype.card ι)).le)) (inv_nonneg.2 hℓ.le)) hK' B hβ0 hβ
  exact h.trans_eq (by ring)

end Regime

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

/-- The hypotheses of `exists_hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_eq` hold
together at the curved background of `exists_curved_plaquette_current_depth_one` (`2 × 2`
matrices, depth `1`), and `Δ'_π H = (𝒦' 𝖵)ᴴ H` holds there.
Exercises: (i) premise satisfiability, jointly; the numeric regime is compiled in the theorem;
(iii) the curvature, `ε > 0` and a bond of the levels are stated in the same example. Not (ii).
NOT shown: `Δ'_π H ≠ 0`. -/
theorem hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_curved_witness
    [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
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
      hessianGaugeDefect L 1 Ω b τ htr hb W Q' a *
          Matrix.constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb =
        (torusHessianMatrix b τᵣ W * D *
            multiscaleLandauGauge univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)ᴴ *
          Matrix.constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ :=
    exists_hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_eq b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, ε, -, hgeom, hsep, hε, hεs, -, -, hW, -, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν ν₀ hε₁
      (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
  exact ⟨ν₀, Ω, W, ε, hcurv, hne, hgeom, hε, hW, fun Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ ↦
    H (ν₀ + 1) 1 (Nat.le_succ _) 1 Ω le_rfl hgeom ϱ₀ le_rfl (hsep ϱ₀) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hεs (sq_nonneg _))) Qb hQb Wb hWb Q' hQ'
      D hD Rℓ hRℓ⟩

/-- The hypotheses of `exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup` hold
together at the curved background of `exists_curved_plaquette_current_depth_one` (`2 × 2`
matrices, depth `1`, every domain the torus) with the current bound, and its conclusion holds there
for every coarse field `B`.
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorem; (iii) the curvature, `ε > 0` and a coarse bond are stated in the same example,
the coarse field arbitrary. Not (ii). NOT shown: `ε_J > 0`, a nonzero left-hand side, or a lower
bound of either side. -/
theorem hessianGaugeDefect_pullbackGauge_normalized_of_sup_curved_witness [Nonempty κ]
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
      ‖euclideanField (hessianGaugeDefect L 1 Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * εJ * (layerScale L 1 Ω x ^ 3)⁻¹ * β := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C₀, C₁, hC₀, hC₁, εs, εJs, ϱs, νs, hεs, hεJs, H⟩ :=
    exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι) (κ := κ)
      hL ha proj hproj
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min hεs hεJs) proj
  exact ⟨C₀, C₁, hC₀, hC₁, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs'.trans (min_le_left _ _)) hW εJ hJ0 (hJs'.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_eq

/-- info:
'LatticeGauge.Multiscale.hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hessianGaugeDefect_mul_pullbackGauge_constrainedMinimizer_curved_witness

/-- info:
'LatticeGauge.Multiscale.conjTranspose_mul_multiscaleLandauGauge_univ_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_mul_multiscaleLandauGauge_univ_mulVec

/-- info:
'LatticeGauge.Multiscale.exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.hessianGaugeDefect_pullbackGauge_normalized_of_sup_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hessianGaugeDefect_pullbackGauge_normalized_of_sup_curved_witness
