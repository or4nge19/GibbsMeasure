/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerChart
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementReal

/-!
# The coarse multiplier (87) and the pairings (88)–(89) at `H_π`

T. Bałaban, CMP 102 (1985), 277, (87)–(89): `Δ_π H_π = Qbᴴ ((Qb G Qbᴴ)⁻¹ - Wb)` and
`H_πᴴ Δ_π H_π = (Qb G Qbᴴ)⁻¹ - Wb` at the print's objects and at the lift `H` of `H_π`, and the
pairings of (88) and (89) in coarse form: with `X = (Qb G Qbᴴ)⁻¹ - Wb`,
`v(Z) ⬝ Δ_π v(H w) = (Qb v(Z)) ⬝ X_{·, g} diag(m) c(w)` and
`v(H w) ⬝ Δ_π v(H w′) = c(w) ⬝ diag(m) X_{g, g} diag(m) c(w′)`.

Readings: the averages (3.15) of CMP 99 are the carrier's tower block-sum averages; all links of
the torus stand in the place of a domain with Dirichlet conditions, the plaquette bound in the
place of (3.35).
-/

@[expose] public section

namespace LatticeGauge

section CoarseMultiplier

open Finset Multiscale
open scoped _root_.Matrix ComplexOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- (87) and the operator of (89) at `H_π = G Qbᴴ (Qb G Qbᴴ)⁻¹` (CMP 102, p. 291; `G` of CMP 99,
(3.122)–(3.126)), every premise discharged, the averages read as tower block-sum averages: for
`L ≥ 3`, `a > 0` there are `ϱ₀`, `ε₁ > 0`, `ν₀`, chosen before `N`, `K`, `k`, `Ω`, `ϱ`, `W`, such
that at every background with `‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, `Δ_π H_π = Qbᴴ ((Qb G Qbᴴ)⁻¹ - Wb)` and
`H_πᴴ Δ_π H_π = (Qb G Qbᴴ)⁻¹ - Wb`. -/
theorem exists_gaugeComplementHessian_mul_pullbackGauge_constrainedMinimizer_eq_of_plaquette
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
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
      Wb = Matrix.diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      gaugeComplementHessian L k Ω b τ htr hb W Q' a *
          Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb =
        Qbᴴ * ((Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
          Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb) ∧
      (Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb)ᴴ * gaugeComplementHessian L k Ω b τ htr hb W Q' a *
          Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb =
        (Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
          Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb := by
  obtain ⟨ϱ₁, ε₂, ν₁, hε₂, H1⟩ :=
    exists_landau_pullbackGauge_constrainedMinimizer_eq_zero_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨ϱ₂, ε₃, ν₂, hε₃, H2⟩ :=
    exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette b τ htr hb (ι := ι) (κ := κ)
      hL ha
  obtain ⟨ϱ₃, ε₄, ν₃, hε₄, H3⟩ := exists_pullbackGauge_coarse_eq_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha
  refine ⟨max ϱ₁ (max ϱ₂ ϱ₃), min ε₂ (min ε₃ ε₄), max ν₁ (max ν₂ ν₃),
    lt_min hε₂ (lt_min hε₃ hε₄),
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ ↦ ?_⟩
  have hK := (H1 N K ((le_max_left _ _).trans hN) k Ω hkK hgeom ϱ ((le_max_left _ _).trans hϱ)
    hsep W (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ).2.2
  have hP1 := (H2 N K (((le_max_left _ _).trans (le_max_right _ _)).trans hN) k Ω hkK hgeom ϱ
    (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _))) Qb hQb).2.2.2 _ rfl
  have hinj := Matrix.injective_vecMul_of_mul_eq_one (Matrix.mul_constrainedMinimizer hP1.2)
  have hPD := (H3 N K (((le_max_right _ _).trans (le_max_right _ _)).trans hN) k Ω hkK hgeom ϱ
    (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)))
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ _ rfl _ rfl).1
  have hS := hPD.isUnit_det_mul_inv_mul_conjTranspose hinj
  have hM := (Matrix.isUnit_iff_isUnit_det _).1 hPD.isUnit
  have hKg : D * Rℓ * Dᴴ * Matrix.constrainedMinimizer
      (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb = 0 := by
    simp only [Matrix.mul_assoc] at hK ⊢
    rw [hK, Matrix.mul_zero]
  have e1 := Matrix.mul_constrainedMinimizer_inv_eq_of_eq_add hM hS rfl hKg
  refine ⟨e1, ?_⟩
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    Matrix.mul_constrainedMinimizer hS, Matrix.conjTranspose_one, Matrix.one_mul]

/-- At the print's objects and every unitary background, `Δ_πᵀ = Δ_π`, and
`G⁻¹ = Δ_π + D R Dᴴ + Qbᴴ Wb Qb` and `H_π = G Qbᴴ (Qb G Qbᴴ)⁻¹` are real (CMP 99, (3.119),
(3.122), (3.126)); no smallness or invertibility is used. -/
theorem isSymm_and_map_starRingEnd_pullbackGauge_constrainedMinimizer
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (a : ℝ) (N K : ℕ) [NeZero N] (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQb : Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))))
    (Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ)
    (hWb : Wb = Matrix.diagonal (fun r : LevelBond univ L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)))
    (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
    (hQ' : Q' = cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z
      (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
    (D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ)
    (hD : D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
      (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)
    (Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
      {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ)
    (hRℓ : Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
      (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a) :
    (gaugeComplementHessian L k Ω b τ htr hb W Q' a).IsSymm ∧
    (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
        Qbᴴ * Wb * Qb).map (starRingEnd ℂ) =
      gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb ∧
    (Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
        D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).map (starRingEnd ℂ) =
      Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
        D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb := by
  subst hD hRℓ
  have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
    rw [hQ']
    exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b
      (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
      (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily k Ω W
  have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
    rw [hQb]
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  have hWbr : Wb.map (starRingEnd ℂ) = Wb := by
    rw [hWb, Matrix.diagonal_map (map_zero (starRingEnd ℂ))]
    simp only [Complex.conj_ofReal]
  have h := map_starRingEnd_pulledInverse_and_constrainedMinimizer L k Ω b τ htr hb W hQ'r a
    hQbr hWbr
  exact ⟨isSymm_gaugeComplementHessian L k Ω b τ htr hb W hQ'r a, h.1, h.2⟩

end CoarseMultiplier

section RetainedLiftCoarse

open Finset Multiscale
open scoped _root_.Matrix ComplexOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- (87) read through the lift of the retained rows: if `Δ Hπ = Qᴴ X` and
`H = retainedLift S b R H₀` with `H₀ = Hπ_{·, g} diag(m)`, then in the coordinates `v` of the
fields and `c` of the data, `Δ v(H w) = Qᴴ (X_{·, g} diag(m) c(w))`. -/
theorem mulVec_repr_toFun_retainedLift_eq_of_mul_eq {ι A κ β γ : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype κ] [DecidableEq κ]
    [Fintype γ] {L N K : ℕ} [NeZero L] [NeZero N]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (Δ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (Hπ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ) β ℂ)
    (Q : Matrix γ (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (X : Matrix γ β ℂ)
    (g : (Σ j : Fin (K + 1), R j) × κ → β) (m : (Σ j : Fin (K + 1), R j) × κ → ℂ)
    (hΔ : Δ * Hπ = Qᴴ * X) (w : (j : Fin (K + 1)) → R j → A) :
    Δ *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g *
            Matrix.diagonal m) w) ⟨r.1.1, r.1.2⟩) r.2) =
      Qᴴ *ᵥ ((X.submatrix id g * Matrix.diagonal m) *ᵥ
        fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) := by
  have hv : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
      (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g *
          Matrix.diagonal m) w) ⟨r.1.1, r.1.2⟩) r.2) =
      (Hπ.submatrix id g * Matrix.diagonal m) *ᵥ
        fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2 := by
    funext r
    rw [retainedLift_apply, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rfl
  have h1 : Δ * Hπ.submatrix id g = Qᴴ * X.submatrix id g :=
    calc Δ * Hπ.submatrix id g = (Δ * Hπ).submatrix id g := Matrix.ext fun _ _ ↦ rfl
      _ = (Qᴴ * X).submatrix id g := by rw [hΔ]
      _ = Qᴴ * X.submatrix id g := Matrix.ext fun _ _ ↦ rfl
  rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]

/-- The pairings of (88) and (89) read through the lift: if moreover `Hπᴴ Δ Hπ = X₂`, `Δ` is
symmetric and `Q`, `Hπ`, `m` are real, then `v(Z) ⬝ Δ v(H w) = v(H w) ⬝ Δ v(Z) =
(Q v(Z)) ⬝ (X_{·, g} diag(m) c(w))` and
`v(H w) ⬝ Δ v(H w′) = c(w) ⬝ (diag(m) X₂_{g, g} diag(m) c(w′))`. -/
theorem dotProduct_mulVec_repr_toFun_retainedLift_eq_of_mul_eq {ι A κ β γ : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype κ] [DecidableEq κ]
    [Fintype γ] {L N K : ℕ} [NeZero L] [NeZero N]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (Δ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (Hπ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ) β ℂ)
    (Q : Matrix γ (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (X : Matrix γ β ℂ)
    (X₂ : Matrix β β ℂ) (g : (Σ j : Fin (K + 1), R j) × κ → β)
    (m : (Σ j : Fin (K + 1), R j) × κ → ℂ) (hΔ : Δ * Hπ = Qᴴ * X)
    (hΔ₂ : Hπᴴ * Δ * Hπ = X₂) (hsymm : Δ.IsSymm) (hQ : Q.map (starRingEnd ℂ) = Q)
    (hH : Hπ.map (starRingEnd ℂ) = Hπ) (hm : ∀ q, starRingEnd ℂ (m q) = m q)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (w w' : (j : Fin (K + 1)) → R j → A) :
    (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Δ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
            (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g *
              Matrix.diagonal m) w) ⟨r.1.1, r.1.2⟩) r.2) =
      (Q *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        ((X.submatrix id g * Matrix.diagonal m) *ᵥ
          fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) ∧
    (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
            (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g *
              Matrix.diagonal m) w) ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Δ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) =
      (Q *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        ((X.submatrix id g * Matrix.diagonal m) *ᵥ
          fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) ∧
    (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
            (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g *
              Matrix.diagonal m) w) ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Δ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
            (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g *
              Matrix.diagonal m) w') ⟨r.1.1, r.1.2⟩) r.2) =
      (fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) ⬝ᵥ
        ((Matrix.diagonal m * X₂.submatrix g g * Matrix.diagonal m) *ᵥ
          fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (w' q.1.1 q.1.2) q.2) := by
  have hv : ∀ u : (j : Fin (K + 1)) → R j → A,
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
            (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g *
              Matrix.diagonal m) u) ⟨r.1.1, r.1.2⟩) r.2) =
      (Hπ.submatrix id g * Matrix.diagonal m) *ᵥ
        fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (u q.1.1 q.1.2) q.2 := by
    intro u
    funext r
    rw [retainedLift_apply, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rfl
  have h1 := mulVec_repr_toFun_retainedLift_eq_of_mul_eq S b R Δ Hπ Q X g m hΔ w
  have hi : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Δ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
            (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g *
              Matrix.diagonal m) w) ⟨r.1.1, r.1.2⟩) r.2) =
      (Q *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        ((X.submatrix id g * Matrix.diagonal m) *ᵥ
          fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) := by
    rw [h1, Matrix.dotProduct_conjTranspose_mulVec_of_map_starRingEnd hQ]
  have hdm : (Matrix.diagonal m)ᴴ = Matrix.diagonal m := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext q
    exact hm q
  have hH1 : (Hπ.submatrix id g * Matrix.diagonal m).map (starRingEnd ℂ) =
      Hπ.submatrix id g * Matrix.diagonal m := by
    rw [Matrix.map_mul, ← Matrix.submatrix_map, hH, Matrix.diagonal_map (map_zero (starRingEnd ℂ))]
    simp only [hm]
  have hsub : (Hπ.submatrix id g)ᴴ * Δ * Hπ.submatrix id g = X₂.submatrix g g := by
    rw [← hΔ₂]
    exact Matrix.ext fun _ _ ↦ rfl
  have hprod : (Hπ.submatrix id g * Matrix.diagonal m)ᴴ * Δ *
      (Hπ.submatrix id g * Matrix.diagonal m) =
      Matrix.diagonal m * X₂.submatrix g g * Matrix.diagonal m := by
    rw [Matrix.conjTranspose_mul, hdm, ← hsub]
    simp only [Matrix.mul_assoc]
  refine ⟨hi, ?_, ?_⟩
  · rw [hsymm.dotProduct_mulVec_comm]
    exact hi
  · rw [hv w, hv w', ← Matrix.dotProduct_conjTranspose_mulVec_of_map_starRingEnd hH1,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hprod]

/-- (87) at the lift `H = retainedLift S b (retainedBonds L N K Ω) H₀` of `H_π`, every premise
discharged, with the constants of
`exists_gaugeComplementHessian_mul_pullbackGauge_constrainedMinimizer_eq_of_plaquette`:
`Δ_π v(H w) = Qbᴴ (((Qb G Qbᴴ)⁻¹ - Wb)_{·, g} diag(L^{d (K - j)}) c(w))` on every scaled space. -/
theorem exists_mulVec_repr_toFun_retainedLift_pullbackGauge_eq_of_plaquette
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K Mc : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱ₀ ≤ ϱ →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L K Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = Matrix.diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A),
      gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
          (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩) r.2) =
        Qbᴴ *ᵥ ((((Qb * (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb).submatrix id
            (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
              (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
          Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) *ᵥ
          fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) := by
  obtain ⟨ϱ₁, ε₂, ν₁, hε₂, H⟩ :=
    exists_gaugeComplementHessian_mul_pullbackGauge_constrainedMinimizer_eq_of_plaquette b τ htr
      hb (ι := ι) (κ := κ) hL ha
  refine ⟨ϱ₁, ε₂, ν₁, hε₂, fun N K Mc _ hN ϱ Ω hΩ hϱ W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀
    hH₀ S w ↦ ?_⟩
  have e := (H N K hN K Ω le_rfl hΩ.isMultiscaleGeometry ϱ hϱ hΩ.separated_of_one_le W hW Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ).1
  subst hH₀
  exact mulVec_repr_toFun_retainedLift_eq_of_mul_eq S b (retainedBonds L N K Ω) _ _ Qb _ _ _ e w

/-- The pairings of (88) and (89) at the lift of `H_π` in coarse form, every premise discharged,
the constants chosen before the volume, the depth, the domains and the background: with
`X = (Qb G Qbᴴ)⁻¹ - Wb` and `m = L^{d (K - j)}`, `v(Z) ⬝ Δ_π v(H w) = v(H w) ⬝ Δ_π v(Z) =
(Qb v(Z)) ⬝ (X_{·, g} diag(m) c(w))` and
`v(H w) ⬝ Δ_π v(H w′) = c(w) ⬝ (diag(m) X_{g, g} diag(m) c(w′))`. -/
theorem exists_dotProduct_mulVec_repr_toFun_retainedLift_pullbackGauge_eq_of_plaquette
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K Mc : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱ₀ ≤ ϱ →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L K Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = Matrix.diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
        (w w' : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A),
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
        (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩) r.2)) =
        (Qb *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2)) ⬝ᵥ
        ((((Qb * (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb).submatrix id
            (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
              (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
          Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) *ᵥ
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2)) ∧
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
        (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2)) =
        (Qb *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2)) ⬝ᵥ
        ((((Qb * (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb).submatrix id
            (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
              (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
          Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) *ᵥ
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2)) ∧
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
        (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w') ⟨r.1.1, r.1.2⟩) r.2)) =
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) ⬝ᵥ
        ((Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) *
          ((Qb * (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb).submatrix
            (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
              (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
            (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
              (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
          Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) *ᵥ
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            b.ofSelfAdjoint.repr (w' q.1.1 q.1.2) q.2)) := by
  obtain ⟨ϱ₁, ε₂, ν₁, hε₂, H⟩ :=
    exists_gaugeComplementHessian_mul_pullbackGauge_constrainedMinimizer_eq_of_plaquette b τ htr
      hb (ι := ι) (κ := κ) hL ha
  refine ⟨ϱ₁, ε₂, ν₁, hε₂, fun N K Mc _ hN ϱ Ω hΩ hϱ W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀
    hH₀ S Z w w' ↦ ?_⟩
  have e := H N K hN K Ω le_rfl hΩ.isMultiscaleGeometry ϱ hϱ hΩ.separated_of_one_le W hW Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ
  have hr := isSymm_and_map_starRingEnd_pullbackGauge_constrainedMinimizer b τ htr hb a N K K Ω W
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
  have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
    rw [hQb]
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  subst hH₀
  exact dotProduct_mulVec_repr_toFun_retainedLift_eq_of_mul_eq S b (retainedBonds L N K Ω) _ _
    Qb _ _ _ _ e.1 e.2 hr.1 hQbr hr.2.2 (fun q ↦ by simp only [map_pow, map_natCast]) Z w w'

end RetainedLiftCoarse

/-- info:
'LatticeGauge.exists_gaugeComplementHessian_mul_pullbackGauge_constrainedMinimizer_eq_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_gaugeComplementHessian_mul_pullbackGauge_constrainedMinimizer_eq_of_plaquette

/-- info:
'LatticeGauge.mulVec_repr_toFun_retainedLift_eq_of_mul_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.mulVec_repr_toFun_retainedLift_eq_of_mul_eq

/-- info:
'LatticeGauge.exists_mulVec_repr_toFun_retainedLift_pullbackGauge_eq_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_mulVec_repr_toFun_retainedLift_pullbackGauge_eq_of_plaquette

/-- info:
'LatticeGauge.isSymm_and_map_starRingEnd_pullbackGauge_constrainedMinimizer'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.isSymm_and_map_starRingEnd_pullbackGauge_constrainedMinimizer

/-- info:
'LatticeGauge.dotProduct_mulVec_repr_toFun_retainedLift_eq_of_mul_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.dotProduct_mulVec_repr_toFun_retainedLift_eq_of_mul_eq

/-- info:
'LatticeGauge.exists_dotProduct_mulVec_repr_toFun_retainedLift_pullbackGauge_eq_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_dotProduct_mulVec_repr_toFun_retainedLift_pullbackGauge_eq_of_plaquette

end LatticeGauge
