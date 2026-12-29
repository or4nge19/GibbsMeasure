/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CoarsePairing
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledCoarseReadout
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerChartCovariant

/-!
# The bound (137) of `Δ_π H_π` at the print's objects

T. Bałaban, CMP 102 (1985), 277, (137), p. 298, the operator of the first line of (88), p. 291:
`|Δ_π H B|_{(-3)} ≤ K |B|` for `H = H_π = G Qbᴴ (Qb G Qbᴴ)⁻¹` at the print's objects, with the
constants chosen before the volume, at every background of the class of rows.

* `exists_norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_of_plaquette`: for every
  coarse field `v` with `‖v_c‖ ≤ m_c^d β`, `ℓ(x)³ ‖(Δ_π H_π v)(x, ν)‖ ≤ K β`;
* `norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_curved_witness`: its hypotheses
  hold jointly at a curved background.
* `exists_norm_gaugeComplementHessian_mulVec_repr_toFun_retainedLift_le_of_plaquette`: the same
  at the lift `H` of `H_π`, `ℓ(x)³ ‖(Δ_π v(H w))(x, ν)‖ ≤ K ‖w‖` for every datum `w`.
* `exists_norm_gaugeComplementHessian_mulVec_linearizingMap_le_sq_of_plaquette`: at
  `w = D(A′)` with (55), the first term of (88): `ℓ(x)³ ‖(Δ_π v(H D(A′)))(x, ν)‖ ≤ K ‖A′‖²`.
-/

@[expose] public section

/-- **The euclidean norm of the coordinates is bounded by the norm**: for a finite basis of a
finite-dimensional normed space over a complete field, `√(∑ i, ‖b.repr x i‖²) ≤ C ‖x‖`. -/
theorem Module.Basis.exists_sqrt_sum_norm_sq_repr_le {𝕜 M ι : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    [FiniteDimensional 𝕜 M] [Fintype ι] (b : Module.Basis ι 𝕜 M) :
    ∃ C, 0 ≤ C ∧ ∀ x : M, √(∑ i, ‖b.repr x i‖ ^ 2) ≤ C * ‖x‖ := by
  refine ⟨√(∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ ^ 2), Real.sqrt_nonneg _,
    fun x ↦ ?_⟩
  have h : ∀ i, ‖b.repr x i‖ ≤ ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖x‖ := fun i ↦ by
    have h' := (LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm x
    rwa [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] at h'
  calc √(∑ i, ‖b.repr x i‖ ^ 2)
      ≤ √((∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ ^ 2) * ‖x‖ ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = √(∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖ ^ 2) * ‖x‖ := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

open scoped Matrix in
/-- **A column submatrix along an injective map acts through the extension by zero**:
`(M.submatrix id e * diagonal d) *ᵥ u = M *ᵥ Function.extend e (d * u) 0` for injective `e`. -/
theorem Matrix.submatrix_mul_diagonal_mulVec_eq_mulVec_extend {m n o R : Type*} [Fintype n]
    [Fintype o] [DecidableEq n] [CommSemiring R] (M : Matrix m o R) {e : n → o}
    (he : Function.Injective e) (d u : n → R) :
    (M.submatrix id e * Matrix.diagonal d) *ᵥ u =
      M *ᵥ Function.extend e (fun q ↦ d q * u q) 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq]
  refine Fintype.sum_of_injective e he _ _ (fun c hc ↦ ?_) (fun q ↦ ?_)
  · have h0 : Function.extend e (fun q ↦ d q * u q) 0 c = 0 :=
      Function.extend_apply' _ _ _ (by
        rintro ⟨q, hq⟩
        exact hc (Set.mem_range.2 ⟨q, hq⟩))
    rw [h0, mul_zero]
  · rw [he.extend_apply, mul_assoc]

/-- info:
'Module.Basis.exists_sqrt_sum_norm_sq_repr_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Module.Basis.exists_sqrt_sum_norm_sq_repr_le

/-- info:
'Matrix.submatrix_mul_diagonal_mulVec_eq_mulVec_extend'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.submatrix_mul_diagonal_mulVec_eq_mulVec_extend

namespace LatticeGauge

open Finset Multiscale
open scoped _root_.Matrix ComplexOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- **(137) at the print's objects**: with the constants chosen before the volume, at every
background with plaquettes within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`, `ε, ε_J ≤ ε_*`,
every coarse field `v` with `‖v_c‖ ≤ m_c^d β` has `ℓ(x)³ ‖(Δ_π H_π v)(x, ν)‖ ≤ K β` (with
`v = m^d B` the bound `|Δ_π H B|_{(-3)} ≤ K |B|`). Proof: (87) at `H_π`
(`exists_gaugeComplementHessian_mul_pullbackGauge_constrainedMinimizer_eq_of_plaquette`) and the
coarse read-out (`exists_norm_conjTranspose_pullbackGauge_coarse_mulVec_le_of_plaquette`). -/
theorem exists_norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_of_plaquette
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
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
      ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        √(∑ i, ‖v (c, i)‖ ^ 2) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        layerScale L k Ω x ^ 3 * ‖euclideanField ((gaugeComplementHessian L k Ω b τ htr hb W Q' a *
          Matrix.constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb) *ᵥ v) (x, ν)‖ ≤ Kc * β := by
  refine (exists_norm_conjTranspose_pullbackGauge_coarse_mulVec_le_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun Kc h ↦ ?_
  refine h.2.elim fun ε₁ h' ↦ h'.elim fun ϱ₁ h' ↦ h'.elim fun ν₁ H₁ ↦ ?_
  obtain ⟨ϱ₀, ε₀, ν₀, hε₀, H₀⟩ :=
    exists_gaugeComplementHessian_mul_pullbackGauge_constrainedMinimizer_eq_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha
  refine ⟨Kc, h.1, min ε₁ ε₀, max ϱ₁ ϱ₀, max ν₁ ν₀, lt_min H₁.1 hε₀,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ v β hβ hv x ν ↦ ?_⟩
  have he := (H₀ N K ((le_max_right _ _).trans hN) k Ω hkK hgeom ϱ ((le_max_right _ _).trans hϱ)
    hsep W (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεs.trans (min_le_right _ _))
      (sq_nonneg _))) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ).1
  rw [he, ← Matrix.mulVec_mulVec]
  exact H₁.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep W
    ε hε0 (hεs.trans (min_le_left _ _)) hW εJ hεJ0 (hεJs.trans (min_le_left _ _)) hJ Qb hQb Wb hWb
    Q' hQ' D hD Rℓ hRℓ v β hβ hv x ν

/-- **(137) at the lift of `H_π`**: with the constants chosen before the volume, on every domain
sequence at every background with plaquettes within `ε ℓ(p)⁻²` of `1` and current at most
`ε_J ℓ⁻³`, `ε, ε_J ≤ ε_*`, the lift `H` of `H_π` has `ℓ(x)³ ‖(Δ_π v(H w))(x, ν)‖ ≤ K ‖w‖` for every
datum `w` on the retained rows (at `w = D(A′)`, the first term of CMP 102 (88)). Proof: (87) at
the lift and the coarse read-out at the extension by zero of `diag(L^{d (K - j)}) c(w)`. -/
theorem exists_norm_gaugeComplementHessian_mulVec_repr_toFun_retainedLift_le_of_plaquette
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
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
        (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
        (x : ι → ZMod (towerSize L N K)) (ν : ι),
        layerScale L K Ω x ^ 3 * ‖euclideanField (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
          (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩)
              r.2)) (x, ν)‖ ≤ Kc * ‖w‖ := by
  refine (exists_norm_conjTranspose_pullbackGauge_coarse_mulVec_le_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun Kc h ↦ ?_
  refine h.2.elim fun ε₁ h' ↦ h'.elim fun ϱ₁ h' ↦ h'.elim fun ν₁ H₁ ↦ ?_
  obtain ⟨ϱ₀, ε₀, ν₀, hε₀, H₀'⟩ :=
    exists_mulVec_repr_toFun_retainedLift_pullbackGauge_eq_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨Cb, hCb, hrepr⟩ := Module.Basis.exists_sqrt_sum_norm_sq_repr_le b.ofSelfAdjoint
  refine ⟨Kc * Cb, mul_nonneg h.1 hCb, min ε₁ ε₀, max ϱ₁ ϱ₀, max ν₁ ν₀, lt_min H₁.1 hε₀,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S w x ν ↦ ?_⟩
  have he := H₀' N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεs.trans (min_le_right _ _))
      (sq_nonneg _))) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S w
  have hinj : Function.Injective fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
      (retainedLevelBond hΩ q.1.1 q.1.2, q.2) := by
    intro q q' hq
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    exact Prod.ext (retainedLevelBond_injective hΩ h1) h2
  rw [he, Matrix.submatrix_mul_diagonal_mulVec_eq_mulVec_extend _ hinj]
  refine (H₁.2 N K K Ω hΩ.isMultiscaleGeometry le_rfl ((le_max_left _ _).trans hN) ϱ
    ((le_max_left _ _).trans hϱ) hΩ.separated_of_one_le W ε hε0 (hεs.trans (min_le_left _ _))
    hW εJ hεJ0 (hεJs.trans (min_le_left _ _)) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ _
    (Cb * ‖w‖) (mul_nonneg hCb (norm_nonneg _)) (fun c ↦ ?_) x ν).trans_eq
      (mul_assoc _ _ _).symm
  by_cases hc : ∃ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      retainedLevelBond hΩ s.1 s.2 = c
  · obtain ⟨s, rfl⟩ := hc
    have hx : ∀ i, Function.extend
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) * b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2)
        0 (retainedLevelBond hΩ s.1 s.2, i) =
          (L : ℂ) ^ (Fintype.card ι * (K - (s.1 : ℕ))) * b.ofSelfAdjoint.repr (w s.1 s.2) i :=
      fun i ↦ hinj.extend_apply _ _ (s, i)
    have hlev : ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ) = K - (s.1 : ℕ) := rfl
    have hm : ‖(L : ℂ) ^ (Fintype.card ι * (K - (s.1 : ℕ)))‖ =
        ((L : ℝ) ^ ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ)) ^ Fintype.card ι := by
      rw [hlev, norm_pow, Complex.norm_natCast, pow_mul']
    have h1 := congrArg Real.sqrt (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hx i))
    refine h1.trans_le ?_
    simp only [norm_mul, mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), hm]
    exact mul_le_mul_of_nonneg_left ((hrepr _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (w s.1) s.2).trans (norm_le_pi_norm w s.1)) hCb)) (by positivity)
  · have hx : ∀ i, Function.extend
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) * b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2)
        0 (c, i) = 0 := fun i ↦
      Function.extend_apply' _ _ _ (by
        rintro ⟨q, hq⟩
        exact hc ⟨q.1, congrArg Prod.fst hq⟩)
    have h1 := congrArg Real.sqrt (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hx i))
    refine h1.trans_le ?_
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hCb (norm_nonneg _))

/-- **The first term of CMP 102 (88) at the chart of the lift, in the norm (43)**: with the
constants chosen before the volume, on every domain sequence at every background with plaquettes
within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`, on the covariant jet space `S` of (43), the
lift `H` of `H_π` and the linearising map `D` of the chart have
`ℓ(x)³ ‖(Δ_π v(H D(A′)))(x, ν)‖ ≤ K ‖A′‖²` for `‖A′‖ < r`: the operator `Q* (S⁻¹ - a) s⁻¹ D(A′)`
of (88) is `O(1) ε₃² (L^j η)⁻³`. Proof: (137) at the lift at `w = D(A′)` and (55) of the chart
(`Multiscale.exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette`). -/
theorem exists_norm_gaugeComplementHessian_mulVec_linearizingMap_le_sq_of_plaquette
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
    ∃ K₈ r₃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₈ ∧ 0 < r₃ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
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
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₃, ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          layerScale L K Ω x ^ 3 * ‖euclideanField
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))
                  ⟨r.1.1, r.1.2⟩) r.2)) (x, ν)‖ ≤ K₈ * ‖A'‖ ^ 2 := by
  obtain ⟨Kc, hKc, ε₁, ϱ₁, ν₁, hε₁, H₁⟩ :=
    exists_norm_gaugeComplementHessian_mulVec_repr_toFun_retainedLift_le_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨μ, B₀, B₁, η₀, η₁, C₂, C, r₃, εs, εJs, ϱs, νs, -, -, -, -, -, hC₂, -, hr₃, hεs, hεJs,
    H₂⟩ := Multiscale.exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr
      hb (ι := ι) (κ := κ) hL ha proj hproj
  refine ⟨Kc * (4 * C₂), r₃, min ε₁ εs, min ε₁ εJs, max ϱ₁ ϱs, max ν₁ νs,
    mul_nonneg hKc (mul_nonneg (by norm_num) hC₂), hr₃, lt_min hε₁ hεs, lt_min hε₁ hεJs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs' hW εJ hεJ0 hεJs' hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS A' hA' x ν ↦ ?_⟩
  have hspec := H₂ N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W ε
    hε0 (hεs'.trans (min_le_right _ _)) hW εJ hεJ0 (hεJs'.trans (min_le_right _ _)) hJ Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  have h55 := (hspec.2.2.2.2.2.1 A' hA').2.1
  obtain ⟨S₀, -⟩ : ∃ S₀ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A, True :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, 0⟩, trivial⟩
  have he : ∀ w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
      ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) =
        ScaledSup.toFun (retainedLift S₀ b (retainedBonds L N K Ω) H₀ w) := fun w ↦
    funext fun l ↦ (retainedLift_apply S b _ H₀ w l).trans (retainedLift_apply S₀ b _ H₀ w l).symm
  rw [he]
  refine (H₁ N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W ε
    hε0 (hεs'.trans (min_le_left _ _)) hW εJ hεJ0 (hεJs'.trans (min_le_left _ _)) hJ Qb hQb Wb
    hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S₀ _ x ν).trans ?_
  exact (mul_le_mul_of_nonneg_left h55 hKc).trans_eq (by ring)

open scoped _root_.Matrix.Norms.L2Operator MatrixOrder in
/-- **The hypotheses of
`exists_norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_of_plaquette` hold together
at a curved background, and its conclusion holds there**: the `2 × 2` matrices, depth `K = k = 1`,
the background of `exists_curved_plaquette_current_depth_one` at the theorem's `ε_*`.

Exercises: (i) premise satisfiability, jointly, at one curved background; (iii) the curvature,
`ε > 0` and a coarse bond in the same example. Not (ii). NOT shown: `ε_J > 0`, `v ≠ 0`. -/
theorem norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_curved_witness
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
        ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, Complex.reCLM.comp
      (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
          (⁅x, y⁆ * proj z) = Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
              (⁅x, y⁆ * z)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧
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
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = Matrix.diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) ×
          κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω,
        √(∑ i, ‖v (c, i)‖ ^ 2) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
        layerScale L 1 Ω x ^ 3 * ‖euclideanField ((gaugeComplementHessian L 1 Ω b τ htr hb W Q' a *
          Matrix.constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb) *ᵥ v) (x, ν)‖ ≤ Kc * β := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_of_plaquette b τ
    htr hb (ι := ι) (κ := κ) hL ha proj hproj).elim fun Kc h ↦ ?_
  refine h.2.elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.1 proj
  exact ⟨Kc, h.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ hJ0
      hJs hJ⟩

/-- info:
'LatticeGauge.exists_norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_of_plaquette

/-- info:
'LatticeGauge.norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_curved_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_gaugeComplementHessian_mul_constrainedMinimizer_mulVec_le_curved_witness

/-- info:
'LatticeGauge.exists_norm_gaugeComplementHessian_mulVec_repr_toFun_retainedLift_le_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_gaugeComplementHessian_mulVec_repr_toFun_retainedLift_le_of_plaquette

/-- info:
'LatticeGauge.exists_norm_gaugeComplementHessian_mulVec_linearizingMap_le_sq_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_gaugeComplementHessian_mulVec_linearizingMap_le_sq_of_plaquette

end LatticeGauge
