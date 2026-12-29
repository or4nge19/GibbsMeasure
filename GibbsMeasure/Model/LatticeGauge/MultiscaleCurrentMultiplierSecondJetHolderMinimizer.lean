/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurrentMultiplier
public import GibbsMeasure.Model.LatticeGauge.MultiscaleMinimizerSecondJetHolder

/-!
# Hölder bounds of the row means and of `H m` at the multiplier from the current

The gradient bounds of `T⁻¹` at the row means and of `H m` of `MultiscaleMinimizerSecondJetHolder`
at the multiplier `φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩` of `MultiscaleCurrentMultiplier`,
with the premise `B_φ ≤ B_*` discharged by the smallness of the constant of the current, each with
its hypotheses at the flat field.

* `exists_norm_pathHolonomy_grad_inv_rowMean_sub_le_of_le_of_current`;
* `exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_current`.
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

open scoped Matrix.Norms.L2Operator in
/-- **At the multiplier from the current**, the bound of
`exists_norm_pathHolonomy_grad_inv_rowMean_hessianCurlDefect_sub_le_of_le`
for the second jets at `φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩`, `J` the current, at most
`ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`; `B_φ = (C₀ + C₁ ε_J) ε_J ≤ B_*`
(`exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`). -/
theorem exists_norm_pathHolonomy_grad_inv_rowMean_sub_le_of_le_of_current
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Cf : ℝ → ℝ, ∃ lam₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₁ ∧ 0 < εs ∧ 0 < εJs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ ((T⁻¹ * ((diagonal (fun r : LevelBond (univ : Finset
                  (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
                  Qb).submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ ((T⁻¹ * ((diagonal (fun r : LevelBond (univ : Finset
              (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
              Qb).submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
            √(∑ r, ‖g r‖ ^ 2) := by
  refine (exists_norm_pathHolonomy_grad_inv_rowMean_hessianCurlDefect_sub_le_of_le
    b τ htr hb (ι := ι) (κ := κ) hL ha R).elim fun Cf h ↦
    h.elim fun X h ↦ h.elim fun Bs h ↦ h.elim fun εs h ↦ h.elim fun ϱs h ↦
    h.elim fun νs HX ↦ ?_
  refine (exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun C₀ h'' ↦ h''.elim fun C₁ h'' ↦
    h''.elim fun εs' h'' ↦ h''.elim fun εJs' h'' ↦ h''.elim fun ϱs' h'' ↦ h''.elim fun νs' HM ↦ ?_
  refine (exists_pos_forall_add_mul_mul_le HM.1 HM.2.1 HM.2.2.2.1 HX.2.1).elim
    fun e he ↦ ?_
  refine ⟨Cf, X, min εs εs', e, max ϱs ϱs', max νs νs', HX.1, lt_min HX.2.2.1 HM.2.2.1,
    he.1, HX.2.2.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D
      hD Rℓ hRℓ φm hφm ↦ ?_⟩
  have hM := HM.2.2.2.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
    ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_right _ _)) hW εJ hεJ0
    (hεJ.trans he.2.1) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm
  exact HX.2.2.2.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ
    ((le_max_left _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_left _ _)) hW Qb hQb φm
    ((C₀ + C₁ * εJ) * εJ) (mul_nonneg (add_nonneg HM.1 (mul_nonneg HM.2.1 hεJ0)) hεJ0)
    (he.2.2 εJ hεJ0 hεJ) hM.1 hM.2

open scoped Matrix.Norms.L2Operator in
/-- **The hypotheses of
`exists_norm_pathHolonomy_grad_inv_rowMean_sub_le_of_le_of_current`
hold together at the flat field**: at the constant domains, the flat field and
`ε = ε_J = 0`, at its constants.
Exercises: (i) premise satisfiability only; NOT (iii): the current vanishes, so the
multiplier and `Ξ` vanish. -/
theorem pathHolonomy_grad_inv_rowMean_sub_of_le_of_current_flat_witness
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Cf : ℝ → ℝ, ∃ lam₁ : ℝ, 0 < lam₁ ∧ (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧ ∃ ν₀ : ℕ,
    ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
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
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ ((T⁻¹ * ((diagonal (fun r : LevelBond (univ : Finset
                  (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
                  Qb).submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ ((T⁻¹ * ((diagonal (fun r : LevelBond (univ : Finset
              (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
              Qb).submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
            √(∑ r, ‖g r‖ ^ 2) := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_norm_pathHolonomy_grad_inv_rowMean_sub_le_of_le_of_current b τ htr hb
    (ι := ι) (κ := κ) hL ha R proj hproj).elim fun Cf h ↦ h.elim fun X h ↦ ?_
  refine h.elim fun εs h ↦ h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨Cf, X, H.1, H.2.2.2.1, νs, fun N K _ hN k hkK Ω hΩ W hW1 ↦ ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) -
          1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  exact H.2.2.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.2.1.le hW0 0
    le_rfl H.2.2.1.le hJ0

open scoped Matrix.Norms.L2Operator in
/-- **At the multiplier from the current**, the bound of
`exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le`
for the second jets at `φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩`, `J` the current, at most
`ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`; `B_φ = (C₀ + C₁ ε_J) ε_J ≤ B_*`
(`exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`). -/
theorem exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_current [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Cf : ℝ → ℝ, ∃ lam₂ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₂ ∧ 0 < εs ∧ 0 < εJs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = c) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
                    κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
                κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            √(∑ r, ‖g r‖ ^ 2) := by
  refine (exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le
    b τ htr hb (ι := ι) (κ := κ) hL ha R).elim fun Cf h ↦
    h.elim fun X h ↦ h.elim fun Bs h ↦ h.elim fun εs h ↦ h.elim fun ϱs h ↦
    h.elim fun νs HX ↦ ?_
  refine (exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun C₀ h'' ↦ h''.elim fun C₁ h'' ↦
    h''.elim fun εs' h'' ↦ h''.elim fun εJs' h'' ↦ h''.elim fun ϱs' h'' ↦ h''.elim fun νs' HM ↦ ?_
  refine (exists_pos_forall_add_mul_mul_le HM.1 HM.2.1 HM.2.2.2.1 HX.2.1).elim
    fun e he ↦ ?_
  refine ⟨Cf, X, min εs εs', e, max ϱs ϱs', max νs νs', HX.1, lt_min HX.2.2.1 HM.2.2.1,
    he.1, HX.2.2.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D
      hD Rℓ hRℓ φm hφm ↦ ?_⟩
  have hM := HM.2.2.2.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
    ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_right _ _)) hW εJ hεJ0
    (hεJ.trans he.2.1) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm
  exact HX.2.2.2.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ
    ((le_max_left _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_left _ _)) hW Qb hQb φm
    ((C₀ + C₁ * εJ) * εJ) (mul_nonneg (add_nonneg HM.1 (mul_nonneg HM.2.1 hεJ0)) hεJ0)
    (he.2.2 εJ hεJ0 hεJ) hM.1 hM.2

open scoped Matrix.Norms.L2Operator in
/-- **The hypotheses of
`exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_current`
hold together at the flat field**: at the constant domains, the flat field and
`ε = ε_J = 0`, at its constants.
Exercises: (i) premise satisfiability only; NOT (iii): the current vanishes, so the
multiplier and `Ξ` vanish. -/
theorem pathHolonomy_grad_constrainedMinimizer_mul_sub_of_current_flat_witness [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Cf : ℝ → ℝ, ∃ lam₂ : ℝ, 0 < lam₂ ∧ (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧ ∃ ν₀ : ℕ,
    ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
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
    ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
      φm = (fun c i ↦ (((star (
          constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
              D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
              Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = c) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
                    κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
                κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            √(∑ r, ‖g r‖ ^ 2) := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_current b τ htr hb
    (ι := ι) (κ := κ) hL ha R proj hproj).elim fun Cf h ↦ h.elim fun X h ↦ ?_
  refine h.elim fun εs h ↦ h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨Cf, X, H.1, H.2.2.2.1, νs, fun N K _ hN k hkK Ω hΩ W hW1 ↦ ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) -
          1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  exact H.2.2.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.2.1.le hW0 0
    le_rfl H.2.2.1.le hJ0

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_inv_rowMean_sub_le_of_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_inv_rowMean_sub_le_of_le_of_current

/-- info:
'LatticeGauge.Multiscale.pathHolonomy_grad_inv_rowMean_sub_of_le_of_current_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pathHolonomy_grad_inv_rowMean_sub_of_le_of_current_flat_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_current

/-- info:
'LatticeGauge.Multiscale.pathHolonomy_grad_constrainedMinimizer_mul_sub_of_current_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pathHolonomy_grad_constrainedMinimizer_mul_sub_of_current_flat_witness
