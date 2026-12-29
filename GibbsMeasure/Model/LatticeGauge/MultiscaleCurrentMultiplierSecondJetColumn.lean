/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetColumn
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurrentMultiplier

/-!
# The columns of `H₁` at the print's multiplier

T. Bałaban, CMP 99 (1985), 389. The value entry of the columns of `H₁ = G₁ Q* (Q G₁ Q*)⁻¹`
((3.129)) at the print's multiplier `φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩` of `Δ^{(2)}`
((3.136), p. 422): `exists_norm_pullbackGauge_constrainedMinimizer_sub_single_le_of_current`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.138), pp. 417–423.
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
/-- **The columns of `H₁` on the whole torus at CMP 109's average (0.4), at the print's
multiplier**: the bound of
`exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le` at
`φ_{(c,i)} = Re ⟨H_π (m_c^d e_{(c,i)}), J⟩`, `J` the current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`;
`B_φ = (D₀ + D₁ ε_J) ε_J ≤ B_*`
(`exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le`,
`exists_pos_forall_add_mul_mul_le`), and `C₂ B_φ ≤ C₂ (D₀ + D₁ ε_J*) ε_J`. -/
theorem exists_norm_pullbackGauge_constrainedMinimizer_sub_single_le_of_current [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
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
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField ((constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
            (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) (x, ν)‖ ≤
          (C₀ + C₁ * εJ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x
              (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  refine (exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le b τ htr hb
    (ι := ι) hL ha proj hproj).elim fun μ₀ h ↦ ⟨μ₀, h.1, fun μ hμ hμ₀ ↦ ?_⟩
  refine (h.2 μ hμ hμ₀).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun Bs h ↦
    h.elim fun εs h ↦ h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine (exists_norm_re_star_pullbackGauge_constrainedMinimizer_mulVec_current_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun D₀ h ↦ h.elim fun D₁ h ↦ h.elim fun εs' h ↦
    h.elim fun εJs' h ↦ h.elim fun ϱs' h ↦ h.elim fun νs' HM ↦ ?_
  refine (exists_pos_forall_add_mul_mul_le HM.1 HM.2.1 (lt_min H.2.2.2.2.2.1 HM.2.2.2.1)
    H.2.2.2.1).elim fun e he ↦ ?_
  have hC₂ := H.2.2.1
  have hD₀ := HM.1
  have hD₁ := HM.2.1
  refine ⟨C₀, C₁ + C₂ * (D₀ + D₁ * e), min εs εs', e, max ϱs ϱs', max νs νs', H.1,
    add_nonneg H.2.1 (mul_nonneg hC₂ (add_nonneg hD₀ (mul_nonneg hD₁ he.1.le))),
    lt_min H.2.2.2.2.1 HM.2.2.1, he.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ P hP φm hφm Ξ hΞ c x ν ↦ ?_⟩
  have hεJ₁ : εJ ≤ εJs := hεJs.trans (he.2.1.trans (min_le_left _ _))
  have hεJ₂ : εJ ≤ εJs' := hεJs.trans (he.2.1.trans (min_le_right _ _))
  have hM := HM.2.2.2.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ
    ((le_max_right _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_right _ _)) hW εJ hεJ hεJ₂ hJ
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ φm hφm
  have key := H.2.2.2.2.2.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ
    ((le_max_left _ _).trans hϱ) hsep W ε hε0 (hεs.trans (min_le_left _ _)) hW εJ hεJ hεJ₁ hJ Qb
    hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP φm ((D₀ + D₁ * εJ) * εJ)
    (mul_nonneg (add_nonneg hD₀ (mul_nonneg hD₁ hεJ)) hεJ) (he.2.2 εJ hεJ hεJs) hM.1 hM.2 Ξ hΞ
    c x ν
  refine key.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _))) (Real.exp_pos _).le)
  have h1 : C₂ * ((D₀ + D₁ * εJ) * εJ) ≤ C₂ * (D₀ + D₁ * e) * εJ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεJs hD₁)) hC₂) hεJ
  linarith only [h1]

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pullbackGauge_constrainedMinimizer_sub_single_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pullbackGauge_constrainedMinimizer_sub_single_le_of_current
