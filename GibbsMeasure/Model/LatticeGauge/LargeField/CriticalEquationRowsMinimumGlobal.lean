/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsMinimumOneSided
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsMinimumLandau
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsMinimumCoercive

/-!
# Minimality on the chart ball at the critical configuration

T. Bałaban, CMP 102 (1985), 277, (141)–(142), at the objects of
`exists_linearizingMap_sub_regime_lift_of_rows`: a reduction to the one-sided bound of `V` (80) and
to the vanishing of the linear term (141) on the kernel of the rows.

* `exists_re_apply_zero_le_re_apply_sub_linearizingMap_of_rows`: `Re 𝒜(0) ≤ Re 𝒜(x - H D(x))`
  on the Hermitian points of the kernel of the rows in a ball chosen before the volume.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- `C t ≤ c / 4` for `0 ≤ t ≤ c / (4 (C + 1))`, `C ≥ 0`. -/
theorem mul_le_div_four_of_le_div_four_mul_add_one {C t c : ℝ} (hC : 0 ≤ C) (ht0 : 0 ≤ t)
    (ht : t ≤ c / (4 * (C + 1))) : C * t ≤ c / 4 := by
  have h1 : C * t ≤ (C + 1) * t := by nlinarith
  have h2 : (C + 1) * t ≤ (C + 1) * (c / (4 * (C + 1))) :=
    mul_le_mul_of_nonneg_left ht (by linarith)
  have hC1 : C + 1 ≠ 0 := (show (0 : ℝ) < C + 1 by linarith).ne'
  have h3 : (C + 1) * (c / (4 * (C + 1))) = c / 4 := by
    field_simp
  linarith

section Rows

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype κ] [DecidableEq κ]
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

include htr hb in
/-- **Reduction of CMP 102 (141)–(142) at the critical configuration to the one-sided bound of
`V` (80) and to (141)** (T. Bałaban, CMP 102 (1985), 277, p. 299): at the objects of
`exists_linearizingMap_sub_regime_lift_of_rows`, if `hP5` (the lower bound
`-(Cr ‖x‖ + Cα α) w(x) ≤ Re V(x)` on the Hermitian points of the kernel of the rows, constants
before the volume) holds and the linear term `Re 𝒜′(0)(x)` vanishes there, then
`Re 𝒜(0) ≤ Re 𝒜(x - H D(x))` on those points in a ball of radius `r` chosen before the volume.
The Landau identity and the coercivity are the theorems
`exists_fderiv_fderiv_weightedWilsonActionC_sub_linearizingMap_eq_of_landau` and
`exists_mul_sum_add_le_re_sub_fderiv_weightedWilsonActionC_of_rows`. -/
theorem exists_re_apply_zero_le_re_apply_sub_linearizingMap_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (hP5 : ∃ Cr Cα r₁ α₁ ϱ₁ : ℝ, ∃ ν₁ : ℕ, 0 ≤ Cr ∧ 0 ≤ Cα ∧ 0 < r₁ ∧ 0 < α₁ ∧
    ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱ₁ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₁ →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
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
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
            (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
            (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
            Act 0 - fderiv ℂ Act 0 (T B) -
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
          ∀ x : ScaledSup S, (∀ l, IsSelfAdjoint (T x l)) →
            (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            ((Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            ‖x‖ < r₁ → -((Cr * ‖x‖ + Cα * α) *
              (∑ r : ((ι → ZMod (towerSize L N K)) × ι) × κ, (layerScale L K Ω r.1.1 ^ 2)⁻¹ *
                ‖b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2‖ ^ 2 +
              ∑ i, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)) *ᵥ
                fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                  b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) i‖ ^ 2)) ≤ (V x).re) :
    ∃ r αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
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
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          (∀ x : ScaledSup S, (∀ l, IsSelfAdjoint (T x l)) →
            (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            ((Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            (fderiv ℂ Act 0 (T x)).re = 0) →
          ∀ x : ScaledSup S, (∀ l, IsSelfAdjoint (T x l)) →
            (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            ((Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            ‖x‖ < r → (Act 0).re ≤ (Act (T (x - H (Dl x)))).re := by
  obtain ⟨Cr, Cα, r₁, α₁, ϱ₁, ν₁, hCr, hCα, hr₁, hα₁, H5⟩ := hP5
  obtain ⟨αl, ϱl, νl, hαl, HL⟩ :=
    exists_fderiv_fderiv_weightedWilsonActionC_sub_linearizingMap_eq_of_landau b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨c, αc, ϱc, νc, hc, hαc, HC⟩ :=
    exists_mul_sum_add_le_re_sub_fderiv_weightedWilsonActionC_of_rows b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  have hcr : 0 < c / (4 * (Cr + 1)) := div_pos hc (by linarith)
  have hcα : 0 < c / (4 * (Cα + 1)) := div_pos hc (by linarith)
  refine ⟨min r₁ (c / (4 * (Cr + 1))), min (min α₁ (c / (4 * (Cα + 1)))) (min αl αc),
    max ϱ₁ (max ϱl ϱc), max ν₁ (max νl νc), lt_min hr₁ hcr,
    lt_min (lt_min hα₁ hcα) (lt_min hαl hαc),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H hJ
  have h5 := H5 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans ((min_le_left _ _).trans (min_le_left _ _))) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS P hP
  have hl := HL N K Mc (((le_max_left _ _).trans (le_max_right _ _)).trans hN) ϱ Ω hΩ
    (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) W α hα
    (hαα.trans ((min_le_right _ _).trans (min_le_left _ _))) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS P hP
  have hco := HC N K Mc (((le_max_right _ _).trans (le_max_right _ _)).trans hN) ϱ Ω hΩ
    (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) W α hα
    (hαα.trans ((min_le_right _ _).trans (min_le_right _ _))) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS P hP
  clear H5 HL HC
  have hαc' : α ≤ c / (4 * (Cα + 1)) := hαα.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k2 : Cα * α ≤ c / 4 := mul_le_div_four_of_le_div_four_mul_add_one hCα hα hαc'
  intro x₀ hx₀ hQx₀ hRx₀ hx₀r
  refine re_apply_zero_le_re_apply_of_neg_le_re (T := T) (Act := Act) (P := P)
    (χ := fun B ↦ B - H (Dl B)) (K := fun B ↦ H (fderiv ℂ (fderiv ℂ Φ) 0 B B))
    (V := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
      (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
      (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
      Act 0 - fderiv ℂ Act 0 (T B) -
      (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))))
    (r := min r₁ (c / (4 * (Cr + 1)))) (c := c)
    (w := fun x ↦ (∑ r : ((ι → ZMod (towerSize L N K)) × ι) × κ, (layerScale L K Ω r.1.1 ^ 2)⁻¹ *
          ‖b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2‖ ^ 2 +
        ∑ i, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)) *ᵥ
          fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) i‖ ^ 2))
    (S := {x | (∀ l, IsSelfAdjoint (T x l)) ∧
      (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 ∧
      ((Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0})
    (fun _ ↦ rfl) ?_ (fun x hx ↦ hJ x hx.1 hx.2.1 hx.2.2) ?_ (fun x hx ↦ hco x hx.1 hx.2.1 hx.2.2)
    x₀ ⟨hx₀, hQx₀, hRx₀⟩ hx₀r
  · intro x hx hxr
    have hb5 := h5 x hx.1 hx.2.1 hx.2.2 (hxr.trans_le (min_le_left _ _))
    have hw : (0 : ℝ) ≤ (∑ r : ((ι → ZMod (towerSize L N K)) × ι) × κ,
            (layerScale L K Ω r.1.1 ^ 2)⁻¹ * ‖b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2‖ ^ 2 +
          ∑ i, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)) *ᵥ
            fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) i‖ ^ 2) :=
      add_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _))
        (sq_nonneg _)) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have k1 : Cr * ‖x‖ ≤ c / 4 := mul_le_div_four_of_le_div_four_mul_add_one hCr
      (norm_nonneg x) (hxr.le.trans (min_le_right _ _))
    exact (neg_le_neg (mul_le_mul_of_nonneg_right
      (show Cr * ‖x‖ + Cα * α ≤ c / 2 by linarith) hw)).trans hb5
  · intro x hx
    exact le_of_eq (by rw [hl x hx.2.2, sub_self, Complex.zero_re])

end Rows

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mul_le_div_four_of_le_div_four_mul_add_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_le_div_four_of_le_div_four_mul_add_one

/-- info:
'LatticeGauge.Multiscale.exists_re_apply_zero_le_re_apply_sub_linearizingMap_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_re_apply_zero_le_re_apply_sub_linearizingMap_of_rows
