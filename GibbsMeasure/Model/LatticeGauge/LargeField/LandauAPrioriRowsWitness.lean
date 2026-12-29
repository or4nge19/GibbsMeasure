/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauAPrioriRows
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSecondOrder

/-!
# A curved witness of the a priori estimate at the rows

The premises of `exists_norm_le_of_curlBound_of_rows` (hence of
`exists_norm_le_of_curlCurl_le_of_rows`) hold jointly at a curved background with a nonzero field.

* `exists_norm_le_of_curlBound_of_rows_curved_witness`
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

include htr hb in
/-- **The premises of `exists_norm_le_of_curlBound_of_rows` hold jointly at a curved background
with a nonzero field**: for `L ≥ 3`, `μ₀ < ν₀`, `a > 0`, `B₀ ≥ 0` and thresholds `α_* > 0`, `ϱ_*`,
`ν_*` there are `N + 1 ≥ ν_*`, `ϱ ≥ ϱ_*`, `0 < α ≤ α_*` and a constant field `W` of `2 × 2`
unitaries whose `(μ₀, ν₀)` plaquette is nowhere `1`, in the class (14) at `α` on `Ω = univ` at
depth `1`, where `P`, `G` exist and every such `P`, `G` carry a field `A ≠ 0` (the lift `H₁ v` of a
datum `v ≠ 0`) with all premises, at `d = 1` and `α₂ = 1 / (72 B₀ + 50) > 0`.
With `E = 2 α₀ + d (36 α₂ ‖A‖ + 50 α₂³ + 10 α₂ α₀)` these are the premises of
`exists_norm_le_of_curlCurl_le_of_rows`.
Exercises: (i) jointly, at every choice of the thresholds; (iii) the curvature, `α > 0`, `v ≠ 0`
and `A ≠ 0` in the same example. Not (ii): `α₀` is the bound of the curl of this `A`. -/
theorem exists_norm_le_of_curlBound_of_rows_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {B₀ αs : ℝ} (hB₀ : 0 ≤ B₀)
    (hαs : 0 < αs) (ϱs : ℝ) (νs : ℕ) :
    ∃ (N : ℕ) (ϱ α : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄),
      νs ≤ N + 1 ∧ ϱs ≤ ϱ ∧ 0 < α ∧ α ≤ αs ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)), Ω = (fun _ ↦ univ) →
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 1 Set.univ ∧
      ∀ hΩ : IsDomainSequence L (N + 1) 1 1 ϱ Ω,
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
      ∀ H₀ : Matrix (levelCoordIndex ι κ L (N + 1) 1)
          ((Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L (N + 1) 1 ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (1 - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι)
          (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι × ι) 𝕄,
        S = covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) W
          (fun l ↦ (L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω l)
          (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω d.1) ^ 2)
          (fun _ ↦ sq_nonneg _) →
        (∃ P : (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ] ℂ,
          ∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) ∧
        ∀ P : (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) :=
            ScaledSup.equiv S
          (∃ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} → ℂ),
            ∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) ∧
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          ∃ (A' : ScaledSup S)
            (v : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ)
            (Bv d α₀ α₂ β₁ C₂ : ℝ), A' ≠ 0 ∧ G A' = (v, 0) ∧ 0 ≤ Bv ∧
            (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) ∧
            0 < d ∧ 0 ≤ α₀ ∧ 0 < α₂ ∧ Bv ≤ β₁ + C₂ * α₂ ^ 2 ∧ 36 * d * B₀ * α₂ ≤ 1 / 2 ∧
            50 * d * α₂ ≤ 1 ∧
            ∀ x : (ι → ZMod (towerSize L (N + 1) 1)) × ι,
              ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
                ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                  covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
                fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                  b.ofSelfAdjoint.repr (T A' ⟨r.1.1, r.1.2⟩) r.2) x‖ ≤
                (2 * α₀ + d * (36 * α₂ * ‖A'‖ + 50 * α₂ ^ 3 + 10 * α₂ * α₀)) *
                  (layerScale L 1 Ω x.1 ^ 3)⁻¹ := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨K₁, αs₁, ϱs₁, νs₁, -, hαs₁, H1⟩ := exists_constrainedMinimizer_lift_of_rows b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨N, ϱ, α, ε₁, ε₄, W, hN, hϱ, hα, hαα, hW3, -, -, -, -, -, HW⟩ :=
    exists_norm_covariantLaplacian_le_lift_of_rows_curved_witness b τ htr hb hL hμν ha proj hproj
      one_pos one_pos one_pos one_pos one_pos (lt_min hαs hαs₁) (max ϱs ϱs₁) (max νs νs₁)
  refine ⟨N, ϱ, α, W, (le_max_left _ _).trans hN, (le_max_left _ _).trans hϱ, hα,
    hαα.trans (min_le_left _ _), hW3, fun Ω hΩu ↦ ?_⟩
  obtain ⟨hΩ, hmem, hv, HD⟩ := HW Ω hΩu
  obtain ⟨v, Bv, hv0, hvB, -⟩ := hv
  refine ⟨hΩ, hmem, fun hΩ' Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  obtain ⟨hPex, HP⟩ := HD hΩ' Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  refine ⟨hPex, fun P hP ↦ ?_⟩
  intro T
  obtain ⟨hGex, -⟩ := HP P hP
  refine ⟨hGex, fun G hG ↦ ?_⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hv0
  have hBv0 : 0 ≤ Bv := (by positivity : (0 : ℝ) ≤
    (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖).trans (hvB c)
  obtain ⟨HB, hHB1, -, -⟩ := H1 (N + 1) 1 1 ((le_max_right _ _).trans hN) ϱ Ω hΩ'
    ((le_max_right _ _).trans hϱ) W α hα.le (hαα.trans (min_le_right _ _)) hmem Qb hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hG v Bv hBv0 hvB
  obtain ⟨w, hw⟩ : ∃ w : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ, w =
      (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
        fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (T HB ⟨r.1.1, r.1.2⟩) r.2 := ⟨_, rfl⟩
  have hℓ : ∀ y : ι → ZMod (towerSize L (N + 1) 1), 0 < layerScale L 1 Ω y := fun y ↦
    layerScale_pos (k := 1) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) y
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ x : (ι → ZMod (towerSize L (N + 1) 1)) × ι,
      layerScale L 1 Ω x.1 ^ 3 * ‖euclideanField w x‖ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (pow_nonneg (hℓ x.1).le 3) (norm_nonneg _)
  have hd : (0 : ℝ) < 72 * B₀ + 50 := by positivity
  refine ⟨HB, v, Bv, 1, E / 2, 1 / (72 * B₀ + 50), Bv, 0, fun h ↦ hv0 ?_, hHB1, hBv0, hvB,
    one_pos, by positivity, by positivity, by simp, ?_, ?_, fun x ↦ ?_⟩
  · rw [h, map_zero] at hHB1
    exact (congrArg Prod.fst hHB1).symm
  · rw [mul_one_div, div_le_iff₀ hd]
    linarith only [hB₀]
  · rw [mul_one_div, div_le_iff₀ hd]
    linarith only [hB₀]
  have hsum : layerScale L 1 Ω x.1 ^ 3 * ‖euclideanField w x‖ ≤ E :=
    (Finset.single_le_sum (f := fun y : (ι → ZMod (towerSize L (N + 1) 1)) × ι ↦
      layerScale L 1 Ω y.1 ^ 3 * ‖euclideanField w y‖)
      (fun y _ ↦ mul_nonneg (pow_nonneg (hℓ y.1).le 3) (norm_nonneg _))
      (Finset.mem_univ x)).trans_eq hE.symm
  have hext : 0 ≤ 1 * (36 * (1 / (72 * B₀ + 50)) * ‖HB‖ + 50 * (1 / (72 * B₀ + 50)) ^ 3 +
      10 * (1 / (72 * B₀ + 50)) * (E / 2)) := by positivity
  rw [← hw]
  refine (le_mul_inv_iff₀ (pow_pos (hℓ x.1) 3)).2 ?_
  linarith only [hsum, hext]

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_le_of_curlBound_of_rows_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_le_of_curlBound_of_rows_curved_witness
