/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CoarseFamily
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.TransposedBound

/-!
# The terms (88)–(89) of the gradient at the chart of the lift of `H_π`

T. Bałaban, CMP 102 (1985), 277, (88)–(89), p. 291, at the print's objects: for the lift `H` of
`H_π`, the linearising map `D` of the chart and the bilinear `Δ_π` form `P`, with the constants
chosen before the volume, the three pairings `P(A′)(H D′(A′) δ_l u)`, `P(H D(A′))(δ_l u)` and
`P(H D(A′))(H D′(A′) δ_l u)` are `O(‖A′‖²) ℓ(l)⁻³ ‖u‖`.

* `exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_of_plaquette`: the three bounds, on the
  covariant jet space of the norm (43);
* `exists_norm_bilinear_linearizingMap_fderiv_le_cube_of_plaquette`: the third pairing at the order
  `‖A′‖³` of (89);
* `exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_curved_witness`: its hypotheses hold
  jointly at a curved background.

Readings (as in `CoarsePairing`): the averages are the carrier's tower block-sum averages; all links
of the torus stand in the place of a domain with Dirichlet conditions.
-/

@[expose] public section

namespace LatticeGauge

open Finset Multiscale
open scoped _root_.Matrix ComplexOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- The norm of a colour vector of `v` is the euclidean norm of its coordinates. -/
theorem norm_euclideanField_eq_sqrt_sum {X n : Type*} [Fintype n] (v : X × n → ℂ) (x : X) :
    ‖euclideanField v x‖ = √(∑ i, ‖v (x, i)‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- **The terms (88) and (89) of the gradient at the chart of the lift of `H_π`**: with the
constants chosen before the volume, on every domain sequence at every background with plaquettes
within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`, on the covariant jet space of the norm
(43), for the lift `H` of `H_π`, the linearising map `D` of the chart and every bilinear form `P`
with `P Z Z′ = v(Z) ⬝ Δ_π v(Z′)`, for `‖A′‖ < r`:
`‖P(A′)(H D′(A′) δ_l u)‖`, `‖P(H D(A′))(δ_l u)‖` and `‖P(H D(A′))(H D′(A′) δ_l u)‖` are at most
`K ‖A′‖² ℓ(l)⁻³ ‖u‖`. -/
theorem exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_of_plaquette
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
    ∃ Kp r₃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ Kp ∧ 0 < r₃ ∧ 0 < εs ∧ 0 < εJs ∧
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
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₃,
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖P (ScaledSup.toFun A') (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀
              (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
            Kp * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖P (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')))
              (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)))‖ ≤
            Kp * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ∧
          ‖P (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')))
              (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀
                (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
            Kp * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun _C₂c h ↦ h.elim fun _Cc h ↦
        h.elim fun _rc h ↦ h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦
          h.elim fun νc HC ↦ ?_
  obtain ⟨hμ0, hB₀, hB₁, hη₀, hη₁, -, -, -, hεc, hεJc, HC⟩ := HC
  obtain ⟨α₀, hα₀, C, hC, C₂, hC₂, ν₁, ϱ₁, R9⟩ :=
    exists_norm_bilinear_linearizingMap_fderiv_le_sq_of_family (ι := ι) (A := A) hL2
  obtain ⟨α₀', hα₀', C', hC', ν₁', ϱ₁', R8⟩ :=
    exists_norm_bilinear_toFun_fderiv_linearizingMap_le_sq_of_family (ι := ι) (A := A) hL2
  obtain ⟨C₉, hC₉, ε₉, ϱ₉, ν₉, hε₉, F9⟩ :=
    exists_norm_bilinear_retainedLift_single_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  obtain ⟨C₈, hC₈, ε₈, ϱ₈, ν₈, hε₈, F8⟩ :=
    exists_norm_bilinear_toFun_retainedLift_single_le_of_plaquette b τ htr hb (ι := ι) (κ := κ)
      hL ha proj hproj
  obtain ⟨K₃, r₃, ε₃, εJ₃, ϱ₃, ν₃, hK₃, hr₃, hε₃, hεJ₃, F3⟩ :=
    exists_norm_gaugeComplementHessian_mulVec_linearizingMap_le_sq_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨Cb, hCb, hrepr⟩ := Module.Basis.exists_sqrt_sum_norm_sq_repr_le b.ofSelfAdjoint
  have hμ : 0 < μ / 8 / 32 := by positivity
  have hC0 : 0 ≤ C := hC
  have hC'0 : 0 ≤ C' := hC'
  have hC₂0 : 0 ≤ C₂ := hC₂
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = η₀ + η₁ * εJc + (B₀ + B₁ * εJc) + 1 := ⟨_, rfl⟩
  have hBb0 : 0 < Bb := by
    have h1 := mul_nonneg hη₁ hεJc.le
    have h2 := mul_nonneg hB₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hB₀, hη₀]
  obtain ⟨a₉, ha₉, HA9⟩ := R9 Bb hBb0 (μ / 8 / 32 / 2) (μ / 8 / 32 / 4) (by positivity)
    (by positivity)
  obtain ⟨a₈, ha₈, HA8⟩ := R8 Bb hBb0 (μ / 8 / 32 / 2) (μ / 8 / 32 / 4) (by positivity)
    (by positivity)
  obtain ⟨ϱ₂, H2⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι) (A := A) (L := L)
    (δ := μ / 8 / 32 / 2) (by positivity) ((Fintype.card ι : ℤ) - 4)
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (μ / 8 / 32 / 2 / 2 / 2)) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2 / 2 / 2 / 4)))) := ⟨_, rfl⟩
  have hS₀0 : 0 ≤ S₀ := by
    have := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2 / 2 / 2 / 4)
    rw [hS₀]
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (μ / 8 / 32 / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L +
      Fintype.card ι)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨S₀ * (4 * L * C' * E) * C₈ + S₀ * (4 * L * C * E) * (C₉ * (4 * C₂ * a₉)) + Cb * K₃,
    min (min a₉ a₈) r₃, min (min εc (min α₀ α₀')) (min (min ε₉ ε₈) ε₃),
    min εJc (min (min ε₉ ε₈) εJ₃),
    max (max ϱc (max ϱ₁ ϱ₁')) (max (max (max ϱ₉ ϱ₈) ϱ₃)
      (max ϱ₂ (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32)))),
    max (max νc (max ν₁ ν₁')) (max (max ν₉ ν₈) ν₃), by positivity,
    lt_min (lt_min ha₉ ha₈) hr₃,
    lt_min (lt_min hεc (lt_min hα₀ hα₀')) (lt_min (lt_min hε₉ hε₈) hε₃),
    lt_min hεJc (lt_min (lt_min hε₉ hε₈) hεJ₃),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP A' hA' l u
  -- the thresholds
  have hεc' : ε ≤ εc := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεα : ε ≤ α₀ := hεs.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hεα' : ε ≤ α₀' := hεs.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hε9 : ε ≤ ε₉ := hεs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hε8 : ε ≤ ε₈ := hεs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hε3 : ε ≤ ε₃ := hεs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hJc : εJ ≤ εJc := hεJs.trans (min_le_left _ _)
  have hJ9 : εJ ≤ ε₉ := hεJs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hJ8 : εJ ≤ ε₈ := hεJs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hJ3 : εJ ≤ εJ₃ := hεJs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hNc : νc ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN1 : ν₁ ≤ N := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans hN
  have hN1' : ν₁' ≤ N := (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans hN
  have hN9 : ν₉ ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans
    (le_max_right _ _)).trans hN
  have hN8 : ν₈ ≤ N := (((le_max_right _ _).trans (le_max_left _ _)).trans
    (le_max_right _ _)).trans hN
  have hN3 : ν₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hϱc : ϱc ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ1 : ϱ₁ ≤ ϱ := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans hϱ
  have hϱ1' : ϱ₁' ≤ ϱ := (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans hϱ
  have hϱ9 : ϱ₉ ≤ ϱ := ((((le_max_left _ _).trans (le_max_left _ _)).trans
    (le_max_left _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱ8 : ϱ₈ ≤ ϱ := ((((le_max_right _ _).trans (le_max_left _ _)).trans
    (le_max_left _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱ3 : ϱ₃ ≤ ϱ := (((le_max_right _ _).trans (le_max_left _ _)).trans
    (le_max_right _ _)).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hϱ
  have hρ1 : 2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32) ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hA'n : ‖A'‖ < min (min a₉ a₈) r₃ := mem_ball_zero_iff.1 hA'
  have hA9 : ‖A'‖ < a₉ := hA'n.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hA8 : ‖A'‖ < a₈ := hA'n.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hA3 : A' ∈ Metric.ball (0 : ScaledSup S) r₃ :=
    mem_ball_zero_iff.2 (hA'n.trans_le (min_le_right _ _))
  -- the chart premises at the lift
  have hp := HC N K Mc hNc ϱ Ω hΩ hϱc W ε hε0 hεc' hW εJ hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS
  have hBk : B₀ + B₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hJc hB₁
    have h2 := mul_nonneg hη₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hη₀]
  have hηB : η₀ + η₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hJc hη₁
    have h2 := mul_nonneg hB₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hB₀]
  have hker : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
      (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j c ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l'‖ ≤
        Bb * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (layerCorner L K Ω l'.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := fun p w l' ↦
    (hp.2.2.2.1 p w l').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBk (Real.exp_pos _).le)
      (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) _))) (norm_nonneg w))
  have hrate := Multiscale.div_sub_one_le_rates_of_two_add_le hd hlog hμ hρ1
  have h2 := H2 ϱ hϱ2
  have hSw : ∀ l', layerScale L K Ω l'.site ≤ S.weight l' := fun l' ↦ by
    rw [hS]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l'
  have hsym := (isSymm_and_map_starRingEnd_pullbackGauge_constrainedMinimizer b τ htr hb a N K K
    Ω W Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ).1
  -- the row families at the lift
  have hfam9 := F9 N K Mc hN9 ϱ Ω hΩ hϱ9 W ε hε0 hε9 hW εJ hεJ0 hJ9 hJ Qb hQb Wb hWb Q' hQ' D
    hD Rℓ hRℓ H₀ hH₀ P hP (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S
  have hfam8 := F8 N K Mc hN8 ϱ Ω hΩ hϱ8 W ε hε0 hε8 hW εJ hεJ0 hJ8 hJ Qb hQb Wb hWb Q' hQ' D
    hD Rℓ hRℓ H₀ hH₀ P hP (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S hSw
  -- the reductions
  have hT9 := HA9 N K Mc hN1 ϱ Ω hΩ hϱ1 W ε hε0 hεα hW
    (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S hSw
    (retainedLift S b (retainedBonds L N K Ω) H₀) hp.1 (hp.2.2.1.trans hηB) (μ / 8 / 32) hker
    hrate.1 hrate.2.1 hrate.2.2 (μ / 8 / 32 / 2 / 2) (by positivity) h2.2.1 h2.2.2.1 h2.2.2.2.1
    P C₉ hC₉ hfam9 A' hA9 l u
  have hT8 := HA8 N K Mc hN1' ϱ Ω hΩ hϱ1' W ε hε0 hεα' hW
    (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S hSw
    (retainedLift S b (retainedBonds L N K Ω) H₀) hp.1 (hp.2.2.1.trans hηB) (μ / 8 / 32) hker
    hrate.1 hrate.2.1 hrate.2.2 (μ / 8 / 32 / 2 / 2) (by positivity) h2.2.1 h2.2.2.1 h2.2.2.2.1
    P C₈ hC₈ hfam8 A' hA8 l u
  -- the first term of (88), pointwise
  have h3 := F3 N K Mc hN3 ϱ Ω hΩ hϱ3 W ε hε0 hε3 hW εJ hεJ0 hJ3 hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS A' hA3 l.site l.dir
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site
  have hinv : 0 ≤ (layerScale L K Ω l.site ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg hℓ.le 3)
  have hK9 : 0 ≤ S₀ * (4 * L * C * E) * (C₉ * (4 * C₂ * a₉)) := by positivity
  have hK8 : 0 ≤ S₀ * (4 * L * C' * E) * C₈ := by positivity
  have hK3 : 0 ≤ Cb * K₃ := mul_nonneg hCb hK₃
  have hmono : ∀ K' : ℝ, 0 ≤ K' → K' ≤ S₀ * (4 * L * C' * E) * C₈ +
      S₀ * (4 * L * C * E) * (C₉ * (4 * C₂ * a₉)) + Cb * K₃ →
      K' * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ≤
        (S₀ * (4 * L * C' * E) * C₈ + S₀ * (4 * L * C * E) * (C₉ * (4 * C₂ * a₉)) + Cb * K₃) *
          ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := fun K' _ hK' ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK' (sq_nonneg _)) hinv) (norm_nonneg u)
  refine ⟨?_, ?_, ?_⟩
  · refine (hT8.trans_eq ?_).trans (hmono _ hK8 (by linarith only [hK9, hK3]))
    rw [hS₀, hE]
  · -- (88), first term: the swap by the symmetry of `Δ_π` and the read-out at the link `l`
    rw [hP, hsym.dotProduct_mulVec_comm]
    refine (Matrix.norm_dotProduct_le_of_eq_zero_of_fst_ne (p := (l.site, l.dir))
      fun q hq ↦ ?_).trans ?_
    · have hql : (⟨q.1.1, q.1.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ≠ l :=
        fun h ↦ hq (by rw [← h])
      simp only [ScaledSup.toFun, ScaledSup.ofFun, Pi.single_eq_of_ne hql, map_zero,
        Finsupp.coe_zero, Pi.zero_apply]
    · have hl : (⟨l.site, l.dir⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) = l := rfl
      have hu : √(∑ i, ‖b.ofSelfAdjoint.repr (ScaledSup.toFun (ScaledSup.ofFun S
          (Pi.single l u)) ⟨(l.site, l.dir).1, (l.site, l.dir).2⟩) i‖ ^ 2) ≤ Cb * ‖u‖ := by
        simp only [ScaledSup.toFun, ScaledSup.ofFun, hl, Pi.single_eq_same]
        exact hrepr u
      have h3' : √(∑ i, ‖(gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
          fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))
              ⟨r.1.1, r.1.2⟩) r.2) ((l.site, l.dir), i)‖ ^ 2) * layerScale L K Ω l.site ^ 3 ≤
          K₃ * ‖A'‖ ^ 2 := by
        rw [← norm_euclideanField_eq_sqrt_sum]
        exact (mul_comm _ _).trans_le h3
      have he := (le_mul_inv_iff₀ (pow_pos hℓ 3)).2 h3'
      refine (mul_le_mul hu he (Real.sqrt_nonneg _) (mul_nonneg hCb (norm_nonneg u))).trans ?_
      refine le_trans (le_of_eq (by ring)) (hmono (Cb * K₃) hK3 (by linarith only [hK9, hK8]))
  · refine (hT9.trans_eq ?_).trans (hmono _ hK9 (by linarith only [hK8, hK3]))
    rw [hS₀, hE]

/-- **The term (89) at the chart of the lift of `H_π`, at the print's cubic order** (T. Bałaban,
CMP 102 (1985), 277, (89), p. 291): with the constants chosen before the volume, on every domain
sequence at every background with plaquettes within `ε ℓ(p)⁻²` of `1` and current at most
`ε_J ℓ⁻³`, on the covariant jet space of the norm (43), for the lift `H` of `H_π`, the linearising
map `D` of the chart and every bilinear form `P` with `P Z Z′ = v(Z) ⬝ Δ_π v(Z′)`, for `‖A′‖ < r`:
`‖P(H D(A′))(H D′(A′) δ_l u)‖ ≤ K ‖A′‖³ ℓ(l)⁻³ ‖u‖`. -/
theorem exists_norm_bilinear_linearizingMap_fderiv_le_cube_of_plaquette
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
    ∃ Kp r₃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ Kp ∧ 0 < r₃ ∧ 0 < εs ∧ 0 < εJs ∧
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
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₃,
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖P (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')))
              (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀
                (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
            Kp * ‖A'‖ ^ 3 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun _C₂c h ↦ h.elim fun _Cc h ↦
        h.elim fun _rc h ↦ h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦
          h.elim fun νc HC ↦ ?_
  obtain ⟨hμ0, hB₀, hB₁, hη₀, hη₁, -, -, -, hεc, hεJc, HC⟩ := HC
  obtain ⟨α₀, hα₀, C, hC, C₂, hC₂, ν₁, ϱ₁, R9⟩ :=
    exists_norm_bilinear_linearizingMap_fderiv_le_cube_of_family (ι := ι) (A := A) hL2
  obtain ⟨C₉, hC₉, ε₉, ϱ₉, ν₉, hε₉, F9⟩ :=
    exists_norm_bilinear_retainedLift_single_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  have hμ : 0 < μ / 8 / 32 := by positivity
  have hC0 : 0 ≤ C := hC
  have hC₂0 : 0 ≤ C₂ := hC₂
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = η₀ + η₁ * εJc + (B₀ + B₁ * εJc) + 1 := ⟨_, rfl⟩
  have hBb0 : 0 < Bb := by
    have h1 := mul_nonneg hη₁ hεJc.le
    have h2 := mul_nonneg hB₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hB₀, hη₀]
  obtain ⟨a₉, ha₉, HA9⟩ := R9 Bb hBb0 (μ / 8 / 32 / 2) (μ / 8 / 32 / 4) (by positivity)
    (by positivity)
  obtain ⟨ϱ₂, H2⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι) (A := A) (L := L)
    (δ := μ / 8 / 32 / 2) (by positivity) ((Fintype.card ι : ℤ) - 4)
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (μ / 8 / 32 / 2 / 2 / 2)) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2 / 2 / 2 / 4)))) := ⟨_, rfl⟩
  have hS₀0 : 0 ≤ S₀ := by
    have := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2 / 2 / 2 / 4)
    rw [hS₀]
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (μ / 8 / 32 / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L +
      Fintype.card ι)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨S₀ * (4 * L * C * E) * (C₉ * (4 * C₂)), a₉, min εc (min α₀ ε₉), min εJc ε₉,
    max (max ϱc ϱ₁) (max ϱ₉ (max ϱ₂
      (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32)))),
    max (max νc ν₁) ν₉, by positivity, ha₉, lt_min hεc (lt_min hα₀ hε₉), lt_min hεJc hε₉,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP A' hA' l u
  -- the thresholds
  have hεc' : ε ≤ εc := hεs.trans (min_le_left _ _)
  have hεα : ε ≤ α₀ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε9 : ε ≤ ε₉ := hεs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hJc : εJ ≤ εJc := hεJs.trans (min_le_left _ _)
  have hJ9 : εJ ≤ ε₉ := hεJs.trans (min_le_right _ _)
  have hNc : νc ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN1 : ν₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN9 : ν₉ ≤ N := (le_max_right _ _).trans hN
  have hϱc : ϱc ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ1 : ϱ₁ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ9 : ϱ₉ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hϱ
  have hρ1 : 2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32) ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hA9 : ‖A'‖ < a₉ := mem_ball_zero_iff.1 hA'
  -- the chart premises at the lift
  have hp := HC N K Mc hNc ϱ Ω hΩ hϱc W ε hε0 hεc' hW εJ hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS
  have hBk : B₀ + B₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hJc hB₁
    have h2 := mul_nonneg hη₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hη₀]
  have hηB : η₀ + η₁ * εJ ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hJc hη₁
    have h2 := mul_nonneg hB₁ hεJc.le
    rw [hBb]
    linarith only [h1, h2, hB₀]
  have hker : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
      (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j c ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l'‖ ≤
        Bb * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (layerCorner L K Ω l'.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := fun p w l' ↦
    (hp.2.2.2.1 p w l').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBk (Real.exp_pos _).le)
      (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) _))) (norm_nonneg w))
  have hrate := Multiscale.div_sub_one_le_rates_of_two_add_le hd hlog hμ hρ1
  have h2 := H2 ϱ hϱ2
  have hSw : ∀ l', layerScale L K Ω l'.site ≤ S.weight l' := fun l' ↦ by
    rw [hS]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l'
  have hfam9 := F9 N K Mc hN9 ϱ Ω hΩ hϱ9 W ε hε0 hε9 hW εJ hεJ0 hJ9 hJ Qb hQb Wb hWb Q' hQ' D
    hD Rℓ hRℓ H₀ hH₀ P hP (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S
  have hT9 := HA9 N K Mc hN1 ϱ Ω hΩ hϱ1 W ε hε0 hεα hW
    (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S hSw
    (retainedLift S b (retainedBonds L N K Ω) H₀) hp.1 (hp.2.2.1.trans hηB) (μ / 8 / 32) hker
    hrate.1 hrate.2.1 hrate.2.2 (μ / 8 / 32 / 2 / 2) (by positivity) h2.2.1 h2.2.2.1 h2.2.2.2.1
    P C₉ hC₉ hfam9 A' hA9 l u
  refine hT9.trans_eq ?_
  rw [hS₀, hE]

/-- In linear coordinates `v` on a finite-dimensional space, every square matrix `M` gives a
continuous bilinear form `P` with `P Z Z′ = v Z ⬝ M (v Z′)`. -/
theorem exists_clm_bilinear_eq_dotProduct_mulVec {E n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype n] (v : E →ₗ[ℂ] n → ℂ)
    (M : Matrix n n ℂ) : ∃ P : E →L[ℂ] E →L[ℂ] ℂ, ∀ Z Z', P Z Z' = v Z ⬝ᵥ (M *ᵥ v Z') := by
  let B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun Z Z' ↦ v Z ⬝ᵥ (M *ᵥ v Z'))
    (fun Z₁ Z₂ Z' ↦ by simp only [map_add, add_dotProduct])
    (fun c Z Z' ↦ by simp only [map_smul, smul_dotProduct])
    (fun Z Z₁ Z₂ ↦ by simp only [map_add, Matrix.mulVec_add, dotProduct_add])
    (fun c Z Z' ↦ by simp only [map_smul, Matrix.mulVec_smul, dotProduct_smul])
  exact ⟨LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B),
    fun _ _ ↦ rfl⟩

open scoped _root_.Matrix.Norms.L2Operator MatrixOrder in
/-- **Joint witness of the hypotheses of
`exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_of_plaquette` at a curved background**:
at `A = M₂(ℂ)`, depth `1` and `Ω j = univ`, for all thresholds `ε_*, ε_J* > 0`, every base `N`
and every separation `ϱ`, the whole torus is a domain sequence, a background `W` with no plaquette
of the plane `(μ₀, ν₀)` equal to `1` has plaquettes within `ε ℓ(p)⁻²` of `1` and current at most
`ε_J ℓ⁻³`, `0 < ε ≤ ε_*`, `0 ≤ ε_J ≤ ε_J*`, and a continuous bilinear `P` with
`P Z Z′ = v(Z) ⬝ Δ_π v(Z′)` exists at `W`. Exercises: (i) premise satisfiability, jointly; (iii)
the curvature, in the same example. Not (ii). Not shown: `ε_J > 0`, a retained row, `A′ ≠ 0`. -/
theorem exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_curved_witness
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
        ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (a : ℝ) {εs εJs : ℝ} (hεs : 0 < εs)
    (hεJs : 0 < εJs) (N : ℕ) [NeZero N] (ϱ : ℝ) :
    IsDomainSequence L N 1 1 ϱ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) ∧
    ∃ (W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ 0 < ε ∧ ε ≤ εs ∧
      0 ≤ εJ ∧ εJ ≤ εJs ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
            (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 1 W l‖ ≤
          εJ / layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) l.site ^ 3) ∧
      ∃ P : (LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix (Fin 2) (Fin 2) ℂ) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix (Fin 2) (Fin 2) ℂ) →L[ℂ] ℂ,
        ∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) b τ
              htr hb W (cellKernelMatrix L 1 (fun _ ↦ univ) (fun c z ↦ gaugeAverageKernel L N 1
                contourFamily 1 (fun _ ↦ univ) W c z (selfAdjoint.adjointColour b
                  (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
                    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)))
                  (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a *ᵥ
            fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2) := by
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
    fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, ?_⟩
  obtain ⟨W, ε, εJ, hε, hεm, hJ0, hJm, hW, hJ, hcurv⟩ :=
    exists_curved_plaquette_current_const_univ (n := towerSize L N 1) (L := L) hμν
      (lt_min hεs hεJs) (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
  obtain ⟨P, hP⟩ := exists_clm_bilinear_eq_dotProduct_mulVec
    (LinearMap.pi fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
      (Finsupp.lapply r.2 ∘ₗ (b.ofSelfAdjoint.repr :
        Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] κ →₀ ℂ)) ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N 1)) ι ↦
          Matrix (Fin 2) (Fin 2) ℂ) ⟨r.1.1, r.1.2⟩)
    (gaugeComplementHessian L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) b τ
      htr hb W (cellKernelMatrix L 1 (fun _ ↦ univ) (fun c z ↦ gaugeAverageKernel L N 1
        contourFamily 1 (fun _ ↦ univ) W c z (selfAdjoint.adjointColour b
          (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a)
  exact ⟨W, ε, εJ, hcurv, hε, hεm.trans (min_le_left _ _), hJ0, hJm.trans (min_le_right _ _),
    hW, hJ, P, hP⟩

/-- info:
'LatticeGauge.norm_euclideanField_eq_sqrt_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_euclideanField_eq_sqrt_sum

/-- info:
'LatticeGauge.exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_of_plaquette

/-- info:
'LatticeGauge.exists_norm_bilinear_linearizingMap_fderiv_le_cube_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_bilinear_linearizingMap_fderiv_le_cube_of_plaquette

/-- info:
'LatticeGauge.exists_clm_bilinear_eq_dotProduct_mulVec'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_clm_bilinear_eq_dotProduct_mulVec

/-- info:
'LatticeGauge.exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_curved_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_curved_witness

end LatticeGauge
