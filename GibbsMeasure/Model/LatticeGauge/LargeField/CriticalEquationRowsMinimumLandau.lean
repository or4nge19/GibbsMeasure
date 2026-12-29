/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.RealForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationChart
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MapStarRingEndMulVec

/-!
# The Landau identity on the chart of the critical configuration

T. Bałaban, CMP 102 (1985), 277, (45), (74), (76), (141): on the complexified Landau gauge the
Hessian of the action at `0` is the form of `Δ_π`, and the change of variables (47) keeps the
Landau gauge, so `𝒜″(0)(χ, χ) = P(χ, χ)` at `χ = A′ - H D(A′)`.

* `fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_mulVec_eq_zero`:
  `𝒜″(0) Z Z = v(Z) ⬝ Δ_π v(Z)` when `R D⋆ v(Z) = 0` for the complex coordinates `v(Z)`, at a
  real averaging;
* `exists_fderiv_fderiv_apply_linearizingMap_eq_of_landau`: the Landau identity at the chart of
  `exists_linearizingMap_sub_regime_lift_of_rows`.
-/

@[expose] public section

namespace LatticeGauge

section LandauGauge

open Finset Multiscale
open scoped _root_.Matrix ComplexOrder

/-- `𝒜″(0) = Δ_π` on the complexified Landau gauge, in the complex coordinates: at a real
averaging `Q′`, if the coordinates `v(Z)` of `Z` in `b.ofSelfAdjoint` satisfy `R D⋆ v(Z) = 0`, then
`𝒜″(0) Z Z = v(Z) ⬝ Δ_π v(Z)` (`R D⋆` is real, so it kills `ℜ v(Z)` and `ℑ v(Z)` separately). -/
theorem fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_mulVec_eq_zero
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    (a : ℝ) (Z : LatticeLink (ι → ZMod n) ι → A)
    (hZ : multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) = 0) :
    fderiv ℂ (fderiv ℂ (wilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W)) 0 Z Z =
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
          fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) := by
  have hU : ∀ l i j, starRingEnd ℂ (((selfAdjoint.adjointColour b
      (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i) =
      ((selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun l i j ↦ starRingEnd_adjointColour_apply_single_eq b _
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) i j
  have hDr := map_starRingEnd_torusDiffMatrix hU
  have hRr := map_starRingEnd_multiscaleLandauProjection univ (L := L) (k := k) (Ω := Ω) hU hQ' a
  have hM : (multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *
      ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ).map
        (starRingEnd ℂ) =
      multiscaleLandauProjection univ L k Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a *
      ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val)ᴴ := by
    rw [Matrix.map_mul, hRr, Matrix.conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl,
      ← Matrix.submatrix_map, hDr]
  have hZv : (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) =
      (fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) +
        Complex.I • fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ) :=
    funext fun r ↦ by
      simp only [Module.Basis.ofSelfAdjoint_repr_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hs : ∀ f : ((ι → ZMod n) × ι) × κ → ℝ, star (fun r ↦ (f r : ℂ)) = fun r ↦ (f r : ℂ) :=
    fun f ↦ funext fun r ↦ Complex.conj_ofReal _
  have hZ' := hZ
  rw [Matrix.mulVec_mulVec, hZv] at hZ'
  obtain ⟨h1, h2⟩ := Matrix.mulVec_eq_zero_of_mulVec_add_I_smul_eq_zero hM (hs _) (hs _) hZ'
  rw [← Matrix.mulVec_mulVec] at h1 h2
  rw [fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_landau L k Ω b τ htr hb
    W Q' a Z h1 h2, hZv]

end LandauGauge

end LatticeGauge

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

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
/-- **The Landau identity at the chart of the critical configuration** (T. Bałaban, CMP 102
(1985), 277, (45), (74), (76)): in the regime of
`exists_linearizingMap_landau_covariantGrad_of_mem_domainRegularSet`, for the form `P` of `Δ_π`
and every `x` with `R D⋆ v(x) = 0`, the field `χ = x - H D(x)` has `𝒜″(0)(χ, χ) = P(χ, χ)`:
(45) keeps `χ` in the Landau gauge, where `𝒜″(0) = Δ_π`. -/
theorem exists_fderiv_fderiv_weightedWilsonActionC_sub_linearizingMap_eq_of_landau
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ αs ϱs : ℝ, ∃ νs : ℕ, 0 < αs ∧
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
          ∀ x : ScaledSup S, ((Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            fderiv ℂ (fderiv ℂ Act) 0 (T (x - H (Dl x))) (T (x - H (Dl x))) =
              P (T (x - H (Dl x))) (T (x - H (Dl x))) := by
  refine (exists_linearizingMap_landau_covariantGrad_of_mem_domainRegularSet b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun _r h ↦ h.elim fun αs h ↦ h.elim fun ϱs h ↦
      h.elim fun νs h ↦ ⟨αs, ϱs, νs, h.2.1,
        fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  have h45 := (h.2.2 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S hS).2.2
  intro Φ Dl P hP Act T H x hx
  have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
    subst hQ'
    exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily K Ω W
  have hχ : ((Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T (x - H (Dl x)) ⟨r.1.1, r.1.2⟩) r.2) = 0 := (h45 x).trans hx
  rw [hRℓ, hD, ← Matrix.mulVec_mulVec] at hχ
  rw [hP]
  exact
    LatticeGauge.fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_mulVec_eq_zero
      L K Ω b τ htr hb W hQ'r a (T (x - H (Dl x))) hχ

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_mulVec_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_mulVec_eq_zero

/-- info:
'LatticeGauge.Multiscale.exists_fderiv_fderiv_weightedWilsonActionC_sub_linearizingMap_eq_of_landau'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_fderiv_fderiv_weightedWilsonActionC_sub_linearizingMap_eq_of_landau
