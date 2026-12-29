/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintLiftReal
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalChartReal
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsOperator
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRegularity

/-!
# CMP 102 Proposition 5 at the rows (75)–(76), with the chart real

T. Bałaban, CMP 102 (1985), 277, (19)–(21), (45)–(48), (99)–(112), Proposition 5: at the operator
`H` of the print the chart (47) is real, so the premises on the conjugation of
`exists_inverse_and_forall_critical_twistField_ball_covariantGrad` hold at the adjoint of fields.

* `exists_linearizingMap_retainedLift_star_covariantGrad`: the chart (47) is real;
* `exists_inverse_and_forall_critical_twistField_ball_covariantGrad_of_layer`: Proposition 5
  (112) in the print's form;
* `exists_ne_zero_isSelfAdjoint_mulVec_eq_zero_rows_flat`: a nonzero Hermitian field in the
  kernel of the rows, with the regime (the hypotheses on `A′` of (G3) at the rows).
-/

@[expose] public section

open Metric Filter Topology
open scoped ComplexConjugate ComplexOrder

open Finset Matrix

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

section Rows

variable {κ : Type*} [PartialOrder A] [StarOrderedRing A] [Fintype κ] [DecidableEq κ]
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
/-- **The chart (47) is real** (T. Bałaban, CMP 102 (1985), 277, (45)–(48), (55) on configurations
with values in `𝔤`; CMP 99 (1985), 389, (3.13), (3.126)): in the regime of
`exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette`, on the space `S` of the norm
(43) the adjoint is an isometry, the lift `H` of the constrained minimiser `H_π` is real, and the
linearising map satisfies `D(B⋆) = D(B)⋆` on the ball of a radius `r` chosen before the volume,
the depth, the domains and the background. `H_π` is real
(`map_starRingEnd_pulledInverse_and_constrainedMinimizer`), and
`exists_linearizingMap_star_structureNewCoordC_of_layer` applies with (45), (46) from the chart's
specification. -/
theorem exists_linearizingMap_retainedLift_star_covariantGrad
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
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
        (∀ Z : ScaledSup S, ‖ScaledSup.ofFun S (star (ScaledSup.toFun Z))‖ = ‖Z‖) ∧
        (∀ w, ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (star w)) =
          star (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w))) ∧
        ∀ B : ScaledSup S, ‖B‖ < r →
          Dl (ScaledSup.ofFun S (star (ScaledSup.toFun B))) = star (Dl B) := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun _μ h' ↦ h'.elim fun _B₀ h' ↦ h'.elim fun _B₁ h' ↦
      h'.elim fun η₀ h' ↦ h'.elim fun η₁ h' ↦ h'.elim fun _C₂ h' ↦ h'.elim fun _C h' ↦
        h'.elim fun _rc h' ↦ h'.elim fun εc h' ↦ h'.elim fun εJc h' ↦ h'.elim fun ϱc h' ↦
          h'.elim fun νc HC ↦ ?_
  obtain ⟨-, -, -, hη₀, hη₁, -, -, -, hεc, hεJc, HC⟩ := HC
  obtain ⟨α₄, hα₄, ρ, hρ, M, hM, ν₄, ϱ₄, H4⟩ :=
    LatticeGauge.exists_linearizingMap_star_structureNewCoordC_of_layer (ι := ι) (A := A) hL2
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = η₀ + η₁ * εJc := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by
    rw [hηdef]
    exact add_nonneg hη₀ (mul_nonneg hη₁ hεJc.le)
  have hCπ0 : 0 < ‖proj‖ + 1 := by positivity
  have hd1 : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  have hden : 0 < 4 * (24 * M / ρ ^ 2) * η + 1 := by
    have h1 : 0 ≤ 4 * (24 * M / ρ ^ 2) * η :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hM)
        (sq_nonneg ρ))) hη0
    linarith
  refine ⟨min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)),
    min α₄ (min εc (min 1 (εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι))))), max ϱ₄ ϱc,
    max ν₄ νc, lt_min (by positivity) (one_div_pos.2 hden),
    lt_min hα₄ (lt_min hεc (lt_min one_pos (div_pos hεJc hd1))),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  -- the adjoint is an isometry of the norm (43)
  have hSs : ∀ Z : ScaledSup S, ‖ScaledSup.ofFun S (star (ScaledSup.toFun Z))‖ = ‖Z‖ :=
    fun Z ↦ by
      subst hS
      exact norm_ofFun_star_covariantGradScaling _ _ Z
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦ by
    rw [hS]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  -- `H₀` is real
  have hH₀r : H₀.map (starRingEnd ℂ) = H₀ := by
    have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
      subst hQ'
      exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
        (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily K Ω W
    have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
      subst hQb
      ext r p
      simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
    have hWbr : Wb.map (starRingEnd ℂ) = Wb := by
      rw [hWb, Matrix.diagonal_map (map_zero (starRingEnd ℂ))]
      simp only [Complex.conj_ofReal]
    have hm := (map_starRingEnd_pulledInverse_and_constrainedMinimizer L K Ω b τ htr hb W hQ'r a
      hQbr hWbr).2
    subst hD hRℓ
    rw [hH₀, Matrix.map_mul, ← Matrix.submatrix_map, hm,
      Matrix.diagonal_map (map_zero (starRingEnd ℂ))]
    simp only [map_pow, map_natCast]
  -- the lift of `H₀` is real
  have hHs : ∀ w, ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (star w)) =
      star (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w)) :=
    toFun_retainedLift_star S b (retainedBonds L N K Ω) hH₀r
  -- the regime of the chart
  have hα4 : α ≤ α₄ := hαα.trans (min_le_left _ _)
  have hαc : α ≤ εc := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαone : α ≤ 1 :=
    hαα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαJ : α ≤ εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)) :=
    hαα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεJ0 : 0 ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) := by positivity
  have hJc : (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤ εJc := by
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι := by
      simpa using mul_le_mul_of_nonneg_left hαone hd
    have h1 : α * (1 + Fintype.card ι * α) ≤ α * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (by linarith) hα
    have h2 : α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) ≤ εJc := (le_div_iff₀ hd1).1 hαJ
    calc (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))
        ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι)) := mul_le_mul_of_nonneg_left h1 hCπ0.le
      _ = α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) := by ring
      _ ≤ εJc := h2
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hα proj (C := ‖proj‖ + 1)
    (by linarith) hCπ0 hW
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
        (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) / layerScale L K Ω l.site ^ 3 :=
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))
      (c := (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) hL1 hεJ0 (fun _ _ ↦ le_rfl) hWc
  have hsp := HC N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α
    hα hαc hWp _ hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  have hHη : ‖retainedLift S b (retainedBonds L N K Ω) H₀‖ ≤ η := by
    refine hsp.2.2.1.trans ?_
    rw [hηdef]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hJc hη₁)
  have hDl := H4 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    hα4 hWp _ S hSw (fun Z ↦ (hSs Z).le) (retainedLift S b (retainedBonds L N K Ω) H₀) η hsp.1
    hHη hHs
  intro Φ Dl
  exact ⟨hSs, hHs, fun B hB ↦ hDl B (mem_ball_zero_iff.2 hB)⟩

open scoped Matrix.Norms.L2Operator in
/-- **CMP 102 Proposition 5 (112) at the rows (75)–(76), in the print's form** (T. Bałaban, CMP 102
(1985), 277, (19)–(21), (43)–(48), (99)–(112), Proposition 5): there is the operator `𝔊` of (111)
with (G1)–(G2), and every Hermitian critical configuration `Z` of the problem (19)–(21) in the
ball (19) of radius `ε₂` of the norm (43) is `A₁ + H₁B - H D(A₁ + H₁B)` ((112)), `A₁` a solution
of (111) in (104), `‖A₁ + H₁B‖ < 2 ε₂`. The premises of
`exists_inverse_and_forall_critical_twistField_ball_covariantGrad` are discharged at the adjoint
of fields: the chart is real (`exists_linearizingMap_retainedLift_star_covariantGrad`) and the
derivative of the functional of (99) is real at the real points (`fderiv_apply_semiconj_of_chart`).
Readings: those of
`exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette`. -/
theorem exists_inverse_and_forall_critical_twistField_ball_covariantGrad_of_layer
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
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
          let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
            (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
            (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
            Act 0 - fderiv ℂ Act 0 (T B) -
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          ∃ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) ∧
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
          ∀ ε₂ : ℝ, 0 < ε₂ → 4 * ε₂ ≤ r →
          ∀ (Bd : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
            (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
            IsCriticalConfiguration id
              (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                plaquetteAction (Pi.single · 1) τᵣ univ (twistField W fun l ↦ realPart (Z l)))
              (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                (structureNewCoordC contourFamily W (retainedBonds L N K Ω) Z,
                  (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                    b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2))
              ({Z | ∀ l, IsSelfAdjoint (Z l)} ∩ {Z | ‖ScaledSup.ofFun S Z‖ < ε₂}) (Bd, 0) Z →
            ∃ A₁ HB : ScaledSup S, ‖A₁ + HB‖ < 2 * ε₂ ∧ (∀ δ, G δ = 0 → β δ HB = 0) ∧
              G A₁ = 0 ∧ (‖HB‖ < 2 * ε₂ → ‖A₁‖ < 2 * (2 * ε₂)) ∧
              A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  ((fderiv ℂ Act 0).comp T)) +
                𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + HB))) = 0 ∧
              Z = T (A₁ + HB - H (Dl (A₁ + HB))) := by
  refine (exists_inverse_and_forall_critical_twistField_ball_covariantGrad (ι := ι) b τ htr hb hL
    ha proj hproj).elim fun r₁ h ↦ h.elim fun αs₁ h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ h ↦ ?_
  refine (exists_linearizingMap_retainedLift_star_covariantGrad (ι := ι) b τ htr hb hL ha proj
    hproj).elim fun r₂ h' ↦ h'.elim fun αs₂ h' ↦ h'.elim fun ϱs₂ h' ↦ h'.elim fun νs₂ h' ↦ ?_
  refine ⟨min r₁ r₂, min αs₁ αs₂, max ϱs₁ ϱs₂, max νs₁ νs₂, lt_min h.1 h'.1, lt_min h.2.1 h'.2.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  -- the rows, the Hessian and the trace are real
  have hU' : ∀ l i j, starRingEnd ℂ (((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1)) i) =
        ((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun l i j ↦ starRingEnd_adjointColour_apply_single_eq b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) i j
  have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
    subst hQ'
    exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily K Ω W
  have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
    subst hQb
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  have hRDr : (Rℓ * Dᴴ).map (starRingEnd ℂ) = Rℓ * Dᴴ := by
    have hDr : D.map (starRingEnd ℂ) = D := by
      subst hD
      rw [← submatrix_map, map_starRingEnd_torusDiffMatrix hU']
    have hRr : Rℓ.map (starRingEnd ℂ) = Rℓ := by
      subst hRℓ
      exact map_starRingEnd_multiscaleLandauProjection univ hU' hQ'r a
    rw [Matrix.map_mul, hRr, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hDr]
  have hM : (gaugeComplementHessian L K Ω b τ htr hb W Q' a).map (starRingEnd ℂ) =
      gaugeComplementHessian L K Ω b τ htr hb W Q' a :=
    map_starRingEnd_gaugeComplementHessian L K Ω b τ htr hb W hQ'r a
  have hτs : ∀ u : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star u) =
      starRingEnd ℂ ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) u) := fun u ↦
    map_star_of_forall_mul_star_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) u
  have hreg := h'.2.2 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ)
    W α hα (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  intro Φ Dl P hP Act T H V Y₃ β G hGdef
  have hreg' : (∀ Z : ScaledSup S, ‖ScaledSup.ofFun S (star (ScaledSup.toFun Z))‖ = ‖Z‖) ∧
      (∀ w, ScaledSup.toFun (H (star w)) = star (ScaledSup.toFun (H w))) ∧
      ∀ B : ScaledSup S, ‖B‖ < r₂ →
        Dl (ScaledSup.ofFun S (star (ScaledSup.toFun B))) = star (Dl B) := hreg
  have hSs := hreg'.1
  have hHs := hreg'.2.1
  have hDs := hreg'.2.2
  -- the action and the form are real
  have hAct : ∀ Z, Act (star Z) = starRingEnd ℂ (Act Z) := fun Z ↦
    LatticeGauge.weightedWilsonActionC_unitary_star
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) _ hτs (fun _ ↦ 1)
      (fun _ ↦ map_one _) W Z
  have hv : ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr ((star Y) ⟨r.1.1, r.1.2⟩) r.2) =
      star fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (Y ⟨r.1.1, r.1.2⟩) r.2 := fun Y ↦ funext fun r ↦
    Module.Basis.ofSelfAdjoint_repr_star b _ _
  have hPs : ∀ Z Z', P (star Z) (star Z') = starRingEnd ℂ (P Z Z') := fun Z Z' ↦ by
    rw [hP, hP, hv, hv, mulVec_star_of_map_starRingEnd_eq hM, star_dotProduct_star,
      dotProduct_comm]
    rfl
  -- the conjugation of the fields
  obtain ⟨σR, hσR, -, hσ, hσi⟩ := ScaledSup.exists_starCLM fun Z ↦ (hSs Z).le
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ScaledSup S →ₗ⋆[ℂ] ScaledSup S,
      ∀ x, σ₀ x = ScaledSup.ofFun S (star (ScaledSup.toFun x)) :=
    ⟨{ toFun := fun x ↦ ScaledSup.ofFun S (star (ScaledSup.toFun x))
       map_add' := fun x y ↦ congrArg (ScaledSup.ofFun S)
         (star_add (ScaledSup.toFun x) (ScaledSup.toFun y))
       map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun S) (star_smul c (ScaledSup.toFun x)) },
      fun _ ↦ rfl⟩
  have hσT : ∀ x, T (σ₀ x) = star (T x) := fun x ↦ by
    rw [hσ₀]
    rfl
  have hσn : ∀ x, ‖σ₀ x‖ = ‖x‖ := fun x ↦ by
    rw [hσ₀]
    exact hSs x
  have hvσ : ∀ x, (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T (σ₀ x) ⟨r.1.1, r.1.2⟩) r.2) =
      star fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2 := fun x ↦ funext fun r ↦ by
    rw [hσ₀]
    exact Module.Basis.ofSelfAdjoint_repr_star b _ _
  have hGσ : ∀ x, G x = 0 → G (σ₀ x) = 0 := fun x hx ↦ by
    rw [hGdef, Prod.mk_eq_zero] at hx
    rw [hGdef, hvσ, mulVec_star_of_map_starRingEnd_eq hQbr,
      mulVec_star_of_map_starRingEnd_eq hRDr, hx.1, hx.2, star_zero, star_zero, Prod.mk_zero_zero]
  refine (h.2.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G
    hGdef).elim fun 𝔊 h𝔊 ↦ ⟨𝔊, h𝔊.1, h𝔊.2.1, fun ε₂ hε₂ hε₂r ↦ ?_⟩
  have h2r : 2 * ε₂ < r₂ := by
    have := hε₂r.trans (min_le_right _ _)
    linarith
  -- the chart is real on the ball of radius `2 ε₂`
  have hchart : ∀ x, ‖x‖ < 2 * ε₂ → σ₀ (x - H (Dl x)) = σ₀ x - H (Dl (σ₀ x)) := fun x hx ↦ by
    have hDx := hDs x (hx.trans h2r)
    rw [map_sub, hσ₀ (H (Dl x)), ← hHs (Dl x), ScaledSup.ofFun_toFun, hσ₀ x, hDx]
  -- `𝔉′` is real at the real points
  let 𝔉 : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T B) +
    (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B
  have hreal : ∀ A' : ScaledSup S, ‖A'‖ < 2 * ε₂ → σ₀ A' = A' → ∀ δ, G δ = 0 →
      fderiv ℂ 𝔉 A' (σ₀ δ) = starRingEnd ℂ (fderiv ℂ 𝔉 A' δ) := by
    intro A' hA' hσA' δ _
    have hσx : σR A' = A' := by
      rw [hσR, ← hσ₀]
      exact hσA'
    rw [hσ₀ δ, ← hσR δ]
    exact LatticeGauge.fderiv_apply_semiconj_of_chart hσ hσi (T := T)
      (fun x ↦ by rw [hσR]; rfl) (H := ⇑H)
      (fun w ↦ by rw [hσR, ← hHs w, ScaledSup.ofFun_toFun]) (D := Dl)
      (U := Metric.ball 0 r₂) Metric.isOpen_ball
      (fun y hy ↦ by rw [hσR]; exact hDs y (mem_ball_zero_iff.1 hy)) (Act := Act) hAct
      (P := P) hPs (fun B ↦ H (fderiv ℂ (fderiv ℂ Φ) 0 B B))
      (mem_ball_zero_iff.2 (hA'.trans h2r)) hσx δ
  exact h𝔊.2.2 ε₂ hε₂ (hε₂r.trans (min_le_left _ _)) σ₀ hσT hσn hGσ hchart hreal

/-- **Witness of the hypotheses on `A′` of
`exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows`, together with its regime**:
for `|ι| = 4`, `L ≥ 3` and `a > 0` there is `ϱ₀` such that for all thresholds `α_* > 0`, `ϱ_*`,
`ν_*` and every cube side, some torus base `N ≥ ν_*` and separation `ϱ ≥ ϱ_*`, `ϱ ≥ ϱ₀` carry, at
depth one, the constant domains `Ω_j = (ℤ/n)⁴` (a domain sequence), the flat background (in the
regular set at `α_*`) and a nonzero Hermitian field `A′` with `Q A′ = 0` and `R D⋆ A′ = 0` for the
rows of the print (`exists_ne_zero_dotProduct_gaugeComplementHessian_flat`, rank–nullity).
Exercises: (i) PREMISE SATISFIABILITY of the hypotheses on `A′` with the regime; the background is
flat. -/
theorem exists_ne_zero_isSelfAdjoint_mulVec_eq_zero_rows_flat [Nonempty κ]
    (hι : Fintype.card ι = 4) {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ : ℝ, ∀ (αs ϱs : ℝ) (νs Mc : ℕ), 0 < αs → ∃ N : ℕ, ∃ _ : NeZero N, νs ≤ N ∧
      ∃ ϱ : ℝ, ϱs ≤ ϱ ∧ ϱ₀ ≤ ϱ ∧
      IsDomainSequence L N 1 Mc ϱ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) ∧
      (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) ∈
        domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
          (fun _ ↦ αs) (fun _ ↦ αs) (fun _ ↦ univ) 1 Set.univ ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) (1 - r.1.1.1.1))
            (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N 1)) × κ) ((ι → ZMod (towerSize L N 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 (fun _ ↦ univ)
        (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) 1 c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦
        𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) l))).submatrix id
          Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))}
        {x : (ι → ZMod (towerSize L N 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 (fun _ ↦ univ)
        (fun l ↦ 𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) l)) Q' a →
      ∃ A' : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A, A' ≠ 0 ∧
        (∀ l, IsSelfAdjoint (A' l)) ∧
        (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (A' ⟨r.1.1, r.1.2⟩) r.2) = 0 ∧
        ((Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (A' ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
  refine (exists_ne_zero_dotProduct_gaugeComplementHessian_flat b τ htr hb hι hL ha).elim
    fun ϱ₀ HP ↦ ⟨ϱ₀, fun αs ϱs νs Mc hαs ↦ ?_⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ,
      N = νs + 2 * (8 * Fintype.card ι + 7) + 2 * (2 * Fintype.card ι + 3) + 2 := ⟨_, rfl⟩
  have hN0 : NeZero N := ⟨by omega⟩
  have hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N := by omega
  have hN1 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N := by
    have h1 : 2 * (2 * Fintype.card ι + 3) + 2 ≤ N := by omega
    have h2 : L * (2 * (2 * Fintype.card ι + 3) + 2) ≤ L * N := Nat.mul_le_mul_left L h1
    have h3 : 1 ≤ L := by omega
    nlinarith
  refine ⟨N, hN0, by omega, max ϱs ϱ₀, le_max_left _ _, le_max_right _ _,
    LargeField.isDomainSequence_univ 1 Mc _,
    one_mem_domainRegularSet_of_flatRepresentatives _ (NeZero.pos L) hαs,
    fun Qb hQb Q' hQ' D hD Rℓ _ ↦ ?_⟩
  refine (HP N 1 rfl hN1 hN2 (max ϱs ϱ₀) (fun _ ↦ univ) (le_max_right _ _) rfl 1 rfl Qb hQb Q'
    hQ' D hD).elim fun v hv ↦ ?_
  obtain ⟨Zs, hZs⟩ : ∃ Zs : LatticeLink (ι → ZMod (towerSize L N 1)) ι → selfAdjoint A,
      ∀ l c, b.repr (Zs l) c = v ((l.site, l.dir), c) :=
    ⟨fun l ↦ b.repr.symm (Finsupp.equivFunOnFinite.symm fun c ↦ v ((l.site, l.dir), c)),
      fun l c ↦ by simp⟩
  have h2 : (fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
      b.ofSelfAdjoint.repr ((Zs ⟨r.1.1, r.1.2⟩ : selfAdjoint A) : A) r.2) =
      fun r ↦ (v r : ℂ) :=
    funext fun r ↦ by
      rw [Module.Basis.ofSelfAdjoint_repr_apply, selfAdjoint.realPart_coe,
        selfAdjoint.imaginaryPart_coe, hZs]
      simp
  refine ⟨fun l ↦ (Zs l : A), fun h ↦ hv.1 (funext fun r ↦ ?_), fun l ↦ (Zs l).property, ?_, ?_⟩
  · have h1 := hZs ⟨r.1.1, r.1.2⟩ r.2
    have h3 : Zs ⟨r.1.1, r.1.2⟩ = 0 := Subtype.ext (congrFun h ⟨r.1.1, r.1.2⟩)
    rw [h3] at h1
    simpa using h1.symm
  · beta_reduce
    rw [h2]
    exact hv.2.1
  · beta_reduce
    rw [h2, ← mulVec_mulVec, hv.2.2.1, mulVec_zero]

end Rows

/-- info:
'LatticeGauge.Multiscale.exists_linearizingMap_retainedLift_star_covariantGrad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_linearizingMap_retainedLift_star_covariantGrad

/-- info:
'LatticeGauge.Multiscale.exists_inverse_and_forall_critical_twistField_ball_covariantGrad_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_inverse_and_forall_critical_twistField_ball_covariantGrad_of_layer

/-- info:
'LatticeGauge.Multiscale.exists_ne_zero_isSelfAdjoint_mulVec_eq_zero_rows_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ne_zero_isSelfAdjoint_mulVec_eq_zero_rows_flat

end LatticeGauge.Multiscale
