/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.FunctionalGradient
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Joint witnesses of Proposition 4 of CMP 102 at the lift and of the term (90)

* `exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad_curved_witness`: the hypotheses of
  `exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad` hold jointly at every choice of its
  thresholds, at a curved background, with a retained row, `H ≠ 0` and the form `P = Δ_π`;
* `exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad_curved_witness`: the
  hypotheses of `exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad` hold jointly
  at every choice of its thresholds, at a curved background, with the trace and `A′ ≠ 0`;
* `exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad_curved_witness`: the hypotheses of
  Proposition 6 at the lift (`exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad`) hold jointly
  at every choice of its thresholds, at a curved background, with a nonzero source `𝔊 J`.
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

/-- **The hypotheses of `exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad` hold jointly
at a curved background, at every choice of its thresholds**: for `L ≥ 3`, `μ₀ < ν₀`, `a > 0` and
thresholds `α_* > 0`, `ϱ_*`, `ν_*`, there are `N + 1 ≥ ν_*`, `ϱ ≥ ϱ_*`, `0 < α ≤ α_*` and a
constant field `W` of `2 × 2` unitaries whose `(μ₀, ν₀)` plaquette is nowhere `1` such that
`Ω = univ` at depth `1` is a domain sequence, `W` is in the class (14) at `α`, a bond of level `0`
is retained, the form `P = Δ_π` exists, and the lift `H` is not `0`.

Exercises: (i) premise satisfiability, jointly, at the thresholds of that theorem whatever they are
(and at those of `exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet`, for
`H ≠ 0`); (iii) the curvature, `α > 0`, a retained row and `H ≠ 0`, in the same example. Not (ii).
Not shown: a nonzero current, a proper domain, a depth above `1`, `P ≠ 0`. -/
theorem exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : 𝕄 →L[ℂ] 𝕄) (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {αs : ℝ} (hαs : 0 < αs) (ϱs : ℝ) (νs : ℕ) :
    ∃ (N : ℕ) (ϱ α : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄),
      νs ≤ N + 1 ∧ ϱs ≤ ϱ ∧ 0 < α ∧ α ≤ αs ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)), Ω = (fun _ ↦ univ) →
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 1 Set.univ ∧
      (retainedBonds L (N + 1) 1 Ω 0).Nonempty ∧
      (∃ P : (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ] ℂ,
        ∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L 1 Ω b τ htr hb W (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ
            fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) ∧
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
        retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ ≠ 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  refine (exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun _r h ↦ h.elim fun _a₃ h ↦ h.elim fun αo h ↦
      h.elim fun _K₈ h ↦ h.elim fun ϱo h ↦ h.elim fun νo HC ↦ ?_
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, νs ≤ n ∧ νo ≤ n := ⟨max νs νo, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨ϱ, hϱ1, hϱ2⟩ : ∃ ϱ : ℝ, ϱs ≤ ϱ ∧ ϱo ≤ ϱ := ⟨max ϱs ϱo, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨α, hα, hα1, hα2⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ αs ∧ α ≤ αo :=
    ⟨min αs αo, lt_min hαs HC.2.2.1, min_le_left _ _, min_le_right _ _⟩
  have harith := div_four_mul_pow_three_lt_mul_levelSpacing_one (L := L) hd1 hL1 hα
  have hX : 0 < α / (4 * Fintype.card ι * (L : ℝ) ^ 3) :=
    div_pos hα (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hL0 3))
  obtain ⟨W, hW1, -, hW3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (n + 1) 1)) (Pi.single · 1) hμν
    (η := α / (4 * Fintype.card ι * (L : ℝ) ^ 3)) hX
  have hmem : W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α)
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (n + 1) 1)))) 1 Set.univ := by
    refine ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩
    · have hle : levelSpacing L 1 ≤ levelSpacing L (plaquetteLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (n + 1) 1))) 1
          (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (n + 1) 1)))) p) :=
        levelSpacing_anti hL1 (plaquetteLayer_le _ _ _ _)
      exact ((hW1 p).trans_lt harith.1).trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (levelSpacing_nonneg L 1) hle 2) hα.le)
    · have hle : levelSpacing L 1 ≤ levelSpacing L (linkLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (n + 1) 1))) 1
          (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (n + 1) 1)))) l) :=
        levelSpacing_anti hL1 (linkLayer_le _ _ _ _)
      have hD := LargeField.norm_plaquetteDivergence_le_of_meets
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (n + 1) 1))) hX.le W l
        (fun p _ _ ↦ hW1 p)
      exact (hD.trans_lt harith.2).trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (levelSpacing_nonneg L 1) hle 3) hα.le)
  have hrow : ⟨0, μ₀⟩ ∈ retainedBonds L (n + 1) 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (n + 1) 1)))) 0 := by
    rw [retainedBonds_univ]
    exact Finset.mem_univ _
  obtain ⟨P, hP⟩ := exists_clm_bilinear_eq_dotProduct_mulVec
    (LinearMap.pi fun r : ((ι → ZMod (towerSize L (n + 1) 1)) × ι) × κ ↦
      (Finsupp.lapply r.2 ∘ₗ (b.ofSelfAdjoint.repr : 𝕄 →ₗ[ℂ] κ →₀ ℂ)) ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod (towerSize L (n + 1) 1)) ι ↦
          𝕄) ⟨r.1.1, r.1.2⟩)
    (gaugeComplementHessian L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (n + 1) 1)))) b τ
      htr hb W (cellKernelMatrix L 1 (fun _ ↦ univ) (fun c z ↦ gaugeAverageKernel L (n + 1) 1
        contourFamily 1 (fun _ ↦ univ) W c z 𝒜)) a)
  refine ⟨n, ϱ, α, W, hn1.trans (Nat.le_succ _), hϱ1, hα, hα1, hW3, fun Ω hΩu ↦ ?_⟩
  subst hΩu
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, hmem, ⟨_, hrow⟩, ⟨P, hP⟩,
    fun hΩ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSc ↦ ?_⟩
  have h45 := (HC.2.2.2.2 (n + 1) 1 1 (hn2.trans (Nat.le_succ _)) ϱ _ hΩ hϱ2 W α hα.le hα2 hmem
    Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSc).1
  intro h0
  have e1 := h45 (fun _ _ ↦ 1) 0 ⟨_, hrow⟩
  have e2 := h45 (fun _ _ ↦ 0) 0 ⟨_, hrow⟩
  rw [h0] at e1 e2
  simp only [_root_.zero_apply] at e1 e2
  exact one_ne_zero (e1.symm.trans e2)

/-- **The hypotheses of `exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad` hold jointly at a
curved background, at every choice of its thresholds, with a nonzero source**: for `L ≥ 3`,
`μ₀ < ν₀`, `a > 0`, `B₀, C₁, B₃ > 0` and thresholds `a₄, α_* > 0`, `ϱ_*`, `ν_*`, the curved data of
`exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad_curved_witness` (a retained row,
`P = Δ_π`, `H ≠ 0`) carry an operator `𝔊` from `|·|_(-3)` with `‖𝔊‖ ≤ B₀`, a source `J ≠ 0` with
`|J|_(-3) ≤ C₁ B₃ ε₁`, `0 < ε₁` and `2 B₀ C₁ B₃ ε₁ ≤ ε₄ ≤ a₄`, with `𝔊 J ≠ 0`.

Exercises: (i) premise satisfiability, jointly; (iii) the curvature, `H ≠ 0` and the nonzero source
`𝔊 J ≠ 0`, in the same example. Not (ii). Not shown: the physical `𝔊` of CMP 99, Theorem 3.13. -/
theorem exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : 𝕄 →L[ℂ] 𝕄) (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {αs : ℝ} (hαs : 0 < αs) (ϱs : ℝ) (νs : ℕ) {a₄ B₀ C₁ B₃ : ℝ} (ha₄ : 0 < a₄) (hB₀ : 0 < B₀)
    (hC₁ : 0 < C₁) (hB₃ : 0 < B₃) :
    ∃ (N : ℕ) (ϱ α : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄),
      νs ≤ N + 1 ∧ ϱs ≤ ϱ ∧ 0 < α ∧ α ≤ αs ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)), Ω = (fun _ ↦ univ) →
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 1 Set.univ ∧
      (retainedBonds L (N + 1) 1 Ω 0).Nonempty ∧
      (∃ P : (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ] ℂ,
        ∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L 1 Ω b τ htr hb W (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ
            fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) ∧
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
        retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ ≠ 0 ∧
        let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι) Empty 𝕄 :=
          ScaledSupData.ofScale (fun l ↦ layerScale L 1 Ω l.site)
            (fun l ↦ layerScale_pos (k := 1) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
            (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
        ∃ (𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S) (J : ScaledSup Y₃) (ε₁ ε₄ : ℝ),
          ‖𝔊‖ ≤ B₀ ∧ 0 < ε₁ ∧ ‖J‖ ≤ C₁ * B₃ * ε₁ ∧ 2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ ∧ ε₄ ≤ a₄ ∧
          J ≠ 0 ∧ 𝔊 J ≠ 0 := by
  obtain ⟨N, ϱ, α, W, h1, h2, h3, h4, h5, H⟩ :=
    exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad_curved_witness b τ htr hb hL hμν ha
      proj hproj hαs ϱs νs
  refine ⟨N, ϱ, α, W, h1, h2, h3, h4, h5, fun Ω hΩu ↦ ?_⟩
  obtain ⟨g1, g2, g3, g4, G⟩ := H Ω hΩu
  refine ⟨g1, g2, g3, g4, fun hΩ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSc ↦
    ⟨G hΩ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSc, ?_⟩⟩
  intro Y₃
  have : Nonempty (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι) := ⟨⟨0, μ₀⟩⟩
  have : Nontrivial (ScaledSup Y₃) := (ScaledSup.equiv Y₃).toLinearEquiv.toEquiv.nontrivial
  have : Nontrivial (ScaledSup S) := (ScaledSup.equiv S).toLinearEquiv.toEquiv.nontrivial
  have hne : 2 * B₀ * C₁ * B₃ ≠ 0 := by positivity
  have hε₁ : 0 < a₄ / (2 * B₀ * C₁ * B₃) := by positivity
  obtain ⟨𝔊, J, h𝔊, hJ, h𝔊J⟩ := ContinuousLinearMap.exists_norm_le_apply_ne_zero (𝕜 := ℂ)
    (E := ScaledSup Y₃) (F := ScaledSup S) hB₀
    (mul_pos (mul_pos hC₁ hB₃) hε₁)
  refine ⟨𝔊, J, a₄ / (2 * B₀ * C₁ * B₃), a₄, h𝔊, hε₁, hJ.le, ?_, le_rfl, ?_, h𝔊J⟩
  · exact le_of_eq ((mul_div_cancel₀ a₄ hne))
  · intro hJ0
    rw [hJ0, map_zero] at h𝔊J
    exact h𝔊J rfl

end Witness

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

open scoped _root_.Matrix.Norms.L2Operator MatrixOrder in
/-- **The hypotheses of `exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad`
hold jointly at a curved background, at every choice of its thresholds**: at `A = M₂(ℂ)`, depth `1`
and `Ω j = univ`, for thresholds `ε_*, ε_J* > 0`, every base `N`, every separation `ϱ` and every
radius `r₉ > 0`, the whole torus is a domain sequence, a background `W` with no plaquette of the
plane `(μ₀, ν₀)` equal to `1` has plaquettes within `ε ℓ(p)⁻²` of `1` and current at most
`ε_J ℓ⁻³`, `0 < ε ≤ ε_*`, `0 ≤ ε_J ≤ ε_J*`, the trace is cyclic and `⋆`-compatible, and every
scaled space on the links has a nonzero point in the ball of radius `r₉`.

Exercises: (i) premise satisfiability, jointly, at the thresholds of that theorem whatever they are;
(iii) the curvature, `ε > 0` and `A′ ≠ 0`, in the same example. Not (ii). Not shown: `ε_J > 0`, a
proper domain, a depth above `1`. -/
theorem exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad_curved_witness
    {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    {εs εJs : ℝ} (hεs : 0 < εs) (hεJs : 0 < εJs) (N : ℕ) [NeZero N] (ϱ : ℝ)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ) {r₉ : ℝ} (hr₉ : 0 < r₉) :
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
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) l.site ^ 3) ∧
      (∀ u v : Matrix (Fin 2) (Fin 2) ℂ,
        LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ) (u * v) =
          LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ) (v * u)) ∧
      (∀ u : Matrix (Fin 2) (Fin 2) ℂ,
        LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ) (star u) =
          star (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ) u)) ∧
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N 1)) ι)
          (LatticeLink (ι → ZMod (towerSize L N 1)) ι × ι) (Matrix (Fin 2) (Fin 2) ℂ),
        ∃ A' ∈ Metric.ball (0 : ScaledSup S) r₉, A' ≠ 0 := by
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
    fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, ?_⟩
  obtain ⟨W, ε, εJ, hε, hεm, hJ0, hJm, hW, hJ, hcurv⟩ :=
    exists_curved_plaquette_current_const_univ (n := towerSize L N 1) (L := L) hμν
      (lt_min hεs hεJs) proj
  refine ⟨W, ε, εJ, hcurv, hε, hεm.trans (min_le_left _ _), hJ0, hJm.trans (min_le_right _ _),
    hW, hJ, fun u v ↦ Matrix.trace_mul_comm u v, fun u ↦ Matrix.trace_conjTranspose u,
    fun S ↦ ?_⟩
  have hx : ScaledSup.ofFun S (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z : ScaledSup S ↦ ScaledSup.toFun z ⟨0, μ₀⟩) h
    simp only [ScaledSup.toFun_ofFun, ScaledSup.toFun_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hx0 : 0 < ‖ScaledSup.ofFun S (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))‖ := norm_pos_iff.2 hx
  have hc : 0 < r₉ / 2 / ‖ScaledSup.ofFun S (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))‖ :=
    div_pos (half_pos hr₉) hx0
  refine ⟨((r₉ / 2 / ‖ScaledSup.ofFun S (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))‖ : ℝ) : ℂ) •
    ScaledSup.ofFun S (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)), mem_ball_zero_iff.2 ?_,
    smul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') hx⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, div_mul_cancel₀ _ hx0.ne']
  linarith

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad_curved_witness

/-- info:
'LatticeGauge.exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad_curved_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad_curved_witness
