/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsReal

/-!
# A curved witness of the reality of the configurations of Proposition 6

T. Bałaban, CMP 102 (1985), 277, Proposition 6, (19)–(21), (47): the premises of
`exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows` hold jointly at a curved background
with a nonzero real datum, where `A₁′` and `A₁′ - H D(A₁′)` are Hermitian and active.

* `exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows_curved_witness`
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

/-- **For a real datum at a curved background, `A₁′` and `A₁′ - H D(A₁′)` are real and active**:
for `L ≥ 3` and `μ₀ < ν₀` there are a depth-one torus, `α > 0` and a constant field `W` of `2 × 2`
unitaries whose `(μ₀, ν₀)` plaquette is nowhere `1`, in the class (14) at `α` on the domains
`Ω = univ`, such that for the objects of
`exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows` there is a Hermitian field `A′` with
`R D⋆ v(A′) = 0` for which every `A₀ = A′ - H D(A′)` is Hermitian, has `Φ(A₀) ≠ 0` and
`R D⋆ v(A₀) = 0`. The field `A′` is the critical configuration `A₁′` of that theorem at the real
datum `|v|` (`v ≠ 0` of `exists_norm_covariantLaplacian_le_lift_of_rows_curved_witness`).

Exercises: (i) the premises of `exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows`
jointly at its thresholds with a real datum, hence those of
`exists_star_solution_and_isSelfAdjoint_of_rows` (except (128)); (iii) the curvature, `α > 0`, a
nonzero real datum and `Φ(A₀) ≠ 0` in the same example. Not (ii): a Hermitian `A′` with these
properties also comes from the lift `H₁ B` alone. Not shown: (128), owed by T01-CHART (N19 → T40);
a proper domain; a depth above `1`. -/
theorem exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows_curved_witness
    [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : 𝕄 →L[ℂ] 𝕄) (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ (N : ℕ) (ϱ α : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄),
      0 < α ∧ (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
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
        let Φ : ScaledSup S → (j : Fin (1 + 1)) → retainedBonds L (N + 1) 1 Ω j → 𝕄 := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L (N + 1) 1 Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀)
        let H := retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀
        ∃ A' : ScaledSup S, (∀ l, IsSelfAdjoint (ScaledSup.toFun A' l)) ∧
          Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) = 0 ∧
          ∀ A₀ : ScaledSup S, A₀ = A' - H (Dl A') → Φ A₀ ≠ 0 ∧
            (∀ l, IsSelfAdjoint (ScaledSup.toFun A₀ l)) ∧
            Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨B₀, CJ, _E, hB₀, hCJ, -, H11⟩ :=
    exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  have hB₃ : (0 : ℝ) < CJ + 1 := by linarith only [hCJ]
  obtain ⟨a₄, a₁, αs, ϱs, νs, ha₄, ha₁, hαs, H11b⟩ :=
    H11 1 (CJ + 1) one_pos hB₃ (by linarith only [hCJ])
  obtain ⟨N, ϱ, α, ε₁, ε₄, W, hN, hϱ, hα, hαα, hW3, hε₁, hαε, hε₁a, hε₄, hε₄', HW⟩ :=
    exists_norm_covariantLaplacian_le_lift_of_rows_curved_witness b τ htr hb hL hμν ha proj hproj
      hB₀ one_pos hB₃ ha₄ ha₁ hαs ϱs νs
  refine ⟨N, ϱ, α, W, hα, hW3, fun Ω hΩu ↦ ?_⟩
  obtain ⟨hΩ, hmem, hv, HD⟩ := HW Ω hΩu
  obtain ⟨v, Bv, hv0, hvB, hBv⟩ := hv
  -- the real datum with the moduli of `v`
  obtain ⟨v', hv'⟩ : ∃ v' : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ →
      ℂ, v' = fun c ↦ ((‖v c‖ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hv'B : ∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v' c‖ ≤ Bv := fun c ↦ by
    rw [hv', Complex.norm_real, norm_norm]
    exact hvB c
  have hv'r : star v' = v' := by
    funext c
    simp only [hv', Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  refine ⟨hΩ, hmem, fun hΩ' Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl H
  obtain ⟨⟨P, hP⟩, HP⟩ := HD hΩ' Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  obtain ⟨⟨G, hG⟩, HG⟩ := HP P hP
  obtain ⟨𝔊, h𝔊K, h𝔊⟩ := HG G hG
  obtain ⟨𝒜₁, -, -, hlift⟩ := H11b (N + 1) 1 1 hN ϱ Ω hΩ' hϱ W α hα.le hαα hmem Qb hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hG 𝔊 h𝔊K h𝔊 ε₁ ε₄ hε₁ hαε hε₁a hε₄ hε₄'
  obtain ⟨HB, -, -, hre, hx⟩ := hlift v' Bv hv'B hBv
  have hre' := hre hv'r
  refine ⟨𝒜₁ HB + HB, hre'.1, hx.2.1, fun A₀ hA₀ ↦ ?_⟩
  have hw := hx.2.2 A₀ hA₀
  refine ⟨fun h0 ↦ ?_, hre'.2 A₀ hA₀, hw.2.2.1⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hv0
  obtain ⟨s, hs⟩ := retainedLevelBond_surjective hΩ' (congrFun hΩu 0) c.1
  have hs' : retainedLevelBond hΩ' s.1 s.2 = c.1 := hs
  have h20 : (L : ℂ) ^ (Fintype.card ι * (1 - (s.1 : ℕ))) *
      b.ofSelfAdjoint.repr (Φ A₀ s.1 s.2) c.2 = v' (retainedLevelBond hΩ' s.1 s.2, c.2) :=
    hw.2.1 (s, c.2)
  rw [h0, Pi.zero_apply, Pi.zero_apply, map_zero, Finsupp.zero_apply, mul_zero, hs'] at h20
  have h21 : ((‖v c‖ : ℝ) : ℂ) = 0 := by
    rw [hv'] at h20
    exact h20.symm
  exact hc (norm_eq_zero.1 (Complex.ofReal_eq_zero.1 h21))

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isSelfAdjoint_linearizingMap_sub_regime_lift_of_rows_curved_witness
