/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.Variation
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.RealForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CurrentBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CoarsePairing
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CoarseBound
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledCoarseReadout

/-!
# The gradient of the action through the linearising change at a curved background

T. Bałaban, CMP 102 (1985), 277, (74)–(98) and Proposition 4: after the change
`A = A′ - H D(A′)` of Proposition 3 the action becomes `A(U₀) + ⟨A′, J⟩ + ½ ⟨A′, Δ₁ A′⟩ + V(A′)`
and the derivative of `V` is the sum of the terms (85)–(96). The parts: `Variation` ((84), (81)),
`RealForm` (`Δ_π` on the Landau gauge), `CurrentBound` ((85)–(86)), `CoarsePairing` ((87)–(89))
and `CoarseBound` ((137), (88)). This file holds the joint witnesses:

* `norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_cubeGaugeRegularSet_witness`,
  `exists_norm_fderiv_weightedWilsonActionC_toFun_fderiv_le_sq_flat_witness`,
  `exists_norm_fderiv_weightedWilsonActionC_toFun_fderiv_le_sq_curved_witness`.
-/

@[expose] public section

namespace LatticeGauge

section CurrentWitness

open scoped _root_.Matrix.Norms.L2Operator

/-- Joint witness of `norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_cubeGaugeRegularSet`
at a curved `SU(2)` background on `(ℤ/towerSize 2 16 1)²` (`ϱ = 56`, `m = 5`, `r = 2`, `B = 1`,
`L = 2`, `a = 1/8192`, `β = 1/100`, `τ = tr`). Exercises: (i) premise satisfiability, the numeric
margins checked in the proof; (iii) a plaquette holonomy `≠ 1`, in the same example. Not (ii). -/
theorem norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_cubeGaugeRegularSet_witness :
    ∃ (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 16 1)))
      (U : LatticeLink (Fin 2 → ZMod (towerSize 2 16 1)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      IsDomainSequence 2 16 1 1 56 Ω ∧ Ω 0 = Finset.univ ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      U ∈ cubeGaugeRegularSet (specialUnitarySubgroup (Fin 2))
          (isClosed_specialUnitarySubgroup (Fin 2)) 2 1 5 2 (1 / 8192) Ω 1 ∧
      U ∈ cubeGaugeRegularSet (specialUnitarySubgroup (Fin 2))
          (isClosed_specialUnitarySubgroup (Fin 2)) 2 1 12 2 (1 / 8192) Ω 1 ∧
      U ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) 2
        (fun _ ↦ 1 / 100) (fun _ ↦ 1 / 100) Ω 1 Set.univ ∧
      ∀ h : LatticeLink (Fin 2 → ZMod (towerSize 2 16 1)) (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
        ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) (traceCLM (Fin 2)) (fun _ ↦ 1) U) 0 h‖ ≤
          ‖traceCLM (Fin 2)‖ * (1 / 100) *
            ∑ l, (Multiscale.layerScale 2 1 Ω l.site ^ 3)⁻¹ * ‖h l‖ := by
  obtain ⟨Ω, U, hΩ, h0, -, -, hne, -, hcube, -, -, hD⟩ := cubeGaugeRegularSet_curved_witness
  refine ⟨Ω, U, hΩ, h0, hne, hcube 5 2, hcube 12 2, hD, fun h ↦ ?_⟩
  exact norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_cubeGaugeRegularSet hΩ h0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (traceCLM (Fin 2)) traceCLM_mul_comm ⟨hcube 5 2, hcube _ 2⟩ h

/-- Joint witness of the hypotheses of
`exists_norm_fderiv_weightedWilsonActionC_zero_apply_toFun_fderiv_sub_quadratic_le_sq` at the flat
background `W = 1`, `A = M₂(ℂ)`, `τ = tr`, `H = towerFlatVariationalH`, every rate condition for
every `ϱ ≥ ϱ₁`. Exercises: (i) premise satisfiability only; `N ≥ ν₁`, `ϱ ≥ ϱ₀`, `α ≤ α₀` are
covered by every `N`, every `ϱ ≥ ϱ₁` and every `α > 0`. Not (ii). Not (iii): the background is
flat. -/
theorem exists_norm_fderiv_weightedWilsonActionC_toFun_fderiv_le_sq_flat_witness {ι : Type*}
    [Fintype ι] [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    (∀ a b : Matrix (Fin 2) (Fin 2) ℂ, traceCLM (Fin 2) (a * b) = traceCLM (Fin 2) (b * a)) ∧
    ∃ B₀ > 0, ∃ δ₀ δ g ζ ν : ℝ, 0 ≤ δ ∧ 0 < g ∧ 0 < ζ ∧ 0 < ν ∧ ∃ ϱ₁ : ℝ, ∀ ϱ : ℝ, ϱ₁ ≤ ϱ →
      (Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) ∧ Real.log L / (ϱ - 1) ≤ g / 2 ∧
        2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) ∧
        Real.log L / (ϱ - 1) ≤ ζ / 2 ∧
        2 * Fintype.card ι * Real.log L ≤ ζ / 2 / 4 / 2 * (ϱ - 1) ∧
        ζ + ((Fintype.card ι : ℤ) - 4).natAbs * (Real.log L / (ϱ - 1)) ≤ δ ∧
        ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀ ∧
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) ∧
      ∀ (N K Mc : ℕ) [NeZero N],
      IsDomainSequence L N K Mc ϱ (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) ∧
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      (∀ α : ℝ, 0 < α →
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)) ∈
          domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
            (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ) ∧
      (∀ l, Multiscale.layerScale L K Ω l.site ≤
        (layerCurlScaling (Matrix (Fin 2) (Fin 2) ℂ) L K N Ω).weight l) ∧
      (∃ H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix (Fin 2) (Fin 2) ℂ) →L[ℂ]
          ScaledSup (layerCurlScaling (Matrix (Fin 2) (Fin 2) ℂ) L K N Ω),
        (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix (Fin 2) (Fin 2) ℂ)
          (j : Fin (K + 1)) (b : retainedBonds L N K Ω j),
          (towerBlockSumAverage contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                unitary (Matrix (Fin 2) (Fin 2) ℂ)) j
              (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : Matrix (Fin 2) (Fin 2) ℂ) +
            Complex.I • (towerBlockSumAverage contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                unitary (Matrix (Fin 2) (Fin 2) ℂ)) j
              (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 :
                Matrix (Fin 2) (Fin 2) ℂ) = w j b) ∧
        ‖H‖ ≤ B₀ ∧
        ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : Matrix (Fin 2) (Fin 2) ℂ)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
          ‖ScaledSup.toFun (H fun j b ↦ (Pi.single p w :
              (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → Matrix (Fin 2) (Fin 2) ℂ) ⟨j, b⟩)
              l‖ ≤
            B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (Multiscale.layerCorner L K Ω l.site)
              (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
                towerCorner L N K p.1 p.2.1.site
              else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
                (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
              ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) ∧
      ∀ a₃ : ℝ, 0 < a₃ →
        ‖(0 : ScaledSup (layerCurlScaling (Matrix (Fin 2) (Fin 2) ℂ) L K N Ω))‖ < a₃ := by
  obtain ⟨B₀, hB₀, δ₀, hδ₀, ϱ₁, Hw⟩ :=
    linearizingMap_structureNewCoordC_spec_flat_witness (ι := ι)
      (A := Matrix (Fin 2) (Fin 2) ℂ) hL
  obtain ⟨ϱ₂, H2⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := L) (δ := δ₀ / 4) (by linarith) ((Fintype.card ι : ℤ) - 4)
  obtain ⟨ϱ₃, H3⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := L) (δ := δ₀) hδ₀ ((Fintype.card ι : ℤ) + 3)
  have hn : (((Fintype.card ι : ℤ) + 3).natAbs : ℝ) = (Fintype.card ι : ℝ) + 3 := by
    have h : ((Fintype.card ι : ℤ) + 3).natAbs = Fintype.card ι + 3 := by omega
    rw [h]
    push_cast
    ring
  refine ⟨traceCLM_mul_comm, B₀, hB₀, δ₀, δ₀ / 4, δ₀ / 2, δ₀ / 4 / 2, δ₀ / 2, by linarith,
    by linarith, by linarith, by linarith, max ϱ₁ (max ϱ₂ ϱ₃), fun ϱ hϱ ↦ ⟨?_, ?_⟩⟩
  · have h1 := (Hw ϱ ((le_max_left _ _).trans hϱ)).1
    have h2 := H2 ϱ (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ)
    have h3 := H3 ϱ (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ)
    have hϱ1 : 0 ≤ ϱ - 1 := by linarith [h3.1]
    refine ⟨h1.1, h1.2.1, h1.2.2, h2.2.1, h2.2.2.1, h2.2.2.2.1, ?_, ?_⟩
    · rw [← hn]
      exact h3.2.2.2.1
    · exact h3.2.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) hϱ1)
  · intro N K Mc _
    obtain ⟨hdom, ⟨o, ho, ho'⟩, HH⟩ := (Hw ϱ ((le_max_left _ _).trans hϱ)).2 N K Mc
    refine ⟨hdom, fun Ω hΩ ↦ ?_⟩
    have h := HH Ω hΩ 0 le_rfl o ho ho'
    refine ⟨fun α hα ↦ one_mem_domainRegularSet _ (fun l ↦ plaquetteDivergence_one _ 1 l)
      (NeZero.pos L) Ω K Set.univ (fun _ _ ↦ hα) (fun _ _ ↦ hα), h.2.1,
      ⟨towerFlatVariationalH (Matrix (Fin 2) (Fin 2) ℂ) L K N Ω o, h.2.2.1, h.2.2.2.1,
        h.2.2.2.2⟩, fun a₃ ha₃ ↦ ?_⟩
    rw [_root_.norm_zero]
    exact ha₃

end CurrentWitness


section CurvedWitness

open Finset
open scoped _root_.Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Joint witness of the hypotheses of
`exists_norm_fderiv_weightedWilsonActionC_zero_apply_toFun_fderiv_sub_quadratic_le_sq` at a
curved background: `M₂(ℂ)`, `τ = tr`, depth `1`, `Ω j = univ`, the lift `H` of `H_π`, a
background with no plaquette of the plane `(μ₀, ν₀)` equal to `1`. Exercises: (i) premise
satisfiability, jointly, the regime hypotheses covered by every `N ≥ ν₂`, `ϱ ≥ ϱ₁`, `α > 0`;
(iii) the curvature, in the same example. Not (ii). Not shown: a retained row, a nonzero `H`, a
nonzero current. -/
theorem exists_norm_fderiv_weightedWilsonActionC_toFun_fderiv_le_sq_curved_witness {ι κ : Type*}
    [Fintype ι] [LinearOrder ι] [Finite κ] [DecidableEq κ] [Nonempty κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
        ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    (∀ a b : Matrix (Fin 2) (Fin 2) ℂ, traceCLM (Fin 2) (a * b) = traceCLM (Fin 2) (b * a)) ∧
    ∃ B₀ > 0, ∃ δ₀ δ g ζ ν : ℝ, 0 ≤ δ ∧ 0 < g ∧ 0 < ζ ∧ 0 < ν ∧ ∃ ν₂ : ℕ, ∃ ϱ₁ : ℝ,
      ∀ ϱ : ℝ, ϱ₁ ≤ ϱ →
      (Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) ∧ Real.log L / (ϱ - 1) ≤ g / 2 ∧
        2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) ∧
        Real.log L / (ϱ - 1) ≤ ζ / 2 ∧
        2 * Fintype.card ι * Real.log L ≤ ζ / 2 / 4 / 2 * (ϱ - 1) ∧
        ζ + ((Fintype.card ι : ℤ) - 4).natAbs * (Real.log L / (ϱ - 1)) ≤ δ ∧
        ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀ ∧
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) ∧
      ∀ (N : ℕ) [NeZero N], ν₂ ≤ N →
      IsDomainSequence L N 1 1 ϱ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) ∧
      ∀ α : ℝ, 0 < α → ∃ W : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
          unitary (Matrix (Fin 2) (Fin 2) ℂ),
        (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
        W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
          (fun _ ↦ α) (fun _ ↦ α) (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) 1
          Set.univ ∧
        ∃ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N 1)) ι)
            (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι) (Matrix (Fin 2) (Fin 2) ℂ),
          (∀ l, Multiscale.layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1))))
            l.site ≤ S.weight l) ∧
          ∃ H : ((j : Fin (1 + 1)) → retainedBonds L N 1
              (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) j →
              Matrix (Fin 2) (Fin 2) ℂ) →L[ℂ] ScaledSup S,
            (∀ (w : (j : Fin (1 + 1)) → retainedBonds L N 1
                (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) j →
                Matrix (Fin 2) (Fin 2) ℂ) (j : Fin (1 + 1))
              (c : retainedBonds L N 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) j),
              (towerBlockSumAverage contourFamily W j
                  (fun l ↦ realPart (ScaledSup.toFun (H w) l)) c.1 : Matrix (Fin 2) (Fin 2) ℂ) +
                Complex.I • (towerBlockSumAverage contourFamily W j
                  (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) c.1 :
                    Matrix (Fin 2) (Fin 2) ℂ) = w j c) ∧
            ‖H‖ ≤ B₀ ∧
            ∀ (p : Σ j : Fin (1 + 1), retainedBonds L N 1
                (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) j)
              (w : Matrix (Fin 2) (Fin 2) ℂ) (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι),
              ‖ScaledSup.toFun (H fun j c ↦ (Pi.single p w : (Σ j : Fin (1 + 1), retainedBonds L N 1
                  (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) j) →
                  Matrix (Fin 2) (Fin 2) ℂ) ⟨j, c⟩) l‖ ≤
                B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
                    fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1
                    (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1))))
                  (Multiscale.layerCorner L 1
                    (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) l.site)
                  (if Multiscale.layer 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1))))
                      (towerCorner L N 1 p.1 p.2.1.site) = 1 - p.1 then
                    towerCorner L N 1 p.1 p.2.1.site
                  else towerCorner L N 1 p.1 p.2.1.site + (L ^ (1 - (p.1 : ℕ))) •
                    (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N 1))))) *
                  ((L : ℝ) ^ (1 - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  have : Nonempty ι := ⟨μ₀⟩
  have : Fintype κ := Fintype.ofFinite κ
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  refine (Multiscale.exists_retainedLift_pullbackGauge_chart_premises_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ _ _ ↦ rfl)).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦ h.elim fun η₀ h ↦
      h.elim fun η₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦ h.elim fun ϱs h ↦
        h.elim fun νs H ↦ ?_
  have hμ := H.1
  have hB₀ := H.2.1
  have hB₁ := H.2.2.1
  have hη₀ := H.2.2.2.1
  have hη₁ := H.2.2.2.2.1
  have hεs := H.2.2.2.2.2.1
  have hεJs := H.2.2.2.2.2.2.1
  have hδ₀ : 0 < μ / 8 / 32 := by positivity
  obtain ⟨ϱ₂, H2⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := L) (δ := μ / 8 / 32 / 2) (by positivity)
    ((Fintype.card ι : ℤ) - 4)
  obtain ⟨ϱ₃, H3⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := L) (δ := μ / 8 / 32) hδ₀ ((Fintype.card ι : ℤ) + 3)
  have hn : (((Fintype.card ι : ℤ) + 3).natAbs : ℝ) = (Fintype.card ι : ℝ) + 3 := by
    have h : ((Fintype.card ι : ℤ) + 3).natAbs = Fintype.card ι + 3 := by omega
    rw [h]
    push_cast
    ring
  refine ⟨traceCLM_mul_comm, η₀ + η₁ * εJs + (B₀ + B₁ * εJs) + 1, by positivity, μ / 8 / 32,
    μ / 8 / 32 / 2, μ / 8 / 32 / 4, μ / 8 / 32 / 2 / 2, μ / 8 / 32 / 2, by positivity,
    by positivity, by positivity, by positivity, νs,
    max (max ϱs (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32)))
      (max ϱ₂ ϱ₃), fun ϱ hϱ ↦ ⟨?_, fun N _ hN ↦ ⟨?_, fun α hα ↦ ?_⟩⟩⟩
  · have hr := Multiscale.div_sub_one_le_rates_of_two_add_le (Nat.cast_nonneg (Fintype.card ι))
      (Real.log_nonneg hL1r) hδ₀ (((le_max_right _ _).trans (le_max_left _ _)).trans hϱ)
    have h2 := H2 ϱ (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ)
    have h3 := H3 ϱ (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ)
    have hϱ1 : 0 ≤ ϱ - 1 := by linarith [h3.1]
    refine ⟨hr.1, hr.2.1, hr.2.2, h2.2.1, h2.2.2.1, h2.2.2.2.1, ?_, ?_⟩
    · rw [← hn]
      exact h3.2.2.2.1
    · exact h3.2.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) hϱ1)
  · exact ⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hm0 : 0 < min (min εs εJs) (min (α / (2 * ((Fintype.card ι : ℝ) + 1))) 1) :=
    lt_min (lt_min hεs hεJs) (lt_min (by positivity) one_pos)
  obtain ⟨W, ε, εJ, hε, hεm, hJ0, hJm, hW, hJ, hcurv⟩ :=
    Multiscale.exists_curved_plaquette_current_const_univ (n := towerSize L N 1) (L := L) hμν hm0
      (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
  have hε1 : ε ≤ α / (2 * ((Fintype.card ι : ℝ) + 1)) :=
    hεm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ 1 := hεm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hJ1 : εJ ≤ α / (2 * ((Fintype.card ι : ℝ) + 1)) :=
    hJm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hls : ∀ x : ι → ZMod (towerSize L N 1),
      Multiscale.layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) x = L :=
    fun x ↦ by rw [Multiscale.layerScale, Multiscale.layer_const_univ, pow_one]
  have hpos : (0 : ℝ) < 2 * ((Fintype.card ι : ℝ) + 1) := by positivity
  have hsum : εJ + Fintype.card ι * ε < α := by
    have h1 := (le_div_iff₀ hpos).1 hε1
    have h2 := (le_div_iff₀ hpos).1 hJ1
    have h3 : 0 ≤ (Fintype.card ι : ℝ) * εJ := mul_nonneg hd0 hJ0
    nlinarith
  have hεα : ε < α := by
    have h1 := (le_div_iff₀ hpos).1 hε1
    have h3 : 0 ≤ (Fintype.card ι : ℝ) * ε := mul_nonneg hd0 hε.le
    nlinarith
  have hmem : W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) 1
      Set.univ := by
    refine mem_domainRegularSet_of_forall fun j hj ↦ ⟨fun p _ _ ↦ ?_, fun l _ _ ↦ ?_⟩
    · have hsp : (L : ℝ)⁻¹ ≤ levelSpacing L j := by
        unfold levelSpacing
        exact inv_anti₀ (pow_pos hLr j) ((pow_le_pow_right₀ hL1r hj).trans_eq (pow_one _))
      have hsp2 := pow_le_pow_left₀ (inv_nonneg.2 hLr.le) hsp 2
      calc ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε * (L : ℝ)⁻¹ ^ 2 := by
            refine (hW p).trans_eq ?_
            rw [hls, div_eq_mul_inv, inv_pow]
        _ < α * (L : ℝ)⁻¹ ^ 2 :=
            mul_lt_mul_of_pos_right hεα (by positivity)
        _ ≤ α * levelSpacing L j ^ 2 := mul_le_mul_of_nonneg_left hsp2 hα.le
    · have hsp : (L : ℝ)⁻¹ ≤ levelSpacing L j := by
        unfold levelSpacing
        exact inv_anti₀ (pow_pos hLr j) ((pow_le_pow_right₀ hL1r hj).trans_eq (pow_one _))
      have hsp3 := pow_le_pow_left₀ (inv_nonneg.2 hLr.le) hsp 3
      have hstap : ∀ ν (b : Bool), ‖((pathHolonomy (Pi.single · 1) W l.site
          (stapleWord l.dir ν b) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / (L : ℝ) ^ 2 := fun ν b ↦
        norm_pathHolonomy_stapleWord_sub_one_le (Pi.single · 1) W l.site l.dir ν (by positivity)
          (fun p _ ↦ (hW p).trans_eq (by rw [hls])) b
      have hd := norm_plaquetteDivergence_sub_le (e := (Pi.single · 1)) one_pos W l hstap
      have hcur := (hJ l).trans_eq (by rw [hls] :
        εJ / Multiscale.layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1))))
          l.site ^ 3 = εJ / (L : ℝ) ^ 3)
      have h1 := norm_sub_norm_le (plaquetteDivergence (Pi.single · 1) 1 W l)
        (Complex.I • ((1 : ℝ) ^ 2 • current (Pi.single · 1)
          (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 1 W l))
      rw [norm_smul, Complex.norm_I, one_mul, one_pow, one_smul] at h1
      rw [one_pow, one_smul, inv_one, one_mul] at hd
      have hL3 : 0 < (L : ℝ) ^ 3 := by positivity
      have hq : (ε / (L : ℝ) ^ 2) ^ 2 ≤ ε / (L : ℝ) ^ 3 := by
        rw [div_pow, ← pow_mul]
        have hL43 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ (2 * 2) := pow_le_pow_right₀ hL1r (by norm_num)
        calc ε ^ 2 / (L : ℝ) ^ (2 * 2) ≤ ε / (L : ℝ) ^ (2 * 2) :=
              div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          _ ≤ ε / (L : ℝ) ^ 3 := div_le_div_of_nonneg_left hε.le hL3 hL43
      have hpd : ‖plaquetteDivergence (Pi.single · 1) 1 W l‖ ≤ (εJ + Fintype.card ι * ε) *
          (L : ℝ)⁻¹ ^ 3 := by
        have e3 : (εJ + Fintype.card ι * ε) * (L : ℝ)⁻¹ ^ 3 =
            εJ / (L : ℝ) ^ 3 + Fintype.card ι * (ε / (L : ℝ) ^ 3) := by
          rw [inv_pow]
          ring
        rw [e3]
        have h4 : (Fintype.card ι : ℝ) * (ε / (L : ℝ) ^ 2) ^ 2 ≤
            Fintype.card ι * (ε / (L : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hq hd0
        linarith
      calc ‖plaquetteDivergence (Pi.single · 1) 1 W l‖ ≤ (εJ + Fintype.card ι * ε) *
            (L : ℝ)⁻¹ ^ 3 := hpd
        _ < α * (L : ℝ)⁻¹ ^ 3 := mul_lt_mul_of_pos_right hsum (by positivity)
        _ ≤ α * levelSpacing L j ^ 3 := mul_le_mul_of_nonneg_left hsp3 hα.le
  have hΩ : IsDomainSequence L N 1 1 ϱ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) :=
    ⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  obtain hC := H.2.2.2.2.2.2.2 N 1 1 hN ϱ _ hΩ ((le_max_left _ _).trans
    ((le_max_left _ _).trans hϱ)) W ε hε.le (hεm.trans ((min_le_left _ _).trans
      (min_le_left _ _))) hW εJ hJ0 (hJm.trans ((min_le_left _ _).trans (min_le_right _ _))) hJ
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    ⟨fun l ↦ Multiscale.layerScale L 1 (fun _ ↦ univ) l.site,
      fun l ↦ Multiscale.layerScale_pos hL0 _, fun _ ↦ 0, fun _ ↦ le_rfl, 0⟩
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hBk : B₀ + B₁ * εJ ≤ η₀ + η₁ * εJs + (B₀ + B₁ * εJs) + 1 := by
    have : B₁ * εJ ≤ B₁ * εJs :=
      mul_le_mul_of_nonneg_left (hJm.trans ((min_le_left _ _).trans (min_le_right _ _))) hB₁
    nlinarith
  have hηk : η₀ + η₁ * εJ ≤ η₀ + η₁ * εJs + (B₀ + B₁ * εJs) + 1 := by
    have : η₁ * εJ ≤ η₁ * εJs :=
      mul_le_mul_of_nonneg_left (hJm.trans ((min_le_left _ _).trans (min_le_right _ _))) hη₁
    nlinarith
  exact ⟨W, hcurv, hmem, ⟨fun l ↦ Multiscale.layerScale L 1 (fun _ ↦ univ) l.site,
      fun l ↦ Multiscale.layerScale_pos hL0 _, fun _ ↦ 0, fun _ ↦ le_rfl, 0⟩, fun _ ↦ le_rfl, _,
    hC.1, hC.2.2.1.trans hηk,
    fun p w l ↦ (hC.2.2.2 p w l).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBk (Real.exp_pos _).le) (inv_nonneg.2 (pow_nonneg hLr.le _)))
      (norm_nonneg w))⟩

end CurvedWitness

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_cubeGaugeRegularSet_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_cubeGaugeRegularSet_witness

/-- info:
'LatticeGauge.exists_norm_fderiv_weightedWilsonActionC_toFun_fderiv_le_sq_flat_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_fderiv_weightedWilsonActionC_toFun_fderiv_le_sq_flat_witness

/-- info:
'LatticeGauge.exists_norm_fderiv_weightedWilsonActionC_toFun_fderiv_le_sq_curved_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_fderiv_weightedWilsonActionC_toFun_fderiv_le_sq_curved_witness

end LatticeGauge
