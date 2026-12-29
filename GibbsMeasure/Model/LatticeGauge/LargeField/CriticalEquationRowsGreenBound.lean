/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsGreenAlgebra
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsOperator
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationReal
public import GibbsMeasure.Mathlib.LinearAlgebra.BilinearMap.ConstrainedInversePerturb
public import GibbsMeasure.Mathlib.Analysis.Complex.SelfAdjointIdentity

/-!
# The operator `𝔊` of CMP 102 (111) at the rows in the norms (115) and (97)

T. Bałaban, CMP 102 (1985), 277, (99)–(111), (117); CMP 99 (1985), 389, Theorem 3.13: at the rows
`G x = (Qb v(x), R D⋆ v(x))` the form `β` of (99) is `β₀ - ξ`, `β₀` inverted by the lift `𝔊₀` of the
doubly constrained Green matrix of the pulled form and `ξ` the current part, of norm `O(α)`; the
operator `𝔊` of (111) is bounded by `2 C₀` (the Neumann bound).

* `fderiv_weightedWilsonActionC_zero_star`: the current pairing `J = 𝒜′(0)` is real;
* `exists_norm_currentMultiplier_le_of_rows`: the multiplier from the current is `O(α)`;
* `exists_currentSecondJet_trace_and_norm_le_of_rows`: `ξ` is the trace pairing with an operator
  `Ξ_S` of norm `O(α)` into `|·|_(-3)`;
* `exists_constrainedGreen_lift_norm_le_of_rows`: `𝔊₀` inverts `β₀`, `‖𝔊₀‖ ≤ C₀`;
* `exists_norm_le_of_forall_mem_ker_and_forall_apply_eq_of_rows`: `‖𝔊‖ ≤ 2 C₀`.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **The current pairing is real**: at a unitary background and for a trace with
`τ (a⋆) = conj (τ a)`, the derivative `J = 𝒜′(0)` of the holomorphic Wilson action at unit weights
has `J (Z⋆) = conj (J Z)` (`weightedWilsonActionC_unitary_star`,
`fderiv_star_apply_of_eventually`). -/
theorem fderiv_weightedWilsonActionC_zero_star {X : Type*} [AddCommGroup X] [Fintype X]
    (e : ι → X) (τ : A →L[ℂ] ℂ) (hτ : ∀ x, τ (star x) = starRingEnd ℂ (τ x))
    (W : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A) :
    fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) 0 (star Z) =
      starRingEnd ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) 0 Z) :=
  fderiv_star_apply_of_eventually (star_zero _)
    (analyticAt_weightedWilsonActionC e τ (fun _ ↦ 1) W 0).differentiableAt
    (Filter.Eventually.of_forall fun z ↦
      weightedWilsonActionC_unitary_star e τ hτ (fun _ ↦ 1) (fun _ ↦ map_one _) W z) Z

/-- The norm of a scaled field read in an equal scaling. -/
theorem norm_eq_norm_ofFun_toFun_of_eq {X P V : Type*} [Fintype X] [Fintype P]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {S S' : ScaledSupData ℂ X P V} (h : S = S')
    (z : ScaledSup S) : ‖z‖ = ‖ScaledSup.ofFun S' (ScaledSup.toFun z)‖ := by
  subst h
  rfl

/-- A linear map of the field spaces gives a continuous linear map of scaled spaces with the same
action on the fields (finite dimension). -/
theorem exists_clm_toFun_eq_of_linearMap {X P₁ P₂ V : Type*} [Fintype X] [Fintype P₁]
    [Fintype P₂] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (S : ScaledSupData ℂ X P₁ V) (Y : ScaledSupData ℂ X P₂ V) (f : (X → V) →ₗ[ℂ] (X → V)) :
    ∃ g : ScaledSup Y →L[ℂ] ScaledSup S, ∀ v, ScaledSup.toFun (g v) = f (ScaledSup.toFun v) :=
  ⟨LinearMap.toContinuousLinearMap ((ScaledSup.equiv S).symm.toLinearEquiv.toLinearMap ∘ₗ f ∘ₗ
    (ScaledSup.equiv Y).toLinearEquiv.toLinearMap), fun _ ↦ rfl⟩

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
/-- **The multiplier from the current at the rows is of class `O(α)`** (T. Bałaban, CMP 102 (1985),
277, (28), (79); CMP 99 (1985), 389, (3.134)): there are `M₁ ≥ 0` and thresholds such that at every
background of the class (14) at `0 ≤ α ≤ α_*` the multiplier
`φ_{(c, i)} = ∑_{p ↦ c} Re J (H δ_p b_i)` of the second jets satisfies
`‖φ_{(c, i)}‖ ≤ α M₁ L^{d j(c)} / L^{4 j(c)}`. Proof: the current columns through `H`
(`norm_fderiv_weightedWilsonActionC_zero_apply_toFun_single_le_of_mem_domainRegularSet`) and
`norm_le_of_norm_apply_toFun_single_le`, as in
`exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows`. -/
theorem exists_norm_currentMultiplier_le_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ M₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ M₁ ∧ 0 < αs ∧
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
        let Act := weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → κ → ℂ,
          (∀ c i, φm c i = ((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            if retainedLevelBond hΩ s.1 s.2 = c then (fderiv ℂ Act 0 (ScaledSup.toFun (H fun j c' ↦
              (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
                ⟨j, c'⟩))).re else 0 : ℝ) : ℂ)) →
          ∀ c i, ‖φm c i‖ ≤ α * M₁ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
            ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) := by
  have hL1 : 1 ≤ L := by omega
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun _η₀ h ↦ h.elim fun _η₁ h ↦ h.elim fun _C₂ h ↦ h.elim fun _C h ↦ h.elim fun _rc h ↦
        h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦ h.elim fun νc HC ↦ ?_
  obtain ⟨hμ, hB₀, hB₁, -, -, -, -, -, hεc, hεJc, HC⟩ := HC
  -- the constants
  have hδ₀0 : 0 < μ / 8 / 32 := div_pos (div_pos hμ (by norm_num)) (by norm_num)
  have hS0 : 0 ≤ layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) :=
    layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2)
  have hsb : 0 ≤ ∑ i, ‖(b i : A)‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (b i : A)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ *
      (B₀ + B₁ * εJc) * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) * ∑ i, ‖(b i : A)‖ := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by
    rw [hM₁]
    have h1 : 0 ≤ B₀ + B₁ * εJc := add_nonneg hB₀ (mul_nonneg hB₁ hεJc.le)
    have h2 : 0 ≤ ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * (B₀ + B₁ * εJc) *
        Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) h1) (Nat.cast_nonneg _))
        (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg h2 hS0) hsb
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd1 : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  refine ⟨M₁, min εc (min 1 (εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)))),
    max ϱc (2 + (2 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
        8 * Fintype.card ι * Real.log L) / (μ / 8 / 32)), νc, hM₁0,
    lt_min hεc (lt_min one_pos (div_pos hεJc hd1)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Act H φm hφm
  -- the regime
  have hαc : α ≤ εc := hαα.trans (min_le_left _ _)
  have hαone : α ≤ 1 := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαJ : α ≤ εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)) :=
    hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱc : ϱc ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ3 : 2 + (2 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
      8 * Fintype.card ι * Real.log L) / (μ / 8 / 32) ≤ ϱ := (le_max_right _ _).trans hϱ
  have hNc : νc ≤ N := hN
  -- the background: plaquettes and current (as in
  -- `exists_linearizingMap_landau_covariantGrad_of_mem_domainRegularSet`)
  have hCπ0 : 0 < ‖proj‖ + 1 := by positivity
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
  have hsp := HC N K Mc hNc ϱ Ω hΩ hϱc W α hα hαc hWp _ hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hS
  -- the separation conditions of the current bound through `H`
  have hX0 : 0 ≤ ((Fintype.card ι : ℝ) + 3) * Real.log L := mul_nonneg (by positivity) hlog
  have hY0 : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hq0 : 0 ≤ (2 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
      8 * Fintype.card ι * Real.log L) / (μ / 8 / 32) := by
    refine div_nonneg ?_ hδ₀0.le
    linarith
  have ht : 0 < ϱ - 1 := by linarith
  have hXY : 2 * ((Fintype.card ι : ℝ) + 3) * Real.log L + 8 * Fintype.card ι * Real.log L ≤
      (ϱ - 2) * (μ / 8 / 32) := (div_le_iff₀ hδ₀0).1 (by linarith)
  have hmono : (ϱ - 2) * (μ / 8 / 32) ≤ (ϱ - 1) * (μ / 8 / 32) :=
    mul_le_mul_of_nonneg_right (by linarith) hδ₀0.le
  have hνδ : μ / 8 / 32 / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤
      μ / 8 / 32 := by
    have h1 : ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 32 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ ht]
      have e : μ / 8 / 32 / 2 * (ϱ - 1) = (ϱ - 1) * (μ / 8 / 32) / 2 := by ring
      rw [e]
      linarith
    linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 32 / 2 / 2 * (ϱ - 1) := by
    have e : μ / 8 / 32 / 2 / 2 * (ϱ - 1) = (ϱ - 1) * (μ / 8 / 32) / 4 := by ring
    rw [e]
    linarith
  have hϱ1 : 1 < ϱ := by linarith
  -- the columns of the current through `H`
  have hB₀' : 0 ≤ B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) :=
    add_nonneg hB₀ (mul_nonneg hB₁ hεJ0)
  have hcol := fun p w ↦
    norm_fderiv_weightedWilsonActionC_zero_apply_toFun_single_le_of_mem_domainRegularSet hΩ hϱ1
      S H hB₀' hsp.2.2.2.1 (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun x y ↦ htr x y) hα (fun _ _ ↦ le_rfl) hW (half_pos hδ₀0) hνδ hcond p w
  -- the multiplier from the current: its class and its reality
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * α *
      (B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))) * Fintype.card ι *
        (L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hα) hB₀')
      (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) hS0
  have hcol' : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A),
      ‖fderiv ℂ Act 0 (ScaledSup.toFun (H fun j c ↦
        (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
      M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖w‖ := fun p w ↦ by
    rw [hM]
    exact hcol p w
  have hclass : ∀ c i, ‖φm c i‖ ≤ (M * ∑ i', ‖(b i' : A)‖) *
      (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) :=
    fun c i ↦ by
      rw [hφm]
      exact norm_le_of_norm_apply_toFun_single_le b hΩ S H (fderiv ℂ Act 0) hM0 hcol' c i
  have hεJ : B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) ≤ B₀ + B₁ * εJc :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hJc hB₁)
  have hrest : 0 ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ (Fintype.card ι + 3) *
      layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) * ∑ i', ‖(b i' : A)‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      hS0) hsb
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεJ
    (norm_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))) hrest
  have h3 := mul_le_mul_of_nonneg_left h2 hα
  have h1 : M * ∑ i', ‖(b i' : A)‖ ≤ α * M₁ := by
    rw [hM, hM₁]
    calc _ = α * (‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ *
          (B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))) *
          ((Fintype.card ι : ℝ) * (L : ℝ) ^ (Fintype.card ι + 3) *
            layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) * ∑ i', ‖(b i' : A)‖)) := by
          ring
      _ ≤ α * (‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * (B₀ + B₁ * εJc) *
          ((Fintype.card ι : ℝ) * (L : ℝ) ^ (Fintype.card ι + 3) *
            layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2) * ∑ i', ‖(b i' : A)‖)) := h3
      _ = _ := by ring
  intro c i
  have hX : 0 ≤ ((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 :=
    by positivity
  exact (hclass c i).trans (mul_le_mul_of_nonneg_right h1 hX)

open scoped Matrix.Norms.L2Operator in
/-- **The current part of the form `β` of CMP 102 (99) at the rows is the trace pairing with an
operator of norm `O(α)` into `|·|_(-3)`** (T. Bałaban, CMP 102 (1985), 277, (79), (99);
CMP 99 (1985), 389, (3.134)–(3.137)): there are `K₀ ≥ 0` and thresholds such that at every
background of the class (14) at `0 ≤ α ≤ α_*`, on the space `S` of (43),
`½ J (H (Φ″(0)(x, δ) + Φ″(0)(δ, x))) = ∑_l τ (δ(l) (Ξ_S x)(l))` for a linear `Ξ_S` with
`|Ξ_S x|_(-3) ≤ α K₀ ‖x‖`. Proof: the reality of `J (H δ_p b_i)` (`H` real, the action real), the
bilinear identity `exists_apply_toFun_secondJet_eq_dotProduct_of_layer`, the class of the multiplier
`exists_norm_currentMultiplier_le_of_rows`, the sup form and the symmetry of `Ξ`
(`exists_towerLevelLineSum_rows_of_plaquette`) and
`exists_sum_trace_mul_eq_and_norm_le_of_supForm`. -/
theorem exists_currentSecondJet_trace_and_norm_le_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ K₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₀ ∧ 0 < αs ∧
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
        let Act := weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
          ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
            (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
            (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
        ∃ Ξs : ScaledSup S →ₗ[ℂ] ScaledSup Y₃,
          (∀ δ x : ScaledSup S, ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
            (ScaledSup.toFun δ l * ScaledSup.toFun (Ξs x) l) =
              (1 / 2 : ℂ) * fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
                fderiv ℂ (fderiv ℂ Φ) 0 δ x)))) ∧
          ∀ x, ‖Ξs x‖ ≤ α * K₀ * ‖x‖ := by
  have hL1 : 1 ≤ L := by omega
  obtain ⟨M₁, αs₁, ϱs₁, νs₁, hM₁, hαs₁, HR⟩ := exists_norm_currentMultiplier_le_of_rows b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨α₀, hα₀, ν₂, H2⟩ :=
    exists_apply_toFun_secondJet_eq_dotProduct_of_layer (ι := ι) (A := A) b (by omega : 2 ≤ L)
  obtain ⟨_KQ, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha
  obtain ⟨α₁, ϱ₁, ν₁, hα₁, H7q⟩ := H7 1 one_pos
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (∑ c', ‖LinearMap.toContinuousLinearMap
      (b.ofSelfAdjoint.coord c')‖) ^ 2 * Fintype.card κ * (L * (√(Fintype.card κ) * (CΞ * M₁))) *
        (∑ c, ‖(b c : A)‖ ^ 2) := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by
    rw [hK₀]
    have : 0 ≤ ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  refine ⟨K₀, min αs₁ (min α₀ α₁), max ϱs₁ (max (2 * (Fintype.card ι + 1) * L)
      (max ϱ₁ (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L))), max νs₁ (max ν₂ ν₁), hK₀0,
    lt_min hαs₁ (lt_min hα₀ hα₁),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Act T H Y₃
  have hα₁' : α ≤ αs₁ := hαα.trans (min_le_left _ _)
  have hα₀' : α ≤ α₀ := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα1' : α ≤ α₁ := hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱs₁ : ϱs₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : 2 * (Fintype.card ι + 1) * L ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ₁ : ϱ₁ ≤ ϱ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hϱ
  have hϱR : 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L ≤ ϱ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hϱ
  have hNs₁ : νs₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : ν₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN₁ : ν₁ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hWα : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L K Ω p.site ^ 2 := fun p ↦
    (hWp p).trans (div_le_div_of_nonneg_right hα1' (sq_nonneg _))
  -- the multiplier from the current, its class and its reality
  obtain ⟨φm, hφm⟩ : ∃ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → κ → ℂ,
      ∀ c i, φm c i = ((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        if retainedLevelBond hΩ s.1 s.2 = c then (fderiv ℂ Act 0 (ScaledSup.toFun (H fun j c' ↦
          (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
            ⟨j, c'⟩))).re else 0 : ℝ) : ℂ) := ⟨_, fun _ _ ↦ rfl⟩
  have hreal : ∀ c i, star (φm c i) = φm c i := fun c i ↦ by
    rw [hφm]
    exact Complex.conj_ofReal _
  have hclass := HR N K Mc hNs₁ ϱ Ω hΩ hϱs₁ W α hα hα₁' hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S hS φm hφm
  -- the second-jet matrix: its sup form, Hermitian and real, hence symmetric
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) := ⟨_, rfl⟩
  have Hc := H7q N K K Ω hΩ.isMultiscaleGeometry le_rfl hN₁ ϱ hϱ₁ hΩ.separated_of_one_le
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W hWα Qb hQb
  have hsup := Hc.2.2.2.2.1 φm (α * M₁) (mul_nonneg hα hM₁) hclass
  have hherm := Hc.2.2.2.2.2 φm hreal
  rw [← hΞ] at hsup hherm
  have hreal' : ∀ c i, starRingEnd ℂ (φm c i) = φm c i := fun c i ↦ hreal c i
  have hΞr : Ξ.map (starRingEnd ℂ) = Ξ := by
    rw [hΞ]
    ext p q
    simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, hreal', Complex.conj_ofReal]
  have hΞs := hherm.isSymm_of_map_starRingEnd hΞr
  have hsw : ∀ u v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      u ⬝ᵥ (Ξ *ᵥ v) = v ⬝ᵥ (Ξ *ᵥ u) := fun u v ↦ by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hΞs.eq]
  -- the current columns through `H` are real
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
  have hHs : ∀ w, ScaledSup.toFun (H (star w)) = star (ScaledSup.toFun (H w)) :=
    toFun_retainedLift_star S b (retainedBonds L N K Ω) hH₀r
  have hτs : ∀ u : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star u) =
      starRingEnd ℂ ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) u) := fun u ↦
    map_star_of_forall_mul_star_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) u
  have hJr : ∀ (s : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (i : κ),
      (fderiv ℂ Act 0 (ScaledSup.toFun (H fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          ⟨j, c'⟩))).im = 0 := fun s i ↦ by
    have hy : star (fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c'⟩) =
        fun j c' ↦ (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          ⟨j, c'⟩ := by
      funext j c'
      simp only [Pi.star_apply, Pi.single_apply]
      split_ifs <;> simp only [selfAdjoint.star_val_eq, star_zero]
    have h1 := fderiv_weightedWilsonActionC_zero_star (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) hτs W (ScaledSup.toFun (H fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c'⟩))
    rw [← hHs, hy] at h1
    exact Complex.conj_eq_iff_im.1 h1.symm
  -- the bilinear identity and the operator `Ξ_S`
  have hid := H2 N K Mc hN₂ ϱ Ω hΩ hϱ2 W α hα hα₀' hWp S H (fderiv ℂ Act 0) hJr φm hφm Ξ hΞ
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦ by
    rw [hS]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  obtain ⟨ξL, hξL⟩ : ∃ ξL : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ, ∀ δ x, ξL δ x =
      (1 / 2 : ℂ) * fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x))) :=
    ⟨LinearMap.mk₂ ℂ (fun δ x ↦ (1 / 2 : ℂ) * fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
      (fun m₁ m₂ n ↦ by simp only [map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring)
      (fun m n₁ n₂ ↦ by simp only [map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring),
      fun _ _ ↦ rfl⟩
  have hT : ∀ z, T z = ScaledSup.toFun z := fun _ ↦ rfl
  have hid' : ∀ x δ : ScaledSup S,
      fderiv ℂ Act 0 (ScaledSup.toFun (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ))) =
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) := hid
  have hξ : ∀ δ x, ξL δ x = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) := by
    intro δ x
    rw [hξL]
    simp only [map_add, hT, ScaledSup.toFun_add]
    rw [hid' x δ, hsw (fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2),
      hid' δ x]
    ring
  obtain ⟨Ξs, h1, h2⟩ := exists_sum_trace_mul_eq_and_norm_le_of_supForm b τ htr hb
    hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le (Nat.cast_nonneg _) hϱR
    (mul_nonneg hCΞ (mul_nonneg hα hM₁)) Ξ (fun p q ↦ hΞs.apply p q) hsup S hSw ξL hξ
  refine ⟨Ξs, fun δ x ↦ (h1 δ x).trans (hξL δ x), fun x ↦ (h2 x).trans (le_of_eq ?_)⟩
  rw [hK₀]
  ring


open scoped Matrix.Norms.L2Operator in
/-- **The lift `𝔊₀` of the doubly constrained Green matrix at the rows inverts `β₀` and is bounded**
(T. Bałaban, CMP 102 (1985), 277, (99)–(111) without the current part; CMP 99 (1985), 389,
Theorem 3.13 for `𝔊₀`): there are `C ≥ 0` and thresholds, chosen before the volume, such that at
every background of the class (14) at `0 ≤ α ≤ α_*` some `𝔊₀` from `|·|_(-3)` to the space of (43)
has `G (𝔊₀ w) = 0`, `β₀(δ, 𝔊₀ w) = ∑_l τ (δ(l) w(l))` on `ker G`, `β₀` nondegenerate on `ker G`,
and `‖𝔊₀ w‖ ≤ C |w|_(-3)`; `β₀(δ, x) = ½ (P(x, δ) + P(δ, x))`. Proof:
`exists_constrainedGreen_lift_spec_of_plaquette` and
`exists_norm_ofFun_toLin_pullbackGauge_constrainedGreen_le` at `k = K`. -/
theorem exists_constrainedGreen_lift_norm_le_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < αs ∧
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
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          ∃ 𝔊₀ : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊₀ w) = 0) ∧
            (∀ δ, G δ = 0 → ∀ w, (1 / 2 : ℂ) * (P (T (𝔊₀ w)) (T δ) + P (T δ) (T (𝔊₀ w))) =
              ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
                (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
            (∀ x, G x = 0 → (∀ δ, G δ = 0 → (1 / 2 : ℂ) * (P (T x) (T δ) + P (T δ) (T x)) = 0) →
              x = 0) ∧
            ∀ w, ‖𝔊₀ w‖ ≤ C * ‖w‖ := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H3⟩ := exists_constrainedGreen_lift_spec_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨C₀, C₁, εs, εJs, ϱc, νc, hC₀, hC₁, hεs, hεJs, H5⟩ :=
    exists_norm_ofFun_toLin_pullbackGauge_constrainedGreen_le b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = C₀ + C₁ * εJs := ⟨_, rfl⟩
  have hC : 0 ≤ C := hCdef ▸ add_nonneg hC₀ (mul_nonneg hC₁ hεJs.le)
  have hd1 : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  refine ⟨C, min (min ε₁ εs) (min 1 (εJs / ((‖proj‖ + 1) * (1 + Fintype.card ι)))),
    max ϱ₀ ϱc, max ν₀ νc, hC, lt_min (lt_min hε₁ hεs) (lt_min one_pos (div_pos hεJs hd1)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ _ S hS ↦ ?_⟩
  intro P hP T G hGdef Y₃
  have hL1 : 1 ≤ L := by omega
  have hαε₁ : α ≤ ε₁ := hαα.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαεs : α ≤ εs := hαα.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hαone : α ≤ 1 := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαJ : α ≤ εJs / ((‖proj‖ + 1) * (1 + Fintype.card ι)) :=
    hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱc : ϱc ≤ ϱ := (le_max_right _ _).trans hϱ
  have hN₀ : ν₀ ≤ N := (le_max_left _ _).trans hN
  have hNc : νc ≤ N := (le_max_right _ _).trans hN
  have hCπ0 : 0 < ‖proj‖ + 1 := by positivity
  have hεJ0 : 0 ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) := by positivity
  have hJc : (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤ εJs := by
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι := by
      simpa using mul_le_mul_of_nonneg_left hαone hd
    have h1 : α * (1 + Fintype.card ι * α) ≤ α * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (by linarith) hα
    have h2 : α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) ≤ εJs := (le_div_iff₀ hd1).1 hαJ
    calc (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))
        ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι)) := mul_le_mul_of_nonneg_left h1 hCπ0.le
      _ = α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) := by ring
      _ ≤ εJs := h2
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
  have hW₁ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L K Ω p.site ^ 2 := fun p ↦
    (hWp p).trans (div_le_div_of_nonneg_right hαε₁ (sq_nonneg _))
  have hCC : C₀ + C₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) ≤ C := by
    rw [hCdef]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hJc hC₁)
  refine (exists_clm_toFun_eq_of_linearMap S Y₃ (Matrix.toLin (levelComplexBasis b K)
    (levelComplexBasis b K) (((1 - Matrix.constrainedMinimizer
                (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
                  Qb * Qb) *
                (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
                  D * (multiscaleOperatorOn univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ *
                    (D * (multiscaleOperatorOn univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ *
                      Rℓ)ᴴ).submatrix
                (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
                (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))))).elim
      fun 𝔊₀ h𝔊₀ ↦ ?_
  have hS3 := H3 N K hN₀ K Ω le_rfl hΩ.isMultiscaleGeometry ϱ hϱ₀ hΩ.separated_of_one_le W hW₁ Qb
    hQb Wb hWb Q' hQ' D hD Rℓ hRℓ _ rfl S Y₃ P hP G hGdef 𝔊₀ h𝔊₀
  refine ⟨𝔊₀, hS3.1, hS3.2.1, hS3.2.2, fun v ↦ ?_⟩
  have h5 := H5 N K K Ω hΩ.isMultiscaleGeometry le_rfl hNc ϱ hϱc hΩ.separated_of_one_le W α hα
    hαεs hWp _ hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ _ rfl v
  rw [← h𝔊₀ v] at h5
  exact ((norm_eq_norm_ofFun_toFun_of_eq hS (𝔊₀ v)).trans_le h5).trans
    (mul_le_mul_of_nonneg_right hCC (norm_nonneg v))

open scoped Matrix.Norms.L2Operator in
/-- **CMP 99 Theorem 3.13 for the operator `𝔊` of CMP 102 (111) at the rows, in the norms (115)
and (97)** (T. Bałaban, CMP 102 (1985), 277, (110)–(111), (117); CMP 99 (1985), 389,
Theorem 3.13): there are `C₀ ≥ 0` and thresholds, chosen before the volume, such that at every
background of the class (14) at `0 ≤ α ≤ α_*` every operator `𝔊` with (G1)–(G2) for the form `β`
of (99) (the operator of `exists_forall_mem_ker_and_forall_apply_eq_of_rows`) has
`‖𝔊 w‖ ≤ 2 C₀ |w|_(-3)` in the norm (43). Proof: `β = β₀ - ξ`; the lift `𝔊₀` of
`(1 - H_π Qb) G - P Pᴴ` inverts `β₀` (`exists_constrainedGreen_lift_spec_of_plaquette`) with
`‖𝔊₀‖ ≤ C₀` (`exists_norm_ofFun_toLin_pullbackGauge_constrainedGreen_le`); `ξ` is the trace pairing
with `Ξ_S`, `‖Ξ_S‖ ≤ α K₀` (`exists_currentSecondJet_trace_and_norm_le_of_rows`); then the Neumann
bound `Submodule.norm_apply_le_of_sub` for `α C₀ K₀ ≤ 1/2`. -/
theorem exists_norm_le_of_forall_mem_ker_and_forall_apply_eq_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 < αs ∧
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
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
            ∀ w, ‖𝔊 w‖ ≤ 2 * C₀ * ‖w‖ := by
  obtain ⟨C, αs₀, ϱs₀, νs₀, hC, hαs₀, H0⟩ := exists_constrainedGreen_lift_norm_le_of_rows b τ htr
    hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨K₀, αξ, ϱξ, νξ, hK₀, hαξ, HX⟩ := exists_currentSecondJet_trace_and_norm_le_of_rows b τ
    htr hb (ι := ι) (κ := κ) hL ha proj hproj
  have hCK : 0 < 2 * (C * K₀) + 1 := by positivity
  refine ⟨C, min αs₀ (min αξ (1 / (2 * (C * K₀) + 1))), max ϱs₀ ϱξ, max νs₀ νξ, hC,
    lt_min hαs₀ (lt_min hαξ (one_div_pos.2 hCK)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ P hP Act T H β G hGdef Y₃ 𝔊 h𝔊K h𝔊 w
  have hα₀ : α ≤ αs₀ := hαα.trans (min_le_left _ _)
  have hαξ' : α ≤ αξ := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαC : α ≤ 1 / (2 * (C * K₀) + 1) := hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- `𝔊₀` inverts `β₀`, with `‖𝔊₀‖ ≤ C`
  obtain ⟨𝔊₀, hG1, hG2, hnd, hn₀⟩ := H0 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ
    ((le_max_left _ _).trans hϱ) W α hα hα₀ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G
    hGdef
  -- the current part `ξ` as a trace pairing with `Ξ_S`
  obtain ⟨Ξs, hΞs1, hΞs2⟩ := HX N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ
    ((le_max_right _ _).trans hϱ) W α hα hαξ' hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  obtain ⟨β₀L, hβ₀L⟩ : ∃ β₀L : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ, ∀ δ x, β₀L δ x =
      (1 / 2 : ℂ) * (P (T x) (T δ) + P (T δ) (T x)) :=
    ⟨LinearMap.mk₂ ℂ (fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) + P (T δ) (T x)))
      (fun m₁ m₂ n ↦ by simp only [map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)
      (fun m n₁ n₂ ↦ by simp only [map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring),
      fun _ _ ↦ rfl⟩
  obtain ⟨ξL, hξL⟩ : ∃ ξL : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ, ∀ δ x, ξL δ x =
      (1 / 2 : ℂ) * fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x))) :=
    ⟨LinearMap.mk₂ ℂ (fun δ x ↦ (1 / 2 : ℂ) * fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
      (fun m₁ m₂ n ↦ by simp only [map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring)
      (fun m n₁ n₂ ↦ by simp only [map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring),
      fun _ _ ↦ rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ScaledSup S →ₗ[ℂ] ScaledSup Y₃ →ₗ[ℂ] ℂ, ∀ δ w, q δ w =
      ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun w l) :=
    ⟨LinearMap.mk₂ ℂ (fun δ w ↦ ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun w l))
      (fun m₁ m₂ n ↦ by
        simp only [ScaledSup.toFun_add, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib])
      (fun c m n ↦ by
        simp only [ScaledSup.toFun_smul, Pi.smul_apply, smul_mul_assoc, map_smul, smul_eq_mul,
          Finset.mul_sum])
      (fun m n₁ n₂ ↦ by
        simp only [ScaledSup.toFun_add, Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib])
      (fun c m n ↦ by
        simp only [ScaledSup.toFun_smul, Pi.smul_apply, mul_smul_comm, map_smul, smul_eq_mul,
          Finset.mul_sum]),
      fun _ _ ↦ rfl⟩
  have hCe : C * (α * K₀) ≤ 1 / 2 := by
    have h1 : α * (2 * (C * K₀) + 1) ≤ 1 := (le_div_iff₀ hCK).1 hαC
    linarith [h1, hα]
  have key := Submodule.norm_apply_le_of_sub (K' := LinearMap.ker G.toLinearMap) (β₀' := β₀L)
    (ξ' := ξL) (p' := q) (𝔊₀' := 𝔊₀.toLinearMap) (𝔊' := 𝔊.toLinearMap) (Ξ' := Ξs)
    (fun A' hA h ↦ hnd A' (LinearMap.mem_ker.1 hA) fun δ hδ ↦
      (hβ₀L δ A').symm.trans (h δ (LinearMap.mem_ker.2 hδ)))
    (fun v ↦ LinearMap.mem_ker.2 (hG1 v))
    (fun δ hδ v ↦ (hβ₀L δ _).trans ((hG2 δ (LinearMap.mem_ker.1 hδ) v).trans (hq δ v).symm))
    (fun v ↦ LinearMap.mem_ker.2 (h𝔊K v))
    (fun δ hδ v ↦ by
      have h := h𝔊 δ (LinearMap.mem_ker.1 hδ) v
      rw [LinearMap.sub_apply, LinearMap.sub_apply, hβ₀L, hξL, hq, ← h]
      simp only [β, ContinuousLinearMap.coe_coe]
      ring)
    (fun δ x ↦ (hq δ _).trans ((hΞs1 δ x).trans (hξL δ x).symm)) hC hn₀
    (fun y ↦ hΞs2 y) hCe w
  exact key

end Rows

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.fderiv_weightedWilsonActionC_zero_star'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.fderiv_weightedWilsonActionC_zero_star

/-- info:
'LatticeGauge.Multiscale.exists_norm_currentMultiplier_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_currentMultiplier_le_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_currentSecondJet_trace_and_norm_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_currentSecondJet_trace_and_norm_le_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_clm_toFun_eq_of_linearMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_clm_toFun_eq_of_linearMap

/-- info:
'LatticeGauge.Multiscale.norm_eq_norm_ofFun_toFun_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_eq_norm_ofFun_toFun_of_eq

/-- info:
'LatticeGauge.Multiscale.exists_constrainedGreen_lift_norm_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_constrainedGreen_lift_norm_le_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_norm_le_of_forall_mem_ker_and_forall_apply_eq_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_le_of_forall_mem_ker_and_forall_apply_eq_of_rows
