/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsJet
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJet

/-!
# CMP 102 Proposition 5 at the rows (75)–(76)

T. Bałaban, CMP 102 (1985), 277, (75)–(76), (79), (99)–(112): the operator premises of
Proposition 5 at the rows `G = (Q, R D⋆)` of the constraints. With the current part of the
quadratic form of (79) the second-jet form at the multiplier from the current
(`CriticalEquationRowsJet`), `Δ + D R D⋆ + Q⋆ W Q - Ξ` is positive definite (CMP 99 (1985), 389,
(3.128)–(3.136)), so `⟨A′, Δ₁ A′⟩` is positive on the real points of the kernel of the rows.

* `exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows`: (G3) at the rows;
* `exists_add_dualGradient_eq_zero_of_critical_twistField_rows_covariantGrad`: Proposition 5
  (112) at the rows, reduced to the operator `𝔊` of (111) and the reality of the chart.
* `exists_add_dualGradient_eq_zero_of_critical_twistField_ball_covariantGrad`: the same in the
  print's form, every critical configuration of the ball (19).
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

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
/-- **(G3) at the rows (75)–(76)** (T. Bałaban, CMP 102 (1985), 277, (79), (99)–(102); the
operator `Δ₁ + D R D⋆ + a Q⋆ Q` of (110) is positive): in the regime of
`exists_add_dualGradient_eq_zero_of_critical_twistField_covariantGrad`, for every Hermitian field
`A′ ≠ 0` of the space of the norm (43) with `Q A′ = 0` on the bonds of the levels and
`R D⋆ A′ = 0`, the quadratic form `⟨A′, Δ₁ A′⟩ = ⟨A′, Δ_π A′⟩ - ⟨H Φ″(0)(A′, A′), J⟩` of (79)
has positive real part. The proof: `⟨H Φ″(0)(A′, A′), J⟩` is the second-jet form `⟨v, Ξ v⟩` at
the multiplier from the current (`re_apply_toFun_eq_re_star_dotProduct_secondJet_mulVec`), whose
class is `O(α)` (`norm_le_of_norm_apply_toFun_single_le`), and `Δ + D R D⋆ + Q⋆ W Q - Ξ` is
positive definite (`exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette`). -/
theorem exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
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
          ∀ x : ScaledSup S, (∀ l, IsSelfAdjoint (T x l)) →
            (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 →
            ((Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) = 0 → x ≠ 0 →
            0 < (P (T x) (T x) -
              fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x x)))).re := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun _η₀ h ↦ h.elim fun _η₁ h ↦ h.elim fun _C₂ h ↦ h.elim fun _C h ↦ h.elim fun _rc h ↦
        h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦ h.elim fun νc HC ↦ ?_
  obtain ⟨hμ, hB₀, hB₁, -, -, -, -, -, hεc, hεJc, HC⟩ := HC
  obtain ⟨α₃, hα₃, ν₃, H3⟩ :=
    exists_fderiv_fderiv_structureNewCoordC_apply_eq_coe_of_layer (ι := ι) (A := A) hL2
  obtain ⟨ϱ₀, ε₁, Bs, ν₀, hε₁, hBs, HX⟩ :=
    exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette b τ htr hb (ι := ι) (κ := κ)
      hL ha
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
  refine ⟨min (min εc (min 1 (εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)))))
      (min α₃ (min ε₁ (Bs / (M₁ + 1)))),
    max (max ϱc ϱ₀) (max (2 * (Fintype.card ι + 1) * L)
      (2 + (2 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
        8 * Fintype.card ι * Real.log L) / (μ / 8 / 32))),
    max (max νc ν₃) ν₀,
    lt_min (lt_min hεc (lt_min one_pos (div_pos hεJc hd1)))
      (lt_min hα₃ (lt_min hε₁ (div_pos hBs (by linarith)))),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ P hP Act T H x hx hQx hRx hx0
  -- the regime
  have hαc : α ≤ εc := hαα.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαone : α ≤ 1 :=
    hαα.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαJ : α ≤ εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)) :=
    hαα.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hα3 : α ≤ α₃ := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαε : α ≤ ε₁ :=
    hαα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαB : α ≤ Bs / (M₁ + 1) :=
    hαα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hϱc : ϱc ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ0 : ϱ₀ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : 2 * (Fintype.card ι + 1) * L ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ3 : 2 + (2 * ((Fintype.card ι : ℝ) + 3) * Real.log L +
      8 * Fintype.card ι * Real.log L) / (μ / 8 / 32) ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hNc : νc ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN3 : ν₃ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN0 : ν₀ ≤ N := (le_max_right _ _).trans hN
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
  obtain ⟨φm, hφm⟩ : ∃ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → κ → ℂ,
      ∀ c i, φm c i = ((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        if retainedLevelBond hΩ s.1 s.2 = c then (fderiv ℂ Act 0 (ScaledSup.toFun (H fun j c' ↦
          (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
            ⟨j, c'⟩))).re else 0 : ℝ) : ℂ) := ⟨_, fun _ _ ↦ rfl⟩
  have hclass : ∀ c i, ‖φm c i‖ ≤ (M * ∑ i', ‖(b i' : A)‖) *
      (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) :=
    fun c i ↦ by
      rw [hφm]
      exact norm_le_of_norm_apply_toFun_single_le b hΩ S H (fderiv ℂ Act 0) hM0 hcol' c i
  have hreal : ∀ c i, star (φm c i) = φm c i := fun c i ↦ by
    rw [hφm]
    exact Complex.conj_ofReal _
  have hBφ0 : 0 ≤ M * ∑ i', ‖(b i' : A)‖ := mul_nonneg hM0 hsb
  have hBφ : M * ∑ i', ‖(b i' : A)‖ ≤ Bs := by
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
    have h4 : α * M₁ ≤ Bs / (M₁ + 1) * M₁ := mul_le_mul_of_nonneg_right hαB hM₁0
    have h5 : Bs / (M₁ + 1) * M₁ ≤ Bs := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left (by linarith : M₁ ≤ M₁ + 1) hBs.le
      linarith
    linarith
  -- `Δ + D R Dᴴ + Qᴴ W Q - Ξ` is positive definite
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) := ⟨_, rfl⟩
  have hT' := (HX N K hN0 K Ω le_rfl hΩ.isMultiscaleGeometry ϱ hϱ0 hΩ.separated_of_one_le W
    (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hαε (sq_nonneg _))) Qb hQb Wb hWb Q' hQ'
    D hD Rℓ hRℓ _ rfl φm _ hBφ0 hBφ hclass hreal Ξ hΞ _ rfl).1
  -- the field and its coordinates
  obtain ⟨u, hu⟩ : ∃ u : FineField ι A L N K, ∀ l, (u l : A) = T x l :=
    ⟨fun l ↦ realPart (T x l), fun l ↦ (hx l).coe_realPart⟩
  have hxu : x = ScaledSup.ofFun S fun l ↦ (u l : A) :=
    congrArg (ScaledSup.ofFun S) (funext fun l ↦ (hu l).symm)
  have hy : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
      fderiv ℂ (fderiv ℂ Φ) 0 x x j c = ((fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W j Y c.1)) 0 u u : selfAdjoint A) : A) := by
    intro j c
    rw [hxu]
    exact H3 N K Mc hN3 ϱ Ω hΩ hϱ2 W α hα hα3 hWp S u u j c
  have h5 := re_apply_toFun_eq_re_star_dotProduct_secondJet_mulVec b hΩ W S H (fderiv ℂ Act 0) u
    (fderiv ℂ (fderiv ℂ Φ) 0 x x) hy φm hφm Ξ hΞ
  have hvc : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) =
      fun r ↦ ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ) :=
    funext fun r ↦ by rw [← hu, Module.Basis.ofSelfAdjoint_repr_coe]
  have hstar : star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      fun r ↦ ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ) :=
    funext fun r ↦ Complex.conj_ofReal _
  have hv0 : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    apply hx0
    have hu0 : u = 0 := by
      funext l
      refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
      have h1 := congrFun h0 ((l.site, l.dir), i)
      simpa using h1
    have h0' : (fun l ↦ ((u l : selfAdjoint A) : A)) = 0 := funext fun l ↦ by simp [hu0]
    exact hxu.trans (congrArg (ScaledSup.ofFun S) h0')
  -- `Δ_π` is `Δ` on the Landau gauge
  have hLan : multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) = 0 := by
    rw [← hRℓ, ← hD, Matrix.mulVec_mulVec, ← hvc]
    exact hRx
  have hπ := star_dotProduct_add_hessianCurlCorrection_mulVec_eq_of_landau L K Ω b τ htr hb W Q'
    a hLan
  simp only [hessianCurlCorrection, add_sub_cancel] at hπ
  have hlt := re_star_dotProduct_mulVec_lt_of_posDef_sub hT' hv0 (by rw [← hvc]; exact hQx)
    (by rw [← hvc]; exact hRx) hπ
  have hPx : P (T x) (T x) = star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
        (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
          fun r ↦ ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) := by
    rw [hP, hvc, hstar]
  have h5' : (fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x x)))).re =
      RCLike.re (star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
          (Ξ *ᵥ fun r ↦ ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ))) := h5
  rw [Complex.sub_re, hPx, h5', ← RCLike.re_to_complex]
  exact sub_pos.2 hlt

open scoped Matrix.Norms.L2Operator in
/-- **Reduction of CMP 102 Proposition 5 (112) on the space (19)–(21) at the rows (75)–(76) to
the operator `𝔊` of (111), the reality of the chart and of `𝔉′(A′)`, and the openness of the
class (19)** (T. Bałaban, CMP 102 (1985), 277,
(75)–(76), (79), (99)–(112)): `exists_add_dualGradient_eq_zero_of_critical_twistField_covariantGrad`
at `G x = (Q v(x), R D⋆ v(x))`, `v(x)` the coordinates of `x`, with its fibre premise
(`exists_fderiv_structureNewCoordC_eq_zero_of_mulVec_eq_zero_of_layer`) and the nondegeneracy (G3)
of `β` on `ker G` (`exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows`) proved. -/
theorem exists_add_dualGradient_eq_zero_of_critical_twistField_rows_covariantGrad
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
          let 𝔉 : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T B) +
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) +
            V B
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          ∀ ε₃ : ℝ, ε₃ ≤ r → ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
          ∀ σ : ScaledSup S →ₗ⋆[ℂ] ScaledSup S, (∀ x, σ (σ x) = x) → σ A' = A' →
            (∀ x, G x = 0 → G (σ x) = 0) →
            (∀ δ, G δ = 0 → fderiv ℂ 𝔉 A' (σ δ) = starRingEnd ℂ (fderiv ℂ 𝔉 A' δ)) →
            (∀ᶠ x in 𝓝 A', σ x = x → G x = G A' → ∀ l, IsSelfAdjoint (T (x - H (Dl x)) l)) →
          ∀ (R : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
            (Bd : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A), IsOpen R →
            IsCriticalConfiguration id
              (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                plaquetteAction (Pi.single · 1) τᵣ univ (twistField W fun l ↦ realPart (Z l)))
              (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                (structureNewCoordC contourFamily W (retainedBonds L N K Ω) Z,
                  (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                    b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2))
              ({Z | ∀ l, IsSelfAdjoint (Z l)} ∩ R) (Bd, 0) (T (A' - H (Dl A'))) →
            ∃ A₁ HB : ScaledSup S, A₁ + HB = A' ∧ G HB = G A' ∧ (∀ δ, G δ = 0 → β δ HB = 0) ∧
              G A₁ = 0 ∧ (‖HB‖ < ε₃ → ‖A₁‖ < 2 * ε₃) ∧
              A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  ((fderiv ℂ Act 0).comp T)) +
                𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + HB))) = 0 ∧
              T (A' - H (Dl A')) = T (A₁ + HB - H (Dl (A₁ + HB))) := by
  have hL1 : 1 ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  refine (exists_add_dualGradient_eq_zero_of_critical_twistField_covariantGrad (ι := ι) b τ htr hb
    hL ha proj hproj).elim fun r₁ h ↦ h.elim fun αs₁ h ↦ h.elim fun ϱs₁ h ↦
      h.elim fun νs₁ h ↦ ?_
  refine (exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows (ι := ι) b τ htr hb
    hL ha proj hproj).elim fun αs₂ h' ↦ h'.elim fun ϱs₂ h' ↦ h'.elim fun νs₂ h' ↦ ?_
  obtain ⟨αs₃, hαs₃, νs₃, ϱs₃, HD⟩ :=
    exists_fderiv_structureNewCoordC_eq_zero_of_mulVec_eq_zero_of_layer (ι := ι) b hL2
  refine ⟨r₁, min αs₁ (min αs₂ αs₃), max ϱs₁ (max ϱs₂ ϱs₃), max νs₁ (max νs₂ νs₃), h.1,
    lt_min h.2.1 (lt_min h'.1 hαs₃), fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q'
      hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V Y₃ β 𝔉 G hGdef ε₃ hε₃ A' hA' 𝔊 h𝔊K h𝔊 σ hσ hσA hGσ hreal hZ R Bd
    hR hU
  have hN1 : νs₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : νs₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : νs₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hϱ1 : ϱs₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : ϱs₂ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ3 : ϱs₃ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hα1 : α ≤ αs₁ := hαα.trans (min_le_left _ _)
  have hα2 : α ≤ αs₂ := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα3 : α ≤ αs₃ := hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  -- the coordinates of a field and of its adjoint
  have hcoord : ∀ x y : ScaledSup S,
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun (x - y) ⟨r.1.1, r.1.2⟩) r.2) =
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) -
      fun r ↦ b.ofSelfAdjoint.repr (T y ⟨r.1.1, r.1.2⟩) r.2 := fun x y ↦ funext fun r ↦ by
    simp only [ScaledSup.toFun_sub, Pi.sub_apply, map_sub, Finsupp.coe_sub]
    rfl
  -- (d): the fibre of `G` through `A′` lies in those of `Φ′(0)` and `R D⋆`
  have hG : ∀ x, G x = G A' → fderiv ℂ Φ 0 x = fderiv ℂ Φ 0 A' ∧
      (Rℓ * Dᴴ) *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) =
      (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T A' ⟨r.1.1, r.1.2⟩) r.2 := by
    intro x hx
    rw [hGdef, hGdef, Prod.mk.injEq] at hx
    refine ⟨?_, hx.2⟩
    have h0 := HD N K Mc hN3 ϱ Ω hΩ hϱ3 W α hα hα3 hWp Qb hQb S (x - A')
      (by rw [hcoord, Matrix.mulVec_sub, hx.1, sub_self])
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  -- (G3): the form `β` is nondegenerate on the kernel of `G`
  have hU' : ∀ l i j, starRingEnd ℂ (((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1)) i) =
        ((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun l i j ↦ starRingEnd_adjointColour_apply_single_eq b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) i j
  have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
    subst hQb
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  have hRDr : (Rℓ * Dᴴ).map (starRingEnd ℂ) = Rℓ * Dᴴ := by
    have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
      subst hQ'
      exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
        (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily K Ω W
    have hDr : D.map (starRingEnd ℂ) = D := by
      subst hD
      rw [← submatrix_map, map_starRingEnd_torusDiffMatrix hU']
    have hRr : Rℓ.map (starRingEnd ℂ) = Rℓ := by
      subst hRℓ
      exact map_starRingEnd_multiscaleLandauProjection univ hU' hQ'r a
    rw [Matrix.map_mul, hRr, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hDr]
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ScaledSup S →ₗ⋆[ℂ] ScaledSup S,
      ∀ x, σ₀ x = ScaledSup.ofFun S (star (ScaledSup.toFun x)) :=
    ⟨{ toFun := fun x ↦ ScaledSup.ofFun S (star (ScaledSup.toFun x))
       map_add' := fun x y ↦ congrArg (ScaledSup.ofFun S)
         (star_add (ScaledSup.toFun x) (ScaledSup.toFun y))
       map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun S) (star_smul c (ScaledSup.toFun x)) },
      fun _ ↦ rfl⟩
  have hσ₀σ₀ : ∀ x, σ₀ (σ₀ x) = x := fun x ↦ by
    rw [hσ₀, hσ₀]
    exact congrArg (ScaledSup.ofFun S) (star_star (ScaledSup.toFun x))
  have hvσ : ∀ x, (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T (σ₀ x) ⟨r.1.1, r.1.2⟩) r.2) =
      star fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2 := fun x ↦ funext fun r ↦ by
    rw [hσ₀]
    exact Module.Basis.ofSelfAdjoint_repr_star b _ _
  have hGσ₀ : ∀ x, x ∈ LinearMap.ker G.toLinearMap → σ₀ x ∈ LinearMap.ker G.toLinearMap := by
    intro x hx
    have hx' : G x = 0 := LinearMap.mem_ker.1 hx
    rw [hGdef, Prod.mk_eq_zero] at hx'
    refine LinearMap.mem_ker.2 (?_ : G (σ₀ x) = 0)
    rw [hGdef, hvσ, mulVec_star_of_map_starRingEnd_eq hQbr,
      mulVec_star_of_map_starRingEnd_eq hRDr, hx'.1, hx'.2, star_zero, star_zero, Prod.mk_zero_zero]
  obtain ⟨βL, hβL⟩ : ∃ βL : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ, ∀ δ x, βL δ x = β δ x :=
    ⟨LinearMap.mk₂ ℂ β
      (fun m₁ m₂ n ↦ by simp only [β, map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [β, map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring)
      (fun m n₁ n₂ ↦ by simp only [β, map_add, _root_.add_apply]; ring)
      (fun c m n ↦ by
        simp only [β, map_smul, _root_.smul_apply, ← smul_add, smul_eq_mul]; ring),
      fun _ _ ↦ rfl⟩
  have hβsymm : ∀ x y, βL x y = βL y x := fun x y ↦ by
    rw [hβL, hβL]
    simp only [β]
    rw [add_comm ((fderiv ℂ (fderiv ℂ Φ) 0) y x)]
    ring
  have hpos : ∀ x ∈ LinearMap.ker G.toLinearMap, σ₀ x = x → x ≠ 0 → 0 < (βL x x).re := by
    intro x hx hσx hx0
    have hx' : G x = 0 := LinearMap.mem_ker.1 hx
    rw [hGdef, Prod.mk_eq_zero] at hx'
    have hsa : ∀ l, IsSelfAdjoint (T x l) := fun l ↦ by
      have h1 := congrArg (fun z ↦ ScaledSup.toFun z l) hσx
      rw [hσ₀] at h1
      exact h1
    have hb := h'.2 N K Mc hN2 ϱ Ω hΩ hϱ2 W α hα hα2 hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
      S hS P hP x hsa hx'.1 hx'.2 hx0
    have e : β x x = P (T x) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x x))) := by
      simp only [β, map_add]
      ring
    rw [hβL, e]
    exact hb
  have hβ : ∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0 := fun x hx hβx ↦
    Submodule.eq_zero_of_forall_apply_eq_zero_of_re_pos hσ₀σ₀ hGσ₀ hβsymm hpos
      (LinearMap.mem_ker.2 hx) fun δ hδ ↦ (hβL δ x).trans (hβx δ (LinearMap.mem_ker.1 hδ))
  exact h.2.2 N K Mc hN1 ϱ Ω hΩ hϱ1 W α hα hα1 hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
    P hP G ε₃ hε₃ A' hA' 𝔊 h𝔊K h𝔊 hβ σ hσ hσA hGσ hreal hG hZ R Bd hR hU

open scoped Matrix.Norms.L2Operator in
/-- **Reduction of CMP 102 Proposition 5 (112) in the form of the print, "all critical
configurations `U₁` in the space (19)–(21)"** (T. Bałaban, CMP 102 (1985), 277, (19)–(21),
(47)–(48), (99)–(112), Proposition 5): with (19) the ball of radius `ε₂` of the norm (43), every
Hermitian critical configuration `Z` of the problem (19)–(21) is
`A₁ + H₁B - H D(A₁ + H₁B)` ((112)) with `A₁` a solution of (111) in (104), `‖A₁ + H₁B‖ < 2 ε₂`,
given the operator `𝔊` of (111), a conjugation `σ` that is the adjoint on the fields, isometric
and real for the rows, the reality of the chart `x ↦ x - H D(x)` on the ball of radius `2 ε₂` and
the reality of `𝔉′` at its real points. The preimage `A′` of `Z` is the chart's
(`exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette`), real by its uniqueness;
then `exists_add_dualGradient_eq_zero_of_critical_twistField_rows_covariantGrad`. -/
theorem exists_add_dualGradient_eq_zero_of_critical_twistField_ball_covariantGrad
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
          let 𝔉 : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T B) +
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) +
            V B
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          ∀ ε₂ : ℝ, 0 < ε₂ → 4 * ε₂ ≤ r →
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
          ∀ σ : ScaledSup S →ₗ⋆[ℂ] ScaledSup S, (∀ x, T (σ x) = star (T x)) →
            (∀ x, ‖σ x‖ = ‖x‖) → (∀ x, G x = 0 → G (σ x) = 0) →
            (∀ x, ‖x‖ < 2 * ε₂ → σ (x - H (Dl x)) = σ x - H (Dl (σ x))) →
            (∀ A' : ScaledSup S, ‖A'‖ < 2 * ε₂ → σ A' = A' → ∀ δ, G δ = 0 →
              fderiv ℂ 𝔉 A' (σ δ) = starRingEnd ℂ (fderiv ℂ 𝔉 A' δ)) →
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
  have hL1 : 1 ≤ L := by omega
  refine (exists_add_dualGradient_eq_zero_of_critical_twistField_rows_covariantGrad (ι := ι) b τ
    htr hb hL ha proj hproj).elim fun r₅ h ↦ h.elim fun αs₅ h ↦ h.elim fun ϱs₅ h ↦
      h.elim fun νs₅ h ↦ ?_
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun _μ h' ↦ h'.elim fun _B₀ h' ↦ h'.elim fun _B₁ h' ↦
      h'.elim fun _η₀ h' ↦ h'.elim fun _η₁ h' ↦ h'.elim fun _C₂ h' ↦ h'.elim fun _C h' ↦
        h'.elim fun rc h' ↦ h'.elim fun εc h' ↦ h'.elim fun εJc h' ↦ h'.elim fun ϱc h' ↦
          h'.elim fun νc HC ↦ ?_
  obtain ⟨-, -, -, -, -, -, -, hrc, hεc, hεJc, HC⟩ := HC
  have hCπ0 : 0 < ‖proj‖ + 1 := by positivity
  have hd1 : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  refine ⟨min rc (2 * r₅), min αs₅ (min εc (min 1 (εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι))))),
    max ϱs₅ ϱc, max νs₅ νc, lt_min hrc (by linarith [h.1]),
    lt_min h.2.1 (lt_min hεc (lt_min one_pos (div_pos hεJc hd1))),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V Y₃ β 𝔉 G hGdef ε₂ hε₂ hε₂r 𝔊 h𝔊K h𝔊 σ hσT hσn hGσ hchart hreal
    Bd Z hU
  -- the regime of the chart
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
  -- the preimage of `Z` under the chart, and its reality
  have hZs : ∀ l, IsSelfAdjoint (Z l) := hU.1.1
  have hZb : ‖ScaledSup.ofFun S Z‖ < ε₂ := hU.1.2
  obtain ⟨A', hA'n, hA'eq₀, -, huniq₀⟩ := hsp.2.2.2.2.2.2.1 ε₂ hε₂
    (hε₂r.trans (min_le_left _ _)) (ScaledSup.ofFun S Z) (mem_ball_zero_iff.2 hZb)
  have hA'eq : A' - H (Dl A') = ScaledSup.ofFun S Z := hA'eq₀
  have huniq : ∀ A'' : ScaledSup S, ‖A''‖ ≤ 2 * ε₂ → A'' - H (Dl A'') = ScaledSup.ofFun S Z →
      A'' = A' := huniq₀
  have hTinj : ∀ x y : ScaledSup S, T x = T y → x = y := fun x y h ↦
    (ScaledSup.equiv S).injective h
  have hσσ : ∀ x, σ (σ x) = x := fun x ↦ hTinj _ _ (by rw [hσT, hσT, star_star])
  have hσZ : σ (ScaledSup.ofFun S Z) = ScaledSup.ofFun S Z := hTinj _ _ (by
    rw [hσT]
    exact funext fun l ↦ (hZs l).star_eq)
  have hσA : σ A' = A' := huniq (σ A') (by rw [hσn]; exact hA'n.le)
    (by rw [← hchart A' hA'n, hA'eq, hσZ])
  have hTA : T (A' - H (Dl A')) = Z := (congrArg T hA'eq).trans rfl
  -- the chart is real near `A′`
  have hZ' : ∀ᶠ x in 𝓝 A', σ x = x → G x = G A' →
      ∀ l, IsSelfAdjoint (T (x - H (Dl x)) l) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hA'n)] with x hx hσx _ l
    have h1 := congrFun (hσT (x - H (Dl x))) l
    rw [hchart x (mem_ball_zero_iff.1 hx), hσx] at h1
    exact h1.symm
  have hR : IsOpen {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A |
      ‖ScaledSup.ofFun S Z‖ < ε₂} :=
    isOpen_lt (continuous_norm.comp (ScaledSup.equiv S).symm.continuous) continuous_const
  have h2ε : 2 * ε₂ ≤ r₅ := by
    have := hε₂r.trans (min_le_right _ _)
    linarith
  obtain ⟨A₁, HB, hsum, -, hβHB, hGA₁, hbd, h111, hT⟩ := h.2.2 N K Mc
    ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef
    (2 * ε₂) h2ε A' hA'n 𝔊 h𝔊K h𝔊 σ hσσ hσA hGσ (hreal A' hA'n hσA) hZ'
    {Z | ‖ScaledSup.ofFun S Z‖ < ε₂} Bd hR (hTA ▸ hU)
  exact ⟨A₁, HB, hsum ▸ hA'n, hβHB, hGA₁, hbd, h111, hTA.symm.trans hT⟩

end Rows

/-- info:
'LatticeGauge.Multiscale.exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_add_dualGradient_eq_zero_of_critical_twistField_rows_covariantGrad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_add_dualGradient_eq_zero_of_critical_twistField_rows_covariantGrad

/-- info:
'LatticeGauge.Multiscale.exists_add_dualGradient_eq_zero_of_critical_twistField_ball_covariantGrad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_add_dualGradient_eq_zero_of_critical_twistField_ball_covariantGrad

end LatticeGauge.Multiscale
