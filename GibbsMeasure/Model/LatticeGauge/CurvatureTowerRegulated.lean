/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ContourSliceMajorant
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Model.LatticeGauge.TowerStepOnto
public import GibbsMeasure.Model.LatticeGauge.PlaquetteCritical
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TowerPositive
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeAverageOnto
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerKernel

/-!
# The regulated tower identity at the constant curvature backgrounds

The hypotheses of `Matrix.towerLogNormaliser_eq_regulated` for the tower of the twisted constant
curvature backgrounds `U_s = curvatureBackground L N K t₀ θ c s` of `ConstantCurvatureTower`,
uniformly in the volume, for `κ = |s| Θ ‖t₀‖ L^{2K}` below a constant depending on `d`, `L`, `A`:

* `exists_towerLoopsNear_curvatureBackground`: the loops of every level are within any given
  `r > 0` of `1` (from the plaquettes of every level, `towerLoopsNear_of_plaquettes`);
* `exists_towerGaugeAverage_eq_curvatureBackground`: the average of gauge functions `Q'_i(U_s)` is
  onto from the gauge functions vanishing at the sites of level `i` (`exists_towerGaugeAverage_eq`);
* `exists_curvatureBackground_abs_det_towerSlice_mul_towerGaugeMatrix`: **`hσD` at `U_s`**, the
  axial slices of the levels have Faddeev–Popov determinant `± 1`;
* `exists_curvatureBackground_isUnit_det_gaussianStepMatrix`: **`hq` at `U_s`**, every step of the
  Gaussian tower is onto (`exists_isUnit_det_gaussianStepMatrix`, from the plaquettes of every
  level, `norm_plaquetteHolonomy_levelFieldN_curvatureBackground_le`);
* `fderiv_plaquetteAction_twistField_curvatureBackground_eq_zero`: **`U_s` is a critical point**
  of the plaquette action of every trace over all plaquettes (its links commute and its plaquettes
  depend only on their directions, `fderiv_plaquetteAction_twistField_eq_zero_of_commute`), with
  no smallness and for every flux quantized along `t₀`;
* `towerHessianMatrix_curvatureBackground`: **`hA` and `hAD` at `U_s`**, with zero multipliers:
  the Hessian matrix is symmetric and annihilates the gauge directions of every tower
  (`towerHessianMatrix_mul_towerGaugeMatrix_of_fderiv_eq_zero`, ID-DL2 leaf (i) at a critical
  point of the plaquette action);
* `exists_curvatureBackground_eq_towerGaugeMatrix_mulVec`: **the root renormalisation at `U_s`**,
  the null unrestricted gauge directions are gauge directions `D_k ω'` of the tower
  (`exists_eq_towerGaugeMatrix_mulVec_of_lift`, from the lift of the covariantly constant gauge
  functions of every level, `exists_gaugeDirection_curvatureBackground_eq_zero_comp_levelEmbedN`);
* `exists_curvatureBackground_posDef_towerHessianMatrix_add`: **the positivity of the regulated
  form at `U_s`**, `(A + σ_totᵀ σ_tot + w Q_kᵀ Q_k).PosDef`, from the gauge-fixed coercivity of
  the block-sum form (the hypothesis of the identity below, whose proof is this positivity and
  `Matrix.towerLogNormaliser_eq_regulated_of_posDef`); it does not use the bound `2 R < L N`;
* `towerLogNormaliser_eq_regulated_curvatureBackground`: **the regulated tower identity at
  `U_s`** (CMP-ID, exact form, with the regulator `w Q_kᵀ Q_k` of any weight `w > 0`; the source
  form is `w = 1`), every hypothesis discharged (`hq`, `hA`, `hAD`, `hQD`, `hσD`, the null
  directions) except the coercivity of the block-sum form `A + w Q^Bᵀ Q^B` of level `K - k`,
  stated in the gauge-fixed form of the flat coercivity
  (`Multiscale.exists_sum_mul_norm_sq_le_gaugeFixed_one`),
  `∑ Γ x² ≤ K (xᵀ A x + ‖R Xᵀ x‖² + w ‖Q^B x‖²)`, `R` fixing the Laplacians of the gauge
  functions with `Q' μ = 0`. It passes to `Q_k` with the same constant
  (`Matrix.forall_exists_sub_le_of_gaugeFixed`, `LinearMap.forall_exists_sub_le_of_eq_sub_comp`).
  The block-sum coercivity at `U_s` (rs21 (9.3), weight `m^{d-4}`, `m = L^k`, `F = contourFamily`)
  is `exists_forall_le_gaugeFixed_curvatureBackground` and the identity with it discharged is
  `towerLogNormaliser_eq_curvatureBackground` (both in `CurvatureTowerGlue`). An `R` with the
  required properties exists (`exists_projection_laplacian_towerGaugeAverage`).

These backgrounds are not flat for large `N` (`exists_nonflat_curvatureBackground`), so the
hypotheses are not vacuous.
-/

@[expose] public section

open Matrix

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A]

/-- **The plaquettes of every level of a constant curvature background** are within
`κ = |s| Θ ‖t₀‖ L^{2K}` of `1`, for `κ ≤ π / (2 (C_l + 1))`. -/
theorem norm_plaquetteHolonomy_levelFieldN_curvatureBackground_le {L N K : ℕ} [NeZero L]
    [NeZero N] {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hκπ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1))) :
    ∀ j ≤ K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (levelFieldN A L N K (curvatureBackground L N K t₀ θ c s) j) p : unitary A) : A) - 1‖ ≤
        |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 := fun j hj p ↦ by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  have h1 : ((L : ℝ) ^ 2) ^ (K - j) ≤ ((L : ℝ) ^ K) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ hL1 (by omega)
  have h3 : 0 ≤ |s| * Θ * ‖t₀‖ := by positivity
  refine (norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le hq hΘ hκπ hj
    p).trans ?_
  nlinarith

/-- **The loops of every level of a constant curvature background are near `1`**: for every
`r > 0` there is `κ₀ > 0` such that on every tower, at every background `U_s` with fluxes quantized
along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, the loops of every level are within `r` of `1`. -/
theorem exists_towerLoopsNear_curvatureBackground (L : ℕ) [NeZero L] {r : ℝ} (hr : 0 < r) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      TowerLoopsNear A L N K r (curvatureBackground L N K t₀ θ c s) := by
  set m' : ℝ := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
  have hCl0 : 0 ≤ loopFluxConst ι L := loopFluxConst_nonneg L
  refine ⟨min (r / (m' + 1) / 2) (Real.pi / (2 * (loopFluxConst ι L + 1))),
    lt_min (half_pos (div_pos hr (by positivity))) (by positivity),
    fun N K _ t₀ θ c s Θ hq hΘ hκ ↦ ?_⟩
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hκ0 : 0 ≤ |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 := by positivity
  exact towerLoopsNear_of_plaquettes _ hκ0 ((hκ.trans (min_le_left _ _)).trans_lt
    (half_lt_self (div_pos hr (by positivity))))
    (norm_plaquetteHolonomy_levelFieldN_curvatureBackground_le hq hΘ (hκ.trans (min_le_right _ _)))

/-- **`Q'` is onto at the constant curvature backgrounds** (the witness of the hypothesis `hQ'` of
`LinearMap.forall_exists_sub_le_of_eq_sub_comp`): there is `κ₀ > 0` such that for `L ≥ 2`, every
choice of contours and every background `U_s` with fluxes quantized along `t₀` and
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, the average of gauge functions `Q'_i(U_s)` of every level `i < K` is onto
from the gauge functions vanishing at the sites of level `i` (`exists_towerGaugeAverage_eq`, with
the loops of `exists_towerLoopsNear_curvatureBackground` within `1/4`). -/
theorem exists_towerGaugeAverage_eq_curvatureBackground (L : ℕ) [NeZero L] (hL : 1 < L) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {i : ℕ}, i < K →
      ∀ ζ : (ι → ZMod (towerSize L N i)) → selfAdjoint A, ∃ ω, ω ∘ levelEmbedN L N K i = 0 ∧
        towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) i ω = ζ := by
  obtain ⟨κ₀, hκ₀, H⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L
    (r := 1 / 4) (by norm_num)
  exact ⟨κ₀, hκ₀, fun N K _ t₀ θ c s Θ hq hΘ hκ F hF i hi ζ ↦
    exists_towerGaugeAverage_eq hL hF le_rfl (H N K t₀ θ c s Θ hq hΘ hκ) hi ζ⟩

variable [Fintype κ] [DecidableEq κ]

/-- **`hσD` at the constant curvature backgrounds**: there is `κ₀ > 0` such that on every tower,
at every background `U_s` with fluxes quantized along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, the
composed axial slice of every tower of `k ≤ K` steps has `|det (σ_tot D)| = 1`. -/
theorem exists_curvatureBackground_abs_det_towerSlice_mul_towerGaugeMatrix (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
        |(Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
          (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k *
            towerGaugeMatrix b (curvatureBackground L N K t₀ θ c s) k).det| = 1 := by
  obtain ⟨r, hr, H⟩ := exists_abs_det_towerSlice_mul_towerGaugeMatrix (L := L) b ho ho'
  obtain ⟨κ₀, hκ₀, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr
  exact ⟨κ₀, hκ₀, fun N K _ t₀ θ c s Θ hq hΘ hκ ↦
    H N K _ (Hl N K t₀ θ c s Θ hq hΘ hκ)⟩

/-- **`hq` at the constant curvature backgrounds**: there is `κ₀ > 0` such that on every tower with
`2 R < L N`, at every background `U_s` with fluxes quantized along `t₀` and
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, every step matrix `q_j`, `j < K`, has `q_j q_jᵀ` invertible. -/
theorem exists_curvatureBackground_isUnit_det_gaussianStepMatrix (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ j < K,
        IsUnit (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j *
          (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j)ᵀ).det := by
  obtain ⟨ρ, hρ, H⟩ := exists_isUnit_det_gaussianStepMatrix (ι := ι) (A := A) L b
  have hCl0 : 0 ≤ loopFluxConst ι L := loopFluxConst_nonneg L
  refine ⟨min (ρ / 2) (Real.pi / (2 * (loopFluxConst ι L + 1))),
    lt_min (half_pos hρ) (by positivity), fun N K _ hN t₀ θ c s Θ hq hΘ hκ ↦ ?_⟩
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hκ0 : 0 ≤ |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 := by positivity
  exact H N K hN _ hκ0 ((hκ.trans (min_le_left _ _)).trans_lt (half_lt_self hρ))
    (norm_plaquetteHolonomy_levelFieldN_curvatureBackground_le hq hΘ (hκ.trans (min_le_right _ _)))

/-! ### `U_s` is a critical point: `hA` and `hAD` -/

omit [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] in
/-- The links of a constant curvature background commute. -/
theorem commute_curvatureBackground {L N K : ℕ} (t₀ : selfAdjoint A)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s : ℝ)
    (l l' : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    Commute ((curvatureBackground L N K t₀ θ c s l : unitary A) : A)
      ((curvatureBackground L N K t₀ θ c s l' : unitary A) : A) := by
  have h : Commute (selfAdjoint.expUnitary
      (torusCurvatureField (towerSize L N K) (s • θ) (s • c) 0 l • t₀))
      (selfAdjoint.expUnitary (torusCurvatureField (towerSize L N K) (s • θ) (s • c) 0 l' • t₀)) :=
    Commute.expUnitary (by
      simp only [selfAdjoint.val_smul]
      exact ((Commute.refl _).smul_left _).smul_right _)
  change ((_ : unitary A) : A) * (_ : A) = (_ : A) * (_ : A)
  rw [← Submonoid.coe_mul, ← Submonoid.coe_mul]
  exact congrArg Subtype.val h.eq

omit [Nonempty ι] [Fintype κ] [DecidableEq κ] in
/-- **The constant curvature backgrounds are critical points of the plaquette action** of every
trace over all plaquettes, for every flux quantized along `t₀`. -/
theorem fderiv_plaquetteAction_twistField_curvatureBackground_eq_zero {L N K : ℕ} [NeZero L]
    [NeZero N] (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {t₀ : selfAdjoint A}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (c : ι → ℝ) {s : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀) :
    fderiv ℝ (fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ
      (twistField (curvatureBackground L N K t₀ θ c s) Y)) 0 = 0 :=
  fderiv_plaquetteAction_twistField_eq_zero_of_commute _ τ hτ
    (commute_curvatureBackground t₀ θ c s)
    (W := fun μ ν ↦ selfAdjoint.expUnitary (((s • θ) (Pi.single μ 1) (Pi.single ν 1) -
      (s • θ) (Pi.single ν 1) (Pi.single μ 1)) • t₀))
    (fun p ↦ plaquetteHolonomy_lineField_torusCurvatureField hq (s • c) 0 p)

omit [Nonempty ι] [DecidableEq κ] in
/-- **At a critical point of the plaquette action the Hessian annihilates every gauge direction**:
if `d S(exp (i Y) U)|₀ = 0` for the plaquette action `S` of a trace, the Hessian matrix of the
Lagrangian with zero multipliers is symmetric and maps the coordinates of every `D(U) ω` to `0`
(ID-DL2 leaf (i), `fderiv_fderiv_twistField_gaugeDirection_eq_zero`). -/
theorem towerHessianMatrix_mulVec_repr_gaugeDirection_of_fderiv_eq_zero {L N K : ℕ} [NeZero L]
    [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hcrit : fderiv ℝ (fun Y ↦ plaquetteAction (Pi.single · 1) τ P (twistField U Y)) 0 = 0)
    (m : ℕ) :
    (towerHessianMatrix b τ P U m 0)ᵀ = towerHessianMatrix b τ P U m 0 ∧
      ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A, towerHessianMatrix b τ P U m 0 *ᵥ
        ⇑((levelBasis b K).repr (gaugeDirection (Pi.single · 1) U ω)) = 0 := by
  have hL : towerLagrangian τ P U m 0 =
      fun Y ↦ plaquetteAction (Pi.single · 1) τ P (twistField U Y) := by
    funext Y
    simp [towerLagrangian]
  have han : AnalyticAt ℝ (towerLagrangian τ P U m 0) 0 := by
    rw [hL]
    exact analyticAt_plaquetteAction_twistField _ τ P U 0
  have hsymm := han.contDiffAt.isSymmSndFDerivAt_of_omega
  refine ⟨?_, fun ω ↦ ?_⟩
  · ext i j
    simp only [transpose_apply, towerHessianMatrix, of_apply]
    exact hsymm _ _
  · set w := gaugeDirection (Pi.single · 1) U ω
    set H := fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0
    have hD : H w = 0 := by
      simp only [H, hL]
      exact fderiv_fderiv_twistField_gaugeDirection_eq_zero _
        (fun V ↦ plaquetteAction (Pi.single · 1) τ P V) U _
        (fun t V ↦ plaquetteAction_gaugeTransform_of_trace _ τ hτ P _ V)
        (analyticAt_plaquetteAction_twistField _ τ P U 0) hcrit
    have hw : w = ∑ j, (levelBasis b K).repr w j • levelBasis b K j :=
      ((levelBasis b K).sum_repr w).symm
    funext i
    have e : (towerHessianMatrix b τ P U m 0 *ᵥ ⇑((levelBasis b K).repr w)) i =
        H (levelBasis b K i) w := by
      conv_rhs => rw [hw]
      simp only [mulVec, dotProduct, towerHessianMatrix, of_apply, map_sum, map_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [e, hsymm, show H w = 0 from hD]
    rfl

omit [Nonempty ι] [DecidableEq κ] in
/-- **`hA` and `hAD` at a critical point of the plaquette action**, with zero multipliers: if
`d S(exp (i Y) U)|₀ = 0` for the plaquette action `S` of a trace, the Hessian matrix of the
Lagrangian with zero multipliers is symmetric and annihilates the gauge directions `D` of every
tower of `k` steps (`towerHessianMatrix_mulVec_repr_gaugeDirection_of_fderiv_eq_zero`). -/
theorem towerHessianMatrix_mul_towerGaugeMatrix_of_fderiv_eq_zero {L N K : ℕ} [NeZero L]
    [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hcrit : fderiv ℝ (fun Y ↦ plaquetteAction (Pi.single · 1) τ P (twistField U Y)) 0 = 0)
    (m k : ℕ) :
    (towerHessianMatrix b τ P U m 0)ᵀ = towerHessianMatrix b τ P U m 0 ∧
      towerHessianMatrix b τ P U m 0 * towerGaugeMatrix b U k = 0 := by
  obtain ⟨hsymm, hD⟩ :=
    towerHessianMatrix_mulVec_repr_gaugeDirection_of_fderiv_eq_zero b τ hτ P hcrit m
  refine ⟨hsymm, ?_⟩
  ext i g
  have h := congrFun (hD (Pi.single (towerGaugeIndex.site g) (b (towerGaugeIndex.basisIndex g))))
    i
  simpa [Matrix.mul_apply, mulVec, dotProduct, towerGaugeMatrix] using h

omit [Nonempty ι] [DecidableEq κ] in
/-- **`hA` and `hAD` at the constant curvature backgrounds**: for every flux quantized along `t₀`,
the Hessian matrix of the plaquette action of a trace at `U_s`, with zero multipliers, is
symmetric and annihilates the gauge directions of every tower. -/
theorem towerHessianMatrix_curvatureBackground {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (c : ι → ℝ) {s : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀) (m k : ℕ) :
    (towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0)ᵀ =
        towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0 ∧
      towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0 *
        towerGaugeMatrix b (curvatureBackground L N K t₀ θ c s) k = 0 :=
  towerHessianMatrix_mul_towerGaugeMatrix_of_fderiv_eq_zero b τ hτ _
    (fderiv_plaquetteAction_twistField_curvatureBackground_eq_zero τ hτ c hq) m k

omit [Nonempty ι] [Fintype κ] [DecidableEq κ] in
/-- **Every site off the roots of depth `k` is the site of a column of `D`**, with any basis
index: the column of its depth, the `d < k` with `x` a root of depth `d` and not of
depth `d + 1`. -/
theorem towerGaugeIndex.exists_site_eq {L N K k : ℕ} [NeZero L] [NeZero N] (hk : k ≤ K)
    {x : ι → ZMod (towerSize L N K)} (hx : x ∉ towerRoots L N K k) (a : κ) :
    ∃ g : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1),
      towerGaugeIndex.site g = x ∧ towerGaugeIndex.basisIndex g = a := by
  classical
  have h0 : x ∈ towerRoots L N K 0 :=
    (mem_towerRoots_iff (show K - 0 = K by omega)).2 ⟨x, by rw [levelEmbedN_self_eq_id]; rfl⟩
  have hk0 : k ≠ 0 := by rintro rfl; exact hx h0
  have hex : ∃ d, x ∉ towerRoots L N K (d + 1) ∧ d < k :=
    ⟨k - 1, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)], by omega⟩
  obtain ⟨⟨hd1, hdk⟩, hmin⟩ := (⟨Nat.find_spec hex, fun _ h ↦ Nat.find_min hex h⟩ :
    (x ∉ towerRoots L N K (Nat.find hex + 1) ∧ Nat.find hex < k) ∧
      ∀ d' < Nat.find hex, ¬(x ∉ towerRoots L N K (d' + 1) ∧ d' < k))
  generalize Nat.find hex = d at hd1 hdk hmin
  rcases d with _ | d
  · exact ⟨.inl (⟨x, h0, hd1, hdk⟩, a), rfl, rfl⟩
  · have hmem : x ∈ towerRoots L N K (d + 1) := by
      by_contra h
      exact hmin d (Nat.lt_succ_self d) ⟨h, by omega⟩
    exact ⟨.inr ⟨⟨d, by omega⟩, (⟨x, hmem, hd1, hdk⟩, a)⟩, rfl, rfl⟩

omit [Nonempty ι] [DecidableEq κ] in
/-- **A gauge direction fixing the roots of depth `k` is a combination of the columns of `D`**:
`repr (D(U) ω) = D_k c` with `c_g` the `b`-coordinate of `ω` at the site of `g`. -/
theorem repr_gaugeDirection_eq_towerGaugeMatrix_mulVec {L N K k : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (hk : k ≤ K)
    {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A}
    (hω : ∀ x ∈ towerRoots L N K k, ω x = 0) :
    ⇑((levelBasis b K).repr (gaugeDirection (Pi.single · 1) U ω)) =
      towerGaugeMatrix b U k *ᵥ fun g ↦
        b.repr (ω (towerGaugeIndex.site g)) (towerGaugeIndex.basisIndex g) := by
  classical
  set c := fun g : towerGaugeIndex ι κ L N K k 0 ⊕
      Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1) ↦
    b.repr (ω (towerGaugeIndex.site g)) (towerGaugeIndex.basisIndex g)
  have hdec : ω = ∑ g, c g • Pi.single (towerGaugeIndex.site g)
      (b (towerGaugeIndex.basisIndex g)) := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : y ∈ towerRoots L N K k
    · rw [hω y hy]
      refine (Finset.sum_eq_zero fun g _ ↦ ?_).symm
      rw [Pi.smul_apply, Pi.single_eq_of_ne
        (fun h ↦ towerGaugeIndex.site_notMem hk g (by rw [← h]; exact hy)), smul_zero]
    · choose φ hφs hφa using fun a ↦ towerGaugeIndex.exists_site_eq (κ := κ) hk hy a
      have hinj : Function.Injective φ := fun a a' h ↦ by rw [← hφa a, ← hφa a', h]
      rw [← Fintype.sum_of_injective φ hinj (fun a ↦ b.repr (ω y) a • b a) _ ?_ ?_,
        b.sum_repr]
      · intro g hg
        rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
        intro h
        exact hg ⟨towerGaugeIndex.basisIndex g, towerGaugeIndex.eq_of_site_eq hk
          ((hφs _).trans h) (hφa _)⟩
      · intro a
        simp only [c, Pi.smul_apply, hφs, hφa, Pi.single_eq_same]
  conv_lhs => rw [hdec]
  funext r
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, towerGaugeMatrix, of_apply]
  exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _

omit [Nonempty ι] in
/-- **The null unrestricted gauge directions are gauge directions of the tower** (the root
renormalisation: `hV` of `Matrix.towerLogNormaliser_eq_regulated_of_coercive` for
`V = range (repr ∘ D(U))`): there is `r > 0` such that at every background whose loops of every
level are within `r` of `1`, for every `k ≤ K`, if the form `A` annihilates the gauge directions
and every gauge function of level `K - k` covariantly constant for the averaged field lifts to one
of the finest torus covariantly constant for `U`, then every `v = repr (D(U) ω)` with
`vᵀ A v + ‖Q_k v‖² = 0` is `D_k ω'`: `Q_k v` is `D(Ū^{K-k}) (ω ∘ ρ)`
(`exists_towerAverageDeriv_gaugeDirection`), so `ω ∘ ρ` lifts to `ω̃` with `D(U) ω̃ = 0`, and
`ω - ω̃` fixes the roots. -/
theorem exists_eq_towerGaugeMatrix_mulVec_of_lift (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      TowerLoopsNear A L N K r U → ∀ k ≤ K,
      ∀ Amat : Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℝ,
      (∀ ω, Amat *ᵥ ⇑((levelBasis b K).repr (gaugeDirection (Pi.single · 1) U ω)) = 0) →
      (∀ ωc : (ι → ZMod (towerSize L N (K - k))) → selfAdjoint A,
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - k)) ωc = 0 →
        ∃ ω, gaugeDirection (Pi.single · 1) U ω = 0 ∧ ω ∘ levelEmbedN L N K (K - k) = ωc) →
      ∀ v ∈ Set.range fun ω ↦ ⇑((levelBasis b K).repr (gaugeDirection (Pi.single · 1) U ω)),
        v ⬝ᵥ (Amat *ᵥ v) + (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) k *ᵥ v) ⬝ᵥ (Matrix.towerConstraint
            (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U) k *ᵥ v) = 0 →
        ∃ ω', v = towerGaugeMatrix b U k *ᵥ ω' := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerConstraint_gaussianStepMatrix_uniform (ι := ι) (A := A)
    (L := L) b
  obtain ⟨r₂, hr₂, H₂⟩ := exists_towerAverageDeriv_gaugeDirection (ι := ι) (A := A) (L := L)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ U hU k hk Amat hA hlift v hv hnull ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_left _ _)
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_right _ _)
  obtain ⟨ω, rfl⟩ := hv
  rw [hA ω, dotProduct_zero, zero_add] at hnull
  have hQv := dotProduct_self_eq_zero.1 hnull
  rw [H₁ N K U hU₁ k hk, LinearMap.toMatrix_mulVec_repr] at hQv
  change ⇑((levelBasis b (K - k)).repr
    (towerAverageDeriv U (K - k) (gaugeDirection (Pi.single · 1) U ω))) = 0 at hQv
  rw [H₂ N K U hU₂ (Nat.sub_le K k) ω] at hQv
  have hDc : gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - k))
      (ω ∘ levelEmbedN L N K (K - k)) = 0 := by
    have h : (levelBasis b (K - k)).repr (gaugeDirection (Pi.single · 1)
        (levelFieldN A L N K U (K - k)) (ω ∘ levelEmbedN L N K (K - k))) = 0 :=
      Finsupp.ext fun i ↦ congrFun hQv i
    exact (LinearEquiv.map_eq_zero_iff _).1 h
  obtain ⟨ω₀, hω₀, hω₀c⟩ := hlift _ hDc
  have hroot : ∀ x ∈ towerRoots L N K k, (ω - ω₀) x = 0 := by
    intro x hx
    obtain ⟨w, rfl⟩ := (mem_towerRoots_iff rfl).1 hx
    rw [Pi.sub_apply, sub_eq_zero]
    exact (congrFun hω₀c w).symm
  refine ⟨fun g ↦ b.repr ((ω - ω₀) (towerGaugeIndex.site g)) (towerGaugeIndex.basisIndex g), ?_⟩
  change ⇑((levelBasis b K).repr (gaugeDirection (Pi.single · 1) U ω)) = _
  rw [← repr_gaugeDirection_eq_towerGaugeMatrix_mulVec b U hk hroot, map_sub, hω₀, sub_zero]

/-- **The root renormalisation at the constant curvature backgrounds** (`hV` for the unrestricted
gauge directions `V = range (repr ∘ D(U_s))`): there is `κ₀ > 0` such that on every tower, at
every background `U_s` with fluxes quantized along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for the
Hessian matrix `A` of the plaquette action of a trace and every `k ≤ K`, every `v = repr (D(U_s) ω)`
with `vᵀ A v + ‖Q_k v‖² = 0` is a gauge direction `D_k ω'` of the tower
(`exists_eq_towerGaugeMatrix_mulVec_of_lift`, with `A D(U_s) = 0` at the critical point and the
lift of `exists_gaugeDirection_curvatureBackground_eq_zero_comp_levelEmbedN`). -/
theorem exists_curvatureBackground_eq_towerGaugeMatrix_mulVec (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ U, U = curvatureBackground L N K t₀ θ c s →
      ∀ k ≤ K,
      ∀ v ∈ Set.range fun ω ↦ ⇑((levelBasis b K).repr (gaugeDirection (Pi.single · 1) U ω)),
        v ⬝ᵥ (towerHessianMatrix b τ Finset.univ U k 0 *ᵥ v) +
          (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U) k *ᵥ v) ⬝ᵥ (Matrix.towerConstraint
              (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U) k *ᵥ v) = 0 →
        ∃ ω', v = towerGaugeMatrix b U k *ᵥ ω' := by
  have hCl0 : 0 ≤ loopFluxConst ι L := loopFluxConst_nonneg L
  obtain ⟨r, hr, H⟩ := exists_eq_towerGaugeMatrix_mulVec_of_lift (ι := ι) (A := A) L b
  obtain ⟨κ₃, hκ₃, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr
  refine ⟨min κ₃ (Real.pi / (2 * (loopFluxConst ι L + 1))), lt_min hκ₃ (by positivity),
    fun N K _ t₀ θ c s Θ hq hΘ hκ U hU k hk ↦ ?_⟩
  subst hU
  exact H N K _ (Hl N K t₀ θ c s Θ hq hΘ (hκ.trans (min_le_left _ _))) k hk _
    (towerHessianMatrix_mulVec_repr_gaugeDirection_of_fderiv_eq_zero b τ hτ _
      (fderiv_plaquetteAction_twistField_curvatureBackground_eq_zero τ hτ c hq) k).2
    (fun ωc hωc ↦ exists_gaugeDirection_curvatureBackground_eq_zero_comp_levelEmbedN hq hΘ
      (hκ.trans (min_le_right _ _)) (Nat.sub_le K k) hωc)

omit [Nonempty ι] [DecidableEq κ] in
/-- **Witness of the hypotheses on `R`** of `towerLogNormaliser_eq_regulated_curvatureBackground`:
for every background, level `i` and matrix `X`, the orthogonal projection onto `XᵀX N`, `N` the
coordinates of the gauge functions with `Q'_i μ = 0`, fixes their Laplacians, every `R f` is one
of them, and it kills the vectors orthogonal to them (`Matrix.exists_projection_laplacian`). -/
theorem exists_projection_laplacian_towerGaugeAverage {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ)
    (X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ) :
    ∃ R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      (∀ μ, towerGaugeAverage F U i (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
        R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) ∧
      (∀ f, ∃ μ, towerGaugeAverage F U i (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧
        Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) ∧
      ∀ v, (∀ μ, towerGaugeAverage F U i (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
        v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0 := by
  let gf : ((ι → ZMod (towerSize L N K)) × κ → ℝ) →ₗ[ℝ]
      (ι → ZMod (towerSize L N K)) → selfAdjoint A :=
    { toFun := fun μ x ↦ ∑ a, μ (x, a) • b a
      map_add' := fun μ ν ↦ by
        funext x
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r μ ↦ by
        funext x
        simp [Finset.smul_sum, mul_smul] }
  obtain ⟨R, -, hRN, hsol, hkill⟩ :=
    Matrix.exists_projection_laplacian X (LinearMap.ker (towerGaugeAverage F U i ∘ₗ gf))
  exact ⟨R, fun μ hμ ↦ hRN μ (LinearMap.mem_ker.2 hμ),
    fun f ↦ let ⟨μ, hμ, h⟩ := hsol f; ⟨μ, LinearMap.mem_ker.1 hμ, h⟩,
    fun v hv ↦ hkill v fun μ hμ ↦ hv μ (LinearMap.mem_ker.1 hμ)⟩

/-- **The positivity of the regulated form at the constant curvature backgrounds** (the single
positivity `hPD` of `Matrix.towerLogNormaliser_eq_regulated_of_posDef`): there is `κ₀ > 0` such
that for `L ≥ 2`, every choice of contours `F` and every tower, at every background `U = U_s`
with fluxes quantized along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, in the notation and under the
gauge-fixed coercivity of the block-sum form of
`towerLogNormaliser_eq_regulated_curvatureBackground`,
`∑ Γ x² ≤ K' (xᵀ A x + ‖R Xᵀ x‖² + w ‖Q^B x‖²)` with `Γ > 0`, `K' > 0`, `w > 0` and `R` fixing the
Laplacians of the gauge functions with `Q'_{K-k} μ = 0`, the regulated form
`A + σ_totᵀ σ_tot + w Q_kᵀ Q_k` is positive definite: `A` the Hessian matrix of the plaquette
action, `σ_tot` the composed axial slice and `Q_k` the composed constraint of the tower of
`k ≤ K` steps. The Hessian `A` alone is not assumed positive, and the bound `2 R < L N` of the
identity is not used. The coercivity passes from `Q^B` to `Q_k` modulo the unrestricted gauge
directions, whose null directions are gauge directions of the tower
(`exists_curvatureBackground_eq_towerGaugeMatrix_mulVec`), and the axial slice is nondegenerate
on these (`exists_curvatureBackground_abs_det_towerSlice_mul_towerGaugeMatrix`,
`Matrix.posDef_add_add_smul_of_forall_exists_sub_mulVec`). -/
theorem exists_curvatureBackground_posDef_towerHessianMatrix_add (L : ℕ) [NeZero L] (hL : 1 < L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N]
      (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ k ≤ K,
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage F U (K - k)) →
      ∀ (Γ : levelCoordIndex ι κ L N K → ℝ), (∀ i, 0 < Γ i) → ∀ {K' : ℝ}, 0 < K' →
      ∀ (w : ℝ), 0 < w →
      ∀ R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      (∀ μ, towerGaugeAverage F U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
        R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) →
      (∀ f, ∃ μ, towerGaugeAverage F U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧
        Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) →
      (∀ x, ∑ i, Γ i * x i ^ 2 ≤ K' * (x ⬝ᵥ (towerHessianMatrix b τ Finset.univ U k 0 *ᵥ x) +
        ∑ g, (R *ᵥ (Xᵀ *ᵥ x)) g ^ 2 + w * ((QB *ᵥ x) ⬝ᵥ (QB *ᵥ x)))) →
      (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S + w • (Qᵀ * Q)).PosDef := by
  obtain ⟨κ₁, hκ₁, Hσ⟩ :=
    exists_curvatureBackground_abs_det_towerSlice_mul_towerGaugeMatrix (A := A) L b ho ho'
  obtain ⟨κ₈, hκ₈, HV⟩ := exists_curvatureBackground_eq_towerGaugeMatrix_mulVec (ι := ι) L b τ hτ
  obtain ⟨r₅, hr₅, H₅⟩ := exists_towerBlockSumAverage_gaugeDirection (ι := ι) (A := A) (L := L)
  obtain ⟨r₆, hr₆, H₆⟩ := exists_towerBlockSumAverage_eq_sub (ι := ι) (A := A) (L := L)
  obtain ⟨r₇, hr₇, H₇⟩ := exists_towerConstraint_gaussianStepMatrix_uniform (ι := ι) (A := A)
    (L := L) b
  set r := min (1 / 4) (min r₅ (min r₆ r₇))
  have hr : 0 < r := lt_min (by norm_num) (lt_min hr₅ (lt_min hr₆ hr₇))
  obtain ⟨κ₃, hκ₃, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr
  refine ⟨min κ₁ (min κ₃ κ₈), lt_min hκ₁ (lt_min hκ₃ hκ₈),
    fun N K _ t₀ θ c s Θ hq hΘ hκ U hU k hk Q hQ S hS X hX QB hQB Γ hΓ K' hK' w hw R hRN
      hsol hfix ↦ ?_⟩
  subst hU hQ hS hX hQB
  have h₁ := hκ.trans (min_le_left _ _)
  have h₃ := (hκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₈ := (hκ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hUr := Hl N K t₀ θ c s Θ hq hΘ h₃
  have hUle {r' : ℝ} (h : r ≤ r') :
      TowerLoopsNear A L N K r' (curvatureBackground L N K t₀ θ c s) :=
    fun i hi c' t ht ↦ (hUr i hi c' t ht).trans_le h
  have hU₄ := hUle (min_le_left _ _)
  have hU₅ := hUle ((min_le_right _ _).trans (min_le_left _ _))
  have hU₆ := hUle ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hU₇ := hUle ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hA := (towerHessianMatrix_curvatureBackground b τ hτ c hq k k).1
  have hHD := (towerHessianMatrix_mulVec_repr_gaugeDirection_of_fderiv_eq_zero b τ hτ _
    (fderiv_plaquetteAction_twistField_curvatureBackground_eq_zero τ hτ c hq) k).2
  -- the gauge function of coordinates `μ` and the columns of `X`
  let gf : ((ι → ZMod (towerSize L N K)) × κ → ℝ) → (ι → ZMod (towerSize L N K)) →
      selfAdjoint A := fun μ x ↦ ∑ a, μ (x, a) • b a
  have hXcol (μ : (ι → ZMod (towerSize L N K)) × κ → ℝ) :
      Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
        (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r) *ᵥ μ =
      ⇑((levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) (curvatureBackground L N K t₀ θ c s) (gf μ))) := by
    have hdec : gf μ = ∑ g, μ g • Pi.single g.1 (b g.2) := by
      funext y
      rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single y
        (fun x _ hx ↦ Finset.sum_eq_zero fun a _ ↦ by
          rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hx), smul_zero])
        (fun h ↦ absurd (Finset.mem_univ y) h)]
      simp only [gf, Pi.smul_apply, Pi.single_eq_same]
    rw [hdec]
    funext r'
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, of_apply]
    exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _
  have HV' := HV N K t₀ θ c s Θ hq hΘ h₈ _ rfl k hk
  -- step 1: the gauge-fixed bound gives coercivity of `Q^B` modulo the gauge functions of `N`
  have hB1 := Matrix.forall_exists_sub_le_of_gaugeFixed _ R hA _
    {μ | towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k) (gf μ) = 0} Γ K' w hRN
    (fun f ↦ let ⟨μ, h₁, h₂⟩ := hsol f; ⟨μ, h₁, h₂⟩) (fun μ ↦ by rw [hXcol, hHD])
    (fun μ hμ ↦ by
      rw [hXcol, LinearMap.toMatrix_mulVec_repr, (H₅ N K _ hU₅ hF (Nat.sub_le K k) _).1]
      simp only [Set.mem_ofPred_eq] at hμ
      simp [hμ]) hfix
  -- the coercivity of `Q_k` modulo the unrestricted gauge directions
  have hQk : ∀ x, ∃ v ∈ Set.range fun ω ↦ ⇑((levelBasis b K).repr
      (gaugeDirection (Pi.single · 1) (curvatureBackground L N K t₀ θ c s) ω)),
      ∑ i, Γ i * (x - v) i ^ 2 ≤ K' * (x ⬝ᵥ (towerHessianMatrix b τ Finset.univ
        (curvatureBackground L N K t₀ θ c s) k 0 *ᵥ x) +
          w * ((Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k *ᵥ x) ⬝ᵥ
          (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k *ᵥ x))) := by
    rw [H₇ N K _ hU₇ k hk]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · intro x
      obtain ⟨μ, -, hμ⟩ := hB1 x
      refine ⟨_, ⟨gf μ, (hXcol μ).symm⟩, ?_⟩
      simpa only [Nat.sub_zero, towerBlockSumAverage_self, towerAverageDeriv_self,
        ContinuousLinearMap.coe_id] using hμ
    · have hi : K - k < K := by omega
      set U := curvatureBackground L N K t₀ θ c s with hUdef
      set H := towerHessianMatrix b τ Finset.univ U k 0 with hHdef
      have hE (Y : FineField ι A L N K) :
          ⇑((levelBasis b K).repr Y) = (levelBasis b K).equivFun Y :=
        (Module.Basis.equivFun_apply _ _).symm
      have hE' (y : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → selfAdjoint A) :
          ⇑((levelBasis b (K - k)).repr y) = (levelBasis b (K - k)).equivFun y :=
        (Module.Basis.equivFun_apply _ _).symm
      have hT := LinearMap.forall_exists_sub_le_of_eq_sub_comp (R := ℝ)
        (Q := (towerAverageDeriv U (K - k)).toLinearMap) (QB := towerBlockSumAverage F U (K - k))
        (D := (gaugeDirection (Pi.single · 1) U).toLinearMap)
        (Dbar := (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - k))).toLinearMap)
        (Λ := towerContourPotential F U (K - k)) (Q' := towerGaugeAverage F U (K - k))
        (ρ := LinearMap.funLeft ℝ (selfAdjoint A) (levelEmbedN L N K (K - k)))
        (LinearMap.ext fun Y ↦ H₆ N K U hU₆ F (Nat.sub_le K k) Y)
        (LinearMap.ext fun ω ↦ (H₅ N K U hU₅ hF (Nat.sub_le K k) ω).1)
        (LinearMap.ext fun ω ↦ (H₅ N K U hU₅ hF (Nat.sub_le K k) ω).2)
        (fun z ↦ exists_towerGaugeAverage_eq hL hF le_rfl hU₄ hi z)
        (a := fun Y ↦ (levelBasis b K).equivFun Y ⬝ᵥ (H *ᵥ (levelBasis b K).equivFun Y))
        (fun Y ω ↦ by
          have h0 : H *ᵥ (levelBasis b K).equivFun (gaugeDirection (Pi.single · 1) U ω) = 0 := by
            rw [← hE]
            exact hHD ω
          have h1 : (levelBasis b K).equivFun (gaugeDirection (Pi.single · 1) U ω) ⬝ᵥ
              (H *ᵥ (levelBasis b K).equivFun Y) = 0 := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hA, h0, zero_dotProduct]
          change (levelBasis b K).equivFun (Y - gaugeDirection (Pi.single · 1) U ω) ⬝ᵥ
              (H *ᵥ (levelBasis b K).equivFun (Y - gaugeDirection (Pi.single · 1) U ω)) = _
          rw [map_sub, mulVec_sub, h0, sub_zero, sub_dotProduct, h1, sub_zero])
        (fun Y ↦ ∑ i, Γ i * (levelBasis b K).equivFun Y i ^ 2)
        (fun y ↦ w * ((levelBasis b (K - k)).equivFun y ⬝ᵥ (levelBasis b (K - k)).equivFun y))
        K' (fun Y ↦ by
          obtain ⟨μ, -, hμ⟩ := hB1 ((levelBasis b K).equivFun Y)
          refine ⟨gf μ, ?_⟩
          rw [hXcol, hE, ← hE, LinearMap.toMatrix_mulVec_repr, hE', hE] at hμ
          change ∑ i, Γ i * (levelBasis b K).equivFun
              (Y - gaugeDirection (Pi.single · 1) U (gf μ)) i ^ 2 ≤ _
          rwa [map_sub])
      intro x
      obtain ⟨ω, hω⟩ := hT ((levelBasis b K).equivFun.symm x)
      refine ⟨_, ⟨ω, rfl⟩, ?_⟩
      have hx : (levelBasis b K).equivFun ((levelBasis b K).equivFun.symm x) = x :=
        LinearEquiv.apply_symm_apply _ x
      have hQx : LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
          (towerAverageDeriv U (K - k)).toLinearMap *ᵥ x =
            (levelBasis b (K - k)).equivFun
              (towerAverageDeriv U (K - k) ((levelBasis b K).equivFun.symm x)) := by
        conv_lhs => rw [← hx, ← hE]
        rw [LinearMap.toMatrix_mulVec_repr, hE']
        rfl
      change ∑ i, Γ i * (levelBasis b K).equivFun ((levelBasis b K).equivFun.symm x -
          gaugeDirection (Pi.single · 1) U ω) i ^ 2 ≤ K' * ((levelBasis b K).equivFun
            ((levelBasis b K).equivFun.symm x) ⬝ᵥ (H *ᵥ (levelBasis b K).equivFun
              ((levelBasis b K).equivFun.symm x)) + _) at hω
      rw [map_sub, hx, ← hE] at hω
      rw [hQx]
      exact hω
  have hσD := Hσ N K t₀ θ c s Θ hq hΘ h₁ k hk
  refine Matrix.posDef_add_add_smul_of_forall_exists_sub_mulVec hA _
    (isUnit_iff_ne_zero.2 (abs_pos.1 (lt_of_lt_of_eq one_pos hσD.symm))) Γ hΓ hK' _ w ?_ hQk
  rintro v ⟨ω, rfl⟩ h
  refine HV' _ ⟨ω, rfl⟩ ?_
  rw [hHD ω, dotProduct_zero, zero_add] at h ⊢
  exact (mul_eq_zero.1 h).resolve_left hw.ne'

/-- **The regulated tower identity at the constant curvature backgrounds** (CMP-ID, exact form):
there is `κ₀ > 0` such that for `L ≥ 2`, every choice of contours `F` and every tower with
`2 R < L N`, at every background `U = U_s` with fluxes quantized along `t₀` and
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for the axial slices `σ₀`, `σ_j` of the levels, the Hessian matrix `A` of
the plaquette action of a trace with zero multipliers, the composed constraint `Q_k` of every tower
of `k ≤ K` steps, the matrix `X` of all the gauge directions `D(U)(δ_x b_a)` and the matrix `Q^B`
of the block-sum average of level `K - k` (`towerBlockSumAverage F U (K - k)`), and every weight
`w > 0`, if the block-sum form is coercive in the gauge-fixed form of the flat coercivity
(`Multiscale.exists_sum_mul_norm_sq_le_gaugeFixed_one`),
`∑ Γ x² ≤ K' (xᵀ A x + ‖R Xᵀ x‖² + w ‖Q^B x‖²)` with `Γ > 0`, `K' > 0` and `R` fixing the
Laplacians `XᵀX μ` of the gauge functions `μ` with `Q'_{K-k} μ = 0` (and every `R f` one of them),
then
`∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det (A + σ_totᵀ σ_tot + w Q_kᵀ Q_k)
  + ½ log det (w + M(A + σ_totᵀ σ_tot, Q_k))`.
The source form (CMP-ID at `d = 4`) is `w = 1`; the weight of the background coercivity in
dimension `d` is `m^{d-4}`, `m = L^k` (Codex rs21 (9.3)); the coercivity of weight `w` is the
positivity of the form regulated by `w Q_kᵀ Q_k`, so the regulator carries the weight.
The gauge-fixed bound gives coercivity modulo the gauge functions with `Q' μ = 0`
(`Matrix.forall_exists_sub_le_of_gaugeFixed`), which passes from `Q^B` to `Q_k` with the same
constant (`LinearMap.forall_exists_sub_le_of_eq_sub_comp`, with (L1)–(L3) of Wave 2A and `Q'` onto,
`exists_towerGaugeAverage_eq`); the null unrestricted gauge directions are those of the tower
(`exists_curvatureBackground_eq_towerGaugeMatrix_mulVec`). -/
theorem towerLogNormaliser_eq_regulated_curvatureBackground (L : ℕ) [NeZero L] (hL : 1 < L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ k ≤ K,
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage F U (K - k)) →
      ∀ (Γ : levelCoordIndex ι κ L N K → ℝ), (∀ i, 0 < Γ i) → ∀ {K' : ℝ}, 0 < K' →
      ∀ (w : ℝ), 0 < w →
      ∀ R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      (∀ μ, towerGaugeAverage F U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
        R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) →
      (∀ f, ∃ μ, towerGaugeAverage F U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧
        Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) →
      (∀ x, ∑ i, Γ i * x i ^ 2 ≤ K' * (x ⬝ᵥ (towerHessianMatrix b τ Finset.univ U k 0 *ᵥ x) +
        ∑ g, (R *ᵥ (Xᵀ *ᵥ x)) g ^ 2 + w * ((QB *ᵥ x) ⬝ᵥ (QB *ᵥ x)))) →
      Matrix.towerLogNormaliser (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U)
          (fun j ↦ (levelAxialSlice ι κ L N K o k (j + 1))ᵀ * levelAxialSlice ι κ L N K o k (j + 1))
          (towerHessianMatrix b τ Finset.univ U k 0 +
            (levelAxialSlice ι κ L N K o k 0)ᵀ * levelAxialSlice ι κ L N K o k 0) k =
        ((Fintype.card (levelCoordIndex ι κ L N (K - 0)) : ℝ) -
            Fintype.card (levelCoordIndex ι κ L N (K - k))) / 2 * Real.log (2 * Real.pi) -
          Real.log (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S + w • (Qᵀ * Q)).det / 2 +
          Real.log (w • 1 + Matrix.marginalPrecision (towerHessianMatrix b τ Finset.univ U k 0 +
            Sᵀ * S) Q).det / 2 := by
  obtain ⟨κ₁, hκ₁, Hσ⟩ :=
    exists_curvatureBackground_abs_det_towerSlice_mul_towerGaugeMatrix (A := A) L b ho ho'
  obtain ⟨κ₂, hκ₂, Hq⟩ := exists_curvatureBackground_isUnit_det_gaussianStepMatrix (ι := ι) L b
  obtain ⟨r₃, hr₃, HQ⟩ := exists_towerConstraint_mul_towerGaugeMatrix_uniform (ι := ι) (A := A)
    (L := L) b
  obtain ⟨κ₃, hκ₃, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr₃
  obtain ⟨κ₄, hκ₄, HP⟩ :=
    exists_curvatureBackground_posDef_towerHessianMatrix_add (ι := ι) L hL b τ hτ ho ho' hF
  refine ⟨min κ₁ (min κ₂ (min κ₃ κ₄)), lt_min hκ₁ (lt_min hκ₂ (lt_min hκ₃ hκ₄)),
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ U hU k hk Q hQ S hS X hX QB hQB Γ hΓ K' hK' w hw R hRN
      hsol hfix ↦ ?_⟩
  have h₁ := hκ.trans (min_le_left _ _)
  have h₂ := (hκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₃ := ((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₄ := ((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hPD := HP N K t₀ θ c s Θ hq hΘ h₄ U hU k hk Q hQ S hS X hX QB hQB Γ hΓ
    (show (0 : ℝ) < K' from hK') w hw R hRN hsol hfix
  have e : Qᵀ * (w • (1 : Matrix (levelCoordIndex ι κ L N (K - k))
      (levelCoordIndex ι κ L N (K - k)) ℝ)) * Q = w • (Qᵀ * Q) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← e] at hPD ⊢
  subst hU hQ hS
  obtain ⟨hA, hAD⟩ := towerHessianMatrix_curvatureBackground b τ hτ c hq k k
  exact Matrix.towerLogNormaliser_eq_regulated_of_posDef
    (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
    (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) hA
    (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k
    (fun j hj ↦ Hq N K hN t₀ θ c s Θ hq hΘ h₂ j (hj.trans_le hk)) hAD
    (HQ N K _ (Hl N K t₀ θ c s Θ hq hΘ h₃) k hk) (Hσ N K t₀ θ c s Θ hq hΘ h₁ k hk) _ hPD

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_curvatureBackground_posDef_towerHessianMatrix_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_curvatureBackground_posDef_towerHessianMatrix_add
