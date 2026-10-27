/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation
public import GibbsMeasure.Model.LatticeGauge.LinearisedAverageKernel
public import GibbsMeasure.Model.LatticeGauge.BackgroundField

/-!
# The one-step linearised averages of the tower and the chain rule

At a background `W` of the torus `(ℤ/LM)^ι`, the **one-step coordinate** is the
right-trivialised block average of the twisted field,
`stepCoord L M W Y = arg (M(exp (i Y) W) M(W)⁻¹)` on the coarse links (`torusBlockAverageMap`),
and the **one-step linearised average** `q(W) = stepAverageDeriv L M W` its derivative at `Y = 0`.

* `gaugeDirection_apply`: the gauge directions `D(W)` of `TowerFluctuation` are the covariant
  gradient `gaugeGenerator` of `LinearisedAverageKernel`, bundled as a continuous linear map.
* `exists_towerAverageDeriv_eq_comp`: **the chain rule**: there is `r > 0` such that at every
  background whose loops of every level are within `r` of `1`, the linearised average of level
  `i < K` is `Q_i(U) = q(Ū^{i+1}(U)) ∘ Q_{i+1}(U)`, `q` at the averaged field of level `i + 1`.
  With `Q_K = id` (`towerAverageDeriv_self`), `Q_{K-m}(U) = q_{K-m} ∘ ⋯ ∘ q_{K-1}`: the composed
  constraint of the Gaussian tower (`Matrix.towerConstraint`) at the actual background, as linear
  maps.
* `coe_stepAverageDeriv_one`: **at the flat field `q(1)` is W94's linear block average**
  `linearAverageC` (`BackgroundField`), whose tower is W94's `iterLinearAverageC` with the
  nondegeneracy `eq_zero_of_mem_towerAxialFields`.

Searched: carrier: `levelFieldN_succ` (`TowerLevelBound`), `levelCoord`, `towerAverageDeriv`,
`analyticAt_coe_blockAverage_of_arg`, `analyticAt_levelCoord` (`TowerFluctuation`),
`hasDerivAt_argSelfAdjoint_blockAverage_twistField` (`LinearisedAverage`), `linearAverageC`,
`pathGens` (`BackgroundField`), `gaugeGenerator` (`LinearisedAverageKernel`).
-/

@[expose] public section

open Complex Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

section Gauge

variable {X : Type*} [AddGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

omit [Fintype ι] [LinearOrder ι] in
/-- **The gauge directions are W94's covariant gradient**: `gaugeDirection e W` is the continuous
linear bundling of `gaugeGenerator e W`. -/
theorem gaugeDirection_apply (ω : X → selfAdjoint A) :
    gaugeDirection e W ω = gaugeGenerator e W ω := by
  funext l
  ext
  rw [coe_gaugeDirection_apply, coe_gaugeGenerator, unitaryConj_apply, LatticeLink.target]

end Gauge

section Step

variable (L M : ℕ) (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)

/-- **The one-step coordinate at the background `W`**: the right-trivialised block average of the
twisted field, `arg (M(exp (i Y) W) M(W)⁻¹)` on every coarse link. -/
noncomputable def stepCoord (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    LatticeLink (ι → ZMod M) ι → selfAdjoint A :=
  fun c ↦ Unitary.argSelfAdjoint
    (torusBlockAverageMap L M (twistField W Y) c * (torusBlockAverageMap L M W c)⁻¹)

/-- **The one-step linearised average at the background `W`**: the derivative of `stepCoord` at
`Y = 0`. -/
noncomputable def stepAverageDeriv :=
  fderiv ℝ (stepCoord L M W) 0

end Step

section Chain

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
@[simp]
theorem levelCoord_zero (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ) :
    levelCoord U i 0 = 0 := by
  funext c
  simp [levelCoord, twistField_zero, Unitary.argSelfAdjoint_one]

theorem towerAverageDeriv_self (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    towerAverageDeriv U K = ContinuousLinearMap.id ℝ (FineField ι A L N K) := by
  have hev : levelCoord U K =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : FineField ι A L N K) Real.pi_pos] with Y hY
    funext l
    have hl : ‖Y l‖ < Real.pi :=
      (norm_le_pi_norm Y l).trans_lt (by simpa [dist_zero_right] using hY)
    simp only [levelCoord, levelFieldN_self, twistField, mul_inv_cancel_right, id]
    exact argSelfAdjoint_expUnitary hl
  rw [towerAverageDeriv, hev.fderiv_eq, fderiv_id]

/-- **The chain rule of the tower**: there is `r > 0` such that at every background whose loops of
every level are within `r` of `1`, `Q_i(U) = q(Ū^{i+1}(U)) ∘ Q_{i+1}(U)` for every `i < K`. -/
theorem exists_towerAverageDeriv_eq_comp : ∃ r > 0,
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      TowerLoopsNear A L N K r U → ∀ {i : ℕ}, i < K →
        towerAverageDeriv U i =
          (stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1))).comp
            (towerAverageDeriv U (i + 1)) := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨r, hr, fun U hU i hi ↦ ?_⟩
  set W : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → unitary A :=
    levelFieldN A L N K U (i + 1) with hW
  have hF : ∀ l, AnalyticAt ℝ (fun Y : FineField ι A L N K ↦ (twistField U Y l : A)) 0 :=
    fun l ↦ analyticAt_coe_twistField U l 0
  have hU0 : TowerLoopsNear A L N K r (twistField U (0 : FineField ι A L N K)) := by
    rwa [twistField_zero]
  -- the linearised average of level `i + 1`
  have hQ : HasFDerivAt (levelCoord U (i + 1)) (towerAverageDeriv U (i + 1)) 0 :=
    (analyticAt_levelCoord U hr (fun hf h₀ ↦ H hf h₀) hU (by omega)).differentiableAt.hasFDerivAt
  -- the one-step coordinate is analytic at `0`
  have hS : AnalyticAt ℝ (stepCoord L (towerSize L N i) W) 0 := by
    change AnalyticAt ℝ (fun Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A ↦
      fun c ↦ Unitary.argSelfAdjoint (torusBlockAverageMap L (towerSize L N i) (twistField W Y) c *
        (torusBlockAverageMap L (towerSize L N i) W c)⁻¹)) 0
    refine analyticAt_pi_iff.2 fun c ↦ AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun Y ↦ torusBlockAverageMap L (towerSize L N i) (twistField W Y) c *
      (torusBlockAverageMap L (towerSize L N i) W c)⁻¹) ?_ ?_
    · simp only [Submonoid.coe_mul]
      refine AnalyticAt.mul ?_ analyticAt_const
      exact analyticAt_coe_blockAverage_of_arg (Pi.single · 1) (fun hf h₀ ↦ H hf h₀) L
        (fun l ↦ analyticAt_coe_twistField W l 0) _ _ (fun t ht ↦ by
          rw [twistField_zero]
          exact hU i hi c t ht)
    · have h0 : twistField W 0 = W := twistField_zero W
      change ‖((torusBlockAverageMap L (towerSize L N i) (twistField W 0) c *
        (torusBlockAverageMap L (towerSize L N i) W c)⁻¹ : unitary A) : A) - 1‖ < r
      rw [h0, mul_inv_cancel]
      simpa using hr
  -- the averaged field of level `i + 1` of the twisted field is the twisted averaged field
  have hcont (l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι) : ContinuousAt
      (fun Y : FineField ι A L N K ↦ ((levelFieldN A L N K (twistField U Y) (i + 1) l *
        (W l)⁻¹ : unitary A) : A)) 0 := by
    simp only [Submonoid.coe_mul]
    exact ((analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H hf h₀) hF hU0 (by omega)
      l).continuousAt).mul continuousAt_const
  have hl : ∀ l, ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K), ‖((levelFieldN A L N K
      (twistField U Y) (i + 1) l * (W l)⁻¹ : unitary A) : A) - 1‖ < 2 := fun l ↦ by
    have h₀ : ‖((levelFieldN A L N K (twistField U 0) (i + 1) l * (W l)⁻¹ : unitary A) : A) -
        1‖ = 0 := by
      rw [twistField_zero, hW, mul_inv_cancel]
      simp
    have hc : ContinuousAt (fun Y : FineField ι A L N K ↦ ‖((levelFieldN A L N K
        (twistField U Y) (i + 1) l * (W l)⁻¹ : unitary A) : A) - 1‖) 0 :=
      ((hcont l).sub continuousAt_const).norm
    exact hc.eventually (gt_mem_nhds (lt_of_eq_of_lt h₀ two_pos))
  have hev : levelCoord U i =ᶠ[𝓝 0] (stepCoord L (towerSize L N i) W) ∘ (levelCoord U (i + 1)) := by
    filter_upwards [eventually_all.2 hl] with Y hY
    have htw : twistField W (levelCoord U (i + 1) Y) =
        levelFieldN A L N K (twistField U Y) (i + 1) := by
      funext l
      simp only [twistField, levelCoord]
      rw [expUnitary_argSelfAdjoint (hY l), inv_mul_cancel_right]
    funext c
    change Unitary.argSelfAdjoint (levelFieldN A L N K (twistField U Y) i c *
        (levelFieldN A L N K U i c)⁻¹) = Unitary.argSelfAdjoint
      (torusBlockAverageMap L (towerSize L N i) (twistField W (levelCoord U (i + 1) Y)) c *
        (torusBlockAverageMap L (towerSize L N i) W c)⁻¹)
    rw [htw, levelFieldN_succ _ hi, levelFieldN_succ _ hi]
  have hg : HasFDerivAt (stepCoord L (towerSize L N i) W)
      (stepAverageDeriv L (towerSize L N i) W) (levelCoord U (i + 1) 0) := by
    rw [levelCoord_zero]
    exact hS.differentiableAt.hasFDerivAt
  exact ((HasFDerivAt.comp (𝕜 := ℝ) (E := FineField ι A L N K)
    (F := LatticeLink (ι → ZMod (L * towerSize L N i)) ι → selfAdjoint A)
    (G := LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) 0 hg hQ).congr_of_eventuallyEq
      hev).fderiv

end Chain


/-! ### The one-step linearised average at the flat field -/

section Flat

omit [Fintype ι] [LinearOrder ι] in
/-- At the flat field the step generators of a self-adjoint field are `i` times its linearised
transport: `∑ pathGens Y = i h_w(Y)`. -/
theorem sum_pathGens_eq_I_smul_pathHolonomyDeriv_one {X : Type*} [AddCommGroup X] (e : ι → X)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    (pathGens e (fun l ↦ (Y l : A)) x w).sum = I • pathHolonomyDeriv 1 e Y x w := by
  induction w generalizing x with
  | nil => simp [pathHolonomyDeriv]
  | cons s w ih =>
    have h1 : stepTransport e (1 : LatticeLink X ι → unitary A) x s = 1 := by
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport]
    have hc (a : A) : unitaryConj (1 : unitary A) a = a := by simp [unitaryConj_apply]
    rw [pathGens_cons, List.sum_cons, ih, pathHolonomyDeriv, h1, hc, smul_add]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;> simp [stepGen, stepTransportDeriv, hc]

/-- **At the flat field the one-step linearised average is W94's linear block average**:
`q(1) Y = linearAverageC (Y)` on every coarse link (`BackgroundField`), the flat linearisation of
the double-contour average in every real coordinate. -/
theorem coe_stepAverageDeriv_one (L M : ℕ) [NeZero L] [NeZero M]
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    (stepAverageDeriv L M (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c : A) =
      linearAverageC L M (fun l ↦ (Y l : A)) c := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨ℓ, r', C, hr', hℓ, hℓ1, harg⟩ := exists_log_fderiv (A := A)
  set W : LatticeLink (ι → ZMod (L * M)) ι → unitary A := 1 with hW
  set y := torusBlockCenter L M c.site
  have hpath (x : ι → ZMod (L * M)) (w : List (ι × Bool)) :
      pathHolonomy (Pi.single · 1) W x w = 1 := pathHolonomy_one _ _ _
  -- the one-step coordinate is analytic at `0`
  have hS : AnalyticAt ℝ (stepCoord L M W) 0 := by
    change AnalyticAt ℝ (fun Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A ↦
      fun c ↦ Unitary.argSelfAdjoint (torusBlockAverageMap L M (twistField W Y) c *
        (torusBlockAverageMap L M W c)⁻¹)) 0
    refine analyticAt_pi_iff.2 fun c ↦ AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun Y ↦ torusBlockAverageMap L M (twistField W Y) c *
      (torusBlockAverageMap L M W c)⁻¹) ?_ ?_
    · simp only [Submonoid.coe_mul]
      refine AnalyticAt.mul ?_ analyticAt_const
      exact analyticAt_coe_blockAverage_of_arg (Pi.single · 1) (fun hf h₀ ↦ H hf h₀) L
        (fun l ↦ analyticAt_coe_twistField W l 0) _ _ (fun t _ ↦ by
          rw [twistField_zero, hpath]
          simpa using hr)
    · have h0 : twistField W 0 = W := twistField_zero W
      change ‖((torusBlockAverageMap L M (twistField W 0) c *
        (torusBlockAverageMap L M W c)⁻¹ : unitary A) : A) - 1‖ < r
      rw [h0, mul_inv_cancel]
      simpa using hr
  -- the derivative along the line `τ ↦ τ Y`, read in `A`
  have hline : HasDerivAt (fun τ : ℝ ↦ ((stepCoord L M W (τ • Y) c : selfAdjoint A) : A))
      ((stepAverageDeriv L M W Y c : selfAdjoint A) : A) 0 := by
    have hs : HasDerivAt (fun τ : ℝ ↦ τ • Y) Y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have hB : HasFDerivAt (stepCoord L M W) (stepAverageDeriv L M W) ((0 : ℝ) • Y) := by
      rw [zero_smul]
      exact hS.differentiableAt.hasFDerivAt
    have hc := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
      (F := LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
      (E := LatticeLink (ι → ZMod M) ι → selfAdjoint A) (0 : ℝ) hB hs
    exact (coordL A c).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  -- the exact derivative of the block average at the flat field
  have hex := hasDerivAt_argSelfAdjoint_blockAverage_twistField (Pi.single · 1) W hℓ hℓ1 harg
    hr' L y c.dir Y (fun t _ ↦ by rw [hpath]; simpa using hr')
  have hM : blockAverage (Pi.single · 1) L W y c.dir = 1 := by
    simp [blockAverage_eq_expUnitary_sum, hpath, Unitary.argSelfAdjoint_one]
  have hgen : blockAverageGenerator (Pi.single · 1) L W y c.dir = 0 := by
    simp [blockAverageGenerator_eq_sum, hpath, Unitary.argSelfAdjoint_one]
  have hexp : fderiv ℝ NormedSpace.exp (I • (0 : A)) = ContinuousLinearMap.id ℝ A := by
    rw [smul_zero]
    exact (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).fderiv
  have heq := hline.unique (hex.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_))
  · rw [heq, hgen, hexp, hM]
    simp only [hpath, OneMemClass.coe_one, hℓ1, ContinuousLinearMap.id_apply, mul_one,
      NormedSpace.exp_zero, one_mul, smul_zero, star_one]
    rw [linearAverageC]
    simp only [sum_pathGens_eq_I_smul_pathHolonomyDeriv_one, Complex.coe_smul]
    rfl
  · rfl

end Flat

end LatticeGauge
