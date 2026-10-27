/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation
public import GibbsMeasure.Model.LatticeGauge.LinearisedAverageKernel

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

Searched: carrier: `levelFieldN_succ` (`TowerLevelBound`), `levelCoord`, `towerAverageDeriv`,
`analyticAt_coe_blockAverage_of_arg`, `analyticAt_levelCoord` (`TowerFluctuation`).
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

end LatticeGauge
