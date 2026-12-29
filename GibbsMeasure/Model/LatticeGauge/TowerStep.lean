/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearization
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
  `linearAverageC` (`BackgroundField`); `linearAverageC_coe_towerAverageDeriv_one`: the averaged
  linearised fields of the flat field are W94's linear averages level by level.
* `eq_zero_of_towerAverageDeriv_one`: **ID-DL2 leaf (iv) at the flat field, in the tower axial
  gauge**: a closed fluctuation whose averaged fields lie in the axial gauge of every level and
  whose coarsest average vanishes is `0` (W94's `eq_zero_of_curlC_eq_zero` at every level).
* `levelFieldN_one`, `averageFrame_one`, `towerLoopsNear_one`: the flat field is fixed by the
  averages and has trivial loops.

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

/-- **The one-step linearised average at the background `W`**: the derivatives at `Y = 0` of the
coordinates of the coarse links, one row `q_c(W) = d/dY (stepCoord W Y c)|₀` per coarse link `c`.
Where `stepCoord W` is differentiable at `0` this is its derivative (`hasFDerivAt_stepCoord`); a
row reads only the coordinate of its own link, so a row is the derivative of that coordinate even
where another row is not differentiable. -/
noncomputable def stepAverageDeriv :
    (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) →L[ℝ]
      LatticeLink (ι → ZMod M) ι → selfAdjoint A :=
  ContinuousLinearMap.pi fun c ↦ fderiv ℝ (fun Y ↦ stepCoord L M W Y c) 0

variable {L M} in
/-- **The rows of the linearised average**: `q(W) Y (c)` is the derivative of the coordinate of
`c` alone. -/
theorem stepAverageDeriv_apply_eq_fderiv_apply
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    stepAverageDeriv L M W Y c = fderiv ℝ (fun Y ↦ stepCoord L M W Y c) 0 Y :=
  rfl

variable {L M W} [NeZero L] [NeZero M] in
/-- **Where the one-step coordinate is differentiable, so is the coordinate of every coarse
link.** -/
theorem differentiableAt_stepCoord_apply (hW : DifferentiableAt ℝ (stepCoord L M W) 0)
    (c : LatticeLink (ι → ZMod M) ι) : DifferentiableAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 :=
  (differentiableAt_pi (𝕜 := ℝ) (F' := fun _ : LatticeLink (ι → ZMod M) ι ↦ selfAdjoint A)
    (Φ := stepCoord L M W) (x := 0)).1 hW c

variable {L M W} [NeZero L] [NeZero M] in
/-- **Where the one-step coordinate is differentiable, `q(W)` is its derivative.** -/
theorem hasFDerivAt_stepCoord (hW : DifferentiableAt ℝ (stepCoord L M W) 0) :
    HasFDerivAt (stepCoord L M W) (stepAverageDeriv L M W) 0 := by
  refine (hasFDerivAt_pi' (𝕜 := ℝ) (F' := fun _ : LatticeLink (ι → ZMod M) ι ↦ selfAdjoint A)
    (Φ := stepCoord L M W) (Φ' := stepAverageDeriv L M W) (x := 0)).2 fun c ↦ ?_
  rw [stepAverageDeriv, ContinuousLinearMap.proj_pi]
  exact (differentiableAt_stepCoord_apply hW c).hasFDerivAt

end Step

section Chain

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
@[simp]
theorem levelCoord_zero (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ) :
    levelCoord U i 0 = 0 := by
  funext c
  change Unitary.argSelfAdjoint
    (levelFieldN A L N K (twistField U 0) i c * (levelFieldN A L N K U i c)⁻¹) = 0
  simp [twistField_zero, Unitary.argSelfAdjoint_one]

theorem towerAverageDeriv_self (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    towerAverageDeriv U K = ContinuousLinearMap.id ℝ (FineField ι A L N K) :=
  towerAverageDerivOfTower_self Unitary.openPartialHomeomorph (levelFieldN A L) U
    (fun V ↦ levelFieldN_self V) (by simpa [Unitary.openPartialHomeomorph] using Real.pi_pos)

omit [NeZero N] in
/-- **The chain rule of the tower, uniformly in the volume and the depth**: there is `r > 0` such
that on every tower, at every background whose loops of every level are within `r` of `1`,
`Q_i(U) = q(Ū^{i+1}(U)) ∘ Q_{i+1}(U)` for every `i < K`. -/
theorem exists_towerAverageDeriv_eq_comp_uniform : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      TowerLoopsNear A L N K r U → ∀ {i : ℕ}, i < K →
        towerAverageDeriv U i =
          (stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1))).comp
            (towerAverageDeriv U (i + 1)) := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨r, hr, fun N K _ U hU i hi ↦ ?_⟩
  set W : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → unitary A :=
    levelFieldN A L N K U (i + 1) with hW
  have hF : ∀ l, AnalyticAt ℝ (fun Y : FineField ι A L N K ↦ (twistField U Y l : A)) 0 :=
    fun l ↦ analyticAt_coe_twistField U l 0
  have hU0 : TowerLoopsNear A L N K r (twistField U (0 : FineField ι A L N K)) := by
    rwa [twistField_zero]
  -- the linearised average of level `i + 1`
  have hQ : HasFDerivAt (levelCoord U (i + 1)) (towerAverageDeriv U (i + 1)) 0 :=
    hasFDerivAt_levelCoord
      (analyticAt_levelCoord U hr (fun hf h₀ ↦ H hf h₀) hU (by omega)).differentiableAt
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
      change selfAdjoint.expUnitary (Unitary.argSelfAdjoint
        (levelFieldN A L N K (twistField U Y) (i + 1) l * (W l)⁻¹)) * W l = _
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
    exact hasFDerivAt_stepCoord hS.differentiableAt
  have hc := (HasFDerivAt.comp (𝕜 := ℝ) (E := FineField ι A L N K)
    (F := LatticeLink (ι → ZMod (L * towerSize L N i)) ι → selfAdjoint A)
    (G := LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) 0 hg hQ).congr_of_eventuallyEq
      hev
  exact (hasFDerivAt_levelCoord hc.differentiableAt).unique hc

/-- **The chain rule of the tower**: there is `r > 0` such that at every background whose loops of
every level are within `r` of `1`, `Q_i(U) = q(Ū^{i+1}(U)) ∘ Q_{i+1}(U)` for every `i < K`. -/
theorem exists_towerAverageDeriv_eq_comp : ∃ r > 0,
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      TowerLoopsNear A L N K r U → ∀ {i : ℕ}, i < K →
        towerAverageDeriv U i =
          (stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1))).comp
            (towerAverageDeriv U (i + 1)) := by
  obtain ⟨r, hr, H⟩ := exists_towerAverageDeriv_eq_comp_uniform (ι := ι) (A := A) (L := L)
  exact ⟨r, hr, H N K⟩

end Chain


/-! ### The flat field -/

section One

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
theorem torusBlockAverageMap_one (M : ℕ) :
    torusBlockAverageMap (A := A) (ι := ι) L M 1 = 1 := by
  funext c
  simp [torusBlockAverageMap, blockAverage_eq_expUnitary_sum, pathHolonomy_one,
    Unitary.argSelfAdjoint_one]

omit [NeZero L] [NeZero N] in
theorem levelFieldN_one (i : ℕ) :
    levelFieldN A L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i = 1 := by
  by_cases hi : i ≤ K
  · induction hi using Nat.decreasingInduction with
    | self => exact levelFieldN_self _
    | of_succ i hiK ih =>
      rw [levelFieldN_succ _ hiK, ih]
      exact torusBlockAverageMap_one _
  · funext c
    simp [levelFieldN, show ¬ i < K + 1 by omega]

omit [NeZero L] [NeZero N] in
theorem averageFrame_one (o : List ι) (m : ℕ) (x : ι → ZMod (towerSize L N K)) :
    averageFrame A L N K o 1 m x = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [averageFrame_succ, ih, mul_one, averageStep, levelFieldN_one]
    exact pathHolonomy_one _ _ _

omit [NeZero L] [NeZero N] in
/-- At the trivial field every averaged step is `1`. -/
theorem contourStep_one {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (i : ℕ) (x : ι → ZMod (towerSize L N K)) :
    contourStep A L N K F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i x = 1 := by
  have h (Γ : List (ι × Bool)) : ((pathHolonomy (Pi.single · 1) (levelFieldN A L N K
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1))
      (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x)) Γ : unitary A) : A) = 1 := by
    rw [levelFieldN_one]
    exact congrArg Subtype.val (pathHolonomy_one _ _ _)
  rw [contourStep, Finset.sum_congr rfl fun Γ _ ↦ h Γ, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (hF _).1.card_pos.ne'), one_smul]

omit [NeZero L] [NeZero N] in
/-- At the trivial field every averaged contour variable is `1`. -/
theorem contourFrame_one {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (m : ℕ) (x : ι → ZMod (towerSize L N K)) : contourFrame A L N K F 1 m x = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [contourFrame_succ, ih, mul_one, contourStep_one hF]

omit [NeZero L] [NeZero N] in
theorem towerLoopsNear_one {r : ℝ} (hr : 0 < r) :
    TowerLoopsNear A L N K r (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) := by
  intro i _ c t _
  rw [levelFieldN_one]
  calc _ = ‖((1 : unitary A) : A) - 1‖ := by
        congr 3
        exact pathHolonomy_one _ _ _
    _ < r := by simpa using hr

end One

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
      exact hasFDerivAt_stepCoord hS.differentiableAt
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


/-! ### Leaf (iv) of ID-DL2 at the flat field -/

section LeafFlat

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- The averaged linearised fields `Z_i = Q_i(1) Y` at the flat field, in `A`: the linear block
average of `Z_{i+1}` is `Z_i`. -/
theorem linearAverageC_coe_towerAverageDeriv_one {i : ℕ} (hi : i < K)
    (Y : FineField ι A L N K) :
    linearAverageC L (towerSize L N i)
        (fun l ↦ (towerAverageDeriv (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (i + 1) Y l : A)) =
      fun l ↦ (towerAverageDeriv (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        i Y l : A) := by
  obtain ⟨r, hr, H⟩ := exists_towerAverageDeriv_eq_comp (ι := ι) (A := A) (L := L) (N := N)
    (K := K)
  rw [H 1 (towerLoopsNear_one hr) hi]
  funext c
  have hW : (levelFieldN A L N K 1 (i + 1) : LatticeLink (ι → ZMod (L * towerSize L N i)) ι →
      unitary A) = 1 := levelFieldN_one _
  change _ = ((stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K 1 (i + 1))
    (towerAverageDeriv (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1) Y)
      c : selfAdjoint A) : A)
  rw [hW]
  exact (coe_stepAverageDeriv_one L (towerSize L N i) _ c).symm

/-- **ID-DL2 leaf (iv) at the flat field, in the tower axial gauge**: a fluctuation `Y` of the
finest torus whose curl vanishes, whose averaged fields `Q_{i+1}(1) Y` vanish on the axial trees of
the blocks of every level (`axialFields`) and whose average to the coarsest level vanishes, is `0`:
the constrained flat Hessian `∑_p |curl Y(p)|²` is nondegenerate on `ker Q_0(1)` in the tower axial
gauge (W94's `eq_zero_of_curlC_eq_zero` at every level, through `coe_stepAverageDeriv_one` and the
chain rule). -/
theorem eq_zero_of_towerAverageDeriv_one {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (Y : FineField ι A L N K) (hcurl : ∀ p, curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p = 0)
    (haxial : ∀ i < K, (fun l ↦ (towerAverageDeriv
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1) Y l : A)) ∈
        axialFields A L (towerSize L N i) o)
    (hQ : towerAverageDeriv (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) 0 Y = 0) :
    Y = 0 := by
  set Z : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → A := fun i l ↦
    (towerAverageDeriv (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y l : A)
    with hZ
  have hK : Z K = fun l ↦ (Y l : A) := by
    funext l
    simp [hZ, towerAverageDeriv_self]
  -- the averaged fields are closed
  have hclosed : ∀ i ≤ K, ∀ p, curlC (Pi.single · 1) (Z i) p = 0 := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => rw [hK]; exact hcurl
    | of_succ i hiK ih =>
      intro p
      have h := curlC_linearAverageC_eq_zero (L := L) (N := towerSize L N i) ih p
      have e : linearAverageC L (towerSize L N i) (Z (i + 1)) = Z i :=
        linearAverageC_coe_towerAverageDeriv_one hiK Y
      rwa [e] at h
  -- they vanish level by level from the coarsest
  have hzero : ∀ i ≤ K, Z i = 0 := by
    intro i hi
    induction i with
    | zero =>
      funext l
      change ((towerAverageDeriv (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) 0 Y
        l : selfAdjoint A) : A) = 0
      rw [hQ]
      rfl
    | succ i ih =>
      have hlin : linearAverageC L (towerSize L N i) (Z (i + 1)) = 0 := by
        have e : linearAverageC L (towerSize L N i) (Z (i + 1)) = Z i :=
          linearAverageC_coe_towerAverageDeriv_one (by omega) Y
        rw [e]
        exact ih (by omega)
      exact eq_zero_of_curlC_eq_zero ho ho' (haxial i (by omega)) (hclosed (i + 1) hi) hlin
  have h := hzero K le_rfl
  rw [hK] at h
  funext l
  exact Subtype.ext (congrFun h l)

end LeafFlat

end LatticeGauge
