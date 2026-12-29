/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsMinimumRemainder

/-!
# The remainder `V` at the chart of the critical configuration

T. Bałaban, CMP 102 (1985), 277, (47)–(55), (80), (141)–(142): at the chart of
`exists_linearizingMap_sub_regime_lift_of_rows`, the remainder `V` of (80) is holomorphic on a ball
of radius chosen before the volume and vanishes to third order at `0`, for every bilinear form `P`.

* `exists_differentiableOn_and_isLittleO_chartRemainder`: the premises `hd`, `hV0` of
  `LatticeGauge.re_apply_zero_le_re_apply_of_coercive` at the chart.
-/

@[expose] public section

open Finset Matrix Filter Topology Asymptotics
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype κ] [DecidableEq κ]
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

include htr hb in
/-- **The remainder of (80) at the chart is holomorphic and cubic** (T. Bałaban, CMP 102 (1985),
277, (47)–(55), (80)): in the regime of
`exists_linearizingMap_landau_covariantGrad_of_mem_domainRegularSet`, with a radius `r` chosen
before the volume, for every bilinear form `P` the functional `V` of (80) at the chart
`χ(B) = B - H D(B)` (as in `exists_linearizingMap_sub_regime_lift_of_rows`) is
complex-differentiable on the ball of radius `r` and `V = o(‖B‖²)` at `0`: `D` is holomorphic
there with `‖D(B)‖ ≤ 4 C₂ ‖B‖²` and `D″(0) = Φ″(0)` (Proposition 3). -/
theorem exists_differentiableOn_and_isLittleO_chartRemainder
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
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
          DifferentiableOn ℂ V (Metric.ball 0 r) ∧ V =o[𝓝 0] fun B ↦ ‖B‖ ^ 2 := by
  have hL1 : 1 ≤ L := by omega
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun _μ h ↦ h.elim fun _B₀ h ↦ h.elim fun _B₁ h ↦
      h.elim fun _η₀ h ↦ h.elim fun _η₁ h ↦ h.elim fun C₂ h ↦ h.elim fun _C h ↦ h.elim fun rc h ↦
        h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦ h.elim fun νc HC ↦ ?_
  obtain ⟨-, -, -, -, -, -, -, hrc, hεc, hεJc, HC⟩ := HC
  have hCπ0 : 0 < ‖proj‖ + 1 := by positivity
  have hd1 : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  refine ⟨rc, min εc (min 1 (εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)))), ϱc, νc, hrc,
    lt_min hεc (lt_min one_pos (div_pos hεJc hd1)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  have hαc : α ≤ εc := hαα.trans (min_le_left _ _)
  have hεJ0 : 0 ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) := by positivity
  have hJc : (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤ εJc := by
    have hαone : α ≤ 1 := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hαJ : α ≤ εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)) :=
      hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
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
  have hsp := HC N K Mc hN ϱ Ω hΩ hϱ W α hα hαc hWp _ hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS
  intro Φ Dl P Act T H V
  have hDan : AnalyticOnNhd ℂ Dl (Metric.ball 0 rc) := hsp.2.2.2.2.1
  have hDb : ∀ B ∈ Metric.ball (0 : ScaledSup S) rc, ‖Dl B‖ ≤ 4 * C₂ * ‖B‖ ^ 2 :=
    fun B hB ↦ (hsp.2.2.2.2.2.1 B hB).2.1
  have hD2 : fderiv ℂ (fderiv ℂ Dl) 0 = fderiv ℂ (fderiv ℂ Φ) 0 := hsp.2.2.2.2.2.2.2.1
  have hD1 : Dl =O[𝓝 0] fun B ↦ ‖B‖ ^ 2 :=
    IsBigO.of_bound (4 * C₂) (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hrc) fun B hB ↦ by
      simpa only [norm_pow, norm_norm] using hDb B hB)
  have hD0 : Dl 0 = 0 := by
    have h := hDb 0 (Metric.mem_ball_self hrc)
    rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hD1' : Dl =O[𝓝 0] fun B ↦ ‖B - 0‖ ^ 2 := hD1.congr_right fun B ↦ by rw [sub_zero]
  have hD'0 : fderiv ℂ Dl 0 = 0 := (hD1'.hasFDerivAt (𝕜 := ℂ) (by norm_num)).fderiv
  have hDQ : (fun B ↦ Dl B - (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ Φ) 0 B B) =O[𝓝 0]
      fun B ↦ ‖B‖ ^ 3 :=
    (hDan 0 (Metric.mem_ball_self hrc)).isBigO_sub_taylor_two.congr_left fun B ↦ by
      simp only [zero_add, hD0, hD'0, hD2, _root_.zero_apply, sub_zero]
  have hAct : ∀ z, AnalyticAt ℂ Act z := fun z ↦
    analyticAt_weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W z
  exact ⟨differentiableOn_chartRemainder (T := T) (Act := Act) (P := P) (H := H)
      (Q := fderiv ℂ (fderiv ℂ Φ) 0) (Dl := Dl) (V := V) (fun _ ↦ rfl)
      (fun z ↦ (hAct z).differentiableAt) hDan.differentiableOn,
    isLittleO_chartRemainder_sq (T := T) (Act := Act) (P := P) (H := H)
      (Q := fderiv ℂ (fderiv ℂ Φ) 0) (Dl := Dl) (V := V) (fun _ ↦ rfl) (hAct 0) hD1 hDQ⟩

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_differentiableOn_and_isLittleO_chartRemainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_differentiableOn_and_isLittleO_chartRemainder
