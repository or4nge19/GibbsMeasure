/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PotentialAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularCoefficient

/-!
# Analytic action potentials at the constructed shift

YM3_main.tex @5d883a6, II-41-39/41 (L39072–39088), takes a finite rooted difference
of the shifted Wilson action, then subtracts its quadratic Taylor polynomial.
Analyticity of the potential component of the actual shift at its Boolean reads
therefore implies analyticity and vanishing through degree two of this action
potential. The shift-holomorphy premise is not proved here: the uniform source-data
response estimates remain needed for II-41-79 on its full cutoff domain.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n κ E : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]

/-- The finite action difference is analytic when its shift is analytic at the Boolean
vertices supported in `Y`. These are all its reads, including the zero vertex. -/
theorem analyticAt_shiftedActionOn
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (A : E → (Cubes ι D.L N K D.M k → ℂ) → Form ι n (BareSite ι D.L N K)) (z : E)
    (hA : ∀ W ⊆ Y, AnalyticAt ℂ (fun z ↦ A z (Set.indicator (↑W) 1)) z) :
    AnalyticAt ℂ (fun z ↦ shiftedActionOn D N K k Y P (A z)) z := by
  classical
  have hw (X₁ W : Region ι D.L N K D.M k) (hW : W ⊆ Y) :
      AnalyticAt ℂ (fun z ↦ weightedWilsonActionC (Pi.single · 1)
        ((1 / 2 : ℂ) • traceCLM n)
        (fun p ↦ if plaquetteCubes D.L N K D.M k p = X₁ then
          (((levelSpacing D.L k)⁻¹ : ℝ) : ℂ) else 0)
        (bareField n D.L k P) (((levelSpacing D.L k : ℝ) : ℂ) •
          fun l ↦ (A z (Set.indicator (↑W) 1) l : Matrix n n ℂ))) z := by
    have he : AnalyticAt ℂ (fun z ↦ fun l ↦
        (A z (Set.indicator (↑W) 1) l : Matrix n n ℂ)) z := by
      refine analyticAt_pi_iff.2 fun l ↦ ?_
      exact ((tracelessSubmodule n).subtypeL.analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (BareSite ι D.L N K) ι ↦ tracelessSubmodule n)
          l).analyticAt _).comp (hA W hW))
    exact (analyticAt_weightedWilsonActionC (Pi.single · 1) _ _ _ _).comp he.fun_const_smul
  unfold shiftedActionOn starredRootedDifference
  simp_rw [rootedDifference_eq]
  refine Finset.analyticAt_fun_sum _ fun X₁ hX ↦
    Finset.analyticAt_fun_sum _ fun S hS ↦ ?_
  apply AnalyticAt.fun_const_smul
  refine (hw X₁ (S ∪ X₁) (union_subset
    ((mem_powerset.1 hS).trans sdiff_subset) (mem_powerset.1 hX))).sub ?_
  simpa only [coe_empty, Set.indicator_empty, Pi.zero_def] using hw X₁ ∅ (empty_subset Y)

variable [Fintype κ]

/-- Holomorphy of the constructed shift at its actual finite reads suffices for
holomorphy of the positive-height action potential on any source domain
containing zero. This is a conditional implication, not the source admission theorem. -/
theorem analyticOnNhd_actionPotentialAt_succ_of_actualShift
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M (k + 1)) (P : Triple ι n (BareSite ι D.L N K))
    {U : Set (NonpivotCoord κ D N K (k + 1) Y → ℂ)} (h0 : 0 ∈ U)
    (hshift : ∀ W ⊆ Y, AnalyticOnNhd ℂ (fun B ↦
      (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B)
        (Set.indicator (↑W) 1)).1) U) :
    AnalyticOnNhd ℂ (actionPotentialAt D N K (k + 1) t b
      (actualShift D N K (k + 1)) Y P) U := by
  have hf : AnalyticOnNhd ℂ (fun B ↦ shiftedActionOn D N K (k + 1) Y P
      fun s ↦ (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B) s).1) U :=
    fun B hB ↦ analyticAt_shiftedActionOn D N K (k + 1) Y P _ B
      fun W hW ↦ hshift W hW B hB
  exact fun B hB ↦ analyticAt_const.mul (analyticAt_taylorRemainderThree (hf 0 h0) (hf B hB))

/-- Under the same constructed-shift holomorphy premise, the actual action potential
has no ray Taylor coefficients of orders zero, one or two (II-41-79). -/
theorem iteratedDeriv_actionPotentialAt_succ_smul_zero_of_actualShift
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M (k + 1)) (P : Triple ι n (BareSite ι D.L N K))
    (hshift : ∀ W ⊆ Y, AnalyticAt ℂ (fun B ↦
      (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B)
        (Set.indicator (↑W) 1)).1) 0)
    (B : NonpivotCoord κ D N K (k + 1) Y → ℂ) {q : ℕ} (hq : q < 3) :
    iteratedDeriv q (fun z : ℂ ↦ actionPotentialAt D N K (k + 1) t b
      (actualShift D N K (k + 1)) Y P (z • B)) 0 = 0 := by
  have hf := analyticAt_shiftedActionOn D N K (k + 1) Y P
    (fun B s ↦ (actualShift D N K (k + 1) Y P
      (potentialCoupling t • coordinateField D N K (k + 1) b Y B) s).1) 0 hshift
  simp_rw [actionPotentialAt_succ, shiftedActionPotentialOn]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_taylorRemainderThree_smul_zero hf B hq,
    mul_zero]

/-- On every complex ray, the positive-height actual action potential is analytic
throughout the preimage of the ball on which its constructed shift reads are
analytic. This includes the zero ray. The source admission of that ball is separate. -/
theorem analyticOnNhd_actionPotentialAt_succ_smul_of_actualShift
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M (k + 1)) (P : Triple ι n (BareSite ι D.L N K))
    {R : ℝ} (hR : 0 < R)
    (hshift : ∀ W ⊆ Y, AnalyticOnNhd ℂ (fun B ↦
      (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B)
        (Set.indicator (↑W) 1)).1) (Metric.ball 0 R))
    (B : NonpivotCoord κ D N K (k + 1) Y → ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ actionPotentialAt D N K (k + 1) t b
      (actualShift D N K (k + 1)) Y P (z • B)) {z | ‖z • B‖ < R} := by
  have hf := analyticOnNhd_actionPotentialAt_succ_of_actualShift D N K k t b Y P
    (Metric.mem_ball_self hR) hshift
  exact fun z hz ↦ (hf _ (mem_ball_zero_iff.2 hz)).comp
    (f := fun z : ℂ ↦ z • B)
    ((ContinuousLinearMap.toSpanSingleton ℂ B).analyticAt z)

/-- The source half-ball Taylor estimate transfers to the actual positive-height
action potential, with the exact factor two. Its premises concern the constructed
shift and its actual finite action reads, not a supplied shift or coefficient map. -/
theorem norm_actionPotentialAt_succ_le_of_actualShift
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M (k + 1)) (P : Triple ι n (BareSite ι D.L N K))
    {R M : ℝ} (hR : 0 < R)
    (hshift : ∀ W ⊆ Y, AnalyticOnNhd ℂ (fun B ↦
      (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B)
        (Set.indicator (↑W) 1)).1) (Metric.ball 0 R))
    (hM : ∀ B ∈ Metric.ball (0 : NonpivotCoord κ D N K (k + 1) Y → ℂ) R,
      ‖shiftedActionOn D N K (k + 1) Y P (fun s ↦
        (actualShift D N K (k + 1) Y P
          (potentialCoupling t • coordinateField D N K (k + 1) b Y B) s).1)‖ ≤ M)
    {B : NonpivotCoord κ D N K (k + 1) Y → ℂ} (hB : ‖B‖ ≤ R / 2) :
    ‖actionPotentialAt D N K (k + 1) t b (actualShift D N K (k + 1)) Y P B‖ ≤
      2 * |t| * M * (‖B‖ / R) ^ 3 := by
  have hf : AnalyticOnNhd ℂ (fun B ↦ shiftedActionOn D N K (k + 1) Y P
      fun s ↦ (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B) s).1)
      (Metric.ball 0 R) := fun B hB ↦
    analyticAt_shiftedActionOn D N K (k + 1) Y P _ B fun W hW ↦ hshift W hW B hB
  rw [actionPotentialAt_succ, shiftedActionPotentialOn, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs]
  calc |t| * _ ≤ |t| * (2 * M * (‖B‖ / R) ^ 3) :=
      mul_le_mul_of_nonneg_left (norm_taylorRemainderThree_le_of_half_ball hf hM hR hB)
        (abs_nonneg t)
    _ = _ := by ring

end LatticeGauge.LargeField
