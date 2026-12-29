/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthNormaliser
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TracelessAdjointColour

/-!
# The trace branch of the normaliser at equal fields

Averaging a sufficiently small special unitary gauge preserves its determinant
at each level. The principal logarithm therefore remains in the colour space.
The size of the neighbourhood may depend on the tower.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex NormedSpace Metric
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

local notation "A" => Matrix n n ℂ
local notation "X" => ι → ZMod (towerSize L N K)

omit [Fintype ι] [LinearOrder ι] in
/-- Conjugation by the transport does not change the determinant. -/
theorem det_relTransport_eq_one {Y : Type*} [AddCommGroup Y] (e : ι → Y)
    (W : LatticeLink Y ι → Aˣ) (u : Y → Aˣ) (hu : ∀ x, (u x : A).det = 1)
    (x : Y) (Γ : List (ι × Bool)) :
    (relTransport e W u x Γ : A).det = 1 := by
  let d : Aˣ →* ℂˣ := Units.map Matrix.detMonoidHom
  have hd (z) : d (u z) = 1 := Units.ext (hu z)
  have he : d (relTransport e W u x Γ) = 1 := by
    simp [relTransport, hd]
  exact congrArg Units.val he

/-- At each level a small traceless gauge parameter gives a determinant-one
average, even for complex parameters and general invertible transport. -/
theorem eventually_det_finestGaugeTransformAverage_eq_one
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
    {i : ℕ} (hi : i ≤ K) :
    ∀ᶠ ω : X → A in 𝓝 0, (∀ x, (ω x).trace = 0) →
      ∀ z, (finestGaugeTransformAverage F L N K V i (expGaugeC ω) z : A).det = 1 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    exact Eventually.of_forall fun ω hω z ↦ by
      simp [expGaugeC, det_exp, trace_smul, hω]
  | of_succ j hj ih =>
    obtain ⟨ρ, hρ, hlog⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_trace_localLog_eq_zero (n := n))
    have hnear := eventually_all.mpr fun z ↦
      eventually_relTransport_finestGaugeTransformAverage (F := F) V hj z hρ
    filter_upwards [ih, hnear] with ω hω hn ht z
    let u := finestGaugeTransformAverage F L N K V (j + 1) (expGaugeC ω)
    have hu : ∀ x, (u x : A).det = 1 := hω ht
    have htr : (gaugeTransformAverageLog F L (towerSize L N j) (V (j + 1)) u z).trace = 0 := by
      simp only [gaugeTransformAverageLog, contourAverage, trace_sum, trace_smul]
      refine sum_eq_zero fun q hq ↦ ?_
      apply smul_eq_zero_of_right
      refine sum_eq_zero fun Γ hΓ ↦ ?_
      apply smul_eq_zero_of_right
      apply hlog _ _ (det_relTransport_eq_one _ _ u hu _ _)
      rw [mem_ball, dist_eq_norm]
      exact hn z q hq Γ hΓ
    erw [finestGaugeTransformAverage_succ V hj, coe_gaugeTransformAverage,
      det_mul, det_exp, htr, hu, NormedSpace.exp_zero, one_mul]

/-- At equal fields, a sufficiently small traceless Hermitian parameter has
a normaliser quotient on the traceless branch at every site of the level. -/
theorem eventually_towerNormalizerQuotient_mem_tracelessSelfAdjoint
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (W : LatticeLink X ι → unitary A)
    {i : ℕ} (hi : i ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : X → selfAdjoint A in 𝓝 0, (∀ x, (s x : A).trace = 0) → ∀ z,
      let v := towerNormalizerQuotient F W (fun x ↦ selfAdjoint.expUnitary (s x)) W i z
      ‖(v : A) - 1‖ < δ ∧ I • localLog ℂ A (v : A) ∈ tracelessSelfAdjoint n := by
  let U := fun j ↦ Unitary.toUnits ∘ levelFieldN A L N K W j
  let f := fun ω : X → A ↦ finestGaugeTransformAverage F L N K U i (expGaugeC ω)
  have ht : Tendsto (fun s : X → selfAdjoint A ↦ fun x ↦ (s x : A)) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun s : X → selfAdjoint A ↦ fun x ↦ (s x : A)) by fun_prop).tendsto 0
  obtain ⟨ρ, hρ, -, hlog⟩ := exists_ball_localLog_unitary A
  have hnear (z) : Tendsto (fun ω ↦ (f ω z : A)) (𝓝 0) (𝓝 1) := by
    have h := (analyticAt_finestGaugeTransformAverage_expGaugeC (F := F) U hi z).continuousAt
    simpa [f] using h.tendsto
  have hsmall := eventually_all.mpr fun z ↦ ht.eventually ((hnear z).eventually
    ((eventually_trace_localLog_eq_zero (n := n)).and
      (ball_mem_nhds _ (lt_min hδ hρ))))
  filter_upwards [eventually_towerNormalizerQuotient_eq_finestGaugeTransformAverage F W hi,
    ht.eventually (eventually_det_finestGaugeTransformAverage_eq_one F U hi), hsmall]
    with s hs hd hb htr z v
  have hv : (v : A) = (f (fun x ↦ (s x : A)) z : A) := congrArg Units.val (congrFun hs z)
  have h := (hb z).2
  rw [dist_eq_norm] at h
  have hn : ‖(v : A) - 1‖ < min δ ρ := by rwa [hv]
  refine ⟨(lt_min_iff.mp hn).1, ?_, ?_⟩
  · rw [hlog _ (lt_min_iff.mp hn).2, smul_smul, I_mul_I, neg_one_smul]
    exact (Unitary.argSelfAdjoint v).2.neg
  · rw [trace_smul, hv, (hb z).1 (hd htr z), smul_zero]

end LatticeGauge
