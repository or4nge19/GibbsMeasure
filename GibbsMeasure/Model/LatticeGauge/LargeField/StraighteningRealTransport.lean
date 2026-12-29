/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningTowerPlaquette
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessSelfAdjoint

/-!
# Real traceless coordinates of the transported average

The existing real traceless chart is the contractive real readout of the complex
traceless chart. The one-step transfer preserves the sharp constants; the real tower
uses the same host composition theorem as the complex tower.
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- The real traceless readout transfers a normalized complex estimate with the same
constant and radius, at every matrix rank and every background of units. -/
theorem analyticOnNhd_smul_stepNewCoordOf_real_of_complex
    (U : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (s t r C : ℝ)
    (hcomplex : AnalyticOnNhd ℂ
      (fun a : Form ι n (ι → ZMod (L * N)) ↦ s • straighteningStep L N U (t • a))
      (Metric.ball 0 r) ∧
      ∀ a ∈ Metric.ball 0 r, ‖s • straighteningStep L N U (t • a)‖ ≤ C * ‖a‖) :
    let read := (Matrix.tracelessPart n).comp (selfAdjointPartL ℝ (Matrix n n ℂ))
    let f := fun a : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n ↦
      s • stepNewCoordOf L N (fun x : Matrix.tracelessSelfAdjoint n ↦ (x : Matrix n n ℂ))
        read (seriesLog ℂ) (complexBlockAverage L N)
        (fun _ ↦ [complexContourTransport L]) U (t • a)
    AnalyticOnNhd ℝ f (Metric.ball 0 r) ∧
      ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤ C * ‖a‖ := by
  intro read f
  let j : Matrix.tracelessSelfAdjoint n →ₗᵢ[ℝ] tracelessSubmodule n :=
    { toFun := fun x ↦ ⟨x, x.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have hJn (a : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :
      ‖fun l ↦ j (a l)‖ = ‖a‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun l ↦ by
        rw [j.norm_map]
        exact norm_le_pi_norm a l
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (fun l ↦ j (a l)))).2 fun l ↦ by
        rw [← j.norm_map (a l)]
        exact norm_le_pi_norm (fun l ↦ j (a l)) l
  let J : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) →ₗᵢ[ℝ]
      Form ι n (ι → ZMod (L * N)) :=
    { toFun := fun a l ↦ j (a l)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := hJn }
  let P : Form ι n (ι → ZMod N) →L[ℝ]
      (LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) :=
    ContinuousLinearMap.pi fun c ↦ read.comp
      (((tracelessSubmodule n).subtypeL.restrictScalars ℝ).comp
        (ContinuousLinearMap.proj c))
  have hPn (a : Form ι n (ι → ZMod N)) : ‖P a‖ ≤ ‖a‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun c ↦
      (Matrix.norm_tracelessPart_selfAdjointPartL_le_of_trace_eq_zero
        (a c : Matrix n n ℂ) (LinearMap.mem_ker.mp (a c).2)).trans (norm_le_pi_norm a c)
  have hstep (a : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :
      stepNewCoordOf L N (fun x : Matrix.tracelessSelfAdjoint n ↦ (x : Matrix n n ℂ))
        read (seriesLog ℂ) (complexBlockAverage L N)
        (fun _ ↦ [complexContourTransport L]) U a = P (straighteningStep L N U (J a)) := by
    rw [← stepNewCoordOf_complexContourTransport U]
    funext c
    dsimp only [stepNewCoordOf, P, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_restrictScalars, Submodule.subtypeL_apply, read]
    change read _ = read
      (((toTraceless n) _ : tracelessSubmodule n) : Matrix n n ℂ)
    dsimp only [read, ContinuousLinearMap.comp_apply]
    rw [coe_toTraceless, Matrix.tracelessPart_selfAdjointPartL_tracelessPartCLM]
    rfl
  let F := fun a : Form ι n (ι → ZMod (L * N)) ↦ s • straighteningStep L N U (t • a)
  have heq : f = P ∘ F ∘ J := by
    funext a
    dsimp only [f, Function.comp_apply, F]
    rw [hstep, map_smul, map_smul]
  rw [heq]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have hJball : J a ∈ Metric.ball 0 r := by
      rw [mem_ball_zero_iff, J.norm_map]
      exact mem_ball_zero_iff.1 ha
    exact (P.analyticAt _).comp
      (((hcomplex.1 _ hJball).restrictScalars (𝕜 := ℝ)).comp (J.toContinuousLinearMap.analyticAt a))
  · have hJball : J a ∈ Metric.ball 0 r := by
      rw [mem_ball_zero_iff, J.norm_map]
      exact mem_ball_zero_iff.1 ha
    exact (hPn _).trans ((hcomplex.2 _ hJball).trans_eq (by rw [J.norm_map]))

omit [NeZero N] in
/-- The real traceless chart has the same depth independent composition mechanism as the
complex chart. The one-step constants come from the complex sharp estimate through a
contractive readout; the tower induction is the shared host theorem. -/
theorem exists_analyticOnNhd_smul_towerNewCoordOf_real_of_plaquette_le (hL : 2 ≤ L) :
    ∃ δ > 0, ∃ r > 0, ∃ C ≥ 1, ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι →
        Matrix.specialUnitaryGroup n ℂ,
        (∀ j < K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (W (j + 1)) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
              δ / (L : ℝ) ^ (2 * (j + 1))) →
        ∀ i ≤ K,
          let read := (Matrix.tracelessPart n).comp (selfAdjointPartL ℝ (Matrix n n ℂ))
          let f := fun a : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              Matrix.tracelessSelfAdjoint n ↦
            towerNewCoordOf L N K
              (fun x : Matrix.tracelessSelfAdjoint n ↦ (x : Matrix n n ℂ))
              read (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
              (fun _ _ ↦ [complexContourTransport L])
              (fun j ↦ Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ W j)
              (((L : ℝ) ^ K)⁻¹ • a) i
          AnalyticOnNhd ℝ (fun a ↦ (L : ℝ) ^ i • f a) (Metric.ball 0 r) ∧
            ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C * ‖a‖ := by
  obtain ⟨δ, hδ, t, ht, c, hc, H⟩ :=
    exists_analyticOnNhd_smul_straighteningStep_of_plaquette_le (ι := ι) (n := n) hL
  have hLp : (0 : ℝ) < L := by positivity
  have hLg : (L : ℝ)⁻¹ < 1 := (inv_lt_one₀ hLp).2 (by exact_mod_cast hL)
  let θ := fun j : ℕ ↦ ((L : ℝ) ^ j)⁻¹
  let ε := fun j : ℕ ↦ ((L : ℝ)⁻¹) ^ (j + 1)
  have hθ (j : ℕ) : 0 < θ j := by dsimp [θ]; positivity
  have hε : Summable ε :=
    (summable_geometric_of_lt_one (inv_nonneg.2 hLp.le) hLg).comp_injective
      (fun a b h ↦ Nat.add_right_cancel h)
  let C := Real.exp (c * ∑' j, ε j)
  have hC : 1 ≤ C := Real.one_le_exp
    (mul_nonneg hc (tsum_nonneg (fun j ↦ by dsimp [ε]; positivity)))
  refine ⟨δ, hδ, t / C, div_pos ht (Real.exp_pos _), C, hC,
    fun N K _ hN W hW ↦ ?_⟩
  let read := (Matrix.tracelessPart n).comp (selfAdjointPartL ℝ (Matrix n n ℂ))
  have HT := analyticOnNhd_smul_towerNewCoordOf (𝕜 := ℝ)
    (ι := ι) (A := Matrix n n ℂ) (E := Matrix.tracelessSelfAdjoint n)
    (L := L) (N := N) (K := K)
    (fun x : Matrix.tracelessSelfAdjoint n ↦ (x : Matrix n n ℂ)) read (seriesLog ℂ)
    (fun M ↦ complexBlockAverage L M) (fun _ _ ↦ [complexContourTransport L])
    (fun j ↦ Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ W j)
    θ (fun j _ ↦ hθ j) ht hc (fun j ↦ by dsimp [ε]; positivity) hε (by
      intro j hj
      let U : LatticeLink (ι → ZMod (L * towerSize L N j)) ι →
          Matrix.specialUnitaryGroup n ℂ := W (j + 1)
      have HC := H N hN j U (hW j hj)
      have HR := analyticOnNhd_smul_stepNewCoordOf_real_of_complex
        (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ U)
        ((L : ℝ) ^ j) (((L : ℝ) ^ (j + 1))⁻¹) t (1 + c * ε j) HC
      let F := fun a : LatticeLink (ι → ZMod (L * towerSize L N j)) ι →
          Matrix.tracelessSelfAdjoint n ↦
        (θ j)⁻¹ • stepNewCoordOf L (towerSize L N j)
          (fun x : Matrix.tracelessSelfAdjoint n ↦ (x : Matrix n n ℂ)) read (seriesLog ℂ)
          (complexBlockAverage L (towerSize L N j))
          (fun _ ↦ [complexContourTransport L])
          (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ U) (θ (j + 1) • a)
      change AnalyticOnNhd ℝ F (Metric.ball 0 t) ∧
        ∀ a ∈ Metric.ball 0 t, ‖F a‖ ≤ (1 + c * ε j) * ‖a‖
      simpa only [F, θ, inv_inv, read] using HR)
  intro i hi
  simpa only [θ, inv_inv] using HT i hi

end LatticeGauge.LargeField
