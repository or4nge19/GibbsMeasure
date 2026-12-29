/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeContour
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageDirichlet
public import GibbsMeasure.Model.LatticeGauge.NewAverageSecondJetFlat

/-!
# Normaliser residual on singleton cells

For a geometry of singleton cells the contour average reads the input at the
corner. On a uniform logarithm ball the linear term therefore cancels the real
logarithm of the gauge, for arbitrary background and incoming field.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup Filter Topology

namespace LatticeGauge

open Multiscale

variable {A κ : Type*} [CStarAlgebra A] [Fintype κ] [DecidableEq κ]

/-- On singleton cells and with the identity target, the residual vanishes throughout
a positive ball, uniformly in the torus. Only the value weights are used. -/
theorem exists_normalizerResidual_eq_zero_of_layer_eq_zero {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (p : κ → A →L[ℂ] ℂ) (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > 0, ∀ {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N],
    let X := ι → ZMod (towerSize L N K)
    ∀ (Ω : ℕ → Finset X) (F : (ι → ℤ) → Finset (List (ι × Bool)))
      (W V : LatticeLink X ι → unitary A)
      (σ : unitary A → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)),
    IsMultiscaleGeometry L K Ω → (∀ z, layer K Ω z = 0) →
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    ∀ {ι' : Type*} [Fintype ι'] (E : ScaledSupData ℂ J ι' ℂ), (∀ z, E.weight z = 1) →
    ∀ (l : ScaledSup E), ‖l‖ ≤ a →
    let u := fun z : X ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(z, i), mem_univ z⟩).re)
      selfAdjoint.expUnitary (-(⟨y, h𝔤 y.2⟩ : selfAdjoint A))
    let TN := towerNormalizerQuotient F W u V
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let re := fun z : J ↦ ((toFun l z).re : ℂ)
    (∀ z, ‖(TN K z : A) - 1‖ < δ ∧ r (TN K z) ∈ 𝔤) ∧
    ∀ z : CornerIndex L K Ω univ κ, p z.1.2 (r (TN K z.1.1)) =
      (averageOn univ L K Ω Q *ᵥ re) z := by
  obtain ⟨a, ha, he⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_localLog_expUnitary_inv (A := A))
  let B := ∑ i, ‖(b i : A)‖
  have hB : 0 ≤ B := by unfold B; positivity
  let s := min a δ / (B + 1)
  have hs : 0 < s := by unfold s; positivity
  have hBs : B * s < min a δ := by
    have := (div_mul_cancel₀ (min a δ) (by positivity : B + 1 ≠ 0))
    change s * (B + 1) = min a δ at this
    linarith
  refine ⟨s, hs, ?_⟩
  intro ι _ _ L N K _ _ X Ω F W V σ hg hzero J Q ι' _ E hw l hl u TN r re
  let y (z : X) := b.equivFun.symm (fun i ↦ (toFun l ⟨(z, i), mem_univ z⟩).re)
  let Y (z : X) : selfAdjoint A := ⟨y z, h𝔤 (y z).2⟩
  have hsum (z : X) : ∑ i, re ⟨(z, i), mem_univ z⟩ • (b i : A) = (Y z : A) := by
    simp only [Y, y, re, Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
      Submodule.coe_smul, Complex.coe_smul]
  have hsmall (z : X) : ‖Y z‖ < min a δ := by
    change ‖(Y z : A)‖ < _
    rw [← hsum]
    refine lt_of_le_of_lt ((norm_sum_le _ _).trans ?_) hBs
    unfold B
    rw [sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := weight_mul_norm_le l ⟨(z, i), mem_univ z⟩
    rw [hw, one_mul] at hi
    unfold re
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hi.trans hl)) (norm_nonneg _)
  have hlog (z : X) : r (TN K z) = (Y z : A) := by
    have h := he (Y z) (mem_ball_zero_iff.mpr ((lt_min_iff.mp (hsmall z)).1))
    rw [expUnitary_inv] at h
    unfold TN r
    rw [towerNormalizerQuotient_self]
    change I • localLog ℂ A (selfAdjoint.expUnitary (-(Y z)) : A) = _
    rw [h, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  have hQ : Q = 1 := by
    apply Matrix.ext
    rintro ⟨x, i⟩ z
    simpa only [Matrix.one_apply, @eq_comm _ (x, i) z] using
      cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hg F W σ (hzero x) i z
  refine ⟨fun z ↦ ⟨?_, (hlog z).symm ▸ (show (Y z : A) ∈ 𝔤 from (y z).2)⟩, fun z ↦ ?_⟩
  · unfold TN
    rw [towerNormalizerQuotient_self]
    exact (Unitary.norm_expUnitary_sub_one_le (-Y z)).trans_lt
      ((norm_neg _).trans_lt (lt_min_iff.mp (hsmall z)).2)
  · rw [hlog, ← hsum, hQ, averageOn_univ_mulVec, one_mulVec]
    simp [map_sum, hpb]

end LatticeGauge
