/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceGaussianRoot
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Regroup
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.HilbertSchmidtFold

/-!
# Schatten moments of rectangular projected Gaussian transfers

The full-link Gaussian proves Hilbert–Schmidt regularity on arbitrary finite
charged fibres. Its positive Gram moments therefore equal the powers of the
real Schatten norms, on the original quotient measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-- The projected Gaussian CFC root is self-adjoint on every finite charged fibre. -/
theorem adjoint_sliceGaussianRoot
    {X ι I : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
    {e : ι → X} {r : ℝ} {k : ℕ} [DecidableEq (CubicalCell X ι (k + 1))]
    (hr : 0 < r) (B : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ)
    (ξ : EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (ζ : I → CubicalCell X ι k → ℤ) :
    adjoint (sliceGaussianRoot (e := e) hr B ξ ζ) = sliceGaussianRoot hr B ξ ζ := by
  dsimp only [sliceGaussianRoot]
  exact (CFC.sqrt_nonneg _).star_eq

/-- Every positive Gram moment of a projected Gaussian root followed by a bounded
rectangular magnetic multiplier equals its real Schatten norm to the same power. -/
theorem norm_tsum_inner_sliceGaussianRoot_comp_sliceMagneticOp_pow_eq
    {X ι I J : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]
    {e : ι → X} {r : ℝ} {k : ℕ} [DecidableEq (CubicalCell X ι (k + 1))]
    (hr : 0 < r)
    {B : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ}
    (hB : B.PosDef) (ξ : EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (ζ : I → CubicalCell X ι k → ℤ) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {M : Configuration e r (k + 1) → Matrix I J ℂ}
    (hM : ∀ i j, Measurable fun c ↦ M c i j) {C : ℝ}
    (hMC : ∀ c i j, ‖M c i j‖ ≤ C) {κ : Type*}
    (v : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) J)))
    {N : ℕ} (hN : N ≠ 0) :
    let T := sliceGaussianRoot hr B ξ ζ ∘L sliceMagneticOp hr b hM hMC
    ‖∑' i, ⟪v i, ((adjoint T ∘L T) ^ N) (v i)⟫_ℂ‖ =
      T.schattenNorm (2 * N) ^ (2 * N) := by
  intro T
  exact norm_tsum_inner_adjoint_mul_pow_apply_eq v
    (tsum_enorm_sliceGaussianRoot_comp_sliceMagneticOp_sq_ne_top hr hB ξ ζ b hM hMC v) hN

/-- The Gaussian mixed cycle is bounded on its original rectangular fibres.
The trace cut uses two regularized maps; the magnetic multiplier is only bounded.
This analytic ingredient does not assert the coordinate insertion estimate. -/
theorem norm_tsum_inner_sliceGaussianRoot_cycle_le
    {X ι I J : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]
    {e : ι → X} {r : ℝ} {k n : ℕ} [DecidableEq (CubicalCell X ι (k + 1))]
    (hr : 0 < r)
    (B : Fin (n + 2) → Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ)
    (hB : ∀ j, (B j).PosDef)
    (ξ : Fin (n + 2) → EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (ζ : I → CubicalCell X ι k → ℤ) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {M : Configuration e r (k + 1) → Matrix I J ℂ}
    (hM : ∀ i j, Measurable fun c ↦ M c i j) {C : ℝ}
    (hMC : ∀ c i j, ‖M c i j‖ ≤ C)
    (A : Fin (n + 2) → Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    (U : Fin (n + 2) → Lp ℂ 2 (sliceMeasure e r (k + 1) J) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) J)) {η κ : Type*}
    (vI : HilbertBasis η ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) I)))
    (vJ : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) J))) :
    let M₀ := sliceMagneticOp hr b hM hMC
    let R := fun j ↦ sliceGaussianRoot hr (B j) (ξ j) ζ
    let T := fun j ↦ R j ∘L M₀
    ‖∑' i, ⟪vI i, (List.ofFn fun j ↦
      R j ∘L A j ∘L R j ∘L M₀ ∘L U j ∘L adjoint M₀).prod (vI i)⟫_ℂ‖ ≤
        (∏ j, (‖A j‖ * ‖U j‖)) * ∏ j, (T j).schattenNorm (2 * (n + 2 : ℕ)) ^ 2 := by
  intro M₀ R T
  have hT (j) : ∑' i, ‖T j (vJ i)‖ₑ ^ 2 ≠ ∞ :=
    tsum_enorm_sliceGaussianRoot_comp_sliceMagneticOp_sq_ne_top hr (hB j) (ξ j) ζ b hM hMC vJ
  let P := fun j ↦ R j ∘L A j ∘L T j ∘L U j
  have hP (j) : ∑' i, ‖P j (vJ i)‖ₑ ^ 2 ≠ ∞ := by
    have hTU : ∑' i, ‖(T j ∘L U j) (vJ i)‖ₑ ^ 2 ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) (hT j))
        (tsum_enorm_apply_comp_sq_le (T j) (U j) vJ vJ)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) hTU)
      (tsum_enorm_comp_apply_sq_le (R j ∘L A j) (T j ∘L U j) vJ)
  have hcut := tsum_inner_list_prod_comp_rotate_of_two vJ vI P (fun _ ↦ adjoint M₀)
    (hP 0) (hP (Fin.last (n + 1)))
  have hword (j) : adjoint M₀ ∘L P j = adjoint (T j) ∘L A j ∘L T j ∘L U j := by
    simp only [P, T, R, adjoint_comp, adjoint_sliceGaussianRoot, comp_assoc]
  simp only [hword] at hcut
  have hfinite (j) : (T j).IsSchatten (2 * (n + 2 : ℕ)) :=
    ((isSchatten_two_iff vJ).2 (hT j)).mono two_pos (by
      have : (1 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      linarith only [this])
  have hbound := norm_tsum_inner_prod_ofFn_adjoint_comp_comp_le vJ
    (by omega : n + 2 ≠ 0) T A U hfinite
  exact (congrArg norm hcut.symm).le.trans hbound

end AbelianGauge
