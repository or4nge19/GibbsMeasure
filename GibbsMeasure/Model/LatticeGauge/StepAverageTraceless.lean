/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.LineDeriv.Topological
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjInvariant
public import GibbsMeasure.Model.LatticeGauge.BlockAverageDet
public import GibbsMeasure.Model.LatticeGauge.TowerStep
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Traceless directions of the linearised root average

On a traceless twist a fixed power of the relative determinant is identically one.
Differentiate this scalar identity only where the individual coarse coordinate is
differentiable. At every other coordinate the corresponding row of `stepAverageDeriv` is zero.
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- Twisting by a traceless field leaves each link determinant unchanged. -/
theorem det_twistField_of_trace_eq_zero {X : Type*}
    (W : LatticeLink X ι → unitary (Matrix n n ℂ))
    {Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)}
    (hY : ∀ l, (Y l : Matrix n n ℂ).trace = 0) (l : LatticeLink X ι) :
    (twistField W Y l : Matrix n n ℂ).det = (W l : Matrix n n ℂ).det := by
  rw [twistField, Submonoid.coe_mul, Matrix.det_mul, selfAdjoint.expUnitary_coe,
    Matrix.det_exp_l2Op, Matrix.trace_smul, hY, smul_zero, Complex.exp_zero, one_mul]

variable [Fintype ι] [LinearOrder ι] {L M : ℕ}

/-- The trace of the relative argument on traceless twists lies in a fixed period lattice. -/
theorem exists_exp_trace_stepCoord_eq_one (L M : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ (W : LatticeLink (ι → ZMod (L * M)) ι → unitary (Matrix n n ℂ))
      (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint (Matrix n n ℂ)),
      (∀ l, (Y l : Matrix n n ℂ).trace = 0) → ∀ c,
      Complex.exp (d * (I * (stepCoord L M W Y c : Matrix n n ℂ).trace)) = 1 := by
  obtain ⟨d, hd, H⟩ := exists_pow_det_blockAverage_eq_of_det (n := n)
    (fun μ : ι ↦ Pi.single μ (1 : ZMod (L * M))) L
  refine ⟨d, hd, fun W Y hY c ↦ ?_⟩
  have he : (torusBlockAverageMap L M (twistField W Y) c : Matrix n n ℂ).det ^ d =
      (torusBlockAverageMap L M W c : Matrix n n ℂ).det ^ d :=
    H _ _ (det_twistField_of_trace_eq_zero W hY) _ _
  rw [Complex.exp_nat_mul, stepCoord, Matrix.exp_I_mul_trace_argSelfAdjoint,
    Submonoid.coe_mul, Matrix.det_mul, mul_pow, he, ← mul_pow, ← Matrix.det_mul,
    ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, Matrix.det_one, one_pow]

/-- Every row of the root average preserves traceless fields at every unitary background. -/
theorem stepAverageDeriv_mem_tracelessSelfAdjoint
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary (Matrix n n ℂ))
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint (Matrix n n ℂ)}
    (hY : ∀ l, (Y l : Matrix n n ℂ) ∈ Matrix.tracelessSelfAdjoint n)
    (c : LatticeLink (ι → ZMod M) ι) :
    (stepAverageDeriv L M W Y c : Matrix n n ℂ) ∈ Matrix.tracelessSelfAdjoint n := by
  let f := fun Z ↦ stepCoord L M W Z c
  change (fderiv ℝ f 0 Y : Matrix n n ℂ) ∈ Matrix.tracelessSelfAdjoint n
  by_cases hf : DifferentiableAt ℝ f 0
  · refine ⟨(fderiv ℝ f 0 Y).2, ?_⟩
    obtain ⟨d, hd, H⟩ := exists_exp_trace_stepCoord_eq_one (ι := ι) (n := n) L M
    let τ : selfAdjoint (Matrix n n ℂ) →L[ℝ] ℂ :=
      (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap.comp
        (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtypeL
    have hline : HasDerivAt (fun t : ℝ ↦ f (t • Y)) (fderiv ℝ f 0 Y) 0 := by
      simpa only [HasLineDerivAt, zero_add] using
        hf.hasFDerivAt.hasLineDerivAt_of_continuousSMul Y
    have ht := τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have hexp := ((ht.const_mul I).const_mul (d : ℂ)).cexp
    have he : (fun t : ℝ ↦ Complex.exp (d * (I * τ (f (t • Y))))) = fun _ ↦ 1 := by
      funext t
      apply H W (t • Y) _ c
      intro l
      rw [Pi.smul_apply, selfAdjoint.val_smul, Matrix.trace_smul, (hY l).2, smul_zero]
    have hz := hexp.unique ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (congrFun he)))
    have hdτ := (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
    have hIτ := (mul_eq_zero.mp hdτ).resolve_left (Nat.cast_ne_zero.mpr hd.ne')
    exact (mul_eq_zero.mp hIτ).resolve_left I_ne_zero
  · rw [fderiv_zero_of_not_differentiableAt hf]
    exact (Matrix.tracelessSelfAdjoint n).zero_mem

end LatticeGauge
