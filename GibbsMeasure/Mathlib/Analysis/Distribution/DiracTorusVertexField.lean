/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusIdeal
public import GibbsMeasure.Mathlib.Analysis.Fourier.BoxFourierComplete

/-!
# The torus vertex of a bounded continuous field

For a bounded continuous operator field `A` (no support condition), the torus vertex
`V^R[A] = ι A ι†` (`MeasureTheory.Lp.diracTorusVertex`) is the multiplication by `A` restricted to
the box `B = c + [0, R)³`, in the antiperiodic momentum basis:

* `MeasureTheory.Lp.inner_single_diracTorusVertex_single_eq_setIntegral`:
  `⟪δ_m ⊗ v, V^R[A] (δ_n ⊗ u)⟫ = R⁻³ ∫_B 𝐞(-⟪x, ξ_m - ξ_n⟫) ⟪v, A(x) u⟫ dx`;
* `MeasureTheory.Lp.norm_diracTorusVertex_single_sq`:
  `‖V^R[A] (δ_n ⊗ u)‖² = R⁻³ ∫_B ‖A(x) u‖² dx`, from `V^R[A]* V^R[A] = V^R[A* A]`
  (`MeasureTheory.Lp.adjoint_diracTorusVertex_eq`,
  `MeasureTheory.Lp.diracTorusVertex_mul_diracTorusVertex`).

These are the limits `⟪a^R_ν u, w⟫` and `‖a^R_ν u‖²` of the sampled matrix elements and norms of
[QED3], proof of `prop:response-fourth`, L16014–16017, for the box of the lattice.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "V3" => EuclideanSpace ℝ (Fin 3)

omit [CompleteSpace F] in
/-- `⟪w_m ⊗ v, A (w_n ⊗ u)⟫ = s² ∫_B 𝐞(-⟪x, ξ_m - ξ_n⟫) ⟪v, A(x) u⟫ dx` for a bounded continuous
field `A`, `s = boxScale (Fin 3) R` (`s² = R⁻³` for `R > 0`, `MeasureTheory.Lp.boxScale_sq_eq`). -/
theorem inner_boxWave_mulL_boxWave_eq_setIntegral {R : ℝ} (c : Fin 3 → ℝ)
    (A : V3 →ᵇ (F →L[ℂ] F)) (m n : Fin 3 → ℤ) (v u : F) :
    ⟪boxWave R halfShift c m v, mulL 2 volume A (boxWave R halfShift c n u)⟫_ℂ =
      ((boxScale (Fin 3) R ^ 2 : ℝ) : ℂ) * ∫ x in boxIco c R,
        ((Real.fourierChar (-⟪x, shiftedFreq R halfShift m - shiftedFreq R halfShift n⟫) :
          Circle) : ℂ) * ⟪v, A x u⟫_ℂ := by
  rw [L2.inner_def]
  have h1 := (memLp_boxWaveFun R halfShift c m v).coeFn_toLp
  have h2 := (memLp_boxWaveFun R halfShift c n u).coeFn_toLp
  have h3 := coeFn_mulL A (boxWave R halfShift c n u)
  rw [integral_congr_ae (g := fun x ↦ ⟪boxWaveFun R halfShift c m v x,
    A x (boxWaveFun R halfShift c n u x)⟫_ℂ) ?hae]
  case hae =>
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx3, boxWave, hx1, boxWave, hx2]
  have hpt : ∀ x, ⟪boxWaveFun R halfShift c m v x, A x (boxWaveFun R halfShift c n u x)⟫_ℂ =
      (boxIco c R).indicator (fun x ↦ ((boxScale (Fin 3) R ^ 2 : ℝ) : ℂ) * (((Real.fourierChar
        (-⟪x, shiftedFreq R halfShift m - shiftedFreq R halfShift n⟫) : Circle) : ℂ) *
          ⟪v, A x u⟫_ℂ)) x := fun x ↦ by
    unfold boxWaveFun
    by_cases hx : x ∈ boxIco c R
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, map_smul,
        inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal, inner_sub_right,
        sub_eq_add_neg, neg_add, neg_neg, AddChar.map_add_eq_mul, Circle.coe_mul,
        ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
      push_cast
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx]
      simp
  simp_rw [hpt]
  rw [integral_indicator (measurableSet_boxIco c R), integral_const_mul]

variable [FiniteDimensional ℂ F]

/-- **Matrix elements of the torus vertex of a bounded continuous field**:
`⟪δ_m ⊗ v, V^R[A] (δ_n ⊗ u)⟫ = R⁻³ ∫_B 𝐞(-⟪x, ξ_m - ξ_n⟫) ⟪v, A(x) u⟫ dx`. -/
theorem inner_single_diracTorusVertex_single_eq_setIntegral {R : ℝ} (hR : 0 < R)
    (c : Fin 3 → ℝ) (A : V3 →ᵇ (F →L[ℂ] F)) (m n : Fin 3 → ℤ) (v u : F) :
    ⟪(lp.single 2 m v : lp (fun _ : Fin 3 → ℤ ↦ F) 2),
        diracTorusVertex hR c A (lp.single 2 n u)⟫_ℂ =
      (((R ^ 3)⁻¹ : ℝ) : ℂ) * ∫ x in boxIco c R,
        ((Real.fourierChar (-⟪x, shiftedFreq R halfShift m - shiftedFreq R halfShift n⟫) :
          Circle) : ℂ) * ⟪v, A x u⟫_ℂ := by
  rw [diracTorusVertex, comp_apply, comp_apply, ← adjoint_inner_left, adjoint_boxFourier_single,
    adjoint_boxFourier_single, inner_boxWave_mulL_boxWave_eq_setIntegral c A, boxScale_sq_eq hR]

/-- **The norms of the torus vertex on a single momentum**:
`‖V^R[A] (δ_n ⊗ u)‖² = R⁻³ ∫_B ‖A(x) u‖² dx`. -/
theorem norm_diracTorusVertex_single_sq {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (A : V3 →ᵇ (F →L[ℂ] F)) (n : Fin 3 → ℤ) (u : F) :
    ‖diracTorusVertex hR c A (lp.single 2 n u)‖ ^ 2 =
      (R ^ 3)⁻¹ * ∫ x in boxIco c R, ‖A x u‖ ^ 2 := by
  have h := inner_single_diracTorusVertex_single_eq_setIntegral hR c (star A * A) n n u u
  rw [← diracTorusVertex_mul_diracTorusVertex, ← adjoint_diracTorusVertex_eq, mul_apply_eq_comp,
    adjoint_inner_right, inner_self_eq_norm_sq_to_K, sub_self] at h
  have hpt : ∀ x : V3, ((Real.fourierChar (-⟪x, (0 : V3)⟫) : Circle) : ℂ) *
      ⟪u, (star A * A) x u⟫_ℂ = ((‖A x u‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul,
      BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.star_apply,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [hpt, RCLike.ofReal_eq_complex_ofReal] at h
  exact_mod_cast h

end MeasureTheory.Lp
