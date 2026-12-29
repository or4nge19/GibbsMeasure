/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Order

/-!
# A lower bound for the real part of a weighted mean

For a weight `f` with positive real values (in the order of `ℂ`) a.e. on a set `S` of positive
measure and a function `g` whose real part is at least `c` a.e. on `S`, the real part of the
weighted mean `(∫_S f g) / (∫_S f)` is at least `c`, provided `f` and `f g` are integrable on `S`.
It is the weighted mean of `g` in the closed half-plane `{w | c ≤ re w}`
(`Convex.inv_setIntegral_smul_setIntegral_smul_mem`) for the real weight `re f`.

* `MeasureTheory.le_re_setIntegral_mul_div_setIntegral`.
-/

@[expose] public section

open scoped ComplexOrder

namespace MeasureTheory

/-- **The real part of a positively weighted mean is at least an a.e. lower bound of the real
part**: if `0 < f` and `c ≤ re g` a.e. on `S`, `ν S ≠ 0`, and `f`, `f g` are integrable on `S`,
then `c ≤ re ((∫_S f g) / (∫_S f))`. -/
theorem le_re_setIntegral_mul_div_setIntegral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {S : Set X} {f g : X → ℂ} {c : ℝ} (hf : IntegrableOn f S ν)
    (hfg : IntegrableOn (fun z ↦ f z * g z) S ν) (hpos : ∀ᵐ z ∂ν.restrict S, 0 < f z)
    (hg : ∀ᵐ z ∂ν.restrict S, c ≤ (g z).re) (hS : ν S ≠ 0) :
    c ≤ ((∫ z in S, f z * g z ∂ν) / ∫ z in S, f z ∂ν).re := by
  have hfr : ∀ z, 0 < f z → f z = (((f z).re : ℝ) : ℂ) := fun z hz ↦
    Complex.ext (Complex.ofReal_re _).symm
      ((Complex.pos_iff.1 hz).2.symm.trans (Complex.ofReal_im _).symm)
  have hint : Integrable (fun z ↦ (f z).re) (ν.restrict S) := Integrable.re hf
  have hF : 0 < ∫ z in S, (f z).re ∂ν := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (hpos.mono fun z hz ↦ (Complex.pos_iff.1 hz).1.le) hint).2 ?_
    refine (pos_iff_ne_zero.2 (by rwa [Measure.restrict_apply_univ])).trans_le
      (measure_mono_ae (hpos.mono fun z hz _ ↦ (Complex.pos_iff.1 hz).1.ne'))
  have hsmul : ∀ᵐ z ∂ν.restrict S, f z * g z = (f z).re • g z :=
    hpos.mono fun z hz ↦ by rw [Complex.real_smul, ← hfr z hz]
  have key := (convex_halfSpace_re_ge c).inv_setIntegral_smul_setIntegral_smul_mem (f := g)
    (w := fun z ↦ (f z).re) (isClosed_le continuous_const Complex.continuous_re)
    (hpos.mono fun z hz ↦ (Complex.pos_iff.1 hz).1.le) hint hF hg
    ((show Integrable _ (ν.restrict S) from hfg).congr hsmul)
  have hnum : ∫ z in S, f z * g z ∂ν = ∫ z in S, (f z).re • g z ∂ν := integral_congr_ae hsmul
  have hden : ∫ z in S, f z ∂ν = ((∫ z in S, (f z).re ∂ν : ℝ) : ℂ) :=
    (integral_congr_ae (hpos.mono hfr)).trans integral_complex_ofReal
  rw [hnum, hden, div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul]
  exact key

end MeasureTheory

/-! ### Axiom guards -/

/-- info:
'MeasureTheory.le_re_setIntegral_mul_div_setIntegral' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.le_re_setIntegral_mul_div_setIntegral
