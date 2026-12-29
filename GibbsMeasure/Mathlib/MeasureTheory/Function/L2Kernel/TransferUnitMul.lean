/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferRelabel
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Trace

/-!
# Unimodular multiplications on both sides of a transfer operator

If a slab integrand is multiplied by a function `s` of modulus one of the upper mirror data and a
function `t` of modulus one of the lower mirror data,
`g'(x, w, x')_{I' I} = s(x', I') g(x, w, x')_{I' I} t(x, I)`, its transfer operator is
`M_s 𝔖[g] M_t`, with no integrability hypothesis (both kernels are square integrable or neither
is). This is the gauge covariance of a slab operator under a gauge of its two boundary spaces.

* `MeasureTheory.transferKernel_eq_mul_mul`: the transfer kernel is `s(x', I') k t(x, I)`.
* `MeasureTheory.transferOp_eq_unitMul_comp_comp_unitMul`: `𝔖[g'] = M_s 𝔖[g] M_t`;
  `MeasureTheory.transferOp_eq_unitMul_comp_of_mul`: the upper side alone, `𝔖[g'] = M_s 𝔖[g]`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace MeasureTheory

section TwoSided

variable {Z S J : Type*} [MeasurableSpace Z] [MeasurableSpace S] {ν : Measure S}
  {ζ : Measure Z}

omit [MeasurableSpace Z] in
/-- **The transfer kernel of an integrand multiplied on both sides**: if
`g'(x, w, x')_{I' I} = s(x', I') g(x, w, x')_{I' I} t(x, I)`, the transfer kernel of `g'` at
`((x', I'), (x, I))` is `s(x', I') k((x', I'), (x, I)) t(x, I)`. -/
theorem transferKernel_eq_mul_mul {g g' : Z → S → Z → Matrix J J ℂ} (s t : Z × J → ℂ)
    (hrel : ∀ x w x' I' I, g' x w x' I' I = s (x', I') * g x w x' I' I * t (x, I))
    (p : (Z × J) × (Z × J)) :
    transferKernel ν g' p = s p.1 * transferKernel ν g p * t p.2 := by
  simp only [transferKernel, hrel, Prod.mk.eta]
  rw [integral_mul_const, integral_const_mul]

variable [MeasurableSpace J] [Countable J]

/-- **Unimodular multiplications on both sides of a transfer operator**: if
`g'(x, w, x')_{I' I} = s(x', I') g(x, w, x')_{I' I} t(x, I)` with measurable `s`, `t` of modulus
one, then `𝔖[g'] = M_s 𝔖[g] M_t` (`Lp.unitMulₗᵢ`, unitary: `unitMul_comp_compMeasurePreserving_
mem_unitary`). Both kernels are square integrable or neither is; in the second case both
transfer operators are `0`. -/
theorem transferOp_eq_unitMul_comp_comp_unitMul [SFinite ζ] {g g' : Z → S → Z → Matrix J J ℂ}
    (s t : Z × J → ℂ) (hs : Measurable s) (hs1 : ∀ y, ‖s y‖ = 1) (ht : Measurable t)
    (ht1 : ∀ y, ‖t y‖ = 1)
    (hrel : ∀ x w x' I' I, g' x w x' I' I = s (x', I') * g x w x' I' I * t (x, I)) :
    transferOp ν ζ g' = (Lp.unitMulₗᵢ s hs hs1).toContinuousLinearMap ∘L transferOp ν ζ g ∘L
      (Lp.unitMulₗᵢ t ht ht1).toContinuousLinearMap := by
  classical
  have hk : transferKernel ν g' = fun p ↦ s p.1 * (transferKernel ν g p * t p.2) :=
    funext fun p ↦ (transferKernel_eq_mul_mul s t hrel p).trans (mul_assoc _ _ _)
  have hsm : AEStronglyMeasurable (fun p : (Z × J) × (Z × J) ↦ s p.1)
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) :=
    (hs.comp measurable_fst).aestronglyMeasurable
  have htm : AEStronglyMeasurable (fun p : (Z × J) × (Z × J) ↦ t p.2)
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) :=
    (ht.comp measurable_snd).aestronglyMeasurable
  by_cases hK : MemLp (transferKernel ν g) 2 ((ζ.prod Measure.count).prod (ζ.prod Measure.count))
  · have hm : MemLp (transferKernel ν g') 2
        ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := by
      rw [hk]
      refine hK.of_le (hsm.mul (hK.aestronglyMeasurable.mul htm)) (ae_of_all _ fun p ↦ ?_)
      rw [norm_mul, norm_mul, hs1, ht1, one_mul, mul_one]
    have hR := ((hasL2Kernel_transferOp_of_memLp hK).comp_mul_right
      (M := (Lp.unitMulₗᵢ t ht ht1).toContinuousLinearMap)
      fun f ↦ Lp.coeFn_unitMulₗᵢ t ht ht1 f).unitMul_comp s hs hs1
    have hL := hasL2Kernel_transferOp_of_memLp hm
    rw [hk] at hL
    exact hL.unique hR
  · have hm : ¬ MemLp (transferKernel ν g') 2
        ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := fun hm ↦ hK (by
      have hk' : transferKernel ν g = fun p ↦ conj (s p.1) * transferKernel ν g' p *
          conj (t p.2) := funext fun p ↦ by
        have h1 := Complex.conj_mul' (s p.1)
        have h2 := Complex.mul_conj' (t p.2)
        rw [hs1, Complex.ofReal_one, one_pow] at h1
        rw [ht1, Complex.ofReal_one, one_pow] at h2
        rw [transferKernel_eq_mul_mul s t hrel p]
        linear_combination (-(transferKernel ν g p * (t p.2 * conj (t p.2)))) * h1 +
          (-transferKernel ν g p) * h2
      rw [hk']
      refine hm.of_le (((Complex.continuous_conj.measurable.comp (hs.comp measurable_fst)
        ).aestronglyMeasurable.mul hm.aestronglyMeasurable).mul
          (Complex.continuous_conj.measurable.comp (ht.comp measurable_snd)).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hs1, ht1, one_mul, mul_one])
    have e : transferOp ν ζ g' = 0 := by rw [transferOp, dite_eq_right hm]
    have e' : transferOp ν ζ g = 0 := by rw [transferOp, dite_eq_right hK]
    rw [e, e', ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- **A unimodular multiplication on the upper side of a transfer operator**: if
`g'(x, w, x')_{I' I} = s(x', I') g(x, w, x')_{I' I}` with `s` measurable of modulus one, then
`𝔖[g'] = M_s 𝔖[g]` (`transferOp_eq_unitMul_comp_comp_unitMul` with `t = 1`). -/
theorem transferOp_eq_unitMul_comp_of_mul [SFinite ζ] {g g' : Z → S → Z → Matrix J J ℂ}
    (s : Z × J → ℂ) (hs : Measurable s) (hs1 : ∀ y, ‖s y‖ = 1)
    (hrel : ∀ x w x' I' I, g' x w x' I' I = s (x', I') * g x w x' I' I) :
    transferOp ν ζ g' = (Lp.unitMulₗᵢ s hs hs1).toContinuousLinearMap ∘L transferOp ν ζ g := by
  have h1 : (Lp.unitMulₗᵢ (μ := ζ.prod (Measure.count : Measure J)) (fun _ : Z × J ↦ (1 : ℂ))
      measurable_const fun _ ↦ norm_one).toContinuousLinearMap = ContinuousLinearMap.id ℂ _ :=
    ContinuousLinearMap.ext fun f ↦ Lp.ext ((Lp.coeFn_unitMulₗᵢ (fun _ : Z × J ↦ (1 : ℂ))
      measurable_const (fun _ ↦ norm_one) f).trans (ae_of_all _ fun x ↦ one_mul (f x)))
  rw [transferOp_eq_unitMul_comp_comp_unitMul s (fun _ ↦ 1) hs hs1 measurable_const
    (fun _ ↦ norm_one) fun x w x' I' I ↦ by rw [hrel, mul_one], h1, ContinuousLinearMap.comp_id]

end TwoSided

end MeasureTheory
