/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.StripDecay

/-!
# Shifting the contour of torus Fourier coefficients

For a vector-valued `1`-periodic function `h` holomorphic on the rectangle `[0, 1] × [0, t]`,
`∫₀¹ h(x) dx = ∫₀¹ h(x + it) dx` (`Complex.intervalIntegral_eq_shift`; the scalar case is
`Complex.integral_eq_integral_shift`). On the torus `(ℝ/ℤ)^{n+1}`, if `g` extends in its `μ`-th
variable to `1`-periodic functions `F y` holomorphic on `[0, 1] × [0, t]`, and `g'` is the shifted
function `x ↦ F y (x_μ + it)`, then the Fourier coefficients are related by
`ĝ(m) = e^{2π m_μ t} ĝ'(m)` (`UnitAddTorus.mFourierCoeff_eq_exp_mul_of_strip`). With
`t = -κ sgn m_μ` this is the factor `e^{-2πκ|m_μ|}`, which combines with a decay bound for `ĝ'`.
A `ℤ^ι`-periodic function on `ℝ^ι` descends to the torus (`UnitAddTorus.descend`,
`UnitAddTorus.descend_coe`, `UnitAddTorus.continuous_descend`).

Searched (pin `d13f23b7`, carrier): `Complex.integral_eq_integral_shift`,
`UnitAddTorus.norm_mFourierCoeff_le_of_strip` (`AddCircleMulti/StripDecay`, scalar, bounds only);
`Complex.integral_add_I_smul_eq` (`Analysis/Complex/ContourShift`, entire functions on `ℝⁿ`).
-/

@[expose] public section

noncomputable section

open Complex Real MeasureTheory Set intervalIntegral
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Complex

/-- **Contour shift for periodic vector-valued functions**: if `h` is `1`-periodic on the vertical
segment and holomorphic on the rectangle `[0, 1] × [0, t]`, then
`∫₀¹ h(x) dx = ∫₀¹ h(x + it) dx`. -/
theorem intervalIntegral_eq_shift {h : ℂ → E} {t : ℝ}
    (hper : ∀ y : ℝ, h (1 + y * I) = h (y * I))
    (hd : DifferentiableOn ℂ h ([[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), t]])) :
    ∫ x : ℝ in (0 : ℝ)..1, h x = ∫ x : ℝ in (0 : ℝ)..1, h (x + t * I) := by
  have H := integral_boundary_rect_eq_zero_of_differentiableOn h 0 (1 + t * I)
    (by simpa using hd)
  simp only [zero_re, zero_im, ofReal_zero, zero_mul, add_zero, add_re, one_re, mul_re, I_re,
    mul_zero, ofReal_re, I_im, mul_one, sub_self, add_im, one_im, mul_im, ofReal_im, zero_add,
    ofReal_one] at H
  have hv : (∫ y : ℝ in (0 : ℝ)..t, h (1 + y * I)) = ∫ y : ℝ in (0 : ℝ)..t, h (y * I) :=
    integral_congr fun y _ ↦ hper y
  rw [hv, add_sub_cancel_right] at H
  exact sub_eq_zero.1 H

end Complex

namespace UnitAddTorus

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- **The function on the torus induced by a `ℤ^ι`-periodic function on `ℝ^ι`**, through the chosen
representatives; it lifts to `F` when `F` is periodic (`descend_coe`). -/
noncomputable def descend {ι : Type*} (F : (ι → ℝ) → E) (x : UnitAddTorus ι) : E :=
  F fun i ↦ (x i).out

theorem exists_out_coe_eq (y : ℝ) : ∃ k : ℤ, ((y : UnitAddCircle).out : ℝ) = y + k := by
  have h := QuotientAddGroup.out_eq' (y : UnitAddCircle)
  rw [QuotientAddGroup.eq] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  push_cast
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem descend_coe {ι : Type*} {F : (ι → ℝ) → E}
    (hper : ∀ (y : ι → ℝ) (k : ι → ℤ), F (y + fun i ↦ (k i : ℝ)) = F y) (y : ι → ℝ) :
    descend F (fun i ↦ (y i : UnitAddCircle)) = F y := by
  choose k hk using fun i ↦ exists_out_coe_eq (y i)
  rw [descend, show (fun i ↦ ((y i : UnitAddCircle).out : ℝ)) = y + fun i ↦ (k i : ℝ) from
    funext hk, hper]

omit [NormedSpace ℂ E] in
theorem continuous_descend {ι : Type*} [Finite ι] {F : (ι → ℝ) → E}
    (hper : ∀ (y : ι → ℝ) (k : ι → ℤ), F (y + fun i ↦ (k i : ℝ)) = F y) (hF : Continuous F) :
    Continuous (descend F) := by
  have hq : IsOpenQuotientMap (Pi.map fun (_ : ι) (t : ℝ) ↦ (t : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  rw [hq.isQuotientMap.continuous_iff]
  have : descend F ∘ Pi.map (fun (_ : ι) (t : ℝ) ↦ (t : UnitAddCircle)) = F :=
    funext fun y ↦ descend_coe hper y
  rw [this]
  exact hF

/-- **The Fourier coefficients along the `μ`-th variable**: for continuous `g` on
`(ℝ/ℤ)^{n+1}`, `ĝ(m) = ∫_y e_{-m'}(y) ∫₀¹ e^{-2πi m_μ x} g(x, y) dx dy`, `m' = m ∘ μ.succAbove`. -/
theorem mFourierCoeff_eq_integral_insertNth {n : ℕ} {g : UnitAddTorus (Fin (n + 1)) → E}
    (hg : Continuous g) (μ : Fin (n + 1)) (m : Fin (n + 1) → ℤ) :
    mFourierCoeff g m = ∫ y : Fin n → UnitAddCircle,
      mFourier (-(m ∘ μ.succAbove)) y • (∫ x : ℝ in (0 : ℝ)..1,
        cexp (-2 * π * I * (m μ) * x) • g (Fin.insertNth μ (x : UnitAddCircle) y))
          ∂(Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) := by
  set f : UnitAddTorus (Fin (n + 1)) → E := fun x ↦ mFourier (-m) x • g x
  have hfc : Continuous f := (mFourier (-m)).continuous.smul hg
  set H : Measure UnitAddCircle := AddCircle.haarAddCircle
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) μ
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ H)
      (H.prod (Measure.pi fun _ : Fin n ↦ H)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ H) μ
  have hint : Integrable (fun p ↦ f (e.symm p)) (H.prod (Measure.pi fun _ : Fin n ↦ H)) := by
    have hf : Integrable f (Measure.pi fun _ : Fin (n + 1) ↦ H) :=
      (hfc.continuousOn.integrableOn_compact isCompact_univ).integrable_of_forall_notMem_eq_zero
        (by simp)
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hf
  have h1 : mFourierCoeff g m =
      ∫ y, ∫ x, f (e.symm (x, y)) ∂H ∂(Measure.pi fun _ : Fin n ↦ H) := by
    rw [← integral_prod_symm _ hint, he.symm.integral_comp' f]
    rfl
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hH : H = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  change ∫ x, f (e.symm (x, y)) ∂H = mFourier (-(m ∘ μ.succAbove)) y • ∫ x : ℝ in (0 : ℝ)..1,
    cexp (-2 * π * I * (m μ) * x) • g (Fin.insertNth μ (x : UnitAddCircle) y)
  rw [hH, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add,
    ← intervalIntegral.integral_smul]
  refine integral_congr fun t _ ↦ ?_
  change mFourier (-m) (Fin.insertNth μ (t : UnitAddCircle) y) •
    g (Fin.insertNth μ (t : UnitAddCircle) y) = _
  rw [mFourier_insertNth, fourier_coe_apply, smul_smul]
  have : (-m) ∘ μ.succAbove = -(m ∘ μ.succAbove) := rfl
  rw [this]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, ofReal_one, div_one]
  ring_nf

/-- **The contour shift of torus Fourier coefficients**: if the continuous `g` on `(ℝ/ℤ)^{n+1}`
extends, in its `μ`-th variable, to `1`-periodic functions `F y` holomorphic on the rectangle
`[0, 1] × [0, t]`, and the continuous `g'` is the shifted function `F y (x_μ + it)`, then
`ĝ(m) = e^{2π m_μ t} ĝ'(m)`. -/
theorem mFourierCoeff_eq_exp_mul_of_strip {n : ℕ} {g g' : UnitAddTorus (Fin (n + 1)) → E}
    (hg : Continuous g) (hg' : Continuous g') (μ : Fin (n + 1)) (t : ℝ)
    {F : (Fin n → ℝ) → ℂ → E}
    (hF : ∀ (y : Fin n → ℝ) (x : ℝ),
      g (Fin.insertNth μ (x : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) = F y x)
    (hF' : ∀ (y : Fin n → ℝ) (x : ℝ),
      g' (Fin.insertNth μ (x : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) = F y (x + t * I))
    (hper : ∀ y (z : ℂ), F y (z + 1) = F y z)
    (hd : ∀ y, DifferentiableOn ℂ (F y) ([[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), t]]))
    (m : Fin (n + 1) → ℤ) :
    mFourierCoeff g m = ((Real.exp (2 * π * m μ * t) : ℝ) : ℂ) • mFourierCoeff g' m := by
  rw [mFourierCoeff_eq_integral_insertNth hg μ, mFourierCoeff_eq_integral_insertNth hg' μ,
    ← MeasureTheory.integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  obtain ⟨y', rfl⟩ : ∃ y' : Fin n → ℝ, (fun j ↦ (y' j : UnitAddCircle)) = y :=
    ⟨fun j ↦ (Classical.choose (QuotientAddGroup.mk_surjective (y j))),
      funext fun j ↦ Classical.choose_spec (QuotientAddGroup.mk_surjective (y j))⟩
  change mFourier (-(m ∘ μ.succAbove)) (fun j ↦ (y' j : UnitAddCircle)) • (∫ x : ℝ in (0 : ℝ)..1,
      cexp (-2 * π * I * (m μ) * x) • g (Fin.insertNth μ (x : UnitAddCircle) fun j ↦ (y' j : _))) =
    ((Real.exp (2 * π * m μ * t) : ℝ) : ℂ) • (mFourier (-(m ∘ μ.succAbove))
      (fun j ↦ (y' j : UnitAddCircle)) • ∫ x : ℝ in (0 : ℝ)..1,
        cexp (-2 * π * I * (m μ) * x) • g' (Fin.insertNth μ (x : UnitAddCircle) fun j ↦ (y' j : _)))
  rw [smul_comm _ (mFourier _ _)]
  congr 1
  simp only [hF, hF']
  set h : ℂ → E := fun z ↦ cexp (-2 * π * I * (m μ) * z) • F y' z
  have hper' : ∀ s : ℝ, h (1 + s * I) = h (s * I) := fun s ↦ by
    simp only [h]
    rw [add_comm (1 : ℂ), hper, show -2 * π * I * (m μ) * (s * I + 1) =
      -2 * π * I * (m μ) * (s * I) + (-(m μ) : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hd1 : DifferentiableOn ℂ (fun z : ℂ ↦ cexp (-2 * π * I * (m μ) * z))
      ([[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), t]]) := by fun_prop
  have heq := Complex.intervalIntegral_eq_shift hper' (hd1.smul (hd y'))
  simp only [h] at heq
  rw [heq, ← intervalIntegral.integral_smul]
  refine integral_congr fun x _ ↦ ?_
  simp only [smul_smul]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end UnitAddTorus
