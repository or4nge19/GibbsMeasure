/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Fourier coefficients of functions holomorphic in a strip decay exponentially

**One variable** (`Complex.norm_integral_exp_mul_le_of_strip`): if `f` is `1`-periodic and
holomorphic on the closed strip `|Im z| ≤ κ`, where `‖f‖ ≤ M`, then
`‖∫₀¹ e^{-2πinx} f(x) dx‖ ≤ M e^{-2πκ|n|}`: shift the contour to `Im z = -κ sgn n`; the vertical
sides cancel by periodicity (`Complex.integral_eq_integral_shift`).

**Several variables** (`UnitAddTorus.norm_mFourierCoeff_le_of_strip`): if a continuous function on
the torus `(ℝ/ℤ)^{n+1}` extends holomorphically, in its `μ`-th variable, to the strip `|Im z| ≤ κ`
with bound `M`, then `‖ĝ(m)‖ ≤ M e^{-2πκ|m_μ|}`; if this holds in every variable,
`‖ĝ(m)‖ ≤ M e^{-2πκ‖m‖_∞}` (`UnitAddTorus.norm_mFourierCoeff_le_of_strip_sup`).
-/

@[expose] public section

open Complex Real MeasureTheory Set intervalIntegral
open scoped Interval

namespace Complex

/-- **Contour shift for periodic functions**: if `h` is `1`-periodic and holomorphic on the
rectangle `[0, 1] × [0, t]`, then `∫₀¹ h(x) dx = ∫₀¹ h(x + it) dx`. -/
theorem integral_eq_integral_shift {h : ℂ → ℂ} {t : ℝ}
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
  rw [hv] at H
  linear_combination H

/-- **Fourier coefficients of a function holomorphic in a strip** (one variable). -/
theorem norm_integral_exp_mul_le_of_strip {f : ℂ → ℂ} {κ M : ℝ} (hκ : 0 ≤ κ)
    (hper : ∀ z, f (z + 1) = f z) (hd : DifferentiableOn ℂ f {z | |z.im| ≤ κ})
    (hM : ∀ z, |z.im| ≤ κ → ‖f z‖ ≤ M) (n : ℤ) :
    ‖∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * x) * f x‖ ≤
      M * rexp (-(2 * π * κ * |(n : ℝ)|)) := by
  set h : ℂ → ℂ := fun z ↦ cexp (-2 * π * I * n * z) * f z
  set t : ℝ := -(κ * SignType.sign n)
  have ht : |t| ≤ κ := by
    rcases lt_trichotomy n 0 with hn | hn | hn <;> simp [t, hn, abs_of_nonneg hκ, hκ]
  have hper' : ∀ y : ℝ, h (1 + y * I) = h (y * I) := fun y ↦ by
    simp only [h]
    rw [add_comm, hper, show -2 * π * I * n * (y * I + 1) = -2 * π * I * n * (y * I) +
      (-n : ℤ) * (2 * π * I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      mul_one]
  have hsub : [[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), t]] ⊆ {z | |z.im| ≤ κ} := by
    rintro z ⟨-, hz⟩
    simp only [mem_preimage] at hz
    refine (abs_le.2 ⟨?_, ?_⟩).trans ht <;>
    · rcases le_total 0 t with h0 | h0
      · rw [uIcc_of_le h0] at hz; rw [abs_of_nonneg h0]; linarith [hz.1, hz.2]
      · rw [uIcc_of_ge h0] at hz; rw [abs_of_nonpos h0]; linarith [hz.1, hz.2]
  have hd' : DifferentiableOn ℂ h ([[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), t]]) :=
    ((differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)).differentiableOn
      |>.mul hd).mono hsub
  have heq := integral_eq_integral_shift hper' hd'
  simp only [h] at heq
  rw [heq]
  refine (norm_integral_le_of_norm_le_const (C := M * rexp (-(2 * π * κ * |(n : ℝ)|)))
    fun x _ ↦ ?_).trans (by simp)
  rw [norm_mul, Complex.norm_exp]
  have hre : (-2 * π * I * n * (x + t * I)).re = 2 * π * n * t := by
    simp
  rw [hre]
  have hnt : (n : ℝ) * t = -(κ * |(n : ℝ)|) := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · simp [t, hn, abs_of_neg (Int.cast_lt_zero.2 hn)]; ring
    · simp [t, hn]
    · simp [t, hn, abs_of_pos (Int.cast_pos.2 hn)]; ring
  rw [show 2 * π * n * t = -(2 * π * κ * |(n : ℝ)|) by rw [mul_assoc, hnt]; ring, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ (by simpa using ht)) (Real.exp_pos _).le

end Complex

namespace UnitAddTorus

/-- The monomial `mFourier m` splits off the `μ`-th coordinate. -/
theorem mFourier_insertNth {n : ℕ} (m : Fin (n + 1) → ℤ) (μ : Fin (n + 1)) (x : UnitAddCircle)
    (y : Fin n → UnitAddCircle) :
    mFourier m (Fin.insertNth μ x y) = fourier (m μ) x * mFourier (m ∘ μ.succAbove) y := by
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Fin.prod_univ_succAbove _ μ, Fin.insertNth_apply_same]
  simp [Fin.insertNth_apply_succAbove]

theorem norm_mFourier_apply {ι : Type*} [Fintype ι] (m : ι → ℤ) (x : UnitAddTorus ι) :
    ‖mFourier m x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by
    simp

/-- **Fourier coefficients of a function holomorphic in a strip** (several variables): if the
continuous `g` on `(ℝ/ℤ)^{n+1}` extends, in its `μ`-th variable, to `1`-periodic functions
`F y` holomorphic on `|Im z| ≤ κ` with `‖F y‖ ≤ M`, then `‖ĝ(m)‖ ≤ M e^{-2πκ|m_μ|}`. -/
theorem norm_mFourierCoeff_le_of_strip {n : ℕ} {g : UnitAddTorus (Fin (n + 1)) → ℂ}
    (hg : Continuous g) (μ : Fin (n + 1)) {κ M : ℝ} (hκ : 0 ≤ κ) {F : (Fin n → ℝ) → ℂ → ℂ}
    (hF : ∀ (y : Fin n → ℝ) (x : ℝ),
      g (Fin.insertNth μ (x : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) = F y x)
    (hper : ∀ y z, F y (z + 1) = F y z) (hd : ∀ y, DifferentiableOn ℂ (F y) {z | |z.im| ≤ κ})
    (hM : ∀ y z, |z.im| ≤ κ → ‖F y z‖ ≤ M) (m : Fin (n + 1) → ℤ) :
    ‖mFourierCoeff g m‖ ≤ M * rexp (-(2 * π * κ * |(m μ : ℝ)|)) := by
  set f : UnitAddTorus (Fin (n + 1)) → ℂ := fun x ↦ mFourier (-m) x • g x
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
  refine (norm_integral_le_of_norm_le_const (C := M * rexp (-(2 * π * κ * |(m μ : ℝ)|)))
    (Filter.Eventually.of_forall fun y ↦ ?_)).trans (by simp [H])
  -- the inner integral in the `μ`-th variable
  obtain ⟨y', rfl⟩ : ∃ y' : Fin n → ℝ, (fun j ↦ (y' j : UnitAddCircle)) = y :=
    ⟨fun j ↦ (Classical.choose (QuotientAddGroup.mk_surjective (y j))),
      funext fun j ↦ Classical.choose_spec (QuotientAddGroup.mk_surjective (y j))⟩
  have hH : H = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hinner : ∫ x, f (e.symm (x, fun j ↦ (y' j : UnitAddCircle))) ∂H =
      mFourier (-(m ∘ μ.succAbove)) (fun j ↦ (y' j : UnitAddCircle)) *
        ∫ t : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * (m μ) * t) * F y' t := by
    rw [hH, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add,
      ← intervalIntegral.integral_const_mul]
    refine integral_congr fun t _ ↦ ?_
    change mFourier (-m) (Fin.insertNth μ (t : UnitAddCircle) _) •
      g (Fin.insertNth μ (t : UnitAddCircle) _) = _
    rw [mFourier_insertNth, hF, fourier_coe_apply, smul_eq_mul]
    have : (-m) ∘ μ.succAbove = -(m ∘ μ.succAbove) := rfl
    rw [this]
    simp only [Pi.neg_apply, Int.cast_neg, ofReal_one, div_one]
    ring_nf
  rw [hinner, norm_mul, norm_mFourier_apply, one_mul]
  exact Complex.norm_integral_exp_mul_le_of_strip hκ (hper y') (hd y') (hM y') (m μ)

/-- **Fourier coefficients of a function holomorphic in a polystrip**: if the hypotheses of
`UnitAddTorus.norm_mFourierCoeff_le_of_strip` hold in every variable, then
`‖ĝ(m)‖ ≤ M e^{-2πκ|m_μ|}` for every `μ`, so `‖ĝ(m)‖ ≤ M e^{-2πκ‖m‖_∞}`. -/
theorem norm_mFourierCoeff_le_of_strip_sup {n : ℕ} {g : UnitAddTorus (Fin (n + 1)) → ℂ}
    (hg : Continuous g) {κ M : ℝ} (hκ : 0 ≤ κ) {F : Fin (n + 1) → (Fin n → ℝ) → ℂ → ℂ}
    (hF : ∀ μ (y : Fin n → ℝ) (x : ℝ),
      g (Fin.insertNth μ (x : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) = F μ y x)
    (hper : ∀ μ y z, F μ y (z + 1) = F μ y z)
    (hd : ∀ μ y, DifferentiableOn ℂ (F μ y) {z | |z.im| ≤ κ})
    (hM : ∀ μ y z, |z.im| ≤ κ → ‖F μ y z‖ ≤ M) (m : Fin (n + 1) → ℤ) :
    ‖mFourierCoeff g m‖ ≤ M * rexp (-(2 * π * κ * ‖(fun i ↦ (m i : ℝ))‖)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, ‖(fun i ↦ (m i : ℝ))‖ = |(m μ : ℝ)| := by
    obtain ⟨μ, -, hμ⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |(m i : ℝ)|)
      Finset.univ_nonempty
    refine ⟨μ, le_antisymm ?_ (by simpa using norm_le_pi_norm (fun i ↦ (m i : ℝ)) μ)⟩
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ by simpa using hμ i (by simp)
  rw [hμ]
  exact norm_mFourierCoeff_le_of_strip hg μ hκ (hF μ) (hper μ) (hd μ) (hM μ) m

end UnitAddTorus
