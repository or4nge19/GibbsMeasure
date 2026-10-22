/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.StripDecay

/-!
# Fourier coefficients of functions holomorphic in a polystrip: the `ℓ¹` rate

If `G` on `ℂ^{n+1}` is `1`-periodic in every variable and holomorphic on the closed polystrip
`{w | ∀ μ, |Im w_μ| ≤ κ}`, where `‖G‖ ≤ M`, then its Fourier coefficients on the unit cube obey

  `‖∫_{(0,1]^{n+1}} e^{-2πi m·x} G(x) dx‖ ≤ M e^{-2πκ ‖m‖₁}`

(`norm_integral_pi_Ioc_le_of_polystrip`), and the same bound holds for `mFourierCoeff` of the
function `g` on the torus `(ℝ/ℤ)^{n+1}` with `g ∘ (ℝ^{n+1} → (ℝ/ℤ)^{n+1}) = G|_{ℝ^{n+1}}`
(`UnitAddTorus.norm_mFourierCoeff_le_of_polystrip`). This sharpens the `ℓ^∞` rate
`UnitAddTorus.norm_mFourierCoeff_le_of_strip_sup` of `StripDecay.lean`, which needs holomorphy
in one variable at a time only.

The proof shifts every contour at once: moving the `μ`-th coordinate of the integration cube to
`Im = s_μ` multiplies the coefficient by `e^{-2π m_μ s_μ}`
(`Complex.integral_exp_mul_shift`, `integral_pi_Ioc_exp_mul_shift`); with
`s_μ = -κ sgn m_μ` the shifted integrand is bounded by `M`.
-/

@[expose] public section

open Complex Real MeasureTheory Set intervalIntegral Filter
open scoped Interval

namespace Complex

/-- **Shifting a periodic holomorphic function into the strip**: for `|σ| ≤ κ`,
`∫₀¹ e^{-2πinx} h(x + iσ) dx = e^{-2πnσ} ∫₀¹ e^{-2πinx} h(x) dx`. -/
theorem integral_exp_mul_shift {h : ℂ → ℂ} {κ σ : ℝ} (hσ : |σ| ≤ κ)
    (hper : ∀ z, h (z + 1) = h z) (hd : DifferentiableOn ℂ h {z | |z.im| ≤ κ}) (n : ℤ) :
    ∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * x) * h (x + σ * I) =
      (rexp (-(2 * π * n * σ)) : ℂ) * ∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * x) * h x := by
  set φ : ℂ → ℂ := fun z ↦ cexp (-2 * π * I * n * z) * h z
  have hper' : ∀ y : ℝ, φ (1 + y * I) = φ (y * I) := fun y ↦ by
    simp only [φ]
    rw [add_comm, hper, show -2 * π * I * n * (y * I + 1) = -2 * π * I * n * (y * I) +
      (-n : ℤ) * (2 * π * I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      mul_one]
  have hsub : [[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), σ]] ⊆ {z | |z.im| ≤ κ} := by
    rintro z ⟨-, hz⟩
    simp only [mem_preimage] at hz
    refine (abs_le.2 ⟨?_, ?_⟩).trans hσ <;>
    · rcases le_total 0 σ with h0 | h0
      · rw [uIcc_of_le h0] at hz; rw [abs_of_nonneg h0]; linarith [hz.1, hz.2]
      · rw [uIcc_of_ge h0] at hz; rw [abs_of_nonpos h0]; linarith [hz.1, hz.2]
  have hd' : DifferentiableOn ℂ φ ([[(0 : ℝ), 1]] ×ℂ [[(0 : ℝ), σ]]) :=
    ((differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)).differentiableOn
      |>.mul hd).mono hsub
  have heq := integral_eq_integral_shift hper' hd'
  have hφ : ∀ x : ℝ, φ (x + σ * I) =
      (rexp (2 * π * n * σ) : ℂ) * (cexp (-2 * π * I * n * x) * h (x + σ * I)) := fun x ↦ by
    simp only [φ]
    rw [show -2 * π * I * n * (x + σ * I) = -2 * π * I * n * x + ((2 * π * n * σ : ℝ) : ℂ) by
      push_cast; linear_combination (-2 * π * n * σ) * I_sq, Complex.exp_add, ← ofReal_exp]
    ring
  have h1 : ∫ x : ℝ in (0 : ℝ)..1, φ (x + σ * I) = (rexp (2 * π * n * σ) : ℂ) *
      ∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * x) * h (x + σ * I) := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun x _ ↦ hφ x
  change _ = _ * ∫ x : ℝ in (0 : ℝ)..1, φ x
  rw [heq, h1, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ofReal_one, one_mul]

end Complex

namespace MeasureTheory

variable {n : ℕ}

/-- A continuous function is integrable for the uniform probability on the cube `(0, 1]^ι`. -/
theorem integrable_pi_Ioc_of_continuous {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℂ}
    (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : ι ↦ volume.restrict (Ioc (0 : ℝ) 1)) := by
  rw [← Measure.restrict_pi_pi]
  exact (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (pi_mono fun _ _ ↦ Ioc_subset_Icc_self)

/-- **Fubini on the cube, splitting off the `μ`-th coordinate.** -/
theorem integral_pi_Ioc_eq_integral_insertNth (μ : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → ℂ}
    (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Ioc (0 : ℝ) 1))) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Ioc (0 : ℝ) 1)) =
      ∫ y, (∫ x : ℝ in (0 : ℝ)..1, f (Fin.insertNth μ x y))
        ∂(Measure.pi fun _ : Fin n ↦ volume.restrict (Ioc (0 : ℝ) 1)) := by
  set ν : Measure ℝ := volume.restrict (Ioc 0 1)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) μ
  have he : MeasurePreserving e (Measure.pi fun _ ↦ ν) (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) :=
    measurePreserving_piFinSuccAbove (fun _ ↦ ν) μ
  have hint : Integrable (fun p ↦ f (e.symm p)) (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hf
  rw [← he.symm.integral_comp' f, integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  exact (intervalIntegral.integral_of_le zero_le_one).symm

/-- **Shifting one coordinate of the cube into the polystrip**: for `G` periodic and holomorphic
on the polystrip of width `κ` and `|s_ν| ≤ κ`, moving the `μ`-th coordinate from `Im = 0` to
`Im = s_μ` multiplies the Fourier coefficient by `e^{-2π m_μ s_μ}`. -/
theorem integral_pi_Ioc_exp_mul_shift {G : (Fin (n + 1) → ℂ) → ℂ} {κ : ℝ}
    (hper : ∀ μ w, G (w + Pi.single μ 1) = G w)
    (hd : DifferentiableOn ℂ G {w | ∀ μ, |(w μ).im| ≤ κ}) (m : Fin (n + 1) → ℤ)
    {s : Fin (n + 1) → ℝ} (hs : ∀ ν, |s ν| ≤ κ) (μ : Fin (n + 1)) :
    ∫ x, cexp (-2 * π * I * ∑ i, m i * x i) * G (fun i ↦ x i + s i * I)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Ioc (0 : ℝ) 1)) =
      (rexp (-(2 * π * m μ * s μ)) : ℂ) *
        ∫ x, cexp (-2 * π * I * ∑ i, m i * x i) * G (fun i ↦ x i + Function.update s μ 0 i * I)
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hκ : 0 ≤ κ := (abs_nonneg _).trans (hs μ)
  have hcont : ∀ s' : Fin (n + 1) → ℝ, (∀ ν, |s' ν| ≤ κ) → Continuous fun x : Fin (n + 1) → ℝ ↦
      cexp (-2 * π * I * ∑ i, m i * x i) * G (fun i ↦ x i + s' i * I) := fun s' hs' ↦ by
    refine Continuous.mul (by fun_prop) (hd.continuousOn.comp_continuous (by fun_prop) ?_)
    intro x ν
    simpa using hs' ν
  have hs0 : ∀ ν, |Function.update s μ 0 ν| ≤ κ := fun ν ↦ by
    rcases eq_or_ne ν μ with rfl | h
    · simpa using hκ
    · rw [Function.update_of_ne h]
      exact hs ν
  rw [integral_pi_Ioc_eq_integral_insertNth μ (integrable_pi_Ioc_of_continuous (hcont s hs)),
    integral_pi_Ioc_eq_integral_insertNth μ (integrable_pi_Ioc_of_continuous (hcont _ hs0)),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  set c : Fin n → ℂ := fun j ↦ y j + s (μ.succAbove j) * I
  set h : ℂ → ℂ := fun z ↦ G (Fin.insertNth μ z c)
  set e : ℂ := cexp (-2 * π * I * ((∑ j, (m (μ.succAbove j) : ℝ) * y j : ℝ) : ℂ))
  have hsum : ∀ x : ℝ, ∑ i, (m i : ℝ) * (Fin.insertNth μ x y : Fin (n + 1) → ℝ) i =
      m μ * x + ∑ j, (m (μ.succAbove j) : ℝ) * y j := fun x ↦ by
    rw [Fin.sum_univ_succAbove _ μ, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]
  have hexp : ∀ x : ℝ, cexp (-2 * π * I *
      ((∑ i, (m i : ℝ) * (Fin.insertNth μ x y : Fin (n + 1) → ℝ) i : ℝ) : ℂ)) =
      e * cexp (-2 * π * I * m μ * x) := fun x ↦ by
    simp only [e]
    rw [hsum, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hG1 : ∀ x : ℝ, (fun i ↦ ((Fin.insertNth μ x y : Fin (n + 1) → ℝ) i : ℂ) + s i * I) =
      Fin.insertNth μ ((x : ℂ) + s μ * I) c := fun x ↦ by
    funext i
    rcases Fin.eq_self_or_eq_succAbove μ i with rfl | ⟨j, rfl⟩ <;> simp [c]
  have hG0 : ∀ x : ℝ, (fun i ↦ ((Fin.insertNth μ x y : Fin (n + 1) → ℝ) i : ℂ) +
      Function.update s μ 0 i * I) = Fin.insertNth μ (x : ℂ) c := fun x ↦ by
    funext i
    rcases Fin.eq_self_or_eq_succAbove μ i with rfl | ⟨j, rfl⟩
    · simp
    · simp [c]
  have hhper : ∀ z, h (z + 1) = h z := fun z ↦ by
    simp only [h]
    rw [← hper μ (Fin.insertNth μ z c)]
    congr 1
    funext i
    rcases Fin.eq_self_or_eq_succAbove μ i with rfl | ⟨j, rfl⟩
    · simp
    · simp
  have hhd : DifferentiableOn ℂ h {z | |z.im| ≤ κ} := by
    have hins : Differentiable ℂ fun z : ℂ ↦ (Fin.insertNth μ z c : Fin (n + 1) → ℂ) := by
      refine differentiable_pi.2 fun i ↦ ?_
      rcases Fin.eq_self_or_eq_succAbove μ i with rfl | ⟨j, rfl⟩
      · simp
      · simp
    refine hd.comp hins.differentiableOn fun z hz ν ↦ ?_
    rcases Fin.eq_self_or_eq_succAbove μ ν with rfl | ⟨j, rfl⟩
    · simpa using hz
    · simpa [c] using hs (μ.succAbove j)
  simp only [hexp, hG1, hG0]
  simp only [mul_assoc e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hshift := Complex.integral_exp_mul_shift (hs μ) hhper hhd (m μ)
  simp only [h] at hshift
  rw [hshift]
  ring

/-- **Fourier coefficients of a function holomorphic in a polystrip decay at the `ℓ¹` rate**:
if `G` is `1`-periodic in every variable and holomorphic on the polystrip `|Im w_μ| ≤ κ`, where
`‖G‖ ≤ M`, then `‖∫_{(0,1]^{n+1}} e^{-2πi m·x} G(x) dx‖ ≤ M e^{-2πκ ∑_μ |m_μ|}`. -/
theorem norm_integral_pi_Ioc_le_of_polystrip {G : (Fin (n + 1) → ℂ) → ℂ} {κ M : ℝ}
    (hκ : 0 ≤ κ) (hper : ∀ μ w, G (w + Pi.single μ 1) = G w)
    (hd : DifferentiableOn ℂ G {w | ∀ μ, |(w μ).im| ≤ κ})
    (hM : ∀ w, (∀ μ, |(w μ).im| ≤ κ) → ‖G w‖ ≤ M) (m : Fin (n + 1) → ℤ) :
    ‖∫ x, cexp (-2 * π * I * ∑ i, m i * x i) * G (fun i ↦ x i)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Ioc (0 : ℝ) 1))‖ ≤
      M * rexp (-(2 * π * κ * ∑ i, |(m i : ℝ)|)) := by
  set J : (Fin (n + 1) → ℝ) → ℂ := fun s ↦ ∫ x, cexp (-2 * π * I * ∑ i, m i * x i) *
    G (fun i ↦ x i + s i * I) ∂(Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Ioc (0 : ℝ) 1))
  set t : Fin (n + 1) → ℝ := fun i ↦ -(κ * SignType.sign (m i))
  have ht : ∀ i, |t i| ≤ κ := fun i ↦ by
    rcases lt_trichotomy (m i) 0 with h | h | h <;> simp [t, h, abs_of_nonneg hκ, hκ]
  have hmt : ∀ i, (m i : ℝ) * t i = -(κ * |(m i : ℝ)|) := fun i ↦ by
    rcases lt_trichotomy (m i) 0 with h | h | h
    · simp [t, h, abs_of_neg (Int.cast_lt_zero.2 h)]; ring
    · simp [t, h]
    · simp [t, h, abs_of_pos (Int.cast_pos.2 h)]; ring
  have key : ∀ S : Finset (Fin (n + 1)), J (fun _ ↦ 0) =
      (rexp (2 * π * ∑ i ∈ S, m i * t i) : ℂ) * J (fun i ↦ if i ∈ S then t i else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert μ S hμ ih =>
      set sS : Fin (n + 1) → ℝ := fun i ↦ if i ∈ S then t i else 0
      set sS' : Fin (n + 1) → ℝ := fun i ↦ if i ∈ insert μ S then t i else 0
      have hb : ∀ ν, |sS' ν| ≤ κ := fun ν ↦ by
        simp only [sS']
        split_ifs
        · exact ht ν
        · simpa using hκ
      have hupd : Function.update sS' μ 0 = sS := by
        funext ν
        rcases eq_or_ne ν μ with rfl | h
        · simp [sS, hμ]
        · simp [sS, sS', h]
      have hshift := integral_pi_Ioc_exp_mul_shift hper hd m hb μ
      rw [hupd] at hshift
      have hsμ : sS' μ = t μ := by simp [sS']
      have hJ : J sS = (rexp (2 * π * m μ * t μ) : ℂ) * J sS' := by
        change _ = _ * (∫ x, _ ∂_)
        rw [hshift, hsμ, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, ofReal_one, one_mul]
      rw [ih, hJ, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, Finset.sum_insert hμ]
      congr 3
      ring
  have h0 := key Finset.univ
  simp only [Finset.mem_univ, ite_true] at h0
  have hJ0 : (∫ x, cexp (-2 * π * I * ∑ i, m i * x i) * G (fun i ↦ x i)
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Ioc (0 : ℝ) 1))) = J (fun _ ↦ 0) := by
    simp [J]
  have hJt : ‖J t‖ ≤ M := by
    refine (norm_integral_le_of_norm_le_const (C := M) (Eventually.of_forall fun x ↦ ?_)).trans
      (by simp [measureReal_def, Measure.pi_univ, Real.volume_Ioc])
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * (π : ℂ) * I * ((∑ i, (m i : ℝ) * x i : ℝ) : ℂ)).re = 0 := by
      simp
    rw [hre, Real.exp_zero, one_mul]
    exact hM _ fun μ ↦ by simpa using ht μ
  rw [hJ0, h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  have hsum : 2 * π * ∑ i, (m i : ℝ) * t i = -(2 * π * κ * ∑ i, |(m i : ℝ)|) := by
    simp only [hmt, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [hsum]
  exact mul_le_mul_of_nonneg_right hJt (Real.exp_pos _).le

end MeasureTheory

namespace UnitAddTorus

/-- **Fourier coefficients on the torus of a function holomorphic in a polystrip decay at the
`ℓ¹` rate**: if `g` on `(ℝ/ℤ)^{n+1}` lifts to `G` on `ℝ^{n+1} ⊂ ℂ^{n+1}`, with `G` periodic and
holomorphic on the polystrip `|Im w_μ| ≤ κ` where `‖G‖ ≤ M`, then
`‖ĝ(m)‖ ≤ M e^{-2πκ ∑_μ |m_μ|}`. -/
theorem norm_mFourierCoeff_le_of_polystrip {n : ℕ} {g : UnitAddTorus (Fin (n + 1)) → ℂ}
    {G : (Fin (n + 1) → ℂ) → ℂ} {κ M : ℝ} (hκ : 0 ≤ κ)
    (hgG : ∀ x : Fin (n + 1) → ℝ, g (fun i ↦ (x i : UnitAddCircle)) = G (fun i ↦ x i))
    (hper : ∀ μ w, G (w + Pi.single μ 1) = G w)
    (hd : DifferentiableOn ℂ G {w | ∀ μ, |(w μ).im| ≤ κ})
    (hM : ∀ w, (∀ μ, |(w μ).im| ≤ κ) → ‖G w‖ ≤ M) (m : Fin (n + 1) → ℤ) :
    ‖mFourierCoeff g m‖ ≤ M * rexp (-(2 * π * κ * ∑ i, |(m i : ℝ)|)) := by
  set H : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hH : H = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  set φ : (Fin (n + 1) → ℝ) → UnitAddTorus (Fin (n + 1)) := fun x i ↦ (x i : UnitAddCircle)
  have hφ : MeasurePreserving φ (Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Ioc (0 : ℝ) 1))
      (Measure.pi fun _ : Fin (n + 1) ↦ H) :=
    measurePreserving_pi _ _ fun _ ↦ by
      rw [hH]
      simpa using UnitAddCircle.measurePreserving_mk 0
  have hgc : Continuous g := by
    have hq : Topology.IsQuotientMap φ :=
      (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
    rw [hq.continuous_iff, show g ∘ φ = fun x ↦ G (fun i ↦ x i) from funext hgG]
    exact hd.continuousOn.comp_continuous (by fun_prop) fun x μ ↦ by simpa using hκ
  have h1 : mFourierCoeff g m = ∫ x, mFourier (-m) x • g x ∂(Measure.pi fun _ ↦ H) := rfl
  have hf : AEStronglyMeasurable (fun x ↦ mFourier (-m) x • g x)
      (Measure.map φ (Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Ioc (0 : ℝ) 1))) :=
    ((mFourier (-m)).continuous.smul hgc).aestronglyMeasurable
  rw [h1, ← hφ.map_eq, integral_map hφ.measurable.aemeasurable hf]
  have hint : ∀ x, mFourier (-m) (φ x) • g (φ x) =
      cexp (-2 * π * I * ∑ i, m i * x i) * G (fun i ↦ x i) := fun x ↦ by
    rw [hgG, smul_eq_mul]
    congr 1
    simp only [mFourier, ContinuousMap.coe_mk, φ, fourier_coe_apply, Pi.neg_apply, Int.cast_neg,
      ofReal_one, div_one, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [hint]
  exact MeasureTheory.norm_integral_pi_Ioc_le_of_polystrip hκ hper hd hM m

end UnitAddTorus
