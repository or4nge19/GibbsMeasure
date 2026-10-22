/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.ExpNegAbs

/-!
# The Yukawa potential and its Fourier transform

For `M : ℝ`, the **Yukawa potential** on a real normed space is
`yukawa M x = e^{-M‖x‖} / (4π‖x‖)` (with Lean's `x / 0 = 0` at the origin). On a real inner
product space `V` of dimension three and for `M > 0` it is integrable, and its Fourier transform,
in Mathlib's normalization `𝓕 f ξ = ∫ 𝐞(-⟪x, ξ⟫) f x`, is

  `𝓕 (yukawa M) ξ = 1 / (M² + 4π² ‖ξ‖²)`,

the symbol of `(M² - Δ)⁻¹` in this normalization; no operator statement is made here.

## Main results

* `integrable_yukawa`: `yukawa M` is integrable on `V`, `finrank ℝ V = 3`, `M > 0`.
* `fourier_yukawa`: `𝓕 (yukawa M) ξ = (M² + 4π² ‖ξ‖²)⁻¹`; `integral_yukawa`:
  `∫ yukawa M = M⁻²`.
* `integral_yukawa_sqrt_sq_add`: the integral of `yukawa M` over a plane at distance `|s|` from
  the origin is `e^{-M|s|} / (2M)`, in coordinates
  `∫_{ℝ²} yukawa M √(s² + p₁² + p₂²) dp = e^{-M|s|} / (2M)`.
* `integral_fun_sq_add_sq`: radial integrals in the plane,
  `∫_{ℝ²} f (p₁² + p₂²) dp = 2π ∫₀^∞ ρ f (ρ²) dρ`.
* `Real.integral_Ioi_mul_exp_neg_mul_sqrt_div_sqrt`:
  `∫₀^∞ ρ e^{-M√(s² + ρ²)} / √(s² + ρ²) dρ = e^{-M|s|} / M`.
* `exists_orthonormalBasis_inner_eq_norm_mul_repr_zero`: every `ξ` is `‖ξ‖` times the first vector
  of some orthonormal basis.

## Implementation notes

The Fourier transform is computed by slicing, not by Fourier inversion. An orthonormal basis whose
first vector is parallel to `ξ` identifies `V` with `ℝ × ℝ × ℝ`, measure-preservingly, so that
`⟪x, ξ⟫ = ‖ξ‖ s` for the first coordinate `s`. By Fubini the transform is the one-dimensional
transform of the planar integral `e^{-M|s|} / (2M)` of the potential, computed in polar
coordinates (`integral_comp_polarCoord_symm`) and by the primitive `-e^{-M√(s² + ρ²)} / M`. The
two-sided exponential has transform `2a / (a² + b²)`
(`MeasureTheory.integral_exp_mul_I_mul_exp_neg_mul_abs`).

## Searches

Searched at the pin `d13f23b7`: Mathlib has the Fourier transform of the Gaussian on an inner
product space (`fourier_gaussian_innerProductSpace`), radial integrals and integrability
(`MeasureTheory.integral_fun_norm_addHaar`, `MeasureTheory.integrable_fun_norm_addHaar`), polar
coordinates in the plane and orthonormal basis extension
(`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`); it has no Yukawa or Coulomb kernel,
no Fourier transform of a radial function other than the Gaussian, and no planar radial integral
on `ℝ × ℝ`. The carrier `GibbsMeasure/Mathlib` has the transform of `e^{-a|x|}` on `ℝ`
(`Analysis/SpecialFunctions/ExpNegAbs.lean`, used here) and Gaussian kernels on `ι → ℝ`
(`Analysis/SpecialFunctions/Gaussian/FourierKernel.lean`); no Yukawa potential.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology Module
open scoped FourierTransform RealInnerProductSpace

/-- A primitive along a ray: for `M > 0`,
`∫₀^∞ ρ e^{-M√(s² + ρ²)} / √(s² + ρ²) dρ = e^{-M|s|} / M`. -/
theorem Real.integral_Ioi_mul_exp_neg_mul_sqrt_div_sqrt {M : ℝ} (hM : 0 < M) (s : ℝ) :
    ∫ ρ in Ioi (0 : ℝ), ρ * rexp (-(M * √(s ^ 2 + ρ ^ 2))) / √(s ^ 2 + ρ ^ 2) =
      rexp (-(M * |s|)) / M := by
  have hderiv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivAt (fun ρ ↦ -(rexp (-(M * √(s ^ 2 + ρ ^ 2))) / M))
      (ρ * rexp (-(M * √(s ^ 2 + ρ ^ 2))) / √(s ^ 2 + ρ ^ 2)) ρ := by
    intro ρ (hρ : 0 < ρ)
    have hpos : 0 < s ^ 2 + ρ ^ 2 := by positivity
    have h1 : HasDerivAt (fun ρ : ℝ ↦ s ^ 2 + ρ ^ 2) (2 * ρ) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).const_add (s ^ 2)
    have h2 := ((((h1.sqrt hpos.ne').const_mul M).neg).exp.div_const M).neg
    convert h2 using 1
    have : √(s ^ 2 + ρ ^ 2) ≠ 0 := (sqrt_pos.2 hpos).ne'
    simp only [Pi.neg_apply]
    field_simp
  have hlim : Tendsto (fun ρ : ℝ ↦ -(rexp (-(M * √(s ^ 2 + ρ ^ 2))) / M)) atTop (𝓝 0) := by
    have h : Tendsto (fun ρ : ℝ ↦ M * √(s ^ 2 + ρ ^ 2)) atTop atTop :=
      (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
        (tendsto_pow_atTop two_ne_zero))).const_mul_atTop hM
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp h).div_const M).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop) hderiv
    (fun ρ (hρ : 0 < ρ) ↦ by positivity) hlim]
  simp [sqrt_sq_eq_abs]

/-- **Radial integrals in the plane**: `∫_{ℝ²} f (p₁² + p₂²) dp = 2π ∫₀^∞ ρ f (ρ²) dρ`.
Intended home: `Mathlib/Analysis/SpecialFunctions/PolarCoord.lean`. -/
theorem integral_fun_sq_add_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ p : ℝ × ℝ, f (p.1 ^ 2 + p.2 ^ 2) = (2 * π) • ∫ ρ in Ioi (0 : ℝ), ρ • f (ρ ^ 2) := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have h (p : ℝ × ℝ) : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    rw [polarCoord_symm_apply, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  simp_rw [h]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_fun_fst (f := fun ρ : ℝ ↦ ρ • f (ρ ^ 2)), measureReal_restrict_apply_univ,
    volume_real_Ioo_of_le (by linarith [pi_pos])]
  ring_nf

/-- Every vector `ξ` of a real inner product space of dimension `n + 1` is `‖ξ‖` times the first
vector of some orthonormal basis: `⟪x, ξ⟫ = ‖ξ‖ * b.repr x 0`. -/
theorem exists_orthonormalBasis_inner_eq_norm_mul_repr_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ} (hV : finrank ℝ V = n + 1) (ξ : V) :
    ∃ b : OrthonormalBasis (Fin (n + 1)) ℝ V, ∀ x, ⟪x, ξ⟫ = ‖ξ‖ * b.repr x 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨u, hu, hξu⟩ : ∃ u : V, ‖u‖ = 1 ∧ ξ = ‖ξ‖ • u := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · obtain ⟨u, hu⟩ := exists_norm_eq V zero_le_one
      exact ⟨u, hu, by simp⟩
    · refine ⟨‖ξ‖⁻¹ • ξ, by simp [norm_smul, hξ], ?_⟩
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hξ), one_smul]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin (n + 1)) (by simp [hV]) (v := fun _ ↦ u) (s := {0}) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [mem_singleton_iff] at hi hj
      subst hi hj
      simp [hu])
  refine ⟨b, fun x ↦ ?_⟩
  rw [b.repr_apply_apply, hb 0 rfl, real_inner_comm]
  conv_lhs => rw [hξu]
  rw [real_inner_smul_left]

/-- The **Yukawa potential** `e^{-M‖x‖} / (4π‖x‖)`; its Fourier transform in dimension three
is `(M² + 4π² ‖ξ‖²)⁻¹` (`fourier_yukawa`). Its value at `0` is `0`. -/
noncomputable def yukawa {V : Type*} [Norm V] (M : ℝ) (x : V) : ℝ :=
  rexp (-(M * ‖x‖)) / (4 * π * ‖x‖)

/-- The Yukawa potential is radial. -/
theorem yukawa_norm {V : Type*} [SeminormedAddCommGroup V] (M : ℝ) (x : V) :
    yukawa M ‖x‖ = yukawa M x := by
  simp [yukawa]

/-- The integral of the Yukawa potential over a plane at distance `|s|` from the origin:
`∫_{ℝ²} yukawa M √(s² + p₁² + p₂²) dp = e^{-M|s|} / (2M)`. -/
theorem integral_yukawa_sqrt_sq_add {M : ℝ} (hM : 0 < M) (s : ℝ) :
    ∫ p : ℝ × ℝ, yukawa M √(s ^ 2 + (p.1 ^ 2 + p.2 ^ 2)) = rexp (-(M * |s|)) / (2 * M) := by
  have h := integral_fun_sq_add_sq (fun t ↦ yukawa M √(s ^ 2 + t))
  simp only [smul_eq_mul] at h
  rw [h]
  have hρ (ρ : ℝ) : ρ * yukawa M √(s ^ 2 + ρ ^ 2) =
      (4 * π)⁻¹ * (ρ * rexp (-(M * √(s ^ 2 + ρ ^ 2))) / √(s ^ 2 + ρ ^ 2)) := by
    simp only [yukawa, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    have := pi_pos
    rcases eq_or_ne (√(s ^ 2 + ρ ^ 2)) 0 with h0 | h0
    · simp [h0]
    · field_simp
  simp_rw [hρ]
  rw [integral_const_mul, Real.integral_Ioi_mul_exp_neg_mul_sqrt_div_sqrt hM]
  have := pi_pos
  field_simp
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {M : ℝ}

/-- The Yukawa potential with `M > 0` is integrable in dimension three. -/
theorem integrable_yukawa (hV : finrank ℝ V = 3) (hM : 0 < M) :
    Integrable (yukawa M) (volume : Measure V) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  refine (integrable_fun_norm_addHaar volume
    (f := fun r ↦ rexp (-(M * r)) / (4 * π * r))).2 ?_
  have h : IntegrableOn (fun r : ℝ ↦ (4 * π)⁻¹ * (r ^ (1 : ℝ) * rexp (-M * r ^ (1 : ℝ))))
      (Ioi 0) := (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hM).const_mul _
  refine h.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  simp only [hV, rpow_one, smul_eq_mul, neg_mul]
  have := pi_pos
  field_simp

/-- **The Fourier transform of the Yukawa potential**: in dimension three and for `M > 0`,
`𝓕 (yukawa M) ξ = 1 / (M² + 4π² ‖ξ‖²)`. -/
theorem fourier_yukawa (hV : finrank ℝ V = 3) (hM : 0 < M) (ξ : V) :
    𝓕 (fun x : V ↦ (yukawa M x : ℂ)) ξ = ((M ^ 2 + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_inner_eq_norm_mul_repr_zero hV ξ
  let e : V ≃ᵐ ℝ × ℝ × ℝ := b.measurableEquiv.trans
    ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)))
  have he : MeasurePreserving e volume volume :=
    ((((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))).comp
          b.measurePreserving_measurableEquiv
  have he_apply (x : V) : e x = (b.repr x 0, b.repr x 1, b.repr x 2) := rfl
  have hnorm (x : V) : ‖x‖ = √((e x).1 ^ 2 + ((e x).2.1 ^ 2 + (e x).2.2 ^ 2)) := by
    rw [he_apply, ← b.repr.norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [add_assoc]
  set G : ℝ × ℝ × ℝ → ℂ := fun p ↦
    𝐞 (-(‖ξ‖ * p.1)) • ((yukawa M √(p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)) : ℝ) : ℂ) with hGdef
  have hG (x : V) : 𝐞 (-⟪x, ξ⟫) • (yukawa M x : ℂ) = G (e x) := by
    simp only [hGdef]
    rw [← hnorm x, yukawa_norm, hb x]
    rfl
  have hGint : Integrable G := by
    rw [← he.integrable_comp_emb e.measurableEmbedding]
    have : G ∘ e = fun x ↦ 𝐞 (-⟪x, ξ⟫) • (yukawa M x : ℂ) := funext fun x ↦ (hG x).symm
    rw [this, Real.fourierIntegral_convergent_iff]
    exact (integrable_yukawa hV hM).ofReal
  have hinner (s : ℝ) : ∫ p : ℝ × ℝ, G (s, p) =
      𝐞 (-(‖ξ‖ * s)) • ((rexp (-(M * |s|)) / (2 * M) : ℝ) : ℂ) := by
    simp only [hGdef, Circle.smul_def]
    rw [integral_smul, integral_complex_ofReal, integral_yukawa_sqrt_sq_add hM]
  have hpt (s : ℝ) : 𝐞 (-(‖ξ‖ * s)) • ((rexp (-(M * |s|)) / (2 * M) : ℝ) : ℂ) =
      Complex.exp (↑(-(2 * π * ‖ξ‖)) * ↑s * Complex.I) * ↑(rexp (-(M * |s|))) *
        ((2 * M : ℝ) : ℂ)⁻¹ := by
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    push_cast
    ring_nf
  rw [Real.fourier_eq]
  simp_rw [hG]
  rw [he.integral_comp' G, show (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod G hGint]
  simp_rw [hinner, hpt]
  rw [integral_mul_const, MeasureTheory.integral_exp_mul_I_mul_exp_neg_mul_abs hM,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have := pi_pos
  field_simp
  ring

/-- The total mass of the Yukawa potential: `∫ yukawa M = M⁻²` in dimension three. -/
theorem integral_yukawa (hV : finrank ℝ V = 3) (hM : 0 < M) :
    ∫ x : V, yukawa M x = (M ^ 2)⁻¹ := by
  have h := fourier_yukawa hV hM 0
  simp only [Real.fourier_eq, inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    integral_complex_ofReal, norm_zero] at h
  exact Complex.ofReal_injective (h.trans (by norm_num))
