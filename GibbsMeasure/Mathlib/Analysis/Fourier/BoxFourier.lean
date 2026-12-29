/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fourier coefficients on a box over a shifted dual lattice

For `R > 0`, a corner `c : ι → ℝ` and a shift `θ : ι → ℝ`, the box `B = c + [0, R)^ι`
(`EuclideanSpace.boxIco`) carries the waves

  `w_n(x) = R^{-|ι|/2} 𝐞 ⟪x, ξ_n⟫ 1_B(x)`, `ξ_n = (n + θ) / R`, `n ∈ ℤ^ι`

(`EuclideanSpace.boxWave`, `EuclideanSpace.shiftedFreq`): `θ = 0` gives the periodic Fourier
series of the torus `ℝ^ι / Rℤ^ι`, `θ = ½` the antiperiodic one. They are orthonormal in `L²`
(`EuclideanSpace.orthonormal_boxWave`, from the box integral of a character
`EuclideanSpace.setIntegral_boxIco_fourierChar_intCast`), and for a finite-dimensional complex
inner product space `F` the **box Fourier coefficients**

  `c_n(f) = R^{-|ι|/2} ∫_B 𝐞(-⟪x, ξ_n⟫) f(x) dx` (`EuclideanSpace.boxCoeff`)

of `f ∈ L²(ℝ^ι; F)` satisfy **Bessel's inequality** `∑_n ‖c_n(f)‖² ≤ ‖f‖²`
(`EuclideanSpace.summable_and_tsum_norm_boxCoeff_sq_le`). So `f ↦ (c_n(f))_n` is a contraction
`L²(ℝ^ι; F) → ℓ²(ℤ^ι; F)` (`EuclideanSpace.boxFourier`, `EuclideanSpace.norm_boxFourier_le`). For
`f` vanishing off `B`, `c_n(f) = R^{-|ι|/2} 𝓕 f (ξ_n)` (`EuclideanSpace.boxCoeff_eq_fourier`).

## Searches

Mathlib has the Fourier basis of `L²` of the unit torus `UnitAddTorus ι` (`mFourierBasis`) for
scalar functions and the period `1`; it has no Fourier coefficients on a box of side `R` in `ℝ^ι`,
no shifted (antiperiodic) frequencies and no vector-valued Bessel inequality for them.
-/

@[expose] public section

open MeasureTheory Set Finset Real
open scoped FourierTransform InnerProductSpace ENNReal

noncomputable section

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- The frequencies `ξ_n = (n + θ) / R` of the shifted dual lattice. -/
def shiftedFreq (R : ℝ) (θ : ι → ℝ) (n : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ (n μ + θ μ) / R

/-- The half-open box `c + [0, R)^ι`. -/
def boxIco (c : ι → ℝ) (R : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ μ, c μ ≤ x μ ∧ x μ < c μ + R}

omit [Fintype ι] in
theorem boxIco_eq_preimage (c : ι → ℝ) (R : ℝ) :
    boxIco c R = WithLp.ofLp ⁻¹' Set.univ.pi fun μ ↦ Ico (c μ) (c μ + R) := by
  ext x
  simp [boxIco]

omit [Fintype ι] in
theorem measurableSet_boxIco [Countable ι] (c : ι → ℝ) (R : ℝ) : MeasurableSet (boxIco c R) := by
  rw [boxIco_eq_preimage]
  exact (MeasurableSet.univ_pi fun μ ↦ measurableSet_Ico).preimage (by fun_prop)

theorem volume_boxIco (c : ι → ℝ) (R : ℝ) :
    volume (boxIco c R) = ENNReal.ofReal R ^ Fintype.card ι := by
  rw [boxIco_eq_preimage, (PiLp.volume_preserving_ofLp ι).measure_preimage
    (MeasurableSet.univ_pi fun μ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico]

theorem volume_boxIco_lt_top (c : ι → ℝ) (R : ℝ) : volume (boxIco c R) < ⊤ := by
  rw [volume_boxIco c R]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

/-- A character over a period: `∫_c^{c+R} 𝐞(k t / R) dt = R δ_{k0}`. -/
theorem setIntegral_Ico_fourierChar_intCast {R : ℝ} (hR : 0 < R) (a : ℝ) (k : ℤ) :
    ∫ t in Ico a (a + R), ((Real.fourierChar (t * (k / R)) : Circle) : ℂ) =
      if k = 0 then (R : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ico.symm.trans integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hk
  · subst hk
    simp
  · have hc : (2 * π * Complex.I * (k / R) : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
      have : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
      have := pi_pos
      simp_all [Complex.I_ne_zero]
    have h : ∀ t : ℝ, ((Real.fourierChar (t * (k / R)) : Circle) : ℂ) =
        Complex.exp ((2 * π * Complex.I * (k / R) : ℂ) * t) := fun t ↦ by
      rw [Real.fourierChar_apply]
      congr 1
      push_cast
      ring
    simp_rw [h]
    rw [integral_exp_mul_complex hc]
    have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    have hper : Complex.exp ((2 * π * Complex.I * (k / R) : ℂ) * ((a + R : ℝ) : ℂ)) =
        Complex.exp ((2 * π * Complex.I * (k / R) : ℂ) * (a : ℂ)) := by
      rw [show (2 * π * Complex.I * (k / R) : ℂ) * ((a + R : ℝ) : ℂ) =
          (2 * π * Complex.I * (k / R) : ℂ) * (a : ℂ) + (k : ℂ) * (2 * π * Complex.I) by
        push_cast
        field_simp,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

/-- **The box integral of a character of the dual lattice**:
`∫_B 𝐞 ⟪x, k / R⟫ dx = R^{|ι|} δ_{k0}` for `k ∈ ℤ^ι`. -/
theorem setIntegral_boxIco_fourierChar_intCast {R : ℝ} (hR : 0 < R) (c : ι → ℝ) (k : ι → ℤ) :
    ∫ x in boxIco c R,
        ((Real.fourierChar ⟪x, (WithLp.toLp 2 fun μ ↦ (k μ : ℝ) / R)⟫_ℝ : Circle) : ℂ) =
      if k = 0 then (R : ℂ) ^ Fintype.card ι else 0 := by
  classical
  set g : (ι → ℝ) → ℂ := fun y ↦ ∏ μ, ((Real.fourierChar (y μ * (k μ / R)) : Circle) : ℂ)
  have hg : ∀ x : EuclideanSpace ℝ ι,
      ((Real.fourierChar ⟪x, (WithLp.toLp 2 fun μ ↦ (k μ : ℝ) / R)⟫_ℝ : Circle) : ℂ) =
        g (WithLp.ofLp x) := by
    intro x
    simp only [g, Real.fourierChar_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  simp_rw [hg]
  rw [boxIco_eq_preimage, (PiLp.volume_preserving_ofLp ι).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding g, volume_pi,
    Measure.restrict_pi_pi]
  simp only [g]
  rw [integral_fintype_prod_eq_prod
    (fun μ (t : ℝ) ↦ ((Real.fourierChar (t * (k μ / R)) : Circle) : ℂ))]
  simp_rw [setIntegral_Ico_fourierChar_intCast hR]
  by_cases hk : k = 0
  · subst hk
    simp
  · obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hk
    simp only [hk, ↓reduceIte]
    simp only [Pi.zero_apply] at hμ
    exact Finset.prod_eq_zero (mem_univ μ) (by simp [hμ])

/-! ### Box waves and coefficients -/

/-- The normalization `R^{-|ι|/2}`. -/
def boxScale (ι : Type*) [Fintype ι] (R : ℝ) : ℝ :=
  (√R ^ Fintype.card ι)⁻¹

theorem boxScale_sq_mul {R : ℝ} (hR : 0 < R) :
    boxScale ι R ^ 2 * R ^ Fintype.card ι = 1 := by
  rw [boxScale, inv_pow, ← pow_mul, mul_comm (Fintype.card ι) 2, pow_mul, sq_sqrt hR.le]
  exact inv_mul_cancel₀ (pow_ne_zero _ hR.ne')

theorem boxScale_nonneg (R : ℝ) : 0 ≤ boxScale ι R := by
  unfold boxScale
  positivity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The box Fourier coefficient** `c_n(f) = R^{-|ι|/2} ∫_B 𝐞(-⟪x, ξ_n⟫) f(x) dx`. -/
def boxCoeff (R : ℝ) (θ c : ι → ℝ) (f : EuclideanSpace ℝ ι → F) (n : ι → ℤ) : F :=
  (boxScale ι R : ℂ) •
    ∫ x in boxIco c R, ((Real.fourierChar (-⟪x, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) • f x

/-- The wave `w_n ⊗ v = R^{-|ι|/2} 𝐞 ⟪x, ξ_n⟫ 1_B(x) v`. -/
def boxWaveFun (R : ℝ) (θ c : ι → ℝ) (n : ι → ℤ) (v : F) : EuclideanSpace ℝ ι → F :=
  (boxIco c R).indicator fun x ↦
    ((boxScale ι R : ℂ) * ((Real.fourierChar ⟪x, shiftedFreq R θ n⟫_ℝ : Circle) : ℂ)) • v

theorem norm_boxWaveFun_le (R : ℝ) (θ c : ι → ℝ) (n : ι → ℤ) (v : F) (x : EuclideanSpace ℝ ι) :
    ‖boxWaveFun R θ c n v x‖ ≤ boxScale ι R * ‖v‖ := by
  unfold boxWaveFun
  by_cases hx : x ∈ boxIco c R
  · rw [indicator_of_mem hx, norm_smul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (boxScale_nonneg R)]
  · rw [indicator_of_notMem hx, norm_zero]
    exact mul_nonneg (boxScale_nonneg R) (norm_nonneg v)

theorem memLp_boxWaveFun (R : ℝ) (θ c : ι → ℝ) (n : ι → ℤ) (v : F) :
    MemLp (boxWaveFun R θ c n v) 2 := by
  unfold boxWaveFun
  rw [memLp_indicator_iff_restrict (measurableSet_boxIco c R).nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (boxIco c R)) :=
    isFiniteMeasure_restrict.2 (volume_boxIco_lt_top c R).ne
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (boxScale ι R * ‖v‖)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (boxScale_nonneg R)]

/-- The wave `w_n ⊗ v` in `L²`. -/
def boxWave (R : ℝ) (θ c : ι → ℝ) (n : ι → ℤ) (v : F) :
    Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
  (memLp_boxWaveFun R θ c n v).toLp _

omit [InnerProductSpace ℂ F] in
theorem integrableOn_boxIco_of_memLp {f : EuclideanSpace ℝ ι → F} (hf : MemLp f 2) (c : ι → ℝ)
    (R : ℝ) : IntegrableOn f (boxIco c R) := by
  have : IsFiniteMeasure (volume.restrict (boxIco c R)) :=
    isFiniteMeasure_restrict.2 (volume_boxIco_lt_top c R).ne
  exact (hf.restrict (boxIco c R)).integrable one_le_two

theorem integrableOn_boxIco_fourierChar_smul {f : EuclideanSpace ℝ ι → F} (hf : MemLp f 2)
    (c : ι → ℝ) (R : ℝ) (ξ : EuclideanSpace ℝ ι) :
    IntegrableOn (fun x ↦ ((Real.fourierChar (-⟪x, ξ⟫_ℝ) : Circle) : ℂ) • f x) (boxIco c R) := by
  refine (integrableOn_boxIco_of_memLp hf c R).norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((Continuous.aestronglyMeasurable (by fun_prop)).smul
      (integrableOn_boxIco_of_memLp hf c R).aestronglyMeasurable)
  · rw [norm_smul, Circle.norm_coe, one_mul]

variable [CompleteSpace F]

/-- **Pairing with a wave is a box Fourier coefficient**: `⟪w_n ⊗ v, f⟫ = ⟪v, c_n(f)⟫`. -/
theorem inner_boxWave (R : ℝ) (θ c : ι → ℝ) (n : ι → ℤ) (v : F)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ⟪boxWave R θ c n v, f⟫_ℂ = ⟪v, boxCoeff R θ c f n⟫_ℂ := by
  rw [L2.inner_def, boxCoeff, inner_smul_right,
    ← integral_inner (integrableOn_boxIco_fourierChar_smul (Lp.memLp f) c R _) v,
    ← integral_indicator (measurableSet_boxIco c R), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_boxWaveFun R θ c n v).coeFn_toLp] with x hx
  rw [boxWave, hx, boxWaveFun]
  by_cases hxB : x ∈ boxIco c R
  · rw [indicator_of_mem hxB, indicator_of_mem hxB, inner_smul_left, inner_smul_right,
      map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
      mul_assoc]
  · rw [indicator_of_notMem hxB, indicator_of_notMem hxB, inner_zero_left, mul_zero]

theorem inner_boxCoeff_eq (R : ℝ) (θ c : ι → ℝ) (n : ι → ℤ) (v : F)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ⟪v, boxCoeff R θ c f n⟫_ℂ = ⟪boxWave R θ c n v, f⟫_ℂ :=
  (inner_boxWave R θ c n v f).symm

theorem boxCoeff_add (R : ℝ) (θ c : ι → ℝ) (n : ι → ℤ)
    (f g : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    boxCoeff R θ c ⇑(f + g) n = boxCoeff R θ c f n + boxCoeff R θ c g n :=
  ext_inner_left ℂ fun v ↦ by
    rw [inner_boxCoeff_eq, inner_add_right, inner_add_right, inner_boxCoeff_eq,
      inner_boxCoeff_eq]

theorem boxCoeff_smul (R : ℝ) (θ c : ι → ℝ) (n : ι → ℤ) (a : ℂ)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    boxCoeff R θ c ⇑(a • f) n = a • boxCoeff R θ c f n :=
  ext_inner_left ℂ fun v ↦ by
    rw [inner_boxCoeff_eq, inner_smul_right, inner_smul_right, inner_boxCoeff_eq]

omit [Fintype ι] in
theorem shiftedFreq_sub (R : ℝ) (θ : ι → ℝ) (m n : ι → ℤ) :
    shiftedFreq R θ m - shiftedFreq R θ n = WithLp.toLp 2 fun μ ↦ ((m - n) μ : ℝ) / R := by
  ext μ
  simp only [shiftedFreq, PiLp.sub_apply, Pi.sub_apply, Int.cast_sub]
  ring

/-- **The coefficients of a wave**: `c_n(w_m ⊗ w) = δ_{nm} w`. -/
theorem boxCoeff_boxWave {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ) (m n : ι → ℤ) (w : F) :
    boxCoeff R θ c ⇑(boxWave R θ c m w) n = if n = m then w else 0 := by
  have hae : ∀ᵐ x ∂(volume.restrict (boxIco c R)),
      ((Real.fourierChar (-⟪x, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) • boxWave R θ c m w x =
        ((boxScale ι R : ℂ) * ((Real.fourierChar
          ⟪x, (WithLp.toLp 2 fun μ ↦ ((m - n) μ : ℝ) / R)⟫_ℝ : Circle) : ℂ)) • w := by
    filter_upwards [ae_restrict_mem (measurableSet_boxIco c R),
      ae_restrict_of_ae (memLp_boxWaveFun R θ c m w).coeFn_toLp] with x hxB hx
    rw [boxWave, hx, boxWaveFun, indicator_of_mem hxB, smul_smul, ← shiftedFreq_sub,
      inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring_nf
  rw [boxCoeff, integral_congr_ae hae, integral_smul_const,
    integral_const_mul, setIntegral_boxIco_fourierChar_intCast hR, smul_smul]
  by_cases h : n = m
  · subst h
    simp only [sub_self, ↓reduceIte]
    rw [← mul_assoc, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      boxScale_sq_mul hR, Complex.ofReal_one, one_smul]
  · have h' : m - n ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    simp [h, h']

/-- The waves `w_n ⊗ b_α`, `b` an orthonormal basis of `F`, are orthonormal in `L²`. -/
theorem orthonormal_boxWave [FiniteDimensional ℂ F] {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ) :
    Orthonormal ℂ fun p : (ι → ℤ) × Fin (Module.finrank ℂ F) ↦
      boxWave R θ c p.1 (stdOrthonormalBasis ℂ F p.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨n, α⟩ ⟨m, β⟩
  rw [inner_boxWave, boxCoeff_boxWave hR]
  by_cases h : n = m
  · subst h
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    exact orthonormal_iff_ite.1 (stdOrthonormalBasis ℂ F).orthonormal α β
  · simp [h]

/-- **Bessel's inequality for the box Fourier coefficients**: `∑_n ‖c_n(f)‖² ≤ ‖f‖²`, with
summable left side. -/
theorem summable_and_tsum_norm_boxCoeff_sq_le [FiniteDimensional ℂ F] {R : ℝ} (hR : 0 < R)
    (θ c : ι → ℝ) (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    (Summable fun n ↦ ‖boxCoeff R θ c f n‖ ^ 2) ∧
      ∑' n, ‖boxCoeff R θ c f n‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  set b := stdOrthonormalBasis ℂ F
  have hv := orthonormal_boxWave (F := F) hR θ c
  set a : (ι → ℤ) × Fin (Module.finrank ℂ F) → ℝ := fun p ↦
    ‖⟪boxWave R θ c p.1 (b p.2), f⟫_ℂ‖ ^ 2
  have ha : Summable a := hv.inner_products_summable f
  have hsum : ∀ n, ∑' α, a (n, α) = ‖boxCoeff R θ c f n‖ ^ 2 := fun n ↦ by
    rw [tsum_fintype, ← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [a, inner_boxWave]
  refine ⟨?_, ?_⟩
  · have := ha.prod
    simpa only [hsum] using this
  · have := hv.tsum_inner_products_le f
    rw [ha.tsum_prod' fun n ↦ ha.prod_factor n] at this
    simpa only [hsum] using this

/-- **The box Fourier transform** `f ↦ (c_n(f))_n`, a contraction `L²(ℝ^ι; F) → ℓ²(ℤ^ι; F)`. -/
def boxFourier [FiniteDimensional ℂ F] {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ) :
    Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ] lp (fun _ : ι → ℤ ↦ F) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ boxCoeff R θ c f n, memℓp_gen (by
        simpa using (summable_and_tsum_norm_boxCoeff_sq_le hR θ c f).1)⟩
      map_add' := fun f g ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply]
        exact boxCoeff_add R θ c n f g
      map_smul' := fun a f ↦ by
        ext n
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        exact boxCoeff_smul R θ c n a f }
    1 fun f ↦ by
      have h := (summable_and_tsum_norm_boxCoeff_sq_le hR θ c f).2
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (⟨fun n ↦ boxCoeff R θ c f n,
        memℓp_gen (by simpa using (summable_and_tsum_norm_boxCoeff_sq_le hR θ c f).1)⟩ :
          lp (fun _ : ι → ℤ ↦ F) 2)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [hn]
      exact h

theorem boxFourier_apply [FiniteDimensional ℂ F] {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) (n : ι → ℤ) :
    boxFourier hR θ c f n = boxCoeff R θ c f n :=
  rfl

open ContinuousLinearMap in
/-- `ι†` maps `δ_n ⊗ v` to the wave `w_n ⊗ v`. -/
theorem adjoint_boxFourier_single [FiniteDimensional ℂ F] {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    (n : ι → ℤ) (v : F) :
    adjoint (boxFourier hR θ c) (lp.single 2 n v) = boxWave R θ c n v := by
  classical
  refine ext_inner_left ℂ fun f ↦ ?_
  rw [adjoint_inner_right, ← inner_conj_symm, lp.inner_single_left, boxFourier_apply,
    ← inner_boxWave, inner_conj_symm]

theorem norm_boxFourier_le [FiniteDimensional ℂ F] {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ) :
    ‖boxFourier (F := F) hR θ c‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [CompleteSpace F] in
/-- **For `f` vanishing off the box, the coefficients sample the Fourier transform**:
`c_n(f) = R^{-|ι|/2} 𝓕 f (ξ_n)`. -/
theorem boxCoeff_eq_fourier {R : ℝ} (θ c : ι → ℝ) {f : EuclideanSpace ℝ ι → F}
    (hf : ∀ x ∉ boxIco c R, f x = 0) (n : ι → ℤ) :
    boxCoeff R θ c f n = (boxScale ι R : ℂ) • 𝓕 f (shiftedFreq R θ n) := by
  rw [boxCoeff, Real.fourier_eq, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [hf x hx, smul_zero]]
  simp only [Circle.smul_def]

end EuclideanSpace
