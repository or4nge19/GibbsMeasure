/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.BoxFourier
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.LpDiagonal
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Completeness of the box waves and Parseval on the torus

For `R > 0`, a corner `c` and a shift `θ`, the waves `w_n(x) = R^{-|ι|/2} 𝐞⟪x, ξ_n⟫ 1_B(x)`,
`ξ_n = (n + θ)/R`, on the box `B = c + [0, R)^ι` of `EuclideanSpace.BoxFourier` are complete:

* **on a unit cube** (`UnitAddTorus.ae_eq_zero_of_forall_setIntegral_fourierChar_mul_eq_zero`):
  a square-integrable function on `∏ (aᵢ, aᵢ + 1]` with vanishing Fourier coefficients is zero a.e.,
  through the representative map of the torus (`UnitAddTorus.measurableEquivPiIoc`, measure
  preserving) and Mathlib's Hilbert basis `UnitAddTorus.mFourierBasis`;
* **on the box** (`EuclideanSpace.ae_eq_zero_of_forall_setIntegral_boxIco_eq_zero`): by the affine
  change of variables `y ↦ c + R y` (`EuclideanSpace.boxAffine`, which carries `volume` to
  `R^{-|ι|} volume`), the twist `𝐞(-⟪θ, y⟫)` and `c + (0, R]^ι =ᵐ c + [0, R)^ι`;
* **for `F`-valued functions** (`EuclideanSpace.ae_eq_zero_of_boxCoeff_eq_zero`), componentwise.

Hence, with the box Fourier transform `ι f = (c_n(f))_n` (`EuclideanSpace.boxFourier`):
`ι ι† = 1` (`EuclideanSpace.boxFourier_comp_adjoint`), `ι†` is an isometry onto the functions
vanishing off the box (`EuclideanSpace.mem_boxL2_iff`), `ι† ι f = f` and **Parseval's identity**
`‖ι f‖ = ‖f‖` for those `f` (`EuclideanSpace.adjoint_boxFourier_boxFourier_of_ae_eq_zero`,
`EuclideanSpace.norm_boxFourier_of_ae_eq_zero`). So `L²` of the box, the `θ`-twisted `L²` of the
torus `ℝ^ι / Rℤ^ι` by restriction to its fundamental box (`θ = ½`: antiperiodic), is unitarily
`ℓ²(ℤ^ι; F)` (`EuclideanSpace.boxFourierEquiv`), with the waves `w_n ⊗ b_k` as Hilbert basis
(`EuclideanSpace.boxWaveBasis`).

## Searches

Mathlib `d13f23b7` has the scalar Fourier basis of the unit torus (`UnitAddTorus.mFourierBasis`)
and the measure-preserving representative `UnitAddTorus.measurePreserving_equivPiIoc`, but no
Fourier basis of a box of side `R` in `EuclideanSpace`, no twisted frequencies and no vector-valued
version.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped FourierTransform InnerProductSpace InnerProduct ENNReal ComplexConjugate

noncomputable section

namespace UnitAddTorus

attribute [local instance] instMeasureSpaceUnitAddCircle

variable {ι : Type*} [Fintype ι]

/-- The representative `x ∈ ∏ (aᵢ, aᵢ + 1]` of a point of the torus is measure preserving onto the
restriction of `volume` to the cube. -/
theorem measurePreserving_measurableEquivPiIoc_val (a : ι → ℝ) :
    MeasurePreserving (fun t : UnitAddTorus ι ↦ (measurableEquivPiIoc a t : ι → ℝ)) volume
      (volume.restrict {x : ι → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)}) :=
  (measurePreserving_subtype_coe (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc)).comp
    (measurePreserving_equivPiIoc a)

omit [Fintype ι] in
theorem measurableEmbedding_measurableEquivPiIoc_val [Countable ι] (a : ι → ℝ) :
    MeasurableEmbedding (fun t : UnitAddTorus ι ↦ (measurableEquivPiIoc a t : ι → ℝ)) :=
  (MeasurableEmbedding.subtype_coe (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc)).comp
    (measurableEquivPiIoc a).measurableEmbedding

theorem mFourier_neg_coe_apply (n : ι → ℤ) (x : ι → ℝ) :
    mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) =
      ((Real.fourierChar (-∑ i, (n i : ℝ) * x i) : Circle) : ℂ) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply,
    Real.fourierChar_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Completeness of the exponentials on a unit cube**: a square-integrable function on
`∏ (aᵢ, aᵢ + 1]` all of whose Fourier coefficients vanish is zero almost everywhere. -/
theorem ae_eq_zero_of_forall_setIntegral_fourierChar_mul_eq_zero (a : ι → ℝ) {k : (ι → ℝ) → ℂ}
    (hk : MemLp k 2 (volume.restrict {x : ι → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)}))
    (h : ∀ n : ι → ℤ, ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)},
      ((Real.fourierChar (-∑ i, (n i : ℝ) * x i) : Circle) : ℂ) * k x = 0) :
    k =ᵐ[volume.restrict {x : ι → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)}] 0 := by
  set e := measurableEquivPiIoc a
  have hMP := measurePreserving_measurableEquivPiIoc_val (ι := ι) a
  have hME := measurableEmbedding_measurableEquivPiIoc_val (ι := ι) a
  set K : UnitAddTorus ι → ℂ := fun t ↦ k (e t)
  have hK : MemLp K 2 volume := hk.comp_measurePreserving hMP
  have hc : ∀ n, mFourierCoeff K n = 0 := fun n ↦ by
    set g : (ι → ℝ) → ℂ := fun x ↦ ((Real.fourierChar (-∑ i, (n i : ℝ) * x i) : Circle) : ℂ) * k x
    have e1 : ∀ t, mFourier (-n) t • K t = g (e t : ι → ℝ) := fun t ↦ by
      simp only [g, K]
      rw [smul_eq_mul, ← mFourier_neg_coe_apply]
      congr 2
      conv_lhs => rw [← e.symm_apply_apply t]
      rfl
    calc mFourierCoeff K n = ∫ t, g (e t : ι → ℝ) := integral_congr_ae (ae_of_all _ e1)
      _ = _ := hMP.integral_comp hME g
      _ = 0 := h n
  have h0 : mFourierBasis.repr (hK.toLp K) = 0 := by
    ext n
    rw [mFourierBasis_repr, lp.coeFn_zero, Pi.zero_apply, ← hc n]
    simp only [mFourierCoeff]
    exact integral_congr_ae (hK.coeFn_toLp.mono fun t ht ↦ by simp only [ht])
  have hKae : K =ᵐ[volume] 0 := by
    have h1 : hK.toLp K = 0 := (LinearIsometryEquiv.map_eq_zero_iff _).1 h0
    exact hK.coeFn_toLp.symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 h1)
  have h2 := (hME.ae_map_iff (p := fun y ↦ k y = (0 : (ι → ℝ) → ℂ) y)).2 hKae
  rwa [hMP.map_eq] at h2

end UnitAddTorus

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- The affine map `y ↦ c + R y` from `ℝ^ι` onto `EuclideanSpace ℝ ι`. -/
def boxAffine (c : ι → ℝ) {R : ℝ} (hR : R ≠ 0) : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
  ((MeasurableEquiv.smul₀ R hR).trans (MeasurableEquiv.addLeft c)).trans
    (MeasurableEquiv.toLp 2 (ι → ℝ))

omit [Fintype ι] in
theorem boxAffine_apply (c : ι → ℝ) {R : ℝ} (hR : R ≠ 0) (y : ι → ℝ) :
    boxAffine c hR y = WithLp.toLp 2 (c + R • y) :=
  rfl

/-- `y ↦ c + R y` carries `volume` to `R^{-|ι|} volume`. -/
theorem measurePreserving_boxAffine (c : ι → ℝ) {R : ℝ} (hR : 0 < R) :
    MeasurePreserving (boxAffine c hR.ne') volume
      (ENNReal.ofReal (R ^ Fintype.card ι)⁻¹ • volume) := by
  have h1 : MeasurePreserving (fun y : ι → ℝ ↦ R • y) volume
      (ENNReal.ofReal (R ^ Fintype.card ι)⁻¹ • volume) := by
    refine ⟨measurable_const_smul R, ?_⟩
    rw [Measure.map_addHaar_smul volume hR.ne', Module.finrank_fintype_fun_eq_card,
      abs_of_pos (inv_pos.2 (pow_pos hR _))]
  have h2 : MeasurePreserving (fun y : ι → ℝ ↦ c + y)
      (ENNReal.ofReal (R ^ Fintype.card ι)⁻¹ • volume)
      (ENNReal.ofReal (R ^ Fintype.card ι)⁻¹ • volume) := by
    refine ⟨measurable_const_add c, ?_⟩
    rw [Measure.map_smul, map_add_left_eq_self]
    exact (measurable_const_add c).aemeasurable
  have h3 : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (ENNReal.ofReal (R ^ Fintype.card ι)⁻¹ • volume)
      (ENNReal.ofReal (R ^ Fintype.card ι)⁻¹ • volume) := by
    refine ⟨(PiLp.volume_preserving_toLp ι).measurable, ?_⟩
    rw [Measure.map_smul, (PiLp.volume_preserving_toLp ι).map_eq]
    exact (PiLp.volume_preserving_toLp ι).measurable.aemeasurable
  exact h3.comp (h2.comp h1)

/-- The half-open box `c + (0, R]^ι`, almost everywhere equal to `boxIco c R`. -/
def boxIoc (c : ι → ℝ) (R : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ μ, c μ < x μ ∧ x μ ≤ c μ + R}

theorem boxIoc_ae_eq_boxIco (c : ι → ℝ) (R : ℝ) : boxIoc c R =ᵐ[volume] boxIco c R := by
  have h1 : (Set.univ.pi fun μ ↦ Ioc (c μ) (c μ + R)) =ᵐ[volume]
      (Set.univ.pi fun μ ↦ Ico (c μ) (c μ + R)) :=
    Measure.univ_pi_Ioc_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm
  have h2 := (PiLp.volume_preserving_ofLp ι).quasiMeasurePreserving.preimage_ae_eq h1
  rw [← boxIco_eq_preimage] at h2
  convert h2 using 1
  ext x
  simp [boxIoc]

omit [Fintype ι] in
theorem preimage_boxAffine_boxIoc (c : ι → ℝ) {R : ℝ} (hR : 0 < R) :
    boxAffine c hR.ne' ⁻¹' boxIoc c R = {y : ι → ℝ | ∀ i, y i ∈ Ioc ((0 : ι → ℝ) i)
      ((0 : ι → ℝ) i + 1)} := by
  ext y
  simp only [mem_preimage, boxIoc, boxAffine_apply, mem_ofPred_eq, Pi.zero_apply, zero_add,
    mem_Ioc]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨pos_of_mul_pos_right (by linarith) hR.le, le_of_mul_le_mul_left (by linarith) hR⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

omit [Fintype ι] in
theorem measurableSet_boxIoc [Countable ι] (c : ι → ℝ) (R : ℝ) : MeasurableSet (boxIoc c R) := by
  have : boxIoc c R = WithLp.ofLp ⁻¹' Set.univ.pi fun μ ↦ Ioc (c μ) (c μ + R) := by
    ext x
    simp [boxIoc]
  rw [this]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage (by fun_prop)

theorem inner_shiftedFreq_identity {R : ℝ} (hR : R ≠ 0) (θ c : ι → ℝ) (n : ι → ℤ)
    (y : ι → ℝ) :
    -∑ i, (n i : ℝ) * y i + -∑ i, θ i * y i =
      ⟪(WithLp.toLp 2 c : EuclideanSpace ℝ ι), shiftedFreq R θ n⟫_ℝ +
        -⟪boxAffine c hR y, shiftedFreq R θ n⟫_ℝ := by
  simp only [boxAffine_apply, shiftedFreq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp
  ring

/-- **Completeness of the box exponentials**: a function square integrable on the box
`c + [0, R)^ι` all of whose coefficients `∫_B 𝐞(-⟪x, ξ_n⟫) g x dx`, `ξ_n = (n + θ)/R`, vanish
is zero almost everywhere on the box. -/
theorem ae_eq_zero_of_forall_setIntegral_boxIco_eq_zero {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    {g : EuclideanSpace ℝ ι → ℂ} (hg : MemLp g 2 (volume.restrict (boxIco c R)))
    (h : ∀ n : ι → ℤ, ∫ x in boxIco c R,
      ((Real.fourierChar (-⟪x, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) * g x = 0) :
    g =ᵐ[volume.restrict (boxIco c R)] 0 := by
  set ψ := boxAffine c hR.ne'
  set C : ℝ≥0∞ := ENNReal.ofReal (R ^ Fintype.card ι)⁻¹
  set S := {y : ι → ℝ | ∀ i, y i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)}
  have hC0 : C ≠ 0 := by
    simp only [C, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hbox : volume.restrict (boxIoc c R) = volume.restrict (boxIco c R) :=
    Measure.restrict_congr_set (boxIoc_ae_eq_boxIco c R)
  have hMP : MeasurePreserving ψ (volume.restrict S) (C • volume.restrict (boxIoc c R)) := by
    have := (measurePreserving_boxAffine c hR).restrict_preimage (measurableSet_boxIoc c R)
    rwa [preimage_boxAffine_boxIoc c hR, Measure.restrict_smul] at this
  have hME : MeasurableEmbedding ψ := ψ.measurableEmbedding
  set k : (ι → ℝ) → ℂ := fun y ↦ ((Real.fourierChar (-∑ i, θ i * y i) : Circle) : ℂ) * g (ψ y)
  have hgψ : MemLp (g ∘ ψ) 2 (volume.restrict S) := by
    refine MemLp.comp_measurePreserving ?_ hMP
    rw [hbox]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hk : MemLp k 2 (volume.restrict S) := by
    refine hgψ.of_le ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      hgψ.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    simp only [k, Function.comp_apply, norm_mul, Circle.norm_coe, one_mul, le_rfl]
  have hk0 := UnitAddTorus.ae_eq_zero_of_forall_setIntegral_fourierChar_mul_eq_zero 0 hk
    (fun n ↦ ?_)
  · have h1 : ∀ᵐ y ∂(volume.restrict S), g (ψ y) = (0 : EuclideanSpace ℝ ι → ℂ) (ψ y) :=
      hk0.mono fun y hy ↦ by
        simp only [k, Pi.zero_apply, mul_eq_zero, Circle.coe_ne_zero, false_or] at hy
        simpa using hy
    have h2 := (hME.ae_map_iff (p := fun x ↦ g x = (0 : EuclideanSpace ℝ ι → ℂ) x)).2 h1
    rw [hMP.map_eq, Measure.ae_ennreal_smul_measure_iff hC0, hbox] at h2
    exact h2
  · have e : ∀ y, ((Real.fourierChar (-∑ i, (n i : ℝ) * y i) : Circle) : ℂ) * k y =
        ((Real.fourierChar ⟪(WithLp.toLp 2 c : EuclideanSpace ℝ ι), shiftedFreq R θ n⟫_ℝ :
          Circle) : ℂ) * ((fun x ↦ ((Real.fourierChar (-⟪x, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) *
            g x) (ψ y)) := fun y ↦ by
      simp only [k]
      rw [← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul, inner_shiftedFreq_identity hR.ne']
    have hI := hMP.integral_comp hME
      (fun x ↦ ((Real.fourierChar (-⟪x, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) * g x)
    simp_rw [e]
    rw [integral_const_mul, hI, integral_smul_measure, hbox, h n, smul_zero, mul_zero]

/-! ### Vector-valued functions: Parseval and the unitary onto `ℓ²` -/

section VectorValued

open ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F]

/-- **Completeness of the box waves**: a function of `L²(ℝ^ι; F)` all of whose box Fourier
coefficients vanish is zero almost everywhere on the box. -/
theorem ae_eq_zero_of_boxCoeff_eq_zero {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) (h : ∀ n, boxCoeff R θ c f n = 0) :
    f =ᵐ[volume.restrict (boxIco c R)] 0 := by
  set b := stdOrthonormalBasis ℂ F
  have hs : (boxScale ι R : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, boxScale, ne_eq, inv_eq_zero]
    exact pow_ne_zero _ (Real.sqrt_pos.2 hR).ne'
  have hj : ∀ j, (fun x ↦ ⟪b j, f x⟫_ℂ) =ᵐ[volume.restrict (boxIco c R)] 0 := fun j ↦ by
    refine ae_eq_zero_of_forall_setIntegral_boxIco_eq_zero hR θ c
      (((Lp.memLp f).const_inner (b j)).restrict _) fun n ↦ ?_
    have hint := integrableOn_boxIco_fourierChar_smul (Lp.memLp f) c R (shiftedFreq R θ n)
    have hn := h n
    rw [boxCoeff, smul_eq_zero] at hn
    rcases hn with hn | hn
    · exact absurd hn hs
    calc ∫ x in boxIco c R, ((Real.fourierChar (-⟪x, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) *
          ⟪b j, f x⟫_ℂ
        = ⟪b j, ∫ x in boxIco c R,
            ((Real.fourierChar (-⟪x, shiftedFreq R θ n⟫_ℝ) : Circle) : ℂ) • f x⟫_ℂ := by
          rw [← integral_inner hint]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp only [inner_smul_right]
      _ = 0 := by rw [hn, inner_zero_right]
  filter_upwards [ae_all_iff.2 hj] with x hx
  rw [← b.sum_repr' (f x)]
  simp only [hx, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

/-- `ι ι† = 1`: the waves are orthonormal. -/
theorem boxFourier_comp_adjoint {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ) :
    boxFourier (F := F) hR θ c ∘L (boxFourier (F := F) hR θ c)† = ContinuousLinearMap.id ℂ _ := by
  classical
  set b := lp.singleHilbertBasis (I := ι → ℤ) (stdOrthonormalBasis ℂ F)
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) ?_
  rintro _ ⟨⟨n, j⟩, rfl⟩
  rw [lp.singleHilbertBasis_apply, comp_apply, adjoint_boxFourier_single, id_apply]
  ext m
  rw [boxFourier_apply, boxCoeff_boxWave hR, lp.single_apply, Pi.single_apply]

/-- `ι†` is an isometry. -/
theorem norm_adjoint_boxFourier_apply {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    (x : lp (fun _ : ι → ℤ ↦ F) 2) : ‖((boxFourier (F := F) hR θ c)†) x‖ = ‖x‖ := by
  have h := (norm_map_iff_adjoint_comp_self ((boxFourier (F := F) hR θ c)†)).2
  rw [adjoint_adjoint] at h
  exact h (boxFourier_comp_adjoint hR θ c) x

/-- The range of `ι†` vanishes off the box. -/
theorem adjoint_boxFourier_ae_eq_zero {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    (x : lp (fun _ : ι → ℤ ↦ F) 2) :
    ((boxFourier (F := F) hR θ c)†) x =ᵐ[volume.restrict (boxIco c R)ᶜ] 0 := by
  set f := ((boxFourier (F := F) hR θ c)†) x
  have hm : MeasurableSet (boxIco c R)ᶜ := (measurableSet_boxIco c R).compl
  set h := ((Lp.memLp f).indicator hm.nullMeasurableSet).toLp _
  have hh : h =ᵐ[volume] (boxIco c R)ᶜ.indicator f :=
    ((Lp.memLp f).indicator hm.nullMeasurableSet).coeFn_toLp
  have hι : boxFourier hR θ c h = 0 := by
    ext n
    rw [boxFourier_apply, lp.coeFn_zero, Pi.zero_apply, boxCoeff,
      integral_congr_ae (g := fun _ ↦ (0 : F)) ?_, integral_zero, smul_zero]
    filter_upwards [ae_restrict_mem (measurableSet_boxIco c R), ae_restrict_of_ae hh] with y hy h2
    rw [h2, indicator_of_notMem (Set.notMem_compl_iff.2 hy), smul_zero]
  have h0 : ⟪h, f⟫_ℂ = 0 := by
    rw [adjoint_inner_right, hι, inner_zero_left]
  rw [L2.inner_def] at h0
  have hi : Integrable (fun y ↦ ‖f y‖ ^ 2) := by
    have := (Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa using this
  have h1 : ((∫ y, (boxIco c R)ᶜ.indicator (fun y ↦ ‖f y‖ ^ 2) y : ℝ) : ℂ) = 0 := by
    rw [← integral_complex_ofReal, ← h0]
    refine integral_congr_ae ?_
    filter_upwards [hh] with y hy
    rw [hy]
    by_cases hy' : y ∈ (boxIco c R)ᶜ
    · rw [indicator_of_mem hy', indicator_of_mem hy', inner_self_eq_norm_sq_to_K]
      norm_cast
    · rw [indicator_of_notMem hy', indicator_of_notMem hy', inner_zero_left]
      norm_cast
  have h3 := (integral_eq_zero_iff_of_nonneg (fun y ↦ indicator_nonneg (fun y _ ↦ by positivity) y)
    (hi.indicator hm)).1 (Complex.ofReal_eq_zero.1 h1)
  refine (ae_restrict_iff' hm).2 ?_
  filter_upwards [h3] with y hy hyc
  rw [Pi.zero_apply, indicator_of_mem hyc] at hy
  simpa using hy

/-- **Inversion of the box Fourier series**: for `f ∈ L²` vanishing off the box, `ι† ι f = f`. -/
theorem adjoint_boxFourier_boxFourier_of_ae_eq_zero {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    {f : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))}
    (hf : f =ᵐ[volume.restrict (boxIco c R)ᶜ] 0) :
    ((boxFourier (F := F) hR θ c)†) (boxFourier hR θ c f) = f := by
  set g := f - ((boxFourier (F := F) hR θ c)†) (boxFourier hR θ c f)
  have hι : boxFourier hR θ c g = 0 := by
    have h := congrArg (fun T ↦ T (boxFourier hR θ c f)) (boxFourier_comp_adjoint (F := F) hR θ c)
    simp only [comp_apply, id_apply] at h
    rw [map_sub, h, sub_self]
  have hin : g =ᵐ[volume.restrict (boxIco c R)] 0 :=
    ae_eq_zero_of_boxCoeff_eq_zero hR θ c g fun n ↦ by
      rw [← boxFourier_apply hR θ c g n, hι, lp.coeFn_zero, Pi.zero_apply]
  have hout : g =ᵐ[volume.restrict (boxIco c R)ᶜ] 0 := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f (((boxFourier (F := F) hR θ c)†)
      (boxFourier hR θ c f))), hf, adjoint_boxFourier_ae_eq_zero hR θ c (boxFourier hR θ c f)]
      with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    simp
  have hall : g =ᵐ[volume] 0 := by
    have := (ae_restrict_union_iff (μ := volume) (boxIco c R) (boxIco c R)ᶜ
      (p := fun y ↦ g y = (0 : EuclideanSpace ℝ ι → F) y)).2 ⟨hin, hout⟩
    rwa [union_compl_self, Measure.restrict_univ] at this
  have hg : g = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 hall
  exact (sub_eq_zero.1 hg).symm

/-- **Parseval's identity for the box Fourier series**: `∑_n ‖c_n(f)‖² = ‖f‖²` for `f ∈ L²`
vanishing off the box. -/
theorem norm_boxFourier_of_ae_eq_zero {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    {f : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))}
    (hf : f =ᵐ[volume.restrict (boxIco c R)ᶜ] 0) : ‖boxFourier hR θ c f‖ = ‖f‖ := by
  conv_rhs => rw [← adjoint_boxFourier_boxFourier_of_ae_eq_zero hR θ c hf]
  exact (norm_adjoint_boxFourier_apply hR θ c _).symm

/-- `ι†` as a linear isometry `ℓ²(ℤ^ι; F) → L²(ℝ^ι; F)`. -/
def adjointBoxFourierIsometry {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ) :
    lp (fun _ : ι → ℤ ↦ F) 2 →ₗᵢ[ℂ] Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)) where
  toLinearMap := ((boxFourier (F := F) hR θ c)†).toLinearMap
  norm_map' := norm_adjoint_boxFourier_apply hR θ c

/-- **`L²` of the box**, the range of `ι†`. -/
abbrev boxL2 {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ) :
    Submodule ℂ (Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :=
  LinearMap.range (adjointBoxFourierIsometry (F := F) hR θ c).toLinearMap

/-- **`L²` of the box consists of the functions of `L²(ℝ^ι; F)` vanishing off the box**. -/
theorem mem_boxL2_iff {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    f ∈ boxL2 hR θ c ↔ f =ᵐ[volume.restrict (boxIco c R)ᶜ] 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact adjoint_boxFourier_ae_eq_zero hR θ c x
  · intro hf
    exact ⟨_, adjoint_boxFourier_boxFourier_of_ae_eq_zero hR θ c hf⟩

/-- **The box Fourier series is unitary**: `L²` of the box (≅ `L²` of the torus `ℝ^ι / Rℤ^ι` of
`θ`-twisted functions, by restriction to the fundamental box) is isometric to `ℓ²(ℤ^ι; F)` through
`f ↦ (c_n(f))_n` (`EuclideanSpace.boxFourierEquiv_apply`). -/
def boxFourierEquiv {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ) :
    boxL2 (F := F) hR θ c ≃ₗᵢ[ℂ] lp (fun _ : ι → ℤ ↦ F) 2 :=
  (adjointBoxFourierIsometry hR θ c).equivRange.symm

theorem boxFourierEquiv_symm_apply {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    (x : lp (fun _ : ι → ℤ ↦ F) 2) :
    ((boxFourierEquiv hR θ c).symm x : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) =
      ((boxFourier (F := F) hR θ c)†) x :=
  rfl

theorem boxFourierEquiv_apply {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ) (f : boxL2 (F := F) hR θ c) :
    boxFourierEquiv hR θ c f = boxFourier hR θ c f := by
  obtain ⟨x, hx⟩ := (boxFourierEquiv hR θ c).symm.surjective f
  subst hx
  rw [LinearIsometryEquiv.apply_symm_apply, boxFourierEquiv_symm_apply]
  have h := congrArg (fun T ↦ T x) (boxFourier_comp_adjoint (F := F) hR θ c)
  simp only [comp_apply, id_apply] at h
  exact h.symm

/-- **The waves `w_n ⊗ b_k` are a Hilbert basis of `L²` of the box** (for `θ = ½`, the
antiperiodic plane waves of the torus). -/
def boxWaveBasis {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ) :
    HilbertBasis ((ι → ℤ) × Fin (Module.finrank ℂ F)) ℂ (boxL2 (F := F) hR θ c) := by
  classical
  exact HilbertBasis.ofRepr ((boxFourierEquiv hR θ c).trans
    (lp.singleHilbertBasis (I := ι → ℤ) (stdOrthonormalBasis ℂ F)).repr)

theorem coe_boxWaveBasis_apply {R : ℝ} (hR : 0 < R) (θ c : ι → ℝ)
    (p : (ι → ℤ) × Fin (Module.finrank ℂ F)) :
    (boxWaveBasis hR θ c p : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) =
      boxWave R θ c p.1 (stdOrthonormalBasis ℂ F p.2) := by
  classical
  rw [← HilbertBasis.repr_symm_single, boxWaveBasis]
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    HilbertBasis.repr_symm_single, boxFourierEquiv_symm_apply, lp.singleHilbertBasis_apply,
    adjoint_boxFourier_single]

end VectorValued

end EuclideanSpace
