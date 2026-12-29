/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusImage

/-!
# The localized torus resolvent differs from the infinite one by a Hilbert–Schmidt operator

Let `χ` be a smooth compactly supported cutoff, `0 ≤ χ ≤ 1`, supported in a set `K` of
sup-diameter at most `L`, and let the antiperiodic box `c + [0, R)³` contain `K`, `R ≥ 1`,
`R ≥ L + ½`. With `χ̂` the multiplication by `χ` on `L²(ℝ³; F)`
(`MeasureTheory.Lp.cutoffField`), the torus compression `T̃ = ι† S^R ι`
(`MeasureTheory.Lp.diracTorusCompression`) and the Dirac resolvent `S_M`:

  `χ̂ (T̃ - S_M) χ̂` is the integral operator of the kernel `κ(x, y) = χ(x) χ(y) W_R(x - y)`

(`MeasureTheory.Lp.cutoff_diracTorusCompression_sub_eq_kernelOperator`), `W_R` the antiperiodic
image kernel (`MeasureTheory.Lp.diracImageKernel`). It is Hilbert–Schmidt with
`‖χ̂ (T̃ - S_M) χ̂‖₂² ≤ dim F · (vol K)² (C_M e^{-M(R - L)})²`
(`MeasureTheory.Lp.eSchattenNorm_two_sq_cutoff_diracTorusCompression_sub_le`).

The identity is checked between Schwartz functions (`MeasureTheory.Lp.ext_inner_toLp`): there
`⟪φ, χ̂ T̃ χ̂ ψ⟫` is the momentum Riemann sum of `χφ, χψ`
(`EuclideanSpace.boxCoeff_eq_fourier`), and `MeasureTheory.Lp.tsum_diracPairing_shiftedFreq_eq`
applies.
-/

@[expose] public section

open MeasureTheory Real Module Filter Set
open scoped FourierTransform InnerProductSpace ComplexInnerProductSpace SchwartzMap
  Topology BoundedContinuousFunction ContDiff

noncomputable section

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin 3 → F →L[ℂ] F}

local notation "V3" => EuclideanSpace ℝ (Fin 3)

omit [CompleteSpace F] in
/-- **Two operators on `L²` with equal Schwartz matrix elements are equal.** -/
theorem ext_inner_toLp {A B : Lp F 2 (volume : Measure V3) →L[ℂ] Lp F 2 (volume : Measure V3)}
    (h : ∀ φ ψ : 𝓢(V3, F), ⟪φ.toLp 2, A (ψ.toLp 2)⟫ = ⟪φ.toLp 2, B (ψ.toLp 2)⟫) : A = B := by
  refine ext_toLp fun ψ ↦ ext_inner_left ℂ fun f ↦ ?_
  have hd := SchwartzMap.denseRange_toLpCLM (E := V3) (F := F) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  have hc1 : Continuous fun f : Lp F 2 (volume : Measure V3) ↦ ⟪f, A (ψ.toLp 2)⟫ :=
    continuous_id.inner continuous_const
  have hc2 : Continuous fun f : Lp F 2 (volume : Measure V3) ↦ ⟪f, B (ψ.toLp 2)⟫ :=
    continuous_id.inner continuous_const
  exact congrFun (hd.equalizer hc1 hc2 (funext fun φ ↦ by simpa using h φ ψ)) f

/-! ### The cutoff -/

/-- The multiplication field `x ↦ χ(x) • 1` of a real cutoff with `0 ≤ χ ≤ 1`. -/
def cutoffField (χ : V3 → ℝ) (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1) :
    V3 →ᵇ (F →L[ℂ] F) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ((χ x : ℝ) : ℂ) • (1 : F →L[ℂ] F))
    (by fun_prop) 1 fun x ↦ by
      refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hχ1 x) norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem coeFn_mulL_cutoffField {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (f : Lp F 2 (volume : Measure V3)) :
    (mulL 2 volume (cutoffField χ hχc hχ1) f : V3 → F) =ᵐ[volume]
      fun x ↦ ((χ x : ℝ) : ℂ) • f x := by
  filter_upwards [coeFn_mulL (cutoffField χ hχc hχ1) f] with x hx
  rw [hx]
  simp [cutoffField]

/-- The cutoff is self-adjoint: `⟪f, χ̂ g⟫ = ⟪χ̂ f, g⟫`. -/
theorem inner_mulL_cutoffField {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (f g : Lp F 2 (volume : Measure V3)) :
    ⟪f, mulL 2 volume (cutoffField χ hχc hχ1) g⟫ =
      ⟪mulL 2 volume (cutoffField χ hχc hχ1) f, g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL_cutoffField hχc hχ1 f, coeFn_mulL_cutoffField hχc hχ1 g]
    with x h₁ h₂
  rw [h₁, h₂, inner_smul_right, inner_smul_left, Complex.conj_ofReal]

/-- The Schwartz function `χ φ` of a smooth compactly supported cutoff. -/
def cutoffSchwartz (χ : V3 → ℝ) (φ : 𝓢(V3, F)) : 𝓢(V3, F) :=
  SchwartzMap.smulLeftCLM F (fun x ↦ ((χ x : ℝ) : ℂ)) φ

theorem hasTemperateGrowth_cutoff {χ : V3 → ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hχk : HasCompactSupport χ) : Function.HasTemperateGrowth fun x ↦ ((χ x : ℝ) : ℂ) :=
  (hχk.comp_left Complex.ofReal_zero).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp hχs)

omit [CompleteSpace F] in
theorem cutoffSchwartz_apply {χ : V3 → ℝ} (hχs : ContDiff ℝ ∞ χ) (hχk : HasCompactSupport χ)
    (φ : 𝓢(V3, F)) (x : V3) : cutoffSchwartz χ φ x = ((χ x : ℝ) : ℂ) • φ x :=
  SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutoff hχs hχk) φ x

theorem mulL_cutoffField_toLp {χ : V3 → ℝ} (hχs : ContDiff ℝ ∞ χ) (hχk : HasCompactSupport χ)
    (hχ1 : ∀ x, |χ x| ≤ 1) (φ : 𝓢(V3, F)) :
    mulL 2 volume (cutoffField χ hχs.continuous hχ1) (φ.toLp 2) =
      (cutoffSchwartz χ φ).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL_cutoffField hχs.continuous hχ1 (φ.toLp 2), φ.coeFn_toLp 2,
    (cutoffSchwartz χ φ).coeFn_toLp 2] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, cutoffSchwartz_apply hχs hχk]

/-! ### Box coefficients of Lp classes -/

omit [CompleteSpace F] in
theorem boxCoeff_congr_ae {R : ℝ} (θ c : Fin 3 → ℝ) {f g : V3 → F} (hfg : f =ᵐ[volume] g)
    (n : Fin 3 → ℤ) : boxCoeff R θ c f n = boxCoeff R θ c g n := by
  rw [boxCoeff, boxCoeff, integral_congr_ae (ae_restrict_of_ae (hfg.mono fun x hx ↦ by
    rw [hx]))]

omit [CompleteSpace F] in
theorem coeFn_toLp_cutoffSchwartz (χ : V3 → ℝ) (f : 𝓢(V3, F)) :
    (((cutoffSchwartz χ f).toLp 2 : Lp F 2 (volume : Measure V3)) : V3 → F) =ᵐ[volume]
      cutoffSchwartz χ f :=
  (cutoffSchwartz χ f).coeFn_toLp 2

/-! ### The kernel identity -/

variable [FiniteDimensional ℂ F]

/-- The cutoff image kernel `κ(x, y) = χ(x) χ(y) W_R(x - y)`. -/
def cutoffImageKernel (γ : Fin 3 → F →L[ℂ] F) (M R : ℝ) (χ : V3 → ℝ) (p : V3 × V3) :
    F →L[ℂ] F :=
  ((χ p.1 * χ p.2 : ℝ) : ℂ) • diracImageKernel γ M R (p.1 - p.2)

/-- **The localized torus resolvent between Schwartz functions**:
`⟪φ, χ̂ (T̃ - S_M) χ̂ ψ⟫ = ∫ x, ⟪φ x, ∫ y, κ(x, y) ψ y⟫`. -/
theorem inner_toLp_cutoff_diracTorusCompression_sub (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {R : ℝ} (hR1 : 1 ≤ R) (c : Fin 3 → ℝ) {χ : V3 → ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hχk : HasCompactSupport χ) (hχ1 : ∀ x, |χ x| ≤ 1) {K : Set V3}
    (hχK : ∀ x, χ x ≠ 0 → x ∈ K) (hKbox : K ⊆ boxIco c R) {L : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L) (hRL : L + 1 / 2 ≤ R) (φ ψ : 𝓢(V3, F)) :
    ⟪φ.toLp 2, (mulL 2 volume (cutoffField χ hχs.continuous hχ1) ∘L
        (diracTorusCompression hγ hM (by linarith : (0 : ℝ) < R) c - diracResolvent hγ hM) ∘L
        mulL 2 volume (cutoffField χ hχs.continuous hχ1)) (ψ.toLp 2)⟫ =
      ∫ x, ⟪φ x, ∫ y, cutoffImageKernel γ M R χ (x, y) (ψ y)⟫ := by
  have hR : (0 : ℝ) < R := by linarith
  rw [comp_apply, comp_apply, inner_mulL_cutoffField, mulL_cutoffField_toLp hχs hχk,
    mulL_cutoffField_toLp hχs hχk, sub_apply, inner_sub_right]
  have hsupp : ∀ (f : 𝓢(V3, F)) x, cutoffSchwartz χ f x ≠ 0 → x ∈ K := fun f x hx ↦ by
    rw [cutoffSchwartz_apply hχs hχk] at hx
    exact hχK x fun h ↦ hx (by simp [h])
  have hbox : ∀ (f : 𝓢(V3, F)) x, x ∉ boxIco c R → cutoffSchwartz χ f x = 0 := fun f x hx ↦ by
    by_contra h
    exact hx (hKbox (hsupp f x h))
  -- the torus term is the momentum Riemann sum
  have hcoeff : ∀ (f : 𝓢(V3, F)) n, boxCoeff R halfShift c ⇑((cutoffSchwartz χ f).toLp 2) n =
      (boxScale (Fin 3) R : ℂ) • 𝓕 (cutoffSchwartz χ f : V3 → F) (shiftedFreq R halfShift n) :=
    fun f n ↦ (boxCoeff_congr_ae (R := R) halfShift c (coeFn_toLp_cutoffSchwartz χ f) n).trans
      (boxCoeff_eq_fourier halfShift c (hbox f) n)
  have h1 : ⟪(cutoffSchwartz χ φ).toLp 2,
      diracTorusCompression hγ hM hR c ((cutoffSchwartz χ ψ).toLp 2)⟫ =
      ((R ^ 3)⁻¹ : ℝ) * ∑' n, diracPairing γ M (cutoffSchwartz χ φ) (cutoffSchwartz χ ψ)
        (shiftedFreq R halfShift n) := by
    rw [inner_diracTorusCompression, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hcoeff, hcoeff, inner_smul_left, map_smul, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, ← sq, diracPairing]
    congr 2
    have h := boxScale_sq_mul (ι := Fin 3) hR
    rw [Fintype.card_fin] at h
    exact eq_inv_of_mul_eq_one_left h
  rw [h1, tsum_diracPairing_shiftedFreq_eq hγ hM _ _ (hsupp φ) (hsupp ψ) hK hR1 hRL,
    inner_toLp_diracResolvent_toLp, add_sub_cancel_left]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [cutoffSchwartz_apply hχs hχk, inner_smul_left, Complex.conj_ofReal, map_smul,
    ← inner_smul_right]
  congr 1
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [cutoffImageKernel, _root_.smul_apply, smul_smul]
  push_cast
  ring_nf

/-! ### The cutoff kernel is square integrable -/

/-- The terms `χ(x) χ(y) (-1)^{|m|} S_M(x - y - R m)` of the cutoff kernel. -/
def cutoffImageTerm (γ : Fin 3 → F →L[ℂ] F) (M R : ℝ) (χ : V3 → ℝ) (m : Fin 3 → ℤ)
    (p : V3 × V3) : F →L[ℂ] F :=
  ((χ p.1 * χ p.2 : ℝ) : ℂ) •
    if m = 0 then 0 else antiPhase m • diracKernel γ M (p.1 - p.2 - latticeVec R m)

omit [FiniteDimensional ℂ F] in
theorem stronglyMeasurable_cutoffImageTerm (γ : Fin 3 → F →L[ℂ] F) (M R : ℝ) {χ : V3 → ℝ}
    (hχc : Continuous χ) (m : Fin 3 → ℤ) :
    StronglyMeasurable (cutoffImageTerm γ M R χ m) := by
  unfold cutoffImageTerm
  have h1 : StronglyMeasurable fun p : V3 × V3 ↦ ((χ p.1 * χ p.2 : ℝ) : ℂ) :=
    (by fun_prop : Continuous fun p : V3 × V3 ↦ ((χ p.1 * χ p.2 : ℝ) : ℂ)).stronglyMeasurable
  refine h1.smul ?_
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte]
    exact stronglyMeasurable_const
  · simp only [hm, ↓reduceIte]
    exact ((stronglyMeasurable_diracKernel γ M).comp_measurable
      (by fun_prop : Measurable fun p : V3 × V3 ↦ p.1 - p.2 - latticeVec R m)).const_smul
        (antiPhase m)

omit [FiniteDimensional ℂ F] in
/-- Under the support hypotheses, the cutoff terms are bounded by
`g_m = (M + 1)/π e^{M} e^{-M(R - L)} e^{-M ‖m‖_∞}` and the cutoff kernel is their sum. -/
theorem norm_cutoffImageTerm_le (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R L : ℝ}
    (hR1 : 1 ≤ R) (hRL : L + 1 / 2 ≤ R) {χ : V3 → ℝ} (hχ1 : ∀ x, |χ x| ≤ 1) {K : Set V3}
    (hχK : ∀ x, χ x ≠ 0 → x ∈ K) (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L)
    (m : Fin 3 → ℤ) (p : V3 × V3) :
    ‖cutoffImageTerm γ M R χ m p‖ ≤
      (M + 1) / π * rexp M * rexp (-(M * (R - L))) * rexp (-(M * ‖m‖)) := by
  have hπ := pi_pos
  unfold cutoffImageTerm
  by_cases h0 : χ p.1 * χ p.2 = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, _root_.norm_zero]; positivity
  have hx : χ p.1 ≠ 0 := left_ne_zero_of_mul h0
  have hy : χ p.2 ≠ 0 := right_ne_zero_of_mul h0
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hb := hγ.norm_imageTerm_le hM hR1 hRL (u := p.1 - p.2)
    (fun μ ↦ by simpa using hK _ (hχK _ hx) _ (hχK _ hy) μ) m
  have h1 : |χ p.1| * |χ p.2| ≤ 1 :=
    (mul_le_mul (hχ1 _) (hχ1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  calc |χ p.1| * |χ p.2| * ‖if m = 0 then (0 : F →L[ℂ] F) else
        antiPhase m • diracKernel γ M (p.1 - p.2 - latticeVec R m)‖
      ≤ 1 * ((M + 1) / π * rexp M * rexp (-(M * (R - L))) * rexp (-(M * ‖m‖))) :=
        mul_le_mul h1 hb (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

omit [FiniteDimensional ℂ F] in
theorem hasSum_cutoffImageTerm (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R L : ℝ}
    (hR1 : 1 ≤ R) (hRL : L + 1 / 2 ≤ R) {χ : V3 → ℝ} {K : Set V3} (hχK : ∀ x, χ x ≠ 0 → x ∈ K)
    (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L) (p : V3 × V3) :
    HasSum (fun m ↦ cutoffImageTerm γ M R χ m p) (cutoffImageKernel γ M R χ p) := by
  by_cases h0 : χ p.1 * χ p.2 = 0
  · simp only [cutoffImageTerm, cutoffImageKernel, h0, Complex.ofReal_zero, zero_smul]
    exact hasSum_zero
  have hx : χ p.1 ≠ 0 := left_ne_zero_of_mul h0
  have hy : χ p.2 ≠ 0 := right_ne_zero_of_mul h0
  have hs := (hγ.summable_and_norm_diracImageKernel_le hM hR1 hRL (u := p.1 - p.2)
    (fun μ ↦ by simpa using hK _ (hχK _ hx) _ (hχK _ hy) μ)).1
  have hs' := Summable.of_norm hs
  have h := hs'.hasSum.const_smul (((χ p.1 * χ p.2 : ℝ) : ℂ))
  simp only [cutoffImageKernel, diracImageKernel]
  convert h using 2 with m
  simp only [cutoffImageTerm]

/-- The bound `B = C_M e^{-M(R - L)}` of the cutoff kernel. -/
def cutoffKernelBound (M R L : ℝ) : ℝ :=
  imageKernelConst M * rexp (-(M * (R - L)))

omit [FiniteDimensional ℂ F] in
theorem norm_cutoffImageKernel_le (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R L : ℝ}
    (hR1 : 1 ≤ R) (hRL : L + 1 / 2 ≤ R) {χ : V3 → ℝ} (hχ1 : ∀ x, |χ x| ≤ 1) {K : Set V3}
    (hχK : ∀ x, χ x ≠ 0 → x ∈ K) (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L)
    (p : V3 × V3) : ‖cutoffImageKernel γ M R χ p‖ ≤ cutoffKernelBound M R L := by
  have hπ := pi_pos
  have hc : Summable fun m : Fin 3 → ℤ ↦
      (M + 1) / π * rexp M * rexp (-(M * (R - L))) * rexp (-(M * ‖m‖)) :=
    (summable_exp_neg_mul_norm_int' hM).mul_left _
  have hb := norm_cutoffImageTerm_le hγ hM hR1 hRL hχ1 hχK hK
  have hs : Summable fun m ↦ ‖cutoffImageTerm γ M R χ m p‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hb m p) hc
  rw [← (hasSum_cutoffImageTerm hγ hM hR1 hRL hχK hK p).tsum_eq]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun m ↦ hb m p) hc).trans_eq ?_)
  rw [tsum_mul_left, cutoffKernelBound, imageKernelConst]
  ring

omit [FiniteDimensional ℂ F] [CompleteSpace F] in
theorem cutoffImageKernel_eq_zero {M R : ℝ} {χ : V3 → ℝ} {K : Set V3}
    (hχK : ∀ x, χ x ≠ 0 → x ∈ K) {p : V3 × V3} (hp : p ∉ K ×ˢ K) :
    cutoffImageKernel γ M R χ p = 0 := by
  have h0 : χ p.1 * χ p.2 = 0 := by
    by_contra h
    exact hp ⟨hχK _ (left_ne_zero_of_mul h), hχK _ (right_ne_zero_of_mul h)⟩
  simp [cutoffImageKernel, h0]

omit [FiniteDimensional ℂ F] in
theorem stronglyMeasurable_cutoffImageKernel (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    {R L : ℝ} (hR1 : 1 ≤ R) (hRL : L + 1 / 2 ≤ R) {χ : V3 → ℝ} (hχc : Continuous χ)
    {K : Set V3} (hχK : ∀ x, χ x ≠ 0 → x ∈ K) (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L) :
    StronglyMeasurable (cutoffImageKernel γ M R χ) := by
  have h := stronglyMeasurable_tsum (fun m ↦ stronglyMeasurable_cutoffImageTerm γ M R hχc m)
    fun p ↦ (hasSum_cutoffImageTerm hγ hM hR1 hRL hχK hK p).summable
  convert h using 1
  funext p
  exact (hasSum_cutoffImageTerm hγ hM hR1 hRL hχK hK p).tsum_eq.symm

omit [FiniteDimensional ℂ F] in
theorem lintegral_enorm_cutoffImageKernel_sq_le (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {R L : ℝ} (hR1 : 1 ≤ R) (hRL : L + 1 / 2 ≤ R) {χ : V3 → ℝ}
    (hχ1 : ∀ x, |χ x| ≤ 1) {K : Set V3} (hKm : MeasurableSet K) (hχK : ∀ x, χ x ≠ 0 → x ∈ K)
    (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L) :
    ∫⁻ p, ‖cutoffImageKernel γ M R χ p‖ₑ ^ 2 ∂(volume.prod volume) ≤
      ENNReal.ofReal (cutoffKernelBound M R L) ^ 2 * volume K ^ 2 := by
  have hle : ∀ p, ‖cutoffImageKernel γ M R χ p‖ₑ ^ 2 ≤
      (K ×ˢ K).indicator (fun _ ↦ ENNReal.ofReal (cutoffKernelBound M R L) ^ 2) p := by
    intro p
    by_cases hp : p ∈ K ×ˢ K
    · rw [Set.indicator_of_mem hp]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_cutoffImageKernel_le hγ hM hR1 hRL hχ1 hχK hK p)
    · rw [cutoffImageKernel_eq_zero hχK hp, enorm_zero]
      simp
  refine (lintegral_mono hle).trans_eq ?_
  rw [lintegral_indicator (hKm.prod hKm), setLIntegral_const, Measure.prod_prod, sq (volume K)]

omit [FiniteDimensional ℂ F] in
theorem memLp_cutoffImageKernel (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R L : ℝ}
    (hR1 : 1 ≤ R) (hRL : L + 1 / 2 ≤ R) {χ : V3 → ℝ} (hχc : Continuous χ)
    (hχ1 : ∀ x, |χ x| ≤ 1) {K : Set V3} (hKm : MeasurableSet K) (hKv : volume K ≠ ⊤)
    (hχK : ∀ x, χ x ≠ 0 → x ∈ K) (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L) :
    MemLp (cutoffImageKernel γ M R χ) 2 (volume.prod volume) :=
  memLp_two_of_lintegral_enorm_sq_ne_top
    (stronglyMeasurable_cutoffImageKernel hγ hM hR1 hRL hχc hχK hK).aestronglyMeasurable
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top hKv))
      (lintegral_enorm_cutoffImageKernel_sq_le hγ hM hR1 hRL hχ1 hKm hχK hK))

/-! ### The operator identity and the Hilbert–Schmidt bound -/

/-- **The localized torus resolvent minus the infinite resolvent is the integral operator of
the cutoff image kernel**: `χ̂ (T̃ - S_M) χ̂ = K_κ`. -/
theorem cutoff_diracTorusCompression_sub_eq_kernelOperator (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {R : ℝ} (hR1 : 1 ≤ R) (c : Fin 3 → ℝ) {χ : V3 → ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hχk : HasCompactSupport χ) (hχ1 : ∀ x, |χ x| ≤ 1) {K : Set V3} (hKm : MeasurableSet K)
    (hKv : volume K ≠ ⊤) (hχK : ∀ x, χ x ≠ 0 → x ∈ K) (hKbox : K ⊆ boxIco c R) {L : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L) (hRL : L + 1 / 2 ≤ R) :
    mulL 2 volume (cutoffField χ hχs.continuous hχ1) ∘L
        (diracTorusCompression hγ hM (by linarith : (0 : ℝ) < R) c - diracResolvent hγ hM) ∘L
        mulL 2 volume (cutoffField χ hχs.continuous hχ1) =
      kernelOperator (cutoffImageKernel γ M R χ)
        (memLp_cutoffImageKernel hγ hM hR1 hRL hχs.continuous hχ1 hKm hKv hχK hK) := by
  refine ext_inner_toLp fun φ ψ ↦ ?_
  rw [inner_toLp_cutoff_diracTorusCompression_sub hγ hM hR1 c hχs hχk hχ1 hχK hKbox hK hRL,
    inner_kernelOperator]
  refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp 2 (volume : Measure V3)] with x hx
  rw [hx]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ψ.coeFn_toLp 2 (volume : Measure V3)] with y hy
  rw [hy]

/-- **The Hilbert–Schmidt bound**: `‖χ̂ (T̃ - S_M) χ̂‖₂² ≤ dim F · B² (vol K)²`,
`B = C_M e^{-M(R - L)}`. -/
theorem eSchattenNorm_two_sq_cutoff_diracTorusCompression_sub_le (hγ : IsCliffordFamily γ)
    {M : ℝ} (hM : 0 < M) {R : ℝ} (hR1 : 1 ≤ R) (c : Fin 3 → ℝ) {χ : V3 → ℝ}
    (hχs : ContDiff ℝ ∞ χ) (hχk : HasCompactSupport χ) (hχ1 : ∀ x, |χ x| ≤ 1) {K : Set V3}
    (hKm : MeasurableSet K) (hKv : volume K ≠ ⊤) (hχK : ∀ x, χ x ≠ 0 → x ∈ K)
    (hKbox : K ⊆ boxIco c R) {L : ℝ} (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L)
    (hRL : L + 1 / 2 ≤ R) :
    (mulL 2 volume (cutoffField χ hχs.continuous hχ1) ∘L
        (diracTorusCompression hγ hM (by linarith : (0 : ℝ) < R) c - diracResolvent hγ hM) ∘L
        mulL 2 volume (cutoffField χ hχs.continuous hχ1)).eSchattenNorm 2 ^ (2 : ℝ) ≤
      finrank ℂ F * (ENNReal.ofReal (cutoffKernelBound M R L) ^ 2 * volume K ^ 2) := by
  rw [cutoff_diracTorusCompression_sub_eq_kernelOperator hγ hM hR1 c hχs hχk hχ1 hKm hKv hχK
    hKbox hK hRL]
  have hκ := memLp_cutoffImageKernel (γ := γ) hγ hM hR1 hRL hχs.continuous hχ1 hKm hKv hχK hK
  refine (eSchattenNorm_two_sq_le_of_ae_eq hκ (coeFn_kernelOperator _ hκ)).trans ?_
  gcongr
  exact lintegral_enorm_cutoffImageKernel_sq_le hγ hM hR1 hRL hχ1 hKm hχK hK

end MeasureTheory.Lp
