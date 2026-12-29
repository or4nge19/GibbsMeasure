/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorus
public import GibbsMeasure.Mathlib.Analysis.Fourier.PoissonSummation.Scaled
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The torus resolvent minus the infinite-volume resolvent: the image sum

Let `S_M` be the Dirac–Yukawa kernel (`ContinuousLinearMap.diracKernel`). For Schwartz `φ, ψ`
vanishing off a bounded set `K` of sup-diameter at most `L`, and `R ≥ max 1 (L + ½)`, the momentum
Riemann sum of the Dirac pairing over the antiperiodic lattice `ξ_n = (n + ½)/R` is the
infinite-volume pairing plus the **image sum**:

  `R⁻³ ∑_n ⟪𝓕 φ (ξ_n), s(ξ_n) 𝓕 ψ (ξ_n)⟫ = ⟪φ, S_M ψ⟫ + ∫ x, ⟪φ x, ∫ y, W_R(x - y) ψ y⟫`,

`W_R(u) = ∑_{m ≠ 0} (-1)^{m₁+m₂+m₃} S_M(u - R m)` (`MeasureTheory.Lp.diracImageKernel`), by
Poisson summation (`EuclideanSpace.tsum_shiftedFreq_eq`) and the kernel form of the translated
pairings (`MeasureTheory.Lp.integral_fourierChar_inner_diracSymbol_eq`)
(`MeasureTheory.Lp.tsum_inner_diracSymbol_shiftedFreq_eq`). On `K - K` the image kernel is
exponentially small: `‖W_R(u)‖ ≤ C_M e^{-M(R - L)}`
(`MeasureTheory.Lp.norm_diracImageKernel_le`), since `‖u - R m‖ ≥ R ‖m‖_∞ - L ≥ ½` and
`‖S_M(u)‖ ≤ (2M + 2) Y(u)` there.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §4, the image kernel
  `W_R(x, y) = ∑_{z ≠ 0} (-1)^{z₁+z₂+z₃} S_{m̄}(x - y - Rz)` and its bound
  `‖W_R‖ ≤ C_{m̄} e^{-m̄(R - D_β)}` on `Q_β × Q_β`.
-/

@[expose] public section

open MeasureTheory Real Module Filter Set Asymptotics
open scoped FourierTransform InnerProductSpace ComplexInnerProductSpace SchwartzMap ENNReal
  Topology

noncomputable section

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin 3 → F →L[ℂ] F}

/-- The lattice point `R m ∈ ℝ³`. -/
def latticeVec (R : ℝ) (m : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  R • WithLp.toLp 2 (Int.cast ∘ m : Fin 3 → ℝ)

/-- The antiperiodic phase `𝐞 ⟪½, m⟫ = (-1)^{m₁ + m₂ + m₃}`. -/
def antiPhase (m : Fin 3 → ℤ) : ℂ :=
  ((Real.fourierChar (⟪(WithLp.toLp 2 halfShift : EuclideanSpace ℝ (Fin 3)),
    WithLp.toLp 2 (Int.cast ∘ m : Fin 3 → ℝ)⟫_ℝ) : Circle) : ℂ)

theorem norm_antiPhase (m : Fin 3 → ℤ) : ‖antiPhase m‖ = 1 := Circle.norm_coe _

/-- **The image kernel** `W_R(u) = ∑_{m ≠ 0} (-1)^{|m|} S_M(u - R m)`. -/
def diracImageKernel (γ : Fin 3 → F →L[ℂ] F) (M R : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    F →L[ℂ] F :=
  ∑' m : Fin 3 → ℤ, if m = 0 then 0 else antiPhase m • diracKernel γ M (u - latticeVec R m)

/-! ### The sup norm and the lattice -/

/-- The sup norm of a point of `ℝ³` is at most its Euclidean norm. -/
theorem abs_apply_le_norm (u : EuclideanSpace ℝ (Fin 3)) (μ : Fin 3) : |u μ| ≤ ‖u‖ := by
  have := PiLp.norm_apply_le u μ
  rwa [Real.norm_eq_abs] at this

/-- **Separation of the images**: if `|u_μ| ≤ L` for all `μ`, then
`‖u - R m‖ ≥ R ‖m‖_∞ - L`. -/
theorem sub_le_norm_sub_latticeVec {R : ℝ} (hR : 0 ≤ R) {L : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ μ, |u μ| ≤ L) (m : Fin 3 → ℤ) : R * ‖m‖ - L ≤ ‖u - latticeVec R m‖ := by
  obtain ⟨μ, -, hμ⟩ := Finset.exists_max_image Finset.univ (fun ν ↦ |(m ν : ℝ)|)
    Finset.univ_nonempty
  have hm : ‖m‖ = |(m μ : ℝ)| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun ν ↦ ?_)
      ((norm_le_pi_norm m μ).trans_eq' (by rw [Int.norm_eq_abs]))
    rw [Int.norm_eq_abs]
    exact_mod_cast hμ ν (Finset.mem_univ ν)
  have h1 := abs_apply_le_norm (u - latticeVec R m) μ
  simp only [latticeVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply]
    at h1
  rw [hm]
  have h2 : R * |(m μ : ℝ)| = |R * m μ| := by rw [abs_mul, abs_of_nonneg hR]
  rw [h2]
  have h3 := abs_sub_abs_le_abs_sub (R * m μ) (u μ)
  rw [abs_sub_comm] at h3
  have h4 := hu μ
  simp only [latticeVec]
  linarith

/-! ### The image kernel on a set of small diameter -/

/-- `‖S_M(u)‖ ≤ (M + 1) / π · e^{-M‖u‖}` for `‖u‖ ≥ ½`. -/
theorem _root_.ContinuousLinearMap.IsCliffordFamily.norm_diracKernel_le_exp
    (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 ≤ M)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : 1 / 2 ≤ ‖u‖) :
    ‖diracKernel γ M u‖ ≤ (M + 1) / π * rexp (-(M * ‖u‖)) := by
  have hpos : 0 < ‖u‖ := by linarith
  refine (hγ.norm_diracKernel_le hM u).trans ?_
  have hπ := pi_pos
  have hinv : ‖u‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos two_pos]
    linarith
  rw [yukawa]
  have he := exp_pos (-(M * ‖u‖))
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  calc (2 * M + ‖u‖⁻¹) * (rexp (-(M * ‖u‖)) * ((4 * π)⁻¹ * ‖u‖⁻¹))
      ≤ (2 * M + 2) * (rexp (-(M * ‖u‖)) * ((4 * π)⁻¹ * 2)) := by
        gcongr
    _ = (M + 1) * π⁻¹ * rexp (-(M * ‖u‖)) := by
        field_simp
        ring

/-- The lattice sum `∑_m e^{-M ‖m‖_∞}` is finite. -/
theorem summable_exp_neg_mul_norm_int' {M : ℝ} (hM : 0 < M) :
    Summable fun m : Fin 3 → ℤ ↦ rexp (-(M * ‖m‖)) := by
  have := summable_exp_neg_mul_norm_int (ι := Fin 3) hM
  simpa [norm_intCast_pi] using this

/-- The constant `C_M = (M + 1) / π · e^{M} ∑_m e^{-M ‖m‖_∞}` of the image kernel bound. -/
def imageKernelConst (M : ℝ) : ℝ :=
  (M + 1) / π * rexp M * ∑' m : Fin 3 → ℤ, rexp (-(M * ‖m‖))

/-- The terms of the image kernel are bounded by `(M + 1)/π · e^{-M(R‖m‖ - L)}`. -/
theorem _root_.ContinuousLinearMap.IsCliffordFamily.norm_diracKernel_sub_latticeVec_le
    (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 ≤ M) {R L : ℝ} (hR : 0 ≤ R) (hRL : L + 1 / 2 ≤ R) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ μ, |u μ| ≤ L) {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    ‖diracKernel γ M (u - latticeVec R m)‖ ≤ (M + 1) / π * rexp (-(M * (R * ‖m‖ - L))) := by
  have h1 := sub_le_norm_sub_latticeVec hR hu m
  have hm1 : (1 : ℝ) ≤ ‖m‖ := by
    obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hm
    refine le_trans ?_ (norm_le_pi_norm m μ)
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hμ
  have h2 : 1 / 2 ≤ R * ‖m‖ - L := by nlinarith
  refine (hγ.norm_diracKernel_le_exp hM (h2.trans h1)).trans ?_
  have hπ := pi_pos
  gcongr

/-- The terms of the image kernel on `K - K`: `‖(-1)^{|m|} S_M(u - R m)‖ ≤ g_m`,
`g_m = (M + 1)/π · e^{M} e^{-M(R - L)} e^{-M ‖m‖_∞}`, `m ≠ 0`. -/
theorem _root_.ContinuousLinearMap.IsCliffordFamily.norm_imageTerm_le
    (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R L : ℝ} (hR1 : 1 ≤ R) (hRL : L + 1 / 2 ≤ R)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ∀ μ, |u μ| ≤ L) (m : Fin 3 → ℤ) :
    ‖if m = 0 then (0 : F →L[ℂ] F) else antiPhase m • diracKernel γ M (u - latticeVec R m)‖ ≤
      (M + 1) / π * rexp M * rexp (-(M * (R - L))) * rexp (-(M * ‖m‖)) := by
  have hπ := pi_pos
  split_ifs with hm
  · rw [_root_.norm_zero]; positivity
  · rw [norm_smul, norm_antiPhase, one_mul]
    refine (hγ.norm_diracKernel_sub_latticeVec_le hM.le (by linarith) hRL hu hm).trans ?_
    have hm1 : (1 : ℝ) ≤ ‖m‖ := by
      obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hm
      refine le_trans ?_ (norm_le_pi_norm m μ)
      rw [Int.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hμ
    rw [mul_assoc ((M + 1) / π * rexp M), ← exp_add, mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have := mul_nonneg (mul_nonneg hM.le (sub_nonneg.2 hR1)) (sub_nonneg.2 hm1)
    nlinarith

/-- **The image kernel is exponentially small** on `K - K`: if `|u_μ| ≤ L`, `R ≥ 1` and
`R ≥ L + ½`, then `‖W_R(u)‖ ≤ C_M e^{-M(R - L)}`; the defining series converges absolutely. -/
theorem _root_.ContinuousLinearMap.IsCliffordFamily.summable_and_norm_diracImageKernel_le
    (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {R L : ℝ} (hR1 : 1 ≤ R) (hRL : L + 1 / 2 ≤ R) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ μ, |u μ| ≤ L) :
    (Summable fun m : Fin 3 → ℤ ↦ ‖if m = 0 then (0 : F →L[ℂ] F) else
        antiPhase m • diracKernel γ M (u - latticeVec R m)‖) ∧
      ‖diracImageKernel γ M R u‖ ≤ imageKernelConst M * rexp (-(M * (R - L))) := by
  have hπ := pi_pos
  set g : (Fin 3 → ℤ) → ℝ := fun m ↦
    (M + 1) / π * rexp M * rexp (-(M * (R - L))) * rexp (-(M * ‖m‖))
  have hg : Summable g := (summable_exp_neg_mul_norm_int' hM).mul_left _
  have hle : ∀ m : Fin 3 → ℤ, ‖if m = 0 then (0 : F →L[ℂ] F) else
      antiPhase m • diracKernel γ M (u - latticeVec R m)‖ ≤ g m :=
    hγ.norm_imageTerm_le hM hR1 hRL hu
  have hs : Summable fun m : Fin 3 → ℤ ↦ ‖if m = 0 then (0 : F →L[ℂ] F) else
      antiPhase m • diracKernel γ M (u - latticeVec R m)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hg
  refine ⟨hs, ?_⟩
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hle hg).trans_eq ?_)
  rw [tsum_mul_left, imageKernelConst]
  ring

/-! ### The momentum pairing and its transform -/

/-- The Dirac pairing in momentum space, `G(ξ) = ⟪𝓕 φ ξ, s(ξ) 𝓕 ψ ξ⟫`. -/
def diracPairing (γ : Fin 3 → F →L[ℂ] F) (M : ℝ) (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), F))
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟪𝓕 φ ξ, diracSymbol γ M ξ (𝓕 ψ ξ)⟫

theorem continuous_diracPairing {M : ℝ} (hM : M ≠ 0) (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), F)) :
    Continuous (diracPairing γ M φ ψ) := by
  unfold diracPairing
  have h0 := continuous_diracSymbol γ hM
  have h1 := (𝓕 φ).continuous
  have h2 := (𝓕 ψ).continuous
  exact h1.inner (h0.clm_apply h2)

/-- The transform of the pairing is the translated kernel pairing:
`𝓕 G w = ∫ x, ⟪φ x, ∫ y, S_M(x - w - y) ψ y⟫`. -/
theorem fourier_diracPairing (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), F)) (w : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (diracPairing γ M φ ψ) w = ∫ x, ⟪φ x, ∫ y, diracKernel γ M (x - w - y) (ψ y)⟫ := by
  rw [Real.fourier_eq, ← integral_fourierChar_inner_diracSymbol_eq hγ hM φ ψ w]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp [Circle.smul_def, diracPairing]

/-- `e^{-M‖w‖} = O(‖w‖^{-b})` at infinity. -/
theorem isBigO_exp_neg_mul_norm_rpow {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {M : ℝ}
    (hM : 0 < M) (b : ℝ) :
    (fun w : E ↦ rexp (-(M * ‖w‖))) =O[cocompact E] fun w ↦ ‖w‖ ^ (-b) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b M hM).comp
    (tendsto_norm_cocompact_atTop (E := E))
  have hev : ∀ᶠ w in cocompact E, ‖w‖ ^ b * rexp (-M * ‖w‖) ≤ 1 ∧ 1 ≤ ‖w‖ :=
    (h.eventually (ge_mem_nhds zero_lt_one)).and
      ((tendsto_norm_cocompact_atTop (E := E)).eventually (eventually_ge_atTop 1))
  refine IsBigO.of_bound 1 (hev.mono fun w ⟨h1, h2⟩ ↦ ?_)
  have hw : 0 < ‖w‖ := by linarith
  rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (by positivity), one_mul,
    Real.rpow_neg hw.le, ← one_div, le_div_iff₀ (by positivity)]
  rw [neg_mul] at h1
  linarith [mul_comm (rexp (-(M * ‖w‖))) (‖w‖ ^ b)]

/-! ### Poisson summation of the Dirac pairing -/

/-- A point of `ℝ³` with coordinates at most `L` in modulus has norm at most `2L`. -/
theorem norm_le_two_mul_of_abs_apply_le {L : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ μ, |u μ| ≤ L) : ‖u‖ ≤ 2 * L := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hu 0)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
  have h := fun μ ↦ sq_le_sq' (abs_le.1 (hu μ)).1 (abs_le.1 (hu μ)).2
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [h 0, h 1, h 2]

/-- The momentum pairing is `O(‖ξ‖^{-b})` for every `b`. -/
theorem isBigO_diracPairing (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), F)) (b : ℝ) :
    diracPairing γ M φ ψ =O[cocompact _] fun ξ ↦ ‖ξ‖ ^ (-b) := by
  set C := ‖(𝓕 ψ).toBoundedContinuousFunction‖
  refine (IsBigO.of_bound (M⁻¹ * C) (Eventually.of_forall fun ξ ↦ ?_)).trans
    ((𝓕 φ).isBigO_cocompact_rpow (-b))
  rw [diracPairing]
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine ((diracSymbol γ M ξ).le_opNorm _).trans
    (mul_le_mul (hγ.norm_diracSymbol_le hM ξ) ?_ (norm_nonneg _) (inv_nonneg.2 hM.le))
  exact (𝓕 ψ).toBoundedContinuousFunction.norm_coe_le_norm ξ

/-- **The transform of the pairing decays exponentially** when `φ, ψ` vanish off a set of
sup-diameter `L`: `‖𝓕 G w‖ ≤ (M + 1)/π e^{2ML} ‖φ‖₁ ‖ψ‖₁ e^{-M‖w‖}` for `‖w‖ ≥ 2L + ½`. -/
theorem isBigO_fourier_diracPairing (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), F)) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hφK : ∀ x, φ x ≠ 0 → x ∈ K) (hψK : ∀ y, ψ y ≠ 0 → y ∈ K) {L : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L) (b : ℝ) :
    𝓕 (diracPairing γ M φ ψ) =O[cocompact _] fun w ↦ ‖w‖ ^ (-b) := by
  set Φ := ∫ x, ‖φ x‖
  set Ψ := ∫ y, ‖ψ y‖
  set C := (M + 1) / π * rexp (M * (2 * L)) * Φ * Ψ
  refine (IsBigO.of_bound C ?_).trans (isBigO_exp_neg_mul_norm_rpow hM b)
  filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 3))).eventually
    (eventually_ge_atTop (2 * L + 1 / 2))] with w hw
  rw [fourier_diracPairing hγ hM, Real.norm_of_nonneg (exp_pos _).le]
  have hπ := pi_pos
  have hb : ∀ x y, φ x ≠ 0 → ψ y ≠ 0 →
      ‖diracKernel γ M (x - w - y)‖ ≤ (M + 1) / π * rexp (M * (2 * L)) * rexp (-(M * ‖w‖)) := by
    intro x y hx hy
    have h1 : ‖w‖ - 2 * L ≤ ‖x - w - y‖ := by
      have := norm_sub_norm_le w (x - y)
      rw [show x - w - y = (x - y) - w by abel, norm_sub_rev]
      have hxy' : ‖x - y‖ ≤ 2 * L := by
        refine (norm_le_two_mul_of_abs_apply_le fun μ ↦ ?_)
        simpa using hK x (hφK x hx) y (hψK y hy) μ
      linarith
    refine (hγ.norm_diracKernel_le_exp hM.le (by linarith)).trans ?_
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    nlinarith
  have h := norm_integral_inner_integral_apply_le (μ := (volume : Measure (EuclideanSpace ℝ
    (Fin 3)))) (k := fun x y ↦ diracKernel γ M (x - w - y)) φ.integrable ψ.integrable hb
  refine h.trans_eq ?_
  simp only [C]
  ring

/-- **Poisson summation of the Dirac pairing over the antiperiodic lattice**: for Schwartz
`φ, ψ` vanishing off a set `K` of sup-diameter at most `L`, `R ≥ 1` and `R ≥ L + ½`,
`R⁻³ ∑_n ⟪𝓕 φ (ξ_n), s(ξ_n) 𝓕 ψ (ξ_n)⟫ = ∫∫ ⟪φ x, S_M(x - y) ψ y⟫ + ∫∫ ⟪φ x, W_R(x - y) ψ y⟫`. -/
theorem tsum_diracPairing_shiftedFreq_eq (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), F)) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hφK : ∀ x, φ x ≠ 0 → x ∈ K) (hψK : ∀ y, ψ y ≠ 0 → y ∈ K) {L : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L) {R : ℝ} (hR1 : 1 ≤ R)
    (hRL : L + 1 / 2 ≤ R) :
    ((R ^ 3)⁻¹ : ℝ) * ∑' n, diracPairing γ M φ ψ (shiftedFreq R halfShift n) =
      (∫ x, ⟪φ x, ∫ y, diracKernel γ M (x - y) (ψ y)⟫) +
        ∫ x, ⟪φ x, ∫ y, diracImageKernel γ M R (x - y) (ψ y)⟫ := by
  have hR : 0 < R := by linarith
  have hπ := pi_pos
  have hP := tsum_shiftedFreq_eq (continuous_diracPairing hM.ne' φ ψ) (b := 4) (by norm_num)
    (isBigO_diracPairing hγ hM φ ψ 4) (isBigO_fourier_diracPairing hγ hM φ ψ hφK hψK hK 4) hR
    halfShift
  simp only [Fintype.card_fin] at hP
  rw [hP]
  -- the kernels of the images
  set k : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F :=
    fun m x y ↦ if m = 0 then 0 else antiPhase m • diracKernel γ M (x - y - latticeVec R m)
  set c : (Fin 3 → ℤ) → ℝ := fun m ↦
    (M + 1) / π * rexp M * rexp (-(M * (R - L))) * rexp (-(M * ‖m‖))
  have hc : Summable c := (summable_exp_neg_mul_norm_int' hM).mul_left _
  have hkb : ∀ m x y, φ x ≠ 0 → ψ y ≠ 0 → ‖k m x y‖ ≤ c m := fun m x y hx hy ↦
    hγ.norm_imageTerm_le hM hR1 hRL (u := x - y)
      (fun μ ↦ by simpa using hK x (hφK x hx) y (hψK y hy) μ) m
  have hkm : ∀ m, StronglyMeasurable (Function.uncurry (k m)) := fun m ↦ by
    by_cases hm : m = 0
    · simp only [k, hm, ↓reduceIte]
      exact stronglyMeasurable_const
    · simp only [k, hm, ↓reduceIte]
      exact ((stronglyMeasurable_diracKernel γ M).comp_measurable
        (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          p.1 - p.2 - latticeVec R m)).const_smul (antiPhase m)
  -- each term of the dual sum is a kernel pairing
  set a : (Fin 3 → ℤ) → ℂ := fun m ↦
    𝓕 (diracPairing γ M φ ψ) (R • WithLp.toLp 2 (Int.cast ∘ m : Fin 3 → ℝ)) *
      𝐞 ⟪WithLp.toLp 2 halfShift, WithLp.toLp 2 (Int.cast ∘ m : Fin 3 → ℝ)⟫_ℝ
  have ha : ∀ m, m ≠ 0 → a m = ∫ x, ⟪φ x, ∫ y, k m x y (ψ y)⟫ := fun m hm ↦ by
    simp only [a, k, hm, ↓reduceIte, fourier_diracPairing hγ hM]
    rw [mul_comm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← inner_smul_right, ← integral_smul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [_root_.smul_apply, sub_right_comm]
    rfl
  have ha0 : a 0 = ∫ x, ⟪φ x, ∫ y, diracKernel γ M (x - y) (ψ y)⟫ := by
    simp only [a, fourier_diracPairing hγ hM]
    simp
  set Φ := ∫ x, ‖φ x‖
  set Ψ := ∫ y, ‖ψ y‖
  have hab : ∀ m, m ≠ 0 → ‖a m‖ ≤ c m * Φ * Ψ := fun m hm ↦ by
    rw [ha m hm]
    exact norm_integral_inner_integral_apply_le φ.integrable ψ.integrable (hkb m)
  have has : Summable a := by
    refine Summable.of_norm_bounded_eventually ((hc.mul_right Φ).mul_right Ψ) ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : Fin 3 → ℤ)).subset fun m hm ↦ ?_
    by_contra h
    exact hm (hab m h)
  rw [has.tsum_eq_add_tsum_ite 0, ha0]
  congr 1
  have hite : ∀ m, (if m = 0 then 0 else a m) = ∫ x, ⟪φ x, ∫ y, k m x y (ψ y)⟫ := fun m ↦ by
    by_cases hm : m = 0
    · simp [hm, k]
    · simp [hm, ha m hm]
  simp_rw [hite]
  rw [tsum_integral_inner_integral_apply φ.integrable ψ.integrable hkm hc hkb]
  rfl

end MeasureTheory.Lp
