/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MultiplierKernel
public import GibbsMeasure.Mathlib.Analysis.Convolution
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.FourierKernel
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The kernels of the regularized Weyl operators

On `L²(V, F)` the electric field is `E = -i∇`; in Mathlib's normalization of the Fourier transform
(`𝓕 f ξ = ∫ 𝐞 (-⟪x, ξ⟫) f x`) a function `Υ(E)` of it is the Fourier multiplier `ξ ↦ Υ(2π ξ)`,
and the modulation `e^{i⟪δ, A⟫}` is the multiplication by `charField F (δ / 2π)`. This file owns the
kernels of the regularized normal-form terms `e^{-s|E|²} e^{i⟪δ, A⟫} Υ(E) e^{-s|E|²}` of the local
operator algebra `𝔚(S, Λ)` of [LP1, §7.1]: they are integral operators with the continuous
kernel `k(A', A) = e^{i⟪δ, A'⟫} (𝓕⁻ g)(A' - A)`, `g` the product symbol.

## Main results

* `mulL_charField_toLp`, `inner_toLp_mulL_charField`: modulations of Schwartz functions.
* `fourierMultiplier_mul_mulL_charField_mul`: the heat sandwich of a modulated multiplier is the
  modulation of the multiplier of `h(· + v) u h` (the Weyl rule).
* `inner_toLp_sandwich_toLp`: its kernel, `e^{2πi⟪v, x⟫} (𝓕⁻ g)(x - y)`, for integrable `g`.
* `EuclideanSpace.integral_fourierChar_gaussianSymbol`: with the `2π` scaling, the inverse
  Fourier transform of the Gaussian symbol `exp(-(2πξ)ᵀ B (2πξ) + Lᵀ (2πξ))` on `EuclideanSpace ℝ ι`
  is `Matrix.gaussianKernel B L`.
* `inner_toLp_heat_mul_weyl_mul_heat_toLp` ([LP1, eq:diag-regularized-kernel]): for the heat
  symbol `e^{-s|E|²}`, a normal-form term `e^{i⟪δ, A⟫} c e^{-⟪E, QE⟫ + ⟪λ, E⟫} Υ₀` (`Q ≥ 0`) has
  the regularized kernel
  `k(A', A) = e^{i⟪δ, A'⟫} c e^{-s|δ|²} gaussianKernel (2sI + Q) (λ - 2sδ) (A' - A) Υ₀`,
  which `Matrix.gaussianKernel_half_smul` writes with `Q_s = 4sI + 2Q`, `λ_s = λ - 2sδ`.
* `heatSymbol`, `EuclideanSpace.scaledGaussian`, `heat_mul_scaledGaussian_mul_heat`: the heat
  symbol, the Gaussian of the electric field, and the product symbol of the sandwich.
* `translate_mulL_charField`, `translate_fourierMultiplier`,
  `mulL_const_translate_mulL_charField_fourierMultiplier` (operator-level gauge covariance,
  [LP1, §7.1]): a Fock operator `U` with `U g(ξ) = 𝐞 ⟪v, t⟫ g(ξ) U` makes the gauge
  transformation `U τ_t` commute with `𝐞_v M_g`.
* `regularizedKernel_add_add` (gauge covariance of the kernel, [LP1, eq:diag-kernel-conditions]):
  `k(A' + t, A + t) = e^{i⟪δ, t⟫} k(A', A)`; with the charge condition `d*δ = q z` and a Fock
  operator `Υ₀` of charge `z` this is `u(a)⁻¹ k(A' + da, A + da) u(a) = k(A', A)`.
* `EuclideanSpace.integrable_gaussianKernel`,
  `EuclideanSpace.integral_gaussianKernel_neg_mul_fourierChar` (Fourier inversion of the Gaussian
  symbol), `regularizedDensity`, `regularizedKernel_eq`: the
  regularized kernel is `k(A', A) = e^{i⟪δ, A'⟫} κ(A - A') Υ₀` with an integrable density `κ`.
* `EuclideanSpace.gaussianKernel_convolution`,
  `EuclideanSpace.gaussianKernel_mul_fourierChar_convolution`: Gaussian convolution adds the
  quadratic and linear parameters and retains a common Fourier character. The positive definite
  matrices need not commute.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §7.1 (eq:diag-operator-normal-form, eq:diag-operator-rules) and §7.2
  (eq:diag-kernel-conditions, eq:diag-regularized-kernel).
-/

@[expose] public section

open MeasureTheory SchwartzMap Complex BoundedContinuousFunction FourierTransform
open scoped ENNReal RealInnerProductSpace ComplexInnerProductSpace Real

noncomputable section

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem hasTemperateGrowth_fourierChar_inner (v : V) :
    (fun x : V ↦ ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ)).HasTemperateGrowth := by
  have h : (fun x : V ↦ ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ)) =
      (fun t : ℝ ↦ cexp (t * I)) ∘ (fun x ↦ 2 * π * ⟪v, x⟫) := by
    funext x
    simp [Real.fourierChar_apply]
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((Function.HasTemperateGrowth.const (2 * π)).mul (Function.hasTemperateGrowth_inner_right v))

theorem conj_fourierChar_neg (t : ℝ) :
    (starRingEnd ℂ) ((Real.fourierChar (-t) : Circle) : ℂ) = Real.fourierChar t := by
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

omit [CompleteSpace F] in
/-- **Modulation of a Schwartz function**: `mulL (charField v)` maps `φ` to
`x ↦ 𝐞 ⟪v, x⟫ • φ x`. -/
theorem mulL_charField_toLp (v : V) (φ : 𝓢(V, F)) :
    mulL 2 volume (charField F v) (φ.toLp 2) =
      (smulLeftCLM F (fun x : V ↦ ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ)) φ).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL (charField F v) (φ.toLp 2), φ.coeFn_toLp 2,
    (smulLeftCLM F (fun x : V ↦ ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ)) φ).coeFn_toLp 2]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner v),
    charField_apply]
  rfl

omit [CompleteSpace F] in
/-- The adjoint of a modulation on a Schwartz function: `⟪φ, 𝐞_v f⟫ = ⟪𝐞_{-v} φ, f⟫`. -/
theorem inner_toLp_mulL_charField (v : V) (φ : 𝓢(V, F)) (f : Lp (α := V) F 2) :
    ⟪φ.toLp 2, mulL 2 volume (charField F v) f⟫ =
      ⟪(smulLeftCLM F (fun x : V ↦ ((Real.fourierChar ⟪-v, x⟫ : Circle) : ℂ)) φ).toLp 2, f⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL (charField F v) f, φ.coeFn_toLp 2,
    (smulLeftCLM F (fun x : V ↦ ((Real.fourierChar ⟪-v, x⟫ : Circle) : ℂ)) φ).coeFn_toLp 2]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner (-v)),
    charField_apply, inner_smul_left, inner_neg_left, conj_fourierChar_neg]
  simp [inner_smul_right]

/-- **The kernel of a modulated multiplier**: for integrable `g` and Schwartz `φ, ψ`,
`⟪φ, 𝐞_v 𝓕⁻ M_g 𝓕 ψ⟫ = ∫ x, ⟪φ x, 𝐞 ⟪v, x⟫ • ∫ y, (𝓕⁻ g)(x - y) (ψ y)⟫`. -/
theorem inner_toLp_mulL_charField_fourierMultiplier_toLp (v : V) (g : V →ᵇ (F →L[ℂ] F))
    (hg : Integrable (⇑g)) (φ ψ : 𝓢(V, F)) :
    ⟪φ.toLp 2, mulL 2 volume (charField F v) (fourierMultiplierStarAlgHom F g (ψ.toLp 2))⟫ =
      ∫ x, ⟪φ x, ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ) • ∫ y, 𝓕⁻ (⇑g) (x - y) (ψ y)⟫ := by
  rw [inner_toLp_mulL_charField, inner_toLp_fourierMultiplier_toLp g hg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner (-v)), inner_smul_left,
    inner_neg_left, conj_fourierChar_neg, inner_smul_right]

/-- **The heat sandwich of a modulated multiplier** (the Weyl rule):
`M_h (𝐞_v M_u) M_h = 𝐞_v M_{h(· + v) u h}`. -/
theorem fourierMultiplier_mul_mulL_charField_mul (h u : V →ᵇ (F →L[ℂ] F)) (v : V) :
    fourierMultiplierStarAlgHom F h *
        (mulL 2 volume (charField F v) * fourierMultiplierStarAlgHom F u) *
        fourierMultiplierStarAlgHom F h =
      mulL 2 volume (charField F v) *
        fourierMultiplierStarAlgHom F (h.compContinuous (ContinuousMap.addRight v) * u * h) := by
  rw [← mul_assoc, fourierMultiplier_mul_mulL_charField]
  simp only [map_mul, mul_assoc]

/-- **The kernel of the heat sandwich**: for an integrable product symbol
`g = h(· + v) u h`, the operator `M_h (𝐞_v M_u) M_h` has the kernel
`(x, y) ↦ 𝐞 ⟪v, x⟫ • (𝓕⁻ g)(x - y)`. -/
theorem inner_toLp_sandwich_toLp (h u g : V →ᵇ (F →L[ℂ] F)) (v : V)
    (hg : h.compContinuous (ContinuousMap.addRight v) * u * h = g) (hgi : Integrable (⇑g))
    (φ ψ : 𝓢(V, F)) :
    ⟪φ.toLp 2 (volume : Measure V), fourierMultiplierStarAlgHom F h (mulL 2 (volume : Measure V)
        (charField F v) (fourierMultiplierStarAlgHom F u (fourierMultiplierStarAlgHom F h
          (ψ.toLp 2 (volume : Measure V)))))⟫ =
      ∫ x, ⟪φ x, ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ) • ∫ y, 𝓕⁻ (⇑g) (x - y) (ψ y)⟫ := by
  have h₁ : fourierMultiplierStarAlgHom F h (mulL 2 (volume : Measure V) (charField F v)
        (fourierMultiplierStarAlgHom F u
          (fourierMultiplierStarAlgHom F h (ψ.toLp 2 (volume : Measure V))))) =
      mulL 2 (volume : Measure V) (charField F v)
        (fourierMultiplierStarAlgHom F g (ψ.toLp 2 (volume : Measure V))) := by
    have := DFunLike.congr_fun (fourierMultiplier_mul_mulL_charField_mul h u v)
      (ψ.toLp 2 (volume : Measure V))
    rw [hg] at this
    exact this
  rw [h₁]
  exact inner_toLp_mulL_charField_fourierMultiplier_toLp v g hgi φ ψ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace F] in
theorem charField_compContinuous_addRight (v t : V) :
    (charField F v).compContinuous (ContinuousMap.addRight t) =
      ((Real.fourierChar ⟪v, t⟫ : Circle) : ℂ) • charField F v := by
  ext1 x
  rw [smul_apply, compContinuous_apply, ContinuousMap.coe_addRight,
    charField_apply, charField_apply, smul_smul, inner_add_right, AddChar.map_add_eq_mul,
    Circle.coe_mul, mul_comm]

theorem fourierChar_neg_mul_fourierChar (a : ℝ) :
    ((Real.fourierChar (-a) : Circle) : ℂ) * ((Real.fourierChar a : Circle) : ℂ) = 1 := by
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one,
    Circle.coe_one]

omit [CompleteSpace F] in
/-- **Translations and modulations** (the Weyl relation):
`τ_t (𝐞_v f) = 𝐞(-⟪v, t⟫) 𝐞_v (τ_t f)`. -/
theorem translate_mulL_charField (t v : V) (f : Lp (α := V) F 2) :
    translate F t (mulL 2 (volume : Measure V) (charField F v) f) =
      ((Real.fourierChar (-⟪v, t⟫) : Circle) : ℂ) •
        mulL 2 (volume : Measure V) (charField F v) (translate F t f) := by
  have h := mulL_translate (charField F v) t f
  rw [charField_compContinuous_addRight, mulL_smul, _root_.smul_apply, map_smul] at h
  rw [h, smul_smul, fourierChar_neg_mul_fourierChar, one_smul]

/-- **Translations commute with Fourier multipliers.** -/
theorem translate_fourierMultiplier (t : V) (g : V →ᵇ (F →L[ℂ] F)) (f : Lp (α := V) F 2) :
    translate F t (fourierMultiplierStarAlgHom F g f) =
      fourierMultiplierStarAlgHom F g (translate F t f) := by
  have h : translate F t * fourierMultiplierStarAlgHom F g = fourierMultiplierStarAlgHom F g *
    translate F t := by
    rw [translate_eq_fourierMultiplier, ← map_mul, ← map_mul]
    congr 1
    ext1 ξ
    simp only [mul_apply, charField_apply, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one]
  exact DFunLike.congr_fun h f

omit [CompleteSpace F] in
/-- A constant operator commutes with the modulations. -/
theorem mulL_const_mulL_charField (U : F →L[ℂ] F) (v : V) (f : Lp (α := V) F 2) :
    mulL 2 (volume : Measure V) (const V U) (mulL 2 (volume : Measure V) (charField F v) f) =
      mulL 2 (volume : Measure V) (charField F v) (mulL 2 (volume : Measure V) (const V U) f) := by
  have h : const V U * charField F v = charField F v * const V U := by
    ext1 x
    simp only [mul_apply, const_apply, charField_apply, mul_smul_comm,
      mul_one, smul_mul_assoc, one_mul]
  have := DFunLike.congr_fun (congrArg (mulL 2 (volume : Measure V)) h) f
  rwa [mulL_mul, mulL_mul] at this

/-- A constant operator intertwining the symbol with a phase, `U g(ξ) = c g(ξ) U`, intertwines
the multiplier: `U M_g f = c M_g (U f)`. -/
theorem mulL_const_fourierMultiplier (U : F →L[ℂ] F) (c : ℂ) (g : V →ᵇ (F →L[ℂ] F))
    (hg : ∀ ξ, U * g ξ = c • (g ξ * U)) (f : Lp (α := V) F 2) :
    mulL 2 (volume : Measure V) (const V U) (fourierMultiplierStarAlgHom F g f) =
      c • fourierMultiplierStarAlgHom F g (mulL 2 (volume : Measure V) (const V U) f) := by
  have h : const V U * g = c • (g * const V U) := by
    ext1 ξ
    simp only [mul_apply, const_apply,
      smul_apply, hg]
  have := DFunLike.congr_fun (congrArg (fourierMultiplierStarAlgHom F) h) f
  rw [map_mul, map_smul, map_mul, fourierMultiplier_const] at this
  exact this

/-- **Operator-level gauge covariance** ([LP1, §7.1]: every `X ∈ 𝔚(S, Λ)` commutes with the
local gauge transformations `Φ(A) ↦ u(a) Φ(A - d a)`): if the constant operator `U` (the Fock
unitary `u(a)`) intertwines the symbol with the phase of the translation,
`U g(ξ) = 𝐞 ⟪v, t⟫ g(ξ) U` (the charge condition `d*δ = q z` with `t = d a`), then
`U τ_t` commutes with the modulated multiplier `𝐞_v M_g`. -/
theorem mulL_const_translate_mulL_charField_fourierMultiplier (U : F →L[ℂ] F) (t v : V)
    (g : V →ᵇ (F →L[ℂ] F))
    (hg : ∀ ξ, U * g ξ = ((Real.fourierChar ⟪v, t⟫ : Circle) : ℂ) • (g ξ * U))
    (f : Lp (α := V) F 2) :
    mulL 2 (volume : Measure V) (const V U) (translate F t
        (mulL 2 (volume : Measure V) (charField F v) (fourierMultiplierStarAlgHom F g f))) =
      mulL 2 (volume : Measure V) (charField F v) (fourierMultiplierStarAlgHom F g
        (mulL 2 (volume : Measure V) (const V U) (translate F t f))) := by
  rw [translate_mulL_charField, map_smul, mulL_const_mulL_charField, translate_fourierMultiplier,
    mulL_const_fourierMultiplier U _ g hg, map_smul, smul_smul, fourierChar_neg_mul_fourierChar,
    one_smul]

variable (F) in
/-- **The heat symbol** `e^{-s|E|²}`: the multiplier `ξ ↦ e^{-s ‖2π ξ‖²}` in Mathlib's normalization
of the Fourier transform. -/
def heatSymbol (s : ℝ) (hs : 0 ≤ s) : V →ᵇ (F →L[ℂ] F) :=
  ofNormedAddCommGroup (fun ξ ↦ ((Real.exp (-s * ‖(2 * π) • ξ‖ ^ 2) : ℝ) : ℂ) • (1 : F →L[ℂ] F))
    (by fun_prop) ‖(1 : F →L[ℂ] F)‖ fun ξ ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have := sq_nonneg ‖(2 * π) • ξ‖
      nlinarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace F] in
theorem heatSymbol_apply (s : ℝ) (hs : 0 ≤ s) (ξ : V) :
    heatSymbol F s hs ξ = ((Real.exp (-s * ‖(2 * π) • ξ‖ ^ 2) : ℝ) : ℂ) • (1 : F →L[ℂ] F) :=
  rfl

end MeasureTheory.Lp

namespace EuclideanSpace

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Gaussian function of the electric field**, `e^{-⟪E, B E⟫ + ⟪L, E⟫}` at `E = 2π ξ`. -/
def scaledGaussian (B : Matrix ι ι ℝ) (L : ι → ℂ) (ξ : EuclideanSpace ℝ ι) : ℂ :=
  cexp (-(((((2 * π) • ξ.ofLp) ⬝ᵥ B *ᵥ ((2 * π) • ξ.ofLp) : ℝ)) : ℂ) +
    L ⬝ᵥ (ofReal ∘ ((2 * π) • ξ.ofLp)))

omit [DecidableEq ι] in
theorem norm_sq_eq_dotProduct (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

omit [DecidableEq ι] in
/-- The Gaussian of the electric field is integrable for positive definite `B`. -/
theorem integrable_scaledGaussian {B : Matrix ι ι ℝ} (hB : B.PosDef) (L : ι → ℂ) :
    Integrable (scaledGaussian B L) := by
  set A : Matrix ι ι ℂ := ((2 : ℝ) • B).map ofReal
  have hre : (A.map re).PosDef := by
    have : A.map re = (2 : ℝ) • B := by ext i j; simp [A]
    rw [this]
    exact hB.smul (α := ℝ) two_pos
  have h0 := Matrix.integrable_cexp_neg_half_dotProduct_mulVec_add_dotProduct hre L
  have h1 : Integrable fun x : ι → ℝ ↦
      cexp (-(1 / 2) * ((ofReal ∘ ((2 * π) • x)) ⬝ᵥ A *ᵥ (ofReal ∘ ((2 * π) • x))) +
        L ⬝ᵥ (ofReal ∘ ((2 * π) • x))) := h0.comp_smul (R := 2 * π) (by positivity)
  have h2 := (PiLp.volume_preserving_ofLp ι).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding |>.2 h1
  refine h2.congr (ae_of_all _ fun ξ ↦ ?_)
  simp only [Function.comp_apply, scaledGaussian]
  congr 1
  rw [Matrix.ofReal_comp_dotProduct_mulVec]
  have him : A.map im = 0 := by ext i j; simp [A]
  have hre' : A.map re = (2 : ℝ) • B := by ext i j; simp [A]
  rw [hre', him]
  simp only [Matrix.zero_mulVec, dotProduct_zero, ofReal_zero, zero_mul, add_zero,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

/-- **The inverse Fourier transform of the Gaussian of the electric field**: with the `2π`
scaling, `∫ 𝐞 ⟪ξ, w⟫ e^{-(2πξ)ᵀ B (2πξ) + Lᵀ (2πξ)} dξ = gaussianKernel B L w`. -/
theorem integral_fourierChar_mul_scaledGaussian {B : Matrix ι ι ℝ} (hB : B.PosDef) (L : ι → ℂ)
    (w : EuclideanSpace ℝ ι) :
    ∫ ξ : EuclideanSpace ℝ ι, ((Real.fourierChar ⟪ξ, w⟫ : Circle) : ℂ) * scaledGaussian B L ξ =
      Matrix.gaussianKernel B L w.ofLp := by
  set f : EuclideanSpace ℝ ι → ℂ := fun η ↦ cexp (((η.ofLp ⬝ᵥ w.ofLp : ℝ) : ℂ) * I +
    (-((η.ofLp ⬝ᵥ B *ᵥ η.ofLp : ℝ) : ℂ) + L ⬝ᵥ (ofReal ∘ η.ofLp)))
  have hcomp : ∀ ξ : EuclideanSpace ℝ ι,
      ((Real.fourierChar ⟪ξ, w⟫ : Circle) : ℂ) * scaledGaussian B L ξ = f ((2 * π) • ξ) := by
    intro ξ
    simp only [f, scaledGaussian, WithLp.ofLp_smul, Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm w.ofLp ξ.ofLp]
    simp only [smul_dotProduct, smul_eq_mul]
  simp_rw [hcomp]
  rw [MeasureTheory.Measure.integral_comp_smul, finrank_euclideanSpace,
    ← (PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding,
    ← Matrix.integral_gaussianSymbol hB L w.ofLp]
  rw [abs_of_pos (by positivity), ← inv_pow]

theorem continuous_gaussianKernel (B : Matrix ι ι ℝ) (L : ι → ℂ) :
    Continuous fun x : EuclideanSpace ℝ ι ↦ gaussianKernel B L x.ofLp := by
  unfold gaussianKernel
  fun_prop

/-- **The Gaussian kernel is integrable** (`Matrix.norm_gaussianKernel_le`). -/
theorem integrable_gaussianKernel {B : Matrix ι ι ℝ} (hB : B.PosDef) (L : ι → ℂ) :
    Integrable fun x : EuclideanSpace ℝ ι ↦ gaussianKernel B L x.ofLp := by
  obtain ⟨C, hC⟩ := norm_gaussianKernel_le hB L
  set K := 1 + ∑ i, ∑ j, |B i j| with hK
  have hK0 : 0 < 8 * K := by positivity
  have hb : 0 < ((1 / (8 * K) : ℝ) : ℂ).re := by
    rw [ofReal_re]
    positivity
  have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0
    (0 : EuclideanSpace ℝ ι)).norm.const_mul C
  refine hg.mono' (continuous_gaussianKernel B L).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  refine (hC x.ofLp).trans (le_of_eq ?_)
  rw [Complex.norm_exp, ← norm_sq_eq_dotProduct]
  congr 2
  simp only [zero_mul, add_zero, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero]
  rw [← ofReal_pow, ofReal_re]
  ring

/-- **Fourier inversion of the Gaussian symbol**: the Gaussian kernel at `-t` is the density of
the Gaussian symbol, `∫ k(-t) 𝐞 ⟪t, ξ⟫ dt = exp(-(2πξ)ᵀ B (2πξ) + Lᵀ (2πξ))`. -/
theorem integral_gaussianKernel_neg_mul_fourierChar {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (L : ι → ℂ) (ξ : EuclideanSpace ℝ ι) :
    ∫ t : EuclideanSpace ℝ ι, gaussianKernel B L (-t).ofLp *
      ((Real.fourierChar ⟪t, ξ⟫ : Circle) : ℂ) = scaledGaussian B L ξ := by
  set f := scaledGaussian B L
  have hf : Integrable f := integrable_scaledGaussian hB L
  have hfc : Continuous f := by
    change Continuous (scaledGaussian B L)
    unfold scaledGaussian
    fun_prop
  have hinv : 𝓕⁻ f = fun w ↦ gaussianKernel B L w.ofLp := by
    funext w
    rw [Real.fourierInv_eq, ← integral_fourierChar_mul_scaledGaussian hB L w]
    rfl
  have hF : Integrable (𝓕 f) := by
    have h : 𝓕 f = fun w ↦ gaussianKernel B L (-w).ofLp := by
      funext w
      rw [← neg_neg w, ← Real.fourierInv_eq_fourier_neg, hinv, neg_neg]
    rw [h]
    exact (integrable_gaussianKernel hB L).comp_neg
  have h := congrFun (hfc.fourier_fourierInv_eq hf hF) ξ
  rw [hinv, Real.fourier_eq] at h
  rw [← h, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [neg_neg, inner_neg_left, Circle.smul_def, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
/-- Gaussian symbols multiply by adding their quadratic and linear parameters. -/
theorem scaledGaussian_add (B C : Matrix ι ι ℝ) (L M : ι → ℂ)
    (ξ : EuclideanSpace ℝ ι) :
    scaledGaussian (B + C) (L + M) ξ = scaledGaussian B L ξ * scaledGaussian C M ξ := by
  simp only [scaledGaussian, Matrix.add_mulVec, dotProduct_add, add_dotProduct,
    Complex.ofReal_add, neg_add]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The Fourier transform of the Gaussian kernel is its Gaussian multiplier symbol. -/
theorem fourier_gaussianKernel {B : Matrix ι ι ℝ} (hB : B.PosDef) (L : ι → ℂ) :
    𝓕 (fun x : EuclideanSpace ℝ ι ↦ gaussianKernel B L x.ofLp) = scaledGaussian B L := by
  funext ξ
  rw [Real.fourier_eq, ← integral_neg_eq_self]
  simpa only [inner_neg_left, neg_neg, Circle.smul_def, smul_eq_mul, mul_comm] using
    integral_gaussianKernel_neg_mul_fourierChar hB L ξ

open scoped Convolution in
/-- Convolution adds the quadratic and linear parameters of nondegenerate Gaussian kernels.
The matrices need not commute; the linear parameters may be complex. -/
theorem gaussianKernel_convolution {B C : Matrix ι ι ℝ} (hB : B.PosDef) (hC : C.PosDef)
    (L M : ι → ℂ) :
    (fun x : EuclideanSpace ℝ ι ↦ gaussianKernel B L x.ofLp) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : EuclideanSpace ℝ ι ↦ gaussianKernel C M x.ofLp) =
      fun x ↦ gaussianKernel (B + C) (L + M) x.ofLp := by
  let f := fun x : EuclideanSpace ℝ ι ↦ gaussianKernel B L x.ofLp
  let g := fun x : EuclideanSpace ℝ ι ↦ gaussianKernel C M x.ofLp
  have hf : Integrable f := integrable_gaussianKernel hB L
  have hg : Integrable g := integrable_gaussianKernel hC M
  have hF : 𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) = scaledGaussian (B + C) (L + M) := by
    funext ξ
    rw [Real.fourier_mul_convolution_eq hf hg, fourier_gaussianKernel hB L,
      fourier_gaussianKernel hC M, scaledGaussian_add]
  obtain ⟨D, hD⟩ := Matrix.norm_gaussianKernel_le hC M
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (by simpa using hD 0)
  have hbg : BddAbove (Set.range fun x ↦ ‖g x‖) := by
    refine ⟨D, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine (hD x.ofLp).trans ?_
    have hsq : 0 ≤ x.ofLp ⬝ᵥ x.ofLp :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have he : Real.exp (-(x.ofLp ⬝ᵥ x.ofLp) /
        (8 * (1 + ∑ i, ∑ j, |C i j|))) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hsq) (by positivity))
    exact (mul_le_mul_of_nonneg_left he hD0).trans_eq (mul_one D)
  have hc : Continuous (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) :=
    BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
      hbg hf (continuous_gaussianKernel C M)
  have hi : Integrable (𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g)) := by
    rw [hF]
    exact integrable_scaledGaussian (hB.add hC) (L + M)
  rw [← hc.fourierInv_fourier_eq
    (Integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf hg) hi, hF]
  funext x
  rw [Real.fourierInv_eq, ← integral_fourierChar_mul_scaledGaussian (hB.add hC) (L + M) x]
  rfl

open scoped Convolution in
/-- A common Fourier character is retained when Gaussian kernels are convolved. In particular,
this is the semigroup law for the covering densities with a fixed Bloch twist. -/
theorem gaussianKernel_mul_fourierChar_convolution {B C : Matrix ι ι ℝ}
    (hB : B.PosDef) (hC : C.PosDef) (L M : ι → ℂ) (ξ : EuclideanSpace ℝ ι) :
    (fun x : EuclideanSpace ℝ ι ↦ gaussianKernel B L x.ofLp *
        ((Real.fourierChar ⟪x, ξ⟫ : Circle) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (fun x : EuclideanSpace ℝ ι ↦ gaussianKernel C M x.ofLp *
        ((Real.fourierChar ⟪x, ξ⟫ : Circle) : ℂ)) =
      fun x ↦ gaussianKernel (B + C) (L + M) x.ofLp *
        ((Real.fourierChar ⟪x, ξ⟫ : Circle) : ℂ) := by
  let c : AddChar (EuclideanSpace ℝ ι) ℂ := Circle.coeHom.compAddChar
    (Real.fourierChar.compAddMonoidHom (innerSL ℝ ξ).toLinearMap.toAddMonoidHom)
  have hc (x : EuclideanSpace ℝ ι) : c x = ((Real.fourierChar ⟪x, ξ⟫ : Circle) : ℂ) := by
    change ((Real.fourierChar ⟪ξ, x⟫ : Circle) : ℂ) = _
    rw [real_inner_comm]
  have h := c.mul_convolution_mul
    (fun x ↦ gaussianKernel B L x.ofLp) (fun x ↦ gaussianKernel C M x.ofLp) volume
  rw [gaussianKernel_convolution hB hC L M] at h
  simpa only [hc, mul_comm] using h

end EuclideanSpace

namespace MeasureTheory.Lp

open Matrix EuclideanSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The regularized kernel** of the normal-form term `e^{i⟪δ, A⟫} c e^{-⟪E, QE⟫ + ⟪λ, E⟫} Υ₀`
sandwiched between `e^{-s|E|²}` ([LP1, eq:diag-regularized-kernel]):
`k(A', A) = e^{i⟪δ, A'⟫} c e^{-s|δ|²} gaussianKernel (2sI + Q) (λ - 2sδ) (A' - A) Υ₀`. -/
def regularizedKernel (s : ℝ) (Q : Matrix ι ι ℝ) (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι)
    (Υ₀ : F →L[ℂ] F) (x y : EuclideanSpace ℝ ι) : F →L[ℂ] F :=
  (cexp ((⟪δ, x⟫ : ℂ) * I) * c * (Real.exp (-s * ‖δ‖ ^ 2) : ℂ) *
    gaussianKernel ((2 * s) • 1 + Q) (lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp)) (x - y).ofLp) • Υ₀

omit [CompleteSpace F] in
/-- **Gauge covariance of the regularized kernel** ([LP1, eq:diag-kernel-conditions]): a common
translation of both arguments multiplies the kernel by the phase `e^{i⟪δ, t⟫}`. With
`t = d a`, the charge condition `d*δ = q z` and a Fock operator `Υ₀` of charge `z` this is
`u(a)⁻¹ k(A' + da, A + da) u(a) = k(A', A)`. -/
theorem regularizedKernel_add_add (s : ℝ) (Q : Matrix ι ι ℝ) (lam : ι → ℂ) (c : ℂ)
    (δ : EuclideanSpace ℝ ι) (Υ₀ : F →L[ℂ] F) (x y t : EuclideanSpace ℝ ι) :
    regularizedKernel s Q lam c δ Υ₀ (x + t) (y + t) =
      cexp ((⟪δ, t⟫ : ℂ) * I) • regularizedKernel s Q lam c δ Υ₀ x y := by
  simp only [regularizedKernel, add_sub_add_right_eq_sub, inner_add_right, ofReal_add, add_mul,
    Complex.exp_add, smul_smul]
  congr 1
  ring

/-- **The product symbol of the heat sandwich**: `e^{-s|E + δ|²} e^{-⟪E, QE⟫ + ⟪λ, E⟫} e^{-s|E|²}
= e^{-s|δ|²} e^{-⟪E, (2sI + Q) E⟫ + ⟪λ - 2sδ, E⟫}` at `E = 2πξ`. -/
theorem heat_mul_scaledGaussian_mul_heat (s : ℝ) (Q : Matrix ι ι ℝ) (lam : ι → ℂ)
    (δ ξ : EuclideanSpace ℝ ι) :
    ((Real.exp (-s * ‖(2 * π) • (ξ + (2 * π)⁻¹ • δ)‖ ^ 2) : ℝ) : ℂ) * scaledGaussian Q lam ξ *
        ((Real.exp (-s * ‖(2 * π) • ξ‖ ^ 2) : ℝ) : ℂ) =
      ((Real.exp (-s * ‖δ‖ ^ 2) : ℝ) : ℂ) *
        scaledGaussian ((2 * s) • 1 + Q) (lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp)) ξ := by
  have hsum : (2 * π) • (ξ + (2 * π)⁻¹ • δ) = (2 * π) • ξ + δ := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [hsum, norm_sq_eq_dotProduct, norm_sq_eq_dotProduct, norm_sq_eq_dotProduct]
  simp only [scaledGaussian, ofReal_exp, ← Complex.exp_add]
  congr 1
  set η := (2 * π) • ξ.ofLp
  set d := δ.ofLp
  have h1 : ((2 * π) • ξ + δ).ofLp = η + d := by simp [η, d]
  have h2 : ((2 * π) • ξ).ofLp = η := by simp [η]
  rw [h1, h2]
  simp only [add_dotProduct, dotProduct_add, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_dotProduct, smul_dotProduct, Matrix.ofReal_comp_dotProduct,
    dotProduct_comm d η]
  push_cast
  ring

omit [CompleteSpace F] in
/-- **The product symbol of the heat sandwich of a normal-form term**: for
`u ξ = c e^{-⟪E, QE⟫ + ⟪λ, E⟫} Υ₀` at `E = 2πξ`,
`e^{-s|E + δ|²} u e^{-s|E|²} = c e^{-s|δ|²} e^{-⟪E, (2sI + Q) E⟫ + ⟪λ - 2sδ, E⟫} Υ₀`. -/
theorem heatSymbol_compContinuous_mul_mul_heatSymbol_apply {s : ℝ} (hs : 0 ≤ s)
    (Q : Matrix ι ι ℝ) (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι) (Υ₀ : F →L[ℂ] F)
    {u : EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F)} (hu : ∀ ξ, u ξ = (c * scaledGaussian Q lam ξ) • Υ₀)
    (ξ : EuclideanSpace ℝ ι) :
    ((heatSymbol F s hs).compContinuous (ContinuousMap.addRight ((2 * π)⁻¹ • δ)) * u *
        heatSymbol F s hs : EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F)) ξ =
      (c * ((Real.exp (-s * ‖δ‖ ^ 2) : ℝ) : ℂ) * scaledGaussian ((2 * s) • 1 + Q)
        (lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp)) ξ) • Υ₀ := by
  have h := heat_mul_scaledGaussian_mul_heat s Q lam δ ξ
  simp only [mul_apply, compContinuous_apply,
    ContinuousMap.coe_addRight, heatSymbol_apply, hu]
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, smul_smul]
  congr 1
  rw [mul_assoc c, ← h]
  ring

omit [DecidableEq ι] in
/-- The inverse Fourier transform of a scalar function times a constant operator. -/
theorem fourierInv_smul_const {f : EuclideanSpace ℝ ι → ℂ} (Υ₀ : F →L[ℂ] F)
    (w : EuclideanSpace ℝ ι) :
    𝓕⁻ (fun ξ ↦ f ξ • Υ₀) w = (∫ ξ, ((Real.fourierChar ⟪ξ, w⟫ : Circle) : ℂ) * f ξ) • Υ₀ := by
  rw [Real.fourierInv_eq]
  have h : ∀ ξ, (Real.fourierChar ⟪ξ, w⟫ : Circle) • (f ξ • Υ₀) =
      (((Real.fourierChar ⟪ξ, w⟫ : Circle) : ℂ) * f ξ) • Υ₀ := fun ξ ↦ by
    rw [Circle.smul_def, smul_smul]
  simp_rw [h]
  exact integral_smul_const _ _

/-- **[LP1, eq:diag-regularized-kernel]: the kernel of `e^{-s|E|²} X e^{-s|E|²}`** for a
normal-form term `X = e^{i⟪δ, A⟫} c e^{-⟪E, QE⟫ + ⟪λ, E⟫} Υ₀` with `Q ≥ 0`, `s > 0`, on
`L²(EuclideanSpace ℝ ι, F)`: for Schwartz `φ, ψ`,
`⟪φ, e^{-s|E|²} X e^{-s|E|²} ψ⟫ = ∫ x, ⟪φ x, ∫ y, k(x, y) (ψ y)⟫` with
`k = regularizedKernel s Q λ c δ Υ₀`. The symbol `u` of `Υ(E)` is any bounded continuous field
equal to `c e^{-⟪E, QE⟫ + ⟪λ, E⟫} Υ₀` (bounded exactly when `Re λ` lies in the range of `Q`, the
class `𝔄(S)` of [LP1, §7.1]). -/
theorem inner_toLp_heat_mul_weyl_mul_heat_toLp {s : ℝ} (hs : 0 < s) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι) (Υ₀ : F →L[ℂ] F)
    (u : EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F)) (hu : ∀ ξ, u ξ = (c * scaledGaussian Q lam ξ) • Υ₀)
    (φ ψ : 𝓢(EuclideanSpace ℝ ι, F)) :
    ⟪φ.toLp 2 (volume : Measure (EuclideanSpace ℝ ι)),
        fourierMultiplierStarAlgHom F (heatSymbol F s hs.le)
        (mulL 2 (volume : Measure (EuclideanSpace ℝ ι)) (charField F ((2 * π)⁻¹ • δ))
          (fourierMultiplierStarAlgHom F u (fourierMultiplierStarAlgHom F (heatSymbol F s hs.le)
            (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ ι))))))⟫ =
      ∫ x, ⟪φ x, ∫ y, regularizedKernel s Q lam c δ Υ₀ x y (ψ y)⟫ := by
  set B : Matrix ι ι ℝ := (2 * s) • 1 + Q
  set L : ι → ℂ := lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp)
  have hB : B.PosDef := (Matrix.PosDef.one.smul (by positivity)).add_posSemidef hQ
  set e : ℂ := c * ((Real.exp (-s * ‖δ‖ ^ 2) : ℝ) : ℂ)
  set g := (heatSymbol F s hs.le).compContinuous (ContinuousMap.addRight ((2 * π)⁻¹ • δ)) * u *
    heatSymbol F s hs.le
  have hgξ : ∀ ξ, g ξ = (e * scaledGaussian B L ξ) • Υ₀ :=
    heatSymbol_compContinuous_mul_mul_heatSymbol_apply hs.le Q lam c δ Υ₀ hu
  have hgi : Integrable (⇑g) := by
    have := ((integrable_scaledGaussian hB L).const_mul e).smul_const Υ₀
    exact this.congr (ae_of_all _ fun ξ ↦ (hgξ ξ).symm)
  rw [inner_toLp_sandwich_toLp _ u g _ rfl hgi φ ψ]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only
  congr 1
  have hFg : ∀ w, 𝓕⁻ (⇑g) w = (e * gaussianKernel B L w.ofLp) • Υ₀ := by
    intro w
    have : (⇑g) = fun ξ ↦ (e * scaledGaussian B L ξ) • Υ₀ := funext hgξ
    rw [this, fourierInv_smul_const]
    congr 1
    simp_rw [mul_left_comm _ e]
    rw [integral_const_mul, integral_fourierChar_mul_scaledGaussian hB]
  have hchar : ((Real.fourierChar ⟪(2 * π)⁻¹ • δ, x⟫ : Circle) : ℂ) = cexp ((⟪δ, x⟫ : ℂ) * I) := by
    rw [Real.fourierChar_apply, real_inner_smul_left]
    congr 1
    push_cast
    field_simp
  rw [hchar, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [hFg, regularizedKernel, _root_.smul_apply, smul_smul]
  congr 1
  ring


omit [CompleteSpace F] in
/-- The heat symbol is the Gaussian symbol of `B = sI`, `L = 0`. -/
theorem heatSymbol_apply_eq_scaledGaussian {s : ℝ} (hs : 0 ≤ s) (ξ : EuclideanSpace ℝ ι) :
    heatSymbol F s hs ξ = (1 * scaledGaussian (s • 1) 0 ξ) • (1 : F →L[ℂ] F) := by
  rw [heatSymbol_apply, one_mul, scaledGaussian, norm_sq_eq_dotProduct]
  congr 1
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    zero_dotProduct, add_zero, WithLp.ofLp_smul, ofReal_exp]
  push_cast
  ring_nf

/-- **The density of the heat sandwich of a normal-form term** `e^{i⟪δ, A⟫} c e^{-⟪E, QE⟫ +
⟪λ, E⟫}` ([LP1, eq:diag-regularized-kernel]):
`κ(t) = c e^{-s|δ|²} gaussianKernel (2sI + Q) (λ - 2sδ) (-t)`, so that
`e^{-s|E|²} X e^{-s|E|²} = e^{i⟪δ, A⟫} ∫ κ(t) e^{i⟪t, E⟫} dt` (`heat_mul_weyl_mul_heat`) and the
regularized kernel is `k(A', A) = e^{i⟪δ, A'⟫} κ(A - A')` (`regularizedKernel_eq`). -/
def regularizedDensity (s : ℝ) (Q : Matrix ι ι ℝ) (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι)
    (t : EuclideanSpace ℝ ι) : ℂ :=
  c * ((Real.exp (-s * ‖δ‖ ^ 2) : ℝ) : ℂ) *
    gaussianKernel ((2 * s) • 1 + Q) (lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp)) (-t).ofLp

omit [CompleteSpace F] in
/-- The regularized kernel is the phase at the upper argument times the regularized density at
the difference: `k(A', A) = e^{i⟪δ, A'⟫} κ(A - A') Υ₀`. -/
theorem regularizedKernel_eq (s : ℝ) (Q : Matrix ι ι ℝ) (lam : ι → ℂ) (c : ℂ)
    (δ : EuclideanSpace ℝ ι) (Υ₀ : F →L[ℂ] F) (x y : EuclideanSpace ℝ ι) :
    regularizedKernel s Q lam c δ Υ₀ x y =
      (cexp ((⟪δ, x⟫ : ℂ) * I) * regularizedDensity s Q lam c δ (y - x)) • Υ₀ := by
  simp only [regularizedKernel, regularizedDensity, neg_sub, mul_assoc]

/-- **The regularized density is integrable.** -/
theorem integrable_regularizedDensity {s : ℝ} (hs : 0 < s) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι) :
    Integrable (regularizedDensity s Q lam c δ) :=
  ((integrable_gaussianKernel ((Matrix.PosDef.one.smul (by positivity)).add_posSemidef hQ)
    _).comp_neg).const_mul _

/-- **Gaussian decay of the regularized density**: `‖κ(t)‖ ≤ C e^{-ε ∑ᵢ tᵢ²}` for some `ε > 0`
(`Matrix.norm_gaussianKernel_le`). -/
theorem exists_norm_regularizedDensity_le {s : ℝ} (hs : 0 < s) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ t : EuclideanSpace ℝ ι,
      ‖regularizedDensity s Q lam c δ t‖ ≤ C * Real.exp (-(ε * ∑ i, t i ^ 2)) := by
  obtain ⟨C, hC⟩ := Matrix.norm_gaussianKernel_le
    ((Matrix.PosDef.one.smul (by positivity : (0 : ℝ) < 2 * s)).add_posSemidef hQ)
    (lam - (2 * s : ℂ) • (Complex.ofReal ∘ δ.ofLp))
  refine ⟨‖c * ((Real.exp (-s * ‖δ‖ ^ 2) : ℝ) : ℂ)‖ * C,
    1 / (8 * (1 + ∑ i, ∑ j, |((2 * s) • (1 : Matrix ι ι ℝ) + Q) i j|)), by positivity, fun t ↦ ?_⟩
  rw [regularizedDensity, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC (-t).ofLp).trans_eq ?_) (norm_nonneg _)
  have h : (-t).ofLp ⬝ᵥ (-t).ofLp = ∑ i, t i ^ 2 := by
    simp only [dotProduct, WithLp.ofLp_neg, Pi.neg_apply, neg_mul_neg, sq]
  rw [h]
  congr 2
  ring

end MeasureTheory.Lp
