/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Gaussian integrals over the fibres of a linear map

Let `‖D x‖²` be a (possibly degenerate) quadratic form on `ι → ℝ` and `T` a linear map with
independent rows, with `ker D ∩ ker T = 0`: the form is positive definite on every fibre
`{x | T x = b}`. The fibre integrals `∫ F (x₀ + z) dν(z)` over `x₀ + ker T`, `T x₀ = b`, `ν` an
additive Haar measure on `ker T`, are the rigorous form of the `δ`-function integrals
`∫ dx δ(b - T x) F(x)` (`Matrix.exists_lintegral_eq_mul_lintegral_lintegral_fiber`).

## Main statements

* `Matrix.integral_fiber_exp_neg_half_smul`: **the Gaussian fibre integral factors through the
  minimiser**,
  `∫ exp (-(1/2) ‖D (x₀ + z)‖²) F (x₀ + z) dν(z) =
    exp (-(1/2) bᵀ E b) ∫ exp (-(1/2) ‖D z‖²) F (H b + z) dν(z)`,
  `E = Matrix.effectiveForm D T`, `H` the constrained minimiser; the base point `x₀` drops out.
* `Matrix.integrable_exp_neg_half_dotProduct_mulVec_ker`,
  `Matrix.integral_exp_neg_half_dotProduct_mulVec_ker_pos`: the normalisation
  `Z = ∫ exp (-(1/2) ‖D z‖²) dν(z)` of the fibre Gaussian is finite and positive.
* `Matrix.exists_lintegral_eq_mul_lintegral_lintegral_fiber`: **Lebesgue measure disintegrates
  along the fibres** of `T`: `∫⁻ f = c ∫⁻ b, ∫⁻ z, f (R b + z) dν(z)` for a right inverse `R`
  of `T`, `0 < c < ∞` (`Matrix.fiberEquiv`: `(b, z) ↦ R b + z` is a linear isomorphism).
* `integrable_exp_neg_mul_norm_sq`: `exp (-a ‖x‖²)` is integrable for every additive Haar measure
  on a finite-dimensional normed space, from `integrable_rpow_neg_one_add_norm_sq` and
  `Real.exp_neg_mul_le_mul_one_add_pow_inv`.

The factorisation is the Pythagorean splitting of the form on the fibre
(`Matrix.dotProduct_mulVec_self_eq_add`) and the translation invariance of `ν`
(`MeasureTheory.integral_add_left_eq_self`); no integrability is needed for it.

Searched: Mathlib at the pin (`map_linearMap_addHaar_eq_smul_addHaar` for maps `E → E` only; no
coarea formula for linear maps, no Gaussian integral over a subspace; `JapaneseBracket` has
polynomial decay only), open Mathlib PRs ("coarea", "Gaussian integral subspace").
-/

@[expose] public section

open MeasureTheory Matrix

section Integrable

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `exp (-a t) ≤ (N max(1, a⁻¹))^N (1 + t)^{-N}` for `t ≥ 0`, `a > 0`, `N ≥ 1`. -/
theorem Real.exp_neg_mul_le_mul_one_add_pow_inv {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) {N : ℕ}
    (hN : 1 ≤ N) :
    Real.exp (-(a * t)) ≤ ((N : ℝ) * max 1 a⁻¹) ^ N * ((1 + t) ^ N)⁻¹ := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have h1 : 1 + t ≤ max 1 a⁻¹ * (N * (1 + a * t / N)) := by
    have : N * (1 + a * t / N) = N + a * t := by field_simp
    rw [this]
    have hm1 : 1 ≤ max 1 a⁻¹ := le_max_left _ _
    have hm2 : a⁻¹ ≤ max 1 a⁻¹ := le_max_right _ _
    have : t ≤ max 1 a⁻¹ * (a * t) := by
      calc t = a⁻¹ * (a * t) := by field_simp
        _ ≤ max 1 a⁻¹ * (a * t) := mul_le_mul_of_nonneg_right hm2 (by positivity)
    nlinarith
  have h2 : (1 + a * t / N) ^ N ≤ Real.exp (a * t) := by
    calc (1 + a * t / N) ^ N ≤ Real.exp (a * t / N) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a * t / N)]) N
      _ = Real.exp (a * t) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hpos : 0 < (1 + t) ^ N := by positivity
  rw [le_mul_inv_iff₀ hpos, Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
  calc (1 + t) ^ N ≤ (max 1 a⁻¹ * (N * (1 + a * t / N))) ^ N := by gcongr
    _ = ((N : ℝ) * max 1 a⁻¹) ^ N * (1 + a * t / N) ^ N := by
        rw [← mul_assoc, mul_comm (max 1 a⁻¹) (N : ℝ), mul_pow]
    _ ≤ ((N : ℝ) * max 1 a⁻¹) ^ N * Real.exp (a * t) := by gcongr

/-- **Gaussian weights are integrable on finite-dimensional spaces**: for every additive Haar
measure `μ` and `a > 0`, `x ↦ exp (-a ‖x‖²)` is `μ`-integrable. -/
theorem integrable_exp_neg_mul_norm_sq (μ : Measure V) [μ.IsAddHaarMeasure] {a : ℝ}
    (ha : 0 < a) : Integrable (fun x : V ↦ Real.exp (-(a * ‖x‖ ^ 2))) μ := by
  set N := Module.finrank ℝ V + 1
  have hN : 1 ≤ N := by omega
  have hint := (integrable_rpow_neg_one_add_norm_sq (E := V) (μ := μ) (r := 2 * N)
    (by simp only [N]; push_cast; linarith)).const_mul (((N : ℝ) * max 1 a⁻¹) ^ N)
  refine hint.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hb := Real.exp_neg_mul_le_mul_one_add_pow_inv ha (sq_nonneg ‖x‖) hN
  convert hb using 2
  rw [show -(2 * (N : ℝ)) / 2 = -(N : ℕ) by ring, Real.rpow_neg (by positivity),
    Real.rpow_natCast]

end Integrable

namespace Matrix

variable {ι κ π : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype π]
  {D : Matrix π ι ℝ} {T : Matrix κ ι ℝ}

/-- **A Gaussian weight integrated over a fibre.** Let `ker D ∩ ker T = 0`, `T` with independent
rows, `ν` a translation invariant measure on `ker T`, and `T x₀ = b`. Then the integral of
`F · exp (-(1/2) ‖D ·‖²)` over the fibre `x₀ + ker T` factors through the minimiser
`H = constrainedMinimizer (Dᵀ D + Tᵀ T)⁻¹ T`:
`∫ exp (-(1/2) ‖D (x₀ + z)‖²) F (x₀ + z) dν(z) =
  exp (-(1/2) bᵀ (effectiveForm D T) b) ∫ exp (-(1/2) ‖D z‖²) F (H b + z) dν(z)`.
The right side does not depend on the base point `x₀` of the fibre. -/
theorem integral_fiber_exp_neg_half_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : Function.Injective T.vecMul) (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0)
    (ν : Measure (LinearMap.ker (Matrix.toLin' T))) [ν.IsAddLeftInvariant] {b : κ → ℝ}
    {x₀ : ι → ℝ} (hx₀ : T *ᵥ x₀ = b) (F : (ι → ℝ) → E) :
    ∫ z, Real.exp (-(1 / 2) * ((D *ᵥ (x₀ + z)) ⬝ᵥ (D *ᵥ (x₀ + z)))) • F (x₀ + z) ∂ν =
      Real.exp (-(1 / 2) * (b ⬝ᵥ effectiveForm D T *ᵥ b)) •
        ∫ z, Real.exp (-(1 / 2) * ((D *ᵥ (z : ι → ℝ)) ⬝ᵥ (D *ᵥ (z : ι → ℝ)))) •
          F (constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T *ᵥ b + z) ∂ν := by
  set H := constrainedMinimizer (Dᵀ * D + Tᵀ * T)⁻¹ T
  have hM := posDef_transpose_mul_add_transpose_mul hDT
  have hHb : T *ᵥ (H *ᵥ b) = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_transpose hT) b
  have hw : x₀ - H *ᵥ b ∈ LinearMap.ker (Matrix.toLin' T) := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, mulVec_sub, hx₀, hHb, sub_self]
  set w : LinearMap.ker (Matrix.toLin' T) := ⟨_, hw⟩
  have hpt : ∀ z : LinearMap.ker (Matrix.toLin' T),
      Real.exp (-(1 / 2) * ((D *ᵥ (x₀ + z)) ⬝ᵥ (D *ᵥ (x₀ + z)))) • F (x₀ + z) =
        Real.exp (-(1 / 2) * (b ⬝ᵥ effectiveForm D T *ᵥ b)) •
          (Real.exp (-(1 / 2) * ((D *ᵥ ((w + z : LinearMap.ker (Matrix.toLin' T)) : ι → ℝ)) ⬝ᵥ
            (D *ᵥ ((w + z : LinearMap.ker (Matrix.toLin' T)) : ι → ℝ)))) •
              F (H *ᵥ b + (w + z : LinearMap.ker (Matrix.toLin' T)))) := fun z ↦ by
    have hxz : T *ᵥ (x₀ + (z : ι → ℝ)) = b := by
      have hz : T *ᵥ (z : ι → ℝ) = 0 := by
        have := z.2; rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
      rw [mulVec_add, hx₀, hz, add_zero]
    have hsplit : x₀ + (z : ι → ℝ) - H *ᵥ b = ((w + z : LinearMap.ker (Matrix.toLin' T)) :
        ι → ℝ) := by
      simp only [w, Submodule.coe_add]
      abel
    have hpyth := dotProduct_mulVec_self_eq_add hT hDT hxz
    simp only [conjTranspose_eq_transpose_of_trivial, star_trivial] at hpyth
    rw [hsplit] at hpyth
    rw [hpyth, smul_smul, ← Real.exp_add]
    congr 2
    · ring
    · simp only [w, Submodule.coe_add]
      abel_nf
  simp_rw [hpt]
  rw [integral_smul]
  congr 1
  exact integral_add_left_eq_self (fun z : LinearMap.ker (Matrix.toLin' T) ↦
    Real.exp (-(1 / 2) * ((D *ᵥ (z : ι → ℝ)) ⬝ᵥ (D *ᵥ (z : ι → ℝ)))) • F (H *ᵥ b + z)) w

omit [Fintype κ] [DecidableEq κ] in
/-- **The Gaussian weight of the fibre is integrable**: if `ker D ∩ ker T = 0`, then
`z ↦ exp (-(1/2) ‖D z‖²)` is integrable on `ker T` for every additive Haar measure. -/
theorem integrable_exp_neg_half_dotProduct_mulVec_ker
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0)
    (ν : Measure (LinearMap.ker (Matrix.toLin' T))) [ν.IsAddHaarMeasure] :
    Integrable (fun z : LinearMap.ker (Matrix.toLin' T) ↦
      Real.exp (-(1 / 2) * ((D *ᵥ (z : ι → ℝ)) ⬝ᵥ (D *ᵥ (z : ι → ℝ))))) ν := by
  set f : LinearMap.ker (Matrix.toLin' T) →ₗ[ℝ] (π → ℝ) :=
    (Matrix.toLin' D).comp (LinearMap.ker (Matrix.toLin' T)).subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hz' : T *ᵥ (z : ι → ℝ) = 0 := by
      have := z.2; rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
    exact Subtype.ext (hDT _ hz hz')
  obtain ⟨C, hC, hanti⟩ := f.exists_antilipschitzWith hf
  have hCpos : (0 : ℝ) < C := hC
  have hbound : ∀ z, ‖z‖ ≤ C * ‖f z‖ := fun z ↦ ZeroHomClass.bound_of_antilipschitz f hanti z
  have hsq : ∀ y : π → ℝ, ‖y‖ ^ 2 ≤ y ⬝ᵥ y := fun y ↦ by
    have hnn : 0 ≤ y ⬝ᵥ y := by simpa using dotProduct_star_self_nonneg y
    have : ‖y‖ ≤ Real.sqrt (y ⬝ᵥ y) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
      rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hnn, sq_abs]
      calc y i ^ 2 = y i * y i := sq _
        _ ≤ y ⬝ᵥ y := by
          rw [dotProduct]
          exact Finset.single_le_sum (f := fun j ↦ y j * y j) (fun j _ ↦ mul_self_nonneg _)
            (Finset.mem_univ i)
    calc ‖y‖ ^ 2 ≤ Real.sqrt (y ⬝ᵥ y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = y ⬝ᵥ y := Real.sq_sqrt hnn
  have ha : 0 < 1 / (2 * (C : ℝ) ^ 2) := by positivity
  refine (integrable_exp_neg_mul_norm_sq ν ha).mono'
    (Continuous.aestronglyMeasurable (by
      have : Continuous fun z : LinearMap.ker (Matrix.toLin' T) ↦ f z :=
        f.continuous_of_finiteDimensional
      exact Real.continuous_exp.comp (continuous_const.mul (this.dotProduct this))))
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have h1 := hbound z
  have h2 := hsq (f z)
  have hfz : f z = D *ᵥ (z : ι → ℝ) := rfl
  rw [hfz] at h1 h2
  have h3 : ‖z‖ ^ 2 ≤ C ^ 2 * ‖D *ᵥ (z : ι → ℝ)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have key : 1 / (2 * (C : ℝ) ^ 2) * ‖z‖ ^ 2 ≤ 1 / 2 * ((D *ᵥ (z : ι → ℝ)) ⬝ᵥ
      (D *ᵥ (z : ι → ℝ))) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

omit [Fintype κ] [DecidableEq κ] in
/-- **The Gaussian mass of the fibre is positive**: `0 < ∫ exp (-(1/2) ‖D z‖²) dν(z)` on
`ker T`, for every additive Haar measure, when `ker D ∩ ker T = 0`. -/
theorem integral_exp_neg_half_dotProduct_mulVec_ker_pos
    (hDT : ∀ x, D *ᵥ x = 0 → T *ᵥ x = 0 → x = 0)
    (ν : Measure (LinearMap.ker (Matrix.toLin' T))) [ν.IsAddHaarMeasure] :
    0 < ∫ z, Real.exp (-(1 / 2) * ((D *ᵥ (z : ι → ℝ)) ⬝ᵥ (D *ᵥ (z : ι → ℝ)))) ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_half_dotProduct_mulVec_ker hDT ν)]
  have hsupp : Function.support (fun z : LinearMap.ker (Matrix.toLin' T) ↦
      Real.exp (-(1 / 2) * ((D *ᵥ (z : ι → ℝ)) ⬝ᵥ (D *ᵥ (z : ι → ℝ))))) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Function.mem_support.mpr (Real.exp_pos _).ne'
  rw [hsupp]
  exact isOpen_univ.measure_pos ν Set.univ_nonempty

/-- The linear isomorphism `(b, z) ↦ R b + z` of `(κ → ℝ) × ker T` onto `ι → ℝ`, for a right
inverse `R` of `T`. -/
noncomputable def fiberEquiv {R : Matrix ι κ ℝ} (hTR : T * R = 1) :
    ((κ → ℝ) × LinearMap.ker (Matrix.toLin' T)) ≃ₗ[ℝ] (ι → ℝ) where
  toFun p := R *ᵥ p.1 + p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, mulVec_add, Submodule.coe_add]; abel
  map_smul' c p := by simp [mulVec_smul, smul_add]
  invFun x := (T *ᵥ x, ⟨x - R *ᵥ (T *ᵥ x), by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, mulVec_sub, mulVec_mulVec, hTR, one_mulVec,
      sub_self]⟩)
  left_inv p := by
    have hz : T *ᵥ (p.2 : ι → ℝ) = 0 := by
      have := p.2.2; rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
    ext
    · simp [mulVec_add, mulVec_mulVec, hTR, hz]
    · simp [mulVec_add, mulVec_mulVec, hTR, hz]
  right_inv x := by simp

/-- **Lebesgue measure disintegrates along the fibres of a linear surjection.** For `T` with a
right inverse `R` and an additive Haar measure `ν` on `ker T` there is `c ∈ (0, ∞)` with
`∫⁻ f = c ∫⁻ b, ∫⁻ z, f (R b + z) dν(z) db` for every measurable `f ≥ 0`. This is the meaning of
the `δ`-function integral `∫ dx δ(b - T x) f(x) = c ∫ f (R b + z) dν(z)`. -/
theorem exists_lintegral_eq_mul_lintegral_lintegral_fiber {R : Matrix ι κ ℝ} (hTR : T * R = 1)
    (ν : Measure (LinearMap.ker (Matrix.toLin' T))) [ν.IsAddHaarMeasure] :
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : (ι → ℝ) → ENNReal, Measurable f →
      ∫⁻ x, f x = c * ∫⁻ b, ∫⁻ z, f (R *ᵥ b + z) ∂ν := by
  set Φ := (fiberEquiv hTR).toContinuousLinearEquiv
  have hΦ : ∀ p, Φ p = R *ᵥ p.1 + p.2 := fun _ ↦ rfl
  have hprod : ((volume : Measure (κ → ℝ)).prod ν).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  set μ₂ := ((volume : Measure (κ → ℝ)).prod ν).map Φ
  have : μ₂.IsAddHaarMeasure := Φ.isAddHaarMeasure_map _
  set c := Measure.addHaarScalarFactor (volume : Measure (ι → ℝ)) μ₂
  refine ⟨c, by simpa using (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure volume μ₂).ne',
    ENNReal.coe_ne_top, fun f hf ↦ ?_⟩
  rw [Measure.isAddLeftInvariant_eq_smul volume μ₂, lintegral_smul_measure,
    lintegral_map hf Φ.continuous.measurable,
    lintegral_prod (fun p ↦ f (Φ p)) (hf.comp Φ.continuous.measurable).aemeasurable]
  simp only [hΦ, ENNReal.smul_def, smul_eq_mul]
  rfl

end Matrix
