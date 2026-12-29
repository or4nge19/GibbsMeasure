/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel.Operator
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.GaussianSymbol

/-!
# The two-layer normal forms

QED3.tex 31a47c5:3500–3540: with `δ = δ₀ + δ₁`, `a(E) = ‖E + δ‖² + ‖E‖²` and
`b(E) = ‖E + δ₀‖² / 2`, the operators `X_s = e^{i⟪δ, A⟫} e^{s a(E) - b(E)} Υ` (`s < 1/4`) on
`L²(V; F)`; `X'_Y = X_{1/8}` (eq:diag-two-layer-prime), `X_{Y,ε} = X_{1/4-ε}`
(eq:diag-two-layer-epsilon), and `X_0 = e^{i⟪δ, A⟫} e^{-b(E)} Υ` is the operator of `k_Y^0`. The
Fock coefficient `Υ` is arbitrary here; the source's `Υ_Y` (eq:diag-two-layer-matrix) and the
membership `Υ_Y ∈ C(δ)` are owed at the model layer (Divergences row C10-DIAG-CONSUMERS).

* `Matrix.gaussianKernel_half_one_eq`: `gaussianKernel (½ I) L x = e^{½ L·L + i L·x}
  gaussianKernel (½ I) 0 x`.
* `BoundedContinuousFunction.twoLayerSymbol`, `twoLayerSymbol_apply`,
  `isGaussianSymbol_twoLayerSymbol`, `bddAbove_range_exp_twoLayer_mul`: the symbol
  `e^{s a(E) - b(E)}`, a Gaussian symbol for `s < 1/4`, and the finiteness of
  `sup_E e^{s a(E) - b(E)} a(E)`.
* `MeasureTheory.Lp.twoLayerOp`, `twoLayerOp_mem_subalgebra`: the operator `X_s`, a member of the
  normal-form algebra of every grading containing `Υ` at `δ`.
* `MeasureTheory.Lp.heat_mul_twoLayerOp_mul_heat` (the Weyl rule, :3517–3519):
  `H_α X_s H_α = X_{s-α}` for `α ≥ 0`. Hence `H_{1/8} X'_Y H_{1/8} = X_0` and
  `H_{1/4} X_{Y,ε} H_{1/4} = X_{-ε} = P_ε X_0 P_ε` (eq:diag-two-layer-approximation, first two
  lines, as operators).
* `MeasureTheory.Lp.weylKernel_twoLayerOp`, `weylKernel_twoLayerOp_eq`,
  `weylKernel_twoLayerOp_self`: the continuous kernel `k^{(t)}` of `X_s` depends only on
  `s - t`; at `s = t` it is `e^{i⟪δ₁, A'⟫ + i⟪δ₀, A⟫} ∏ g₁(A' - A) Υ`
  (eq:diag-two-layer-kernel).
* `MeasureTheory.Lp.norm_weyl_le`, `norm_twoLayerOp_sub_heat_le` (eq:diag-two-layer-error):
  `‖X_s - H_ε X_s H_ε‖ ≤ ε ‖Υ‖ sup_E e^{s a(E) - b(E)} a(E)` for `ε ≥ 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory BoundedContinuousFunction Complex EuclideanSpace Matrix
open scoped RealInnerProductSpace Real

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The heat kernel with a linear term**: `gaussianKernel (½ I) L x = e^{½ L·L + i L·x}
gaussianKernel (½ I) 0 x`, the second factor being `∏ᵢ g₁(xᵢ)` (`gaussianKernel_half_one`). -/
theorem gaussianKernel_half_one_eq (L : ι → ℂ) (x : ι → ℝ) :
    gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) L x =
      cexp (1 / 2 * (L ⬝ᵥ L) + I * (L ⬝ᵥ (ofReal ∘ x))) *
        gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) 0 x := by
  have hinv : ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))⁻¹ = (2 : ℝ) • 1 := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, mul_one]
    norm_num
  have hm : ((2 : ℝ) • (1 : Matrix ι ι ℝ)).map ofReal = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  simp only [gaussianKernel, hinv, hm]
  have key : (1 / 4 : ℂ) * ((L + I • (ofReal ∘ x)) ⬝ᵥ ((2 : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ
      (L + I • (ofReal ∘ x))) = (1 / 2 * (L ⬝ᵥ L) + I * (L ⬝ᵥ (ofReal ∘ x))) +
      1 / 4 * ((0 + I • (ofReal ∘ x)) ⬝ᵥ ((2 : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ
        (0 + I • (ofReal ∘ x))) := by
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, smul_eq_mul, zero_add, dotProduct_comm (ofReal ∘ x) L]
    ring
  rw [key, Complex.exp_add]
  ring

end Matrix

namespace BoundedContinuousFunction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The two-layer symbol** `e^{s a(E) - b(E)}` (QED3.tex 31a47c5:3500–3512), with
`a(E) = ‖E + δ‖² + ‖E‖²`, `b(E) = ‖E + δ₀‖² / 2`, `δ = δ₀ + δ₁` (`twoLayerSymbol_apply`): for
`s < 1/4` the Gaussian `e^{s‖δ‖² - ‖δ₀‖²/2} e^{-(1/2 - 2s)‖E‖² + ⟪2sδ - δ₀, E⟫}`. -/
def twoLayerSymbol (s : ℝ) (hs : s < 1 / 4) (δ₀ δ₁ : V) : V →ᵇ ℂ :=
  ((Real.exp (s * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ) •
    gaussian ((1 / 2 - 2 * s) • LinearMap.id)
      (LinearMap.isPositive_id.smul_of_nonneg (by linarith))
      ((1 / 2 - 2 * s)⁻¹ • ((2 * s) • (δ₀ + δ₁) - δ₀)) 0

/-- The two-layer symbol in Gaussian form. -/
theorem twoLayerSymbol_apply_eq (s : ℝ) (hs : s < 1 / 4) (δ₀ δ₁ E : V) :
    twoLayerSymbol s hs δ₀ δ₁ E = ((Real.exp (s * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2 +
      (-((1 / 2 - 2 * s) * ‖E‖ ^ 2) + ⟪(2 * s) • (δ₀ + δ₁) - δ₀, E⟫)) : ℝ) : ℂ) := by
  have h0 : (1 / 2 - 2 * s : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 1 / 2 - 2 * s).ne'
  rw [twoLayerSymbol, BoundedContinuousFunction.smul_apply, gaussian_apply, gaussianExponent]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_inv_cancel₀ h0, one_smul,
    smul_zero, inner_zero_left, ofReal_zero, zero_mul, add_zero, smul_eq_mul,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [← ofReal_neg, ← ofReal_add, ← ofReal_exp, ← ofReal_mul, ← Real.exp_add]

/-- **The two-layer symbol**: `twoLayerSymbol s hs δ₀ δ₁ E = e^{s a(E) - b(E)}`. -/
theorem twoLayerSymbol_apply (s : ℝ) (hs : s < 1 / 4) (δ₀ δ₁ E : V) :
    twoLayerSymbol s hs δ₀ δ₁ E =
      ((Real.exp (s * (‖E + (δ₀ + δ₁)‖ ^ 2 + ‖E‖ ^ 2) - ‖E + δ₀‖ ^ 2 / 2) : ℝ) : ℂ) := by
  rw [twoLayerSymbol_apply_eq]
  congr 2
  rw [norm_add_sq_real E (δ₀ + δ₁), norm_add_sq_real E δ₀, inner_sub_left, real_inner_smul_left,
    real_inner_comm E (δ₀ + δ₁), real_inner_comm E δ₀]
  ring

theorem isGaussianSymbol_twoLayerSymbol (s : ℝ) (hs : s < 1 / 4) (δ₀ δ₁ : V) :
    IsGaussianSymbol (twoLayerSymbol s hs δ₀ δ₁) :=
  (isGaussianSymbol_gaussian _ _ _ _).smul _

omit [FiniteDimensional ℝ V] in
/-- **The two-layer constant is finite** (QED3.tex 31a47c5:3531–3540): for `s < 1/4`,
`E ↦ e^{s a(E) - b(E)} a(E)` is bounded above. -/
theorem bddAbove_range_exp_twoLayer_mul {s : ℝ} (hs : s < 1 / 4) (δ₀ δ₁ : V) :
    BddAbove (Set.range fun E : V ↦ Real.exp (s * (‖E + (δ₀ + δ₁)‖ ^ 2 + ‖E‖ ^ 2) -
      ‖E + δ₀‖ ^ 2 / 2) * (‖E + (δ₀ + δ₁)‖ ^ 2 + ‖E‖ ^ 2)) := by
  set κ : ℝ := 1 / 2 - 2 * s with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  set δ := δ₀ + δ₁
  set d := (2 * s) • δ - δ₀
  refine ⟨Real.exp (s * ‖δ‖ ^ 2 - ‖δ₀‖ ^ 2 / 2 + ‖d‖ ^ 2 / (4 * (κ / 2))) *
    (6 / κ + 2 * ‖δ‖ ^ 2), ?_⟩
  rintro _ ⟨E, rfl⟩
  have hexp : s * (‖E + δ‖ ^ 2 + ‖E‖ ^ 2) - ‖E + δ₀‖ ^ 2 / 2 =
      (s * ‖δ‖ ^ 2 - ‖δ₀‖ ^ 2 / 2 + (-(κ / 2) * ‖E‖ ^ 2 + ⟪E, d⟫)) +
        -(κ / 2) * ‖E‖ ^ 2 := by
    rw [norm_add_sq_real E δ, norm_add_sq_real E δ₀, inner_sub_right, real_inner_smul_right, hκ]
    ring
  have h1 := neg_mul_norm_sq_add_inner_le (half_pos hκ0) E d
  have ha : ‖E + δ‖ ^ 2 + ‖E‖ ^ 2 ≤ 3 * ‖E‖ ^ 2 + 2 * ‖δ‖ ^ 2 := by
    have e1 := norm_add_sq_real E δ
    have e2 := norm_sub_sq_real E δ
    have e3 := sq_nonneg ‖E - δ‖
    linarith
  have he1 : Real.exp (-(κ / 2) * ‖E‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖E‖])
  have he2 : ‖E‖ ^ 2 * Real.exp (-(κ / 2) * ‖E‖ ^ 2) ≤ 2 / κ := by
    have h := mul_exp_neg_div_four_le (2 * κ * ‖E‖ ^ 2)
    have hr : -(2 * κ * ‖E‖ ^ 2 / 4) = -(κ / 2) * ‖E‖ ^ 2 := by ring
    rw [hr] at h
    rw [le_div_iff₀ hκ0]
    linarith
  have hpos := Real.exp_pos (-(κ / 2) * ‖E‖ ^ 2)
  have h2 : Real.exp (-(κ / 2) * ‖E‖ ^ 2) * (‖E + δ‖ ^ 2 + ‖E‖ ^ 2) ≤ 6 / κ + 2 * ‖δ‖ ^ 2 :=
    calc Real.exp (-(κ / 2) * ‖E‖ ^ 2) * (‖E + δ‖ ^ 2 + ‖E‖ ^ 2)
        ≤ Real.exp (-(κ / 2) * ‖E‖ ^ 2) * (3 * ‖E‖ ^ 2 + 2 * ‖δ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ha hpos.le
      _ = 3 * (‖E‖ ^ 2 * Real.exp (-(κ / 2) * ‖E‖ ^ 2)) +
          2 * ‖δ‖ ^ 2 * Real.exp (-(κ / 2) * ‖E‖ ^ 2) := by ring
      _ ≤ 3 * (2 / κ) + 2 * ‖δ‖ ^ 2 * 1 := by gcongr
      _ = 6 / κ + 2 * ‖δ‖ ^ 2 := by ring
  change Real.exp (s * (‖E + δ‖ ^ 2 + ‖E‖ ^ 2) - ‖E + δ₀‖ ^ 2 / 2) * (‖E + δ‖ ^ 2 + ‖E‖ ^ 2) ≤ _
  rw [hexp, Real.exp_add, mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) h2 (by positivity) (Real.exp_pos _).le

end BoundedContinuousFunction

namespace MeasureTheory.Lp

section General

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The Weyl unitaries have norm at most one. -/
theorem norm_weyl_le (δ : V) : ‖weyl F δ‖ ≤ 1 :=
  (norm_mulL_le _).trans ((BoundedContinuousFunction.norm_le zero_le_one).2 fun x ↦ by
    rw [charField_apply, norm_smul, Circle.norm_coe, one_mul]
    exact ContinuousLinearMap.norm_id_le)

variable (F) in
/-- **The two-layer operator** `X_s = e^{i⟪δ, A⟫} e^{s a(E) - b(E)} Υ` (QED3.tex
31a47c5:3500–3512), `δ = δ₀ + δ₁`, `s < 1/4`: `X'_Y = X_{1/8}` (eq:diag-two-layer-prime),
`X_{Y,ε} = X_{1/4-ε}` (eq:diag-two-layer-epsilon), and `X_0 = e^{i⟪δ, A⟫} e^{-‖E + δ₀‖²/2} Υ` is the
operator of `k_Y^0` (:3481–3482). -/
def twoLayerOp (s : ℝ) (hs : s < 1 / 4) (δ₀ δ₁ : V) (Υ : F →L[ℂ] F) :
    Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V) :=
  weyl F (δ₀ + δ₁) * momentum F (twoLayerSymbol s hs δ₀ δ₁ • const V Υ)

/-- `X_s` belongs to the normal-form algebra of every grading `C` with `Υ ∈ C (δ₀ + δ₁)`
(QED3.tex 31a47c5:3513–3516). -/
theorem twoLayerOp_mem_subalgebra {C : V → Submodule ℂ (F →L[ℂ] F)} [SetLike.GradedMonoid C]
    (hC : ∀ δ, ∀ Υ ∈ C δ, star Υ ∈ C (-δ)) (s : ℝ) (hs : s < 1 / 4) (δ₀ δ₁ : V)
    {Υ : F →L[ℂ] F} (hΥ : Υ ∈ C (δ₀ + δ₁)) :
    twoLayerOp F s hs δ₀ δ₁ Υ ∈ (weylPair V F).subalgebra C hC :=
  (weylPair V F).W_mul_M_mem_subalgebra hC (isGaussianSymbol_twoLayerSymbol s hs δ₀ δ₁) hΥ

theorem twoLayerOp_congr {s s' : ℝ} (h : s = s') (hs : s < 1 / 4) (hs' : s' < 1 / 4)
    (δ₀ δ₁ : V) (Υ : F →L[ℂ] F) : twoLayerOp F s hs δ₀ δ₁ Υ = twoLayerOp F s' hs' δ₀ δ₁ Υ := by
  subst h
  rfl

/-- **The Weyl rule for the two-layer operators** (QED3.tex 31a47c5:3517–3519):
`H_α X_s H_α = X_{s - α}` for `α ≥ 0`, `H_α = e^{-α|E|²}`. -/
theorem heat_mul_twoLayerOp_mul_heat {α : ℝ} (hα : 0 ≤ α) (s : ℝ) (hs : s < 1 / 4) (δ₀ δ₁ : V)
    (Υ : F →L[ℂ] F) :
    fourierMultiplierStarAlgHom F (heatSymbol F α hα) * twoLayerOp F s hs δ₀ δ₁ Υ *
        fourierMultiplierStarAlgHom F (heatSymbol F α hα) =
      twoLayerOp F (s - α) (by linarith) δ₀ δ₁ Υ := by
  unfold twoLayerOp
  rw [weyl, momentum_apply, momentum_apply, fourierMultiplier_mul_mulL_charField_mul]
  congr 2
  ext1 ξ
  have hsum : (2 * π) • (ξ + (2 * π)⁻¹ • (δ₀ + δ₁)) = (2 * π) • ξ + (δ₀ + δ₁) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  simp only [BoundedContinuousFunction.mul_apply, compContinuous_apply,
    ContinuousMap.coe_addRight, heatSymbol_apply, twoPiSMul, ContinuousMap.coe_mk]
  change _ * (twoLayerSymbol s hs δ₀ δ₁ ((2 * π) • ξ) • Υ) * _ =
    twoLayerSymbol (s - α) _ δ₀ δ₁ ((2 * π) • ξ) • Υ
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, smul_smul, hsum,
    twoLayerSymbol_apply, twoLayerSymbol_apply, ← ofReal_mul, ← ofReal_mul, ← Real.exp_add,
    ← Real.exp_add]
  congr 3
  ring

/-- **The two-layer regularization error** (the bound of eq:diag-two-layer-error, QED3.tex
31a47c5:3531–3542, at an arbitrary Fock coefficient `Υ`): for
`ε ≥ 0`, `‖X_s - P_ε X_s P_ε‖ ≤ ε ‖Υ‖ sup_E e^{s a(E) - b(E)} a(E)`, `P_ε = H_ε`; the difference
has symbol `e^{s a(E) - b(E)} (1 - e^{-ε a(E)}) Υ` (`heat_mul_twoLayerOp_mul_heat`). At `s = 1/8`
this is `ξ_Y(ε) ≤ C_Y ε`. The supremum is finite (`bddAbove_range_exp_twoLayer_mul`). -/
theorem norm_twoLayerOp_sub_heat_le {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) (hs : s < 1 / 4) (δ₀ δ₁ : V)
    (Υ : F →L[ℂ] F) :
    ‖twoLayerOp F s hs δ₀ δ₁ Υ - fourierMultiplierStarAlgHom F (heatSymbol F ε hε) *
        twoLayerOp F s hs δ₀ δ₁ Υ * fourierMultiplierStarAlgHom F (heatSymbol F ε hε)‖ ≤
      ε * (‖Υ‖ * ⨆ E : V, Real.exp (s * (‖E + (δ₀ + δ₁)‖ ^ 2 + ‖E‖ ^ 2) - ‖E + δ₀‖ ^ 2 / 2) *
        (‖E + (δ₀ + δ₁)‖ ^ 2 + ‖E‖ ^ 2)) := by
  have hbdd := bddAbove_range_exp_twoLayer_mul hs δ₀ δ₁
  have hf0 : 0 ≤ ⨆ E : V, Real.exp (s * (‖E + (δ₀ + δ₁)‖ ^ 2 + ‖E‖ ^ 2) - ‖E + δ₀‖ ^ 2 / 2) *
      (‖E + (δ₀ + δ₁)‖ ^ 2 + ‖E‖ ^ 2) :=
    Real.iSup_nonneg fun E ↦ mul_nonneg (Real.exp_pos _).le (by positivity)
  rw [heat_mul_twoLayerOp_mul_heat]
  unfold twoLayerOp
  rw [← mul_sub, ← map_sub]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_weyl_le _)).trans
    ((norm_momentum_le _).trans ((BoundedContinuousFunction.norm_le
      (mul_nonneg hε (mul_nonneg (norm_nonneg _) hf0))).2 fun E ↦ ?_)))
  have hle := le_ciSup hbdd E
  change ‖twoLayerSymbol s hs δ₀ δ₁ E • Υ - twoLayerSymbol (s - ε) _ δ₀ δ₁ E • Υ‖ ≤ _
  rw [← sub_smul, norm_smul, twoLayerSymbol_apply, twoLayerSymbol_apply, ← ofReal_sub, norm_real,
    Real.norm_eq_abs]
  set a := ‖E + (δ₀ + δ₁)‖ ^ 2 + ‖E‖ ^ 2
  set b := ‖E + δ₀‖ ^ 2 / 2
  have ha : 0 ≤ a := by positivity
  have hsplit : Real.exp ((s - ε) * a - b) = Real.exp (s * a - b) * Real.exp (-(ε * a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp (-(ε * a)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : 1 - ε * a ≤ Real.exp (-(ε * a)) := by linarith [Real.add_one_le_exp (-(ε * a))]
  have hpos := Real.exp_pos (s * a - b)
  have key : Real.exp (s * a - b) - Real.exp (s * a - b) * Real.exp (-(ε * a)) ≤
      ε * (Real.exp (s * a - b) * a) := by
    linarith [mul_le_mul_of_nonneg_left h2 hpos.le]
  rw [hsplit, abs_of_nonneg (by linarith [mul_le_mul_of_nonneg_left h1 hpos.le])]
  calc (Real.exp (s * a - b) - Real.exp (s * a - b) * Real.exp (-(ε * a))) * ‖Υ‖
      ≤ ε * (Real.exp (s * a - b) * a) * ‖Υ‖ := mul_le_mul_of_nonneg_right key (norm_nonneg _)
    _ ≤ ε * (⨆ E : V, Real.exp (s * (‖E + (δ₀ + δ₁)‖ ^ 2 + ‖E‖ ^ 2) - ‖E + δ₀‖ ^ 2 / 2) *
        (‖E + (δ₀ + δ₁)‖ ^ 2 + ‖E‖ ^ 2)) * ‖Υ‖ := by gcongr
    _ = _ := by ring

/-- The two-layer regularization error is `O(ε)`: `‖X_s - H_ε X_s H_ε‖ ≤ ε C` for every `ε ≥ 0`,
with `C = ‖Υ‖ sup_E e^{s a(E) - b(E)} a(E) ≥ 0` (`norm_twoLayerOp_sub_heat_le`). -/
theorem exists_norm_twoLayerOp_sub_heat_le (s : ℝ) (hs : s < 1 / 4) (δ₀ δ₁ : V)
    (Υ : F →L[ℂ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 ≤ ε),
      ‖twoLayerOp F s hs δ₀ δ₁ Υ - fourierMultiplierStarAlgHom F (heatSymbol F ε hε) *
        twoLayerOp F s hs δ₀ δ₁ Υ * fourierMultiplierStarAlgHom F (heatSymbol F ε hε)‖ ≤ ε * C :=
  ⟨_, mul_nonneg (norm_nonneg _) (Real.iSup_nonneg fun E ↦ mul_nonneg (Real.exp_pos _).le
    (by positivity)), fun _ hε ↦ norm_twoLayerOp_sub_heat_le hε s hs δ₀ δ₁ Υ⟩

end General

section Euclidean

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- The Gaussian of the electric field at `B = c I`, `L = d`:
`scaledGaussian (c I) d ξ = e^{-c‖2πξ‖² + ⟪d, 2πξ⟫}`. -/
theorem _root_.EuclideanSpace.scaledGaussian_smul_one (c : ℝ) (d ξ : EuclideanSpace ℝ ι) :
    scaledGaussian (c • (1 : Matrix ι ι ℝ)) (ofReal ∘ d.ofLp) ξ =
      ((Real.exp (-(c * ‖(2 * π) • ξ‖ ^ 2) + ⟪d, (2 * π) • ξ⟫) : ℝ) : ℂ) := by
  rw [scaledGaussian, Matrix.ofReal_comp_dotProduct, ofReal_exp, norm_sq_eq_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm d.ofLp]
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, WithLp.ofLp_smul]
  push_cast
  ring_nf

/-- **The Gaussian presentation of `X_s`**: its symbol at `E = 2πξ` is
`e^{s‖δ‖² - ‖δ₀‖²/2} scaledGaussian ((1/2 - 2s) I) (2sδ - δ₀) ξ • Υ`. -/
theorem twoLayerSymbol_smul_const_compContinuous_apply (s : ℝ) (hs : s < 1 / 4)
    (δ₀ δ₁ : EuclideanSpace ℝ ι) (Υ : F →L[ℂ] F) (ξ : EuclideanSpace ℝ ι) :
    (twoLayerSymbol s hs δ₀ δ₁ • const (EuclideanSpace ℝ ι) Υ).compContinuous twoPiSMul ξ =
      (((Real.exp (s * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ) *
        scaledGaussian ((1 / 2 - 2 * s) • 1) (ofReal ∘ ((2 * s) • (δ₀ + δ₁) - δ₀).ofLp) ξ) •
        Υ := by
  change twoLayerSymbol s hs δ₀ δ₁ ((2 * π) • ξ) • Υ = _
  rw [twoLayerSymbol_apply_eq, scaledGaussian_smul_one, ← ofReal_mul, ← Real.exp_add]

omit [CompleteSpace F] in
/-- **The regularized kernel of `X_s` depends only on `s - t`**:
`k(x, y) = e^{i⟪δ, x⟫} e^{(s - t)‖δ‖² - ‖δ₀‖²/2}
gaussianKernel ((1/2 - 2(s - t)) I) (2(s - t)δ - δ₀) (x - y) Υ`. -/
theorem regularizedKernel_twoLayer (t s : ℝ) (δ₀ δ₁ : EuclideanSpace ℝ ι) (Υ : F →L[ℂ] F)
    (x y : EuclideanSpace ℝ ι) :
    regularizedKernel t ((1 / 2 - 2 * s) • 1) (ofReal ∘ ((2 * s) • (δ₀ + δ₁) - δ₀).ofLp)
        ((Real.exp (s * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ) (δ₀ + δ₁) Υ x y =
      (cexp ((⟪δ₀ + δ₁, x⟫ : ℂ) * I) *
        ((Real.exp ((s - t) * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ) *
        gaussianKernel ((1 / 2 - 2 * (s - t)) • 1)
          (ofReal ∘ ((2 * (s - t)) • (δ₀ + δ₁) - δ₀).ofLp) (x - y).ofLp) • Υ := by
  have hB : (2 * t) • (1 : Matrix ι ι ℝ) + (1 / 2 - 2 * s) • 1 = (1 / 2 - 2 * (s - t)) • 1 := by
    rw [← add_smul]
    congr 1
    ring
  have hL : (ofReal ∘ ((2 * s) • (δ₀ + δ₁) - δ₀).ofLp) -
      (2 * t : ℂ) • (ofReal ∘ (δ₀ + δ₁).ofLp) =
      ofReal ∘ ((2 * (s - t)) • (δ₀ + δ₁) - δ₀).ofLp := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, WithLp.ofLp_sub,
      WithLp.ofLp_smul, WithLp.ofLp_add, Pi.add_apply, smul_eq_mul]
    push_cast
    ring
  have hc : ((Real.exp (s * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ) *
      ((Real.exp (-t * ‖δ₀ + δ₁‖ ^ 2) : ℝ) : ℂ) =
      ((Real.exp ((s - t) * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [regularizedKernel, hB, hL, mul_assoc (cexp _), hc]

omit [CompleteSpace F] in
/-- **The regularized kernel of `X_t` at the heat parameter `t`** (eq:diag-two-layer-kernel):
`k(x, y) = e^{i⟪δ₁, x⟫ + i⟪δ₀, y⟫} ∏ᵢ g₁((x - y)ᵢ) Υ`. -/
theorem regularizedKernel_twoLayer_self (t : ℝ) (δ₀ δ₁ : EuclideanSpace ℝ ι) (Υ : F →L[ℂ] F)
    (x y : EuclideanSpace ℝ ι) :
    regularizedKernel t ((1 / 2 - 2 * t) • 1) (ofReal ∘ ((2 * t) • (δ₀ + δ₁) - δ₀).ofLp)
        ((Real.exp (t * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ) (δ₀ + δ₁) Υ x y =
      (cexp ((⟪δ₁, x⟫ : ℂ) * I + (⟪δ₀, y⟫ : ℂ) * I) *
        ((∏ i, ProbabilityTheory.gaussianPDFReal 0 1 ((x - y).ofLp i) : ℝ) : ℂ)) • Υ := by
  rw [regularizedKernel_twoLayer, sub_self]
  have h1 : (1 / 2 - 2 * (0 : ℝ)) • (1 : Matrix ι ι ℝ) = (1 / 2 : ℝ) • 1 := by norm_num
  have h2 : (ofReal ∘ ((2 * (0 : ℝ)) • (δ₀ + δ₁) - δ₀).ofLp : ι → ℂ) = ofReal ∘ (-δ₀).ofLp := by
    simp
  rw [h1, h2, gaussianKernel_half_one_eq, gaussianKernel_half_one]
  congr 1
  have e1 : (-δ₀).ofLp ⬝ᵥ (-δ₀).ofLp = ‖δ₀‖ ^ 2 := by
    rw [← norm_sq_eq_dotProduct]
    simp
  have e2 : (-δ₀).ofLp ⬝ᵥ (x - y).ofLp = -⟪δ₀, x⟫ + ⟪δ₀, y⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_neg,
      WithLp.ofLp_sub, neg_dotProduct, dotProduct_sub, dotProduct_comm δ₀.ofLp]
    ring
  have hE : cexp ((⟪δ₀ + δ₁, x⟫ : ℂ) * I) *
      ((Real.exp (0 * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ) *
      cexp (1 / 2 * ((ofReal ∘ (-δ₀).ofLp) ⬝ᵥ (ofReal ∘ (-δ₀).ofLp)) +
        I * ((ofReal ∘ (-δ₀).ofLp) ⬝ᵥ (ofReal ∘ (x - y).ofLp))) =
      cexp ((⟪δ₁, x⟫ : ℂ) * I + (⟪δ₀, y⟫ : ℂ) * I) := by
    rw [Matrix.ofReal_comp_dotProduct, Matrix.ofReal_comp_dotProduct, e1, e2, ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add, inner_add_left]
    congr 1
    push_cast
    ring
  rw [← hE]
  ring

omit [DecidableEq ι] in
/-- `X_s` as the one-term presentation `weyl δ * fourierMultiplierStarAlgHom u`. -/
theorem twoLayerOp_eq_sum (s : ℝ) (hs : s < 1 / 4) (δ₀ δ₁ : EuclideanSpace ℝ ι)
    (Υ : F →L[ℂ] F) :
    twoLayerOp F s hs δ₀ δ₁ Υ = ∑ _j : Unit, weyl F (δ₀ + δ₁) * fourierMultiplierStarAlgHom F
      ((twoLayerSymbol s hs δ₀ δ₁ • const (EuclideanSpace ℝ ι) Υ).compContinuous twoPiSMul) := by
  rw [Fintype.sum_unique]
  rfl

/-- **The continuous kernel of `X_s`** (QED3.tex 31a47c5:3011–3016 at `X = X_s`), for `t > 0`:
`k_{X_s}^{(t)}(x, y) = e^{i⟪δ, x⟫} e^{(s - t)‖δ‖² - ‖δ₀‖²/2}
gaussianKernel ((1/2 - 2(s - t)) I) (2(s - t)δ - δ₀) (x - y) Υ`. -/
theorem weylKernel_twoLayerOp {t : ℝ} (ht : 0 < t) (s : ℝ) (hs : s < 1 / 4)
    (δ₀ δ₁ : EuclideanSpace ℝ ι) (Υ : F →L[ℂ] F) (x y : EuclideanSpace ℝ ι) :
    weylKernel F t (twoLayerOp F s hs δ₀ δ₁ Υ) x y =
      (cexp ((⟪δ₀ + δ₁, x⟫ : ℂ) * I) *
        ((Real.exp ((s - t) * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ) *
        gaussianKernel ((1 / 2 - 2 * (s - t)) • 1)
          (ofReal ∘ ((2 * (s - t)) • (δ₀ + δ₁) - δ₀).ofLp) (x - y).ofLp) • Υ := by
  have hQ : ((1 / 2 - 2 * s) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    PosDef.one.posSemidef.smul (by linarith)
  rw [weylKernel_eq_sum (F := F) (κ := Unit) ht (Q := fun _ ↦ (1 / 2 - 2 * s) • 1)
    (fun _ ↦ hQ) (fun _ ↦ ofReal ∘ ((2 * s) • (δ₀ + δ₁) - δ₀).ofLp)
    (fun _ ↦ ((Real.exp (s * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ)) (fun _ ↦ δ₀ + δ₁)
    (fun _ ↦ Υ) (fun _ ↦ (twoLayerSymbol s hs δ₀ δ₁ • const _ Υ).compContinuous twoPiSMul)
    (fun _ ξ ↦ twoLayerSymbol_smul_const_compContinuous_apply s hs δ₀ δ₁ Υ ξ)
    (twoLayerOp_eq_sum s hs δ₀ δ₁ Υ) x y, Fintype.sum_unique]
  exact regularizedKernel_twoLayer t s δ₀ δ₁ Υ x y

/-- **The continuous kernels of `X_s` and `X_{s'}` agree** at heat parameters with
`s - t = s' - t'`: `k_{X_{1/4-ε}}^{(1/4)} = k_{X_{1/8-ε}}^{(1/8)}` (the insertions `G_{X_{Y,ε}}`
and `G'_{P_ε X'_Y P_ε}` coincide, QED3.tex 31a47c5:3521–3527). -/
theorem weylKernel_twoLayerOp_eq {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') {s s' : ℝ}
    (hs : s < 1 / 4) (hs' : s' < 1 / 4) (h : s - t = s' - t') (δ₀ δ₁ : EuclideanSpace ℝ ι)
    (Υ : F →L[ℂ] F) :
    weylKernel F t (twoLayerOp F s hs δ₀ δ₁ Υ) = weylKernel F t' (twoLayerOp F s' hs' δ₀ δ₁ Υ) := by
  funext x y
  rw [weylKernel_twoLayerOp ht, weylKernel_twoLayerOp ht', h]

/-- **The two-layer kernel** (eq:diag-two-layer-kernel, QED3.tex 31a47c5:3476–3479, at an arbitrary
Fock coefficient `Υ`): the continuous kernel of `X_t` at the heat parameter
`t > 0` (`X'_Y` at `t = 1/8`) is `k^0(x, y) = e^{i⟪δ₁, x⟫ + i⟪δ₀, y⟫} ∏ᵢ g₁(xᵢ - yᵢ) Υ`. -/
theorem weylKernel_twoLayerOp_self {t : ℝ} (ht : 0 < t) (hs : t < 1 / 4)
    (δ₀ δ₁ : EuclideanSpace ℝ ι) (Υ : F →L[ℂ] F) (x y : EuclideanSpace ℝ ι) :
    weylKernel F t (twoLayerOp F t hs δ₀ δ₁ Υ) x y =
      (cexp ((⟪δ₁, x⟫ : ℂ) * I + (⟪δ₀, y⟫ : ℂ) * I) *
        ((∏ i, ProbabilityTheory.gaussianPDFReal 0 1 ((x - y).ofLp i) : ℝ) : ℂ)) • Υ := by
  rw [weylKernel_twoLayerOp ht, ← regularizedKernel_twoLayer_self t δ₀ δ₁ Υ x y,
    regularizedKernel_twoLayer]

omit [DecidableEq ι] in
/-- **`k^0` is the continuous kernel of `X_0`** (QED3.tex 31a47c5:3481–3483): for every
`ψ ∈ L²`, `e^{i⟪δ, A⟫} e^{-‖E + δ₀‖²/2} Υ ψ = ∫ k^0(·, y) ψ(y) dy` almost everywhere, with
`k^0(x, y) = e^{i⟪δ₁, x⟫ + i⟪δ₀, y⟫} ∏ᵢ g₁(xᵢ - yᵢ) Υ` (via `X_0 = H_{1/8} X_{1/8} H_{1/8}`). -/
theorem coeFn_twoLayerOp_zero (δ₀ δ₁ : EuclideanSpace ℝ ι) (Υ : F →L[ℂ] F)
    (ψ : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    twoLayerOp F 0 (by norm_num) δ₀ δ₁ Υ ψ =ᵐ[volume] fun x ↦ ∫ y,
      ((cexp ((⟪δ₁, x⟫ : ℂ) * I + (⟪δ₀, y⟫ : ℂ) * I) *
        ((∏ i, ProbabilityTheory.gaussianPDFReal 0 1 ((x - y).ofLp i) : ℝ) : ℂ)) • Υ) (ψ y) := by
  classical
  have h8 : (0 : ℝ) < 1 / 8 := by norm_num
  have hQ : ((1 / 2 - 2 * (1 / 8 : ℝ)) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    PosDef.one.posSemidef.smul (by norm_num)
  have hop := heat_mul_twoLayerOp_mul_heat (F := F) h8.le (1 / 8) (by norm_num) δ₀ δ₁ Υ
  rw [twoLayerOp_congr (sub_self _) _ (by norm_num)] at hop
  rw [← hop]
  have e := coeFn_heat_mul_weyl_mul_heat h8 hQ
    (ofReal ∘ ((2 * (1 / 8 : ℝ)) • (δ₀ + δ₁) - δ₀).ofLp)
    ((Real.exp (1 / 8 * ‖δ₀ + δ₁‖ ^ 2 - ‖δ₀‖ ^ 2 / 2) : ℝ) : ℂ) (δ₀ + δ₁) Υ
    ((twoLayerSymbol (1 / 8) (by norm_num) δ₀ δ₁ • const _ Υ).compContinuous twoPiSMul)
    (twoLayerSymbol_smul_const_compContinuous_apply _ _ δ₀ δ₁ Υ) ψ
  simp only [regularizedKernel_twoLayer_self] at e
  exact e

end Euclidean

end MeasureTheory.Lp
