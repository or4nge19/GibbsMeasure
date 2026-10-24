/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GradientBound
public import GibbsMeasure.Model.LatticeGauge.SectorSymbol

/-!
# The natural bounds of the weighted Hessian

The weighted Hessian `O = ∑_{μ<ν} (h_μ + h_ν) H_{μν}` on the constant curvature `f`, in the
sector of charge `q` and centre `c` (`weightedHessianSymbol q c h f`): the plane blocks
`planeBlock q c f μ ν`, the Hermitian parts of the plane symbols (`hermPart_planeKernelSymbol`),
weighted by the orientation weights `h`.

* `curlRow η μ ν`: the curl `d_{μν}` of the plane `(μ, ν)` at spacing `η`, the row
  `u_μ E_{μν} - u_ν E_{μμ}` of the gradient entries `u_a = η⁻¹ (1 - e^{iηk_a})`; `flatPlane_eq`:
  **the flat plane block is the square of the curl**, `η⁻² planeBlock q c 0 μ ν (η k) = dᴴ d`;
  hence `weightedHessianJet_c₀`: `O⁽⁰⁾ = ∑_{μ<ν} (h_μ + h_ν) d_{μν}ᴴ d_{μν}` at spacing `η`.
* `flatPlane_one_bounds`, `weightedHessianSymbol_zero_bounds`: the flat part vanishes to second
  order at zero momentum, `‖O⁽⁰⁾‖ ≤ 24 S ε`, `‖∂ O⁽⁰⁾‖ ≤ 24 S ε^{1/2}`, `‖∂² O⁽⁰⁾‖ ≤ 24 S`,
  `S = ∑_{μ<ν} |h_μ + h_ν|`.
* `planeH1`, `planeH2`, `weightedH1`, `weightedH2`: the symbols of degree one and two, linear and
  quadratic in the curvature with `2π`-periodic smooth coefficients
  (`isPeriodic_planeH1Coeff`, `isPeriodic_planeH2Coeff`);
  `hasDerivAt_weightedHessianSymbol_apply`, `hasDerivAt_deriv_weightedHessianSymbol_apply`: they
  are the first and half the second derivative at `0` of `s ↦ O(s f)`, through the plaquette part
  of `offTermDeriv` (`hasDerivAt_offPlaneTerm`).
* `exists_bounded_weightedHessianJet`: **the natural bound of `O`** ([CA] Definition (infrared
  families) (e)): the jet `(η⁻² O⁽⁰⁾(η ·), O⁽¹⁾(η ·), η² O⁽²⁾(η ·))` is bounded with the weight
  `1 + ε_η` (power one), field strength `F` and constant `C S`, with `C` independent of
  `0 < η ≤ 1`, of the curvature and of `h`.

Generic calculus: `pderiv_conjTranspose_mul_self`, `pderiv_pderiv_conjTranspose_mul_self` (the
Leibniz rule for a Gram symbol `Yᴴ Y`) and `secondOrder_sum_smul` (sums of symbols bounded to
second order at zero momentum).

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (background generators), Definition
  (infrared families) and its proof.
-/

@[expose] public section

open Complex Finset MagneticSymbol
open scoped ContDiff Matrix Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Derivatives of a Gram symbol -/

section Gram

omit [Fintype ι] [DecidableEq ι] in
theorem differentiableAt_conjTranspose [Finite ι] {n : Type*} [Finite n]
    {Y : (ι → ℝ) → Matrix n n ℂ} {κ : ι → ℝ} (hY : DifferentiableAt ℝ Y κ) :
    DifferentiableAt ℝ (fun κ ↦ (Y κ)ᴴ) κ := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite n
  exact (((starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ).differentiableAt).comp κ hY

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] in
/-- `∂(Yᴴ Y) = (∂Y)ᴴ Y + Yᴴ ∂Y`. -/
theorem pderiv_conjTranspose_mul_self [Finite ι] {Y : (ι → ℝ) → Matrix n n ℂ} {κ : ι → ℝ}
    (hY : DifferentiableAt ℝ Y κ) (a : ι) :
    pderiv a (fun κ ↦ (Y κ)ᴴ * Y κ) κ = (pderiv a Y κ)ᴴ * Y κ + (Y κ)ᴴ * pderiv a Y κ := by
  rw [pderiv_mul (differentiableAt_conjTranspose hY) hY a, pderiv_conjTranspose hY a]

/-- `∂_b ∂_a (Yᴴ Y)` by the Leibniz rule. -/
theorem pderiv_pderiv_conjTranspose_mul_self {Y : (ι → ℝ) → Matrix n n ℂ}
    (hY : ContDiff ℝ ∞ Y) (a b : ι) (κ : ι → ℝ) :
    pderiv b (pderiv a fun κ ↦ (Y κ)ᴴ * Y κ) κ =
      (pderiv b (pderiv a Y) κ)ᴴ * Y κ + (pderiv a Y κ)ᴴ * pderiv b Y κ +
        ((pderiv b Y κ)ᴴ * pderiv a Y κ + (Y κ)ᴴ * pderiv b (pderiv a Y) κ) := by
  have hd (κ : ι → ℝ) : DifferentiableAt ℝ Y κ := differentiableAt_of_contDiff hY κ
  have hd' : DifferentiableAt ℝ (pderiv a Y) κ :=
    differentiableAt_of_contDiff (contDiff_pderiv hY a) κ
  have d₁ : DifferentiableAt ℝ (fun κ ↦ (pderiv a Y κ)ᴴ * Y κ) κ :=
    (differentiableAt_conjTranspose hd').mul (hd κ)
  have d₂ : DifferentiableAt ℝ (fun κ ↦ (Y κ)ᴴ * pderiv a Y κ) κ :=
    (differentiableAt_conjTranspose (hd κ)).mul hd'
  rw [show (pderiv a fun κ ↦ (Y κ)ᴴ * Y κ) =
      fun κ ↦ (pderiv a Y κ)ᴴ * Y κ + (Y κ)ᴴ * pderiv a Y κ from
    funext fun κ ↦ pderiv_conjTranspose_mul_self (hd κ) a, pderiv_add d₁ d₂ b,
    pderiv_mul (differentiableAt_conjTranspose hd') (hd κ) b,
    pderiv_mul (differentiableAt_conjTranspose (hd κ)) hd' b,
    pderiv_conjTranspose hd' b, pderiv_conjTranspose (hd κ) b]

end Gram

/-! ### Bounds vanishing to second order at zero momentum -/

section SecondOrder

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

omit [Fintype ι] in
theorem pderiv_sum_smul [Finite ι] {β : Type*} (s : Finset β) (c : β → ℂ)
    {Y : β → (ι → ℝ) → A} {κ : ι → ℝ} (hY : ∀ i ∈ s, DifferentiableAt ℝ (Y i) κ) (a : ι) :
    pderiv a (fun κ ↦ ∑ i ∈ s, c i • Y i κ) κ = ∑ i ∈ s, c i • pderiv a (Y i) κ := by
  have := Fintype.ofFinite ι
  rw [pderiv_sum s (f := fun i κ ↦ c i • Y i κ) (fun i hi ↦ (hY i hi).const_smul (c i)) a]
  exact Finset.sum_congr rfl fun i hi ↦ pderiv_const_smul (hY i hi) (c i) a

/-- **Weighted sums of symbols bounded to second order**: if `‖Y_i‖ ≤ C_i g₀`,
`‖∂ Y_i‖ ≤ C_i g₁` and `‖∂² Y_i‖ ≤ C_i`, then `∑ c_i Y_i` has the same bounds with the constant
`∑ ‖c_i‖ C_i`. With `g₀ = ε`, `g₁ = ε^{1/2}` these are the hypotheses of `Jet.bounded_spacing`. -/
theorem secondOrder_sum_smul {β : Type*} (s : Finset β) (c : β → ℂ) {Y : β → (ι → ℝ) → A}
    {C : β → ℝ} {g₀ g₁ : (ι → ℝ) → ℝ} (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i))
    (h₀ : ∀ i ∈ s, ∀ κ, ‖Y i κ‖ ≤ C i * g₀ κ)
    (h₁ : ∀ i ∈ s, ∀ a κ, ‖pderiv a (Y i) κ‖ ≤ C i * g₁ κ)
    (h₂ : ∀ i ∈ s, ∀ a b κ, ‖pderiv b (pderiv a (Y i)) κ‖ ≤ C i) :
    (∀ κ, ‖∑ i ∈ s, c i • Y i κ‖ ≤ (∑ i ∈ s, ‖c i‖ * C i) * g₀ κ) ∧
      (∀ a κ, ‖pderiv a (fun κ ↦ ∑ i ∈ s, c i • Y i κ) κ‖ ≤
        (∑ i ∈ s, ‖c i‖ * C i) * g₁ κ) ∧
      ∀ a b κ, ‖pderiv b (pderiv a fun κ ↦ ∑ i ∈ s, c i • Y i κ) κ‖ ≤
        ∑ i ∈ s, ‖c i‖ * C i := by
  have hd (i : β) (hi : i ∈ s) (κ : ι → ℝ) : DifferentiableAt ℝ (Y i) κ :=
    differentiableAt_of_contDiff (hY i hi) κ
  have base (Z : β → (ι → ℝ) → A) (g : (ι → ℝ) → ℝ) (κ : ι → ℝ)
      (h : ∀ i ∈ s, ‖Z i κ‖ ≤ C i * g κ) :
      ‖∑ i ∈ s, c i • Z i κ‖ ≤ (∑ i ∈ s, ‖c i‖ * C i) * g κ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)
  refine ⟨fun κ ↦ base Y g₀ κ fun i hi ↦ h₀ i hi κ, fun a κ ↦ ?_, fun a b κ ↦ ?_⟩
  · rw [pderiv_sum_smul s c (fun i hi ↦ hd i hi κ) a]
    exact base (fun i ↦ pderiv a (Y i)) g₁ κ fun i hi ↦ h₁ i hi a κ
  · rw [show (pderiv a fun κ ↦ ∑ i ∈ s, c i • Y i κ) =
        fun κ ↦ ∑ i ∈ s, c i • pderiv a (Y i) κ from
      funext fun κ ↦ pderiv_sum_smul s c (fun i hi ↦ hd i hi κ) a,
      pderiv_sum_smul s c (fun i hi ↦ differentiableAt_of_contDiff
        (contDiff_pderiv (hY i hi) a) κ) b]
    have h := base (fun i ↦ pderiv b (pderiv a (Y i))) (fun _ ↦ 1) κ
      fun i hi ↦ (h₂ i hi a b κ).trans_eq (mul_one _).symm
    rwa [mul_one] at h

/-- `secondOrder_sum_smul` with the coefficients `1`. -/
theorem secondOrder_sum {β : Type*} (s : Finset β) {Y : β → (ι → ℝ) → A} {C : β → ℝ}
    {g₀ g₁ : (ι → ℝ) → ℝ} (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i))
    (h₀ : ∀ i ∈ s, ∀ κ, ‖Y i κ‖ ≤ C i * g₀ κ)
    (h₁ : ∀ i ∈ s, ∀ a κ, ‖pderiv a (Y i) κ‖ ≤ C i * g₁ κ)
    (h₂ : ∀ i ∈ s, ∀ a b κ, ‖pderiv b (pderiv a (Y i)) κ‖ ≤ C i) :
    (∀ κ, ‖∑ i ∈ s, Y i κ‖ ≤ (∑ i ∈ s, C i) * g₀ κ) ∧
      (∀ a κ, ‖pderiv a (fun κ ↦ ∑ i ∈ s, Y i κ) κ‖ ≤ (∑ i ∈ s, C i) * g₁ κ) ∧
      ∀ a b κ, ‖pderiv b (pderiv a fun κ ↦ ∑ i ∈ s, Y i κ) κ‖ ≤ ∑ i ∈ s, C i := by
  simpa only [one_smul, norm_one, one_mul] using
    secondOrder_sum_smul s (fun _ ↦ (1 : ℂ)) hY h₀ h₁ h₂

end SecondOrder

/-! ### The curl of a plane -/

theorem norm_single_one_le (i j : ι) : ‖(Matrix.single i j (1 : ℂ) : Matrix ι ι ℂ)‖ ≤ 1 :=
  (Matrix.l2_opNorm_single_le i j (1 : ℂ)).trans_eq norm_one

/-- **The curl of the plane `(μ, ν)` at spacing `η`**, a matrix with the single row `μ`:
`W = u_μ E_{μν} - u_ν E_{μμ}`, `u_a = η⁻¹ (1 - e^{iηk_a})` the gradient symbol; `Wᴴ W` is the
flat Hessian of the plane (`flatPlane_eq`), the symbol of `‖(dA)_{μν}‖²`. -/
noncomputable def curlRow (η : ℝ) (μ ν : ι) (k : ι → ℝ) : Matrix ι ι ℂ :=
  gradEntry η (k μ) • Matrix.single μ ν 1 - gradEntry η (k ν) • Matrix.single μ μ 1

theorem norm_curlRow_le (η : ℝ) (μ ν : ι) (k : ι → ℝ) :
    ‖curlRow η μ ν k‖ ≤ ‖gradEntry η (k μ)‖ + ‖gradEntry η (k ν)‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_single_one_le _ _)

/-- `‖W‖² ≤ 2 ε_η` for `μ ≠ ν`. -/
theorem norm_curlRow_sq_le {μ ν : ι} (hμν : μ ≠ ν) (η : ℝ) (k : ι → ℝ) :
    ‖curlRow η μ ν k‖ ^ 2 ≤ 2 * scaledLaplaceSymbol η k := by
  have h := norm_curlRow_le η μ ν k
  have h2 : ‖gradEntry η (k μ)‖ ^ 2 + ‖gradEntry η (k ν)‖ ^ 2 ≤ scaledLaplaceSymbol η k := by
    rw [← sum_norm_gradEntry_sq]
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a ↦ ‖gradEntry η (k a)‖ ^ 2)
      (Finset.subset_univ {μ, ν}) fun _ _ _ ↦ by positivity
    rwa [Finset.sum_pair hμν] at this
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖gradEntry η (k μ)‖ -
    ‖gradEntry η (k ν)‖)]

omit [Fintype ι] [DecidableEq ι] in
theorem differentiableAt_gradEntry_apply [Finite ι] {η : ℝ} (hη : η ≠ 0) (a : ι) (k : ι → ℝ) :
    DifferentiableAt ℝ (fun k : ι → ℝ ↦ gradEntry η (k a)) k := by
  have := Fintype.ofFinite ι
  have h : DifferentiableAt ℝ (gradEntry η ∘ fun f : ι → ℝ ↦ f a) k :=
    DifferentiableAt.comp k (hasDerivAt_gradEntry hη (k a)).differentiableAt
      (differentiableAt_apply a k)
  exact h

/-- `∂_a W = δ_{aμ} u'(k_μ) E_{μν} - δ_{aν} u'(k_ν) E_{μμ}`, `u'(x) = -i e^{iηx}`. -/
theorem pderiv_curlRow {η : ℝ} (hη : η ≠ 0) (μ ν a : ι) (k : ι → ℝ) :
    pderiv a (curlRow η μ ν) k =
      ((Pi.single a (1 : ℝ) : ι → ℝ) μ) • ((-I * exp (((η * k μ : ℝ) : ℂ) * I)) •
        Matrix.single μ ν (1 : ℂ)) -
      ((Pi.single a (1 : ℝ) : ι → ℝ) ν) • ((-I * exp (((η * k ν : ℝ) : ℂ) * I)) •
        Matrix.single μ μ (1 : ℂ)) := by
  have h₁ := (differentiableAt_gradEntry_apply hη μ k).smul_const (Matrix.single μ ν (1 : ℂ))
  have h₂ := (differentiableAt_gradEntry_apply hη ν k).smul_const (Matrix.single μ μ (1 : ℂ))
  rw [show curlRow η μ ν = fun k ↦ gradEntry η (k μ) • Matrix.single μ ν (1 : ℂ) -
    gradEntry η (k ν) • Matrix.single μ μ (1 : ℂ) from rfl, pderiv_sub h₁ h₂ a,
    pderiv_apply_comp ((hasDerivAt_gradEntry hη (k μ)).smul_const _) a,
    pderiv_apply_comp ((hasDerivAt_gradEntry hη (k ν)).smul_const _) a]

theorem norm_pderiv_curlRow_le {η : ℝ} (hη : η ≠ 0) (μ ν a : ι) (k : ι → ℝ) :
    ‖pderiv a (curlRow η μ ν) k‖ ≤ 2 := by
  rw [pderiv_curlRow hη]
  have hs (b : ι) : ‖((Pi.single a (1 : ℝ) : ι → ℝ) b)‖ ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have he (x : ℝ) : ‖(-I * exp (((η * x : ℝ) : ℂ) * I))‖ = 1 := by
    rw [norm_mul, norm_neg, norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have t (b c : ι) (x : ℝ) : ‖((Pi.single a (1 : ℝ) : ι → ℝ) b) •
      ((-I * exp (((η * x : ℝ) : ℂ) * I)) • Matrix.single μ c (1 : ℂ))‖ ≤ 1 := by
    rw [norm_smul, norm_smul, he, one_mul]
    calc ‖((Pi.single a (1 : ℝ) : ι → ℝ) b)‖ * ‖Matrix.single μ c (1 : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul (hs b) (norm_single_one_le _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine (norm_sub_le _ _).trans ?_
  linarith [t μ ν (k μ), t ν μ (k ν)]

theorem norm_pderiv_pderiv_curlRow_le {η : ℝ} (hη : 0 < η) (μ ν a b : ι) (k : ι → ℝ) :
    ‖pderiv b (pderiv a (curlRow η μ ν)) k‖ ≤ 2 * η := by
  set cμ : ℝ := (Pi.single a (1 : ℝ) : ι → ℝ) μ
  set cν : ℝ := (Pi.single a (1 : ℝ) : ι → ℝ) ν
  set g : ℝ → ℂ := fun x ↦ -I * exp (((η * x : ℝ) : ℂ) * I)
  set E₁ := Matrix.single μ ν (1 : ℂ)
  set E₂ := Matrix.single μ μ (1 : ℂ)
  have e : pderiv a (curlRow η μ ν) = fun k ↦ cμ • (g (k μ) • E₁) - cν • (g (k ν) • E₂) :=
    funext (pderiv_curlRow hη.ne' μ ν a)
  have hg (x : ℝ) : HasDerivAt g ((η : ℂ) * exp (((η * x : ℝ) : ℂ) * I)) x :=
    hasDerivAt_gradEntryDeriv η x
  have d (c : ι) (E : Matrix ι ι ℂ) : DifferentiableAt ℝ (fun k : ι → ℝ ↦ g (k c) • E) k := by
    have h : DifferentiableAt ℝ ((fun x ↦ g x • E) ∘ fun f : ι → ℝ ↦ f c) k :=
      DifferentiableAt.comp k ((hg (k c)).smul_const E).differentiableAt
        (differentiableAt_apply c k)
    exact h
  have dd₁ : DifferentiableAt ℝ (fun k : ι → ℝ ↦ cμ • (g (k μ) • E₁)) k :=
    (d μ E₁).const_smul cμ
  have dd₂ : DifferentiableAt ℝ (fun k : ι → ℝ ↦ cν • (g (k ν) • E₂)) k :=
    (d ν E₂).const_smul cν
  have h₁ : pderiv b (fun k ↦ cμ • (g (k μ) • E₁)) k =
      cμ • ((Pi.single b (1 : ℝ) : ι → ℝ) μ •
        (((η : ℂ) * exp (((η * k μ : ℝ) : ℂ) * I)) • E₁)) := by
    rw [pderiv_const_smul (d μ E₁) cμ b, pderiv_apply_comp ((hg (k μ)).smul_const E₁) b]
  have h₂ : pderiv b (fun k ↦ cν • (g (k ν) • E₂)) k =
      cν • ((Pi.single b (1 : ℝ) : ι → ℝ) ν •
        (((η : ℂ) * exp (((η * k ν : ℝ) : ℂ) * I)) • E₂)) := by
    rw [pderiv_const_smul (d ν E₂) cν b, pderiv_apply_comp ((hg (k ν)).smul_const E₂) b]
  rw [e, pderiv_sub dd₁ dd₂ b, h₁, h₂]
  have hs (a c : ι) : ‖((Pi.single a (1 : ℝ) : ι → ℝ) c)‖ ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have t (c₀ c₁ : ℝ) (h₀ : ‖c₀‖ ≤ 1) (h₁ : ‖c₁‖ ≤ 1) (x : ℝ) (E : Matrix ι ι ℂ)
      (hE : ‖E‖ ≤ 1) : ‖c₀ • (c₁ • (((η : ℂ) * exp (((η * x : ℝ) : ℂ) * I)) • E))‖ ≤ η := by
    rw [norm_smul, norm_smul, norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hη.le]
    calc ‖c₀‖ * (‖c₁‖ * (η * ‖E‖)) ≤ 1 * (1 * (η * 1)) := by gcongr
      _ = η := by ring
  refine (norm_sub_le _ _).trans ?_
  linarith [t cμ _ (hs a μ) (hs b μ) (k μ) E₁ (norm_single_one_le _ _),
    t cν _ (hs a ν) (hs b ν) (k ν) E₂ (norm_single_one_le _ _)]


/-! ### The flat Hessian of a plane -/

/-- **The flat Hessian of the plane `(μ, ν)` at spacing `η`**: `Wᴴ W`, `W = curlRow η μ ν`. -/
noncomputable def flatPlane (η : ℝ) (μ ν : ι) (k : ι → ℝ) : Matrix ι ι ℂ :=
  (curlRow η μ ν k)ᴴ * curlRow η μ ν k

/-- `η⁻² 2(1 - cos ηx) = |η⁻¹ (1 - e^{iηx})|²`. -/
theorem gradEntry_mul_star (η x : ℝ) :
    star (gradEntry η x) * gradEntry η x =
      ((((η ^ 2)⁻¹ * (2 * (1 - Real.cos (η * x)))) : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_gradEntry_sq,
    Real.sin_sq_eq_half_sub, show 2 * (η * x / 2) = η * x by ring]
  push_cast
  ring

/-- `conj(η⁻¹(1 - e^{iηx})) η⁻¹(1 - e^{iηy})` in exponentials. -/
theorem star_gradEntry_mul_gradEntry (η x y : ℝ) :
    star (gradEntry η x) * gradEntry η y = (((η ^ 2)⁻¹ : ℝ) : ℂ) *
      (1 - exp (((η * y : ℝ) : ℂ) * I) - exp (-(((η * x : ℝ) : ℂ) * I)) +
        exp (((η * y - η * x : ℝ) : ℂ) * I)) := by
  have h : star (gradEntry η x) = ((η⁻¹ : ℝ) : ℂ) * (1 - exp (-((η * x : ℝ) : ℂ) * I)) := by
    rw [gradEntry, star_mul', _root_.star_sub, _root_.star_one, Complex.star_def,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_ofReal, mul_neg, neg_mul]
  rw [h, gradEntry, show (((η * y - η * x : ℝ) : ℂ) * I) =
    ((η * y : ℝ) : ℂ) * I + -(((η * x : ℝ) : ℂ) * I) by push_cast; ring, Complex.exp_add, ← neg_mul]
  push_cast
  ring

omit [Fintype ι] in
theorem curlRow_apply_self (η : ℝ) (μ ν : ι) (k : ι → ℝ) (s : ι) :
    curlRow η μ ν k μ s =
      (if s = ν then gradEntry η (k μ) else 0) - (if s = μ then gradEntry η (k ν) else 0) := by
  simp only [curlRow, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, true_and,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

theorem flatPlane_apply (η : ℝ) (μ ν : ι) (k : ι → ℝ) (r s : ι) :
    flatPlane η μ ν k r s = star (curlRow η μ ν k μ r) * curlRow η μ ν k μ s := by
  rw [flatPlane, Matrix.mul_apply, Finset.sum_eq_single μ
    (fun b _ hb ↦ by simp [curlRow, Ne.symm hb]) (by simp)]
  rfl

/-- **The flat Hessian of a plane is the plane block at zero curvature**:
`Wᴴ W = η⁻² planeBlock q c 0 μ ν (η k)` for `μ ≠ ν`. -/
theorem flatPlane_eq {μ ν : ι} (hμν : μ ≠ ν) (q c η : ℝ) (k : ι → ℝ) :
    flatPlane η μ ν k = (((η ^ 2)⁻¹ : ℝ) : ℂ) • planeBlock q c 0 μ ν (η • k) := by
  ext r s
  rw [flatPlane_apply, curlRow_apply_self, curlRow_apply_self, Matrix.smul_apply, smul_eq_mul]
  simp only [planeBlock, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, diagPlaneTerm, offPlaneTerm,
    mul_zero, zero_div, Real.cos_zero, add_zero, mul_one, Complex.ofReal_zero, neg_zero,
    zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_one]
  by_cases hrμ : r = μ <;> by_cases hrν : r = ν <;> by_cases hsμ : s = μ <;>
    by_cases hsν : s = ν
  all_goals first
    | exact absurd (hrμ.symm.trans hrν) hμν
    | exact absurd (hsμ.symm.trans hsν) hμν
    | skip
  all_goals simp only [hrμ, hrν, hsμ, hsν, hμν, hμν.symm, and_true, and_false, ↓reduceIte,
    sub_zero, zero_sub, star_neg, star_zero, neg_mul, mul_neg, neg_neg, zero_mul, mul_zero,
    neg_zero]
  all_goals first
    | rw [gradEntry_mul_star, Complex.ofReal_mul]
    | (rw [star_gradEntry_mul_gradEntry]; ring)

/-! ### The flat Hessian of a plane at unit spacing vanishes to second order -/

section Unit

omit [DecidableEq ι] in
theorem scaledLaplaceSymbol_one (κ : ι → ℝ) :
    scaledLaplaceSymbol 1 κ = latticeLaplaceSymbol κ := by
  simp [scaledLaplaceSymbol]

theorem norm_gradEntry_one_le (x : ℝ) : ‖gradEntry 1 x‖ ≤ 2 := by
  have h := norm_gradEntry_sq 1 x
  have hs := Real.sin_sq_le_one (1 * x / 2)
  have h4 : ‖gradEntry 1 x‖ ^ 2 ≤ 4 := by
    rw [h]
    simp only [one_pow, inv_one, one_mul] at hs ⊢
    linarith
  nlinarith [norm_nonneg (gradEntry 1 x)]

theorem norm_curlRow_one_le (μ ν : ι) (κ : ι → ℝ) : ‖curlRow 1 μ ν κ‖ ≤ 4 := by
  linarith [norm_curlRow_le 1 μ ν κ, norm_gradEntry_one_le (κ μ), norm_gradEntry_one_le (κ ν)]

theorem norm_curlRow_one_le_sqrt {μ ν : ι} (hμν : μ ≠ ν) (κ : ι → ℝ) :
    ‖curlRow 1 μ ν κ‖ ≤ 2 * Real.sqrt (latticeLaplaceSymbol κ) := by
  have h := norm_curlRow_sq_le hμν 1 κ
  rw [scaledLaplaceSymbol_one] at h
  have h' : ‖curlRow 1 μ ν κ‖ ^ 2 ≤ 2 ^ 2 * latticeLaplaceSymbol κ := by
    nlinarith [latticeLaplaceSymbol_nonneg κ]
  have := Real.abs_le_sqrt h'
  rwa [abs_of_nonneg (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq zero_le_two] at this

theorem contDiff_curlRow (η : ℝ) (μ ν : ι) : ContDiff ℝ ∞ (curlRow η μ ν) := by
  have h (a : ι) : ContDiff ℝ ∞ fun k : ι → ℝ ↦ gradEntry η (k a) := by
    unfold gradEntry
    fun_prop
  exact ((h μ).smul contDiff_const).sub ((h ν).smul contDiff_const)

/-- **The flat Hessian of a plane vanishes to second order at zero momentum**, at unit spacing:
`‖Wᴴ W‖ ≤ 24 ε`, `‖∂(Wᴴ W)‖ ≤ 24 ε^{1/2}`, `‖∂²(Wᴴ W)‖ ≤ 24`. -/
theorem flatPlane_one_bounds {μ ν : ι} (hμν : μ ≠ ν) :
    (∀ κ, ‖flatPlane 1 μ ν κ‖ ≤ 24 * latticeLaplaceSymbol κ) ∧
      (∀ a κ, ‖pderiv a (flatPlane 1 μ ν) κ‖ ≤ 24 * Real.sqrt (latticeLaplaceSymbol κ)) ∧
      ∀ a b κ, ‖pderiv b (pderiv a (flatPlane 1 μ ν)) κ‖ ≤ 24 := by
  have e : flatPlane 1 μ ν = fun κ ↦ (curlRow 1 μ ν κ)ᴴ * curlRow 1 μ ν κ := rfl
  have hW := contDiff_curlRow 1 μ ν
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have nm (X Y : Matrix ι ι ℂ) : ‖Xᴴ * Y‖ ≤ ‖X‖ * ‖Y‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose X]
    exact norm_mul_le _ _
  refine ⟨fun κ ↦ ?_, fun a κ ↦ ?_, fun a b κ ↦ ?_⟩
  · have h := norm_curlRow_sq_le hμν 1 κ
    rw [scaledLaplaceSymbol_one] at h
    rw [e]
    simp only
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith [latticeLaplaceSymbol_nonneg κ]
  · rw [e, pderiv_conjTranspose_mul_self (differentiableAt_of_contDiff hW κ) a]
    have hs := Real.sqrt_nonneg (latticeLaplaceSymbol κ)
    have hw := norm_curlRow_one_le_sqrt hμν κ
    have hd := norm_pderiv_curlRow_le h1 μ ν a κ
    refine (norm_add_le _ _).trans ?_
    have t₁ := (nm (pderiv a (curlRow 1 μ ν) κ) (curlRow 1 μ ν κ)).trans
      (mul_le_mul hd hw (norm_nonneg _) zero_le_two)
    have t₂ := (nm (curlRow 1 μ ν κ) (pderiv a (curlRow 1 μ ν) κ)).trans
      (mul_le_mul hw hd (norm_nonneg _) (by positivity))
    nlinarith
  · rw [e, pderiv_pderiv_conjTranspose_mul_self hW a b κ]
    have hw := norm_curlRow_one_le μ ν κ
    have hda := norm_pderiv_curlRow_le h1 μ ν a κ
    have hdb := norm_pderiv_curlRow_le h1 μ ν b κ
    have hdd := norm_pderiv_pderiv_curlRow_le zero_lt_one μ ν a b κ
    rw [mul_one] at hdd
    have n0 := norm_nonneg (curlRow 1 μ ν κ)
    have na := norm_nonneg (pderiv a (curlRow 1 μ ν) κ)
    have nb := norm_nonneg (pderiv b (curlRow 1 μ ν) κ)
    have t₁ := (nm (pderiv b (pderiv a (curlRow 1 μ ν)) κ) (curlRow 1 μ ν κ)).trans
      (mul_le_mul hdd hw n0 zero_le_two)
    have t₂ := (nm (pderiv a (curlRow 1 μ ν) κ) (pderiv b (curlRow 1 μ ν) κ)).trans
      (mul_le_mul hda hdb nb zero_le_two)
    have t₃ := (nm (pderiv b (curlRow 1 μ ν) κ) (pderiv a (curlRow 1 μ ν) κ)).trans
      (mul_le_mul hdb hda na zero_le_two)
    have t₄ := (nm (curlRow 1 μ ν κ) (pderiv b (pderiv a (curlRow 1 μ ν)) κ)).trans
      (mul_le_mul hw hdd (norm_nonneg _) (by norm_num))
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t₁ t₂))
      ((norm_add_le _ _).trans (add_le_add t₃ t₄)))).trans ?_
    norm_num

end Unit

/-! ### The plane block to second order in the curvature -/

section PlaneParts

variable (q c : ℝ)

omit [Fintype ι] [DecidableEq ι] in
theorem diagPlaneTermDeriv_zero (F κ' : ℝ) :
    diagPlaneTermDeriv q c F κ' 0 = q * F * Real.sin κ' := by
  simp only [diagPlaneTermDeriv, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero, zero_add,
    one_mul, add_zero]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The first derivative at `0` of an off-diagonal plaquette term. -/
theorem hasDerivAt_offPlaneTerm_zero (F κρ κσ : ℝ) :
    HasDerivAt (fun t ↦ offPlaneTerm q c (t * F) κρ κσ)
      (-((q * F / 2 : ℝ) : ℂ) * I * (exp ((κρ : ℂ) * I) + 1 + exp (-(κσ : ℂ) * I))) 0 := by
  refine (hasDerivAt_offPlaneTerm q c F κρ κσ 0).congr_deriv ?_
  simp only [offTermDeriv, zero_mul, Real.sin_zero, mul_zero, Real.cos_zero, Complex.ofReal_zero,
    neg_zero, Complex.exp_zero, Complex.ofReal_one, one_mul, mul_one, zero_add]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The second derivative at `0` of a diagonal plaquette term. -/
theorem hasDerivAt_deriv_diagPlaneTerm_zero (F κ' : ℝ) :
    HasDerivAt (deriv fun t ↦ ((diagPlaneTerm q c (t * F) κ' : ℝ) : ℂ))
      ((-(2 * ((c ^ 2 + q ^ 2 / 4) * F ^ 2 * (1 - Real.cos κ'))) : ℝ) : ℂ) 0 := by
  rw [show (deriv fun t ↦ ((diagPlaneTerm q c (t * F) κ' : ℝ) : ℂ)) =
      fun s ↦ ((diagPlaneTermDeriv q c F κ' s : ℝ) : ℂ) from
    funext fun s ↦ (hasDerivAt_diagPlaneTerm q c F κ' s).ofReal_comp.deriv]
  exact (hasDerivAt_diagPlaneTermDeriv_zero q c F κ').ofReal_comp

omit [Fintype ι] [DecidableEq ι] in
/-- The second derivative at `0` of an off-diagonal plaquette term: that of `offTermDeriv`
(`hasDerivAt_offTermDeriv_zero`) less its gauge-fixing part. -/
theorem hasDerivAt_deriv_offPlaneTerm_zero (F κρ κσ : ℝ) :
    HasDerivAt (deriv fun t ↦ offPlaneTerm q c (t * F) κρ κσ)
      (-((c ^ 2 * F ^ 2 : ℝ) : ℂ) * (exp ((κρ : ℂ) * I) - 1 + exp (-(κσ : ℂ) * I) -
        exp (((κρ - κσ : ℝ) : ℂ) * I)) -
        ((q ^ 2 * F ^ 2 / 4 : ℝ) : ℂ) * (exp ((κρ : ℂ) * I) - 1 + exp (-(κσ : ℂ) * I))) 0 := by
  set E := exp (((κρ - κσ : ℝ) : ℂ) * I)
  rw [show (deriv fun t ↦ offPlaneTerm q c (t * F) κρ κσ) = fun s ↦ offTermDeriv q c F κρ κσ s -
      E * (-((q * F / 2 : ℝ) : ℂ) * I * exp (-((s * (q * F / 2) : ℝ) : ℂ) * I)) from
    funext fun s ↦ (hasDerivAt_offPlaneTerm q c F κρ κσ s).deriv]
  have hg : HasDerivAt
      (fun s : ℝ ↦ E * (-((q * F / 2 : ℝ) : ℂ) * I * exp (-((s * (q * F / 2) : ℝ) : ℂ) * I)))
      (-((q ^ 2 * F ^ 2 / 4 : ℝ) : ℂ) * E) 0 := by
    have h := ((hasDerivAt_cexp_mul_I (-(q * F / 2)) 0).const_mul
      (-((q * F / 2 : ℝ) : ℂ) * I)).const_mul E
    rw [show (fun s : ℝ ↦ E * (-((q * F / 2 : ℝ) : ℂ) * I *
        exp (-((s * (q * F / 2) : ℝ) : ℂ) * I))) = fun s ↦ E * (-((q * F / 2 : ℝ) : ℂ) * I *
        exp (((s * -(q * F / 2) : ℝ) : ℂ) * I)) by
      funext s
      push_cast
      ring_nf]
    refine h.congr_deriv ?_
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  refine ((hasDerivAt_offTermDeriv_zero q c F κρ κσ).sub hg).congr_deriv ?_
  ring

/-- The coefficient of `f_{μν}` in the symbol of degree one of the plane block `(μ, ν)`, on the
row `μ`: `q sin κ_ν` at `(μ, μ)`, `-(iq/2)(e^{iκ_μ} + 1 + e^{-iκ_ν})` at `(μ, ν)`. -/
noncomputable def planeH1Coeff (μ ν : ι) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  ((q * Real.sin (κ ν) : ℝ) : ℂ) • Matrix.single μ μ 1 +
    (-((q / 2 : ℝ) : ℂ) * I * (exp ((κ μ : ℂ) * I) + 1 + exp (-(κ ν : ℂ) * I))) •
      Matrix.single μ ν 1

/-- The coefficient of `f_{μν}²` in the symbol of degree two of the plane block `(μ, ν)`, on the
row `μ`. -/
noncomputable def planeH2Coeff (μ ν : ι) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  ((-((c ^ 2 + q ^ 2 / 4) * (1 - Real.cos (κ ν))) : ℝ) : ℂ) • Matrix.single μ μ 1 +
    ((1 / 2 : ℂ) * (-((c ^ 2 : ℝ) : ℂ) * (exp ((κ μ : ℂ) * I) - 1 + exp (-(κ ν : ℂ) * I) -
      exp (((κ μ - κ ν : ℝ) : ℂ) * I)) -
      ((q ^ 2 / 4 : ℝ) : ℂ) * (exp ((κ μ : ℂ) * I) - 1 + exp (-(κ ν : ℂ) * I)))) •
      Matrix.single μ ν 1

/-- **The symbol of degree one of the plane block** `(μ, ν)`, linear in the curvature. -/
noncomputable def planeH1 (f : ι → ι → ℝ) (μ ν : ι) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  ((f μ ν : ℝ) : ℂ) • planeH1Coeff q μ ν κ + ((f ν μ : ℝ) : ℂ) • planeH1Coeff q ν μ κ

/-- **The symbol of degree two of the plane block** `(μ, ν)`, quadratic in the curvature. -/
noncomputable def planeH2 (f : ι → ι → ℝ) (μ ν : ι) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  ((f μ ν ^ 2 : ℝ) : ℂ) • planeH2Coeff q c μ ν κ + ((f ν μ ^ 2 : ℝ) : ℂ) • planeH2Coeff q c ν μ κ

omit [Fintype ι] in
/-- **The plane block to first order**: `s ↦ planeBlock q c (s f) μ ν κ` has derivative
`planeH1 q f μ ν κ` at `0`. -/
theorem hasDerivAt_planeBlock_apply {μ ν : ι} (hμν : μ ≠ ν) (f : ι → ι → ℝ) (κ : ι → ℝ)
    (r σ : ι) :
    HasDerivAt (fun s : ℝ ↦ planeBlock q c (s • f) μ ν κ r σ) (planeH1 q f μ ν κ r σ) 0 := by
  by_cases hrμ : r = μ <;> by_cases hrν : r = ν <;> by_cases hsμ : σ = μ <;>
    by_cases hsν : σ = ν
  all_goals first
    | exact absurd (hrμ.symm.trans hrν) hμν
    | exact absurd (hsμ.symm.trans hsν) hμν
    | skip
  all_goals simp only [planeBlock, planeH1, planeH1Coeff, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply, Pi.smul_apply, smul_eq_mul, eq_comm (a := μ) (b := r),
    eq_comm (a := μ) (b := σ), eq_comm (a := ν) (b := r), eq_comm (a := ν) (b := σ), hrμ, hrν,
    hsμ, hsν, hμν, hμν.symm, and_self, and_true, and_false, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add]
  all_goals first
    | exact hasDerivAt_const _ _
    | (refine (hasDerivAt_diagPlaneTerm q c _ _ 0).ofReal_comp.congr_deriv ?_
       rw [diagPlaneTermDeriv_zero]; push_cast; ring)
    | (refine (hasDerivAt_offPlaneTerm_zero q c _ _ _).congr_deriv ?_; push_cast; ring)

omit [Fintype ι] in
/-- **The plane block to second order**: the derivative at `0` of
`s ↦ ∂_s planeBlock q c (s f) μ ν κ` is `2 planeH2 q c f μ ν κ`. -/
theorem hasDerivAt_deriv_planeBlock_apply {μ ν : ι} (hμν : μ ≠ ν) (f : ι → ι → ℝ)
    (κ : ι → ℝ) (r σ : ι) :
    HasDerivAt (deriv fun s : ℝ ↦ planeBlock q c (s • f) μ ν κ r σ)
      (2 * planeH2 q c f μ ν κ r σ) 0 := by
  by_cases hrμ : r = μ <;> by_cases hrν : r = ν <;> by_cases hsμ : σ = μ <;>
    by_cases hsν : σ = ν
  all_goals first
    | exact absurd (hrμ.symm.trans hrν) hμν
    | exact absurd (hsμ.symm.trans hsν) hμν
    | skip
  all_goals simp only [planeBlock, planeH2, planeH2Coeff, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply, Pi.smul_apply, smul_eq_mul, eq_comm (a := μ) (b := r),
    eq_comm (a := μ) (b := σ), eq_comm (a := ν) (b := r), eq_comm (a := ν) (b := σ), hrμ, hrν,
    hsμ, hsν, hμν, hμν.symm, and_self, and_true, and_false, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add]
  all_goals first
    | (simp only [deriv_const']; exact hasDerivAt_const _ _)
    | (refine (hasDerivAt_deriv_diagPlaneTerm_zero q c _ _).congr_deriv ?_; push_cast; ring)
    | (refine (hasDerivAt_deriv_offPlaneTerm_zero q c _ _ _).congr_deriv ?_; push_cast; ring)

omit [Fintype ι] in
/-- The entries of `s ↦ planeBlock q c (s f) μ ν κ` are differentiable. -/
theorem differentiable_planeBlock_apply (f : ι → ι → ℝ) (μ ν : ι) (κ : ι → ℝ) (r σ : ι) :
    Differentiable ℝ fun s : ℝ ↦ planeBlock q c (s • f) μ ν κ r σ := by
  intro s
  simp only [planeBlock, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · exact (hasDerivAt_diagPlaneTerm q c _ _ s).ofReal_comp.differentiableAt
  · exact (hasDerivAt_diagPlaneTerm q c _ _ s).ofReal_comp.differentiableAt
  · exact (hasDerivAt_offPlaneTerm q c _ _ _ s).differentiableAt
  · exact (hasDerivAt_offPlaneTerm q c _ _ _ s).differentiableAt
  · exact differentiableAt_const _

end PlaneParts

/-! ### The weighted Hessian and its natural bounds -/

section Coefficients

variable (q c : ℝ)

theorem contDiff_planeH1Coeff (μ ν : ι) : ContDiff ℝ ∞ (planeH1Coeff q μ ν) := by
  unfold planeH1Coeff
  fun_prop

theorem contDiff_planeH2Coeff (μ ν : ι) : ContDiff ℝ ∞ (planeH2Coeff q c μ ν) := by
  unfold planeH2Coeff
  fun_prop

omit [Fintype ι] in
/-- **The coefficients of the plane symbol of degree one are `2π`-periodic.** -/
theorem isPeriodic_planeH1Coeff (μ ν : ι) : IsPeriodic (planeH1Coeff q μ ν) := fun a κ ↦ by
  simp only [planeH1Coeff, sin_add_single_two_pi, exp_add_single_two_pi,
    exp_neg_add_single_two_pi]

omit [Fintype ι] in
/-- **The coefficients of the plane symbol of degree two are `2π`-periodic.** -/
theorem isPeriodic_planeH2Coeff (μ ν : ι) : IsPeriodic (planeH2Coeff q c μ ν) := fun a κ ↦ by
  simp only [planeH2Coeff, cos_add_single_two_pi, exp_add_single_two_pi,
    exp_neg_add_single_two_pi, exp_sub_add_single_two_pi]

theorem contDiff_flatPlane (η : ℝ) (μ ν : ι) : ContDiff ℝ ∞ (flatPlane η μ ν) := by
  have hW := contDiff_curlRow η μ ν
  have hWs : ContDiff ℝ ∞ fun k ↦ (curlRow η μ ν k)ᴴ :=
    (((starL' ℝ : Matrix ι ι ℂ ≃L[ℝ] Matrix ι ι ℂ) :
      Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ).contDiff).comp hW
  exact hWs.mul hW

end Coefficients

section Weighted

variable [LinearOrder ι] (q c : ℝ)

/-- **The symbol of the weighted Hessian** `O = ∑_{μ<ν} (h_μ + h_ν) H_{μν}` on the constant
curvature `f`, in the sector of charge `q` and centre `c`: the plane blocks
(`hermPart_planeKernelSymbol`) weighted by the orientation weights `h`. -/
noncomputable def weightedHessianSymbol (h : ι → ℝ) (f : ι → ι → ℝ) (κ : ι → ℝ) :
    Matrix ι ι ℂ :=
  ∑ μ, ∑ ν ∈ univ.filter (μ < ·), ((h μ + h ν : ℝ) : ℂ) • planeBlock q c f μ ν κ

/-- **The symbol of degree one of the weighted Hessian**, linear in the curvature. -/
noncomputable def weightedH1 (h : ι → ℝ) (f : ι → ι → ℝ) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  ∑ μ, ∑ ν ∈ univ.filter (μ < ·), ((h μ + h ν : ℝ) : ℂ) • planeH1 q f μ ν κ

/-- **The symbol of degree two of the weighted Hessian**, quadratic in the curvature. -/
noncomputable def weightedH2 (h : ι → ℝ) (f : ι → ι → ℝ) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  ∑ μ, ∑ ν ∈ univ.filter (μ < ·), ((h μ + h ν : ℝ) : ℂ) • planeH2 q c f μ ν κ

/-- **The weighted Hessian to first order**: `s ↦ O(s f)` has derivative `O⁽¹⁾(f)` at `0`. -/
theorem hasDerivAt_weightedHessianSymbol_apply (h : ι → ℝ) (f : ι → ι → ℝ) (κ : ι → ℝ)
    (r σ : ι) :
    HasDerivAt (fun s : ℝ ↦ weightedHessianSymbol q c h (s • f) κ r σ)
      (weightedH1 q h f κ r σ) 0 := by
  simp only [weightedHessianSymbol, weightedH1, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact HasDerivAt.fun_sum fun μ _ ↦ HasDerivAt.fun_sum fun ν hν ↦
    (hasDerivAt_planeBlock_apply q c (mem_filter.1 hν).2.ne f κ r σ).const_mul _

/-- **The weighted Hessian to second order**: the derivative at `0` of `s ↦ ∂_s O(s f)` is
`2 O⁽²⁾(f)`. -/
theorem hasDerivAt_deriv_weightedHessianSymbol_apply (h : ι → ℝ) (f : ι → ι → ℝ)
    (κ : ι → ℝ) (r σ : ι) :
    HasDerivAt (deriv fun s : ℝ ↦ weightedHessianSymbol q c h (s • f) κ r σ)
      (2 * weightedH2 q c h f κ r σ) 0 := by
  have e : (deriv fun s : ℝ ↦ weightedHessianSymbol q c h (s • f) κ r σ) = fun s ↦
      ∑ μ, ∑ ν ∈ univ.filter (μ < ·), ((h μ + h ν : ℝ) : ℂ) *
        deriv (fun s : ℝ ↦ planeBlock q c (s • f) μ ν κ r σ) s := by
    funext s
    simp only [weightedHessianSymbol, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (HasDerivAt.fun_sum fun μ _ ↦ HasDerivAt.fun_sum fun ν _ ↦
      ((differentiable_planeBlock_apply q c f μ ν κ r σ s).hasDerivAt).const_mul _).deriv
  rw [e]
  simp only [weightedH2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact HasDerivAt.fun_sum fun μ _ ↦ HasDerivAt.fun_sum fun ν hν ↦
    ((hasDerivAt_deriv_planeBlock_apply q c (mem_filter.1 hν).2.ne f κ r σ).const_mul
      _).congr_deriv (mul_left_comm _ _ _)

/-- **The flat weighted Hessian is a weighted sum of squares of curls**:
`O(0) = ∑_{μ<ν} (h_μ + h_ν) Wᴴ W` at unit spacing (`flatPlane_eq`). -/
theorem weightedHessianSymbol_zero (h : ι → ℝ) (κ : ι → ℝ) :
    weightedHessianSymbol q c h 0 κ =
      ∑ μ, ∑ ν ∈ univ.filter (μ < ·), ((h μ + h ν : ℝ) : ℂ) • flatPlane 1 μ ν κ := by
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν hν ↦ ?_
  rw [flatPlane_eq (mem_filter.1 hν).2.ne q c 1 κ]
  simp

/-- **The jet of the weighted Hessian at spacing `η`**, in physical units:
`(η⁻² O(0)(η ·), O⁽¹⁾(η ·), η² O⁽²⁾(η ·))`, with `O⁽¹⁾` and `2 O⁽²⁾` the first and second
derivatives at `0` of `s ↦ O(s f)` (`hasDerivAt_weightedHessianSymbol_apply`,
`hasDerivAt_deriv_weightedHessianSymbol_apply`). -/
noncomputable def weightedHessianJet (h : ι → ℝ) (f : ι → ι → ℝ) (η : ℝ) :
    Jet ι (Matrix ι ι ℂ) :=
  ⟨fun k ↦ ((η ^ 2)⁻¹ : ℝ) • weightedHessianSymbol q c h 0 (η • k),
    fun k ↦ weightedH1 q h f (η • k), fun k ↦ (η ^ 2 : ℝ) • weightedH2 q c h f (η • k)⟩

/-- **The degree-zero part of the weighted Hessian at spacing `η` is
`∑_{μ<ν} (h_μ + h_ν) d_{μν}ᴴ d_{μν}`**, `d_{μν} = curlRow η μ ν` the curl at spacing `η`. -/
theorem weightedHessianJet_c₀ (h : ι → ℝ) (f : ι → ι → ℝ) (η : ℝ) (k : ι → ℝ) :
    (weightedHessianJet q c h f η).c₀ k =
      ∑ μ, ∑ ν ∈ univ.filter (μ < ·), ((h μ + h ν : ℝ) : ℂ) • flatPlane η μ ν k := by
  simp only [weightedHessianJet, weightedHessianSymbol, Finset.smul_sum]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν hν ↦ ?_
  rw [flatPlane_eq (mem_filter.1 hν).2.ne q c η k]
  simp only [Complex.coe_smul]
  exact smul_comm _ _ _

/-- **The flat weighted Hessian vanishes to second order at zero momentum**:
`‖O(0)‖ ≤ 24 S ε`, `‖∂ O(0)‖ ≤ 24 S ε^{1/2}`, `‖∂² O(0)‖ ≤ 24 S`, `S = ∑_{μ<ν} |h_μ + h_ν|`. -/
theorem weightedHessianSymbol_zero_bounds (h : ι → ℝ) :
    (∀ κ, ‖weightedHessianSymbol q c h 0 κ‖ ≤
        (24 * ∑ μ, ∑ ν ∈ univ.filter (μ < ·), |h μ + h ν|) * latticeLaplaceSymbol κ) ∧
      (∀ a κ, ‖pderiv a (weightedHessianSymbol q c h 0) κ‖ ≤
        (24 * ∑ μ, ∑ ν ∈ univ.filter (μ < ·), |h μ + h ν|) *
          Real.sqrt (latticeLaplaceSymbol κ)) ∧
      ∀ a b κ, ‖pderiv b (pderiv a (weightedHessianSymbol q c h 0)) κ‖ ≤
        24 * ∑ μ, ∑ ν ∈ univ.filter (μ < ·), |h μ + h ν| := by
  have e : weightedHessianSymbol q c h 0 = fun κ ↦
      ∑ μ, ∑ ν ∈ univ.filter (μ < ·), ((h μ + h ν : ℝ) : ℂ) • flatPlane 1 μ ν κ :=
    funext (weightedHessianSymbol_zero q c h)
  have hc : 24 * ∑ μ, ∑ ν ∈ univ.filter (μ < ·), |h μ + h ν| =
      ∑ μ, ∑ ν ∈ univ.filter (μ < ·), ‖((h μ + h ν : ℝ) : ℂ)‖ * 24 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, Finset.mul_sum]
    exact sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ mul_comm _ _
  have inner (μ : ι) := secondOrder_sum_smul (univ.filter (μ < ·))
    (fun ν ↦ ((h μ + h ν : ℝ) : ℂ)) (Y := fun ν ↦ flatPlane 1 μ ν) (C := fun _ ↦ 24)
    (g₀ := latticeLaplaceSymbol) (g₁ := fun κ ↦ Real.sqrt (latticeLaplaceSymbol κ))
    (fun ν _ ↦ contDiff_flatPlane 1 μ ν)
    (fun ν hν ↦ (flatPlane_one_bounds (mem_filter.1 hν).2.ne).1)
    (fun ν hν ↦ (flatPlane_one_bounds (mem_filter.1 hν).2.ne).2.1)
    (fun ν hν ↦ (flatPlane_one_bounds (mem_filter.1 hν).2.ne).2.2)
  have outer := secondOrder_sum univ
    (Y := fun μ κ ↦ ∑ ν ∈ univ.filter (μ < ·), ((h μ + h ν : ℝ) : ℂ) • flatPlane 1 μ ν κ)
    (fun μ _ ↦ ContDiff.sum fun ν _ ↦ (contDiff_flatPlane 1 μ ν).const_smul _)
    (fun μ _ ↦ (inner μ).1) (fun μ _ ↦ (inner μ).2.1) (fun μ _ ↦ (inner μ).2.2)
  rw [e, hc]
  exact outer

/-- **The symbol of degree one of the weighted Hessian is bounded linearly in the curvature**,
with its first derivatives: `‖∂^α O⁽¹⁾‖ ≤ C S F`, `|α| ≤ 1`, whenever `|f_{ab}| ≤ F`. -/
theorem exists_derivBound_weightedH1 : ∃ C, 0 ≤ C ∧ ∀ (h : ι → ℝ) (f : ι → ι → ℝ) (F : ℝ),
    (∀ a b, |f a b| ≤ F) → DerivBound (fun _ ↦ (1 : ℝ)) 0 1
      (C * (∑ μ, ∑ ν ∈ univ.filter (μ < ·), |h μ + h ν|) * F) (weightedH1 q h f) := by
  choose C hC0 hC using fun i : ι × ι ↦ exists_derivBound_of_periodic (w := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) 1 (contDiff_planeH1Coeff q i.1 i.2) (isPeriodic_planeH1Coeff q i.1 i.2)
  set K := ∑ i, C i
  have hK (i : ι × ι) : C i ≤ K :=
    Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i)
  refine ⟨2 * K, mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ hC0 i),
    fun h f F hf ↦ ?_⟩
  have hp (μ ν : ι) : ContDiff ℝ ∞ (planeH1 q f μ ν) :=
    ((contDiff_planeH1Coeff q μ ν).const_smul _).add ((contDiff_planeH1Coeff q ν μ).const_smul _)
  have bp (μ ν : ι) : DerivBound (fun _ ↦ (1 : ℝ)) 0 1 (2 * K * F) (planeH1 q f μ ν) := by
    have b := ((hC (μ, ν)).smul (contDiff_planeH1Coeff q μ ν) ((f μ ν : ℝ) : ℂ)).add
      ((contDiff_planeH1Coeff q μ ν).const_smul _) ((contDiff_planeH1Coeff q ν μ).const_smul _)
      ((hC (ν, μ)).smul (contDiff_planeH1Coeff q ν μ) ((f ν μ : ℝ) : ℂ))
    refine b.mono (fun _ ↦ zero_lt_one) ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [hf μ ν, hf ν μ, hK (μ, ν), hK (ν, μ), hC0 (μ, ν), hC0 (ν, μ), abs_nonneg (f μ ν),
      abs_nonneg (f ν μ)]
  have b := DerivBound.sum (w := fun _ ↦ (1 : ℝ)) (k := 0) (N := 1) univ
    (Y := fun μ κ ↦ ∑ ν ∈ univ.filter (μ < ·), ((h μ + h ν : ℝ) : ℂ) • planeH1 q f μ ν κ)
    (fun μ _ ↦ ContDiff.sum fun ν _ ↦ (hp μ ν).const_smul _)
    (fun μ _ ↦ DerivBound.sum _ (fun ν _ ↦ (hp μ ν).const_smul _)
      fun ν _ ↦ (bp μ ν).smul (hp μ ν) _)
  refine b.mono (fun _ ↦ zero_lt_one) (le_of_eq ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_mul]
  ring

/-- **The symbol of degree two of the weighted Hessian is bounded quadratically in the
curvature**: `‖O⁽²⁾‖ ≤ C S F²` whenever `|f_{ab}| ≤ F`. -/
theorem exists_derivBound_weightedH2 : ∃ C, 0 ≤ C ∧ ∀ (h : ι → ℝ) (f : ι → ι → ℝ) (F : ℝ),
    (∀ a b, |f a b| ≤ F) → DerivBound (fun _ ↦ (1 : ℝ)) 0 0
      (C * (∑ μ, ∑ ν ∈ univ.filter (μ < ·), |h μ + h ν|) * F ^ 2) (weightedH2 q c h f) := by
  choose C hC0 hC using fun i : ι × ι ↦ exists_derivBound_of_periodic (w := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) 0 (contDiff_planeH2Coeff q c i.1 i.2)
    (isPeriodic_planeH2Coeff q c i.1 i.2)
  set K := ∑ i, C i
  have hK (i : ι × ι) : C i ≤ K :=
    Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i)
  refine ⟨2 * K, mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ hC0 i),
    fun h f F hf ↦ ?_⟩
  have hsq (a b : ι) : f a b ^ 2 ≤ F ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf a b) 2
  have hp (μ ν : ι) : ContDiff ℝ ∞ (planeH2 q c f μ ν) :=
    ((contDiff_planeH2Coeff q c μ ν).const_smul _).add
      ((contDiff_planeH2Coeff q c ν μ).const_smul _)
  have bp (μ ν : ι) : DerivBound (fun _ ↦ (1 : ℝ)) 0 0 (2 * K * F ^ 2) (planeH2 q c f μ ν) := by
    have b := ((hC (μ, ν)).smul (contDiff_planeH2Coeff q c μ ν) ((f μ ν ^ 2 : ℝ) : ℂ)).add
      ((contDiff_planeH2Coeff q c μ ν).const_smul _)
      ((contDiff_planeH2Coeff q c ν μ).const_smul _)
      ((hC (ν, μ)).smul (contDiff_planeH2Coeff q c ν μ) ((f ν μ ^ 2 : ℝ) : ℂ))
    refine b.mono (fun _ ↦ zero_lt_one) ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hsq μ ν, hsq ν μ, hK (μ, ν), hK (ν, μ), hC0 (μ, ν), hC0 (ν, μ),
      sq_nonneg (f μ ν), sq_nonneg (f ν μ)]
  have b := DerivBound.sum (w := fun _ ↦ (1 : ℝ)) (k := 0) (N := 0) univ
    (Y := fun μ κ ↦ ∑ ν ∈ univ.filter (μ < ·), ((h μ + h ν : ℝ) : ℂ) • planeH2 q c f μ ν κ)
    (fun μ _ ↦ ContDiff.sum fun ν _ ↦ (hp μ ν).const_smul _)
    (fun μ _ ↦ DerivBound.sum _ (fun ν _ ↦ (hp μ ν).const_smul _)
      fun ν _ ↦ (bp μ ν).smul (hp μ ν) _)
  refine b.mono (fun _ ↦ zero_lt_one) (le_of_eq ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_mul]
  ring

/-- **The natural bounds of the weighted Hessian** ([CA] Definition (infrared families) (e), the
bound on `O`): there is `C`, independent of the spacing `0 < η ≤ 1`, of the curvature and of the
orientation weights `h`, such that the jet `weightedHessianJet q c h f η` is bounded with the
weight `1 + ε_η` (power one), field strength `F` and constant `C S`,
`S = ∑_{μ<ν} |h_μ + h_ν|`, whenever `|f_{ab}| ≤ F`. With `Jet.Bounded.sandwichBounded` this is
`‖J⁻¹ δ^α O^{(n)} J⁻¹‖ ≤ C S F^n`, `J = (1 + ε_η)^{1/2}`. -/
theorem exists_bounded_weightedHessianJet : ∃ C, 0 ≤ C ∧ ∀ (h : ι → ℝ) (f : ι → ι → ℝ) (F : ℝ),
    0 ≤ F → (∀ a b, |f a b| ≤ F) → ∀ η : ℝ, 0 < η → η ≤ 1 →
      (weightedHessianJet q c h f η).Bounded (fun k ↦ 1 + scaledLaplaceSymbol η k) F 1
        (C * ∑ μ, ∑ ν ∈ univ.filter (μ < ·), |h μ + h ν|) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_derivBound_weightedH1 (ι := ι) q
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_derivBound_weightedH2 (ι := ι) q c
  set C := max 24 (max C₁ C₂)
  have h24 : 24 ≤ C := le_max_left _ _
  have h1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, by positivity, fun h f F hF hf η hη hη1 ↦ ?_⟩
  set S := ∑ μ, ∑ ν ∈ univ.filter (μ < ·), |h μ + h ν|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨t₀, t₁, t₂⟩ := weightedHessianSymbol_zero_bounds q c h
  have hT : ContDiff ℝ ∞ (weightedHessianSymbol q c h 0) := by
    rw [show weightedHessianSymbol q c h 0 = fun κ ↦ ∑ μ, ∑ ν ∈ univ.filter (μ < ·),
      ((h μ + h ν : ℝ) : ℂ) • flatPlane 1 μ ν κ from funext (weightedHessianSymbol_zero q c h)]
    exact ContDiff.sum fun μ _ ↦ ContDiff.sum fun ν _ ↦ (contDiff_flatPlane 1 μ ν).const_smul _
  have hY₁ : ContDiff ℝ ∞ (weightedH1 q h f) :=
    ContDiff.sum fun μ _ ↦ ContDiff.sum fun ν _ ↦
      (((contDiff_planeH1Coeff q μ ν).const_smul _).add
        ((contDiff_planeH1Coeff q ν μ).const_smul _)).const_smul _
  have hY₂ : ContDiff ℝ ∞ (weightedH2 q c h f) :=
    ContDiff.sum fun μ _ ↦ ContDiff.sum fun ν _ ↦
      (((contDiff_planeH2Coeff q c μ ν).const_smul _).add
        ((contDiff_planeH2Coeff q c ν μ).const_smul _)).const_smul _
  have hCS : 24 * S ≤ C * S := mul_le_mul_of_nonneg_right h24 hS
  exact Jet.bounded_spacing hη hη1 hT hY₁ hY₂ (by positivity)
    (fun κ ↦ (t₀ κ).trans (mul_le_mul_of_nonneg_right hCS (latticeLaplaceSymbol_nonneg κ)))
    (fun a κ ↦ (t₁ a κ).trans (mul_le_mul_of_nonneg_right hCS (Real.sqrt_nonneg _)))
    (fun a b κ ↦ (t₂ a b κ).trans hCS)
    ((hC₁ h f F hf).mono (fun _ ↦ zero_lt_one)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hS) hF))
    ((hC₂ h f F hf).mono (fun _ ↦ zero_lt_one)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hS) (sq_nonneg F)))

end Weighted

end LatticeGauge
