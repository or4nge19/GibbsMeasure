/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundGauge
public import GibbsMeasure.Model.LatticeGauge.GluonBound
public import GibbsMeasure.Mathlib.Analysis.Matrix.FromBlocks

/-!
# The natural bound of the gradient of a sector

The gauge-fixing operator of a sector `gaugeKernel` is `δ† δ` for the divergence `δ` with
symbol `δ̂(κ)_μ = 1 - e^{-iκ_μ}` (`divSymbol`, `divSymbol_eq_sum`); the gradient is `D₀ = δ†`, a
map from the gauge parameters (fibre `Unit`) to the fields (fibre `ι`). At spacing `η` its
symbol is `η⁻¹ δ̂(η k)ᴴ` (`gradSymbol`), with entries `η⁻¹ (1 - e^{iηk_μ})` (`gradEntry`), and
its reduced kernel does not depend on the curvature.

**The square encoding.** `MagneticAveragingRegulator` takes the gauge map `D : 𝒞 → 𝒳` and its
adjoint `D†` as two square jets on the direct-sum fibre `𝒞 ⊕ 𝒳`, `D` in the lower-left block
and `D†` in the upper-right block (`colEmb`; `gradJet`, `gradAdjJet`). The embedding keeps the
operator norm (`Matrix.l2_opNorm_fromBlocks_zero_zero_zero`, constant `1` in both directions).

* `norm_gradJet_c₀_le`: `‖D₀(k)‖ ≤ ε_η(k)^{1/2}`; `norm_pderiv_gradJet_c₀_le`,
  `norm_pderiv_pderiv_gradJet_c₀_le`: its first derivatives are bounded by `1`, its second by `η`.
* `gradJet_sandwichBounded`: **the natural bound of the gradient**: for `0 < η ≤ 1`, `D₀` and
  `D₀†` are bounded between the weight `J⁻¹ = (1 + ε_η)^{-1/2}` and `1`, on either side, with
  constant `1`: the hypotheses `hD`, `hDd`, `hDJ`, `hDdJ` of
  `MagneticSymbol.norm_add_sum_regulatedTrace_averaging_le` with `J = J_s = (1 + ε_η)^{1/2}`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (background generators) (i) and Definition
  (infrared families).
-/

@[expose] public section

open Complex Finset MagneticSymbol
open scoped ContDiff Matrix Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The divergence and the gradient of a sector -/

/-- **The symbol of the divergence of a sector**, `δ̂(κ)_μ = 1 - e^{-iκ_μ}`: the symbol of the
divergence `∑_a δ_{gaugeShift a} gaugeRow a` whose square is the gauge-fixing operator
`gaugeKernel` (`divSymbol_eq_sum`). -/
noncomputable def divSymbol (κ : ι → ℝ) : Matrix Unit ι ℂ :=
  fun _ μ ↦ 1 - exp (-(κ μ : ℂ) * I)

/-- `δ̂` is the symbol of the divergence of `gaugeKernel`: `∑_a e^{-iκ·v_a} A_a`. -/
theorem divSymbol_eq_sum (κ : ι → ℝ) :
    divSymbol κ = ∑ a, MagneticKernel.monoSymbol (gaugeShift a) (gaugeRow a) κ := by
  ext u μ
  simp only [divSymbol, Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    MagneticKernel.monoSymbol, gaugeShift, gaugeRow, ↓reduceIte, Matrix.smul_apply, rowVec,
    smul_eq_mul, mul_ite, mul_neg, mul_one, mul_zero, Bool.false_eq_true]
  simp only [dotInt_unitVec]
  simp only [MagneticKernel.dotInt, Pi.zero_apply, Int.cast_zero, mul_zero,
    Finset.sum_const_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring_nf

/-- **The gradient of a sector at spacing `η`**, `D₀ = δ†`: `η⁻¹ δ̂(η k)ᴴ`, a map from the fibre
`Unit` of the gauge parameters to the fibre `ι` of the fields; entries `η⁻¹ (1 - e^{iηk_μ})`. -/
noncomputable def gradSymbol (η : ℝ) (k : ι → ℝ) : Matrix ι Unit ℂ :=
  ((η⁻¹ : ℝ) : ℂ) • (divSymbol (η • k))ᴴ

/-- The entry function `x ↦ η⁻¹ (1 - e^{iηx})` of the gradient. -/
noncomputable def gradEntry (η x : ℝ) : ℂ :=
  ((η⁻¹ : ℝ) : ℂ) * (1 - exp (((η * x : ℝ) : ℂ) * I))

omit [Fintype ι] [DecidableEq ι] in
theorem gradSymbol_apply (η : ℝ) (k : ι → ℝ) (μ : ι) (u : Unit) :
    gradSymbol η k μ u = gradEntry η (k μ) := by
  simp only [gradSymbol, gradEntry, divSymbol, Matrix.smul_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, Pi.smul_apply]
  congr 1
  rw [_root_.star_sub, _root_.star_one, Complex.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- `|η⁻¹ (1 - e^{iηx})|² = (4/η²) sin² (ηx/2)`. -/
theorem norm_gradEntry_sq (η x : ℝ) :
    ‖gradEntry η x‖ ^ 2 = (η ^ 2)⁻¹ * (4 * Real.sin (η * x / 2) ^ 2) := by
  have h : ‖1 - exp (((η * x : ℝ) : ℂ) * I)‖ ^ 2 = 4 * Real.sin (η * x / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (1 - exp (((η * x : ℝ) : ℂ) * I)).re = 1 - Real.cos (η * x) := by
      rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    have him : (1 - exp (((η * x : ℝ) : ℂ) * I)).im = -Real.sin (η * x) := by
      rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    rw [hre, him]
    have e₁ : Real.cos (η * x) = 1 - 2 * Real.sin (η * x / 2) ^ 2 := by
      have h := Real.cos_two_mul (η * x / 2)
      rw [show 2 * (η * x / 2) = η * x by ring, Real.cos_sq'] at h
      linarith
    have e₂ : Real.sin (η * x) = 2 * Real.sin (η * x / 2) * Real.cos (η * x / 2) := by
      rw [← Real.sin_two_mul]
      ring_nf
    rw [e₁, e₂]
    nlinarith [Real.sin_sq_add_cos_sq (η * x / 2)]
  rw [gradEntry, norm_mul, mul_pow, h, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]

theorem hasDerivAt_gradEntry {η : ℝ} (hη : η ≠ 0) (x : ℝ) :
    HasDerivAt (gradEntry η) (-I * exp (((η * x : ℝ) : ℂ) * I)) x := by
  have h₁ : HasDerivAt (fun x : ℝ ↦ (((η * x : ℝ) : ℂ) * I)) ((η : ℂ) * I) x := by
    have := ((hasDerivAt_id x).const_mul η).ofReal_comp.mul_const I
    simpa using this
  have h := ((h₁.cexp).const_sub 1).const_mul ((η⁻¹ : ℝ) : ℂ)
  refine h.congr_deriv ?_
  have : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη
  push_cast
  field_simp

theorem hasDerivAt_gradEntryDeriv (η x : ℝ) :
    HasDerivAt (fun x ↦ -I * exp (((η * x : ℝ) : ℂ) * I))
      ((η : ℂ) * exp (((η * x : ℝ) : ℂ) * I)) x := by
  have h₁ : HasDerivAt (fun x : ℝ ↦ (((η * x : ℝ) : ℂ) * I)) ((η : ℂ) * I) x := by
    have := ((hasDerivAt_id x).const_mul η).ofReal_comp.mul_const I
    simpa using this
  refine ((h₁.cexp).const_mul (-I)).congr_deriv ?_
  ring_nf
  rw [I_sq]
  ring

/-! ### The square encoding on `𝒞 ⊕ 𝒳` -/

/-- **The square encoding of a map `𝒞 → 𝒳`** on `𝒞 ⊕ 𝒳`, `𝒞 = Unit`, `𝒳 = ι`: the column `z`
in the lower-left block `[[0, 0], [z, 0]]`; this is how `MagneticAveragingRegulator` takes the
gauge map `D` and, transposed, its adjoint `D†`. -/
noncomputable def colEmb (z : ι → ℂ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 0 (Matrix.of fun μ (_ : Unit) ↦ z μ) 0

theorem norm_colEmb_le (z : ι → ℂ) : ‖colEmb z‖ ≤ Real.sqrt (∑ μ, ‖z μ‖ ^ 2) := by
  rw [colEmb, Matrix.l2_opNorm_fromBlocks_zero_zero_zero]
  exact Matrix.l2_opNorm_col_le _

theorem colEmb_eq_sum (z : ι → ℂ) : colEmb z = ∑ μ, z μ • colEmb (Pi.single μ (1 : ℂ) : ι → ℂ) := by
  ext (u | ρ) (v | σ) <;>
    simp [colEmb, Matrix.sum_apply, Matrix.fromBlocks, Pi.single_apply]

theorem norm_colEmb_single_le (μ : ι) : ‖colEmb (Pi.single μ (1 : ℂ) : ι → ℂ)‖ ≤ 1 := by
  refine (norm_colEmb_le _).trans ?_
  rw [Real.sqrt_le_one]
  rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν]) (by simp)]
  simp

/-- **The gradient jet at spacing `η`** in the square encoding: `(colEmb (η⁻¹(1 - e^{iηk})), 0, 0)`;
the reduced kernel of the gradient does not depend on the curvature. -/
noncomputable def gradJet (η : ℝ) : Jet ι (Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) :=
  ⟨fun k ↦ colEmb fun μ ↦ gradEntry η (k μ), fun _ ↦ 0, fun _ ↦ 0⟩

/-- **The adjoint gradient jet** `D₀† = δ`, the adjoint encoding. -/
noncomputable def gradAdjJet (η : ℝ) : Jet ι (Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) :=
  ⟨fun k ↦ (colEmb fun μ ↦ gradEntry η (k μ))ᴴ, fun _ ↦ 0, fun _ ↦ 0⟩

omit [Fintype ι] [DecidableEq ι] in
theorem gradJet_c₀ (η : ℝ) (k : ι → ℝ) :
    (gradJet η).c₀ k = Matrix.fromBlocks 0 0 (gradSymbol η k) 0 := by
  simp only [gradJet, colEmb]
  congr 1
  ext μ u
  rw [gradSymbol_apply]
  rfl

omit [Fintype ι] in
theorem pderiv_apply_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    {g' : E} {κ : ι → ℝ} {μ : ι} (hg : HasDerivAt g g' (κ μ)) (a : ι) :
    pderiv a (fun κ ↦ g (κ μ)) κ = ((Pi.single a (1 : ℝ) : ι → ℝ) μ) • g' := by
  set e : ℝ := (Pi.single a (1 : ℝ) : ι → ℝ) μ
  have hl : HasDerivAt (fun t : ℝ ↦ κ μ + t * e) e 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const e).const_add (κ μ)).congr_deriv (one_mul e)
  have h := hg.scomp_of_eq 0 hl (by simp)
  exact pderiv_eq h

theorem pderiv_gradJet_c₀ {η : ℝ} (hη : η ≠ 0) (a : ι) (k : ι → ℝ) :
    pderiv a (gradJet η).c₀ k = (-I * exp (((η * k a : ℝ) : ℂ) * I)) •
      colEmb (Pi.single a (1 : ℂ) : ι → ℂ) := by
  have e : (gradJet η).c₀ = fun k ↦ ∑ μ, gradEntry η (k μ) • colEmb (Pi.single μ (1 : ℂ) : ι → ℂ) :=
    funext fun k ↦ colEmb_eq_sum _
  have hd (μ : ι) (k : ι → ℝ) :
      HasDerivAt (fun x ↦ gradEntry η x • colEmb (Pi.single μ (1 : ℂ) : ι → ℂ))
      ((-I * exp (((η * k μ : ℝ) : ℂ) * I)) • colEmb (Pi.single μ (1 : ℂ) : ι → ℂ)) (k μ) :=
    (hasDerivAt_gradEntry hη (k μ)).smul_const _
  rw [e, pderiv_sum _ (fun μ _ ↦ ?_) a]
  · rw [Finset.sum_congr rfl fun μ _ ↦ pderiv_apply_comp (hd μ k) a]
    rw [Finset.sum_eq_single a (fun μ _ hμ ↦ by simp [hμ]) (by simp)]
    simp
  · have h1 : DifferentiableAt ℝ ((fun x ↦ gradEntry η x • colEmb (Pi.single μ (1 : ℂ) : ι → ℂ)) ∘
        fun f : ι → ℝ ↦ f μ) k :=
      DifferentiableAt.comp k (hd μ k).differentiableAt (differentiableAt_apply μ k)
    exact h1

theorem pderiv_pderiv_gradJet_c₀ {η : ℝ} (hη : η ≠ 0) (a b : ι) (k : ι → ℝ) :
    pderiv b (pderiv a (gradJet η).c₀) k = ((Pi.single b (1 : ℝ) : ι → ℝ) a) •
      (((η : ℂ) * exp (((η * k a : ℝ) : ℂ) * I)) • colEmb (Pi.single a (1 : ℂ) : ι → ℂ)) := by
  have e : pderiv a (gradJet η).c₀ =
      fun k ↦ (-I * exp (((η * k a : ℝ) : ℂ) * I)) • colEmb (Pi.single a (1 : ℂ) : ι → ℂ) :=
    funext (pderiv_gradJet_c₀ hη a)
  rw [e]
  exact pderiv_apply_comp ((hasDerivAt_gradEntryDeriv η (k a)).smul_const _) b


omit [Fintype ι] in
/-- `∂_a (Yᴴ) = (∂_a Y)ᴴ`: the adjoint is a continuous real-linear map. -/
theorem pderiv_conjTranspose [Finite ι] {n : Type*} [Fintype n] [DecidableEq n]
    {Y : (ι → ℝ) → Matrix n n ℂ} {κ : ι → ℝ} (hY : DifferentiableAt ℝ Y κ) (a : ι) :
    pderiv a (fun κ ↦ (Y κ)ᴴ) κ = (pderiv a Y κ)ᴴ := by
  have := Fintype.ofFinite ι
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    ((starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ)
  have hL : HasFDerivAt (fun κ ↦ (Y κ)ᴴ) (L.comp (fderiv ℝ Y κ)) κ :=
    L.hasFDerivAt.comp κ hY.hasFDerivAt
  rw [pderiv_eq_fderiv hL.differentiableAt, hL.fderiv, pderiv_eq_fderiv hY]
  rfl

/-- The weight `w^{-1/2}`, `w = 1 + ε_η`, of the natural norm at spacing `η`. -/
noncomputable def spacingWeight (η : ℝ) (k : ι → ℝ) : ℝ :=
  (Real.sqrt (1 + scaledLaplaceSymbol η k))⁻¹

omit [DecidableEq ι] in
theorem spacingWeight_pos (η : ℝ) (k : ι → ℝ) : 0 < spacingWeight η k :=
  inv_pos.2 (Real.sqrt_pos.2 (by linarith [scaledLaplaceSymbol_nonneg (ι := ι) η k]))

omit [DecidableEq ι] in
theorem spacingWeight_le_one (η : ℝ) (k : ι → ℝ) : spacingWeight η k ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by
    linarith [scaledLaplaceSymbol_nonneg (ι := ι) η k]))

omit [DecidableEq ι] in
theorem spacingWeight_mul_sqrt_le (η : ℝ) (k : ι → ℝ) :
    spacingWeight η k * Real.sqrt (scaledLaplaceSymbol η k) ≤ 1 := by
  have h0 := scaledLaplaceSymbol_nonneg (ι := ι) η k
  have hs : 0 < Real.sqrt (1 + scaledLaplaceSymbol η k) := Real.sqrt_pos.2 (by linarith)
  rw [spacingWeight, inv_mul_le_iff₀ hs, mul_one]
  exact Real.sqrt_le_sqrt (by linarith)

omit [DecidableEq ι] in
/-- `∑_μ |η⁻¹ (1 - e^{iηk_μ})|² = ε_η(k)`. -/
theorem sum_norm_gradEntry_sq (η : ℝ) (k : ι → ℝ) :
    ∑ μ, ‖gradEntry η (k μ)‖ ^ 2 = scaledLaplaceSymbol η k := by
  simp only [norm_gradEntry_sq, scaledLaplaceSymbol, latticeLaplaceSymbol, Finset.mul_sum,
    Pi.smul_apply, smul_eq_mul]

theorem norm_smul_one_mul_le {n : Type*} [Fintype n] [DecidableEq n] {s : ℝ} (hs : 0 ≤ s)
    (Y : Matrix n n ℂ) : ‖((s : ℝ) : ℂ) • (1 : Matrix n n ℂ) * Y * 1‖ = s * ‖Y‖ := by
  rw [Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hs]

theorem norm_one_mul_smul_one_le {n : Type*} [Fintype n] [DecidableEq n] {s : ℝ} (hs : 0 ≤ s)
    (Y : Matrix n n ℂ) : ‖(1 : Matrix n n ℂ) * Y * (((s : ℝ) : ℂ) • 1)‖ = s * ‖Y‖ := by
  rw [Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hs]

theorem norm_pderiv_gradJet_c₀_le {η : ℝ} (hη : η ≠ 0) (a : ι) (k : ι → ℝ) :
    ‖pderiv a (gradJet η).c₀ k‖ ≤ 1 := by
  rw [pderiv_gradJet_c₀ hη, norm_smul, norm_mul, norm_neg, norm_I, one_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_colEmb_single_le a

theorem norm_pderiv_pderiv_gradJet_c₀_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (a b : ι)
    (k : ι → ℝ) : ‖pderiv b (pderiv a (gradJet η).c₀) k‖ ≤ 1 := by
  rw [pderiv_pderiv_gradJet_c₀ hη.ne', norm_smul, norm_smul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη.le]
  have h1 : ‖((Pi.single b (1 : ℝ) : ι → ℝ) a)‖ ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have h2 := norm_colEmb_single_le (ι := ι) a
  calc ‖((Pi.single b (1 : ℝ) : ι → ℝ) a)‖ * (η * ‖colEmb (Pi.single a (1 : ℂ) : ι → ℂ)‖) ≤
        1 * (1 * 1) := by
        gcongr
    _ = 1 := by ring

theorem norm_gradJet_c₀_le (η : ℝ) (k : ι → ℝ) :
    ‖(gradJet η).c₀ k‖ ≤ Real.sqrt (scaledLaplaceSymbol η k) := by
  rw [← sum_norm_gradEntry_sq]
  exact norm_colEmb_le _

/-- **The natural bound of the gradient** ([CA] §10.6, the gauge map `D₀` of the averaging
regulator): for `0 < η ≤ 1` and `F ≥ 0`, `D₀` is bounded between the weight
`J⁻¹ = (1 + ε_η)^{-1/2}` and `1`, and between `1` and `J⁻¹`, with constant `1`; its adjoint
likewise. These are the hypotheses `hD`, `hDd`, `hDJ`, `hDdJ` of
`MagneticSymbol.norm_add_sum_regulatedTrace_averaging_le` with `J = J_s = (1 + ε_η)^{1/2}` and
`C_D = 1`. -/
theorem gradJet_sandwichBounded {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {F : ℝ} (hF : 0 ≤ F) :
    (gradJet (ι := ι) η).SandwichBounded
        (fun k ↦ ((spacingWeight η k : ℝ) : ℂ) • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)) 1 F 1 ∧
      (gradJet (ι := ι) η).SandwichBounded 1
        (fun k ↦ ((spacingWeight η k : ℝ) : ℂ) • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)) F 1 ∧
      (gradAdjJet (ι := ι) η).SandwichBounded
        (fun k ↦ ((spacingWeight η k : ℝ) : ℂ) • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)) 1 F 1 ∧
      (gradAdjJet (ι := ι) η).SandwichBounded 1
        (fun k ↦ ((spacingWeight η k : ℝ) : ℂ) • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)) F 1 := by
  have hs0 (k : ι → ℝ) := (spacingWeight_pos (ι := ι) η k).le
  have hs1 (k : ι → ℝ) := spacingWeight_le_one (ι := ι) η k
  have hdiff (k : ι → ℝ) : DifferentiableAt ℝ (gradJet (ι := ι) η).c₀ k := by
    have e : (gradJet (ι := ι) η).c₀ =
        fun k ↦ ∑ μ, gradEntry η (k μ) • colEmb (Pi.single μ (1 : ℂ) : ι → ℂ) :=
      funext fun k ↦ colEmb_eq_sum _
    rw [e]
    refine DifferentiableAt.fun_sum fun μ _ ↦ ?_
    have h1 : DifferentiableAt ℝ (gradEntry η ∘ fun f : ι → ℝ ↦ f μ) k :=
      DifferentiableAt.comp k (hasDerivAt_gradEntry hη.ne' (k μ)).differentiableAt
        (differentiableAt_apply μ k)
    exact h1.smul_const _
  have hdiff' (a : ι) (k : ι → ℝ) : DifferentiableAt ℝ (pderiv a (gradJet (ι := ι) η).c₀) k := by
    have e : pderiv a (gradJet (ι := ι) η).c₀ =
        fun k ↦ (-I * exp (((η * k a : ℝ) : ℂ) * I)) • colEmb (Pi.single a (1 : ℂ) : ι → ℂ) :=
      funext (pderiv_gradJet_c₀ hη.ne' a)
    rw [e]
    have h1 : DifferentiableAt ℝ ((fun x : ℝ ↦ -I * exp (((η * x : ℝ) : ℂ) * I)) ∘
        fun f : ι → ℝ ↦ f a) k :=
      DifferentiableAt.comp k (hasDerivAt_gradEntryDeriv η (k a)).differentiableAt
        (differentiableAt_apply a k)
    exact h1.smul_const _
  -- the bounds of `D₀` and its derivatives, and those of the adjoint
  have b₀ (k : ι → ℝ) : spacingWeight η k * ‖(gradJet (ι := ι) η).c₀ k‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (norm_gradJet_c₀_le η k) (hs0 k)).trans
      (spacingWeight_mul_sqrt_le η k)
  have b₁ (a : ι) (k : ι → ℝ) : spacingWeight η k * ‖pderiv a (gradJet (ι := ι) η).c₀ k‖ ≤ 1 :=
    (mul_le_mul (hs1 k) (norm_pderiv_gradJet_c₀_le hη.ne' a k) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have b₂ (a b : ι) (k : ι → ℝ) :
      spacingWeight η k * ‖pderiv b (pderiv a (gradJet (ι := ι) η).c₀) k‖ ≤ 1 :=
    (mul_le_mul (hs1 k) (norm_pderiv_pderiv_gradJet_c₀_le hη hη1 a b k) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have zero₁ {l r : (ι → ℝ) → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} :
      SandwichBound l r 1 (1 * F) (fun _ : ι → ℝ ↦ (0 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)) := by
    refine ⟨fun k ↦ by simp [hF], fun a ↦ ?_⟩
    rw [pderiv_const_fun]
    intro k
    simp [hF]
  have zero₂ {l r : (ι → ℝ) → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} :
      SandwichBound l r 0 (1 * F ^ 2) (fun _ : ι → ℝ ↦ (0 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)) :=
    fun k ↦ by simp [sq_nonneg F]
  -- the adjoint
  have adj (k : ι → ℝ) : (gradAdjJet (ι := ι) η).c₀ k = ((gradJet (ι := ι) η).c₀ k)ᴴ := rfl
  have adj₁ (a : ι) : pderiv a (gradAdjJet (ι := ι) η).c₀ =
      fun k ↦ (pderiv a (gradJet (ι := ι) η).c₀ k)ᴴ :=
    funext fun k ↦ pderiv_conjTranspose (hdiff k) a
  have adj₂ (a b : ι) : pderiv b (pderiv a (gradAdjJet (ι := ι) η).c₀) =
      fun k ↦ (pderiv b (pderiv a (gradJet (ι := ι) η).c₀) k)ᴴ := by
    rw [adj₁]
    exact funext fun k ↦ pderiv_conjTranspose (hdiff' a k) b
  refine ⟨⟨⟨fun k ↦ ?_, fun a ↦ ⟨fun k ↦ ?_, fun b k ↦ ?_⟩⟩, zero₁, zero₂⟩,
    ⟨⟨fun k ↦ ?_, fun a ↦ ⟨fun k ↦ ?_, fun b k ↦ ?_⟩⟩, zero₁, zero₂⟩,
    ⟨⟨fun k ↦ ?_, fun a ↦ ⟨fun k ↦ ?_, fun b k ↦ ?_⟩⟩, zero₁, zero₂⟩,
    ⟨⟨fun k ↦ ?_, fun a ↦ ⟨fun k ↦ ?_, fun b k ↦ ?_⟩⟩, zero₁, zero₂⟩⟩
  · rw [Pi.one_apply, norm_smul_one_mul_le (hs0 k)]; exact b₀ k
  · rw [Pi.one_apply, norm_smul_one_mul_le (hs0 k)]; exact b₁ a k
  · rw [Pi.one_apply, norm_smul_one_mul_le (hs0 k)]; exact b₂ a b k
  · rw [Pi.one_apply, norm_one_mul_smul_one_le (hs0 k)]; exact b₀ k
  · rw [Pi.one_apply, norm_one_mul_smul_one_le (hs0 k)]; exact b₁ a k
  · rw [Pi.one_apply, norm_one_mul_smul_one_le (hs0 k)]; exact b₂ a b k
  · rw [Pi.one_apply, norm_smul_one_mul_le (hs0 k), adj, Matrix.l2_opNorm_conjTranspose]
    exact b₀ k
  · rw [Pi.one_apply, norm_smul_one_mul_le (hs0 k), adj₁, Matrix.l2_opNorm_conjTranspose]
    exact b₁ a k
  · rw [Pi.one_apply, norm_smul_one_mul_le (hs0 k), adj₂, Matrix.l2_opNorm_conjTranspose]
    exact b₂ a b k
  · rw [Pi.one_apply, norm_one_mul_smul_one_le (hs0 k), adj, Matrix.l2_opNorm_conjTranspose]
    exact b₀ k
  · rw [Pi.one_apply, norm_one_mul_smul_one_le (hs0 k), adj₁, Matrix.l2_opNorm_conjTranspose]
    exact b₁ a k
  · rw [Pi.one_apply, norm_one_mul_smul_one_le (hs0 k), adj₂, Matrix.l2_opNorm_conjTranspose]
    exact b₂ a b k

end LatticeGauge
