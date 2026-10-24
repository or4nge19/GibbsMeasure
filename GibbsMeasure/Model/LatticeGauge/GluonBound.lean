/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GluonSymbol
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticSpacing
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticProperTimeRegulator
public import GibbsMeasure.Mathlib.Analysis.Matrix.ContDiff

/-!
# The natural bounds of the background Feynman operator

The reduced symbols `gluonH1 q f`, `gluonH2 q c f` of degree one and two of the background
Feynman operator are linear and quadratic in the curvature, with `2π`-periodic smooth
coefficients (`isPeriodic_gluonH1Coeff`, `isPeriodic_gluonH2Coeff`, `contDiff_gluonH1Coeff`,
`contDiff_gluonH2Coeff`). Hence:

* `exists_derivBound_gluonH1`, `exists_derivBound_gluonH2`: `‖∂^α H⁽¹⁾‖ ≤ C F`, `|α| ≤ 1`, and
  `‖H⁽²⁾‖ ≤ C F²` whenever `|f_{ab}| ≤ F`;
* `gluonJet q c f η`: the jet `(η⁻² ε(η ·) 1, H⁽¹⁾(η ·), η² H⁽²⁾(η ·))` of the operator at spacing
  `η` in physical units (`gluonJet_c₀`: its degree-zero part is `η⁻² gluonSymbol q c 0 (η ·)`);
* `exists_bounded_gluonJet`: **the natural bound of `H`** ([CA] Definition (infrared families)
  (e)): the jet is bounded with the weight `1 + ε_η`, field strength `F` and a constant `C`
  independent of `0 < η ≤ 1` and of the curvature. With `Jet.Bounded.sandwichBounded` this is the
  hypothesis `hH` of the comparison theorems in the natural norm, `J = (1 + ε_η)^{1/2}`.

The weighted Hessian `O = ∑_{μ<ν} (h_μ + h_ν) H_{μν}` and the gradient `D₀` are the jets
`weightedHessianJet` (`LatticeGauge.WeightedHessian`) and `gradJet` (`LatticeGauge.GradientBound`),
with their natural bounds there.

## References

* [CA] *Theorem 0: complete account*, §10.6, Definition (infrared families) and its proof,
  Lemma (background generators).
-/

@[expose] public section

open Complex MagneticSymbol
open scoped ContDiff Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (q c : ℝ)

/-! ### Periodicity of the reduced symbols -/

section Periodic

omit [Fintype ι] in
theorem exists_add_single_two_pi (κ : ι → ℝ) (a b : ι) :
    ∃ m : ℤ, (κ + Pi.single a (2 * Real.pi) : ι → ℝ) b = κ b + m * (2 * Real.pi) := by
  refine ⟨if b = a then 1 else 0, ?_⟩
  by_cases h : b = a
  · subst h
    simp
  · simp [h]

theorem exp_ofReal_add_int_mul_two_pi_mul_I (x : ℝ) (m : ℤ) :
    exp (((x + m * (2 * Real.pi) : ℝ) : ℂ) * I) = exp ((x : ℂ) * I) := by
  push_cast
  rw [add_mul, Complex.exp_add, show (m : ℂ) * (2 * Real.pi) * I = m * (2 * Real.pi * I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [Fintype ι] in
theorem sin_add_single_two_pi (κ : ι → ℝ) (a b : ι) :
    Real.sin ((κ + Pi.single a (2 * Real.pi) : ι → ℝ) b) = Real.sin (κ b) := by
  obtain ⟨m, hm⟩ := exists_add_single_two_pi κ a b
  rw [hm, Real.sin_add_int_mul_two_pi]

omit [Fintype ι] in
theorem cos_add_single_two_pi (κ : ι → ℝ) (a b : ι) :
    Real.cos ((κ + Pi.single a (2 * Real.pi) : ι → ℝ) b) = Real.cos (κ b) := by
  obtain ⟨m, hm⟩ := exists_add_single_two_pi κ a b
  rw [hm, Real.cos_add_int_mul_two_pi]

omit [Fintype ι] in
theorem exp_add_single_two_pi (κ : ι → ℝ) (a b : ι) :
    exp ((((κ + Pi.single a (2 * Real.pi) : ι → ℝ) b : ℝ) : ℂ) * I) = exp ((κ b : ℂ) * I) := by
  obtain ⟨m, hm⟩ := exists_add_single_two_pi κ a b
  rw [hm, exp_ofReal_add_int_mul_two_pi_mul_I]

omit [Fintype ι] in
theorem exp_neg_add_single_two_pi (κ : ι → ℝ) (a b : ι) :
    exp (-(((κ + Pi.single a (2 * Real.pi) : ι → ℝ) b : ℝ) : ℂ) * I) = exp (-(κ b : ℂ) * I) := by
  obtain ⟨m, hm⟩ := exists_add_single_two_pi κ a b
  rw [hm, show (-((κ b + m * (2 * Real.pi) : ℝ) : ℂ)) = ((-κ b + (-m : ℤ) * (2 * Real.pi) : ℝ) : ℂ)
    by push_cast; ring, exp_ofReal_add_int_mul_two_pi_mul_I]
  push_cast
  ring_nf

omit [Fintype ι] in
theorem exp_sub_add_single_two_pi (κ : ι → ℝ) (a b b' : ι) :
    exp ((((κ + Pi.single a (2 * Real.pi) : ι → ℝ) b -
      (κ + Pi.single a (2 * Real.pi) : ι → ℝ) b' : ℝ) : ℂ) * I) =
        exp (((κ b - κ b' : ℝ) : ℂ) * I) := by
  obtain ⟨m, hm⟩ := exists_add_single_two_pi κ a b
  obtain ⟨m', hm'⟩ := exists_add_single_two_pi κ a b'
  rw [hm, hm', show κ b + m * (2 * Real.pi) - (κ b' + m' * (2 * Real.pi)) =
    κ b - κ b' + ((m - m' : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    exp_ofReal_add_int_mul_two_pi_mul_I]

omit [Fintype ι] in
/-- **The coefficients of the symbol of degree one are `2π`-periodic.** -/
theorem isPeriodic_gluonH1Coeff (i : ι × ι) : IsPeriodic (gluonH1Coeff q i) := fun a κ ↦ by
  ext ρ σ
  simp only [gluonH1Coeff, sin_add_single_two_pi, exp_add_single_two_pi,
    exp_neg_add_single_two_pi, exp_sub_add_single_two_pi]

omit [Fintype ι] in
/-- **The coefficients of the symbol of degree two are `2π`-periodic.** -/
theorem isPeriodic_gluonH2Coeff (i j : ι × ι) : IsPeriodic (gluonH2Coeff q c i j) :=
  fun a κ ↦ by
  ext ρ σ
  simp only [gluonH2Coeff, cos_add_single_two_pi, exp_add_single_two_pi,
    exp_neg_add_single_two_pi, exp_sub_add_single_two_pi]

theorem contDiff_gluonH1Coeff (i : ι × ι) : ContDiff ℝ ∞ (gluonH1Coeff q i) :=
  Matrix.contDiff_of_apply fun ρ σ ↦ contDiff_gluonH1Coeff_apply q i ρ σ

theorem contDiff_gluonH2Coeff (i j : ι × ι) : ContDiff ℝ ∞ (gluonH2Coeff q c i j) :=
  Matrix.contDiff_of_apply fun ρ σ ↦ contDiff_gluonH2Coeff_apply q c i j ρ σ

end Periodic

/-! ### The natural bounds of the background Feynman operator -/

section Bounds

/-- **The symbol of degree one is bounded linearly in the curvature**, with its first
derivatives: there is `C ≥ 0` with `‖∂^α H⁽¹⁾‖ ≤ C F`, `|α| ≤ 1`, whenever `|f_{ab}| ≤ F`. -/
theorem exists_derivBound_gluonH1 : ∃ C, 0 ≤ C ∧ ∀ (f : ι → ι → ℝ) (F : ℝ),
    (∀ a b, |f a b| ≤ F) → DerivBound (fun _ ↦ (1 : ℝ)) 0 1 (C * F) (gluonH1 q f) := by
  choose C hC0 hC using fun i : ι × ι ↦ exists_derivBound_of_periodic (w := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) 1 (contDiff_gluonH1Coeff q i) (isPeriodic_gluonH1Coeff q i)
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun f F hf ↦ ?_⟩
  have e : gluonH1 q f = fun κ ↦ ∑ i : ι × ι, ((f i.1 i.2 : ℝ) : ℂ) • gluonH1Coeff q i κ :=
    funext (gluonH1_eq_sum q f)
  rw [e]
  have h := DerivBound.sum (w := fun _ ↦ (1 : ℝ)) (k := 0) (N := 1) Finset.univ
    (Y := fun i κ ↦ ((f i.1 i.2 : ℝ) : ℂ) • gluonH1Coeff q i κ)
    (fun i _ ↦ (contDiff_gluonH1Coeff q i).const_smul _)
    (fun i _ ↦ (hC i).smul (contDiff_gluonH1Coeff q i) _)
  refine h.mono (fun _ ↦ zero_lt_one) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, mul_comm (C i)]
  exact mul_le_mul_of_nonneg_right (hf i.1 i.2) (hC0 i)

/-- **The symbol of degree two is bounded quadratically in the curvature**: there is `C ≥ 0`
with `‖H⁽²⁾‖ ≤ C F²` whenever `|f_{ab}| ≤ F`. -/
theorem exists_derivBound_gluonH2 : ∃ C, 0 ≤ C ∧ ∀ (f : ι → ι → ℝ) (F : ℝ),
    (∀ a b, |f a b| ≤ F) → DerivBound (fun _ ↦ (1 : ℝ)) 0 0 (C * F ^ 2) (gluonH2 q c f) := by
  choose C hC0 hC using fun ij : (ι × ι) × (ι × ι) ↦
    exists_derivBound_of_periodic (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) 0
      (contDiff_gluonH2Coeff q c ij.1 ij.2) (isPeriodic_gluonH2Coeff q c ij.1 ij.2)
  refine ⟨∑ i : ι × ι, ∑ j : ι × ι, C (i, j),
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC0 _, fun f F hf ↦ ?_⟩
  have e : gluonH2 q c f = fun κ ↦ ∑ i : ι × ι, ∑ j : ι × ι,
      ((f i.1 i.2 * f j.1 j.2 : ℝ) : ℂ) • gluonH2Coeff q c i j κ :=
    funext (gluonH2_eq_sum q c f)
  rw [e]
  intro κ
  have hF : ∀ i j : ι × ι, |f i.1 i.2 * f j.1 j.2| ≤ F ^ 2 := fun i j ↦ by
    rw [abs_mul, sq]
    exact mul_le_mul (hf i.1 i.2) (hf j.1 j.2) (abs_nonneg _) ((abs_nonneg _).trans (hf i.1 i.2))
  rw [zpow_zero, mul_one]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm (C (i, j))]
  have h := hC (i, j) κ
  rw [zpow_zero, mul_one] at h
  exact mul_le_mul (hF i j) h (norm_nonneg _) (sq_nonneg F)

/-- **The jet of the background Feynman operator at spacing `η`**, in physical units: the
coefficients `η⁻² ε(η k) 1`, `H⁽¹⁾(η k)`, `η² H⁽²⁾(η k)` of `η⁻² gluonSymbol q c (s η² f)(η k)`
in `s`, `ε` the lattice Laplace symbol (`gluonSymbol_zero`). -/
noncomputable def gluonJet (f : ι → ι → ℝ) (η : ℝ) : Jet ι (Matrix ι ι ℂ) :=
  ⟨fun k ↦ ((η ^ 2)⁻¹ : ℝ) • (latticeLaplaceSymbol (η • k) • (1 : Matrix ι ι ℂ)),
    fun k ↦ gluonH1 q f (η • k), fun k ↦ (η ^ 2 : ℝ) • gluonH2 q c f (η • k)⟩

theorem gluonJet_c₀ (f : ι → ι → ℝ) (η : ℝ) (k : ι → ℝ) :
    (gluonJet q c f η).c₀ k = ((η ^ 2)⁻¹ : ℝ) • gluonSymbol q c 0 (η • k) := by
  rw [gluonSymbol_zero]
  simp only [gluonJet, Complex.coe_smul]

/-- **The natural bounds of the background Feynman operator** ([CA] Definition (infrared
families) (e), the bound on `H`): there is `C`, independent of the spacing `0 < η ≤ 1` and of the
curvature, such that the jet `gluonJet q c f η` is bounded with the weight `1 + ε_η` (power one),
field strength `F` and constant `C`, whenever `|f_{ab}| ≤ F`. With `Jet.Bounded.sandwichBounded`
this is `‖J⁻¹ δ^α H^{(n)} J⁻¹‖ ≤ C F^n`, `J = (1 + ε_η)^{1/2}`. -/
theorem exists_bounded_gluonJet : ∃ C, ∀ (f : ι → ι → ℝ) (F : ℝ), 0 ≤ F →
    (∀ a b, |f a b| ≤ F) → ∀ η : ℝ, 0 < η → η ≤ 1 →
      (gluonJet q c f η).Bounded (fun k ↦ 1 + scaledLaplaceSymbol η k) F 1 C := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_derivBound_gluonH1 (ι := ι) q
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_derivBound_gluonH2 (ι := ι) q c
  set C := max 2 (max C₁ C₂)
  have h2 : 2 ≤ C := le_max_left _ _
  have h1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2' : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, fun f F hF hf η hη hη1 ↦ ?_⟩
  obtain ⟨l₀, l₁, l₂⟩ := laplace_smul_bounds (ι := ι) (P := (1 : Matrix ι ι ℂ))
    Matrix.l2_opNorm_one_le
  have hY₁ : ContDiff ℝ ∞ (gluonH1 q f) := by
    rw [show gluonH1 q f = fun κ ↦ ∑ i : ι × ι, ((f i.1 i.2 : ℝ) : ℂ) • gluonH1Coeff q i κ from
      funext (gluonH1_eq_sum q f)]
    exact ContDiff.sum fun i _ ↦ (contDiff_gluonH1Coeff q i).const_smul _
  have hY₂ : ContDiff ℝ ∞ (gluonH2 q c f) := by
    rw [show gluonH2 q c f = fun κ ↦ ∑ i : ι × ι, ∑ j : ι × ι,
        ((f i.1 i.2 * f j.1 j.2 : ℝ) : ℂ) • gluonH2Coeff q c i j κ from
      funext (gluonH2_eq_sum q c f)]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (contDiff_gluonH2Coeff q c i j).const_smul _
  exact Jet.bounded_spacing hη hη1 (contDiff_latticeLaplaceSymbol.smul contDiff_const) hY₁ hY₂
    (by linarith) (fun κ ↦ (l₀ κ).trans (by nlinarith [latticeLaplaceSymbol_nonneg κ]))
    (fun a κ ↦ (l₁ a κ).trans (by nlinarith [Real.sqrt_nonneg (latticeLaplaceSymbol κ)]))
    (fun a b κ ↦ (l₂ a b κ).trans h2)
    ((hC₁ f F hf).mono (fun _ ↦ zero_lt_one) (mul_le_mul_of_nonneg_right h1 hF))
    ((hC₂ f F hf).mono (fun _ ↦ zero_lt_one) (mul_le_mul_of_nonneg_right h2' (sq_nonneg F)))

end Bounds

end LatticeGauge
