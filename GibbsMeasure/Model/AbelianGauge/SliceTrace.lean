/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceOperator
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceListProd
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Group.List.OfFn
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.PiProdCount
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Regroup

/-!
# The external-field trace of a slice-transfer weight

Let a lattice gauge field on `T × Y` carry a **slice-transfer weight**: with the slice
configurations `s_t` and the temporal phases `θ_t` of a configuration,

`W = tr_J ∏_{i} (N(s_{e i + τ})ᴴ D(θ_{e i}) N(s_{e i}))`,
`D(θ) = diag_l (∏_v toCircle(θ_v)^{ζ_l(v)})`,

the product over the times `e 0, e 1, …` in decreasing order (`sliceTransferWeight`), for a
bounded measurable matrix `N(s)` of half-slab amplitudes from the site-plane modes `J` to the
link-plane modes `I` and the integer charges `ζ_l` of the link-plane modes. This is the form of
the fermion determinant in [LP] `eq:slab-slice-determinant`. This file proves [LP]
`eq:slab-external-trace` for every such weight, with all magnetic flux sectors, and with an
electric Bloch twist `w` ([TP] `eq:interacting-zero-flux-Bloch`):

`∫ e^{-‖F + β‖²/2} e^{i ∑ₜ ⟨w, F^el_t⟩} W =
  (2π)^{N |Y¹| / 2} r^{N |Y⁰|} e^{-i ∑ₜ ⟨w, β^el_t⟩} tr (∏ᵢ X_{e i + τ}⋆ U_{e i} X_{e i})`,

with `X_t = K_w^{1/2} M_{β^mag_t}` (`sliceX`, the twisted half kernels), `U_t` the translation by
the electric slice `β^el_t` (`sliceTranslation`), on the slice Hilbert space `L²(G × J)` in any
countable Hilbert basis; `w = 0` is the untwisted trace.

## Main results

* `phaseCharacter`, `phaseCharacter_coe`: the characters of the temporal phases.
* `sliceTransferWeight`, `sliceTransferWeight_eq_sum` (the trace as a sum over closed paths of
  modes), `norm_sliceTransferWeight_le`.
* `fibreDensity_shiftedGaussian`: the electric Gaussian `e^{-‖E + β‖²/2}` has the fibre density
  `(2π)^{|Y¹|/2} g₁^♯(· + [β, 0])`; `cfibreDensity_shiftedGaussian`: with the twist
  `e^{i⟨w, E⟩}`, `(2π)^{|Y¹|/2} e^{-i⟨w, β⟩} (g₁ e^{i⟨w, ·⟩})^♯(· + [β, 0])`.
* `integral_exp_mul_sliceTransferWeight_eq_integral`: the partition function is the path
  integral of `sliceTraceIntegrand` (`integral_eq_integral_slicePath_cfibreDensity`), and
  `integrable_slicePath_maxwell`, `integrable_sliceTraceIntegrand`: the path integrand is
  integrable, with all magnetic flux sectors.
* `tsum_inner_sliceQOp_eq`: the trace of `∏ᵢ X_{e i + τ}⋆ U_{e i} X_{e i}` on `L²(G × J)` is the
  same path integral (cyclic trace formula, `hasL2Kernel_sliceQ`).
* `integral_exp_mul_sliceTransferWeight_eq_trace`: **[LP] `eq:slab-external-trace`**, in the
  link-plane form `tr_{L²(G × I)} ∏ᵢ U_{e i} X_{e i} X_{e i}⋆` of the proof of
  [LP] `thm:slab-gaussian` (`ContinuousLinearMap.tsum_inner_list_prod_adjoint_comp_rotate`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1: `eq:slab-slice-determinant`, `eq:slab-external-partition`,
  `eq:slab-external-trace`.
* [TP] *Terminal measure and pressure* (paper host, `TPM1`), §2:
  `eq:interacting-zero-flux-Bloch`.
-/

@[expose] public section

open MeasureTheory CubicalCochain Set Real
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

namespace AbelianGauge

/-! ### Characters of the temporal phases -/

section Character

variable {V : Type*} [Fintype V] {r : ℝ}

variable (r) in
/-- **The character of the phases** `θ : V → ℝ/rℤ` with integer charge `ζ`:
`∏_v toCircle(θ_v)^{ζ_v}`. -/
noncomputable def phaseCharacter (ζ : V → ℤ) (θ : V → AddCircle r) : ℂ :=
  ∏ v, ((AddCircle.toCircle (θ v) ^ ζ v : Circle) : ℂ)

/-- On the classes of real gauge parameters the phase character is `e^{2πi⟨ζ, a⟩/r}`. -/
theorem phaseCharacter_coe {X ι : Type*} [Fintype X] [Fintype ι] {k : ℕ}
    (ζ : CubicalCell X ι k → ℤ) (a : CubicalCell X ι k → ℝ) :
    phaseCharacter r ζ (fun v ↦ (a v : AddCircle r)) = gaugeCharacter r ζ a := by
  unfold phaseCharacter gaugeCharacter
  simp only [Circle.coe_zpow, AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_int_mul,
    ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

theorem norm_phaseCharacter (ζ : V → ℤ) (θ : V → AddCircle r) : ‖phaseCharacter r ζ θ‖ = 1 := by
  simp [phaseCharacter, norm_prod]

theorem measurable_phaseCharacter (ζ : V → ℤ) : Measurable (phaseCharacter r ζ) := by
  unfold phaseCharacter
  refine Finset.measurable_prod _ fun v _ ↦ ?_
  exact (continuous_subtype_val.comp ((continuous_zpow (G := Circle) (ζ v)).comp
    (AddCircle.continuous_toCircle.comp (continuous_apply v)))).measurable

end Character

/-! ### The electric Gaussian -/

section Gaussian

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

omit [AddCommGroup X] [LinearOrder ι] in
/-- `e^{-‖x + β‖²/2} = (2π)^{|cells|/2} ∏_b g₁(x_b + β_b)`. -/
theorem exp_neg_sum_sq_add_eq (β x : CubicalCell X ι k → ℝ) :
    Real.exp (-(∑ b, (x b + β b) ^ 2) / 2) =
      √(2 * π) ^ Fintype.card (CubicalCell X ι k) *
        ∏ b, ProbabilityTheory.gaussianPDFReal 0 1 (x b + β b) := by
  have h2π : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, neg_div,
    Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [← mul_assoc, mul_inv_cancel₀ h2π.ne', one_mul, neg_div]

/-- **The fibre density of the shifted electric Gaussian**:
`(e^{-‖· + β‖²/2})^♯(c) = (2π)^{|cells|/2} g₁^♯(c + [β, 0])`. -/
theorem fibreDensity_shiftedGaussian (hr : r ≠ 0) (β : CubicalCell X ι k → ℝ)
    (c : Configuration e r k) :
    fibreDensity e r k (fun x ↦ ENNReal.ofReal (Real.exp (-(∑ b, (x b + β b) ^ 2) / 2))) c =
      ENNReal.ofReal (√(2 * π) ^ Fintype.card (CubicalCell X ι k)) *
        fibreDensity e r k
          (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 1 (x b)))
          (c + realShift e r k β) := by
  have h1 : (fun x : CubicalCell X ι k → ℝ ↦
      ENNReal.ofReal (Real.exp (-(∑ b, (x b + β b) ^ 2) / 2))) =
      fun x ↦ ENNReal.ofReal (√(2 * π) ^ Fintype.card (CubicalCell X ι k)) *
        (fun y : CubicalCell X ι k → ℝ ↦
          ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 1 (y b))) (x - (-β)) := by
    funext x
    rw [exp_neg_sum_sq_add_eq, ENNReal.ofReal_mul (by positivity)]
    simp
  rw [h1, fibreDensity_const_mul hr, show c + realShift e r k β = c - realShift e r k (-β) by
    rw [map_neg, sub_neg_eq_add], fibreDensity_sub_realShift hr]

/-- In `ℝ`: `(e^{-‖· + β‖²/2})^♯(c) = (2π)^{|cells|/2} g₁^♯(c + [β, 0])`. -/
theorem toReal_fibreDensity_shiftedGaussian (hr : r ≠ 0) (β : CubicalCell X ι k → ℝ)
    (c : Configuration e r k) :
    (fibreDensity e r k (fun x ↦ ENNReal.ofReal (Real.exp (-(∑ b, (x b + β b) ^ 2) / 2)))
      c).toReal =
      √(2 * π) ^ Fintype.card (CubicalCell X ι k) * heatFibre e r k 1 (c + realShift e r k β) := by
  rw [fibreDensity_shiftedGaussian hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- **The twisted electric Gaussian as a complex fibre density**:
`(e^{-‖· + β‖²/2} e^{i⟨w, ·⟩})^♯(c) =
  (2π)^{|cells|/2} e^{-i⟨w, β⟩} (g₁ e^{i⟨w, ·⟩})^♯(c + [β, 0])`. -/
theorem cfibreDensity_shiftedGaussian (hr : r ≠ 0) (β w : CubicalCell X ι k → ℝ)
    (c : Configuration e r k) :
    cfibreDensity e r k (fun x ↦ (Real.exp (-(∑ b, (x b + β b) ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ b, w b * x b : ℝ) * Complex.I)) c =
      ((√(2 * π) ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) *
        Complex.exp (-(∑ b, w b * β b : ℝ) * Complex.I) *
          blochFibre e r k 1 w (c + realShift e r k β) := by
  have hfun : (fun x : CubicalCell X ι k → ℝ ↦ (Real.exp (-(∑ b, (x b + β b) ^ 2) / 2) : ℂ) *
      Complex.exp ((∑ b, w b * x b : ℝ) * Complex.I)) = fun x ↦
        (((√(2 * π) ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) *
          Complex.exp (-(∑ b, w b * β b : ℝ) * Complex.I)) * blochGaussian k 1 w (x - -β) := by
    funext x
    have he : Complex.exp ((∑ b, w b * (x - -β) b : ℝ) * Complex.I) =
        Complex.exp ((∑ b, w b * x b : ℝ) * Complex.I) *
          Complex.exp ((∑ b, w b * β b : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
      congr 3
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]
      ring
    have hg : (∏ b, ProbabilityTheory.gaussianPDFReal 0 1 ((x - -β) b)) =
        ∏ b, ProbabilityTheory.gaussianPDFReal 0 1 (x b + β b) := by
      simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]
    rw [blochGaussian, he, hg, exp_neg_sum_sq_add_eq]
    have h1 : Complex.exp (-(∑ b, w b * β b : ℝ) * Complex.I) *
        Complex.exp ((∑ b, w b * β b : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    rw [Complex.ofReal_mul]
    linear_combination (-(((√(2 * π) ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) *
      ((∏ b, ProbabilityTheory.gaussianPDFReal 0 1 (x b + β b) : ℝ) : ℂ) *
        Complex.exp ((∑ b, w b * x b : ℝ) * Complex.I))) * h1
  rw [hfun, cfibreDensity_const_mul hr, ← cfibreDensity_sub_realShift hr, map_neg,
    sub_neg_eq_add]
  rfl

end Gaussian

/-! ### Slice-transfer weights and the slice operators of a time direction -/

section Weight

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [Fintype T] [Fintype Y] {n : ℕ}
  {τ : T} {e' : Fin n → Y} {r : ℝ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {m : ℕ}

variable (τ e' r) in
/-- **The slice-transfer weight** of the slice configurations `s` and temporal phases `θ`:
`tr_J ∏ᵢ (N(s_{e i + τ})ᴴ D(θ_{e i}) N(s_{e i}))`, `D(θ) = diag_l (phaseCharacter (ζ l) θ)`, the
times `e 0, e 1, …` decreasing by `τ` ([LP] `eq:slab-slice-determinant`). -/
noncomputable def sliceTransferWeight (e : Fin (m + 2) ≃ T) (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (N : Configuration e' r 1 → Matrix I J ℂ) (s : T → Configuration e' r 1)
    (θ : T → CubicalCell Y (Fin n) 0 → AddCircle r) : ℂ :=
  Matrix.trace (List.ofFn fun i : Fin (m + 2) ↦ (N (s (e i + τ))).conjTranspose *
    Matrix.diagonal (fun l ↦ phaseCharacter r (ζ l) (θ (e i))) * N (s (e i))).prod

omit [Fintype T] in
/-- **The slice-transfer weight as a sum over closed paths of modes**
(`Matrix.trace_list_ofFn_prod`):
`W = ∑_{j, l} ∏ᵢ conj N(s_{e i + τ})_{lᵢ jᵢ} χ_{ζ_{lᵢ}}(θ_{e i}) N(s_{e i})_{lᵢ j_{i+1}}`. -/
theorem sliceTransferWeight_eq_sum (e : Fin (m + 2) ≃ T) (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (N : Configuration e' r 1 → Matrix I J ℂ) (s : T → Configuration e' r 1)
    (θ : T → CubicalCell Y (Fin n) 0 → AddCircle r) :
    sliceTransferWeight τ e' r e ζ N s θ = ∑ j : Fin (m + 2) → J, ∑ l : Fin (m + 2) → I,
      ∏ i, conj (N (s (e i + τ)) (l i) (j i)) * phaseCharacter r (ζ (l i)) (θ (e i)) *
        N (s (e i)) (l i) (j (finRotate (m + 2) i)) := by
  rw [sliceTransferWeight, Matrix.trace_list_ofFn_prod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Fintype.prod_sum (fun i (l : I) ↦ conj (N (s (e i + τ)) l (j i)) *
    phaseCharacter r (ζ l) (θ (e i)) * N (s (e i)) l (j (finRotate (m + 2) i)))

omit [Fintype T] in
theorem measurable_sliceTransferWeight (e : Fin (m + 2) ≃ T)
    (ζ : I → CubicalCell Y (Fin n) 0 → ℤ) {N : Configuration e' r 1 → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) :
    Measurable fun p : (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      sliceTransferWeight τ e' r e ζ N p.1 p.2 := by
  simp only [sliceTransferWeight_eq_sum]
  refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun l _ ↦
    Finset.measurable_prod _ fun i _ ↦ ?_
  refine ((Complex.continuous_conj.measurable.comp ((hN (l i) (j i)).comp
    ((measurable_pi_apply (e i + τ)).comp measurable_fst))).mul
      ((measurable_phaseCharacter (ζ (l i))).comp
        ((measurable_pi_apply (e i)).comp measurable_snd))).mul ?_
  exact (hN (l i) _).comp ((measurable_pi_apply (e i)).comp measurable_fst)

omit [Fintype T] in
/-- **The slice-transfer weight is bounded**: `|W| ≤ (|J| |I| C²)^N` for `‖N‖ ≤ C`. -/
theorem norm_sliceTransferWeight_le (e : Fin (m + 2) ≃ T) (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    {N : Configuration e' r 1 → Matrix I J ℂ} {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (s : T → Configuration e' r 1) (θ : T → CubicalCell Y (Fin n) 0 → AddCircle r) :
    ‖sliceTransferWeight τ e' r e ζ N s θ‖ ≤
      (Fintype.card J * Fintype.card I * C ^ 2) ^ (m + 2) := by
  rw [sliceTransferWeight_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ (j : Fin (m + 2) → J) (l : Fin (m + 2) → I),
      ‖∏ i, conj (N (s (e i + τ)) (l i) (j i)) * phaseCharacter r (ζ (l i)) (θ (e i)) *
        N (s (e i)) (l i) (j (finRotate (m + 2) i))‖ ≤ (C ^ 2) ^ (m + 2) := fun j l ↦ by
    rw [norm_prod]
    calc ∏ i, ‖conj (N (s (e i + τ)) (l i) (j i)) * phaseCharacter r (ζ (l i)) (θ (e i)) *
          N (s (e i)) (l i) (j (finRotate (m + 2) i))‖
        ≤ ∏ _i : Fin (m + 2), C ^ 2 := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj, norm_phaseCharacter, mul_one, sq]
          exact mul_le_mul (hNC _ _ _) (hNC _ _ _) (norm_nonneg _)
            ((norm_nonneg _).trans (hNC (s (e i)) (l i) (j i)))
      _ = (C ^ 2) ^ (m + 2) := by simp
  calc ∑ j : Fin (m + 2) → J, ‖∑ l : Fin (m + 2) → I, ∏ i,
        conj (N (s (e i + τ)) (l i) (j i)) * phaseCharacter r (ζ (l i)) (θ (e i)) *
          N (s (e i)) (l i) (j (finRotate (m + 2) i))‖
      ≤ ∑ _j : Fin (m + 2) → J, ∑ _l : Fin (m + 2) → I, (C ^ 2) ^ (m + 2) :=
        Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun l _ ↦ hterm j l)
    _ = (Fintype.card J * Fintype.card I * C ^ 2) ^ (m + 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

/-- **Real factors of the slices**: multiplying the half-slab amplitudes by a real function `u` of
the slice configurations multiplies the slice-transfer weight by `∏ₜ u(s_t)²` (each slice
carries the factor once in `N` and once in `Nᴴ`). -/
theorem sliceTransferWeight_smul (e : Fin (m + 2) ≃ T) (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (u : Configuration e' r 1 → ℝ) (N : Configuration e' r 1 → Matrix I J ℂ)
    (s : T → Configuration e' r 1) (θ : T → CubicalCell Y (Fin n) 0 → AddCircle r) :
    sliceTransferWeight τ e' r e ζ (fun c ↦ (u c : ℂ) • N c) s θ =
      ((∏ t, u (s t) ^ 2 : ℝ) : ℂ) * sliceTransferWeight τ e' r e ζ N s θ := by
  unfold sliceTransferWeight
  have hf : ∀ i : Fin (m + 2), ((u (s (e i + τ)) : ℂ) • N (s (e i + τ))).conjTranspose *
      Matrix.diagonal (fun l ↦ phaseCharacter r (ζ l) (θ (e i))) *
        ((u (s (e i)) : ℂ) • N (s (e i))) =
      ((u (s (e i + τ)) * u (s (e i)) : ℝ) : ℂ) • ((N (s (e i + τ))).conjTranspose *
        Matrix.diagonal (fun l ↦ phaseCharacter r (ζ l) (θ (e i))) * N (s (e i))) := fun i ↦ by
    rw [Matrix.conjTranspose_smul]
    simp only [Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.ofReal_mul]
    rw [mul_comm (u (s (e i)) : ℂ)]
  simp only [hf]
  rw [List.prod_ofFn_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [← Complex.ofReal_prod]
  congr 1
  rw [Finset.prod_mul_distrib, Fintype.prod_equiv (e.trans (Equiv.addRight τ))
    (fun i ↦ u (s (e i + τ))) (fun t ↦ u (s t)) fun i ↦ rfl,
    Fintype.prod_equiv e (fun i ↦ u (s (e i))) (fun t ↦ u (s t)) fun i ↦ rfl,
    ← Finset.prod_mul_distrib]
  simp only [sq]

end Weight

/-! ### The Maxwell weight in time slices -/

section Maxwell

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [Fintype T] [Fintype Y] {n : ℕ}
  {τ : T} {e' : Fin n → Y} {r : ℝ}

/-- **The shifted Maxwell weight in time slices**: `e^{-‖F + β‖²/2}` is the product of the
magnetic weights `e^{-‖F(s_t) + β^mag_t‖²/2}` of the slices and of the electric weights
`e^{-‖F^el_t + β^el_t‖²/2}`. -/
theorem exp_neg_sum_sq_fieldStrength_add_eq_prod (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    (c : Configuration (timeSteps τ e') r 1) :
    Real.exp (-(∑ σ, (fieldStrength (timeSteps τ e') r 1 c σ + β σ) ^ 2) / 2) =
      (∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1 (configurationSlice τ e' r 1 t c) σ +
        spatialSlice t β σ) ^ 2) / 2)) *
      ∏ t, Real.exp (-(∑ b, (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) b +
        temporalSlice t β b) ^ 2) / 2) := by
  rw [← Finset.prod_mul_distrib]
  simp_rw [← Real.exp_add]
  rw [← Real.exp_sum, sum_plaquette_eq (fun σ ↦ (fieldStrength (timeSteps τ e') r 1 c σ + β σ) ^ 2),
    ← Finset.sum_neg_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [fieldStrength_configurationSlice]
  simp only [spatialSlice, temporalSlice]
  ring

theorem measurable_exp_neg_sum_sq_fieldStrength_slice (b : CubicalCell Y (Fin n) 2 → ℝ) :
    Measurable fun s : Configuration e' r 1 ↦
      Real.exp (-(∑ σ, (fieldStrength e' r 1 s σ + b σ) ^ 2) / 2) :=
  measurable_exp.comp ((Finset.measurable_sum _ fun σ _ ↦
    (((measurable_pi_apply σ).comp measurable_fieldStrength).add_const _).pow_const 2).neg.div_const
      2)

omit [Fintype T] [Fintype Y] in
/-- The electric argument `s_{t + τ} - s_t + [β, 0] - [d a, 0]` is measurable in the path. -/
theorem measurable_slicePath_electric [Finite Y] (hr : 0 < r) (t : T) (x : Configuration e' r 1) :
    Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      p.1 (t + τ) - p.1 t + x - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)) := by
  have := Fintype.ofFinite Y
  have hsub := measurable_sub_configuration (e := e') (k := 1) hr.ne'
  have h1 : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      p.1 (t + τ) - p.1 t :=
    hsub.comp (f := fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      (p.1 (t + τ), p.1 t)) (by fun_prop)
  have h2 : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)) :=
    (measurable_realShift (e := e') (r := r) (k := 1)).comp
      ((coboundary (R := ℝ) e' 0).continuous_of_finiteDimensional.measurable.comp
        (Measurable.of_eval fun v ↦ (measurable_pi_apply (t, v)).comp measurable_snd))
  have h3 := hsub.comp (((measurePreserving_add_right hr x).measurable.comp h1).prodMk h2)
  exact h3

/-- **The Maxwell weight of a path is integrable**: the magnetic weights of the slices times the
electric heat kernels between them, `∏ₜ e^{-‖F(s_t) + β^mag_t‖²/2} g₁^♯(s_{t+τ} - s_t + [β^el_t, 0]
- [d a_t, 0])`, is integrable over the paths, with all magnetic flux sectors: by the path integral
its integral is at most `∫ e^{-‖F + β‖²/2} < ∞`. -/
theorem integrable_slicePath_maxwell (hr : 0 < r) (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) :
    Integrable (fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      (∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1 (p.1 t) σ + spatialSlice t β σ) ^ 2) / 2)) *
        ∏ t, heatFibre e' r 1 1 (p.1 (t + τ) - p.1 t + realShift e' r 1 (temporalSlice t β) -
          realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))))
      ((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
        (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  have hm : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      (∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1 (p.1 t) σ + spatialSlice t β σ) ^ 2) / 2)) *
        ∏ t, heatFibre e' r 1 1 (p.1 (t + τ) - p.1 t + realShift e' r 1 (temporalSlice t β) -
          realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))) :=
    (Finset.measurable_prod _ fun t _ ↦ (measurable_exp_neg_sum_sq_fieldStrength_slice _).comp
      ((measurable_pi_apply t).comp measurable_fst)).mul (Finset.measurable_prod _ fun t _ ↦
        (measurable_heatFibre _).comp (measurable_slicePath_electric hr t _))
  have h0 : ∀ p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ),
      0 ≤ (∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1 (p.1 t) σ + spatialSlice t β σ) ^ 2) / 2)) *
        ∏ t, heatFibre e' r 1 1 (p.1 (t + τ) - p.1 t + realShift e' r 1 (temporalSlice t β) -
          realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))) := fun p ↦
    mul_nonneg (Finset.prod_nonneg fun t _ ↦ (Real.exp_pos _).le)
      (Finset.prod_nonneg fun t _ ↦ heatFibre_nonneg _ _)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 ?_⟩
  -- the path integral of the Maxwell weight
  set h : T → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞ := fun t E ↦
    ENNReal.ofReal (Real.exp (-(∑ b, (E b + temporalSlice t β b) ^ 2) / 2)) with hh
  have hhm : ∀ t, Measurable (h t) := fun t ↦ ENNReal.measurable_ofReal.comp
    (measurable_exp.comp ((Finset.measurable_sum _ fun b _ ↦
      ((measurable_pi_apply b).add_const _).pow_const 2).neg.div_const 2))
  set Ψ : (T → Configuration e' r 1) → (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℝ≥0∞ :=
    fun s _ ↦ ∏ t, ENNReal.ofReal
      (Real.exp (-(∑ σ, (fieldStrength e' r 1 (s t) σ + spatialSlice t β σ) ^ 2) / 2)) with hΨ
  have hΨm : Measurable (Function.uncurry Ψ) :=
    Finset.measurable_prod _ fun t _ ↦ ENNReal.measurable_ofReal.comp
      ((measurable_exp_neg_sum_sq_fieldStrength_slice _).comp
        ((measurable_pi_apply t).comp measurable_fst))
  have hpath := lintegral_eq_lintegral_slicePath (τ := τ) hr hΨm hhm
  have hlhs : ∫⁻ c : Configuration (timeSteps τ e') r 1,
      Ψ (fun t ↦ configurationSlice τ e' r 1 t c) (fun t ↦ temporalPhase τ e' r t c) *
        ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) < ∞ := by
    refine lt_of_le_of_lt (le_of_eq ?_)
      (lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top (e := timeSteps τ e') (k := 1) hr β)
    refine lintegral_congr fun c ↦ ?_
    rw [exp_neg_sum_sq_fieldStrength_add_eq_prod β c, ENNReal.ofReal_mul
      (Finset.prod_nonneg fun t _ ↦ (Real.exp_pos _).le), ENNReal.ofReal_prod_of_nonneg
        fun t _ ↦ (Real.exp_pos _).le, ENNReal.ofReal_prod_of_nonneg fun t _ ↦ (Real.exp_pos _).le]
  rw [hpath, ← lintegral_prod _ (measurable_slicePath_integrand hr hΨm hhm).aemeasurable] at hlhs
  refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) hlhs
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun t _ ↦ (Real.exp_pos _).le),
    ENNReal.ofReal_prod_of_nonneg fun t _ ↦ (Real.exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg fun t _ ↦ heatFibre_nonneg _ _]
  refine mul_le_mul_right (Finset.prod_le_prod fun t _ ↦ ?_) _
  rw [hh, fibreDensity_shiftedGaussian hr.ne', heatFibre, ENNReal.ofReal_toReal
    (fibreDensity_heat_ne_top hr one_ne_zero _)]
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left zero_le ?_)
  · congr 1
    abel
  · rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (one_le_pow₀ ?_)
    rw [Real.one_le_sqrt]
    nlinarith [Real.two_le_pi]

end Maxwell

/-! ### The external-field trace -/

section Trace

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [Fintype T] [Fintype Y] {n : ℕ}
  {τ : T} {e' : Fin n → Y} {r : ℝ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {m : ℕ}

variable (τ e' r) in
/-- **The integrand of the external-field trace** on the paths `(s, a)`, with the Bloch twist `w`
of the electric kernels: the magnetic weights of the slices, the slice-transfer weight at the
temporal phases `[a]` and the twisted electric heat kernels between consecutive slices,
`∏ₜ e^{-‖F(s_t) + β^mag_t‖²/2} W(s, [a])
∏ₜ (g₁ e^{i⟨w, ·⟩})^♯(s_{t+τ} - s_t + [β^el_t, 0] - [d a_t, 0])`. -/
noncomputable def sliceTraceIntegrand (e : Fin (m + 2) ≃ T) (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (w : CubicalCell Y (Fin n) 1 → ℝ) (N : Configuration e' r 1 → Matrix I J ℂ)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    (p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ)) : ℂ :=
  ((∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1 (p.1 t) σ + spatialSlice t β σ) ^ 2) / 2) : ℝ) :
    ℂ) * sliceTransferWeight τ e' r e ζ N p.1 (fun t v ↦ (p.2 (t, v) : AddCircle r)) *
    ∏ t, blochFibre e' r 1 1 w (p.1 (t + τ) - p.1 t + realShift e' r 1 (temporalSlice t β) -
      realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))

/-- **The external-field partition function with an electric Bloch twist as a path integral**:
`∫ e^{-‖F + β‖²/2} e^{i ∑ₜ ⟨w, F^el_t⟩} W =
  (2π)^{N |Y¹|/2} e^{-i ∑ₜ ⟨w, β^el_t⟩} ∫ sliceTraceIntegrand`. -/
theorem integral_exp_mul_sliceTransferWeight_eq_integral (hr : 0 < r) (e : Fin (m + 2) ≃ T)
    (ζ : I → CubicalCell Y (Fin n) 0 → ℤ) (w : CubicalCell Y (Fin n) 1 → ℝ)
    {N : Configuration e' r 1 → Matrix I J ℂ} (hN : ∀ i j, Measurable fun c ↦ N c i j)
    {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) :
    ∫ c : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, (fieldStrength (timeSteps τ e') r 1 c σ + β σ) ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ t, ∑ b, w b * temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) b :
          ℝ) * Complex.I) *
        sliceTransferWeight τ e' r e ζ N (fun t ↦ configurationSlice τ e' r 1 t c)
          (fun t ↦ temporalPhase τ e' r t c) =
      ((√(2 * π) ^ Fintype.card (CubicalCell Y (Fin n) 1)) ^ Fintype.card T : ℝ) *
        Complex.exp (-(∑ t, ∑ b, w b * temporalSlice t β b : ℝ) * Complex.I) *
        ∫ p, sliceTraceIntegrand τ e' r e ζ w N β p
          ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
            (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  set h : T → (CubicalCell Y (Fin n) 1 → ℝ) → ℂ := fun t E ↦
    (Real.exp (-(∑ b, (E b + temporalSlice t β b) ^ 2) / 2) : ℂ) *
      Complex.exp ((∑ b, w b * E b : ℝ) * Complex.I) with hh
  have hhm : ∀ t, Measurable (h t) := fun t ↦ by
    have h1 : Measurable fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
        Real.exp (-(∑ b, (E b + temporalSlice t β b) ^ 2) / 2) :=
      measurable_exp.comp ((Finset.measurable_sum _ fun b _ ↦
        ((measurable_pi_apply b).add_const _).pow_const 2).neg.div_const 2)
    have h2 : Measurable fun E : CubicalCell Y (Fin n) 1 → ℝ ↦ ∑ b, w b * E b := by fun_prop
    exact (Complex.measurable_ofReal.comp h1).mul
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h2).mul_const _))
  have hnh : ∀ t E, ‖h t E‖ₑ = ENNReal.ofReal (Real.exp (-(∑ b, (E b + temporalSlice t β b) ^ 2) /
      2)) := fun t E ↦ by
    rw [hh, enorm_mul, ← ofReal_norm (Complex.exp _), Complex.norm_exp_ofReal_mul_I,
      ENNReal.ofReal_one, mul_one, enorm_complex_ofReal, abs_of_nonneg (Real.exp_pos _).le]
  have hfd : ∀ t c, fibreDensity e' r 1 (fun x ↦ ‖h t x‖ₑ) c ≠ ∞ := fun t c ↦ by
    simp only [hnh]
    rw [fibreDensity_shiftedGaussian hr.ne']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fibreDensity_heat_ne_top hr one_ne_zero _)
  set Ψ : (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℂ :=
    fun p ↦ ((∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1 (p.1 t) σ +
      spatialSlice t β σ) ^ 2) / 2) : ℝ) : ℂ) * sliceTransferWeight τ e' r e ζ N p.1 p.2 with hΨ
  have hΨm : Measurable Ψ :=
    (Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun t _ ↦
      (measurable_exp_neg_sum_sq_fieldStrength_slice _).comp
        ((measurable_pi_apply t).comp measurable_fst))).mul
      (measurable_sliceTransferWeight e ζ hN)
  set K := ((Fintype.card J * Fintype.card I * C ^ 2) ^ (m + 2) : ℝ)
  have hint : ∫⁻ c : Configuration (timeSteps τ e') r 1,
      ‖Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c)‖ₑ *
        ∏ t, ‖h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))‖ₑ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K))
      (lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top (e := timeSteps τ e') (k := 1) hr
        β).ne) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun c ↦ ?_
    simp only [hnh, hΨ]
    rw [enorm_mul, enorm_complex_ofReal, abs_of_nonneg (Finset.prod_nonneg fun t _ ↦
      (Real.exp_pos _).le), ← ENNReal.ofReal_prod_of_nonneg fun t _ ↦ (Real.exp_pos _).le,
      exp_neg_sum_sq_fieldStrength_add_eq_prod β c, ENNReal.ofReal_mul (Finset.prod_nonneg
        fun t _ ↦ (Real.exp_pos _).le)]
    have hW := norm_sliceTransferWeight_le (τ := τ) e ζ hNC
      (fun t ↦ configurationSlice τ e' r 1 t c) (fun t ↦ temporalPhase τ e' r t c)
    have hW' : ‖sliceTransferWeight τ e' r e ζ N (fun t ↦ configurationSlice τ e' r 1 t c)
        (fun t ↦ temporalPhase τ e' r t c)‖ₑ ≤ ENNReal.ofReal K := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hW
    calc ENNReal.ofReal (∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1
          (configurationSlice τ e' r 1 t c) σ + spatialSlice t β σ) ^ 2) / 2)) *
          ‖sliceTransferWeight τ e' r e ζ N (fun t ↦ configurationSlice τ e' r 1 t c)
            (fun t ↦ temporalPhase τ e' r t c)‖ₑ *
          ENNReal.ofReal (∏ t, Real.exp (-(∑ b, (temporalSlice t
            (fieldStrength (timeSteps τ e') r 1 c) b + temporalSlice t β b) ^ 2) / 2))
        ≤ ENNReal.ofReal (∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1
          (configurationSlice τ e' r 1 t c) σ + spatialSlice t β σ) ^ 2) / 2)) *
          ENNReal.ofReal K *
          ENNReal.ofReal (∏ t, Real.exp (-(∑ b, (temporalSlice t
            (fieldStrength (timeSteps τ e') r 1 c) b + temporalSlice t β b) ^ 2) / 2)) := by
          gcongr
      _ = _ := by ring
  have hL : ∀ c : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, (fieldStrength (timeSteps τ e') r 1 c σ + β σ) ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ t, ∑ b, w b * temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) b :
          ℝ) * Complex.I) *
        sliceTransferWeight τ e' r e ζ N (fun t ↦ configurationSlice τ e' r 1 t c)
          (fun t ↦ temporalPhase τ e' r t c) =
      Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c) *
        ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) := fun c ↦ by
    simp only [hΨ, hh]
    rw [exp_neg_sum_sq_fieldStrength_add_eq_prod β c, Finset.prod_mul_distrib,
      Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    push_cast
    ring
  rw [integral_congr_ae (ae_of_all _ hL),
    integral_eq_integral_slicePath_cfibreDensity hr hΨm hhm hfd hint, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [hΨ, hh, sliceTraceIntegrand, cfibreDensity_shiftedGaussian hr.ne']
  have harg : ∀ t, p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)) +
      realShift e' r 1 (temporalSlice t β) = p.1 (t + τ) - p.1 t +
        realShift e' r 1 (temporalSlice t β) -
          realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)) := fun t ↦ by abel
  simp only [harg]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Complex.exp_sum, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  push_cast
  ring

/-- **The trace integrand as a sum over closed paths of modes**:
`Θ(s, a) = ∑_{j, l} ∏ᵢ conj w_{e i + τ}(s_{e i + τ})_{lᵢ jᵢ} χ_{ζ_{lᵢ}}(a_{e i})
κ_w(s_{e i + τ} - s_{e i} + [β^el_{e i}, 0] - [d a_{e i}, 0]) w_{e i}(s_{e i})_{lᵢ j_{i+1}}`, with
the magnetic weights `w_t = e^{-‖F + β^mag_t‖²/4} N` and the twisted heat kernel
`κ_w = (g₁ e^{i⟨w, ·⟩})^♯`. -/
theorem sliceTraceIntegrand_eq_sum (e : Fin (m + 2) ≃ T) (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (w : CubicalCell Y (Fin n) 1 → ℝ) (N : Configuration e' r 1 → Matrix I J ℂ)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    (p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ)) :
    sliceTraceIntegrand τ e' r e ζ w N β p = ∑ j : Fin (m + 2) → J, ∑ l : Fin (m + 2) → I,
      ∏ i, ((Real.exp (-(∑ σ, (fieldStrength e' r 1 (p.1 (e i + τ)) σ +
          spatialSlice (e i + τ) β σ) ^ 2) / 4) : ℂ) * conj (N (p.1 (e i + τ)) (l i) (j i))) *
        (gaugeCharacter r (ζ (l i)) (fun v ↦ p.2 (e i, v)) *
          blochFibre e' r 1 1 w (p.1 (e i + τ) - p.1 (e i) +
            realShift e' r 1 (temporalSlice (e i) β) -
              realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (e i, v)))) *
        ((Real.exp (-(∑ σ, (fieldStrength e' r 1 (p.1 (e i)) σ + spatialSlice (e i) β σ) ^ 2) /
          4) : ℂ) * N (p.1 (e i)) (l i) (j (finRotate (m + 2) i))) := by
  set x : T → ℝ := fun t ↦ ∑ σ, (fieldStrength e' r 1 (p.1 t) σ + spatialSlice t β σ) ^ 2 with hx
  set g : T → ℂ := fun t ↦ blochFibre e' r 1 1 w (p.1 (t + τ) - p.1 t +
    realShift e' r 1 (temporalSlice t β) - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))
    with hg
  have hmag : ∏ t, Real.exp (-x t / 2) =
      ∏ i : Fin (m + 2), (Real.exp (-x (e i + τ) / 4) * Real.exp (-x (e i) / 4)) := by
    rw [Finset.prod_mul_distrib, Fintype.prod_equiv (e.trans (Equiv.addRight τ))
      (fun i ↦ Real.exp (-x (e i + τ) / 4)) (fun t ↦ Real.exp (-x t / 4)) fun i ↦ rfl,
      Fintype.prod_equiv e (fun i ↦ Real.exp (-x (e i) / 4)) (fun t ↦ Real.exp (-x t / 4))
        fun i ↦ rfl, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  have hheat : ∏ t, g t = ∏ i : Fin (m + 2), g (e i) :=
    (Fintype.prod_equiv e (fun i ↦ g (e i)) g fun i ↦ rfl).symm
  unfold sliceTraceIntegrand
  rw [sliceTransferWeight_eq_sum]
  simp only [phaseCharacter_coe]
  change ((∏ t, Real.exp (-x t / 2) : ℝ) : ℂ) * _ * ∏ t, g t = _
  rw [hmag, hheat, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Complex.ofReal_prod, Complex.ofReal_mul]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [hx, hg]
  ring

/-- **The trace integrand is integrable** over the paths: it is bounded by a multiple of the Maxwell
weight of the path (`integrable_slicePath_maxwell`, `norm_sliceTransferWeight_le`,
`norm_blochFibre_le`). -/
theorem integrable_sliceTraceIntegrand (hr : 0 < r) (e : Fin (m + 2) ≃ T)
    (ζ : I → CubicalCell Y (Fin n) 0 → ℤ) (w : CubicalCell Y (Fin n) 1 → ℝ)
    {N : Configuration e' r 1 → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) :
    Integrable (sliceTraceIntegrand τ e' r e ζ w N β)
      ((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
        (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  have hmag : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      ∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1 (p.1 t) σ + spatialSlice t β σ) ^ 2) / 2) :=
    Finset.measurable_prod _ fun t _ ↦ (measurable_exp_neg_sum_sq_fieldStrength_slice _).comp
      ((measurable_pi_apply t).comp measurable_fst)
  have hheat : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      ∏ t, blochFibre e' r 1 1 w (p.1 (t + τ) - p.1 t + realShift e' r 1 (temporalSlice t β) -
        realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))) :=
    Finset.measurable_prod _ fun t _ ↦ (measurable_blochFibre hr one_ne_zero w).comp
      (measurable_slicePath_electric hr t _)
  have hπ : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) :=
    measurable_fst.prodMk (Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦
      AddCircle.measurable_mk'.comp ((measurable_pi_apply (t, v)).comp measurable_snd))
  have hW0 := measurable_sliceTransferWeight (τ := τ) (r := r) e ζ hN
  have hW : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      sliceTransferWeight τ e' r e ζ N p.1 (fun t v ↦ (p.2 (t, v) : AddCircle r)) := by
    have := hW0.comp hπ
    exact this
  have hΘ : Measurable (sliceTraceIntegrand τ e' r e ζ w N β) := by
    have := ((Complex.measurable_ofReal.comp hmag).mul hW).mul hheat
    exact this
  set K := ((Fintype.card J * Fintype.card I * C ^ 2) ^ (m + 2) : ℝ)
  refine Integrable.mono' ((integrable_slicePath_maxwell (τ := τ) hr β).const_mul K)
    hΘ.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  have h1 := norm_sliceTransferWeight_le (τ := τ) e ζ hNC p.1 fun t v ↦ (p.2 (t, v) : AddCircle r)
  have h2 : 0 ≤ ∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1 (p.1 t) σ +
      spatialSlice t β σ) ^ 2) / 2) := Finset.prod_nonneg fun t _ ↦ (Real.exp_pos _).le
  have h3 : ‖∏ t, blochFibre e' r 1 1 w (p.1 (t + τ) - p.1 t +
      realShift e' r 1 (temporalSlice t β) -
        realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))‖ ≤ ∏ t, heatFibre e' r 1 1
          (p.1 (t + τ) - p.1 t + realShift e' r 1 (temporalSlice t β) -
            realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))) := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun t _ ↦ norm_nonneg _)
      fun t _ ↦ norm_blochFibre_le hr one_ne_zero w _
  rw [sliceTraceIntegrand, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
  calc _ ≤ (∏ t, Real.exp (-(∑ σ, (fieldStrength e' r 1 (p.1 t) σ + spatialSlice t β σ) ^ 2) /
        2)) * K * ∏ t, heatFibre e' r 1 1 (p.1 (t + τ) - p.1 t +
          realShift e' r 1 (temporalSlice t β) -
            realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 h2) h3 (norm_nonneg _)
          (mul_nonneg h2 ((norm_nonneg _).trans h1))
    _ = _ := by ring

omit [AddCommGroup T] [AddCommGroup Y] in
/-- **Integrating a product over the temporal gauge parameters** of the times `e i`. -/
theorem integral_prod_temporal (e : Fin (m + 2) ≃ T)
    (F : Fin (m + 2) → (CubicalCell Y (Fin n) 0 → ℝ) → ℂ) :
    ∫ a, ∏ i, F i (fun v ↦ a (e i, v))
        ∂(Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) =
      ∏ i, ∫ α, F i α ∂(Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) := by
  have hmp := measurePreserving_curry_pi T (CubicalCell Y (Fin n) 0) (boxMeasure₁ r)
  rw [← integral_fintype_prod_eq_prod (𝕜 := ℂ) F, integral_pi_comp_equiv e
    (fun y ↦ ∏ i, F i (y i)), ← hmp.integral_comp']
  rfl

/-- **The gauge parameter integral of one link plane** is the electric kernel:
`∫_{[0, r)^{Y⁰}} χ_ζ(α) κ_w(x - [d α, 0]) dα = r^{|Y⁰|} electricKernel ζ w x`, `κ_w` the twisted
heat kernel `(g₁ e^{i⟨w, ·⟩})^♯`. -/
theorem integral_gaugeCharacter_mul_blochFibre (ζ : CubicalCell Y (Fin n) 0 → ℤ)
    (w : CubicalCell Y (Fin n) 1 → ℝ) (hr : 0 < r) (x : Configuration e' r 1) :
    ∫ α, gaugeCharacter r ζ α * blochFibre e' r 1 1 w (x - realShift e' r 1 (coboundary e' 0 α))
        ∂(Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) =
      ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) * electricKernel e' r 0 ζ w x := by
  have hpos : (0 : ℝ) < r ^ Fintype.card (CubicalCell Y (Fin n) 0) := pow_pos hr _
  rw [electricKernel, gaugeAverage, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
    Complex.ofReal_one, one_mul, volume_pi, Measure.restrict_pi_pi]

omit [AddCommGroup T] in
/-- A product over the link planes of bounded gauge-parameter integrands is integrable. -/
theorem integrable_prod_temporal_term (hr : 0 < r) (e : Fin (m + 2) ≃ T)
    (A B : Fin (m + 2) → ℂ) (ζ' : Fin (m + 2) → CubicalCell Y (Fin n) 0 → ℤ)
    (w : CubicalCell Y (Fin n) 1 → ℝ) (x : Fin (m + 2) → Configuration e' r 1) :
    Integrable (fun a : T × CubicalCell Y (Fin n) 0 → ℝ ↦ ∏ i, A i *
      (gaugeCharacter r (ζ' i) (fun v ↦ a (e i, v)) *
        blochFibre e' r 1 1 w (x i - realShift e' r 1 (coboundary e' 0 fun v ↦ a (e i, v)))) * B i)
      (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) := by
  set M := ((√(2 * π * (1 : ℝ≥0)))⁻¹ * (2 + √(2 * π * (1 : ℝ≥0)) / r)) ^
    Fintype.card (CubicalCell Y (Fin n) 1)
  have hsub := measurable_sub_configuration (e := e') (k := 1) hr.ne'
  have hmi : ∀ i, Measurable fun a : T × CubicalCell Y (Fin n) 0 → ℝ ↦
      gaugeCharacter r (ζ' i) (fun v ↦ a (e i, v)) *
        blochFibre e' r 1 1 w (x i - realShift e' r 1 (coboundary e' 0 fun v ↦ a (e i, v))) := by
    intro i
    have h1 : Measurable fun a : T × CubicalCell Y (Fin n) 0 → ℝ ↦ fun v ↦ a (e i, v) :=
      Measurable.of_eval fun v ↦ measurable_pi_apply (e i, v)
    have h2 := (measurable_sub_realShift_coboundary (e := e') (k := 0) hr.ne').comp
      (f := fun a : T × CubicalCell Y (Fin n) 0 → ℝ ↦ (x i, fun v ↦ a (e i, v)))
      (measurable_const.prodMk h1)
    exact ((measurable_gaugeCharacter (ζ' i)).comp h1).mul
      ((measurable_blochFibre hr one_ne_zero w).comp h2)
  refine ⟨(Finset.measurable_prod _ fun i _ ↦ (measurable_const.mul (hmi i)).mul
    measurable_const).aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (C := ∏ i, ‖A i‖ * M * ‖B i‖) (ae_of_all _ fun a ↦ ?_)⟩
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [norm_mul, norm_mul, norm_mul]
  simp only [gaugeCharacter, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_blochFibre_le hr one_ne_zero w _).trans (heatFibre_le hr one_ne_zero _))
      (norm_nonneg _)) (norm_nonneg _)

omit [AddCommGroup T] [Fintype T] in
/-- One link plane of the trace integrand: the gauge parameter integral is the electric kernel. -/
theorem integral_temporal_term (hr : 0 < r) (A B : ℂ) (ζ' : CubicalCell Y (Fin n) 0 → ℤ)
    (w : CubicalCell Y (Fin n) 1 → ℝ) (x : Configuration e' r 1) :
    ∫ α, A * (gaugeCharacter r ζ' α * blochFibre e' r 1 1 w (x - realShift e' r 1
        (coboundary e' 0 α))) * B ∂(Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) =
      A * (((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
        electricKernel e' r 0 ζ' w x) * B := by
  rw [integral_mul_const, integral_const_mul, integral_gaugeCharacter_mul_blochFibre ζ' w hr x]

variable [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace J]
  [MeasurableSingletonClass J]

omit [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace J]
  [MeasurableSingletonClass J] in
/-- **The cyclic product of the slice kernels, summed over the site-plane modes**, is the gauge
parameter integral of the trace integrand. -/
theorem sum_prod_sliceQKernel_eq (hr : 0 < r) (e : Fin (m + 2) ≃ T)
    (ζ : I → CubicalCell Y (Fin n) 0 → ℤ) (w : CubicalCell Y (Fin n) 1 → ℝ)
    (N : Configuration e' r 1 → Matrix I J ℂ)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) (s : T → Configuration e' r 1) :
    ∑ j : Fin (m + 2) → J, ∏ i, sliceQKernel e' r 0 ζ w (spatialSlice (e i + τ) β)
        (spatialSlice (e i) β) N N (realShift e' r (0 + 1) (temporalSlice (e i) β))
        ((s (e i + τ), j i), (s (e i), j (finRotate (m + 2) i))) =
      ((((r ^ Fintype.card (CubicalCell Y (Fin n) 0)) ^ (m + 2))⁻¹ : ℝ) : ℂ) *
        ∫ a, sliceTraceIntegrand τ e' r e ζ w N β (s, a)
          ∂(Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) := by
  simp only [sliceTraceIntegrand_eq_sum]
  have hterm : ∀ (j : Fin (m + 2) → J) (l : Fin (m + 2) → I),
      ∫ a, ∏ i, ((Real.exp (-(∑ σ, (fieldStrength e' r 1 (s (e i + τ)) σ +
          spatialSlice (e i + τ) β σ) ^ 2) / 4) : ℂ) * conj (N (s (e i + τ)) (l i) (j i))) *
        (gaugeCharacter r (ζ (l i)) (fun v ↦ a (e i, v)) *
          blochFibre e' r 1 1 w (s (e i + τ) - s (e i) +
            realShift e' r 1 (temporalSlice (e i) β) -
              realShift e' r 1 (coboundary e' 0 fun v ↦ a (e i, v)))) *
        ((Real.exp (-(∑ σ, (fieldStrength e' r 1 (s (e i)) σ + spatialSlice (e i) β σ) ^ 2) /
          4) : ℂ) * N (s (e i)) (l i) (j (finRotate (m + 2) i)))
          ∂(Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) =
        ∏ i, ((Real.exp (-(∑ σ, (fieldStrength e' r 1 (s (e i + τ)) σ +
          spatialSlice (e i + τ) β σ) ^ 2) / 4) : ℂ) * conj (N (s (e i + τ)) (l i) (j i))) *
        (((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) * electricKernel e' r 0 (ζ (l i))
          w (s (e i + τ) - s (e i) + realShift e' r 1 (temporalSlice (e i) β))) *
        ((Real.exp (-(∑ σ, (fieldStrength e' r 1 (s (e i)) σ + spatialSlice (e i) β σ) ^ 2) /
          4) : ℂ) * N (s (e i)) (l i) (j (finRotate (m + 2) i))) := fun j l ↦ by
    rw [integral_prod_temporal e (fun i α ↦ ((Real.exp (-(∑ σ, (fieldStrength e' r 1
      (s (e i + τ)) σ + spatialSlice (e i + τ) β σ) ^ 2) / 4) : ℂ) *
        conj (N (s (e i + τ)) (l i) (j i))) * (gaugeCharacter r (ζ (l i)) α *
          blochFibre e' r 1 1 w (s (e i + τ) - s (e i) + realShift e' r 1 (temporalSlice (e i) β) -
            realShift e' r 1 (coboundary e' 0 α))) *
        ((Real.exp (-(∑ σ, (fieldStrength e' r 1 (s (e i)) σ + spatialSlice (e i) β σ) ^ 2) /
          4) : ℂ) * N (s (e i)) (l i) (j (finRotate (m + 2) i))))]
    exact Finset.prod_congr rfl fun i _ ↦ integral_temporal_term hr _ _ _ w _
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
    integrable_prod_temporal_term hr e _ _ (fun i ↦ ζ (l i)) w _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ integrable_prod_temporal_term hr e _ _ (fun i ↦ ζ (l i)) w _,
    Finset.mul_sum]
  simp only [hterm]
  have hR : (((r ^ Fintype.card (CubicalCell Y (Fin n) 0)) ^ (m + 2))⁻¹ : ℝ) *
      (r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) ^ (m + 2) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hr.ne'))
  have hfac : ∀ (U V W : Fin (m + 2) → ℂ),
      ((((r ^ Fintype.card (CubicalCell Y (Fin n) 0)) ^ (m + 2))⁻¹ : ℝ) : ℂ) *
        ∏ i, U i * (((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) * V i) * W i =
      ∏ i, U i * V i * W i := fun U V W ↦ by
    have h1 : ∀ i, U i * (((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) * V i) * W i =
        ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) * (U i * V i * W i) :=
      fun i ↦ by ring
    rw [Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, hR, Complex.ofReal_one, one_mul]
  simp only [hfac]
  simp only [sliceQKernel]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [magneticWeight, map_mul, Complex.conj_ofReal]

variable (τ e' r) in
/-- **The slice transfer operator** `Q_t = X_{t + τ}⋆ U_t X_t` on `L²(G × J)` of a time `t`:
`X_t = X_{β^mag_t}` (`sliceX`, with the half kernels of the Bloch twist `w`) and `U_t` the
translation by the electric slice `[β^el_t, 0]` (`sliceTranslation`)
([LP] `eq:slab-external-trace`). -/
noncomputable def sliceQOp (hr : 0 < r) (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (w : CubicalCell Y (Fin n) 1 → ℝ) (N : Configuration e' r 1 → Matrix I J ℂ)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) (t : T) :
    Lp ℂ 2 (sliceMeasure e' r (0 + 1) J) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r (0 + 1) J) :=
  ContinuousLinearMap.adjoint (sliceX e' r 0 ζ w (spatialSlice (t + τ) β) N) ∘L
    ((sliceTranslation I hr (realShift e' r (0 + 1) (temporalSlice t β)) :
      Lp ℂ 2 (sliceMeasure e' r (0 + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r (0 + 1) I)) ∘L
      sliceX e' r 0 ζ w (spatialSlice t β) N)

/-- **The trace of the slice transfer operators is the path integral of the trace integrand**:
`tr (∏ᵢ Q_{e i}) = r^{-N |Y⁰|} ∫ sliceTraceIntegrand`, in every countable Hilbert basis of
`L²(G × J)`: the cyclic trace formula
(`MeasureTheory.tsum_inner_list_prod_apply_eq_integral_cyclicKernel`) with the kernels of `X⋆ U X`
(`hasL2Kernel_sliceQ`), and the electric kernels unfolded into their gauge parameter integrals
(`integral_gaugeCharacter_mul_heatFibre`). -/
theorem tsum_inner_sliceQOp_eq (hr : 0 < r) (e : Fin (m + 2) ≃ T)
    (he : ∀ i, e (finRotate (m + 2) i) + τ = e i) (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (w : CubicalCell Y (Fin n) 1 → ℝ)
    {N : Configuration e' r 1 → Matrix I J ℂ} (hN : ∀ i j, Measurable fun c ↦ N c i j)
    {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r (0 + 1) J))) :
    ∑' k, ⟪b k, (List.ofFn fun i ↦ sliceQOp τ e' r hr ζ w N β (e i)).prod (b k)⟫_ℂ =
      ((((r ^ Fintype.card (CubicalCell Y (Fin n) 0)) ^ (m + 2))⁻¹ : ℝ) : ℂ) *
        ∫ p, sliceTraceIntegrand τ e' r e ζ w N β p
          ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
            (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  have hσ := sigmaFinite_sliceMeasure (e := e') (k := 0 + 1) (I := J) hr
  have hσ' := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  set q : Fin (m + 2) → (Configuration e' r (0 + 1) × J) × (Configuration e' r (0 + 1) × J) → ℂ :=
    fun i ↦ sliceQKernel e' r 0 ζ w (spatialSlice (e i + τ) β) (spatialSlice (e i) β) N N
      (realShift e' r (0 + 1) (temporalSlice (e i) β)) with hq
  have hqk : ∀ i, HasL2Kernel (sliceQOp τ e' r hr ζ w N β (e i)) (q i) ∧
      MemLp (q i) 2 ((sliceMeasure e' r (0 + 1) J).prod (sliceMeasure e' r (0 + 1) J)) :=
    fun i ↦ hasL2Kernel_sliceQ hr ζ w _ _ hN hN hNC hNC _
  have hqm : ∀ i, StronglyMeasurable (q i) := fun i ↦
    (measurable_sliceQKernel hr ζ w _ _ hN hN _).stronglyMeasurable
  rw [tsum_inner_list_prod_apply_eq_integral_cyclicKernel
      (fun i ↦ sliceQOp τ e' r hr ζ w N β (e i)) q (fun i ↦ (hqk i).1) (fun i ↦ (hqk i).2) hqm b,
    integral_pi_prod_count (integrable_cyclicKernel (fun i ↦ (hqk i).2) hqm),
    integral_pi_comp_equiv (e.trans (Equiv.addRight τ)),
    integral_prod _ (integrable_sliceTraceIntegrand hr e ζ w hN hNC β), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  simp only [cyclicKernel, Equiv.trans_apply, Equiv.coe_addRight, he, hq]
  exact sum_prod_sliceQKernel_eq hr e ζ w N β s

/-- **[LP] `eq:slab-external-trace` for a slice-transfer weight, with an electric Bloch twist**:
with all magnetic flux sectors, in every Hilbert basis of the link-plane space `L²(G × I)`,

`∫ e^{-‖F + β‖²/2} e^{i ∑ₜ ⟨w, F^el_t⟩} W =
  ((2π)^{|Y¹|/2} r^{|Y⁰|})^N e^{-i ∑ₜ ⟨w, β^el_t⟩} tr (∏ᵢ U_{e i} X_{e i} X_{e i}⋆)`,

the times `e 0, e 1, …` decreasing by `τ`, `X_t = K_w^{1/2} M_{β^mag_t}` (`sliceX` with the twisted
half kernels, Hilbert–Schmidt) and `U_t` the translation by the electric slice `[β^el_t, 0]`
(`sliceTranslation`), unitary. Without twist (`w = 0`) this is [LP] `eq:slab-external-trace`; the
twist `w = 2π ξ 1_S / r` of a cycle `S` gives the Bloch traces of
[TP] `eq:interacting-zero-flux-Bloch`. -/
theorem integral_exp_mul_sliceTransferWeight_eq_trace (hr : 0 < r) (e : Fin (m + 2) ≃ T)
    (he : ∀ i, e (finRotate (m + 2) i) + τ = e i) (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (w : CubicalCell Y (Fin n) 1 → ℝ)
    {N : Configuration e' r 1 → Matrix I J ℂ} (hN : ∀ i j, Measurable fun c ↦ N c i j)
    {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r (0 + 1) I))) :
    ∫ c : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, (fieldStrength (timeSteps τ e') r 1 c σ + β σ) ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ t, ∑ b, w b * temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) b :
          ℝ) * Complex.I) *
        sliceTransferWeight τ e' r e ζ N (fun t ↦ configurationSlice τ e' r 1 t c)
          (fun t ↦ temporalPhase τ e' r t c) =
      (((√(2 * π) ^ Fintype.card (CubicalCell Y (Fin n) 1) *
          r ^ Fintype.card (CubicalCell Y (Fin n) 0)) ^ (m + 2) : ℝ) : ℂ) *
        Complex.exp (-(∑ t, ∑ b, w b * temporalSlice t β b : ℝ) * Complex.I) *
        ∑' k, ⟪c k, (List.ofFn fun i ↦
          (sliceTranslation I hr (realShift e' r (0 + 1) (temporalSlice (e i) β)) :
            Lp ℂ 2 (sliceMeasure e' r (0 + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r (0 + 1) I)) *
          (sliceX e' r 0 ζ w (spatialSlice (e i) β) N ∘L
            ContinuousLinearMap.adjoint (sliceX e' r 0 ζ w (spatialSlice (e i) β) N))).prod
          (c k)⟫_ℂ := by
  have hex := exists_countable_hilbertBasis_slice (e := e') (k := 0 + 1) (I := J) hr
  obtain ⟨v, hv, hb⟩ := hex
  obtain ⟨b⟩ := hb
  have hT : Fintype.card T = m + 2 := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  have hσ := sigmaFinite_sliceMeasure (e := e') (k := 0 + 1) (I := J) hr
  have hσ' := sigmaFinite_sliceMeasure (e := e') (k := 0 + 1) (I := I) hr
  have hX : ∀ i, ∑' j, ‖sliceX e' r 0 ζ w (spatialSlice (e i) β) N (b j)‖ₑ ^ 2 ≠ ∞ := fun i ↦
    tsum_enorm_apply_sq_ne_top_of_hasL2Kernel
      (hasL2Kernel_sliceX (memLp_halfKernelMul hr ζ w _ hN hNC))
      (memLp_halfKernelMul hr ζ w _ hN hNC) b
  have hreg := ContinuousLinearMap.tsum_inner_list_prod_adjoint_comp_rotate b c
    (fun i ↦ (sliceTranslation I hr (realShift e' r (0 + 1) (temporalSlice (e i) β)) :
      Lp ℂ 2 (sliceMeasure e' r (0 + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r (0 + 1) I)))
    (fun i ↦ sliceX e' r 0 ζ w (spatialSlice (e i) β) N) hX
  have hrot : ∀ i, e ((finRotate (m + 2)).symm i) = e i + τ := fun i ↦ by
    have := he ((finRotate (m + 2)).symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  simp only [hrot] at hreg
  have htr := tsum_inner_sliceQOp_eq hr e he ζ w hN hNC β b
  simp only [sliceQOp] at htr
  rw [← hreg, htr, integral_exp_mul_sliceTransferWeight_eq_integral hr e ζ w hN hNC β, hT]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  push_cast
  rw [mul_pow]
  field_simp

end Trace

end AbelianGauge
