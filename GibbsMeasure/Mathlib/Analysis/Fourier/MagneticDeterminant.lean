/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticSymbol
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.LatticeResolvent
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Moments
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The second-order coefficient of a magnetic lattice determinant

Let `H = ε + H₁ + H₂` be a jet of symbols on `ℤ^ι` whose part of degree zero is the lattice
Laplace symbol `ε(κ) = ∑_μ 4 sin² (κ_μ / 2)` times the identity of `ℂⁿ`, and `θ` the phase of the
truncated product (`MagneticSymbol`). The coefficient of degree two of the trace per cell of
`log (H + m)` is

  `logDetCoeff θ H₁ H₂ m = (2π)^{-d} ∫_{[-π,π]^ι} Re tr [log(λ + m)(H)_⋆]₂ dκ`,

`[·]₂` the part of degree two of the functional calculus (`MagneticSymbol.funCalc`); by
`MagneticSymbol.hasDerivAt_funCalc_log` its `m`-derivative is the coefficient of the `⋆`-inverse
of `H + m`.

* `re_trace_funCalc_log_c₂`: the explicit integrand
  `tr H₂/(ε+m) - tr H₁²/(2(ε+m)²) - n (S/(3(ε+m)³) - R/(4(ε+m)²))`, with
  `S = 8 ∑ θ_{ab} θ_{ad} cos κ_a sin κ_b sin κ_d` and `R = 4 ∑ θ_{ab}² cos κ_a cos κ_b`.
* `exists_abs_logDetCoeff_sub_le`: **the logarithmic divergence in four dimensions.** Let `θ`,
  `H₁`, `H₂` depend on parameters `x` linearly, linearly and quadratically, with `C¹` and
  continuous coefficients. Then for `0 < m ≤ 1`
  `logDetCoeff = ((n/3) ∑ θ_{ab}² - ½ Re tr H₁(0)²) / (16π²) · log m⁻¹ + O(|x|²)`,
  uniformly in `x`. Only the values at zero momentum enter the coefficient of `log m⁻¹`: the
  first-order symbol `H₁(0)` and the magnetic term of the functional calculus; `H₂` and the
  momentum dependence contribute `O(|x|²)`.

This is the coefficient of `log(1/η²)` of the one-loop determinant on a constant curvature
background. Searched: Mathlib at the pin and open Mathlib PRs ("magnetic", "determinant
asymptotics", "heat kernel coefficient": none).
-/

@[expose] public section

open MeasureTheory Real Set Filter Finset
open scoped Matrix.Norms.L2Operator

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The derivatives of the lattice Laplace symbol -/

theorem hasLineDerivAt_latticeLaplaceSymbol (κ : ι → ℝ) (a : ι) :
    HasLineDerivAt ℝ latticeLaplaceSymbol (2 * Real.sin (κ a)) κ (Pi.single a 1) := by
  unfold HasLineDerivAt latticeLaplaceSymbol
  have hμ (μ : ι) :
      HasDerivAt (fun t : ℝ ↦ 4 * Real.sin ((κ + t • (Pi.single a 1 : ι → ℝ)) μ / 2) ^ 2)
        (2 * Real.sin (κ μ) * ((Pi.single a 1 : ι → ℝ) μ)) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ (κ + t • (Pi.single a 1 : ι → ℝ)) μ / 2)
        ((Pi.single a 1 : ι → ℝ) μ / 2) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single a 1 : ι → ℝ) μ)).const_add
        (κ μ)).div_const 2
      simpa using this
    have := ((h₁.sin).pow 2).const_mul 4
    refine this.congr_deriv ?_
    simp only [Pi.add_apply, zero_smul, Pi.zero_apply, add_zero, Nat.cast_ofNat]
    rw [show κ μ = 2 * (κ μ / 2) by ring, Real.sin_two_mul]
    ring_nf
  have := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦ hμ μ
  refine this.congr_deriv ?_
  simp [Pi.single_apply]

theorem pderiv_latticeLaplaceSymbol (a : ι) :
    pderiv a (latticeLaplaceSymbol (ι := ι)) = fun κ ↦ 2 * Real.sin (κ a) := by
  funext κ
  exact pderiv_eq (hasLineDerivAt_latticeLaplaceSymbol κ a)

theorem hasLineDerivAt_pderiv_latticeLaplaceSymbol (κ : ι → ℝ) (a c : ι) :
    HasLineDerivAt ℝ (pderiv a (latticeLaplaceSymbol (ι := ι)))
      (if a = c then 2 * Real.cos (κ a) else 0) κ (Pi.single c 1) := by
  rw [pderiv_latticeLaplaceSymbol]
  unfold HasLineDerivAt
  have h₁ : HasDerivAt (fun t : ℝ ↦ (κ + t • (Pi.single c 1 : ι → ℝ)) a)
      ((Pi.single c 1 : ι → ℝ) a) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single c 1 : ι → ℝ) a)).const_add (κ a)
    simpa using this
  refine ((h₁.sin).const_mul 2).congr_deriv ?_
  simp only [Pi.add_apply, zero_smul, Pi.zero_apply, add_zero, Pi.single_apply]
  split_ifs <;> ring

theorem pderiv_pderiv_latticeLaplaceSymbol (κ : ι → ℝ) (a c : ι) :
    pderiv c (pderiv a (latticeLaplaceSymbol (ι := ι))) κ =
      if a = c then 2 * Real.cos (κ a) else 0 :=
  pderiv_eq (hasLineDerivAt_pderiv_latticeLaplaceSymbol κ a c)

/-- The curvature form `S` for the lattice Laplace symbol:
`8 ∑ θ_{ab} θ_{ad} cos κ_a sin κ_b sin κ_d`. -/
theorem curvS_latticeLaplaceSymbol (θ : ι → ι → ℝ) (κ : ι → ℝ) :
    curvS θ latticeLaplaceSymbol κ = 8 * ∑ a, ∑ b, ∑ d, θ a b * θ a d *
      (Real.cos (κ a) * Real.sin (κ b) * Real.sin (κ d)) := by
  unfold curvS
  simp only [pderiv_pderiv_latticeLaplaceSymbol]
  simp only [pderiv_latticeLaplaceSymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [Ne.symm hc]) (by simp)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [↓reduceIte]
  ring

/-- The curvature form `R` for the lattice Laplace symbol: `4 ∑ θ_{ab}² cos κ_a cos κ_b`. -/
theorem curvR_latticeLaplaceSymbol (θ : ι → ι → ℝ) (κ : ι → ℝ) :
    curvR θ latticeLaplaceSymbol κ = 4 * ∑ a, ∑ b, θ a b * θ a b *
      (Real.cos (κ a) * Real.cos (κ b)) := by
  unfold curvR
  simp only [pderiv_pderiv_latticeLaplaceSymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [Ne.symm hc]) (by simp)]
  rw [Finset.sum_eq_single b (fun d _ hd ↦ by simp [Ne.symm hd]) (by simp)]
  simp only [↓reduceIte]
  ring

/-! ### Gaussian moments and the trigonometric principal parts -/

omit [DecidableEq ι] in
theorem integral_exp_neg_sum_sq_mul (c : ℝ) :
    ∫ u : ι → ℝ, exp (-∑ μ, u μ ^ 2) * c = c * √π ^ Fintype.card ι := by
  have h := integral_prod_pow_mul_exp_neg_sum_sq (ι := ι) (fun _ ↦ 0)
  simp only [pow_zero, Finset.prod_const_one, one_mul, integral_exp_neg_sq, Finset.prod_const,
    Finset.card_univ] at h
  rw [integral_mul_const, h, mul_comm]

theorem integral_exp_neg_sum_sq_mul_mul (b d : ι) :
    ∫ u : ι → ℝ, exp (-∑ μ, u μ ^ 2) * (u b * u d) =
      if b = d then √π ^ Fintype.card ι / 2 else 0 := by
  have h := integral_prod_pow_mul_exp_neg_sum_sq (ι := ι) (Pi.single b 1 + Pi.single d 1)
  have hprod (u : ι → ℝ) :
      ∏ i, u i ^ ((Pi.single b 1 + Pi.single d 1 : ι → ℕ) i) = u b * u d := by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Pi.single_apply, pow_ite,
      pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hprod] at h
  rw [show (fun u : ι → ℝ ↦ exp (-∑ μ, u μ ^ 2) * (u b * u d)) =
    fun u ↦ (u b * u d) * exp (-∑ μ, u μ ^ 2) by funext; ring, h]
  split_ifs with hbd
  · subst hbd
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
    have hb : (Pi.single b 1 + Pi.single b 1 : ι → ℕ) b = 2 := by simp
    rw [hb, integral_sq_mul_exp_neg_sq]
    rw [Finset.prod_congr rfl (g := fun _ ↦ √π) fun i hi ↦ by
      have : i ≠ b := Finset.ne_of_mem_erase hi
      simp [this, integral_exp_neg_sq]]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
    have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨b⟩
    conv_rhs => rw [show Fintype.card ι = Fintype.card ι - 1 + 1 by omega, pow_succ']
    ring
  · refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    have hb : (Pi.single b 1 + Pi.single d 1 : ι → ℕ) b = 1 := by
      simp [hbd]
    rw [hb]
    simpa using integral_pow_odd_mul_exp_neg_sq 0

omit [Fintype ι] [DecidableEq ι] in
/-- `|cos x sin y sin z - y z| ≤ (5/6) r⁴` for `|x|, |y|, |z| ≤ r`. -/
theorem abs_cos_mul_sin_mul_sin_sub_le {x y z r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hz : |z| ≤ r) :
    |Real.cos x * Real.sin y * Real.sin z - y * z| ≤ 5 / 6 * r ^ 4 := by
  have hr : 0 ≤ r := (abs_nonneg x).trans hx
  have hc : |Real.cos x - 1| ≤ r ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one x])]
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    have : x ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    linarith
  have hsy : |Real.sin y| ≤ r := Real.abs_sin_le_abs.trans hy
  have hsz : |Real.sin z| ≤ r := Real.abs_sin_le_abs.trans hz
  have hy3 : |Real.sin y - y| ≤ r ^ 3 / 6 := by
    rw [abs_sub_comm]
    exact (Real.abs_sub_sin_le y).trans (by gcongr)
  have hz3 : |Real.sin z - z| ≤ r ^ 3 / 6 := by
    rw [abs_sub_comm]
    exact (Real.abs_sub_sin_le z).trans (by gcongr)
  have hsplit : Real.cos x * Real.sin y * Real.sin z - y * z =
      (Real.cos x - 1) * (Real.sin y * Real.sin z) + ((Real.sin y - y) * Real.sin z +
        y * (Real.sin z - z)) := by ring
  rw [hsplit]
  calc _ ≤ |Real.cos x - 1| * (|Real.sin y| * |Real.sin z|) +
        (|Real.sin y - y| * |Real.sin z| + |y| * |Real.sin z - z|) := by
        refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_mul]) ?_)
        refine (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ r ^ 2 / 2 * (r * r) + (r ^ 3 / 6 * r + r * (r ^ 3 / 6)) := by
        gcongr
    _ = 5 / 6 * r ^ 4 := by ring

omit [DecidableEq ι] in
theorem abs_le_sqrt_sum_sq (κ : ι → ℝ) (a : ι) : |κ a| ≤ √(∑ μ, κ μ ^ 2) :=
  Real.abs_le_sqrt (Finset.single_le_sum (fun μ _ ↦ sq_nonneg (κ μ)) (Finset.mem_univ a))

omit [DecidableEq ι] in
theorem sqrt_sum_sq_le_of_mem_brillouinZone {κ : ι → ℝ} (hκ : κ ∈ brillouinZone ι) :
    √(∑ μ, κ μ ^ 2) ≤ √(Fintype.card ι * π ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  have : ∑ μ, κ μ ^ 2 ≤ ∑ _μ : ι, π ^ 2 := Finset.sum_le_sum fun μ _ ↦ by
    obtain ⟨h₁, h₂⟩ := hκ μ (Set.mem_univ μ)
    nlinarith [Real.pi_pos]
  simpa using this

/-! ### The coefficient of degree two of the logarithm -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The coefficient of degree two of the trace per cell of `log (H + m)`**, for
`H = ε + H₁ + H₂` with `ε` the lattice Laplace symbol and the phase `θ`:
`(2π)^{-d} ∫_{[-π,π]^ι} Re tr [log(λ + m)(H)_⋆]₂ dκ`. -/
noncomputable def logDetCoeff (θ : ι → ι → ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ) (m : ℝ) : ℝ :=
  ((2 * π) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι,
    (Matrix.trace ((funCalc θ latticeLaplaceSymbol H₁ H₂ (Jet3.log m)).c₂ κ)).re

/-- **The integrand of `logDetCoeff`**:
`Re tr H₂/(ε+m) - Re tr H₁²/(2(ε+m)²) - n (S/(3(ε+m)³) - R/(4(ε+m)²))`. -/
theorem re_trace_funCalc_log_c₂ (θ : ι → ι → ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ) (m : ℝ)
    (κ : ι → ℝ) :
    (Matrix.trace ((funCalc θ latticeLaplaceSymbol H₁ H₂ (Jet3.log m)).c₂ κ)).re =
      (Matrix.trace (H₂ κ)).re / (latticeLaplaceSymbol κ + m) -
        (Matrix.trace (H₁ κ * H₁ κ)).re / (2 * (latticeLaplaceSymbol κ + m) ^ 2) -
        Fintype.card n *
          (curvS θ latticeLaplaceSymbol κ / (3 * (latticeLaplaceSymbol κ + m) ^ 3) -
            curvR θ latticeLaplaceSymbol κ / (4 * (latticeLaplaceSymbol κ + m) ^ 2)) := by
  simp only [funCalc, curvatureTerm, Jet3.log, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, Complex.sub_re, Complex.add_re, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.natCast_re, Complex.natCast_im, mul_zero]
  field_simp
  ring

/-! ### The logarithmic divergence in four dimensions -/

section Asymptotics

variable {ρ : Type*} [Fintype ρ]

omit [Fintype ι] [DecidableEq ι] in
theorem sum_comm₄ {α β γ δ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (F : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

omit [Fintype ι] [DecidableEq ι] in
theorem sum_comm₅ {α β γ δ ε' M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε'] (F : α → β → γ → δ → ε' → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, F a b c d e :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ a, ∑ d, ∑ e, ∑ b, ∑ c, F a b c d e :=
        Finset.sum_congr rfl fun a _ ↦ sum_comm₄ fun b c d e ↦ F a b c d e
    _ = ∑ d, ∑ a, ∑ e, ∑ b, ∑ c, F a b c d e := Finset.sum_comm
    _ = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, F a b c d e := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm


/-- The decomposition of the integrand of `logDetCoeff` into the quadratic monomials of the
parameters: for `θ = ∑ xᵢ Θᵢ`, `H₁ = ∑ xᵢ H₁ᵢ`, `H₂ = ∑ xᵢ xⱼ H₂ᵢⱼ`, the integrand is
`∑ᵢⱼ xᵢ xⱼ (Aᵢⱼ/(ε+m) + Bᵢⱼ/(ε+m)² + Cᵢⱼ/(ε+m)³)`. -/
theorem re_trace_funCalc_log_c₂_param (Θ : ρ → ι → ι → ℝ) (H1c : ρ → (ι → ℝ) → Matrix n n ℂ)
    (H2c : ρ → ρ → (ι → ℝ) → Matrix n n ℂ) (x : ρ → ℝ) {m : ℝ} (hm : 0 < m) (κ : ι → ℝ) :
    (Matrix.trace ((funCalc (fun a b ↦ ∑ i, x i * Θ i a b) latticeLaplaceSymbol
      (fun κ ↦ ∑ i, (x i : ℂ) • H1c i κ) (fun κ ↦ ∑ i, ∑ j, ((x i * x j : ℝ) : ℂ) • H2c i j κ)
      (Jet3.log m)).c₂ κ)).re =
      ∑ i, ∑ j, x i * x j * ((Matrix.trace (H2c i j κ)).re / (latticeLaplaceSymbol κ + m) ^ 1 +
        (-(Matrix.trace (H1c i κ * H1c j κ)).re / 2 + Fintype.card n *
          ∑ a, ∑ b, Θ i a b * Θ j a b * (Real.cos (κ a) * Real.cos (κ b))) /
            (latticeLaplaceSymbol κ + m) ^ 2 +
        (-(8 * Fintype.card n / 3) * ∑ a, ∑ b, ∑ d, Θ i a b * Θ j a d *
          (Real.cos (κ a) * Real.sin (κ b) * Real.sin (κ d))) /
            (latticeLaplaceSymbol κ + m) ^ 3) := by
  have hpos : 0 < latticeLaplaceSymbol κ + m := add_pos_of_nonneg_of_pos
    (latticeLaplaceSymbol_nonneg κ) hm
  obtain ⟨AA, hAA⟩ : ∃ AA : ρ → ρ → ℝ, AA = fun i j ↦ (Matrix.trace (H2c i j κ)).re := ⟨_, rfl⟩
  obtain ⟨TT, hTT⟩ : ∃ TT : ρ → ρ → ℝ,
    TT = fun i j ↦ (Matrix.trace (H1c i κ * H1c j κ)).re := ⟨_, rfl⟩
  obtain ⟨RR, hRR⟩ : ∃ RR : ρ → ρ → ℝ, RR = fun i j ↦
    ∑ a, ∑ b, Θ i a b * Θ j a b * (Real.cos (κ a) * Real.cos (κ b)) := ⟨_, rfl⟩
  obtain ⟨SS, hSS⟩ : ∃ SS : ρ → ρ → ℝ, SS = fun i j ↦ ∑ a, ∑ b, ∑ d, Θ i a b * Θ j a d *
    (Real.cos (κ a) * Real.sin (κ b) * Real.sin (κ d)) := ⟨_, rfl⟩
  have hA : (Matrix.trace (∑ i, ∑ j, ((x i * x j : ℝ) : ℂ) • H2c i j κ)).re =
      ∑ i, ∑ j, x i * x j * AA i j := by
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
      Complex.re_ofReal_mul, hAA]
  have hT : (Matrix.trace ((∑ i, (x i : ℂ) • H1c i κ) * ∑ j, (x j : ℂ) • H1c j κ)).re =
      ∑ i, ∑ j, x i * x j * TT i j := by
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, Complex.re_sum, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hTT]
  have hR : ∑ a, ∑ b, (∑ i, x i * Θ i a b) * (∑ i, x i * Θ i a b) *
      (Real.cos (κ a) * Real.cos (κ b)) = ∑ i, ∑ j, x i * x j * RR i j := by
    calc _ = ∑ a, ∑ b, ∑ i, ∑ j, x i * x j *
          (Θ i a b * Θ j a b * (Real.cos (κ a) * Real.cos (κ b))) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          rw [sum_comm₄]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [hRR, Finset.mul_sum]
  have hS : ∑ a, ∑ b, ∑ d, (∑ i, x i * Θ i a b) * (∑ i, x i * Θ i a d) *
      (Real.cos (κ a) * Real.sin (κ b) * Real.sin (κ d)) = ∑ i, ∑ j, x i * x j * SS i j := by
    calc _ = ∑ a, ∑ b, ∑ d, ∑ i, ∑ j, x i * x j *
          (Θ i a b * Θ j a d * (Real.cos (κ a) * Real.sin (κ b) * Real.sin (κ d))) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          rw [sum_comm₅]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [hSS, Finset.mul_sum]
  rw [re_trace_funCalc_log_c₂, curvS_latticeLaplaceSymbol, curvR_latticeLaplaceSymbol, hA, hT,
    hR, hS]
  rw [show (∑ i, ∑ j, x i * x j * AA i j) / (latticeLaplaceSymbol κ + m) -
      (∑ i, ∑ j, x i * x j * TT i j) / (2 * (latticeLaplaceSymbol κ + m) ^ 2) -
      Fintype.card n * (8 * (∑ i, ∑ j, x i * x j * SS i j) /
          (3 * (latticeLaplaceSymbol κ + m) ^ 3) -
        4 * (∑ i, ∑ j, x i * x j * RR i j) / (4 * (latticeLaplaceSymbol κ + m) ^ 2)) =
      ∑ i, ∑ j, (x i * x j * AA i j / (latticeLaplaceSymbol κ + m) -
        x i * x j * TT i j / (2 * (latticeLaplaceSymbol κ + m) ^ 2) -
        Fintype.card n * (8 * (x i * x j * SS i j) / (3 * (latticeLaplaceSymbol κ + m) ^ 3) -
          4 * (x i * x j * RR i j) / (4 * (latticeLaplaceSymbol κ + m) ^ 2))) by
    simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  subst hAA hTT hRR hSS
  field_simp
  ring

omit [DecidableEq ι] [DecidableEq n] in
theorem re_trace_sum_smul_mul_sum_smul (H : ρ → Matrix n n ℂ) (x : ρ → ℝ) :
    (Matrix.trace ((∑ i, (x i : ℂ) • H i) * ∑ j, (x j : ℂ) • H j)).re =
      ∑ i, ∑ j, x i * x j * (Matrix.trace (H i * H j)).re := by
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Complex.re_sum, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

omit [DecidableEq ι] in
theorem sum_sum_param_mul_param (Θ : ρ → ι → ι → ℝ) (x : ρ → ℝ) (c : ι → ι → ℝ) :
    ∑ a, ∑ b, (∑ i, x i * Θ i a b) * (∑ i, x i * Θ i a b) * c a b =
      ∑ i, ∑ j, x i * x j * ∑ a, ∑ b, Θ i a b * Θ j a b * c a b := by
  calc _ = ∑ a, ∑ b, ∑ i, ∑ j, x i * x j * (Θ i a b * Θ j a b * c a b) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
        rw [sum_comm₄]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Finset.mul_sum]

omit [DecidableEq ι] in
theorem integrable_exp_neg_sum_sq_mul_mul (b d : ι) :
    Integrable fun u : ι → ℝ ↦ exp (-∑ μ, u μ ^ 2) * (u b * u d) := by
  refine (integrable_sqrt_sum_sq_pow_mul_exp (ι := ι) 2 one_pos).mono'
    (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, one_mul, mul_comm, Real.norm_eq_abs,
    abs_mul]
  exact mul_le_mul_of_nonneg_right (by
    rw [sq]; exact mul_le_mul (abs_le_sqrt_sum_sq u b) (abs_le_sqrt_sum_sq u d)
      (abs_nonneg _) (sqrt_nonneg _)) (exp_pos _).le

/-- **The logarithmic divergence of the coefficient of degree two in four dimensions.** Let the
phase, the first- and the second-order symbol depend on parameters `x` linearly, linearly and
quadratically, `θ = ∑ xᵢ Θᵢ`, `H₁ = ∑ xᵢ H₁ᵢ`, `H₂ = ∑ xᵢ xⱼ H₂ᵢⱼ`, with `Re tr H₁ᵢ H₁ⱼ` of class
`C¹` and `Re tr H₂ᵢⱼ` continuous. Then, uniformly in `x` and `0 < m ≤ 1`,
`logDetCoeff θ H₁ H₂ m = ((n/3) ∑ θ_{ab}² - ½ Re tr H₁(0)²) / (16π²) · log m⁻¹ + O(|x|²)`. -/
theorem exists_abs_logDetCoeff_sub_le (hd : Fintype.card ι = 4) (Θ : ρ → ι → ι → ℝ)
    (H1c : ρ → (ι → ℝ) → Matrix n n ℂ) (H2c : ρ → ρ → (ι → ℝ) → Matrix n n ℂ)
    (hH1 : ∀ i j, ContDiff ℝ 1 fun κ ↦ (Matrix.trace (H1c i κ * H1c j κ)).re)
    (hH2 : ∀ i j, Continuous fun κ ↦ (Matrix.trace (H2c i j κ)).re) :
    ∃ C, ∀ (x : ρ → ℝ) (m : ℝ), 0 < m → m ≤ 1 →
      |logDetCoeff (fun a b ↦ ∑ i, x i * Θ i a b) (fun κ ↦ ∑ i, (x i : ℂ) • H1c i κ)
          (fun κ ↦ ∑ i, ∑ j, ((x i * x j : ℝ) : ℂ) • H2c i j κ) m -
        (Fintype.card n / 3 * ∑ a, ∑ b, (∑ i, x i * Θ i a b) ^ 2 -
          (Matrix.trace ((∑ i, (x i : ℂ) • H1c i 0) * ∑ i, (x i : ℂ) • H1c i 0)).re / 2) /
            (16 * π ^ 2) * log m⁻¹| ≤ C * ∑ i, x i ^ 2 := by
  set N : ℝ := (Fintype.card n : ℝ) with hN
  set ε := latticeLaplaceSymbol (ι := ι)
  have hεc : Continuous ε := continuous_latticeLaplaceSymbol
  -- the atoms
  set A : ρ → ρ → (ι → ℝ) → ℝ := fun i j κ ↦ (Matrix.trace (H2c i j κ)).re with hA
  set B : ρ → ρ → (ι → ℝ) → ℝ := fun i j κ ↦ -(Matrix.trace (H1c i κ * H1c j κ)).re / 2 +
    N * ∑ a, ∑ b, Θ i a b * Θ j a b * (Real.cos (κ a) * Real.cos (κ b)) with hB
  set Cf : ρ → ρ → (ι → ℝ) → ℝ := fun i j κ ↦ -(8 * N / 3) * ∑ a, ∑ b, ∑ d, Θ i a b * Θ j a d *
    (Real.cos (κ a) * Real.sin (κ b) * Real.sin (κ d)) with hCf
  set Cm : ρ → ρ → (ι → ℝ) → ℝ := fun i j u ↦ -(8 * N / 3) * ∑ a, ∑ b, ∑ d, Θ i a b * Θ j a d *
    (u b * u d) with hCm
  have hBc (i j : ρ) : ContDiff ℝ 1 (B i j) := by
    simp only [hB]
    refine ((hH1 i j).neg.div_const 2).add (contDiff_const.mul ?_)
    refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ contDiff_const.mul ?_
    exact ((Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ ↦ ℝ) a)).mul
      (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ ↦ ℝ) b)))
  have hCfc (i j : ρ) : Continuous (Cf i j) := by simp only [hCf]; fun_prop
  have hCmc (i j : ρ) : Continuous (Cm i j) := by simp only [hCm]; fun_prop
  -- the three kinds of atoms
  have hAb (i j : ρ) := exists_abs_integral_brillouinZone_div_pow_le (hH2 i j) (j := 1) le_rfl
    (by omega)
  have hBb (i j : ρ) : ∃ C, ∀ m : ℝ, 0 < m → m ≤ 1 →
      |(∫ κ in brillouinZone ι, B i j κ / (ε κ + m) ^ 2) -
        ((2 - 1).factorial : ℝ)⁻¹ * (∫ u : ι → ℝ, exp (-∑ μ, u μ ^ 2) * B i j 0) * log m⁻¹| ≤
        C := by
    obtain ⟨L, hL₀, hL⟩ := exists_abs_sub_le_of_contDiff (hBc i j)
    exact exists_abs_integral_brillouinZone_div_pow_sub_le (Pm := fun _ ↦ B i j 0) (mP := 0)
      (j := 2) (A := |B i j 0|)
      (hBc i j).continuous continuous_const (fun c _ u ↦ by simp) (abs_nonneg _) hL₀
      (fun u ↦ by simp) (fun κ hκ ↦ by simpa using hL κ hκ) (by norm_num) (by omega)
  have hCb (i j : ρ) : ∃ C, ∀ m : ℝ, 0 < m → m ≤ 1 →
      |(∫ κ in brillouinZone ι, Cf i j κ / (ε κ + m) ^ 3) -
        ((3 - 1).factorial : ℝ)⁻¹ * (∫ u : ι → ℝ, exp (-∑ μ, u μ ^ 2) * Cm i j u) * log m⁻¹| ≤
        C := by
    set W := ∑ a, ∑ b, ∑ d, |Θ i a b * Θ j a d|
    have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    set R := √(Fintype.card ι * π ^ 2)
    have hR : 0 ≤ R := sqrt_nonneg _
    refine exists_abs_integral_brillouinZone_div_pow_sub_le (mP := 2) (j := 3) (A := 8 * N / 3 * W)
      (B := 8 * N / 3 * W * (5 / 6 * R)) (hCfc i j) (hCmc i j) ?_ (by positivity)
      (by positivity) ?_ ?_ (by norm_num) (by omega)
    · intro c _ u
      simp only [hCm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun d _ ↦ by ring
    · intro u
      simp only [hCm]
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * N / 3), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [abs_mul (Θ i a b * Θ j a d)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [sq, abs_mul]
      exact mul_le_mul (abs_le_sqrt_sum_sq u b) (abs_le_sqrt_sum_sq u d) (abs_nonneg _)
        (sqrt_nonneg _)
    · intro κ hκ
      set r := √(∑ μ, κ μ ^ 2)
      have hr : r ≤ R := sqrt_sum_sq_le_of_mem_brillouinZone hκ
      have hr₀ : 0 ≤ r := sqrt_nonneg _
      simp only [hCf, hCm]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * N / 3)]
      rw [show 8 * N / 3 * W * (5 / 6 * R) * r ^ (2 + 1) =
        8 * N / 3 * (W * (5 / 6 * R * r ^ 3)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := abs_cos_mul_sin_mul_sin_sub_le (abs_le_sqrt_sum_sq κ a)
        (abs_le_sqrt_sum_sq κ b) (abs_le_sqrt_sum_sq κ d)
      refine this.trans ?_
      rw [show 5 / 6 * r ^ 4 = 5 / 6 * r * r ^ 3 by ring]
      gcongr
  choose CA hCA using hAb
  choose CB hCB using hBb
  choose CC hCC using hCb
  set K := ∑ i, ∑ j, (|CA i j| + |CB i j| + |CC i j|)
  refine ⟨((2 * π) ^ Fintype.card ι)⁻¹ * K, fun x m hm hm1 ↦ ?_⟩
  have hpos (κ : ι → ℝ) : 0 < ε κ + m := add_pos_of_nonneg_of_pos
    (latticeLaplaceSymbol_nonneg κ) hm
  have hI (P : (ι → ℝ) → ℝ) (hP : Continuous P) (k : ℕ) :
      IntegrableOn (fun κ ↦ P κ / (ε κ + m) ^ k) (brillouinZone ι) :=
    (hP.div (by fun_prop) fun κ ↦ pow_ne_zero _ (hpos κ).ne').continuousOn.integrableOn_compact
      isCompact_brillouinZone
  have hAc (i j : ρ) : Continuous (A i j) := hH2 i j
  -- the integral as a quadratic form in the parameters
  have hdec : ∫ κ in brillouinZone ι, (Matrix.trace ((funCalc (fun a b ↦ ∑ i, x i * Θ i a b)
      latticeLaplaceSymbol (fun κ ↦ ∑ i, (x i : ℂ) • H1c i κ)
      (fun κ ↦ ∑ i, ∑ j, ((x i * x j : ℝ) : ℂ) • H2c i j κ) (Jet3.log m)).c₂ κ)).re =
      ∑ i, ∑ j, x i * x j * ((∫ κ in brillouinZone ι, A i j κ / (ε κ + m) ^ 1) +
        (∫ κ in brillouinZone ι, B i j κ / (ε κ + m) ^ 2) +
        ∫ κ in brillouinZone ι, Cf i j κ / (ε κ + m) ^ 3) := by
    have h : ∀ κ, (Matrix.trace ((funCalc (fun a b ↦ ∑ i, x i * Θ i a b)
        latticeLaplaceSymbol (fun κ ↦ ∑ i, (x i : ℂ) • H1c i κ)
        (fun κ ↦ ∑ i, ∑ j, ((x i * x j : ℝ) : ℂ) • H2c i j κ) (Jet3.log m)).c₂ κ)).re =
        ∑ i, ∑ j, x i * x j * (A i j κ / (ε κ + m) ^ 1 + B i j κ / (ε κ + m) ^ 2 +
          Cf i j κ / (ε κ + m) ^ 3) :=
      fun κ ↦ re_trace_funCalc_log_c₂_param Θ H1c H2c x hm κ
    have hJ (i j : ρ) : IntegrableOn (fun κ ↦ x i * x j * (A i j κ / (ε κ + m) ^ 1 +
        B i j κ / (ε κ + m) ^ 2 + Cf i j κ / (ε κ + m) ^ 3)) (brillouinZone ι) :=
      (((hI _ (hAc i j) 1).add (hI _ (hBc i j).continuous 2)).add
        (hI _ (hCfc i j) 3)).const_mul _
    calc _ = ∫ κ in brillouinZone ι, ∑ i, ∑ j, x i * x j * (A i j κ / (ε κ + m) ^ 1 +
          B i j κ / (ε κ + m) ^ 2 + Cf i j κ / (ε κ + m) ^ 3) :=
          integral_congr_ae (Eventually.of_forall h)
      _ = ∑ i, ∫ κ in brillouinZone ι, ∑ j, x i * x j * (A i j κ / (ε κ + m) ^ 1 +
          B i j κ / (ε κ + m) ^ 2 + Cf i j κ / (ε κ + m) ^ 3) :=
          integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hJ i j
      _ = ∑ i, ∑ j, ∫ κ in brillouinZone ι, x i * x j * (A i j κ / (ε κ + m) ^ 1 +
          B i j κ / (ε κ + m) ^ 2 + Cf i j κ / (ε κ + m) ^ 3) :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hJ i j
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, integral_add, integral_add]
          all_goals first
            | exact hI _ (hAc i j) 1
            | exact hI _ (hBc i j).continuous 2
            | exact hI _ (hCfc i j) 3
            | exact (hI _ (hAc i j) 1).add (hI _ (hBc i j).continuous 2)
  -- the Gaussian moments of the principal parts
  have hπ4 : √π ^ Fintype.card ι = π ^ 2 := by
    rw [hd, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt pi_pos.le]
  have hLB (i j : ρ) : ∫ u : ι → ℝ, exp (-∑ μ, u μ ^ 2) * B i j 0 =
      π ^ 2 * (-(Matrix.trace (H1c i 0 * H1c j 0)).re / 2 +
        N * ∑ a, ∑ b, Θ i a b * Θ j a b) := by
    rw [integral_exp_neg_sum_sq_mul, hπ4]
    simp only [hB, Pi.zero_apply, Real.cos_zero, mul_one]
    ring
  have hLC (i j : ρ) : ∫ u : ι → ℝ, exp (-∑ μ, u μ ^ 2) * Cm i j u =
      -(8 * N / 3) * (π ^ 2 / 2) * ∑ a, ∑ b, Θ i a b * Θ j a b := by
    have hint (a b d : ι) : Integrable fun u : ι → ℝ ↦
        -(8 * N / 3) * (Θ i a b * Θ j a d) * (exp (-∑ μ, u μ ^ 2) * (u b * u d)) :=
      (integrable_exp_neg_sum_sq_mul_mul (ι := ι) b d).const_mul _
    calc _ = ∫ u : ι → ℝ, ∑ a, ∑ b, ∑ d,
          -(8 * N / 3) * (Θ i a b * Θ j a d) * (exp (-∑ μ, u μ ^ 2) * (u b * u d)) := by
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          simp only [hCm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun d _ ↦ by ring
      _ = ∑ a, ∑ b, ∑ d, ∫ u : ι → ℝ,
          -(8 * N / 3) * (Θ i a b * Θ j a d) * (exp (-∑ μ, u μ ^ 2) * (u b * u d)) := by
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_finsetSum _ fun d _ ↦ hint a b d]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun d _ ↦ hint a b d]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [integral_finsetSum _ fun d _ ↦ hint a b d]
      _ = ∑ a, ∑ b, ∑ d, -(8 * N / 3) * (Θ i a b * Θ j a d) *
          (if b = d then π ^ 2 / 2 else 0) := by
          simp only [integral_const_mul, integral_exp_neg_sum_sq_mul_mul, hπ4]
      _ = _ := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  -- the coefficient of the logarithm
  set LB : ρ → ρ → ℝ := fun i j ↦ ((2 - 1).factorial : ℝ)⁻¹ *
    ∫ u : ι → ℝ, exp (-∑ μ, u μ ^ 2) * B i j 0
  set LC : ρ → ρ → ℝ := fun i j ↦ ((3 - 1).factorial : ℝ)⁻¹ *
    ∫ u : ι → ℝ, exp (-∑ μ, u μ ^ 2) * Cm i j u
  obtain ⟨RRo, hRRo⟩ : ∃ RRo : ρ → ρ → ℝ,
    RRo = fun i j ↦ ∑ a, ∑ b, Θ i a b * Θ j a b := ⟨_, rfl⟩
  obtain ⟨TTo, hTTo⟩ : ∃ TTo : ρ → ρ → ℝ,
    TTo = fun i j ↦ (Matrix.trace (H1c i 0 * H1c j 0)).re := ⟨_, rfl⟩
  have hLB' (i j : ρ) : LB i j = π ^ 2 * (-TTo i j / 2 + N * RRo i j) := by
    simp only [LB, hLB, hRRo, hTTo]
    norm_num [Nat.factorial]
  have hLC' (i j : ρ) : LC i j = -(2 * N / 3) * π ^ 2 * RRo i j := by
    simp only [LC, hLC, hRRo]
    norm_num [Nat.factorial]
    ring
  have hcoef : (Fintype.card n / 3 * ∑ a, ∑ b, (∑ i, x i * Θ i a b) ^ 2 -
      (Matrix.trace ((∑ i, (x i : ℂ) • H1c i 0) * ∑ i, (x i : ℂ) • H1c i 0)).re / 2) /
        (16 * π ^ 2) =
      ((2 * π) ^ Fintype.card ι)⁻¹ * ∑ i, ∑ j, x i * x j * (LB i j + LC i j) := by
    have hsq : ∑ a, ∑ b, (∑ i, x i * Θ i a b) ^ 2 = ∑ i, ∑ j, x i * x j * RRo i j := by
      have := sum_sum_param_mul_param Θ x fun _ _ ↦ 1
      simp only [mul_one] at this
      simp only [sq, this, hRRo]
    have htr : (Matrix.trace ((∑ i, (x i : ℂ) • H1c i 0) * ∑ i, (x i : ℂ) • H1c i 0)).re =
        ∑ i, ∑ j, x i * x j * TTo i j := by
      rw [re_trace_sum_smul_mul_sum_smul (fun i ↦ H1c i 0), hTTo]
    rw [hsq, htr, hd]
    simp only [hLB', hLC', ← hN]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hπ : π ≠ 0 := pi_ne_zero
    field_simp
    ring
  -- the estimate
  unfold logDetCoeff
  rw [hdec, hcoef, mul_assoc, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 (pow_pos (by positivity : (0 : ℝ) < 2 * π) _)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (pow_pos (by positivity) _)).le
  have hsplit : (∑ i, ∑ j, x i * x j * ((∫ κ in brillouinZone ι, A i j κ / (ε κ + m) ^ 1) +
      (∫ κ in brillouinZone ι, B i j κ / (ε κ + m) ^ 2) +
      ∫ κ in brillouinZone ι, Cf i j κ / (ε κ + m) ^ 3)) -
      (∑ i, ∑ j, x i * x j * (LB i j + LC i j)) * log m⁻¹ =
      ∑ i, ∑ j, (x i * x j * ((∫ κ in brillouinZone ι, A i j κ / (ε κ + m) ^ 1) +
        (∫ κ in brillouinZone ι, B i j κ / (ε κ + m) ^ 2) +
        ∫ κ in brillouinZone ι, Cf i j κ / (ε κ + m) ^ 3) -
        x i * x j * (LB i j + LC i j) * log m⁻¹) := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hK : K * ∑ k, x k ^ 2 =
      ∑ i, ∑ j, (∑ k, x k ^ 2) * (|CA i j| + |CB i j| + |CC i j|) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsplit, hK]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  have hxx : |x i * x j| ≤ ∑ k, x k ^ 2 := by
    have hi := Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)
    have hj := Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
    rw [abs_mul]
    nlinarith [two_mul_le_add_sq |x i| |x j|, sq_abs (x i), sq_abs (x j), abs_nonneg (x i),
      abs_nonneg (x j)]
  have hE : |(∫ κ in brillouinZone ι, A i j κ / (ε κ + m) ^ 1) +
      (∫ κ in brillouinZone ι, B i j κ / (ε κ + m) ^ 2) +
      (∫ κ in brillouinZone ι, Cf i j κ / (ε κ + m) ^ 3) - (LB i j + LC i j) * log m⁻¹| ≤
      |CA i j| + |CB i j| + |CC i j| := by
    have h₁ := (hCA i j m hm hm1).trans (le_abs_self _)
    have h₂ := (hCB i j m hm hm1).trans (le_abs_self _)
    have h₃ := (hCC i j m hm hm1).trans (le_abs_self _)
    calc _ = |(∫ κ in brillouinZone ι, A i j κ / (ε κ + m) ^ 1) +
          ((∫ κ in brillouinZone ι, B i j κ / (ε κ + m) ^ 2) - LB i j * log m⁻¹) +
          ((∫ κ in brillouinZone ι, Cf i j κ / (ε κ + m) ^ 3) - LC i j * log m⁻¹)| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add h₁ (by simpa [LB, mul_assoc] using h₂))) (by simpa [LC, mul_assoc] using h₃))
  calc |x i * x j * ((∫ κ in brillouinZone ι, A i j κ / (ε κ + m) ^ 1) +
        (∫ κ in brillouinZone ι, B i j κ / (ε κ + m) ^ 2) +
        ∫ κ in brillouinZone ι, Cf i j κ / (ε κ + m) ^ 3) -
        x i * x j * (LB i j + LC i j) * log m⁻¹|
      = |x i * x j| * |(∫ κ in brillouinZone ι, A i j κ / (ε κ + m) ^ 1) +
        (∫ κ in brillouinZone ι, B i j κ / (ε κ + m) ^ 2) +
        (∫ κ in brillouinZone ι, Cf i j κ / (ε κ + m) ^ 3) - (LB i j + LC i j) * log m⁻¹| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ (∑ k, x k ^ 2) * (|CA i j| + |CB i j| + |CC i j|) :=
        mul_le_mul hxx hE (abs_nonneg _) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

end Asymptotics

end MagneticSymbol
