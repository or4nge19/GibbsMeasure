/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.InvSqrtResolvent

/-!
# The inverse square root of a positive matrix by its resolvent

For a real symmetric matrix `A` with eigenvalues in `(0, γ)`, entrywise

`A^{-1/2} = π⁻¹ (∫₀^γ x^{-1/2} (x + A)⁻¹ dx + ∑ₙ (-1)ⁿ (n + 1/2)⁻¹ γ^{-n-1/2} Aⁿ)`

(`Matrix.cfc_inv_sqrt_apply_eq_integral_add_tsum`), Bałaban's formula CMP116 (2.7) for
`(C^{(k)})^{1/2} = (C^* Δ_k C)^{-1/2}`; `A^{-1/2}` is Mathlib's continuous functional calculus
`cfc (fun t ↦ (√t)⁻¹) A`. The full resolvent integral `A^{-1/2} = π⁻¹ ∫₀^∞ x^{-1/2} (x + A)⁻¹ dx`
is `Matrix.cfc_inv_sqrt_apply_eq_integral_Ioi`.

The formula transports kernel bounds. If the resolvents `(x + A)⁻¹`, `0 ≤ x ≤ γ`, have weighted
row norm at most `R` (as a random-walk expansion of each resolvent provides, uniformly in `x`) and
`‖A‖_w ≤ a < γ` for a weight with `w i i ≤ 1`, then

`‖A^{-1/2}‖_w ≤ π⁻¹ (2 √γ R + 2 γ^{-1/2} (1 - a/γ)⁻¹)`

(`Matrix.weightedRowNorm_cfc_inv_sqrt_le`): the integral costs `∫₀^γ x^{-1/2} dx = 2 √γ` and the
series is dominated by `γ^{-1/2} ∑ₙ (n + 1/2)⁻¹ (a/γ)ⁿ`. With a parametrix of each resolvent,
`(x + A) S x = 1 - T x` uniformly in `x ∈ [0, γ]`, the uniform weighted-kernel inverse supplies
`R = C / (1 - q)` (`Matrix.weightedRowNorm_cfc_inv_sqrt_le_of_mul_eq_one_sub`). With exponential
weights this is the exponential decay of `(C^{(k)})^{1/2}` from that of the resolvents.

Searched (pin `d13f23b7`): `Matrix.IsHermitian.spectral_theorem`, `Matrix.IsHermitian.cfc`,
`Matrix.IsHermitian.cfc_eq` (`Mathlib/Analysis/Matrix/{Spectrum,HermitianFunctionalCalculus}`);
no integral representation of `cfc` on matrices, no kernel bound for a square root.
-/

@[expose] public section

open Real Set
open scoped NNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

section Conj

variable {U : Matrix n n ℝ}

theorem mul_diagonal_mul_star_apply (U : Matrix n n ℝ) (d : n → ℝ) (i j : n) :
    (U * diagonal d * star U) i j = ∑ k, U i k * d k * U j k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, star_apply, star_trivial]

theorem mul_diagonal_mul_star_mul_mul_diagonal_mul_star (hU : star U * U = 1) (a b : n → ℝ) :
    U * diagonal a * star U * (U * diagonal b * star U) = U * diagonal (a * b) * star U := by
  calc _ = U * (diagonal a * (star U * U) * diagonal b) * star U := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, diagonal_mul_diagonal]; rfl

theorem mul_diagonal_mul_star_pow (hU : star U * U = 1) (hU' : U * star U = 1) (d : n → ℝ)
    (m : ℕ) : (U * diagonal d * star U) ^ m = U * diagonal (d ^ m) * star U := by
  induction m with
  | zero => rw [pow_zero, pow_zero, show (diagonal 1 : Matrix n n ℝ) = 1 from diagonal_one,
      Matrix.mul_one, hU']
  | succ m ih => rw [pow_succ, ih, mul_diagonal_mul_star_mul_mul_diagonal_mul_star hU, pow_succ]

theorem smul_one_add_mul_diagonal_mul_star (hU' : U * star U = 1) (d : n → ℝ) (x : ℝ) :
    x • 1 + U * diagonal d * star U = U * diagonal (fun k ↦ x + d k) * star U := by
  rw [← diagonal_add (fun _ ↦ x) d, Matrix.mul_add,
    Matrix.add_mul, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU']

theorem inv_mul_diagonal_mul_star (hU : star U * U = 1) (hU' : U * star U = 1) {d : n → ℝ}
    (hd : ∀ k, d k ≠ 0) : (U * diagonal d * star U)⁻¹ = U * diagonal d⁻¹ * star U := by
  refine inv_eq_right_inv ?_
  rw [mul_diagonal_mul_star_mul_mul_diagonal_mul_star hU,
    show d * d⁻¹ = 1 from funext fun k ↦ mul_inv_cancel₀ (hd k),
    show (diagonal 1 : Matrix n n ℝ) = 1 from diagonal_one, Matrix.mul_one, hU']

end Conj

/-- The spectral decomposition of a real symmetric matrix in the form used below:
`A = U (diagonal λ) Uᵀ` with `U` orthogonal, and `cfc f A = U (diagonal (f ∘ λ)) Uᵀ`. -/
theorem IsHermitian.exists_eq_mul_diagonal_mul_star (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℝ, star U * U = 1 ∧ U * star U = 1 ∧
      A = U * diagonal hA.eigenvalues * star U ∧
      ∀ f : ℝ → ℝ, cfc f A = U * diagonal (f ∘ hA.eigenvalues) * star U := by
  refine ⟨hA.eigenvectorUnitary, Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _, ?_,
    fun f ↦ ?_⟩
  · have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa using h
  · rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl

section InvSqrt

variable (hA : A.IsHermitian) (hpos : ∀ k, 0 < hA.eigenvalues k)
include hpos

/-- The resolvent entries in the eigenbasis: `(x + A)⁻¹ i j = ∑ₖ U i k (x + λₖ)⁻¹ U j k`. -/
theorem IsHermitian.inv_smul_one_add_apply {U : Matrix n n ℝ} (hU : star U * U = 1)
    (hU' : U * star U = 1) (hAeq : A = U * diagonal hA.eigenvalues * star U) {x : ℝ}
    (hx : 0 ≤ x) (i j : n) :
    (x • 1 + A)⁻¹ i j = ∑ k, U i k * (x + hA.eigenvalues k)⁻¹ * U j k := by
  set ev := hA.eigenvalues
  clear_value ev
  rw [hAeq, smul_one_add_mul_diagonal_mul_star hU', inv_mul_diagonal_mul_star hU hU'
    fun k ↦ (add_pos_of_nonneg_of_pos hx (hpos k)).ne', mul_diagonal_mul_star_apply]
  rfl

omit hpos in
theorem IsHermitian.pow_apply {U : Matrix n n ℝ} (hU : star U * U = 1) (hU' : U * star U = 1)
    (hAeq : A = U * diagonal hA.eigenvalues * star U) (m : ℕ) (i j : n) :
    (A ^ m) i j = ∑ k, U i k * hA.eigenvalues k ^ m * U j k := by
  set ev := hA.eigenvalues
  clear_value ev
  rw [hAeq, mul_diagonal_mul_star_pow hU hU', mul_diagonal_mul_star_apply]
  rfl

/-- **Bałaban's split resolvent formula for the square root of a covariance** (CMP116 (2.7)).
For a real symmetric `A` with eigenvalues in `(0, γ)`, entrywise
`A^{-1/2} = π⁻¹ (∫₀^γ x^{-1/2} (x + A)⁻¹ dx + ∑ₙ (-1)ⁿ (n + 1/2)⁻¹ γ^{-n-1/2} Aⁿ)`. -/
theorem cfc_inv_sqrt_apply_eq_integral_add_tsum {γ : ℝ} (hγ : ∀ k, hA.eigenvalues k < γ)
    (i j : n) :
    cfc (fun t : ℝ ↦ (√t)⁻¹) A i j = π⁻¹ * ((∫ x in (0)..γ, (√x)⁻¹ * (x • 1 + A)⁻¹ i j) +
      ∑' m : ℕ, (-1) ^ m / (m + 1 / 2) * ((√γ)⁻¹ * (γ ^ m)⁻¹) * (A ^ m) i j) := by
  obtain ⟨U, hU, hU', hAeq, hcfc⟩ := hA.exists_eq_mul_diagonal_mul_star
  have hγ0 : 0 < γ := (hpos i).trans (hγ i)
  have hint : ∫ x in (0)..γ, (√x)⁻¹ * (x • 1 + A)⁻¹ i j =
      ∑ k, U i k * U j k * ∫ x in (0)..γ, (√x)⁻¹ * (x + hA.eigenvalues k)⁻¹ := by
    have heq : EqOn (fun x ↦ (√x)⁻¹ * (x • 1 + A)⁻¹ i j)
        (fun x ↦ ∑ k, U i k * U j k * ((√x)⁻¹ * (x + hA.eigenvalues k)⁻¹)) (uIcc 0 γ) :=
      fun x hx ↦ by
        rw [uIcc_of_le hγ0.le] at hx
        dsimp only
        rw [hA.inv_smul_one_add_apply hpos hU hU' hAeq hx.1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_inv_sqrt_mul_inv_add (hpos k) hγ0.le).const_mul _]
    simp_rw [intervalIntegral.integral_const_mul]
  have hser : ∑' m : ℕ, (-1) ^ m / (m + 1 / 2) * ((√γ)⁻¹ * (γ ^ m)⁻¹) * (A ^ m) i j =
      ∑ k, U i k * U j k * ∑' m : ℕ, (-1) ^ m / (m + 1 / 2) * ((√γ)⁻¹ * (γ ^ m)⁻¹) *
        hA.eigenvalues k ^ m := by
    have h : ∀ m : ℕ, (-1) ^ m / (m + 1 / 2) * ((√γ)⁻¹ * (γ ^ m)⁻¹) * (A ^ m) i j =
        ∑ k, U i k * U j k * ((-1) ^ m / (m + 1 / 2) * ((√γ)⁻¹ * (γ ^ m)⁻¹) *
          hA.eigenvalues k ^ m) := fun m ↦ by
      rw [hA.pow_apply hU hU' hAeq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [h]
    rw [Summable.tsum_finsetSum fun k _ ↦
      ((hasSum_inv_sqrt_tail (hpos k) (hγ k)).summable.mul_left _)]
    simp_rw [tsum_mul_left]
  rw [hint, hser, hcfc, mul_diagonal_mul_star_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Function.comp_apply, inv_sqrt_eq_integral_add_tsum (hpos k) (hγ k)]
  ring

/-- **The resolvent integral of the square root of a covariance**: for a real symmetric `A` with
positive eigenvalues, entrywise `A^{-1/2} = π⁻¹ ∫₀^∞ x^{-1/2} (x + A)⁻¹ dx`. -/
theorem cfc_inv_sqrt_apply_eq_integral_Ioi (i j : n) :
    cfc (fun t : ℝ ↦ (√t)⁻¹) A i j = π⁻¹ * ∫ x in Ioi 0, (√x)⁻¹ * (x • 1 + A)⁻¹ i j := by
  obtain ⟨U, hU, hU', hAeq, hcfc⟩ := hA.exists_eq_mul_diagonal_mul_star
  have heq : EqOn (fun x ↦ (√x)⁻¹ * (x • 1 + A)⁻¹ i j)
      (fun x ↦ ∑ k, U i k * U j k * ((√x)⁻¹ * (x + hA.eigenvalues k)⁻¹)) (Ioi 0) :=
    fun x hx ↦ by
      dsimp only
      rw [hA.inv_smul_one_add_apply hpos hU hU' hAeq (le_of_lt hx), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_finsetSum
    _ fun k _ ↦ (integrableOn_Ioi_inv_sqrt_mul_inv_add (hpos k)).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_sqrt_mul_inv_add (hpos _)]
  rw [hcfc, mul_diagonal_mul_star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Function.comp_apply]
  field_simp [pi_ne_zero]

theorem intervalIntegrable_inv_sqrt_mul_inv_smul_one_add_apply {γ : ℝ} (hγ : 0 ≤ γ) (i j : n) :
    IntervalIntegrable (fun x ↦ (√x)⁻¹ * (x • 1 + A)⁻¹ i j) MeasureTheory.volume 0 γ := by
  obtain ⟨U, hU, hU', hAeq, -⟩ := hA.exists_eq_mul_diagonal_mul_star
  refine (IntervalIntegrable.sum (s := Finset.univ) fun k _ ↦
    (intervalIntegrable_inv_sqrt_mul_inv_add (hpos k) hγ).const_mul (U i k * U j k)).congr
    fun x hx ↦ ?_
  rw [uIoc_of_le hγ] at hx
  simp only [Finset.sum_apply]
  rw [hA.inv_smul_one_add_apply hpos hU hU' hAeq hx.1.le, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Kernel bounds for the square root of a covariance** (CMP116 §2, after (2.7)). Let `A` be
real symmetric with eigenvalues in `(0, γ)`, and let `w` be a submultiplicative weight with
`w i i ≤ 1`. If every resolvent `(x + A)⁻¹`, `0 ≤ x ≤ γ`, has weighted row norm at most `R` and
`‖A‖_w ≤ a < γ`, then `‖A^{-1/2}‖_w ≤ π⁻¹ (2 √γ R + 2 γ^{-1/2} (1 - a/γ)⁻¹)`. -/
theorem weightedRowNorm_cfc_inv_sqrt_le {γ : ℝ} (hγ : ∀ k, hA.eigenvalues k < γ)
    {w : n → n → ℝ≥0} (hw1 : ∀ i, w i i ≤ 1) (hw : ∀ i j k, w i k ≤ w i j * w j k)
    {R a : ℝ≥0} (hR : ∀ x ∈ Icc (0 : ℝ) γ, weightedRowNorm w (x • 1 + A)⁻¹ ≤ R)
    (ha : weightedRowNorm w A ≤ a) (haγ : (a : ℝ) < γ) :
    (weightedRowNorm w (cfc (fun t : ℝ ↦ (√t)⁻¹) A) : ℝ) ≤
      π⁻¹ * (2 * √γ * R + 2 * (√γ)⁻¹ * (1 - a / γ)⁻¹) := by
  obtain ⟨U, hU, hU', hAeq, -⟩ := hA.exists_eq_mul_diagonal_mul_star
  have hγ0 : 0 < γ := lt_of_le_of_lt a.coe_nonneg haγ
  have haγ' : (a : ℝ) / γ < 1 := (div_lt_one hγ0).2 haγ
  have hsγ : 0 < √γ := sqrt_pos.2 hγ0
  have hB : 0 ≤ π⁻¹ * (2 * √γ * R + 2 * (√γ)⁻¹ * (1 - a / γ)⁻¹) := by
    have : 0 < 1 - (a : ℝ) / γ := by linarith
    positivity
  have hpow : ∀ m, weightedRowNorm w (A ^ m) ≤ a ^ m := fun m ↦ by
    simpa using (weightedRowNorm_mul_pow_le hw 1 A m).trans
      (mul_le_mul' (weightedRowNorm_one_le hw1) (pow_le_pow_left₀ zero_le ha m))
  refine (NNReal.coe_le_coe.2 (weightedRowNorm_le_iff.2 fun i ↦ ?_)).trans
    (Real.coe_toNNReal _ hB).le
  rw [Real.le_toNNReal_iff_coe_le hB]
  push_cast
  simp_rw [cfc_inv_sqrt_apply_eq_integral_add_tsum hA hpos hγ]
  -- the resolvent integral
  have hI : ∑ j, (w i j : ℝ) * ‖∫ x in (0)..γ, (√x)⁻¹ * (x • 1 + A)⁻¹ i j‖ ≤ 2 * √γ * R := by
    have hint := fun j ↦ intervalIntegrable_inv_sqrt_mul_inv_smul_one_add_apply hA hpos hγ0.le i j
    calc ∑ j, (w i j : ℝ) * ‖∫ x in (0)..γ, (√x)⁻¹ * (x • 1 + A)⁻¹ i j‖
        ≤ ∑ j, (w i j : ℝ) * ∫ x in (0)..γ, ‖(√x)⁻¹ * (x • 1 + A)⁻¹ i j‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm hγ0.le) (NNReal.coe_nonneg _)
      _ = ∫ x in (0)..γ, ∑ j, (w i j : ℝ) * ‖(√x)⁻¹ * (x • 1 + A)⁻¹ i j‖ := by
          rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint j).norm.const_mul _]
          simp_rw [intervalIntegral.integral_const_mul]
      _ ≤ ∫ x in (0)..γ, (√x)⁻¹ * R := by
          have hsumint : IntervalIntegrable
              (fun x ↦ ∑ j, (w i j : ℝ) * ‖(√x)⁻¹ * (x • 1 + A)⁻¹ i j‖)
              MeasureTheory.volume 0 γ := by
            have := IntervalIntegrable.sum (s := Finset.univ) fun j _ ↦
              (hint j).norm.const_mul (w i j : ℝ)
            rwa [Finset.sum_fn] at this
          refine intervalIntegral.integral_mono_on hγ0.le hsumint
            ((intervalIntegrable_inv_sqrt hγ0.le).mul_const _) fun x hx ↦ ?_
          have hrow := (sum_le_weightedRowNorm (w := w) (A := (x • 1 + A)⁻¹) i).trans (hR x hx)
          have hrow' := NNReal.coe_le_coe.2 hrow
          push_cast at hrow'
          calc ∑ j, (w i j : ℝ) * ‖(√x)⁻¹ * (x • 1 + A)⁻¹ i j‖
              = (√x)⁻¹ * ∑ j, (w i j : ℝ) * ‖(x • 1 + A)⁻¹ i j‖ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [norm_mul, norm_inv, norm_of_nonneg (sqrt_nonneg x)]
                ring
            _ ≤ (√x)⁻¹ * R := mul_le_mul_of_nonneg_left hrow' (inv_nonneg.2 (sqrt_nonneg x))
      _ = 2 * √γ * R := by rw [intervalIntegral.integral_mul_const, integral_inv_sqrt hγ0.le]
  -- the power series
  set c : ℕ → ℝ := fun m ↦ (-1) ^ m / (m + 1 / 2) * ((√γ)⁻¹ * (γ ^ m)⁻¹) with hc
  have hcabs : ∀ m, ‖c m‖ ≤ 2 * (√γ)⁻¹ * (γ ^ m)⁻¹ := fun m ↦ by
    have hm : (0 : ℝ) < m + 1 / 2 := by positivity
    rw [hc, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      norm_of_nonneg hm.le, norm_of_nonneg (by positivity), one_div, mul_assoc]
    gcongr
    rw [inv_le_comm₀ hm two_pos]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hsum : ∀ j, Summable fun m ↦ ‖c m * (A ^ m) i j‖ := fun j ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_sum (s := Finset.univ) fun k _ ↦
        ((summable_geometric_of_lt_one (div_nonneg (hpos k).le hγ0.le)
          ((div_lt_one hγ0).2 (hγ k))).mul_left (|U i k * U j k| * (2 * (√γ)⁻¹))))
    rw [hA.pow_apply hU hU' hAeq, norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc ‖c m‖ * ‖U i k * hA.eigenvalues k ^ m * U j k‖
        ≤ 2 * (√γ)⁻¹ * (γ ^ m)⁻¹ * (|U i k * U j k| * hA.eigenvalues k ^ m) := by
          refine mul_le_mul (hcabs m) (le_of_eq ?_) (norm_nonneg _) (by positivity)
          rw [norm_mul, norm_mul, norm_pow, norm_of_nonneg (hpos k).le, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_mul]
          ring
      _ = |U i k * U j k| * (2 * (√γ)⁻¹) * (hA.eigenvalues k / γ) ^ m := by
          rw [div_pow]
          field_simp
  have hS : ∑ j, (w i j : ℝ) * ‖∑' m, c m * (A ^ m) i j‖ ≤ 2 * (√γ)⁻¹ * (1 - a / γ)⁻¹ := by
    have hgeom := summable_geometric_of_lt_one (div_nonneg a.coe_nonneg hγ0.le) haγ'
    calc ∑ j, (w i j : ℝ) * ‖∑' m, c m * (A ^ m) i j‖
        ≤ ∑ j, (w i j : ℝ) * ∑' m, ‖c m * (A ^ m) i j‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsum j))
            (NNReal.coe_nonneg _)
      _ = ∑' m, ∑ j, (w i j : ℝ) * ‖c m * (A ^ m) i j‖ := by
          rw [Summable.tsum_finsetSum fun j _ ↦ (hsum j).mul_left _]
          simp_rw [tsum_mul_left]
      _ ≤ ∑' m, 2 * (√γ)⁻¹ * ((a : ℝ) / γ) ^ m := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_)
            (summable_sum fun j _ ↦ (hsum j).mul_left _) (hgeom.mul_left _)
          have hrow := (sum_le_weightedRowNorm (w := w) (A := A ^ m) i).trans (hpow m)
          have hrow' := NNReal.coe_le_coe.2 hrow
          push_cast at hrow'
          calc ∑ j, (w i j : ℝ) * ‖c m * (A ^ m) i j‖
              = ‖c m‖ * ∑ j, (w i j : ℝ) * ‖(A ^ m) i j‖ := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul]; ring
            _ ≤ 2 * (√γ)⁻¹ * (γ ^ m)⁻¹ * (a : ℝ) ^ m :=
                mul_le_mul (hcabs m) hrow' (by positivity) (by positivity)
            _ = 2 * (√γ)⁻¹ * ((a : ℝ) / γ) ^ m := by rw [div_pow]; field_simp
      _ = 2 * (√γ)⁻¹ * (1 - a / γ)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one
          (div_nonneg a.coe_nonneg hγ0.le) haγ']
  calc ∑ j, (w i j : ℝ) * ‖π⁻¹ * ((∫ x in (0)..γ, (√x)⁻¹ * (x • 1 + A)⁻¹ i j) +
        ∑' m, c m * (A ^ m) i j)‖
      ≤ ∑ j, (w i j : ℝ) * (π⁻¹ * (‖∫ x in (0)..γ, (√x)⁻¹ * (x • 1 + A)⁻¹ i j‖ +
          ‖∑' m, c m * (A ^ m) i j‖)) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
        rw [norm_mul, norm_inv, norm_of_nonneg pi_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.2 pi_pos.le)
    _ = π⁻¹ * (∑ j, (w i j : ℝ) * ‖∫ x in (0)..γ, (√x)⁻¹ * (x • 1 + A)⁻¹ i j‖ +
          ∑ j, (w i j : ℝ) * ‖∑' m, c m * (A ^ m) i j‖) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ π⁻¹ * (2 * √γ * R + 2 * (√γ)⁻¹ * (1 - a / γ)⁻¹) := by gcongr

/-- **Kernel bounds for the square root from parametrices of the resolvents.** If for every
`0 ≤ x ≤ γ` the resolvent `x + A` has an approximate inverse, `(x + A) S x = 1 - T x`, with
`‖S x‖_w ≤ C` and `‖T x‖_w ≤ q < 1` (as a random-walk expansion of the resolvent provides,
uniformly in `x`), then `‖A^{-1/2}‖_w ≤ π⁻¹ (2 √γ C / (1 - q) + 2 γ^{-1/2} (1 - a/γ)⁻¹)`. -/
theorem weightedRowNorm_cfc_inv_sqrt_le_of_mul_eq_one_sub {γ : ℝ}
    (hγ : ∀ k, hA.eigenvalues k < γ) {w : n → n → ℝ≥0} (hw0 : ∀ i j, w i j ≠ 0)
    (hw1 : ∀ i, w i i ≤ 1) (hw : ∀ i j k, w i k ≤ w i j * w j k) {S T : ℝ → Matrix n n ℝ}
    (hST : ∀ x ∈ Icc (0 : ℝ) γ, (x • 1 + A) * S x = 1 - T x) {C q a : ℝ≥0}
    (hS : ∀ x ∈ Icc (0 : ℝ) γ, weightedRowNorm w (S x) ≤ C)
    (hT : ∀ x ∈ Icc (0 : ℝ) γ, weightedRowNorm w (T x) ≤ q) (hq : q < 1)
    (ha : weightedRowNorm w A ≤ a) (haγ : (a : ℝ) < γ) :
    (weightedRowNorm w (cfc (fun t : ℝ ↦ (√t)⁻¹) A) : ℝ) ≤
      π⁻¹ * (2 * √γ * ((C / (1 - q) : ℝ≥0) : ℝ) + 2 * (√γ)⁻¹ * (1 - a / γ)⁻¹) :=
  weightedRowNorm_cfc_inv_sqrt_le hA hpos hγ hw1 hw (fun x hx ↦ by
    rw [nonsing_inv_eq_ringInverse]
    exact (isUnit_and_weightedRowNorm_ringInverse_le hw0 hw (hST x hx) (hS x hx) (hT x hx)
      hq).2.2) ha haγ

end InvSqrt

end Matrix
