/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.UnitaryTelescoping
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProd
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Products of unitary exponentials to third order

For self-adjoint `x₁, …, x_m` of a C⋆-algebra, `σ = ∑ ‖xᵢ‖`, the Taylor formula of
`t ↦ exp (i t x₁) ⋯ exp (i t x_m)` holds with the sharp remainders of a unitary path: the factors
have norm one, so no factor `e^{σ}` appears (compare `List.norm_prod_exp_sub_taylor_le`, valid in
every Banach algebra with `e^{σ} - 1 - σ - σ² / 2`).

* `Unitary.norm_coe_expUnitary_sub_taylor_le`: `‖exp (i x) - 1 - i x - (i x)² / 2‖ ≤ ‖x‖³ / 6`
  (integrate the second-order bound `Unitary.norm_coe_expUnitary_sub_one_sub_le`);
* `Unitary.norm_coe_list_prod_expUnitary_sub_taylor_le`: **a product of unitary exponentials to
  third order**, `‖∏ exp (i xⱼ) - 1 - i ∑ xⱼ - f''(0) / 2‖ ≤ σ³ / 6`, `f''(0)` the second
  derivative of `t ↦ ∏ exp (i t xⱼ)` at `0` (`List.expProdDeriv₂` of the `i xⱼ`);
* `Unitary.norm_coe_expUnitary_neg_mul_mul_sub_le`: **conjugation by a unitary exponential to
  first order**, `‖e^{-i y} Z e^{i y} - Z + i (y Z - Z y)‖ ≤ 2 ‖y‖² ‖Z‖`.

These are the Taylor bounds behind the basic estimate of T. Bałaban, *Spaces of regular gauge
field configurations on a lattice and gauge fixing conditions*, CMP 99 (1985), 75, (1.47)–(1.54):
the remainder `O₁((1/3!) η³ (∂|A|(p))³)` of (1.47) is the third-order bound for the four links of a
plaquette. Searched: Mathlib at the pin (`NormedSpace.exp` Taylor bounds carry `e^{‖x‖}`;
`Complex.norm_exp_I_mul_ofReal_sub_one_le` is the scalar first-order case).
-/

@[expose] public section

namespace Unitary

variable {A : Type*} [CStarAlgebra A]

open Complex

/-- **A unitary exponential to third order**: `‖exp (i x) - 1 - i x - (i x)² / 2‖ ≤ ‖x‖³ / 6` for
`x` self-adjoint (integrate `‖(exp (i t x) - 1 - i t x) i x‖ ≤ t² ‖x‖³ / 2` over `[0, 1]`). -/
theorem norm_coe_expUnitary_sub_taylor_le (x : selfAdjoint A) :
    ‖(selfAdjoint.expUnitary x : A) - 1 - I • (x : A) -
        (2 : ℝ)⁻¹ • ((I • (x : A)) * (I • (x : A)))‖ ≤ ‖x‖ ^ 3 / 6 := by
  set z : A := I • (x : A) with hz_def
  have hz : ‖z‖ = ‖x‖ := by
    rw [hz_def, norm_smul, Complex.norm_I, one_mul]
    rfl
  have hf (t : ℝ) : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.exp (t • z) - 1 - t • z - (t ^ 2 / 2) • (z * z))
      ((NormedSpace.exp (t • z) - 1 - t • z) * z) t := by
    have h₁ := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) z t).sub_const 1).fun_sub
      ((hasDerivAt_id' t).smul_const z)
    have h₂ : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) • (z * z)) (t • (z * z)) t := by
      convert ((hasDerivAt_pow 2 t).div_const 2).smul_const (z * z) using 1
      congr 1
      push_cast
      ring
    convert h₁.fun_sub h₂ using 1
    rw [one_smul, sub_mul, sub_mul, smul_mul_assoc, one_mul]
  have hb (t : ℝ) (ht : 0 ≤ t) :
      ‖(NormedSpace.exp (t • z) - 1 - t • z) * z‖ ≤ t ^ 2 * ‖x‖ ^ 3 / 2 := by
    have he : NormedSpace.exp (t • z) - 1 - t • z =
        (selfAdjoint.expUnitary (t • x) : A) - 1 - I • ((t • x : selfAdjoint A) : A) := by
      rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, hz_def, smul_comm t I]
    have h₂ := norm_coe_expUnitary_sub_one_sub_le (t • x)
    rw [← he, norm_smul, Real.norm_of_nonneg ht] at h₂
    calc ‖(NormedSpace.exp (t • z) - 1 - t • z) * z‖
        ≤ ‖NormedSpace.exp (t • z) - 1 - t • z‖ * ‖z‖ := norm_mul_le _ _
      _ ≤ (t * ‖x‖) ^ 2 / 2 * ‖x‖ := by
          rw [hz]
          exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
      _ = t ^ 2 * ‖x‖ ^ 3 / 2 := by ring
  have hB (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 3 * ‖x‖ ^ 3 / 6) (t ^ 2 * ‖x‖ ^ 3 / 2) t := by
    convert ((hasDerivAt_pow 3 t).mul_const (‖x‖ ^ 3)).div_const 6 using 1
    push_cast
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ (hf t).hasDerivWithinAt)
    (by simp) hB (fun t ht ↦ hb t ht.1) (Set.right_mem_Icc.2 zero_le_one)
  rw [selfAdjoint.expUnitary_coe]
  have h2 : ((1 : ℝ) ^ 2 / 2) = (2 : ℝ)⁻¹ := by norm_num
  simpa [h2] using key

/-- The sum of the `i xⱼ` is `i` times the sum. -/
theorem sum_map_I_smul_coe (X : List (selfAdjoint A)) :
    (X.map fun x : selfAdjoint A ↦ I • (x : A)).sum = I • ((X.sum : selfAdjoint A) : A) := by
  induction X with
  | nil => simp
  | cons x X ih => simp only [List.map_cons, List.sum_cons, ih, AddMemClass.coe_add, smul_add]

/-- **A product of unitary exponentials to third order**: for self-adjoint `x₁, …, x_m` with
`σ = ∑ ‖xᵢ‖`, `‖exp (i x₁) ⋯ exp (i x_m) - 1 - i ∑ xᵢ - f''(0) / 2‖ ≤ σ³ / 6`, where
`f''(0) = ∑ (i xᵢ)² + 2 ∑_{j<k} (i xⱼ) (i x_k)` (`List.expProdDeriv₂`). -/
theorem norm_coe_list_prod_expUnitary_sub_taylor_le (X : List (selfAdjoint A)) :
    ‖(((X.map selfAdjoint.expUnitary).prod : unitary A) : A) - 1 -
        I • ((X.sum : selfAdjoint A) : A) -
        (2 : ℝ)⁻¹ • List.expProdDeriv₂ (X.map fun x : selfAdjoint A ↦ I • (x : A))‖ ≤
      (X.map (‖·‖)).sum ^ 3 / 6 := by
  induction X with
  | nil => simp [List.expProdDeriv₂]
  | cons x X ih =>
    obtain ⟨ih₂, ih₁⟩ := norm_coe_list_prod_expUnitary_sub_one_sub_le X
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Submonoid.coe_mul,
      AddMemClass.coe_add, List.expProdDeriv₂, sum_map_I_smul_coe]
    set E : A := (selfAdjoint.expUnitary x : A)
    set F : A := (((X.map selfAdjoint.expUnitary).prod : unitary A) : A)
    set z : A := I • (x : A)
    set y : A := I • ((X.sum : selfAdjoint A) : A)
    set D : A := List.expProdDeriv₂ (X.map fun x : selfAdjoint A ↦ I • (x : A))
    set s := ‖x‖
    set σ := (X.map (‖·‖)).sum
    have hσ : 0 ≤ σ := List.sum_nonneg fun _ h ↦ by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 h
      exact norm_nonneg _
    have hs : 0 ≤ s := norm_nonneg _
    have hz : ‖z‖ = s := by
      rw [norm_smul, Complex.norm_I, one_mul]
      rfl
    have h₃ := norm_coe_expUnitary_sub_taylor_le x
    have hq : ‖(2 : ℝ)⁻¹ • (z * z)‖ ≤ s ^ 2 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have := norm_mul_le z z
      rw [hz] at this
      nlinarith
    have e₂ : (2 : ℝ)⁻¹ • (z * z + (z * y + z * y) + D) =
        (2 : ℝ)⁻¹ • (z * z) + z * y + (2 : ℝ)⁻¹ • D := by
      rw [smul_add, smul_add, ← two_smul ℝ (z * y), smul_smul]
      norm_num
    have e : E * F - 1 - (z + y) - (2 : ℝ)⁻¹ • (z * z + (z * y + z * y) + D) =
        (E - 1 - z - (2 : ℝ)⁻¹ • (z * z)) * F + (F - 1 - y - (2 : ℝ)⁻¹ • D) +
          z * (F - 1 - y) + (2 : ℝ)⁻¹ • (z * z) * (F - 1) := by
      rw [e₂]
      noncomm_ring
    rw [smul_add, e]
    have t₁ : ‖(E - 1 - z - (2 : ℝ)⁻¹ • (z * z)) * F‖ ≤ s ^ 3 / 6 := by
      rw [CStarRing.norm_mul_coe_unitary]
      exact h₃
    have t₃ : ‖z * (F - 1 - y)‖ ≤ s * (σ ^ 2 / 2) :=
      (norm_mul_le _ _).trans (by rw [hz]; exact mul_le_mul_of_nonneg_left ih₂ hs)
    have t₄ : ‖(2 : ℝ)⁻¹ • (z * z) * (F - 1)‖ ≤ s ^ 2 / 2 * σ :=
      (norm_mul_le _ _).trans (mul_le_mul hq ih₁ (norm_nonneg _) (by positivity))
    have hsum : s ^ 3 / 6 + σ ^ 3 / 6 + s * (σ ^ 2 / 2) + s ^ 2 / 2 * σ = (s + σ) ^ 3 / 6 := by
      ring
    calc _ ≤ ‖(E - 1 - z - (2 : ℝ)⁻¹ • (z * z)) * F‖ + ‖F - 1 - y - (2 : ℝ)⁻¹ • D‖ +
          ‖z * (F - 1 - y)‖ + ‖(2 : ℝ)⁻¹ • (z * z) * (F - 1)‖ := norm_add₄_le
      _ ≤ s ^ 3 / 6 + σ ^ 3 / 6 + s * (σ ^ 2 / 2) + s ^ 2 / 2 * σ := by gcongr
      _ = (s + σ) ^ 3 / 6 := hsum

/-- **Conjugation by a unitary exponential to first order**: for `y` self-adjoint and any `Z`,
`‖e^{-i y} Z e^{i y} - Z + i (y Z - Z y)‖ ≤ 2 ‖y‖² ‖Z‖` (each exponential to second order,
`Unitary.norm_coe_expUnitary_sub_one_sub_le`, and the product of their first-order parts). -/
theorem norm_coe_expUnitary_neg_mul_mul_sub_le (y : selfAdjoint A) (Z : A) :
    ‖(selfAdjoint.expUnitary (-y) : A) * Z * (selfAdjoint.expUnitary y : A) - Z +
        I • ((y : A) * Z - Z * y)‖ ≤ 2 * ‖y‖ ^ 2 * ‖Z‖ := by
  set p : A := (selfAdjoint.expUnitary (-y) : A) - 1
  set q : A := (selfAdjoint.expUnitary y : A) - 1
  have e : (selfAdjoint.expUnitary (-y) : A) * Z * (selfAdjoint.expUnitary y : A) - Z +
      I • ((y : A) * Z - Z * y) =
        (p - I • ((-y : selfAdjoint A) : A)) * Z + Z * (q - I • (y : A)) + p * Z * q := by
    simp only [p, q, NegMemClass.coe_neg, smul_neg, smul_sub]
    noncomm_ring
  have hp := norm_coe_expUnitary_sub_one_sub_le (-y)
  have hq := norm_coe_expUnitary_sub_one_sub_le y
  have hp₁ : ‖p‖ ≤ ‖y‖ := (norm_expUnitary_sub_one_le (-y)).trans_eq (norm_neg y)
  have hq₁ : ‖q‖ ≤ ‖y‖ := norm_expUnitary_sub_one_le y
  rw [norm_neg] at hp
  rw [e]
  have hZ := norm_nonneg Z
  have hy := norm_nonneg y
  have t₁ : ‖(p - I • ((-y : selfAdjoint A) : A)) * Z‖ ≤ ‖y‖ ^ 2 / 2 * ‖Z‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hp hZ)
  have t₂ : ‖Z * (q - I • (y : A))‖ ≤ ‖Z‖ * (‖y‖ ^ 2 / 2) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hq hZ)
  have t₃ : ‖p * Z * q‖ ≤ ‖y‖ * ‖Z‖ * ‖y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hp₁ hZ)) hq₁ (norm_nonneg _) (by positivity))
  calc _ ≤ ‖(p - I • ((-y : selfAdjoint A) : A)) * Z‖ + ‖Z * (q - I • (y : A))‖ +
        ‖p * Z * q‖ := norm_add₃_le
    _ ≤ ‖y‖ ^ 2 / 2 * ‖Z‖ + ‖Z‖ * (‖y‖ ^ 2 / 2) + ‖y‖ * ‖Z‖ * ‖y‖ := by gcongr
    _ = 2 * ‖y‖ ^ 2 * ‖Z‖ := by ring

end Unitary
