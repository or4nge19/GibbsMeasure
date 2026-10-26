/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Fourier analysis on the discrete torus `(ℤ/M)^ι`

The characters of the discrete torus `(ℤ/M)^ι` are indexed by the momenta `p : ι → ZMod M`:
`ZMod.torusChar M p x = ∏_μ e^{2πi p_μ x_μ / M}`, the product of the characters `AddChar.zmod M`
of the coordinates.

## Main results

* `ZMod.torusChar_add_right`, `ZMod.torusChar_add_left`, `ZMod.torusChar_comm`: the characters are
  multiplicative in the site and in the momentum, and symmetric in the two;
  `ZMod.norm_torusChar`, `ZMod.star_torusChar`: they have modulus `1`, and conjugation is
  `p ↦ -p`.
* `ZMod.sum_torusChar`: `∑_x e_p(x) = M ^ d` if `p = 0` and `0` otherwise; hence orthogonality
  `ZMod.sum_star_torusChar_mul_torusChar`.
* `ZMod.sum_norm_sq_sum_mul_torusChar` (Parseval for trigonometric sums):
  `∑_x |∑_{j ∈ J} c_j e_{P j}(x)|² = M ^ d ∑_{j ∈ J} |c_j|²` for distinct momenta `P j`; and
  `ZMod.sum_norm_sq_fourierCoeff` (Parseval for the coefficients):
  `∑_p |∑_x \bar e_p(x) f(x)|² = M ^ d ∑_x |f(x)|²`.
* `ZMod.sum_fourierCoeff_mul_torusChar` (Fourier inversion):
  `∑_p (∑_y \bar e_p(y) f(y)) e_p(x) = M ^ d f(x)`.
* `ZMod.torusChar_add_single`: a unit step along `μ` multiplies `e_p` by `e^{2πi p_μ / M}`
  (`t` steps: `ZMod.torusChar_add_nsmul_single`; on the coefficients of a translate:
  `ZMod.sum_star_torusChar_mul_add_single`; the sums over `t < n` steps are geometric sums,
  `ZMod.sum_fin_zmod_eq_sum_range_pow`; by any `y`: `ZMod.sum_star_torusChar_mul_add`), and
  `ZMod.norm_zmod_intCast_one_sub_one_le`: `|e^{2πi k / M} - 1| ≤ 2π |k| / M` for every integer
  `k`; `ZMod.norm_zmod_one_sub_one_le` for the representative `|k| ≤ M / 2`
  (`ZMod.valMinAbs`). Hence the lattice differences are diagonal in the characters, the
  Laplacian with eigenvalues `∑_μ |e^{2πi p_μ / M} - 1|²`.
-/

@[expose] public section

open Finset Complex

namespace ZMod

variable {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M]

variable (M) in
/-- The character `x ↦ ∏_μ e^{2πi p_μ x_μ / M}` of the discrete torus `(ℤ/M)^ι` with momentum
`p`. -/
noncomputable def torusChar (p x : ι → ZMod M) : ℂ :=
  ∏ μ, ((AddChar.zmod M (p μ) (x μ) : Circle) : ℂ)

/-- The exponential formula for a torus character with integer frequency representatives. -/
theorem torusChar_intCast (k : ι → ℤ) (x : ι → ZMod M) :
    torusChar M (fun μ ↦ (k μ : ZMod M)) x =
      exp ((∑ μ, 2 * Real.pi * (k μ : ℂ) * ((x μ).val : ℂ)) / M * I) := by
  have h (μ : ι) : ((AddChar.zmod M (k μ) (x μ) : Circle) : ℂ) =
      exp (2 * Real.pi * (k μ : ℂ) * ((x μ).val : ℂ) / M * I) := by
    rw [show x μ = (((x μ).val : ℤ) : ZMod M) from by simp,
      AddChar.zmod_intCast, Circle.coe_exp]
    congr 1
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
    ring
  simp only [torusChar, h, ← exp_sum, Finset.sum_mul, Finset.sum_div]

theorem torusChar_add_right (p x y : ι → ZMod M) :
    torusChar M p (x + y) = torusChar M p x * torusChar M p y := by
  simp only [torusChar, ← prod_mul_distrib, Pi.add_apply, AddChar.map_add_eq_mul,
    Circle.coe_mul]

theorem torusChar_add_left (p p' x : ι → ZMod M) :
    torusChar M (p + p') x = torusChar M p x * torusChar M p' x := by
  simp only [torusChar, ← prod_mul_distrib, Pi.add_apply, AddChar.zmod_add, AddChar.mul_apply,
    Circle.coe_mul]

theorem zmod_comm (k t : ZMod M) : AddChar.zmod M k t = AddChar.zmod M t k := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective k
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective t
  rw [AddChar.zmod_intCast, AddChar.zmod_intCast, mul_comm (a : ℝ)]

theorem torusChar_comm (p x : ι → ZMod M) : torusChar M p x = torusChar M x p := by
  simp only [torusChar, zmod_comm]

@[simp]
theorem torusChar_zero_left (x : ι → ZMod M) : torusChar M 0 x = 1 := by
  simp [torusChar]

@[simp]
theorem torusChar_zero_right (p : ι → ZMod M) : torusChar M p 0 = 1 := by
  simp [torusChar]

theorem norm_torusChar (p x : ι → ZMod M) : ‖torusChar M p x‖ = 1 := by
  simp [torusChar]

theorem star_torusChar (p x : ι → ZMod M) : star (torusChar M p x) = torusChar M (-p) x := by
  have h := torusChar_add_left p (-p) x
  rw [add_neg_cancel, torusChar_zero_left] at h
  have hn : star (torusChar M p x) * torusChar M p x = 1 := by
    rw [RCLike.star_def, mul_comm, RCLike.mul_conj, norm_torusChar]
    simp
  calc star (torusChar M p x) = star (torusChar M p x) * (torusChar M p x * torusChar M (-p) x) :=
        by rw [← h, mul_one]
    _ = torusChar M (-p) x := by rw [← mul_assoc, hn, one_mul]

/-- **The sum of a character of `ZMod M`**: `∑_t e^{2πi k t / M} = M` if `k = 0` and `0`
otherwise. -/
theorem sum_zmod_apply (k : ZMod M) :
    ∑ t : ZMod M, ((AddChar.zmod M k t : Circle) : ℂ) = if k = 0 then (M : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [AddChar.zmod_zero, ZMod.card]
  · classical
    have hne : AddChar.circleEquivComplex (AddChar.zmod M k) ≠ 0 := fun h ↦ hk <|
      AddChar.zmod_injective <| (AddChar.circleEquivComplex.injective
        (h.trans (map_zero AddChar.circleEquivComplex).symm)).trans (AddChar.zmod_zero M).symm
    have h := AddChar.sum_eq_ite (AddChar.circleEquivComplex (AddChar.zmod M k))
    simp only [hne, ↓reduceIte] at h
    exact h

variable [DecidableEq ι]

/-- **The sum of a character of the torus**: `∑_x e_p(x) = M ^ d` if `p = 0` and `0` otherwise. -/
theorem sum_torusChar (p : ι → ZMod M) :
    ∑ x, torusChar M p x = if p = 0 then (M : ℂ) ^ Fintype.card ι else 0 := by
  simp only [torusChar]
  rw [← Fintype.prod_sum (fun μ t ↦ ((AddChar.zmod M (p μ) t : Circle) : ℂ))]
  simp only [sum_zmod_apply]
  by_cases hp : p = 0
  · simp [hp]
  · obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hp
    simp only [hp, ↓reduceIte]
    have hμ' : p μ ≠ 0 := hμ
    exact prod_eq_zero (mem_univ μ) (by simp [hμ'])

/-- **Orthogonality of the characters**: `∑_x \bar e_p(x) e_q(x) = M ^ d` if `p = q` and `0`
otherwise. -/
theorem sum_star_torusChar_mul_torusChar (p q : ι → ZMod M) :
    ∑ x, star (torusChar M p x) * torusChar M q x =
      if p = q then (M : ℂ) ^ Fintype.card ι else 0 := by
  simp only [star_torusChar, ← torusChar_add_left, sum_torusChar, neg_add_eq_zero]

/-- **Parseval for trigonometric sums**: for momenta `P j` distinct on `J`,
`∑_x |∑_{j ∈ J} c_j e_{P j}(x)|² = M ^ d ∑_{j ∈ J} |c_j|²`. -/
theorem sum_norm_sq_sum_mul_torusChar {κ : Type*} (J : Finset κ) (P : κ → ι → ZMod M)
    (hP : Set.InjOn P J) (c : κ → ℂ) :
    ∑ x, ‖∑ j ∈ J, c j * torusChar M (P j) x‖ ^ 2 = M ^ Fintype.card ι * ∑ j ∈ J, ‖c j‖ ^ 2 := by
  classical
  have h : ∀ x, ((‖∑ j ∈ J, c j * torusChar M (P j) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ J, ∑ k ∈ J, star (c j) * c k *
        (star (torusChar M (P j) x) * torusChar M (P k) x) := fun x ↦ by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, map_sum, sum_mul_sum]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, RCLike.star_def]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [h]
  calc ∑ x, ∑ j ∈ J, ∑ k ∈ J, star (c j) * c k *
        (star (torusChar M (P j) x) * torusChar M (P k) x)
      = ∑ j ∈ J, ∑ k ∈ J, star (c j) * c k *
          ∑ x, star (torusChar M (P j) x) * torusChar M (P k) x := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]
        simp only [mul_sum]
    _ = ∑ j ∈ J, star (c j) * c j * (M : ℂ) ^ Fintype.card ι := by
        refine sum_congr rfl fun j hj ↦ ?_
        simp only [sum_star_torusChar_mul_torusChar, mul_ite, mul_zero]
        rw [sum_eq_single_of_mem j hj fun k hk hkj ↦ by
          rw [ite_eq_right_iff]
          intro h'
          exact absurd (hP hj hk h').symm hkj]
        simp
    _ = ((M ^ Fintype.card ι : ℝ) : ℂ) * ∑ j ∈ J, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.conj_mul', RCLike.star_def]
        push_cast
        ring

/-- **Parseval for the Fourier coefficients**: `∑_p |∑_x \bar e_p(x) f(x)|² = M ^ d ∑_x |f(x)|²`. -/
theorem sum_norm_sq_fourierCoeff (f : (ι → ZMod M) → ℂ) :
    ∑ p, ‖∑ x, star (torusChar M p x) * f x‖ ^ 2 = M ^ Fintype.card ι * ∑ x, ‖f x‖ ^ 2 := by
  have h : ∀ p : ι → ZMod M, ∑ x, star (torusChar M p x) * f x =
      ∑ x ∈ univ, f x * torusChar M x (-p) := fun p ↦
    sum_congr rfl fun x _ ↦ by rw [star_torusChar, torusChar_comm, mul_comm]
  simp only [h]
  rw [← Equiv.sum_comp (Equiv.neg (ι → ZMod M))]
  simp only [Equiv.neg_apply, neg_neg]
  exact sum_norm_sq_sum_mul_torusChar univ id (Set.injOn_id _) f

theorem prod_zmod_pi_single (p : ι → ZMod M) (μ : ι) :
    ∏ ν, ((AddChar.zmod M (p ν) ((Pi.single μ (1 : ZMod M) : ι → ZMod M) ν) : Circle) : ℂ) =
      ((AddChar.zmod M (p μ) 1 : Circle) : ℂ) := by
  rw [Fintype.prod_eq_single μ fun ν hν ↦ by simp [Pi.single_eq_of_ne hν], Pi.single_eq_same]

/-- A unit step along `μ` multiplies `e_p` by `e^{2πi p_μ / M}`. -/
theorem torusChar_add_single (p x : ι → ZMod M) (μ : ι) :
    torusChar M p (x + Pi.single μ 1) =
      torusChar M p x * ((AddChar.zmod M (p μ) 1 : Circle) : ℂ) := by
  rw [torusChar_add_right, torusChar, torusChar, prod_zmod_pi_single]

/-- `t` unit steps along `μ` multiply `e_p` by `e^{2πi t p_μ / M}`. -/
theorem torusChar_add_nsmul_single (p x : ι → ZMod M) (μ : ι) (t : ℕ) :
    torusChar M p (x + t • Pi.single μ 1) =
      torusChar M p x * ((AddChar.zmod M (p μ) 1 : Circle) : ℂ) ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [succ_nsmul, ← add_assoc, torusChar_add_single, ih, pow_succ, mul_assoc]

/-- **The Fourier coefficients of a translate**: translating by a unit step along `μ` multiplies
the coefficient at `p` by `e^{2πi p_μ / M}`. -/
theorem sum_star_torusChar_mul_add_single (p : ι → ZMod M) (f : (ι → ZMod M) → ℂ) (μ : ι) :
    ∑ x, star (torusChar M p x) * f (x + Pi.single μ 1) =
      ((AddChar.zmod M (p μ) 1 : Circle) : ℂ) * ∑ x, star (torusChar M p x) * f x := by
  set ζ : ℂ := ((AddChar.zmod M (p μ) 1 : Circle) : ℂ)
  have hζ : star ζ * ζ = 1 := by
    rw [RCLike.star_def, mul_comm, RCLike.mul_conj]
    simp [ζ]
  have h : ∀ x, star (torusChar M p x) = ζ * star (torusChar M p (x + Pi.single μ 1)) :=
    fun x ↦ by
      rw [torusChar_add_single, star_mul']
      linear_combination (-star (torusChar M p x)) * hζ
  calc ∑ x, star (torusChar M p x) * f (x + Pi.single μ 1)
      = ∑ x, ζ * (star (torusChar M p (x + Pi.single μ 1)) * f (x + Pi.single μ 1)) :=
        sum_congr rfl fun x _ ↦ by rw [h x, mul_assoc]
    _ = ζ * ∑ x, star (torusChar M p x) * f x := by
        rw [← mul_sum]
        exact congrArg _ (Equiv.sum_comp (Equiv.addRight (Pi.single μ 1))
          (fun x ↦ star (torusChar M p x) * f x))

/-- **The Fourier coefficients of a translate**: translating by `y` multiplies the coefficient at
`p` by `e_p(y)`. -/
theorem sum_star_torusChar_mul_add (p : ι → ZMod M) (f : (ι → ZMod M) → ℂ) (y : ι → ZMod M) :
    ∑ x, star (torusChar M p x) * f (x + y) =
      torusChar M p y * ∑ x, star (torusChar M p x) * f x := by
  have hy : torusChar M p y * star (torusChar M p y) = 1 := by
    rw [RCLike.star_def, RCLike.mul_conj, norm_torusChar]
    simp
  have h : ∀ z, star (torusChar M p (z - y)) = torusChar M p y * star (torusChar M p z) := by
    intro z
    have h1 := torusChar_add_right p (z - y) y
    rw [sub_add_cancel] at h1
    rw [h1, star_mul', mul_comm (star _), ← mul_assoc, hy, one_mul]
  calc ∑ x, star (torusChar M p x) * f (x + y)
      = ∑ z, star (torusChar M p (z - y)) * f z := by
        rw [← Equiv.sum_comp (Equiv.addRight y) (fun z ↦ star (torusChar M p (z - y)) * f z)]
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
    _ = torusChar M p y * ∑ x, star (torusChar M p x) * f x := by
        rw [mul_sum]
        exact sum_congr rfl fun z _ ↦ by rw [h, mul_assoc]

/-- **Fourier inversion**: `∑_p (∑_y \bar e_p(y) f(y)) e_p(x) = M ^ d f(x)`. -/
theorem sum_fourierCoeff_mul_torusChar (f : (ι → ZMod M) → ℂ) (x : ι → ZMod M) :
    ∑ p, (∑ y, star (torusChar M p y) * f y) * torusChar M p x = M ^ Fintype.card ι * f x := by
  simp only [sum_mul]
  rw [sum_comm]
  have h : ∀ y, ∑ p, star (torusChar M p y) * f y * torusChar M p x =
      f y * ∑ p, star (torusChar M y p) * torusChar M x p := fun y ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [torusChar_comm p y, torusChar_comm p x]
    ring
  simp only [h, sum_star_torusChar_mul_torusChar, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte]
  ring

/-- A sum of a character of `ZMod M` over `t < n` is a geometric sum:
`∑_{t < n} e^{2πi a t / M} = ∑_{t < n} (e^{2πi a / M}) ^ t`. -/
theorem sum_fin_zmod_eq_sum_range_pow (a : ZMod M) (n : ℕ) :
    ∑ t : Fin n, ((AddChar.zmod M a ((t : ℕ) : ZMod M) : Circle) : ℂ) =
      ∑ t ∈ range n, ((AddChar.zmod M a 1 : Circle) : ℂ) ^ t := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ ((AddChar.zmod M a ((t : ℕ) : ZMod M) : Circle) : ℂ)) n]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one]

/-- `|e^{2πi k / M} - 1| ≤ 2π |k| / M` for every integer `k`. -/
theorem norm_zmod_intCast_one_sub_one_le (k : ℤ) :
    ‖((AddChar.zmod M (k : ZMod M) 1 : Circle) : ℂ) - 1‖ ≤ 2 * Real.pi * |(k : ℝ)| / M := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  rw [show (1 : ZMod M) = ((1 : ℤ) : ZMod M) by simp, AddChar.zmod_intCast, Circle.coe_exp,
    mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two, Real.norm_eq_abs]
  push_cast
  calc 2 * |Real.sin (2 * Real.pi * ((k : ℝ) * 1 / M) / 2)|
      ≤ 2 * |2 * Real.pi * ((k : ℝ) * 1 / M) / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = 2 * Real.pi * |(k : ℝ)| / M := by
        rw [show 2 * Real.pi * ((k : ℝ) * 1 / M) / 2 = Real.pi / M * (k : ℝ) by ring, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < Real.pi / M)]
        ring

/-- `|e^{2πi k / M} - 1| ≤ 2π |k| / M`, `|k| ≤ M / 2` the representative `ZMod.valMinAbs`. -/
theorem norm_zmod_one_sub_one_le (k : ZMod M) :
    ‖((AddChar.zmod M k 1 : Circle) : ℂ) - 1‖ ≤ 2 * Real.pi * |(ZMod.valMinAbs k : ℝ)| / M := by
  conv_lhs => rw [← ZMod.coe_valMinAbs k]
  exact norm_zmod_intCast_one_sub_one_le _

end ZMod
