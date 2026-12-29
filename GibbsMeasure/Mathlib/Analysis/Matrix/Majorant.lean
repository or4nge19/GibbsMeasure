/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Entrywise majorants of composites of kernels

A kernel `T : Matrix m n R` with entries in a normed ring is dominated by a real kernel `M` if
`‖T c b‖ ≤ M c b` for every entry. Along a sequence of index types `n 0, n 1, …`, the composite
`T (k - 1) * ⋯ * T 0` of kernels `T j : n j → n (j + 1)` (`Matrix.towerProd`) is dominated by
the composite of the majorants (`Matrix.norm_towerProd_apply_le`), whose row and column sums are
at most the products of the row and column sums of the factors
(`Matrix.sum_towerProd_apply_le_prod`, `Matrix.sum_towerProd_apply_le_prod'`).

**Bałaban's induction (143)–(145)** (T. Bałaban, *Averaging operations for lattice gauge
theories*, CMP 98 (1985), 17, p. 41), in its printed form (`Matrix.norm_towerProd_apply_le_add`,
`Matrix.norm_towerProd_apply_le_add_sq`): if the one-step kernels are dominated by a flat kernel
plus `bⱼ` times a support kernel, `‖Tⱼ‖ ≤ Pⱼ + bⱼ Dⱼ` (his (139), `Q` and `Q''`), and his
support kernels `Sⱼ` (`Q_j''`, (141)) obey the inequalities (142), then the composite is within
`aₖ Sₖ` of the flat composite, `aⱼ = bⱼ = 2 C α₀ (L^j η)²`, under his condition
`16 d C α₀ ≤ L⁴`.

For one-step majorants of the form `aⱼ Pⱼ + εⱼ Eⱼ` with `aⱼ ≤ e^{εⱼ}`, `Pⱼ` of row (column) sums
at most `1` and `Eⱼ` of row (column) sums at most `C`, the row (column) sums of the composite
majorant are at most `exp ((1 + C) ∑ εⱼ)` (`Finset.prod_add_mul_le_exp_sum`): a bound uniform
in the number of steps when `∑ εⱼ` is, the multiplication of one-step majorants in the uniform
majorant of the averaging composites ([CA] §10.6, Lemma uniform-majorant), with (142) replaced
by row and column sums; the Schur test (`Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le`) turns
these into `ℓ²` operator bounds. A composite of kernels whose entries are differentiable in a
parameter on `s` and continuous on its closure has the same regularity
(`Matrix.diffContOnCl_towerProd_apply`): with the majorant on a circle, these are the hypotheses
of the Cauchy estimates (`MagneticKernel.sandwichBounded_taylorJet`).

Not in this file: the one-step bound itself (CMP 98 (139) for the gauge-corrected relative
average `V̄₁` of (89)–(92), (110)–(124)) and its analyticity in complexified configurations
(Proposition 7).

Searched (pin `d13f23b7`): Mathlib has the row-sum operator norm (`Matrix.linfty_opNorm`) and
its submultiplicativity, but no composite of a sequence of rectangular kernels and no entrywise
domination of products.

## References

* T. Bałaban, *Averaging operations for lattice gauge theories*, Comm. Math. Phys. 98 (1985),
  17–51, (139)–(146).
* [CA] *Theorem 0: complete account*, §10.6, Lemma (analyticity in the flux and a uniform
  majorant).
-/

@[expose] public section

open Finset

namespace Matrix

variable {n : ℕ → Type*} [∀ j, Fintype (n j)] [DecidableEq (n 0)]

/-- **The composite of a sequence of kernels** `T j : n j → n (j + 1)`:
`towerProd T k = T (k - 1) * ⋯ * T 0`, and `towerProd T 0 = 1`. -/
def towerProd {R : Type*} [Semiring R] (T : (j : ℕ) → Matrix (n (j + 1)) (n j) R) :
    (k : ℕ) → Matrix (n k) (n 0) R
  | 0 => 1
  | k + 1 => T k * towerProd T k

@[simp]
theorem towerProd_zero {R : Type*} [Semiring R] (T : (j : ℕ) → Matrix (n (j + 1)) (n j) R) :
    towerProd T 0 = 1 :=
  rfl

theorem towerProd_succ {R : Type*} [Semiring R] (T : (j : ℕ) → Matrix (n (j + 1)) (n j) R)
    (k : ℕ) : towerProd T (k + 1) = T k * towerProd T k :=
  rfl

/-- **The composite of dominated kernels is dominated by the composite of the majorants**:
if `‖T j c b‖ ≤ M j c b` for every step and entry, then `‖(T (k - 1) ⋯ T 0) c a‖ ≤
(M (k - 1) ⋯ M 0) c a`. -/
theorem norm_towerProd_apply_le {R : Type*} [NormedRing R] [NormOneClass R]
    {T : (j : ℕ) → Matrix (n (j + 1)) (n j) R} {M : (j : ℕ) → Matrix (n (j + 1)) (n j) ℝ}
    (hM : ∀ j c b, ‖T j c b‖ ≤ M j c b) (k : ℕ) (c : n k) (a : n 0) :
    ‖towerProd T k c a‖ ≤ towerProd M k c a := by
  induction k with
  | zero =>
    by_cases h : c = a
    · subst h
      simp
    · simp [one_apply_ne h]
  | succ k ih =>
    rw [towerProd_succ, towerProd_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul (hM k c b) (ih b) (norm_nonneg _) ((norm_nonneg _).trans (hM k c b))

/-- The composite of non-negative kernels is non-negative. -/
theorem towerProd_nonneg {M : (j : ℕ) → Matrix (n (j + 1)) (n j) ℝ}
    (hM : ∀ j c b, 0 ≤ M j c b) (k : ℕ) (c : n k) (a : n 0) : 0 ≤ towerProd M k c a := by
  induction k with
  | zero =>
    by_cases h : c = a
    · subst h
      simp
    · simp [one_apply_ne h]
  | succ k ih =>
    rw [towerProd_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hM k c b) (ih b)

/-- **Row sums multiply**: if the row sums of the non-negative kernels `M j` are at most `m j`,
those of the composite `M (k - 1) ⋯ M 0` are at most `∏_{j < k} m j`. -/
theorem sum_towerProd_apply_le_prod {M : (j : ℕ) → Matrix (n (j + 1)) (n j) ℝ}
    (hM : ∀ j c b, 0 ≤ M j c b) {m : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j)
    (hrow : ∀ j c, ∑ b, M j c b ≤ m j) (k : ℕ) (c : n k) :
    ∑ a, towerProd M k c a ≤ ∏ j ∈ range k, m j := by
  induction k with
  | zero =>
    simp [Matrix.one_apply]
  | succ k ih =>
    simp only [towerProd_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ b, ∑ a, M k c b * towerProd M k b a
        = ∑ b, M k c b * ∑ a, towerProd M k b a := by simp only [Finset.mul_sum]
      _ ≤ ∑ b, M k c b * ∏ j ∈ range k, m j :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (ih b) (hM k c b)
      _ = (∑ b, M k c b) * ∏ j ∈ range k, m j := by rw [Finset.sum_mul]
      _ ≤ m k * ∏ j ∈ range k, m j :=
          mul_le_mul_of_nonneg_right (hrow k c) (Finset.prod_nonneg fun j _ ↦ hm j)
      _ = ∏ j ∈ range (k + 1), m j := by rw [Finset.prod_range_succ, mul_comm]

/-- **Column sums multiply**: if the column sums of the non-negative kernels `M j` are at most
`m j`, those of the composite `M (k - 1) ⋯ M 0` are at most `∏_{j < k} m j`. -/
theorem sum_towerProd_apply_le_prod' {M : (j : ℕ) → Matrix (n (j + 1)) (n j) ℝ}
    (hM : ∀ j c b, 0 ≤ M j c b) {m : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j)
    (hcol : ∀ j b, ∑ c, M j c b ≤ m j) (k : ℕ) (a : n 0) :
    ∑ c, towerProd M k c a ≤ ∏ j ∈ range k, m j := by
  induction k with
  | zero =>
    simp [Matrix.one_apply]
  | succ k ih =>
    simp only [towerProd_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ b, ∑ c, M k c b * towerProd M k b a
        = ∑ b, (∑ c, M k c b) * towerProd M k b a := by simp only [Finset.sum_mul]
      _ ≤ ∑ b, m k * towerProd M k b a :=
          Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_right (hcol k b) (towerProd_nonneg hM k b a)
      _ = m k * ∑ b, towerProd M k b a := by rw [Finset.mul_sum]
      _ ≤ m k * ∏ j ∈ range k, m j := mul_le_mul_of_nonneg_left ih (hm k)
      _ = ∏ j ∈ range (k + 1), m j := by rw [Finset.prod_range_succ, mul_comm]

/-- **Bałaban's induction (143)–(145), entrywise**: let the one-step kernels be dominated,
`‖T j‖ ≤ P j + b j D j`, by a flat kernel `P j` (Bałaban's `Q`) and a support kernel `D j`
(Bałaban's `Q''`, (140)), and let `S j` (Bałaban's `Q_j''`, (141)) satisfy the inequalities
(142): `D j S j ≤ m S (j + 1)`, `P j S j ≤ 2 S (j + 1)`, `D j (P (j - 1) ⋯ P 0) ≤ S (j + 1)`. If
`2 aⱼ + bⱼ + m bⱼ aⱼ ≤ aⱼ₊₁` for `j < k`, then the composite satisfies
`‖T (k - 1) ⋯ T 0‖ ≤ P (k - 1) ⋯ P 0 + aₖ S k` entrywise. -/
theorem norm_towerProd_apply_le_add {R : Type*} [NormedRing R] [NormOneClass R]
    {T : (j : ℕ) → Matrix (n (j + 1)) (n j) R} {P D : (j : ℕ) → Matrix (n (j + 1)) (n j) ℝ}
    {S : (j : ℕ) → Matrix (n j) (n 0) ℝ} (hP : ∀ j c b, 0 ≤ P j c b) (hD : ∀ j c b, 0 ≤ D j c b)
    (hS : ∀ j c a, 0 ≤ S j c a) {a b : ℕ → ℝ} {m : ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hT : ∀ j c x, ‖T j c x‖ ≤ P j c x + b j * D j c x)
    (hDS : ∀ j c x, (D j * S j) c x ≤ m * S (j + 1) c x)
    (hPS : ∀ j c x, (P j * S j) c x ≤ 2 * S (j + 1) c x)
    (hDP : ∀ j c x, (D j * towerProd P j) c x ≤ S (j + 1) c x) :
    ∀ k : ℕ, (∀ j < k, 2 * a j + b j + m * b j * a j ≤ a (j + 1)) →
      ∀ (c : n k) (x : n 0), ‖towerProd T k c x‖ ≤ towerProd P k c x + a k * S k c x
  | 0, _, c, x => by
    have h0 := mul_nonneg (ha 0) (hS 0 c x)
    by_cases h : c = x
    · subst h
      simp only [towerProd_zero, one_apply_eq, norm_one]
      linarith
    · simp only [towerProd_zero, one_apply_ne h, norm_zero]
      linarith
  | k + 1, hab, c, x => by
    have ih := norm_towerProd_apply_le_add hP hD hS ha hb hT hDS hPS hDP k
      (fun j hj ↦ hab j (Nat.lt_succ_of_lt hj))
    have hPc (y : n k) : 0 ≤ towerProd P k y x := towerProd_nonneg hP k y x
    rw [towerProd_succ, towerProd_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc ‖∑ y, T k c y * towerProd T k y x‖
        ≤ ∑ y, (P k c y + b k * D k c y) * (towerProd P k y x + a k * S k y x) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul (hT k c y) (ih y x) (norm_nonneg _)
            (add_nonneg (hP k c y) (mul_nonneg (hb k) (hD k c y)))
      _ = ∑ y, P k c y * towerProd P k y x + a k * (P k * S k) c x +
            b k * (D k * towerProd P k) c x + b k * a k * (D k * S k) c x := by
          simp only [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ ∑ y, P k c y * towerProd P k y x + a k * (2 * S (k + 1) c x) +
            b k * S (k + 1) c x + b k * a k * (m * S (k + 1) c x) := by
          have h1 := mul_le_mul_of_nonneg_left (hPS k c x) (ha k)
          have h2 := mul_le_mul_of_nonneg_left (hDP k c x) (hb k)
          have h3 := mul_le_mul_of_nonneg_left (hDS k c x) (mul_nonneg (hb k) (ha k))
          linarith
      _ ≤ ∑ y, P k c y * towerProd P k y x + a (k + 1) * S (k + 1) c x := by
          have h := mul_le_mul_of_nonneg_right (hab k (Nat.lt_succ_self k)) (hS (k + 1) c x)
          nlinarith

/-- **The coefficient step of Bałaban's induction** (T. Bałaban, CMP 98 (1985), 17, (145)): with
`aⱼ = 2 C α₀ t`, `t = (L^j η)²`, `L² t ≤ 1` (i.e. `j < k` when `L^k η ≤ 1`) and
`16 d C α₀ ≤ L⁴`, `2 aⱼ + aⱼ + 2 d aⱼ aⱼ ≤ L² aⱼ = aⱼ₊₁`: his
`2 L⁻² + L⁻² + 4 d C α₀ L⁻⁴ ≤ 3/4 + 4 d C L⁻⁴ α₀ ≤ 1`. -/
theorem two_mul_add_add_mul_mul_le_of_sixteen_mul_le {L C α₀ d t : ℝ} (hL : 2 ≤ L) (hC : 0 ≤ C)
    (hα₀ : 0 ≤ α₀) (hd : 0 ≤ d) (ht : 0 ≤ t) (hLt : L ^ 2 * t ≤ 1)
    (hsmall : 16 * d * C * α₀ ≤ L ^ 4) :
    2 * (2 * C * α₀ * t) + 2 * C * α₀ * t + 2 * d * (2 * C * α₀ * t) * (2 * C * α₀ * t) ≤
      2 * C * α₀ * (L ^ 2 * t) := by
  have hA : 0 ≤ 2 * C * α₀ * t := by positivity
  -- `2 d (2 C α₀ t) ≤ L² - 3`
  have hL4 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have hkey : 2 * d * (2 * C * α₀ * t) ≤ L ^ 2 - 3 := by
    have h1 : L ^ 2 * (2 * d * (2 * C * α₀ * t)) ≤ 4 * d * C * α₀ := by
      have : 0 ≤ 4 * d * C * α₀ := by positivity
      have e : L ^ 2 * (2 * d * (2 * C * α₀ * t)) = (4 * d * C * α₀) * (L ^ 2 * t) := by ring
      rw [e]
      nlinarith
    have h2 : 4 * d * C * α₀ ≤ L ^ 4 / 4 := by linarith
    have h3 : L ^ 2 * (2 * d * (2 * C * α₀ * t)) ≤ L ^ 2 * (L ^ 2 / 4) := by
      have e : L ^ 2 * (L ^ 2 / 4) = L ^ 4 / 4 := by ring
      linarith
    have h4 := le_of_mul_le_mul_left h3 (by positivity : (0 : ℝ) < L ^ 2)
    linarith
  have := mul_le_mul_of_nonneg_left hkey hA
  nlinarith

/-- **Bałaban's bound (143)** (T. Bałaban, CMP 98 (1985), 17, (143)–(146), p. 41): with the
one-step coefficients `bⱼ = 2 C α₀ (L^j η)²` (Bałaban's (139) at the background `Ū₀^j`, whose
plaquettes are within `2 α₀ (L^j η)²` of `1` by Proposition 2), the inequalities (142) with
`m = 2 d`, `L ≥ 2`, `L^k η ≤ 1` and `16 d C α₀ ≤ L⁴`, the composite of `k` one-step kernels
satisfies `‖T (k - 1) ⋯ T 0‖ ≤ P (k - 1) ⋯ P 0 + 2 C α₀ (L^k η)² S k` entrywise. -/
theorem norm_towerProd_apply_le_add_sq {R : Type*} [NormedRing R] [NormOneClass R]
    {T : (j : ℕ) → Matrix (n (j + 1)) (n j) R} {P D : (j : ℕ) → Matrix (n (j + 1)) (n j) ℝ}
    {S : (j : ℕ) → Matrix (n j) (n 0) ℝ} (hP : ∀ j c b, 0 ≤ P j c b) (hD : ∀ j c b, 0 ≤ D j c b)
    (hS : ∀ j c a, 0 ≤ S j c a) {L C α₀ η d : ℝ} (hL : 2 ≤ L) (hC : 0 ≤ C) (hα₀ : 0 ≤ α₀)
    (hη : 0 ≤ η) (hd : 0 ≤ d) (k : ℕ) (hk : L ^ k * η ≤ 1)
    (hsmall : 16 * d * C * α₀ ≤ L ^ 4)
    (hT : ∀ j c x, ‖T j c x‖ ≤ P j c x + 2 * C * α₀ * (L ^ j * η) ^ 2 * D j c x)
    (hDS : ∀ j c x, (D j * S j) c x ≤ 2 * d * S (j + 1) c x)
    (hPS : ∀ j c x, (P j * S j) c x ≤ 2 * S (j + 1) c x)
    (hDP : ∀ j c x, (D j * towerProd P j) c x ≤ S (j + 1) c x) (c : n k) (x : n 0) :
    ‖towerProd T k c x‖ ≤ towerProd P k c x + 2 * C * α₀ * (L ^ k * η) ^ 2 * S k c x := by
  have hL0 : 0 < L := by linarith
  refine norm_towerProd_apply_le_add hP hD hS (a := fun j ↦ 2 * C * α₀ * (L ^ j * η) ^ 2)
    (b := fun j ↦ 2 * C * α₀ * (L ^ j * η) ^ 2) (fun j ↦ by positivity) (fun j ↦ by positivity)
    hT hDS hPS hDP k (fun j hj ↦ ?_) c x
  -- `3 aⱼ + 2 d aⱼ² ≤ L² aⱼ` since `aⱼ ≤ 2 C α₀ L⁻²` for `j < k`
  set t := (L ^ j * η) ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hLj : L ^ (j + 1) * η ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj) hη) hk
  have hLt : L ^ 2 * t ≤ 1 := by
    have h1 : L ^ 2 * t = (L ^ (j + 1) * η) ^ 2 := by rw [ht]; ring
    have h2 : 0 ≤ L ^ (j + 1) * η := by positivity
    rw [h1]
    nlinarith
  have hsucc : (L ^ (j + 1) * η) ^ 2 = L ^ 2 * t := by rw [ht]; ring
  have h := two_mul_add_add_mul_mul_le_of_sixteen_mul_le hL hC hα₀ hd ht0 hLt hsmall
  rw [← hsucc] at h
  exact h

section Analytic

variable {𝕜 E R : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedRing R] [NormedAlgebra 𝕜 R]

/-- **A composite of kernels depending regularly on a parameter is regular**: if every entry of
every one-step kernel `T z j` is differentiable on `s` and continuous on its closure, so is every
entry of the composite `T z (k - 1) ⋯ T z 0` (a finite sum of products). With the entrywise
majorant `Matrix.norm_towerProd_apply_le` on a circle, this gives the analyticity and the
majorant hypotheses of the Cauchy estimates for the kernels of a composite of averagings
([CA] §10.6, Lemma uniform-majorant, "the finite `⋆`-composite is analytic"). -/
theorem diffContOnCl_towerProd_apply {T : E → (j : ℕ) → Matrix (n (j + 1)) (n j) R} {s : Set E}
    (hT : ∀ j c b, DiffContOnCl 𝕜 (fun z ↦ T z j c b) s) (k : ℕ) (c : n k) (a : n 0) :
    DiffContOnCl 𝕜 (fun z ↦ towerProd (T z) k c a) s := by
  induction k with
  | zero =>
    by_cases h : c = a
    · subst h
      simpa using diffContOnCl_const
    · simpa [one_apply_ne h] using diffContOnCl_const
  | succ k ih =>
    simp only [towerProd_succ, Matrix.mul_apply]
    refine ⟨DifferentiableOn.fun_sum fun b _ ↦ ((hT k c b).1.mul (ih b).1), ?_⟩
    exact continuousOn_finsetSum _ fun b _ ↦ ((hT k c b).2.mul (ih b).2)

end Analytic

end Matrix

/-- **Products of one-step factors `aⱼ + C εⱼ` with `aⱼ ≤ e^{εⱼ}`**: for `εⱼ, C ≥ 0`,
`∏_{j < k} (aⱼ + C εⱼ) ≤ exp ((1 + C) ∑_{j < k} εⱼ)`. -/
theorem Finset.prod_add_mul_le_exp_sum {a ε : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ Real.exp (ε j)) (hε : ∀ j, 0 ≤ ε j) (k : ℕ) :
    ∏ j ∈ range k, (a j + C * ε j) ≤ Real.exp ((1 + C) * ∑ j ∈ range k, ε j) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by have := ha0 j; have := hε j; positivity)
    fun j _ ↦ ?_
  have h1 : 1 + C * ε j ≤ Real.exp (C * ε j) := by
    have := Real.add_one_le_exp (C * ε j)
    linarith
  calc a j + C * ε j ≤ Real.exp (ε j) + Real.exp (ε j) * (C * ε j) := by
        have : 1 ≤ Real.exp (ε j) := Real.one_le_exp (hε j)
        have : 0 ≤ C * ε j := mul_nonneg hC (hε j)
        nlinarith [ha j]
    _ = Real.exp (ε j) * (1 + C * ε j) := by ring
    _ ≤ Real.exp (ε j) * Real.exp (C * ε j) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp ((1 + C) * ε j) := by rw [← Real.exp_add]; ring_nf
