/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockInterpolation

/-!
# The smooth partition of unity of the blocks of the torus

On the torus `(ℤ/n)^ι` with the blocks of side `b = L ^ k`, `b ∣ n`, the **bump** of the block of
corner `c` is `χ_c(x) = ∏_μ φ_{c μ}(x μ)` (`blockBump`), `φ_a` the running average of side `b` of
the indicator of the one-dimensional block of corner `a` (`lineBump`). The bumps

* take values in `[0, 1]` (`blockBump_mem_Icc`) and add up to `1` over the corners
  (`sum_blockBump`);
* move by at most `1 / b` along a bond (`abs_blockBump_add_single_sub_le`);
* are supported on the block of `c` and its lower neighbours: `χ_c(x) ≠ 0` forces, in every
  direction, `c(x) μ = c μ` or `c(x) μ + b = c μ` (`blockBump_ne_zero`).

This is the partition of unity of the gauge gluing for the slice of the multiscale `1`-form
coercivity (CMP 99 (1985), 389, Theorem 3.3): the local potentials on the cubes of `3^d` blocks
around each block are glued by the bumps, whose gradient `O(b⁻¹)` is paid by the cell Poincaré
inequality of the differences of the potentials (zero block sums).
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {n : ℕ} [NeZero n]

/-! ### One direction -/

section Line

/-- The corner of the one-dimensional block of side `b` of `s ∈ ℤ/n`. -/
def lineCorner (b : ℕ) (s : ZMod n) : ZMod n :=
  ((s.val / b * b : ℕ) : ZMod n)

/-- **A step of length `t ≤ b` moves the one-dimensional block corner by `0` or by `b`.** -/
theorem lineCorner_add_natCast {b : ℕ} (hb : 0 < b) (hbn : b ∣ n) (s : ZMod n) {t : ℕ}
    (ht : t ≤ b) :
    lineCorner b (s + (t : ZMod n)) = lineCorner b s ∨
      lineCorner b (s + (t : ZMod n)) = lineCorner b s + (b : ZMod n) := by
  have key : ∀ z : ZMod n, ((z.val / b * b : ℕ) : ZMod n) = z - ((z.val % b : ℕ) : ZMod n) := by
    intro z
    have h := Nat.mod_add_div z.val b
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, mul_comm, add_comm, h, ZMod.natCast_zmod_val]
  set r := s.val % b with hr
  have hrb : r < b := Nat.mod_lt _ hb
  have hmod : (s + (t : ZMod n)).val % b = (r + t) % b := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hbn]
    exact Nat.ModEq.add (Nat.mod_modEq _ _).symm ((Nat.mod_modEq t n).of_dvd hbn)
  simp only [lineCorner]
  by_cases hrt : r + t < b
  · left
    rw [key, key, hmod, Nat.mod_eq_of_lt hrt, ← hr]
    push_cast
    ring
  · right
    have hsub : (r + t) % b = r + t - b := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [key, key, hmod, hsub, ← hr, Nat.cast_sub (by omega)]
    push_cast
    ring

theorem lineCorner_lineCorner {b : ℕ} (hb : 0 < b) (s : ZMod n) :
    lineCorner b (lineCorner b s) = lineCorner b s := by
  have hlt : s.val / b * b < n := (Nat.div_mul_le_self _ _).trans_lt (ZMod.val_lt s)
  simp only [lineCorner, ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hb]

/-- **The bump of a one-dimensional block**: the running average of side `b` of the indicator of
the block of corner `a`. -/
noncomputable def lineBump (b : ℕ) (a : ZMod n) : ZMod n → ℝ :=
  runningAverage (1 : ZMod n) b fun s ↦ if lineCorner b s = a then 1 else 0

omit [NeZero n] in
theorem lineBump_mem_Icc {b : ℕ} (hb : 0 < b) (a s : ZMod n) :
    lineBump b a s ∈ Set.Icc (0 : ℝ) 1 :=
  runningAverage_mem_Icc 1 hb (fun _ ↦ by split_ifs <;> simp) s

/-- The one-dimensional bumps add up to `1` over the corners. -/
theorem sum_lineBump {b : ℕ} (hb : 0 < b) (s : ZMod n) :
    ∑ a ∈ univ.filter (fun a : ZMod n ↦ lineCorner b a = a), lineBump b a s = 1 := by
  have hsum : (fun s : ZMod n ↦ ∑ a ∈ univ.filter (fun a : ZMod n ↦ lineCorner b a = a),
      (if lineCorner b s = a then (1 : ℝ) else 0)) = fun _ ↦ 1 := by
    funext s
    rw [sum_ite_eq]
    simp [lineCorner_lineCorner hb]
  have hlin : ∀ s, ∑ a ∈ univ.filter (fun a : ZMod n ↦ lineCorner b a = a), lineBump b a s =
      runningAverage (1 : ZMod n) b (fun s : ZMod n ↦ ∑ a ∈ univ.filter
        (fun a : ZMod n ↦ lineCorner b a = a), (if lineCorner b s = a then (1 : ℝ) else 0)) s :=
    fun s ↦ by
      simp only [lineBump, runningAverage, smul_eq_mul, ← mul_sum]
      rw [sum_comm]
  rw [hlin, hsum, runningAverage_const 1 hb]

omit [NeZero n] in
/-- The one-dimensional bumps move by at most `1 / b` along a step. -/
theorem abs_lineBump_add_one_sub_le {b : ℕ} (a s : ZMod n) :
    |lineBump b a (s + 1) - lineBump b a s| ≤ 1 / b := by
  have h := congrFun (fwdDiff_runningAverage_self (1 : ZMod n) b
    (fun s : ZMod n ↦ if lineCorner b s = a then (1 : ℝ) else 0)) s
  simp only [fwdDiff, Pi.smul_apply, smul_eq_mul] at h
  rw [lineBump, h, abs_mul, abs_inv, Nat.abs_cast, one_div]
  refine mul_le_of_le_one_right (by positivity) ?_
  split_ifs <;> simp

/-- **The support of a one-dimensional bump**: `φ_a(s) ≠ 0` forces `c(s) = a` or `c(s) + b = a`. -/
theorem lineBump_ne_zero {b : ℕ} (hb : 0 < b) (hbn : b ∣ n) {a s : ZMod n}
    (h : lineBump b a s ≠ 0) : lineCorner b s = a ∨ lineCorner b s + (b : ZMod n) = a := by
  obtain ⟨t, ht, hne⟩ := exists_ne_zero_of_runningAverage_ne_zero (1 : ZMod n) b h
  have hc : lineCorner b (s + t • (1 : ZMod n)) = a := by
    by_contra hc
    exact hne (by simp only [hc, ite_false])
  rw [nsmul_one] at hc
  rcases lineCorner_add_natCast hb hbn s ht.le with h' | h'
  · exact Or.inl (h'.symm.trans hc)
  · exact Or.inr (h'.symm.trans hc)

end Line

/-! ### The torus -/

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
theorem blockCorner_apply_eq_lineCorner (L k : ℕ) (x : ι → ZMod n) (μ : ι) :
    blockCorner L k x μ = lineCorner (L ^ k) (x μ) :=
  rfl

omit [DecidableEq ι] in
/-- **The bump of the block of corner `c`**: `χ_c(x) = ∏_μ φ_{c μ}(x μ)`. -/
noncomputable def blockBump (L k : ℕ) (c x : ι → ZMod n) : ℝ :=
  ∏ μ, lineBump (L ^ k) (c μ) (x μ)

omit [DecidableEq ι] [NeZero n] in
theorem blockBump_mem_Icc {L : ℕ} (hL : 0 < L) (k : ℕ) (c x : ι → ZMod n) :
    blockBump L k c x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun _ _ ↦ (lineBump_mem_Icc (pow_pos hL k) _ _).1,
    prod_le_one₀ (fun _ _ ↦ (lineBump_mem_Icc (pow_pos hL k) _ _).1)
      fun _ _ ↦ (lineBump_mem_Icc (pow_pos hL k) _ _).2⟩

/-- **The bumps of the blocks add up to `1`** over the corners. -/
theorem sum_blockBump {L : ℕ} (hL : 0 < L) (k : ℕ) (x : ι → ZMod n) :
    ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ blockCorner L k c = c), blockBump L k c x = 1 := by
  have hb := pow_pos hL k
  have hcorners : univ.filter (fun c : ι → ZMod n ↦ blockCorner L k c = c) =
      Fintype.piFinset fun _ ↦ univ.filter fun a : ZMod n ↦ lineCorner (L ^ k) a = a := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h a ↦ congrFun h a, fun h ↦ funext h⟩
  rw [hcorners]
  simp only [blockBump]
  rw [← prod_univ_sum (fun _ : ι ↦ univ.filter fun a : ZMod n ↦ lineCorner (L ^ k) a = a)
    (fun μ a ↦ lineBump (L ^ k) a (x μ))]
  exact prod_eq_one fun μ _ ↦ sum_lineBump hb (x μ)

omit [NeZero n] in
/-- **The bumps move by at most `1 / b` along a bond.** -/
theorem abs_blockBump_add_single_sub_le {L : ℕ} (hL : 0 < L) (k : ℕ) (c x : ι → ZMod n)
    (μ : ι) :
    |blockBump L k c (x + Pi.single μ 1) - blockBump L k c x| ≤ 1 / (L ^ k : ℕ) := by
  have hb := pow_pos hL k
  have hrest : ∀ ν ∈ univ.erase μ,
      lineBump (L ^ k) (c ν) ((x + (Pi.single μ 1 : ι → ZMod n)) ν) =
      lineBump (L ^ k) (c ν) (x ν) := fun ν hν ↦ by
    rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hν), add_zero]
  simp only [blockBump]
  rw [← mul_prod_erase univ _ (mem_univ μ), ← mul_prod_erase univ _ (mem_univ μ),
    prod_congr rfl hrest, ← sub_mul, abs_mul, Pi.add_apply, Pi.single_eq_same]
  have hP : |∏ ν ∈ univ.erase μ, lineBump (L ^ k) (c ν) (x ν)| ≤ 1 := by
    rw [abs_of_nonneg (prod_nonneg fun ν _ ↦ (lineBump_mem_Icc hb _ _).1)]
    exact prod_le_one₀ (fun ν _ ↦ (lineBump_mem_Icc hb _ _).1)
      fun ν _ ↦ (lineBump_mem_Icc hb _ _).2
  calc |lineBump (L ^ k) (c μ) (x μ + 1) - lineBump (L ^ k) (c μ) (x μ)| *
        |∏ ν ∈ univ.erase μ, lineBump (L ^ k) (c ν) (x ν)|
      ≤ 1 / (L ^ k : ℕ) * 1 :=
        mul_le_mul (abs_lineBump_add_one_sub_le _ _) hP (abs_nonneg _) (by positivity)
    _ = 1 / (L ^ k : ℕ) := mul_one _

omit [DecidableEq ι] in
/-- **The support of a bump**: `χ_c(x) ≠ 0` forces, in every direction, `c(x) μ = c μ` or
`c(x) μ + b = c μ`: the block of `x` is the block of `c` or one of its lower neighbours. -/
theorem blockBump_ne_zero {L : ℕ} (hL : 0 < L) {k : ℕ} (hLn : L ^ k ∣ n) {c x : ι → ZMod n}
    (h : blockBump L k c x ≠ 0) (μ : ι) :
    blockCorner L k x μ = c μ ∨ blockCorner L k x μ + ((L ^ k : ℕ) : ZMod n) = c μ := by
  have hμ : lineBump (L ^ k) (c μ) (x μ) ≠ 0 := fun h0 ↦ h (prod_eq_zero (mem_univ μ) h0)
  exact lineBump_ne_zero (pow_pos hL k) hLn hμ

end Torus

end LatticeGauge.Multiscale
