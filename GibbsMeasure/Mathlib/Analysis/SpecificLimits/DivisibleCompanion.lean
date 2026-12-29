/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Divisible companions of large integers

Every large integer `n` has a companion `m ≤ n` divisible by every integer of a range growing with
`n`, with `m / n → 1`. The factorial scale `factorialScale n` is the largest `k ≤ n` with
`(k!)² ≤ n`, and the divisible companion `divisibleCompanion n` is `n` rounded down to a multiple
of `(factorialScale n)!`:

* `divisibleCompanion_le`: `m ≤ n`; `sub_divisibleCompanion_lt`: `n - m < (factorialScale n)!`;
* `dvd_divisibleCompanion`: `d ∣ m` as soon as `(d!)² ≤ n`, so every positive integer divides
  the companions of all large `n`;
* `tendsto_divisibleCompanion_div`: `m / n → 1`, since `n - m < (factorialScale n)! ≤ √n`;
  `tendsto_divisibleCompanion`: `m → ∞`.

Along such companions a cubic volume with a bounded defect is asymptotically the cube of the
original side: `Filter.Tendsto.sub_sq_mul_sub_div_pow_three` gives
`(m - a)² (m - b) / n³ → 1` when `m / n → 1` and `m → ∞`, and
`Filter.Tendsto.sub_div_of_div_tendsto_one` turns a ratio tending to `1` into a vanishing relative
excess, `(n³ - V) / V → 0`; along the companions of sides `nᵢ → ∞` this is
`Nat.tendsto_pow_three_sub_div_divisibleCompanion`.
-/

@[expose] public section

open Filter Topology

namespace Nat

/-- **The factorial scale of `n`**: the largest `k ≤ n` with `(k!)² ≤ n`. -/
def factorialScale (n : ℕ) : ℕ := Nat.findGreatest (fun k ↦ k ! ^ 2 ≤ n) n

/-- **The divisible companion of `n`**: `n` rounded down to a multiple of
`(factorialScale n)!`. -/
def divisibleCompanion (n : ℕ) : ℕ := (factorialScale n)! * (n / (factorialScale n)!)

theorem factorial_factorialScale_sq_le {n : ℕ} (hn : 1 ≤ n) : (factorialScale n)! ^ 2 ≤ n :=
  Nat.findGreatest_spec (P := fun k ↦ k ! ^ 2 ≤ n) (Nat.zero_le n) (by simpa using hn)

theorem le_factorialScale {d n : ℕ} (hd : d ! ^ 2 ≤ n) : d ≤ factorialScale n :=
  Nat.le_findGreatest ((Nat.self_le_factorial d).trans
    ((Nat.le_self_pow two_ne_zero _).trans hd)) hd

theorem tendsto_factorialScale : Tendsto factorialScale atTop atTop :=
  tendsto_atTop_atTop.2 fun d ↦ ⟨d ! ^ 2, fun _ hn ↦ le_factorialScale hn⟩

theorem divisibleCompanion_le (n : ℕ) : divisibleCompanion n ≤ n :=
  Nat.mul_div_le n _

theorem sub_divisibleCompanion_lt (n : ℕ) : n - divisibleCompanion n < (factorialScale n)! := by
  rw [divisibleCompanion, ← Nat.mod_eq_sub_mul_div]
  exact Nat.mod_lt n (Nat.factorial_pos _)

/-- **Every positive integer `d` divides the companion of `n` once `(d!)² ≤ n`.** -/
theorem dvd_divisibleCompanion {d n : ℕ} (hd0 : 0 < d) (hd : d ! ^ 2 ≤ n) :
    d ∣ divisibleCompanion n :=
  (Nat.dvd_factorial hd0 (le_factorialScale hd)).mul_right _

theorem eventually_dvd_divisibleCompanion {d : ℕ} (hd0 : 0 < d) :
    ∀ᶠ n in atTop, d ∣ divisibleCompanion n :=
  (eventually_ge_atTop (d ! ^ 2)).mono fun _ hn ↦ dvd_divisibleCompanion hd0 hn

theorem one_sub_inv_le_divisibleCompanion_div {n : ℕ} (hn : 1 ≤ n) :
    1 - ((factorialScale n)! : ℝ)⁻¹ ≤ (divisibleCompanion n : ℝ) / n := by
  set c := (factorialScale n)!
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.factorial_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (c : ℝ) ^ 2 ≤ n := by exact_mod_cast factorial_factorialScale_sq_le hn
  have hlt : (n : ℝ) ≤ divisibleCompanion n + c := by
    have := sub_divisibleCompanion_lt n
    have hle := divisibleCompanion_le n
    exact_mod_cast (show n ≤ divisibleCompanion n + c by omega)
  rw [le_div_iff₀ hn', sub_mul, one_mul]
  have hnc : c ≤ (n : ℝ) / c := by
    rw [le_div_iff₀ hc]
    nlinarith
  calc (n : ℝ) - (c : ℝ)⁻¹ * n = n - n / (c : ℝ) := by rw [div_eq_inv_mul]
    _ ≤ n - (c : ℝ) := by linarith
    _ ≤ divisibleCompanion n := by linarith

/-- **The divisible companions are asymptotic to the sides**: `m / n → 1`. -/
theorem tendsto_divisibleCompanion_div :
    Tendsto (fun n ↦ (divisibleCompanion n : ℝ) / n) atTop (𝓝 1) := by
  have hc : Tendsto (fun n ↦ ((factorialScale n)! : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun n ↦ Nat.self_le_factorial (factorialScale n)) tendsto_factorialScale)
  have hlow : Tendsto (fun n ↦ 1 - ((factorialScale n)! : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact one_sub_inv_le_divisibleCompanion_div hn
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn']
    exact_mod_cast divisibleCompanion_le n

/-- **The divisible companions tend to infinity.** -/
theorem tendsto_divisibleCompanion : Tendsto divisibleCompanion atTop atTop := by
  have h := tendsto_divisibleCompanion_div.pos_mul_atTop one_pos
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_natCast_atTop_iff.1 (h.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact div_mul_cancel₀ _ hn'

end Nat

namespace Filter.Tendsto

variable {α : Type*} {l : Filter α}

/-- **A cubic volume with a bounded defect along asymptotic sides**: if `x / y → 1` and
`x → ∞`, then `(x - a)² (x - b) / y³ → 1`. -/
theorem sub_sq_mul_sub_div_pow_three {x y : α → ℝ} (a b : ℝ)
    (hxy : Tendsto (fun i ↦ x i / y i) l (𝓝 1)) (hx : Tendsto x l atTop) :
    Tendsto (fun i ↦ (x i - a) ^ 2 * (x i - b) / y i ^ 3) l (𝓝 1) := by
  have hlim : Tendsto (fun i ↦ (x i / y i) ^ 3 * ((1 - a / x i) ^ 2 * (1 - b / x i))) l
      (𝓝 (1 ^ 3 * ((1 - 0) ^ 2 * (1 - 0)))) :=
    (hxy.pow 3).mul (((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hx)).pow 2).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hx)))
  simp only [one_pow, sub_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0, hxy.eventually (lt_mem_nhds one_half_lt_one)]
    with i hxi hxyi
  have hyi : y i ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hxyi
    norm_num at hxyi
  field_simp

/-- **A ratio tending to `1` has a vanishing relative excess**: if `u / v → 1`, then
`(v - u) / u → 0`. -/
theorem sub_div_of_div_tendsto_one {u v : α → ℝ} (h : Tendsto (fun i ↦ u i / v i) l (𝓝 1)) :
    Tendsto (fun i ↦ (v i - u i) / u i) l (𝓝 0) := by
  have hlim : Tendsto (fun i ↦ (u i / v i)⁻¹ - 1) l (𝓝 (1⁻¹ - 1)) :=
    (h.inv₀ one_ne_zero).sub tendsto_const_nhds
  rw [inv_one, sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds one_half_lt_one)] with i hi
  have hui : u i ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hi
    norm_num at hi
  rw [inv_div, sub_div, div_self hui]

end Filter.Tendsto

/-- **The relative excess of the sides over a defective cubic volume of their divisible
companions vanishes**: for sides `nᵢ → ∞` with companions `mᵢ = divisibleCompanion nᵢ` and
constants `a`, `b`, `(nᵢ³ - Vᵢ) / Vᵢ → 0`, `Vᵢ = (mᵢ - a)² (mᵢ - b)`. -/
theorem Nat.tendsto_pow_three_sub_div_divisibleCompanion {α : Type*} {l : Filter α}
    {n : α → ℕ} (hn : Tendsto n l atTop) (a b : ℝ) :
    Tendsto (fun i ↦ ((n i : ℝ) ^ 3 - ((Nat.divisibleCompanion (n i) : ℝ) - a) ^ 2 *
        ((Nat.divisibleCompanion (n i) : ℝ) - b)) /
      (((Nat.divisibleCompanion (n i) : ℝ) - a) ^ 2 * ((Nat.divisibleCompanion (n i) : ℝ) - b)))
      l (𝓝 0) :=
  (Filter.Tendsto.sub_sq_mul_sub_div_pow_three a b (Nat.tendsto_divisibleCompanion_div.comp hn)
    ((tendsto_natCast_atTop_atTop.comp Nat.tendsto_divisibleCompanion).comp
      hn)).sub_div_of_div_tendsto_one
