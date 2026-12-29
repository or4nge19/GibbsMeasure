/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.TorusBoxPoincare

/-!
# The hats of the cells of a tower

A partition of unity of the fine torus subordinate to the cells of level `t` of a tower, side
`m = L^{K-t}` (the hats `χ_c` of rs21 (6.1)): along each coordinate the hat of a cell interpolates
linearly between the centres of consecutive cells, and the hat of a cell is the product of its
hats along the coordinates.

* `cellPosition m p = (2 p + 1 - m) / (2 m)`: the position of the site `p ∈ [0, m)` of a cell
  relative to the centre of the cell, in units of `m`;
* `cellHat m δ p`: the hat of the cell at offset `δ` from the cell of the site, `1 - |s|` at
  `δ = 0`, `max 0 (-s)` at `δ = 1`, `max 0 s` at `δ = -1`; nonnegative (`cellHat_nonneg`), summing
  to `1` over the cells (`sum_cellHat`), moving by at most `2 / m` in total along a step
  (`sum_abs_cellHat_succ_sub_le`, `sum_abs_cellHat_wrap_sub_le`);
* `towerHat L N K t c x = ∏_ν cellHat m (x^{(t)}_ν - c_ν) (x_ν mod m)`, `x^{(t)}` the cell of `x`:
  nonnegative (`towerHat_nonneg`), summing to `1` over the cells (`sum_towerHat`, hence
  `towerHat_le_one`), vanishing unless
  the cell of `x` is within one step of `c` in every coordinate (`towerHat_ne_zero_imp`), and
  moving by at most `2 / m` in total along a bond (`sum_abs_towerHat_add_single_sub_le`);
* the cubes `c - 1 + [0, 3)^ι` of `3^d` cells: every cell lies in exactly `3^d` of them
  (`card_filter_mem_torusBox_sub_one`, `sum_sum_filter_mem_torusBox_sub_one`), and both ends of
  every bond touching the support of `χ_c` lie in cells of the cube of `c`
  (`towerHat_ne_zero_mem_torusBox`, `towerHat_ne_zero_mem_torusBox_add_single`,
  `towerHat_add_single_ne_zero_mem_torusBox`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-! ### One coordinate -/

section Line

/-- **The position of a site in its cell**: `s(p) = (2 p + 1 - m) / (2 m)`, the position of the
site `p` of a cell of side `m` relative to the centre of the cell, in units of `m`. -/
noncomputable def cellPosition (m p : ℕ) : ℝ := (2 * (p : ℝ) + 1 - m) / (2 * m)

theorem abs_cellPosition_le {m p : ℕ} (hp : p < m) : |cellPosition m p| ≤ 1 / 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hp' : (p : ℝ) + 1 ≤ m := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [cellPosition, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m),
    div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith

theorem cellPosition_succ {m : ℕ} (hm : 0 < m) (p : ℕ) :
    cellPosition m (p + 1) = cellPosition m p + 1 / m := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [cellPosition, cellPosition]
  push_cast
  field_simp
  ring

theorem cellPosition_pred {m : ℕ} (hm : 0 < m) :
    cellPosition m (m - 1) = 1 / 2 - 1 / (2 * m) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [cellPosition, Nat.cast_sub hm]
  field_simp
  push_cast
  ring

theorem cellPosition_zero {m : ℕ} (hm : 0 < m) :
    cellPosition m 0 = -(1 / 2 - 1 / (2 * m)) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [cellPosition]
  field_simp
  push_cast
  ring

/-- **The hat of a cell along one coordinate**, at the offset `δ` of the cell of the site from the
cell of the hat: `1 - |s|` at `δ = 0`, `max 0 (-s)` at `δ = 1`, `max 0 s` at `δ = -1`,
`s = cellPosition m p` (the tent `max 0 (1 - |δ + s|)` between consecutive cell centres). -/
noncomputable def cellHat {M : ℕ} (m : ℕ) (δ : ZMod M) (p : ℕ) : ℝ :=
  ((if δ = 0 then 1 - |cellPosition m p| else 0) +
    if δ = 1 then max 0 (-cellPosition m p) else 0) +
    if δ = -1 then max 0 (cellPosition m p) else 0

theorem cellHat_nonneg {M m p : ℕ} (hp : p < m) (δ : ZMod M) : 0 ≤ cellHat m δ p := by
  have h := abs_cellPosition_le hp
  have h1 : 0 ≤ (if δ = 0 then 1 - |cellPosition m p| else 0) := by split_ifs <;> linarith
  have h2 : 0 ≤ (if δ = 1 then max 0 (-cellPosition m p) else 0) := by split_ifs <;> simp
  have h3 : 0 ≤ (if δ = -1 then max 0 (cellPosition m p) else 0) := by split_ifs <;> simp
  unfold cellHat
  linarith

theorem one_sub_abs_add_max_add_max (s : ℝ) : 1 - |s| + max 0 (-s) + max 0 s = 1 := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith), max_eq_right h]
    ring
  · rw [abs_of_nonpos h, max_eq_right (by linarith), max_eq_left h]
    ring

/-- **The hats of the cells sum to `1`** along a coordinate. -/
theorem sum_cellHat {M : ℕ} [NeZero M] (m : ℕ) (q : ZMod M) (p : ℕ) :
    ∑ j : ZMod M, cellHat m (q - j) p = 1 := by
  rw [Fintype.sum_equiv (Equiv.subLeft q) (fun j ↦ cellHat m (q - j) p) (fun δ ↦ cellHat m δ p)
    (fun j ↦ rfl)]
  simp only [cellHat, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  exact one_sub_abs_add_max_add_max _

theorem abs_add_add_sub_add_add_le (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    |a₁ + a₂ + a₃ - (b₁ + b₂ + b₃)| ≤ |a₁ - b₁| + |a₂ - b₂| + |a₃ - b₃| := by
  calc |a₁ + a₂ + a₃ - (b₁ + b₂ + b₃)| = |(a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃)| := by
        congr 1
        ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

theorem abs_ite_sub_ite {M : ℕ} (δ a : ZMod M) (x y : ℝ) :
    |(if δ = a then x else 0) - (if δ = a then y else 0)| = if δ = a then |x - y| else 0 := by
  split_ifs <;> simp

/-- **The three tents moved by `h ≥ 0`** move by at most `2 h` in total. -/
theorem abs_tent_sub_add_le (s h : ℝ) (hh : 0 ≤ h) :
    |(1 - |s + h|) - (1 - |s|)| + |max 0 (-(s + h)) - max 0 (-s)| +
      |max 0 (s + h) - max 0 s| ≤ 2 * h := by
  have t1 : |(1 - |s + h|) - (1 - |s|)| ≤ h := by
    rw [show (1 - |s + h|) - (1 - |s|) = |s| - |s + h| by ring]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [show s - (s + h) = -h by ring, abs_neg, abs_of_nonneg hh]
  have m1 : max 0 s ≤ max 0 (s + h) := max_le_max le_rfl (by linarith)
  have m2 : max 0 (-(s + h)) ≤ max 0 (-s) := max_le_max le_rfl (by linarith)
  have e (x : ℝ) : max 0 x - max 0 (-x) = x := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left hx, max_eq_right (by linarith)]
      ring
  have a2 : |max 0 (-(s + h)) - max 0 (-s)| = max 0 (-s) - max 0 (-(s + h)) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have a3 : |max 0 (s + h) - max 0 s| = max 0 (s + h) - max 0 s := abs_of_nonneg (by linarith)
  rw [a2, a3]
  have := e (s + h)
  have := e s
  linarith

/-- **A step inside a cell** moves the hats by at most `2 / m` in total. -/
theorem sum_abs_cellHat_succ_sub_le {M m : ℕ} [NeZero M] (hm : 0 < m) (q : ZMod M) (p : ℕ) :
    ∑ j : ZMod M, |cellHat m (q - j) (p + 1) - cellHat m (q - j) p| ≤ 2 / m := by
  rw [Fintype.sum_equiv (Equiv.subLeft q)
    (fun j ↦ |cellHat m (q - j) (p + 1) - cellHat m (q - j) p|)
    (fun δ ↦ |cellHat m δ (p + 1) - cellHat m δ p|) (fun j ↦ rfl)]
  have key (δ : ZMod M) : |cellHat m δ (p + 1) - cellHat m δ p| ≤
      ((if δ = 0 then |(1 - |cellPosition m (p + 1)|) - (1 - |cellPosition m p|)| else 0) +
        if δ = 1 then |max 0 (-cellPosition m (p + 1)) - max 0 (-cellPosition m p)| else 0) +
        if δ = -1 then |max 0 (cellPosition m (p + 1)) - max 0 (cellPosition m p)| else 0 := by
    refine (abs_add_add_sub_add_add_le _ _ _ _ _ _).trans (le_of_eq ?_)
    rw [abs_ite_sub_ite, abs_ite_sub_ite, abs_ite_sub_ite]
  refine (sum_le_sum fun δ _ ↦ key δ).trans ?_
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [cellPosition_succ hm]
  have h := abs_tent_sub_add_le (cellPosition m p) (1 / m) (by positivity)
  have e : 2 * (1 / (m : ℝ)) = 2 / m := by ring
  linarith

/-- **The step from the last site of a cell to the first site of the next** moves the hats by
at most `2 / m` in total. -/
theorem sum_abs_cellHat_wrap_sub_le {M m : ℕ} [NeZero M] (hm : 0 < m) (q : ZMod M) :
    ∑ j : ZMod M, |cellHat m (q + 1 - j) 0 - cellHat m (q - j) (m - 1)| ≤ 2 / m := by
  rw [Fintype.sum_equiv (Equiv.subLeft q)
    (fun j ↦ |cellHat m (q + 1 - j) 0 - cellHat m (q - j) (m - 1)|)
    (fun δ ↦ |cellHat m (δ + 1) 0 - cellHat m δ (m - 1)|) (fun j ↦ by
      simp only [Equiv.subLeft_apply]
      congr 3
      ring)]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 / 2 - 1 / (2 * m) := ⟨_, rfl⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < 1 / (m : ℝ) := one_div_pos.2 hm'
  have hσ0 : 0 ≤ σ := by
    have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    rw [hσ]
    linarith
  have hσ1 : 1 - 2 * σ = 1 / m := by
    rw [hσ]
    field_simp
    ring
  have key (δ : ZMod M) : |cellHat m (δ + 1) 0 - cellHat m δ (m - 1)| ≤
      (if δ = -1 then 1 / (m : ℝ) else 0) + if δ = 0 then 1 / (m : ℝ) else 0 := by
    have c1 : (δ + 1 = 0) ↔ δ = -1 := add_eq_zero_iff_eq_neg
    have c2 : (δ + 1 = 1) ↔ δ = 0 := add_eq_right
    simp only [cellHat, cellPosition_zero hm, cellPosition_pred hm, ← hσ, c1, c2, neg_neg,
      abs_neg, abs_of_nonneg hσ0, max_eq_right hσ0, max_eq_left (neg_nonpos.2 hσ0), ite_self,
      add_zero]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  refine (sum_le_sum fun δ _ ↦ key δ).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

/-- **A hat vanishes beyond the neighbouring cells.** -/
theorem eq_of_cellHat_ne_zero {M m p : ℕ} {δ : ZMod M} (h : cellHat m δ p ≠ 0) :
    δ = 0 ∨ δ = 1 ∨ δ = -1 := by
  by_contra hc
  simp only [not_or] at hc
  exact h (by simp [cellHat, hc.1, hc.2.1, hc.2.2])

end Line


/-! ### One step along a coordinate of the fine torus -/

section Step

variable {ι : Type*} {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
theorem towerSize_eq_pow_mul {t : ℕ} (ht : t ≤ K) :
    towerSize L N K = L ^ (K - t) * towerSize L N t := by
  rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ht]

/-- **A step inside a cell**: if the site `x_μ` is not the last of its cell of level `t`
(`x_μ mod m + 1 < m`, `m = L^{K-t}`), `x + e_μ` has the same cell and the next position. -/
theorem towerIndex_add_single_of_lt [DecidableEq ι] {t : ℕ} (ht : t ≤ K)
    (x : ι → ZMod (towerSize L N K)) (μ : ι)
    (h : (x μ).val % L ^ (K - t) + 1 < L ^ (K - t)) :
    towerIndex L N K t (x + Pi.single μ 1) μ = towerIndex L N K t x μ ∧
      ((x + Pi.single μ 1 : ι → ZMod (towerSize L N K)) μ).val % L ^ (K - t) =
        (x μ).val % L ^ (K - t) + 1 := by
  have hM := towerSize_eq_pow_mul (L := L) (N := N) ht
  have hM' : 0 < towerSize L N t := towerSize_pos t
  obtain ⟨m, hm⟩ : ∃ m, m = L ^ (K - t) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (x μ).val := ⟨_, rfl⟩
  rw [← hm] at h hM ⊢
  rw [← ha] at h
  have haM : a < towerSize L N K := ha ▸ ZMod.val_lt (x μ)
  have hdm := Nat.div_add_mod a m
  have hq : a / m < towerSize L N t := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [hM] at haM
    linarith [mul_comm m (towerSize L N t)]
  have hq' : m * (a / m) ≤ m * (towerSize L N t - 1) := Nat.mul_le_mul_left _ (by omega)
  have hmM : m * (towerSize L N t - 1) + m = m * towerSize L N t := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right m hM')]
  have ha1 : a + 1 < towerSize L N K := by
    rw [hM]
    omega
  have hval : ((x + Pi.single μ 1 : ι → ZMod (towerSize L N K)) μ).val = a + 1 := by
    rw [Pi.add_apply, Pi.single_eq_same, ZMod.val_add_of_lt, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega), ← ha]
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ← ha]
    exact ha1
  have hmod : (a + 1) % m = a % m + 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt h]
  have hdiv : (a + 1) / m = a / m := by
    rw [Nat.add_div_eq_of_add_mod_lt (by rw [Nat.mod_eq_of_lt (show 1 < m by omega)]; omega),
      Nat.div_eq_of_lt (show 1 < m by omega), add_zero]
  refine ⟨?_, by rw [hval, hmod, ha]⟩
  simp only [towerIndex]
  rw [hval, ← ha, ← hm, hdiv]

/-- **A step out of a cell**: if the site `x_μ` is the last of its cell of level `t`, `x + e_μ`
is the first site of the next cell. -/
theorem towerIndex_add_single_of_not_lt [DecidableEq ι] {t : ℕ} (ht : t ≤ K)
    (x : ι → ZMod (towerSize L N K)) (μ : ι)
    (h : ¬ (x μ).val % L ^ (K - t) + 1 < L ^ (K - t)) :
    towerIndex L N K t (x + Pi.single μ 1) μ = towerIndex L N K t x μ + 1 ∧
      ((x + Pi.single μ 1 : ι → ZMod (towerSize L N K)) μ).val % L ^ (K - t) = 0 := by
  have hM := towerSize_eq_pow_mul (L := L) (N := N) ht
  have hM' : 0 < towerSize L N t := towerSize_pos t
  obtain ⟨m, hm⟩ : ∃ m, m = L ^ (K - t) := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ pow_pos (NeZero.pos L) _
  obtain ⟨a, ha⟩ : ∃ a, a = (x μ).val := ⟨_, rfl⟩
  rw [← hm] at h hM ⊢
  rw [← ha] at h
  have haM : a < towerSize L N K := ha ▸ ZMod.val_lt (x μ)
  have hlt := Nat.mod_lt a hm0
  have hdm := Nat.div_add_mod a m
  have hdvd : a + 1 = m * (a / m + 1) := by
    rw [Nat.mul_add, mul_one]
    omega
  have hval : ((x + Pi.single μ 1 : ι → ZMod (towerSize L N K)) μ).val =
      (a + 1) % towerSize L N K := by
    rw [Pi.add_apply, Pi.single_eq_same, ZMod.val_add, ZMod.val_one_eq_one_mod, ← ha,
      Nat.add_mod_mod]
  have hmod : ((a + 1) % towerSize L N K) % m = 0 := by
    rw [Nat.mod_mod_of_dvd _ (hM ▸ Dvd.intro _ rfl), hdvd, Nat.mul_mod_right]
  refine ⟨?_, by rw [hval, hmod]⟩
  simp only [towerIndex]
  rw [hval, ← ha, ← hm]
  rcases Nat.lt_or_ge (a + 1) (towerSize L N K) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, hdvd, Nat.mul_div_cancel_left _ hm0]
    push_cast
    ring
  · have h2 : a + 1 = towerSize L N K := by omega
    rw [h2, Nat.mod_self, Nat.zero_div, Nat.cast_zero]
    have h3 : a / m + 1 = towerSize L N t := by
      have := hdvd.symm.trans (h2.trans hM)
      exact Nat.eq_of_mul_eq_mul_left hm0 this
    have h4 : ((a / m : ℕ) : ZMod (towerSize L N t)) + 1 = ((a / m + 1 : ℕ) : ZMod _) := by
      push_cast
      ring
    rw [h4, h3, ZMod.natCast_self]

end Step

/-! ### The hats of the cells -/

section Hat

variable {ι : Type*} [Fintype ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The hat of the cell `c` of level `t`** on the fine torus of the tower (rs21 (6.1)):
`χ_c(x) = ∏_ν cellHat m (x^{(t)}_ν - c_ν) (x_ν mod m)`, `m = L^{K-t}`, `x^{(t)}` the cell of `x`. -/
noncomputable def towerHat (L N K t : ℕ) (c : ι → ZMod (towerSize L N t))
    (x : ι → ZMod (towerSize L N K)) : ℝ :=
  ∏ ν, cellHat (L ^ (K - t)) (towerIndex L N K t x ν - c ν) ((x ν).val % L ^ (K - t))

omit [NeZero N] in
theorem towerHat_nonneg {t : ℕ} (c : ι → ZMod (towerSize L N t))
    (x : ι → ZMod (towerSize L N K)) : 0 ≤ towerHat L N K t c x :=
  prod_nonneg fun _ _ ↦ cellHat_nonneg (Nat.mod_lt _ (pow_pos (NeZero.pos L) _)) _

/-- **The hats of the cells are a partition of unity.** -/
theorem sum_towerHat [DecidableEq ι] {t : ℕ} (x : ι → ZMod (towerSize L N K)) :
    ∑ c, towerHat L N K t c x = 1 := by
  have : NeZero (towerSize L N t) := ⟨(towerSize_pos t).ne'⟩
  unfold towerHat
  rw [← Fintype.prod_sum (fun ν (j : ZMod (towerSize L N t)) ↦
    cellHat (L ^ (K - t)) (towerIndex L N K t x ν - j) ((x ν).val % L ^ (K - t)))]
  exact prod_eq_one fun ν _ ↦ sum_cellHat _ _ _

/-- **The hats are at most `1`.** -/
theorem towerHat_le_one {t : ℕ} (c : ι → ZMod (towerSize L N t))
    (x : ι → ZMod (towerSize L N K)) : towerHat L N K t c x ≤ 1 := by
  classical
  exact (single_le_sum (fun c _ ↦ towerHat_nonneg c x) (mem_univ c)).trans_eq (sum_towerHat x)

omit [NeZero L] [NeZero N] in
/-- **The hat of `c` vanishes beyond the neighbouring cells** of `c`. -/
theorem towerHat_ne_zero_imp {t : ℕ} {c : ι → ZMod (towerSize L N t)}
    {x : ι → ZMod (towerSize L N K)} (h : towerHat L N K t c x ≠ 0) (ν : ι) :
    towerIndex L N K t x ν - c ν = 0 ∨ towerIndex L N K t x ν - c ν = 1 ∨
      towerIndex L N K t x ν - c ν = -1 :=
  eq_of_cellHat_ne_zero ((prod_ne_zero_iff.1 h) ν (mem_univ ν))

/-- **The hats move by at most `2 / m` in total along a bond** (rs21 (6.1)):
`∑_c |χ_c(x + e_μ) - χ_c(x)| ≤ 2 / m`, `m = L^{K-t}`. Only the factor `μ` changes; the other
factors sum to `1`. -/
theorem sum_abs_towerHat_add_single_sub_le [DecidableEq ι] {t : ℕ} (ht : t ≤ K)
    (x : ι → ZMod (towerSize L N K)) (μ : ι) :
    ∑ c, |towerHat L N K t c (x + Pi.single μ 1) - towerHat L N K t c x| ≤
      2 / (L : ℝ) ^ (K - t) := by
  have : NeZero (towerSize L N t) := ⟨(towerSize_pos t).ne'⟩
  obtain ⟨m, hm⟩ : ∃ m, m = L ^ (K - t) := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ pow_pos (NeZero.pos L) _
  set g : ι → ZMod (towerSize L N t) → ℝ := fun ν j ↦
    cellHat m (towerIndex L N K t x ν - j) ((x ν).val % m) with hg
  set g' : ι → ZMod (towerSize L N t) → ℝ := fun ν j ↦
    cellHat m (towerIndex L N K t (x + Pi.single μ 1) ν - j)
      (((x + Pi.single μ 1 : ι → ZMod (towerSize L N K)) ν).val % m) with hg'
  have hgg (ν : ι) (hν : ν ≠ μ) : g' ν = g ν := by
    funext j
    have e : (x + Pi.single μ 1 : ι → ZMod (towerSize L N K)) ν = x ν := by
      simp [Pi.single_eq_of_ne hν]
    simp only [hg, hg', towerIndex, e]
  set h : ι → ZMod (towerSize L N t) → ℝ := fun ν j ↦ if ν = μ then |g' μ j - g μ j| else g ν j
    with hh
  have hprod (c : ι → ZMod (towerSize L N t)) :
      |towerHat L N K t c (x + Pi.single μ 1) - towerHat L N K t c x| = ∏ ν, h ν (c ν) := by
    have e1 : towerHat L N K t c (x + Pi.single μ 1) = ∏ ν, g' ν (c ν) := by
      simp only [towerHat, hg', hm]
    have e2 : towerHat L N K t c x = ∏ ν, g ν (c ν) := by simp only [towerHat, hg, hm]
    have hP : ∏ ν ∈ univ.erase μ, g' ν (c ν) = ∏ ν ∈ univ.erase μ, g ν (c ν) :=
      prod_congr rfl fun ν hν ↦ by rw [hgg ν (ne_of_mem_erase hν)]
    have hH : ∏ ν ∈ univ.erase μ, h ν (c ν) = ∏ ν ∈ univ.erase μ, g ν (c ν) :=
      prod_congr rfl fun ν hν ↦ by simp only [hh, ne_of_mem_erase hν, ↓reduceIte]
    have h0 : 0 ≤ ∏ ν ∈ univ.erase μ, g ν (c ν) :=
      prod_nonneg fun ν _ ↦ cellHat_nonneg (Nat.mod_lt _ hm0) _
    rw [e1, e2, ← mul_prod_erase univ _ (mem_univ μ), ← mul_prod_erase univ _ (mem_univ μ),
      ← mul_prod_erase univ _ (mem_univ μ), hP, hH, ← sub_mul, abs_mul, abs_of_nonneg h0]
    simp only [hh, ↓reduceIte]
  rw [Finset.sum_congr rfl fun c _ ↦ hprod c, ← Fintype.prod_sum h,
    ← mul_prod_erase univ _ (mem_univ μ)]
  have hrest : ∏ ν ∈ univ.erase μ, ∑ j, h ν j = 1 :=
    prod_eq_one fun ν hν ↦ by
      simp only [hh, ne_of_mem_erase hν, ↓reduceIte, hg]
      exact sum_cellHat _ _ _
  rw [hrest, mul_one]
  simp only [hh, ↓reduceIte, hg, hg']
  have hm' : ((L : ℝ) ^ (K - t)) = (m : ℝ) := by rw [hm]; push_cast; rfl
  rw [hm']
  by_cases hlt : (x μ).val % m + 1 < m
  · obtain ⟨h1, h2⟩ := towerIndex_add_single_of_lt ht x μ (hm ▸ hlt)
    rw [← hm] at h2
    rw [h1, h2]
    exact sum_abs_cellHat_succ_sub_le hm0 _ _
  · obtain ⟨h1, h2⟩ := towerIndex_add_single_of_not_lt ht x μ (hm ▸ hlt)
    have hp : (x μ).val % m = m - 1 := by
      have := Nat.mod_lt (x μ).val hm0
      omega
    rw [← hm] at h2
    rw [h1, h2, hp]
    exact sum_abs_cellHat_wrap_sub_le hm0 _

end Hat


/-! ### The cubes of `3^d` cells around a cell -/

section Cube

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]

omit [Fintype ι] [LinearOrder ι] [NeZero M] in
theorem val_add_one_lt_three (h3 : 3 ≤ M) {δ : ZMod M} (h : δ = 0 ∨ δ = 1 ∨ δ = -1) :
    (δ + 1).val < 3 := by
  have : NeZero M := ⟨by omega⟩
  rcases h with rfl | rfl | rfl
  · rw [zero_add, ZMod.val_one'' (by omega)]
    omega
  · rw [show (1 + 1 : ZMod M) = ((2 : ℕ) : ZMod M) by push_cast; ring,
      ZMod.val_natCast_of_lt (by omega)]
    omega
  · rw [neg_add_cancel, ZMod.val_zero]
    omega

/-- **The cube `c - 1 + [0, 3)^ι` of `c`** contains the cells within one step of `c` in every
coordinate. -/
theorem mem_torusBox_sub_one_of (h3 : 3 ≤ M) {z c : ι → ZMod M}
    (h : ∀ ν, z ν - c ν = 0 ∨ z ν - c ν = 1 ∨ z ν - c ν = -1) : z ∈ torusBox (c - 1) 3 := by
  rw [mem_torusBox]
  intro ν
  rw [ZMod.torusLift_apply, Pi.sub_apply, Pi.sub_apply, Pi.one_apply,
    show z ν - (c ν - 1) = z ν - c ν + 1 by ring]
  exact_mod_cast val_add_one_lt_three h3 (h ν)

/-- **Every cell lies in exactly `3^d` cubes** `c - 1 + [0, 3)^ι`. -/
theorem card_filter_mem_torusBox_sub_one (h3 : 3 ≤ M) (z : ι → ZMod M) :
    (univ.filter fun c : ι → ZMod M ↦ z ∈ torusBox (c - 1) 3).card = 3 ^ Fintype.card ι := by
  rw [← card_torusBox (n := 3) h3 (0 : ι → ZMod M)]
  refine card_bij (fun c _ ↦ z - c + 1) (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_)
    (fun y hy ↦ ⟨z + 1 - y, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and, mem_torusBox] at hc ⊢
    intro ν
    rw [sub_zero, show z - c + 1 = z - (c - 1) by abel]
    exact hc ν
  · simpa using h
  · simp only [mem_filter, mem_univ, true_and, mem_torusBox] at hy ⊢
    intro ν
    rw [show z - (z + 1 - y - 1) = y - 0 by abel]
    exact hy ν
  · abel

/-- **A sum over the cubes** `c - 1 + [0, 3)^ι` counts each cell `3^d` times: for any map `π`
to the cells, `∑_c ∑_{a, π a ∈ c - 1 + [0, 3)^ι} f a = 3^d ∑_a f a`. -/
theorem sum_sum_filter_mem_torusBox_sub_one {α : Type*} [Fintype α] (h3 : 3 ≤ M)
    (π : α → ι → ZMod M) (f : α → ℝ) :
    ∑ c : ι → ZMod M, ∑ a ∈ univ.filter (fun a ↦ π a ∈ torusBox (c - 1) 3), f a =
      3 ^ Fintype.card ι * ∑ a, f a := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_filter, sum_const, card_filter_mem_torusBox_sub_one h3, nsmul_eq_mul]
  push_cast
  ring

end Cube

/-! ### The cubes around the supports of the hats -/

section HatCube

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
theorem cellHat_one_pred {M m : ℕ} (hM : 3 ≤ M) (hm : 0 < m) :
    cellHat (M := M) m 1 (m - 1) = 0 := by
  have : NeZero M := ⟨by omega⟩
  have h10 : (1 : ZMod M) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
    omega
  have : Fact (2 < M) := ⟨by omega⟩
  have h1n : (1 : ZMod M) ≠ -1 := fun h ↦ ZMod.neg_one_ne_one h.symm
  have hσ : 0 ≤ 1 / 2 - 1 / (2 * (m : ℝ)) := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  simp only [cellHat, h10, h1n, ↓reduceIte, cellPosition_pred hm, zero_add, add_zero]
  exact max_eq_left (by linarith)

omit [Fintype ι] [LinearOrder ι] in
theorem cellHat_neg_one_zero {M m : ℕ} (hM : 3 ≤ M) (hm : 0 < m) :
    cellHat (M := M) m (-1) 0 = 0 := by
  have : NeZero M := ⟨by omega⟩
  have : Fact (2 < M) := ⟨by omega⟩
  have h10 : (-1 : ZMod M) ≠ 0 := neg_ne_zero.2 (by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
    omega)
  have hσ : 0 ≤ 1 / 2 - 1 / (2 * (m : ℝ)) := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  simp only [cellHat, h10, ZMod.neg_one_ne_one, ↓reduceIte, cellPosition_zero hm, zero_add]
  exact max_eq_left (by linarith)


/-- **The support of a hat lies in the cube of its cell**: `χ_c(x) ≠ 0` puts the cell of `x` in
`c - 1 + [0, 3)^ι`. -/
theorem towerHat_ne_zero_mem_torusBox {t : ℕ} (h3 : 3 ≤ towerSize L N t)
    {c : ι → ZMod (towerSize L N t)} {x : ι → ZMod (towerSize L N K)}
    (h : towerHat L N K t c x ≠ 0) : towerIndex L N K t x ∈ torusBox (c - 1) 3 :=
  have : NeZero (towerSize L N t) := ⟨by omega⟩
  mem_torusBox_sub_one_of h3 (towerHat_ne_zero_imp h)

/-- **The bonds out of the support of a hat stay in the cube of its cell**: `χ_c(x) ≠ 0` puts the
cell of `x + e_μ` in `c - 1 + [0, 3)^ι`. -/
theorem towerHat_ne_zero_mem_torusBox_add_single {t : ℕ} (ht : t ≤ K)
    (h3 : 3 ≤ towerSize L N t) {c : ι → ZMod (towerSize L N t)}
    {x : ι → ZMod (towerSize L N K)} (h : towerHat L N K t c x ≠ 0) (μ : ι) :
    towerIndex L N K t (x + Pi.single μ 1) ∈ torusBox (c - 1) 3 := by
  have : NeZero (towerSize L N t) := ⟨by omega⟩
  have hm0 : 0 < L ^ (K - t) := pow_pos (NeZero.pos L) _
  refine mem_torusBox_sub_one_of h3 fun ν ↦ ?_
  by_cases hν : ν = μ
  · subst hν
    by_cases hlt : (x ν).val % L ^ (K - t) + 1 < L ^ (K - t)
    · rw [(towerIndex_add_single_of_lt ht x ν hlt).1]
      exact towerHat_ne_zero_imp h ν
    · rw [(towerIndex_add_single_of_not_lt ht x ν hlt).1]
      have hp : (x ν).val % L ^ (K - t) = L ^ (K - t) - 1 := by
        have := Nat.mod_lt (x ν).val hm0
        omega
      have hf := (prod_ne_zero_iff.1 h) ν (mem_univ ν)
      rw [hp] at hf
      rcases eq_of_cellHat_ne_zero hf with h0 | h1 | h2
      · right; left
        rw [show towerIndex L N K t x ν + 1 - c ν = towerIndex L N K t x ν - c ν + 1 by ring, h0,
          zero_add]
      · exact absurd (h1 ▸ cellHat_one_pred h3 hm0) hf
      · left
        rw [show towerIndex L N K t x ν + 1 - c ν = towerIndex L N K t x ν - c ν + 1 by ring, h2,
          neg_add_cancel]
  · have e : towerIndex L N K t (x + Pi.single μ 1) ν = towerIndex L N K t x ν := by
      simp [towerIndex, Pi.single_eq_of_ne hν]
    rw [e]
    exact towerHat_ne_zero_imp h ν

/-- **The bonds into the support of a hat start in the cube of its cell**: `χ_c(x + e_μ) ≠ 0`
puts the cell of `x` in `c - 1 + [0, 3)^ι`. -/
theorem towerHat_add_single_ne_zero_mem_torusBox {t : ℕ} (ht : t ≤ K)
    (h3 : 3 ≤ towerSize L N t) {c : ι → ZMod (towerSize L N t)}
    {x : ι → ZMod (towerSize L N K)} (μ : ι) (h : towerHat L N K t c (x + Pi.single μ 1) ≠ 0) :
    towerIndex L N K t x ∈ torusBox (c - 1) 3 := by
  have : NeZero (towerSize L N t) := ⟨by omega⟩
  have hm0 : 0 < L ^ (K - t) := pow_pos (NeZero.pos L) _
  refine mem_torusBox_sub_one_of h3 fun ν ↦ ?_
  by_cases hν : ν = μ
  · subst hν
    by_cases hlt : (x ν).val % L ^ (K - t) + 1 < L ^ (K - t)
    · rw [← (towerIndex_add_single_of_lt ht x ν hlt).1]
      exact towerHat_ne_zero_imp h ν
    · obtain ⟨h1, h2⟩ := towerIndex_add_single_of_not_lt ht x ν hlt
      have hf := (prod_ne_zero_iff.1 h) ν (mem_univ ν)
      rw [h1, h2] at hf
      rcases eq_of_cellHat_ne_zero hf with h0 | h1' | h2'
      · right; right
        rw [show towerIndex L N K t x ν - c ν = towerIndex L N K t x ν + 1 - c ν - 1 by ring, h0,
          zero_sub]
      · left
        rw [show towerIndex L N K t x ν - c ν = towerIndex L N K t x ν + 1 - c ν - 1 by ring, h1',
          sub_self]
      · exact absurd (h2' ▸ cellHat_neg_one_zero h3 hm0) hf
  · have e : towerIndex L N K t (x + Pi.single μ 1) ν = towerIndex L N K t x ν := by
      simp [towerIndex, Pi.single_eq_of_ne hν]
    rw [← e]
    exact towerHat_ne_zero_imp h ν

end HatCube

end LatticeGauge
