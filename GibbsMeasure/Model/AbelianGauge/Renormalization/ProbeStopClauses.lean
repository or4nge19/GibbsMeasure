/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeSupportBox

/-!
# The stop clauses of the probe at the levels of the flow

P-c and P-d of eq:interacting-P-probe-gain (QED3.tex 31a47c5): the probe derivative at level `j`
(eq:interacting-probe-derivative, l.18246–18251, "Rescaling gives") and the smallness of the
rescaled connections (l.17926–17940, "all the rescaled connections `a(t)^{[j]}` belong to
`𝔛_j`").

WEAKER than the print, said first: both are REDUCTIONS on the two stop clauses of
eq:interacting-external-probe-bound (l.17253–17255), taken as PREMISES: the sup clause
`L^k |ĉ| ≤ C_β / e` and the first-difference clause `L^{2k} |Δ ĉ| ≤ C_β / e` (link variables at
scale `L^k`; the print bounds the SUM of the three norms of `|a(t)|_ext` by `C_β |t| / e`, so
each clause is implied); the polydisc `|t| < t_x^+` is written `|t| √h C_β < e_*^{3ε}` (at
`C_β = 0` the print's `t_x^+ = ∞`, l.17926); the step "Since `ε < 1/3`" (l.17938–17940) is proved
from `e_* ≤ 1` and `ε ≤ 1/2` (`e_* ≤ 1` follows from the printed `6 L e_*^ε ≤ 1`, l.17386); the
level probe is `B_j = P ĉ` read through `siteCast` with an abstract factor `P ≥ 1`,
`L^j P² = L^k` (at `P = L^{(k-j)/2}`: `one_le_rpow_sub_div_two`, `pow_mul_rpow_mul_rpow_eq`).

* `abs_mul_linkCongr_siteCast_sub_le`: the first differences of `P ĉ ∘ siteCast` are `P` times
  those of `ĉ`.
* `mul_pow_sq_mul_mul_le_of_stop`, `abs_mul_linkCongr_siteCast_sub_le_and_mul_le`: P-c, the
  premise `e_j (L^{2j} G_j) ≤ a_j² a_*^{-3/2} C_β` of the level sum at `G_j = P G_*`, from
  `L^{2k} G_* ≤ C_β / e`, `e_* = e √a_*` (eq:interacting-physical-scales l.17097–17099),
  `a_j L^{k-j} = a_*`, `e_j P = e_*`.
* `lt_rpow_neg_one_add_of_mul_le`: the stop smallness `L^k |t ĉ| < e_*^{-1+3ε}` (l.17932–17934).
* `mul_mul_lt_div_rpow`, `rpow_neg_one_add_two_mul_le`: the rescaled bound below
  `e_j^{-1+2ε}` and hence below `e_j^{-1+ε}` (`e_j = e_* / P`).
* `norm_mul_lt_rpow_and_level`: P-d at the stop and at the level `j`.
-/

@[expose] public section

noncomputable section

open LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

section Derivative

/-- **The first differences of the level probe** (QED3.tex 31a47c5 l.18246–18249, "Rescaling
gives"): for `a ≥ 0`, if every first difference of `c` is at most `G`, every first difference of
`l ↦ a c(l read through siteCast h)` is at most `a G`. -/
theorem abs_mul_linkCongr_siteCast_sub_le {ι : Type*} [DecidableEq ι] {N N' : ℕ} (h : N = N')
    (c : LatticeLink (ι → ZMod N') ι → ℝ) {G a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ (μ ν : ι) (x : ι → ZMod N'), |c ⟨x + Pi.single ν 1, μ⟩ - c ⟨x, μ⟩| ≤ G)
    (μ ν : ι) (x : ι → ZMod N) :
    |a * c (LatticeLink.congr (siteCast h) (Equiv.refl ι) ⟨x + Pi.single ν 1, μ⟩) -
        a * c (LatticeLink.congr (siteCast h) (Equiv.refl ι) ⟨x, μ⟩)| ≤ a * G := by
  subst h
  simp only [LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply]
  rw [← mul_sub, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (hc μ ν x) ha

/-- **The arithmetic of eq:interacting-probe-derivative** (QED3.tex 31a47c5 l.18246–18251): with
`e_j P = e_*`, `a_j L^i = a_*`, `e_* = e √a_*` and the stop clause `(L^j L^i)² G ≤ C_β / e`,
`e_j (L^j)² (P G) ≤ a_j² a_*^{-3/2} C_β` (both sides are `√a_* C_β L^{-2i}` at equality). -/
theorem mul_pow_sq_mul_mul_le_of_stop {L : ℝ} (hL : 0 < L) (i j : ℕ)
    {ej es aj as e Cβ G P : ℝ} (he : 0 < e) (has0 : 0 < as) (hP : ej * P = es)
    (haj : aj * L ^ i = as) (hes : es = e * √as) (hG : (L ^ j * L ^ i) ^ 2 * G ≤ Cβ / e) :
    ej * ((L ^ j) ^ 2 * (P * G)) ≤ aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ := by
  have hLi : 0 < L ^ i := pow_pos hL i
  have haj' : aj = as / L ^ i := by
    rw [eq_div_iff hLi.ne']
    exact haj
  have hsq : as ^ (-(3 / 2 : ℝ)) * as ^ 2 = √as := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add has0]
    norm_num
  have key : e * ((L ^ j * L ^ i) ^ 2 * G) ≤ Cβ := by
    have h1 := (le_div_iff₀ he).1 hG
    linarith
  calc ej * ((L ^ j) ^ 2 * (P * G)) = es * ((L ^ j) ^ 2 * G) := by
        rw [← hP]
        ring
    _ = √as * (e * ((L ^ j * L ^ i) ^ 2 * G)) / (L ^ i) ^ 2 := by
        rw [hes, mul_pow, eq_div_iff (pow_ne_zero 2 hLi.ne')]
        ring
    _ ≤ √as * Cβ / (L ^ i) ^ 2 := by gcongr
    _ = aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ := by
        rw [haj', div_pow, ← hsq]
        ring

/-- **P-c: eq:interacting-probe-derivative at level `j` from the stop clause** (QED3.tex
31a47c5 l.18246–18251), REDUCTION on the first-difference clause of
eq:interacting-external-probe-bound at the stop (l.17254, `L^{2k} |Δ ĉ| ≤ C_β / e` in link
variables, a PREMISE named first, here `L^{2k} G ≤ C_β / e` for a bound `G` of the first
differences of `ĉ`). For the level probe `B_j = P ĉ` read through `siteCast h`, with
`e_j P = e_*`, `a_j L^{k-j} = a_*` and `e_* = e √a_*` (eq:interacting-physical-scales
l.17097–17099): every first difference of `B_j` is at most `G_j = P G`, and
`e_j (L^{2j} G_j) ≤ a_j² a_*^{-3/2} C_β`. -/
theorem abs_mul_linkCongr_siteCast_sub_le_and_mul_le {ι : Type*} [DecidableEq ι] {N N' : ℕ}
    (h : N = N') (c : LatticeLink (ι → ZMod N') ι → ℝ) {L : ℕ} (hL : 0 < L) {j k : ℕ}
    (hjk : j ≤ k) {G e Cβ ej es aj as P : ℝ} (he : 0 < e) (has0 : 0 < as) (hP0 : 0 ≤ P)
    (hc : ∀ (μ ν : ι) (x : ι → ZMod N'), |c ⟨x + Pi.single ν 1, μ⟩ - c ⟨x, μ⟩| ≤ G)
    (hstop : ((L ^ k : ℕ) : ℝ) ^ 2 * G ≤ Cβ / e) (hP : ej * P = es)
    (haj : aj * (L : ℝ) ^ (k - j) = as) (hes : es = e * √as) :
    (∀ (μ ν : ι) (x : ι → ZMod N),
      |P * c (LatticeLink.congr (siteCast h) (Equiv.refl ι) ⟨x + Pi.single ν 1, μ⟩) -
        P * c (LatticeLink.congr (siteCast h) (Equiv.refl ι) ⟨x, μ⟩)| ≤ P * G) ∧
      ej * (((L ^ j : ℕ) : ℝ) ^ 2 * (P * G)) ≤ aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ := by
  refine ⟨abs_mul_linkCongr_siteCast_sub_le h c hP0 hc, ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
  rw [Nat.add_sub_cancel_left] at haj
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hcast : ((L ^ (j + i) : ℕ) : ℝ) = (L : ℝ) ^ j * (L : ℝ) ^ i := by
    push_cast
    ring
  rw [hcast] at hstop
  simpa only [Nat.cast_pow] using mul_pow_sq_mul_mul_le_of_stop hL' i j he has0 hP haj hes hstop

end Derivative

section Smallness

/-- **The stop smallness** (QED3.tex 31a47c5 l.17932–17934: "eq:interacting-external-probe-bound
and `e_* ≤ e √h` give `|a(t)|_ext < e_*^{-1+3ε}`"): if `x ≤ |t| C_β / e`, `|t| √h C_β < e_*^{3ε}`
and `e_* ≤ e √h`, then `x < e_*^{-1+3ε}`. -/
theorem lt_rpow_neg_one_add_of_mul_le {x tn Cβ e hh es ε : ℝ} (he : 0 < e) (hes0 : 0 < es)
    (hesh : es ≤ e * √hh) (htn : 0 ≤ tn) (hCβ : 0 ≤ Cβ) (hx : x ≤ tn * (Cβ / e))
    (ht : tn * (√hh * Cβ) < es ^ (3 * ε)) : x < es ^ (-1 + 3 * ε) := by
  have h1 : es / e ≤ √hh := (div_le_iff₀ he).2 (by linarith)
  have hx' : x * es ≤ tn * (√hh * Cβ) :=
    calc x * es ≤ tn * (Cβ / e) * es := mul_le_mul_of_nonneg_right hx hes0.le
      _ = tn * Cβ * (es / e) := by ring
      _ ≤ tn * Cβ * √hh := mul_le_mul_of_nonneg_left h1 (mul_nonneg htn hCβ)
      _ = tn * (√hh * Cβ) := by ring
  have e1 : es ^ (-1 + 3 * ε) = es ^ (3 * ε) / es := by
    rw [Real.rpow_add hes0, Real.rpow_neg_one]
    ring
  rw [e1, lt_div_iff₀ hes0]
  linarith

/-- **The rescaled bound** (QED3.tex 31a47c5 l.17935–17940: "the rescaling multiplies the sup
norm by `L^{-i/2}` … while `e_j = L^{-i/2} e_*`. Since `ε < 1/3`, the rescaled bounds are strictly
below `e_j^{-1+2ε}`"), proved with `e_* ≤ 1` and `ε ≤ 1/2` in place of `ε < 1/3`: for `P ≥ 1` with
`L_j P² = L_k` and `L_k y < e_*^{-1+3ε}`, `L_j (P y) < (e_* / P)^{-1+2ε}`. -/
theorem mul_mul_lt_div_rpow {Lj Lk P es ε y : ℝ} (hP : 1 ≤ P) (hPP : Lj * P * P = Lk)
    (hy0 : 0 ≤ y) (hy : Lk * y < es ^ (-1 + 3 * ε)) (hes0 : 0 < es) (hes1 : es ≤ 1)
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hLk : 0 ≤ Lk) :
    Lj * (P * y) < (es / P) ^ (-1 + 2 * ε) := by
  have hP0 : 0 < P := by linarith
  have e1 : Lj * (P * y) = Lk * y / P := by
    rw [← hPP, eq_div_iff hP0.ne']
    ring
  have h1 : es ^ (-1 + 3 * ε) ≤ es ^ (-1 + 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith)
  have h3 : 1 ≤ P ^ (1 - 2 * ε) := Real.one_le_rpow hP (by linarith)
  have hneg : -(-1 + 2 * ε) = 1 - 2 * ε := by ring
  have h2 : (es / P) ^ (-1 + 2 * ε) = es ^ (-1 + 2 * ε) * P ^ (1 - 2 * ε) := by
    rw [Real.div_rpow hes0.le hP0.le, div_eq_mul_inv, ← Real.rpow_neg hP0.le, hneg]
  rw [e1, h2]
  calc Lk * y / P ≤ Lk * y := div_le_self (mul_nonneg hLk hy0) hP
    _ < es ^ (-1 + 3 * ε) := hy
    _ ≤ es ^ (-1 + 2 * ε) := h1
    _ ≤ es ^ (-1 + 2 * ε) * P ^ (1 - 2 * ε) :=
        le_mul_of_one_le_right (Real.rpow_nonneg hes0.le _) h3

/-- **`e_j^{-1+2ε} ≤ e_j^{-1+ε}`** for `0 < e_j ≤ 1` and `ε ≥ 0` (a smallness premise at the
exponent `-1 + 2ε` is the weaker one). -/
theorem rpow_neg_one_add_two_mul_le {x ε : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hε0 : 0 ≤ ε) :
    x ^ (-1 + 2 * ε) ≤ x ^ (-1 + ε) :=
  Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)

/-- **P-d: the smallness of the rescaled connections** (QED3.tex 31a47c5 l.17926–17940), REDUCTION
on the sup clause of eq:interacting-external-probe-bound at the stop (l.17254, `L^k |ĉ| ≤ C_β / e`
in link variables, a PREMISE named first). WEAKER than the print, said first: the sup clause only of
'a(t)^{[j]} belong to 𝔛_j' (l.17929–17930); the first-difference and Hölder clauses are not stated;
the polydisc is `|t| √h C_β < e_*^{3ε}`; `e_* ≤ 1` and `ε ≤ 1/2` replace `ε < 1/3`; the level probe
`P ĉ ∘ siteCast` has an abstract factor `P ≥ 1` with `L_j P² = L_k`. With `e_* ≤ e √h`:
`L_k |t ĉ| < e_*^{-1+3ε}` on every stop link and `L_j |t P ĉ(·)| < (e_* / P)^{-1+2ε}` on every level
link (`e_j = e_* / P`). -/
theorem norm_mul_lt_rpow_and_level {ι : Type*} {N N' : ℕ} (h : N = N')
    (c : LatticeLink (ι → ZMod N') ι → ℝ) {Lj Lk P e Cβ hh es ε : ℝ} (hLk : 0 ≤ Lk)
    (he : 0 < e) (hes0 : 0 < es) (hes1 : es ≤ 1) (hesh : es ≤ e * √hh) (hCβ : 0 ≤ Cβ)
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hP : 1 ≤ P) (hPP : Lj * P * P = Lk)
    (hsup : ∀ l, Lk * |c l| ≤ Cβ / e) (t : ℂ) (ht : ‖t‖ * (√hh * Cβ) < es ^ (3 * ε)) :
    (∀ l, Lk * ‖t * (c l : ℂ)‖ < es ^ (-1 + 3 * ε)) ∧
      ∀ l : LatticeLink (ι → ZMod N) ι,
        Lj * ‖t * ((P * c (LatticeLink.congr (siteCast h) (Equiv.refl ι) l) : ℝ) : ℂ)‖ <
          (es / P) ^ (-1 + 2 * ε) := by
  have hstop : ∀ l, Lk * ‖t * (c l : ℂ)‖ < es ^ (-1 + 3 * ε) := fun l ↦ by
    refine lt_rpow_neg_one_add_of_mul_le he hes0 hesh (norm_nonneg t) hCβ ?_ ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc Lk * (‖t‖ * |c l|) = ‖t‖ * (Lk * |c l|) := by ring
      _ ≤ ‖t‖ * (Cβ / e) := mul_le_mul_of_nonneg_left (hsup l) (norm_nonneg t)
  refine ⟨hstop, fun l ↦ ?_⟩
  have hP0 : 0 ≤ P := by linarith
  have hy := hstop (LatticeLink.congr (siteCast h) (Equiv.refl ι) l)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hy
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0]
  have e : ∀ a b : ℝ, Lj * (a * (P * b)) = Lj * (P * (a * b)) := fun a b ↦ by ring
  rw [e]
  exact mul_mul_lt_div_rpow hP hPP (mul_nonneg (norm_nonneg t) (abs_nonneg _)) hy hes0 hes1 hε0
    hε2 hLk

/-- **The level factor is at least one**: `L^{(k-j)/2} ≥ 1` for `L ≥ 1`, `j ≤ k`. -/
theorem one_le_rpow_sub_div_two {L : ℝ} (hL : 1 ≤ L) {j k : ℕ} (hjk : j ≤ k) :
    1 ≤ L ^ (((k : ℝ) - j) / 2) := by
  have h : (j : ℝ) ≤ k := by exact_mod_cast hjk
  exact Real.one_le_rpow hL (by linarith)

/-- **`L^j P² = L^k` at `P = L^{(k-j)/2}`** (the level unit is `L^j` fine sites,
eq:interacting-physical-scales l.17097–17099). -/
theorem pow_mul_rpow_mul_rpow_eq {L : ℝ} (hL : 0 < L) (j k : ℕ) :
    L ^ j * L ^ (((k : ℝ) - j) / 2) * L ^ (((k : ℝ) - j) / 2) = L ^ k := by
  rw [mul_assoc, ← Real.rpow_add hL, ← Real.rpow_natCast, ← Real.rpow_natCast L k,
    ← Real.rpow_add hL]
  congr 1
  ring

end Smallness

end AbelianGauge
