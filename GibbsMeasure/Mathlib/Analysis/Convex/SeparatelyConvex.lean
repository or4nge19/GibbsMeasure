/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Limits per volume of separately convex functions on boxes

Let `u` be a real function of `d` positive integer sides `n = (n₁, …, n_d) ≥ a`. Suppose that in
each side, with the others fixed, `u` is convex (`IsSeparatelyConvexOn`, three-point form) and
`u(s)/s` is non-increasing (`HasAntitoneRatioOn`). Then the quantity per volume
`u(n) / (n₁ ⋯ n_d)` is non-increasing in each side (`div_prod_le_div_prod`), bounded below
(`exists_le_div_prod`), and converges to its finite infimum as all sides tend to infinity in any
manner (`tendsto_div_prod_add_atTop`).

This is the existence of the pressure of a model whose partition functions are traces of powers
of a positive operator in every direction, `Z(n) = Tr T^{n_μ}` with `T` depending on the
transverse sides: `log Tr T^s` is convex in `s` and `(log Tr T^s)/s` non-increasing (the Schatten
norms decrease). No a priori lower bound on the pressure is needed: it follows from convexity
and the ratio bound, by extrapolating in one side from two fixed values and bounding the term
with a negative coefficient by the ratio bound in the remaining sides.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Lemma 8.8,
  Proposition 8.9 (= [LP] Proposition 4.4, first part, for the current source `LPM1`).
* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions* (paper host,
  `VTM1`): Proposition 3.1, (29)–(30) (`div_prod_le_div_prod`,
  `sub_le_mul_of_isSeparatelyConvexOn`).
-/

@[expose] public section

open Filter Topology

variable {d : ℕ}

/-- **Separate convexity on a box**, in three-point form: in each side `i`, for
`a i ≤ p ≤ m ≤ q`, `(q - p) u(m) ≤ (q - m) u(p) + (m - p) u(q)`. -/
def IsSeparatelyConvexOn (u : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) : Prop :=
  ∀ n, a ≤ n → ∀ i p m q, a i ≤ p → p ≤ m → m ≤ q →
    ((q : ℝ) - p) * u (Function.update n i m) ≤
      ((q : ℝ) - m) * u (Function.update n i p) + ((m : ℝ) - p) * u (Function.update n i q)

/-- **The ratio `u(s)/s` is non-increasing in each side** on the box `n ≥ a`:
`p u(q) ≤ q u(p)` for `a i ≤ p ≤ q`. -/
def HasAntitoneRatioOn (u : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) : Prop :=
  ∀ n, a ≤ n → ∀ i p q, a i ≤ p → p ≤ q →
    (p : ℝ) * u (Function.update n i q) ≤ q * u (Function.update n i p)

namespace SeparatelyConvex

theorem prod_update_eq (n : Fin d → ℕ) (i : Fin d) (q : ℕ) :
    ∏ j, ((Function.update n i q j : ℕ) : ℝ) =
      q * ∏ j ∈ Finset.univ \ {i}, (n j : ℝ) := by
  rw [show (fun j ↦ ((Function.update n i q j : ℕ) : ℝ)) =
    Function.update (fun j ↦ (n j : ℝ)) i (q : ℝ) by
      ext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]]
  exact Finset.prod_update_of_mem (Finset.mem_univ i) _ _

/-- One side at a time: the quantity per volume does not increase with the side `i`. -/
theorem div_prod_update_le {u : (Fin d → ℕ) → ℝ} {a : Fin d → ℕ} (ha : ∀ i, 0 < a i)
    (hr : HasAntitoneRatioOn u a) {n : Fin d → ℕ} (hn : a ≤ n) (i : Fin d) {q : ℕ}
    (hq : n i ≤ q) :
    u (Function.update n i q) / ∏ j, ((Function.update n i q j : ℕ) : ℝ) ≤
      u n / ∏ j, (n j : ℝ) := by
  have hP : 0 < ∏ j ∈ Finset.univ \ {i}, (n j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.2 ((ha j).trans_le (hn j))
  have hp : (0 : ℝ) < n i := Nat.cast_pos.2 ((ha i).trans_le (hn i))
  have hq' : (0 : ℝ) < q := hp.trans_le (Nat.cast_le.2 hq)
  have h := hr n hn i (n i) q (hn i) hq
  rw [Function.update_eq_self] at h
  conv_rhs => rw [← Function.update_eq_self i n, prod_update_eq, Function.update_eq_self]
  rw [prod_update_eq, div_le_div_iff₀ (mul_pos hq' hP) (mul_pos hp hP)]
  calc u (Function.update n i q) * ((n i : ℝ) * ∏ j ∈ Finset.univ \ {i}, (n j : ℝ))
      = ((n i : ℝ) * u (Function.update n i q)) * ∏ j ∈ Finset.univ \ {i}, (n j : ℝ) := by ring
    _ ≤ ((q : ℝ) * u n) * ∏ j ∈ Finset.univ \ {i}, (n j : ℝ) :=
        mul_le_mul_of_nonneg_right h hP.le
    _ = u n * ((q : ℝ) * ∏ j ∈ Finset.univ \ {i}, (n j : ℝ)) := by ring

end SeparatelyConvex

open SeparatelyConvex

/-- **The quantity per volume is non-increasing in each side** ([M] Lemma 8.8, Proposition 8.9):
`n ≤ n'` (sidewise, both in the box) gives `u(n')/∏ n' ≤ u(n)/∏ n`. -/
theorem div_prod_le_div_prod {u : (Fin d → ℕ) → ℝ} {a : Fin d → ℕ} (ha : ∀ i, 0 < a i)
    (hr : HasAntitoneRatioOn u a) {n n' : Fin d → ℕ} (hn : a ≤ n) (hnn' : n ≤ n') :
    u n' / ∏ i, (n' i : ℝ) ≤ u n / ∏ i, (n i : ℝ) := by
  set g : ℕ → Fin d → ℕ := fun k i ↦ if (i : ℕ) < k then n' i else n i with hg
  have hga : ∀ k, a ≤ g k := fun k i ↦ by
    simp only [hg]
    split_ifs
    · exact (hn i).trans (hnn' i)
    · exact hn i
  have hstep : ∀ k, u (g (k + 1)) / ∏ i, (g (k + 1) i : ℝ) ≤ u (g k) / ∏ i, (g k i : ℝ) := by
    intro k
    by_cases hk : k < d
    · have heq : g (k + 1) = Function.update (g k) ⟨k, hk⟩ (n' ⟨k, hk⟩) := by
        ext i
        simp only [hg, Function.update_apply, Fin.ext_iff]
        by_cases hik : (i : ℕ) = k
        · simp [show i = ⟨k, hk⟩ from Fin.ext hik]
        · have : ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) := by omega
          simp [this, hik]
      rw [heq]
      exact div_prod_update_le ha hr (hga k) _ (by simp [hg, hnn' ⟨k, hk⟩])
    · have heq : g (k + 1) = g k := by
        ext i
        have h1 : (i : ℕ) < k + 1 := by omega
        have h2 : (i : ℕ) < k := by omega
        simp [hg, h1, h2]
      rw [heq]
  have hchain : ∀ k, u (g k) / ∏ i, (g k i : ℝ) ≤ u n / ∏ i, (n i : ℝ) := by
    intro k
    induction k with
    | zero => simp [hg]
    | succ k ih => exact (hstep k).trans ih
  have hgd : g d = n' := by
    ext i
    simp [hg, i.2]
  simpa [hgd] using hchain d

/-- **The quantity per volume is bounded below** ([M] Lemma 8.8). In the first side, convexity
extrapolates `u(s, n')` from the sides `a₀` and `a₀ + 1`:
`u(s, n') ≥ (s - a₀) u(a₀ + 1, n') - (s - a₀ - 1) u(a₀, n')`; the first term is bounded below by
induction on the dimension, and the second, with its negative coefficient, by the ratio bound in
the remaining sides. -/
theorem exists_le_div_prod : ∀ {d : ℕ} {u : (Fin d → ℕ) → ℝ} {a : Fin d → ℕ},
    (∀ i, 0 < a i) → IsSeparatelyConvexOn u a → HasAntitoneRatioOn u a →
      ∃ C, ∀ n, a ≤ n → C ≤ u n / ∏ i, (n i : ℝ)
  | 0, u, a, _, _, _ => ⟨u a, fun n _ ↦ by
      rw [Subsingleton.elim n a]
      simp⟩
  | d + 1, u, a, ha, hc, hr => by
    set a₀ := a 0
    set a' : Fin d → ℕ := Fin.tail a
    have ha' : a = Fin.cons a₀ a' := (Fin.cons_self_tail a).symm
    -- the sections in the first side
    set v : ℕ → (Fin d → ℕ) → ℝ := fun s n' ↦ u (Fin.cons s n') with hv
    have hle : ∀ s n', a₀ ≤ s → a' ≤ n' → a ≤ Fin.cons s n' := fun s n' hs hn' ↦ by
      rw [ha']
      exact Fin.cons_le_cons.2 ⟨hs, hn'⟩
    have hcv : ∀ s, a₀ ≤ s → IsSeparatelyConvexOn (v s) a' :=
      fun s hs n' hn' i p m q hp hpm hmq ↦ by
        simpa only [hv, Fin.cons_update] using hc _ (hle s n' hs hn') i.succ p m q hp hpm hmq
    have hrv : ∀ s, a₀ ≤ s → HasAntitoneRatioOn (v s) a' := fun s hs n' hn' i p q hp hpq ↦ by
      simpa only [hv, Fin.cons_update] using hr _ (hle s n' hs hn') i.succ p q hp hpq
    have ha'pos : ∀ i, 0 < a' i := fun i ↦ ha i.succ
    obtain ⟨C', hC'⟩ := exists_le_div_prod ha'pos (hcv (a₀ + 1) (by omega))
      (hrv (a₀ + 1) (by omega))
    set D := v a₀ a' / ∏ i, (a' i : ℝ) with hD
    have hDv : ∀ n', a' ≤ n' → v a₀ n' / ∏ i, (n' i : ℝ) ≤ D := fun n' hn' ↦
      div_prod_le_div_prod ha'pos (hrv a₀ le_rfl) le_rfl hn'
    refine ⟨-|C'| - |D|, fun n hn ↦ ?_⟩
    -- reduce to a first side at least `a₀ + 1`
    set s := max (n 0) (a₀ + 1) with hs
    have hnn : n ≤ Function.update n 0 s := fun i ↦ by
      by_cases hi : i = 0
      · subst hi; simp [hs]
      · simp [hi]
    refine le_trans ?_ (div_prod_le_div_prod ha hr hn hnn)
    set n' : Fin d → ℕ := Fin.tail n with hn'def
    have hn' : a' ≤ n' := fun i ↦ hn i.succ
    have hcons : Function.update n 0 s = Fin.cons s n' := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp [hn'def, Fin.tail]
    rw [hcons]
    have hP : 0 < ∏ i, (n' i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.2 ((ha'pos i).trans_le (hn' i))
    have hs₀ : (a₀ : ℝ) + 1 ≤ s := by
      rw [hs]; exact_mod_cast le_max_right _ _
    have hspos : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs₀
    -- convexity in the first side at `a₀ ≤ a₀ + 1 ≤ s`
    have hconv := hc (Fin.cons s n') (hle s n' (by omega) hn') 0 a₀ (a₀ + 1) s le_rfl
      (by omega) (by rw [hs]; exact le_max_right _ _)
    simp only [Fin.update_cons_zero] at hconv
    push_cast at hconv
    have hb := hC' n' hn'
    have hd := hDv n' hn'
    rw [le_div_iff₀ hP] at hb
    rw [div_le_iff₀ hP] at hd
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [le_div_iff₀ (mul_pos hspos hP)]
    have hα : 0 ≤ (s : ℝ) - a₀ := by linarith
    have hβ : 0 ≤ (s : ℝ) - (a₀ + 1) := by linarith
    have hv1 : u (Fin.cons s n') ≥ ((s : ℝ) - a₀) * v (a₀ + 1) n' -
        ((s : ℝ) - (a₀ + 1)) * v a₀ n' := by
      simp only [hv]
      linarith
    have key : ((s : ℝ) - a₀) * v (a₀ + 1) n' - ((s : ℝ) - (a₀ + 1)) * v a₀ n' ≥
        (-|C'| - |D|) * (s * ∏ i, (n' i : ℝ)) := by
      have h1 : ((s : ℝ) - a₀) * v (a₀ + 1) n' ≥ ((s : ℝ) - a₀) * (C' * ∏ i, (n' i : ℝ)) :=
        mul_le_mul_of_nonneg_left hb hα
      have h2 : ((s : ℝ) - (a₀ + 1)) * v a₀ n' ≤ ((s : ℝ) - (a₀ + 1)) * (D * ∏ i, (n' i : ℝ)) :=
        mul_le_mul_of_nonneg_left hd hβ
      have h3 : ((s : ℝ) - a₀) * C' ≥ -|C'| * s := by
        have : ((s : ℝ) - a₀) ≤ s := by linarith [(Nat.cast_nonneg a₀ : (0 : ℝ) ≤ a₀)]
        nlinarith [abs_nonneg C', neg_abs_le C', le_abs_self C']
      have h4 : ((s : ℝ) - (a₀ + 1)) * D ≤ |D| * s := by
        have : ((s : ℝ) - (a₀ + 1)) ≤ s := by linarith [(Nat.cast_nonneg a₀ : (0 : ℝ) ≤ a₀)]
        nlinarith [abs_nonneg D, le_abs_self D, neg_abs_le D]
      nlinarith [hP]
    linarith

/-- **The limit per volume** ([M] Lemma 8.8): the quantity per volume converges to its finite
infimum as all sides tend to infinity in any manner. -/
theorem tendsto_div_prod_add_atTop {u : (Fin d → ℕ) → ℝ} {a : Fin d → ℕ} (ha : ∀ i, 0 < a i)
    (hc : IsSeparatelyConvexOn u a) (hr : HasAntitoneRatioOn u a) :
    Tendsto (fun k : Fin d → ℕ ↦ u (a + k) / ∏ i, ((a + k) i : ℝ)) atTop
      (𝓝 (⨅ k : Fin d → ℕ, u (a + k) / ∏ i, ((a + k) i : ℝ))) := by
  obtain ⟨C, hC⟩ := exists_le_div_prod ha hc hr
  refine tendsto_atTop_ciInf (fun k k' hkk' ↦ ?_) ⟨C, ?_⟩
  · exact div_prod_le_div_prod ha hr (fun i ↦ Nat.le_add_right _ _)
      (fun i ↦ Nat.add_le_add_left (hkk' i) _)
  · rintro _ ⟨k, rfl⟩
    exact hC _ (fun i ↦ Nat.le_add_right _ _)

/-- **The lower bound of a cubic quantity from two reference sizes** ([VT] Proposition 3.1,
(30)): for `u` on three sides, separately convex and with non-increasing ratios `u(s)/s` on the
box `n ≥ 1`, and integers `2 ≤ j ≤ r`,
`(j - 1)³ r³ u(1, 1, 1) - (r - 1)³ (j³ u(1, 1, 1) - u(j, j, j)) ≤ (j - 1)³ u(r, r, r)`.
Convexity in each side at `1 ≤ j ≤ r` extrapolates from `j` to `r` with the coefficient
`a = (r - 1)/(j - 1)`; the three subtracted terms are bounded by the ratio bound, which needs no
sign of `u`, and `a j - (a - 1) = r`. -/
theorem sub_le_mul_of_isSeparatelyConvexOn {u : (Fin 3 → ℕ) → ℝ}
    (hc : IsSeparatelyConvexOn u 1) (hr : HasAntitoneRatioOn u 1) {j r : ℕ} (hj : 2 ≤ j)
    (hjr : j ≤ r) :
    ((j : ℝ) - 1) ^ 3 * r ^ 3 * u ![1, 1, 1] -
        ((r : ℝ) - 1) ^ 3 * (j ^ 3 * u ![1, 1, 1] - u ![j, j, j]) ≤
      ((j : ℝ) - 1) ^ 3 * u ![r, r, r] := by
  have h1 : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → (1 : Fin 3 → ℕ) ≤ ![a, b, c] :=
    fun a b c ha hb hc i ↦ by fin_cases i <;> simpa
  have hr1 : 1 ≤ r := by omega
  have hj1 : 1 ≤ j := by omega
  -- convexity in the three sides
  have c1 := hc ![r, r, r] (h1 _ _ _ hr1 hr1 hr1) 0 1 j r le_rfl hj1 hjr
  have c2 := hc ![j, r, r] (h1 _ _ _ hj1 hr1 hr1) 1 1 j r le_rfl hj1 hjr
  have c3 := hc ![j, j, r] (h1 _ _ _ hj1 hj1 hr1) 2 1 j r le_rfl hj1 hjr
  -- the ratio bounds
  have q1 := hr ![1, r, r] (h1 _ _ _ le_rfl hr1 hr1) 1 1 r le_rfl hr1
  have q2 := hr ![1, 1, r] (h1 _ _ _ le_rfl le_rfl hr1) 2 1 r le_rfl hr1
  have q3 := hr ![j, 1, r] (h1 _ _ _ hj1 le_rfl hr1) 2 1 r le_rfl hr1
  have q4 := hr ![j, 1, 1] (h1 _ _ _ hj1 le_rfl le_rfl) 0 1 j le_rfl hj1
  have q5 := hr ![j, j, 1] (h1 _ _ _ hj1 hj1 le_rfl) 1 1 j le_rfl hj1
  have upd : ∀ (a b c : ℕ) (i : Fin 3) (x : ℕ), Function.update ![a, b, c] i x =
      ![if i = 0 then x else a, if i = 1 then x else b, if i = 2 then x else c] := by
    intro a b c i x
    ext l
    fin_cases i <;> fin_cases l <;> rfl
  simp only [upd, Fin.isValue, ↓reduceIte, Fin.reduceEq, Nat.cast_one] at c1 c2 c3
  simp only [upd, Fin.isValue, ↓reduceIte, Fin.reduceEq, Nat.cast_one, one_mul] at q1 q2 q3
  simp only [upd, Fin.isValue, ↓reduceIte, Fin.reduceEq, Nat.cast_one, one_mul] at q4 q5
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hjrR : (j : ℝ) ≤ r := by exact_mod_cast hjr
  have hJ : 0 ≤ (j : ℝ) - 1 := by linarith
  have hR : 0 ≤ (r : ℝ) - 1 := by linarith
  have hrj : 0 ≤ (r : ℝ) - j := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e1 := mul_le_mul_of_nonneg_left c1 (sq_nonneg ((j : ℝ) - 1))
  have e2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg hJ hR)
  have e3 := mul_le_mul_of_nonneg_left c3 (sq_nonneg ((r : ℝ) - 1))
  have f1 : ((j : ℝ) - 1) ^ 2 * ((r : ℝ) - j) * u ![1, r, r] ≤
      ((j : ℝ) - 1) ^ 2 * ((r : ℝ) - j) * (r * (r * u ![1, 1, 1])) :=
    mul_le_mul_of_nonneg_left (q1.trans (mul_le_mul_of_nonneg_left q2 hr0))
      (mul_nonneg (sq_nonneg _) hrj)
  have f2 : ((j : ℝ) - 1) * ((r : ℝ) - 1) * ((r : ℝ) - j) * u ![j, 1, r] ≤
      ((j : ℝ) - 1) * ((r : ℝ) - 1) * ((r : ℝ) - j) * (r * (j * u ![1, 1, 1])) :=
    mul_le_mul_of_nonneg_left (q3.trans (mul_le_mul_of_nonneg_left q4 hr0))
      (mul_nonneg (mul_nonneg hJ hR) hrj)
  have f3 : ((r : ℝ) - 1) ^ 2 * ((r : ℝ) - j) * u ![j, j, 1] ≤
      ((r : ℝ) - 1) ^ 2 * ((r : ℝ) - j) * (j * (j * u ![1, 1, 1])) :=
    mul_le_mul_of_nonneg_left (q5.trans (mul_le_mul_of_nonneg_left q4 hj0))
      (mul_nonneg (sq_nonneg _) hrj)
  linear_combination e1 + e2 + e3 + f1 + f2 + f3

/-- The defect between one reference cube and its `j`-fold enlargement. This is `D_j` in VTM1
`prop:transfer-general`, lines 639--645. -/
def cubicDefect (u : (Fin 3 → ℕ) → ℝ) (j : ℕ) : ℝ :=
  j ^ 3 * u ![1, 1, 1] - u ![j, j, j]

/-- **The cubic partition defect is nonnegative.** If `u(s)/s` is non-increasing in every
side, then `u(j,j,j) ≤ j³u(1,1,1)`. -/
theorem cubicDefect_nonneg {u : (Fin 3 → ℕ) → ℝ} (hr : HasAntitoneRatioOn u 1)
    {j : ℕ} (hj : 1 ≤ j) : 0 ≤ cubicDefect u j := by
  have h1 : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      (1 : Fin 3 → ℕ) ≤ ![a, b, c] :=
    fun a b c ha hb hc i ↦ by fin_cases i <;> simpa
  have q1 := hr ![1, 1, 1] (h1 _ _ _ le_rfl le_rfl le_rfl) 0 1 j le_rfl hj
  have q2 := hr ![j, 1, 1] (h1 _ _ _ hj le_rfl le_rfl) 1 1 j le_rfl hj
  have q3 := hr ![j, j, 1] (h1 _ _ _ hj hj le_rfl) 2 1 j le_rfl hj
  have upd : ∀ (a b c : ℕ) (i : Fin 3) (x : ℕ), Function.update ![a, b, c] i x =
      ![if i = 0 then x else a, if i = 1 then x else b, if i = 2 then x else c] := by
    intro a b c i x
    ext l
    fin_cases i <;> fin_cases l <;> rfl
  simp only [upd, Fin.isValue, ↓reduceIte, Fin.reduceEq, Nat.cast_one, one_mul] at q1 q2 q3
  unfold cubicDefect
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_le_mul_of_nonneg_left q1 hj0,
    mul_le_mul_of_nonneg_left q2 hj0]

/-- **The large-cube logarithm from two reference cubes.** Under separate convexity and
non-increasing side ratios, for `2 ≤ j ≤ r`,
`r³ (u(1,1,1) - D_j/(j-1)³) ≤ u(r,r,r)`, where
`D_j = j³u(1,1,1)-u(j,j,j)`. This is the partition-function step in VTM1
`prop:transfer-general`, lines 678--704, especially `eq:transfer-partition-lower`, in the form used
to normalize the chessboard estimate. -/
theorem cubic_log_lower_of_isSeparatelyConvexOn {u : (Fin 3 → ℕ) → ℝ}
    (hc : IsSeparatelyConvexOn u 1) (hr : HasAntitoneRatioOn u 1) {j r : ℕ}
    (hj : 2 ≤ j) (hjr : j ≤ r) :
    (r : ℝ) ^ 3 * (u ![1, 1, 1] - cubicDefect u j / ((j : ℝ) - 1) ^ 3) ≤
      u ![r, r, r] := by
  have hmain := sub_le_mul_of_isSeparatelyConvexOn hc hr hj hjr
  have hD := cubicDefect_nonneg hr (by omega : 1 ≤ j)
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hrR : (j : ℝ) ≤ r := by exact_mod_cast hjr
  have hA : 0 < ((j : ℝ) - 1) ^ 3 := pow_pos (by linarith) _
  have hpow : ((r : ℝ) - 1) ^ 3 ≤ r ^ 3 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hmul : ((r : ℝ) - 1) ^ 3 * cubicDefect u j ≤ r ^ 3 * cubicDefect u j :=
    mul_le_mul_of_nonneg_right hpow hD
  have hscaled : ((j : ℝ) - 1) ^ 3 *
      ((r : ℝ) ^ 3 * (u ![1, 1, 1] - cubicDefect u j / ((j : ℝ) - 1) ^ 3)) ≤
        ((j : ℝ) - 1) ^ 3 * u ![r, r, r] := by
    have hid : ((j : ℝ) - 1) ^ 3 *
        ((r : ℝ) ^ 3 * (u ![1, 1, 1] - cubicDefect u j / ((j : ℝ) - 1) ^ 3)) =
        ((j : ℝ) - 1) ^ 3 * r ^ 3 * u ![1, 1, 1] - r ^ 3 * cubicDefect u j := by
      have hcancel : ((j : ℝ) - 1) ^ 3 *
          (cubicDefect u j / ((j : ℝ) - 1) ^ 3) = cubicDefect u j :=
        mul_div_cancel₀ _ hA.ne'
      calc
        _ = r ^ 3 * (((j : ℝ) - 1) ^ 3 * u ![1, 1, 1] -
            ((j : ℝ) - 1) ^ 3 * (cubicDefect u j / ((j : ℝ) - 1) ^ 3)) := by ring
        _ = _ := by rw [hcancel]; ring
    rw [hid]
    change ((j : ℝ) - 1) ^ 3 * r ^ 3 * u ![1, 1, 1] -
      ((r : ℝ) - 1) ^ 3 * cubicDefect u j ≤
        ((j : ℝ) - 1) ^ 3 * u ![r, r, r] at hmain
    linarith
  by_contra h
  exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left (lt_of_not_ge h) hA)
