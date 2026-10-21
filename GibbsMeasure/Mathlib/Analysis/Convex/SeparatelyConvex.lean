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
  Proposition 8.9.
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
