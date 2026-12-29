/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

/-!
# Chord bounds for `x ↦ x ϖ(x)` and their product over the coordinates

* `sub_le_div_mul_sub_of_convex`: if `x ↦ x ϖ(x)` is convex at `b` between `a` and `r`,
  `0 < a < b < r`, and `ϖ_b ≤ ϖ_a`, then `ϖ_a - ϖ_r ≤ (b/(b-a)) (ϖ_a - ϖ_b)`;
* `antitoneOn_of_update`: a function on `ℕ^d` antitone in every coordinate on the vectors with
  entries `≥ 1` is antitone there;
* `sub_le_pow_mul_sub`: the one-coordinate bound `ϖ(·a·) - ϖ(·r·) ≤ c (ϖ(·a·) - ϖ(·b·))` gives
  `ϖ(a) - ϖ(r) ≤ (1 + c)^d (ϖ(a) - ϖ(b))` on the constant vectors.

These are the real-variable steps of the convexity of a pressure in the volume (the pressure of a
torus whose partition function is a trace `Tr 𝒮^N`).
-/

@[expose] public section

/-- **A chord bound from the convexity of `x ↦ x ϖ(x)`**: if `x ↦ x ϖ(x)` is convex at `b`
between `a` and `r`, `0 < a < b < r`, and `ϖ_b ≤ ϖ_a`, then `ϖ_a - ϖ_r ≤ (b/(b-a)) (ϖ_a - ϖ_b)`. -/
theorem sub_le_div_mul_sub_of_convex {a b r ϖa ϖb ϖr : ℝ} (ha : 0 < a) (hab : a < b)
    (hbr : b < r) (hconv : (r - a) * (b * ϖb) ≤ (r - b) * (a * ϖa) + (b - a) * (r * ϖr))
    (hmono : ϖb ≤ ϖa) : ϖa - ϖr ≤ b / (b - a) * (ϖa - ϖb) := by
  have hba : 0 < b - a := by linarith
  have hr : 0 < r := by linarith
  -- `r (b - a) (ϖ_a - ϖ_r) ≤ b (r - a) (ϖ_a - ϖ_b) ≤ r b (ϖ_a - ϖ_b)`
  have h1 : r * (b - a) * (ϖa - ϖr) ≤ b * (r - a) * (ϖa - ϖb) := by nlinarith
  have h2 : b * (r - a) * (ϖa - ϖb) ≤ b * r * (ϖa - ϖb) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hba]
  have : r * ((ϖa - ϖr) * (b - a)) ≤ r * (b * (ϖa - ϖb)) := by nlinarith
  exact le_of_mul_le_mul_left this hr

/-- **From coordinatewise to all directions**: a function antitone in every coordinate on the
vectors with entries `≥ 1` is antitone there. -/
theorem antitoneOn_of_update {d : ℕ} {f : (Fin d → ℕ) → ℝ}
    (h : ∀ N : Fin d → ℕ, (∀ k, 1 ≤ N k) → ∀ μ x, N μ ≤ x → f (Function.update N μ x) ≤ f N)
    {N N' : Fin d → ℕ} (hN : ∀ k, 1 ≤ N k) (hNN' : N ≤ N') : f N' ≤ f N := by
  set m : ℕ → Fin d → ℕ := fun j i ↦ if i.val < j then N' i else N i with hm
  have hstep : ∀ j (hj : j < d), m (j + 1) = Function.update (m j) ⟨j, hj⟩ (N' ⟨j, hj⟩) := by
    intro j hj
    funext i
    rcases lt_trichotomy i.val j with h' | h' | h'
    · have hi : i ≠ ⟨j, hj⟩ := fun e ↦ by rw [e] at h'; exact lt_irrefl _ h'
      simp [hm, Function.update_of_ne hi, h', Nat.lt_succ_of_lt h']
    · have hi : i = ⟨j, hj⟩ := Fin.ext h'
      subst hi
      simp [hm]
    · have hi : i ≠ ⟨j, hj⟩ := fun e ↦ by rw [e] at h'; exact lt_irrefl _ h'
      have h'' : ¬ i.val < j + 1 := by omega
      simp [hm, Function.update_of_ne hi, h'', not_lt.2 h'.le]
  have hge : ∀ j, ∀ k, 1 ≤ m j k := fun j k ↦ by
    simp only [hm]
    split_ifs
    · exact (hN k).trans (hNN' k)
    · exact hN k
  have hle : ∀ j ≤ d, f (m j) ≤ f N := by
    intro j
    induction j with
    | zero => intro _; simp [hm]
    | succ j ih =>
        intro hj
        rw [hstep j hj]
        refine (h _ (hge j) _ _ ?_).trans (ih (by omega))
        simp only [hm, lt_irrefl, ite_false]
        exact hNN' _
  have hd : m d = N' := by
    funext i
    simp [hm, i.isLt]
  rw [← hd]
  exact hle d le_rfl

/-- **All directions**: let `ϖ` be antitone on the vectors with entries `≥ a`,
`0 < a < b < r`, and in each entry satisfy `ϖ(·a·) - ϖ(·r·) ≤ c (ϖ(·a·) - ϖ(·b·))`, `c ≥ 0`. Then
`ϖ(a) - ϖ(r) ≤ (1 + c)^d (ϖ(a) - ϖ(b))` for the constant vectors, through the vectors with `i`
entries `r` and `d - i` entries `b`. -/
theorem sub_le_pow_mul_sub {d a b r : ℕ} {ϖ : (Fin d → ℕ) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hab : a ≤ b) (hbr : b ≤ r)
    (hanti : ∀ N N' : Fin d → ℕ, (∀ k, a ≤ N k) → N ≤ N' → ϖ N' ≤ ϖ N)
    (hstep : ∀ N : Fin d → ℕ, (∀ k, a ≤ N k) → ∀ μ,
      ϖ (Function.update N μ a) - ϖ (Function.update N μ r) ≤
        c * (ϖ (Function.update N μ a) - ϖ (Function.update N μ b))) :
    ϖ (fun _ ↦ a) - ϖ (fun _ ↦ r) ≤ (1 + c) ^ d * (ϖ (fun _ ↦ a) - ϖ (fun _ ↦ b)) := by
  set v : ℕ → Fin d → ℕ := fun i k ↦ if k.val < i then r else b with hv
  have hvi : ∀ i (hi : i < d), Function.update (v i) ⟨i, hi⟩ b = v i := fun i hi ↦ by
    funext k
    by_cases hk : k = ⟨i, hi⟩
    · subst hk; simp [hv]
    · rw [Function.update_of_ne hk]
  have hvs : ∀ i (hi : i < d), Function.update (v i) ⟨i, hi⟩ r = v (i + 1) := fun i hi ↦ by
    funext k
    by_cases hk : k = ⟨i, hi⟩
    · subst hk; simp [hv]
    · rw [Function.update_of_ne hk]
      have : k.val ≠ i := fun h ↦ hk (Fin.ext h)
      simp only [hv]
      split_ifs <;> first | rfl | omega
  have hf : ∀ i ≤ d, ϖ (fun _ ↦ a) - ϖ (v i) ≤ (1 + c) ^ i * (ϖ (fun _ ↦ a) - ϖ (v 0)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
        intro hi
        have hi' : i < d := by omega
        set P := Function.update (v i) ⟨i, hi'⟩ a with hP
        have hPa : ∀ k, a ≤ P k := fun k ↦ by
          by_cases hk : k = ⟨i, hi'⟩
          · subst hk; simp [hP]
          · rw [hP, Function.update_of_ne hk]
            simp only [hv]
            split_ifs <;> omega
        have h1 : ϖ (v i) ≤ ϖ P := hanti P (v i) hPa fun k ↦ by
          by_cases hk : k = ⟨i, hi'⟩
          · subst hk; simp [hP, hv, hab]
          · rw [hP, Function.update_of_ne hk]
        have h2 : ϖ P ≤ ϖ (fun _ ↦ a) := hanti _ P (fun _ ↦ le_rfl) fun k ↦ hPa k
        have h3 := hstep (v i) (fun k ↦ by simp only [hv]; split_ifs <;> omega) ⟨i, hi'⟩
        rw [hvi i hi', hvs i hi'] at h3
        have hih := ih (by omega)
        have : ϖ (fun _ ↦ a) - ϖ (v (i + 1)) ≤ (1 + c) * (ϖ (fun _ ↦ a) - ϖ (v i)) := by
          have h4 : c * (ϖ P - ϖ (v i)) ≤ c * (ϖ (fun _ ↦ a) - ϖ (v i)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc
          nlinarith
        calc ϖ (fun _ ↦ a) - ϖ (v (i + 1)) ≤ (1 + c) * (ϖ (fun _ ↦ a) - ϖ (v i)) := this
          _ ≤ (1 + c) * ((1 + c) ^ i * (ϖ (fun _ ↦ a) - ϖ (v 0))) :=
            mul_le_mul_of_nonneg_left hih (by linarith)
          _ = (1 + c) ^ (i + 1) * (ϖ (fun _ ↦ a) - ϖ (v 0)) := by ring
  have hv0 : v 0 = fun _ ↦ b := by funext k; simp [hv]
  have hvd : v d = fun _ ↦ r := by funext k; simp [hv, k.isLt]
  have h := hf d le_rfl
  rwa [hv0, hvd] at h
