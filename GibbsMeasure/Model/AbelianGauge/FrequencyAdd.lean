/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Bloch
public import GibbsMeasure.Mathlib.Algebra.BigOperators.SubadditiveSupport
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Trigonometric.SinSubadditive

/-!
# Frequencies add: the lattice symbol `s` on the discrete torus

Source: the QED3 supplement (`QED3/QED3_supplement.tex`, upstream 4c4750b; the current edition of
QCM1), proof of Theorem 5.14, the symbol `𝗊(p) = ∑_μ 4 sin² (p_μ / 2)`, `𝗌 = 𝗊^{1/2}` (L3757) and
Step 6 "frequencies add" (L3902–3913).

The carrier's Wilson symbol is `t(q) = ∑_μ (1 - cos q_μ)` (`AffineSignedPerm.wilsonT`), so
`𝗊 = 2t` (`two_mul_wilsonT_eq_sum`) and `𝗌 = √(2t)`. The frequencies of the discrete torus
`(ℤ/M)^{n+1}` are read at the momenta `2πP/M` (`AffineSignedPerm.blochMomentum 0 P`).

## Main results

* `sqrt_two_mul_wilsonT_add_le`: `𝗌(q + q') ≤ 𝗌(q) + 𝗌(q')` on `ℝ^{n+1}` (Step 6, L3903, printed on
  `(ℝ/2π)³`; here in every dimension).
* `wilsonT_blochMomentum_zero_add`, `wilsonT_blochMomentum_zero_neg`: the symbol is a function on
  the frequency group, additive in the momenta modulo `2π` and even.
* `sqrt_two_mul_wilsonT_blochMomentum_zero_add_le`: the subadditivity on the frequency group.
* `sum_mul_eq_sum_ite_mul_blochMomentum`, `sum_mul_eq_sum_ite_mul_blochMomentum'`: the two
  mode-selection assertions of Step 6 (L3903–3905 and L3910–3911) for the convolution
  `∑ p, u (P - p) * g p` on the frequency group; exact, with no aliasing.
* `exists_ne_zero_forall_sqrt_two_mul_wilsonT_le`: witness of the support hypothesis.
-/

@[expose] public section

open Finset Real

namespace AffineSignedPerm

variable {n : ℕ}

/-- **The lattice symbol `𝗊 = 2t`** (QED3 supplement, proof of Theorem 5.14, L3757:
`𝗊(p) = ∑_μ 4 sin² (p_μ / 2)`): `2 t(q) = ∑_μ 4 sin² (q_μ / 2)`. -/
theorem two_mul_wilsonT_eq_sum (q : Fin (n + 1) → ℝ) :
    2 * wilsonT q = ∑ μ, 4 * Real.sin (q μ / 2) ^ 2 := by
  rw [wilsonT, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [Real.sin_sq_eq_half_sub, show 2 * (q μ / 2) = q μ by ring]
  ring

/-- **Frequencies add on `ℝ^{n+1}`** (QED3 supplement, Theorem 5.14 Step 6, L3903, printed on
`(ℝ/2π)³`): `𝗌(q + q') ≤ 𝗌(q) + 𝗌(q')` for `𝗌 = √(2t) = (∑_μ 4 sin² (q_μ / 2))^{1/2}`, by
`|sin ((a + b)/2)| ≤ |sin (a/2)| + |sin (b/2)|` and Minkowski's inequality. -/
theorem sqrt_two_mul_wilsonT_add_le (q q' : Fin (n + 1) → ℝ) :
    √(2 * wilsonT (q + q')) ≤ √(2 * wilsonT q) + √(2 * wilsonT q') := by
  have h4 : ∀ v : Fin (n + 1) → ℝ,
      √(2 * wilsonT v) = 2 * √(∑ μ, Real.sin (v μ / 2) ^ 2) := by
    intro v
    have h2 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [two_mul_wilsonT_eq_sum, ← mul_sum, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h2]
  rw [h4, h4, h4, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h := Real.sqrt_sum_sin_sq_add_le univ (fun μ ↦ q μ / 2) (fun μ ↦ q' μ / 2)
  simpa only [Pi.add_apply, add_div] using h

/-- **The symbol is even**: `t(-q) = t(q)`. -/
theorem wilsonT_neg (q : Fin (n + 1) → ℝ) : wilsonT (-q) = wilsonT q := by
  simp only [wilsonT, Pi.neg_apply, Real.cos_neg]

variable {M : ℕ} [NeZero M]

/-- **The symbol on the frequency group is additive in the momenta modulo `2π`** (QED3 supplement,
Theorem 5.14 Step 6, L3903, "on `(ℝ/2π)³`"): `t(2π(P + P')/M) = t(2πP/M + 2πP'/M)`. -/
theorem wilsonT_blochMomentum_zero_add (P P' : Fin (n + 1) → ZMod M) :
    wilsonT (blochMomentum 0 (P + P')) = wilsonT (blochMomentum 0 P + blochMomentum 0 P') := by
  simp only [wilsonT]
  refine sum_congr rfl fun μ _ ↦ ?_
  congr 1
  simp only [blochMomentum, Pi.zero_apply, zero_add, Pi.add_apply, ZMod.val_add]
  rw [cos_two_pi_mul_mod_div]
  push_cast
  congr 1
  ring

/-- **The symbol on the frequency group is even** (QED3 supplement, Theorem 5.14 Step 6, L3906:
"`𝗌` is even"): `t(2π(-P)/M) = t(2πP/M)`. -/
theorem wilsonT_blochMomentum_zero_neg (P : Fin (n + 1) → ZMod M) :
    wilsonT (blochMomentum 0 (-P)) = wilsonT (blochMomentum 0 P) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  simp only [wilsonT]
  refine sum_congr rfl fun μ _ ↦ ?_
  congr 1
  simp only [blochMomentum, Pi.zero_apply, zero_add, Pi.neg_apply, ZMod.neg_val]
  split_ifs with h
  · rw [h, ZMod.val_zero]
  · rw [Nat.cast_sub (ZMod.val_lt (P μ)).le, mul_sub, sub_div, mul_div_cancel_right₀ _ hM,
      Real.cos_two_pi_sub]

/-- **Frequencies add on the torus** (QED3 supplement, Theorem 5.14 Step 6, L3903, on the
frequencies of `(ℤ/M)^{n+1}`): `𝗌(P + P') ≤ 𝗌(P) + 𝗌(P')`, `𝗌(P) = √(2 t(2πP/M))`. -/
theorem sqrt_two_mul_wilsonT_blochMomentum_zero_add_le (P P' : Fin (n + 1) → ZMod M) :
    √(2 * wilsonT (blochMomentum 0 (P + P'))) ≤
      √(2 * wilsonT (blochMomentum 0 P)) + √(2 * wilsonT (blochMomentum 0 P')) := by
  rw [wilsonT_blochMomentum_zero_add]
  exact sqrt_two_mul_wilsonT_add_le _ _

/-- **Frequencies add: an output band on the torus** (QED3 supplement, Theorem 5.14 Step 6,
L3903–3905): if `g` is carried by `𝗌 ≤ a` and `b₁ < 𝗌(P) ≤ b₂`, then in `∑ p, u (P - p) * g p` only
the modes `P - p` of `u` with `b₁ - a < 𝗌(P - p) ≤ b₂ + a` contribute. -/
theorem sum_mul_eq_sum_ite_mul_blochMomentum {R : Type*} [NonUnitalNonAssocSemiring R]
    {u g : (Fin (n + 1) → ZMod M) → R} {a b₁ b₂ : ℝ}
    (hg : ∀ p, g p ≠ 0 → √(2 * wilsonT (blochMomentum 0 p)) ≤ a) {P : Fin (n + 1) → ZMod M}
    (hP₁ : b₁ < √(2 * wilsonT (blochMomentum 0 P)))
    (hP₂ : √(2 * wilsonT (blochMomentum 0 P)) ≤ b₂) :
    ∑ p, u (P - p) * g p =
      ∑ p, (if b₁ - a < √(2 * wilsonT (blochMomentum 0 (P - p))) ∧
          √(2 * wilsonT (blochMomentum 0 (P - p))) ≤ b₂ + a then u (P - p) else 0) * g p :=
  Finset.sum_mul_eq_sum_ite_mul_of_subadditive
    (s := fun p ↦ √(2 * wilsonT (blochMomentum 0 p)))
    sqrt_two_mul_wilsonT_blochMomentum_zero_add_le
    (fun x ↦ by simp only [wilsonT_blochMomentum_zero_neg]) hg hP₁ hP₂

/-- **Frequencies add: an input band on the torus** (QED3 supplement, Theorem 5.14 Step 6,
L3910–3911): if `g` is carried by `a₁ ≤ 𝗌 ≤ a₂` and `𝗌(P) ≤ b`, then in `∑ p, u (P - p) * g p` only
the modes `P - p` of `u` with `a₁ - b ≤ 𝗌(P - p) ≤ a₂ + b` contribute. -/
theorem sum_mul_eq_sum_ite_mul_blochMomentum' {R : Type*} [NonUnitalNonAssocSemiring R]
    {u g : (Fin (n + 1) → ZMod M) → R} {a₁ a₂ b : ℝ}
    (hg : ∀ p, g p ≠ 0 → a₁ ≤ √(2 * wilsonT (blochMomentum 0 p)) ∧
      √(2 * wilsonT (blochMomentum 0 p)) ≤ a₂)
    {P : Fin (n + 1) → ZMod M} (hP : √(2 * wilsonT (blochMomentum 0 P)) ≤ b) :
    ∑ p, u (P - p) * g p =
      ∑ p, (if a₁ - b ≤ √(2 * wilsonT (blochMomentum 0 (P - p))) ∧
          √(2 * wilsonT (blochMomentum 0 (P - p))) ≤ a₂ + b then u (P - p) else 0) * g p :=
  Finset.sum_mul_eq_sum_ite_mul_of_subadditive'
    (s := fun p ↦ √(2 * wilsonT (blochMomentum 0 p)))
    sqrt_two_mul_wilsonT_blochMomentum_zero_add_le
    (fun x ↦ by simp only [wilsonT_blochMomentum_zero_neg]) hg hP

omit [NeZero M] in
/-- **Witness of the support hypothesis**: for `a ≥ 0` the indicator of the zero frequency is a
nonzero function carried by `𝗌 ≤ a` (`𝗌(0) = 0`). -/
theorem exists_ne_zero_forall_sqrt_two_mul_wilsonT_le {a : ℝ} (ha : 0 ≤ a) :
    ∃ g : (Fin (n + 1) → ZMod M) → ℝ, g ≠ 0 ∧
      ∀ p, g p ≠ 0 → √(2 * wilsonT (blochMomentum 0 p)) ≤ a := by
  refine ⟨fun p ↦ if p = 0 then 1 else 0, fun h ↦ ?_, fun p hp ↦ ?_⟩
  · simpa using congrFun h 0
  · have hp0 : p = 0 := by
      by_contra hne
      exact hp (by simp [hne])
    have ht : wilsonT (blochMomentum 0 p) = 0 := by
      simp [hp0, wilsonT, blochMomentum]
    rw [ht, mul_zero, Real.sqrt_zero]
    exact ha

end AffineSignedPerm
