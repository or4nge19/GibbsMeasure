/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Algebra.Group.EvenFunction

/-!
# Iterated derivatives of compositions with continuous linear maps

`iteratedDeriv n (g ∘ f) x = g (iteratedDeriv n f x)` for a continuous linear map `g`, and its
instance for the inner product with a fixed vector.

**Parity.** The iterated derivatives of an even (odd) function satisfy
`f⁽ⁿ⁾ (-x) = (-1)ⁿ • f⁽ⁿ⁾ x` (`-(-1)ⁿ • f⁽ⁿ⁾ x`) (`Function.Even.iteratedDeriv_neg`,
`Function.Odd.iteratedDeriv_neg`), so the odd (even) ones vanish at `0` over a field of
characteristic zero (`Function.Even.iteratedDeriv_eq_zero_of_odd`,
`Function.Odd.iteratedDeriv_eq_zero_of_even`).
-/

@[expose] public section

open scoped RealInnerProductSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F G : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The iterated derivative of the composition with a continuous linear map on the left.
Intended home: `Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean`. -/
theorem ContinuousLinearMap.iteratedDeriv_comp_left {f : 𝕜 → F} (g : F →L[𝕜] G) {x : 𝕜} {n : ℕ}
    (hf : ContDiffAt 𝕜 n f x) :
    iteratedDeriv n (g ∘ f) x = g (iteratedDeriv n f x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    g.iteratedFDeriv_comp_left hf le_rfl]
  rfl

/-- The iterated derivative of `t ↦ ⟪x, f t⟫` is `⟪x, f⁽ⁿ⁾ t⟫`. Intended home:
`Mathlib/Analysis/InnerProductSpace/Calculus.lean`. -/
theorem iteratedDeriv_inner_const_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : ℝ → V} {t : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f t) (x : V) :
    iteratedDeriv n (fun u ↦ ⟪x, f u⟫) t = ⟪x, iteratedDeriv n f t⟫ :=
  (innerSL ℝ x).iteratedDeriv_comp_left hf

namespace Function

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : 𝕜 → F}

/-- The iterated derivatives of an even function satisfy `f⁽ⁿ⁾ (-x) = (-1) ^ n • f⁽ⁿ⁾ x`. -/
theorem Even.iteratedDeriv_neg (hf : f.Even) (n : ℕ) (x : 𝕜) :
    iteratedDeriv n f (-x) = (-1 : 𝕜) ^ n • iteratedDeriv n f x := by
  simpa [funext hf] using iteratedDeriv_comp_neg n f (-x)

/-- The iterated derivatives of an odd function satisfy `f⁽ⁿ⁾ (-x) = -((-1) ^ n • f⁽ⁿ⁾ x)`. -/
theorem Odd.iteratedDeriv_neg (hf : f.Odd) (n : ℕ) (x : 𝕜) :
    iteratedDeriv n f (-x) = -((-1 : 𝕜) ^ n • iteratedDeriv n f x) := by
  have h := iteratedDeriv_comp_neg n f (-x)
  simp only [hf.eq, iteratedDeriv_fun_neg, neg_neg] at h
  rw [← h, neg_neg]

/-- The odd iterated derivatives of an even function vanish at `0`. -/
theorem Even.iteratedDeriv_eq_zero_of_odd [CharZero 𝕜] (hf : f.Even) {n : ℕ} (hn : Odd n) :
    iteratedDeriv n f 0 = 0 := by
  have h := hf.iteratedDeriv_neg n 0
  rw [neg_zero, hn.neg_one_pow, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul 𝕜,
    smul_eq_zero] at h
  exact h.resolve_left two_ne_zero

/-- The even iterated derivatives of an odd function vanish at `0`. -/
theorem Odd.iteratedDeriv_eq_zero_of_even [CharZero 𝕜] (hf : f.Odd) {n : ℕ} (hn : Even n) :
    iteratedDeriv n f 0 = 0 := by
  have h := hf.iteratedDeriv_neg n 0
  rw [neg_zero, hn.neg_one_pow, one_smul, eq_neg_iff_add_eq_zero, ← two_smul 𝕜,
    smul_eq_zero] at h
  exact h.resolve_left two_ne_zero

end Function
