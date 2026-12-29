/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# A continuous logarithm of a positive function is real

If `g` is continuous on a preconnected set `S`, `exp (g x)` is a positive real (for the partial
order `ComplexOrder` on `ℂ`) at every point of `S`, and `g` is real at one point of `S`, then `g`
is real on all of `S`: the imaginary part of `g` is continuous, lies in `2πℤ` because
`sin (Im g) = 0 < cos (Im g)`, and its image is an interval containing `0` on which `cos` stays
positive, hence it is `{0}`. Intended home: `Mathlib/Analysis/SpecialFunctions/Complex/Log.lean`.

* `IsPreconnected.im_eq_zero_of_exp_pos`.
-/

@[expose] public section

open scoped ComplexOrder

/-- **A continuous logarithm of a positive function is real**: if `g` is continuous on a
preconnected set `S`, `0 < exp (g x)` for every `x ∈ S`, and `g x₀` is real at a point
`x₀ ∈ S`, then `g x` is real at every `x ∈ S`. -/
theorem IsPreconnected.im_eq_zero_of_exp_pos {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {g : X → ℂ} (hg : ContinuousOn g S)
    (hpos : ∀ x ∈ S, 0 < Complex.exp (g x)) {x₀ : X} (hx₀ : x₀ ∈ S) (hg₀ : (g x₀).im = 0)
    {x : X} (hx : x ∈ S) : (g x).im = 0 := by
  have key : ∀ y ∈ S, Real.sin (g y).im = 0 ∧ 0 < Real.cos (g y).im := by
    intro y hy
    obtain ⟨h1, h2⟩ := Complex.pos_iff.1 (hpos y hy)
    rw [Complex.exp_re] at h1
    rw [Complex.exp_im] at h2
    exact ⟨(mul_eq_zero.1 h2.symm).resolve_left (Real.exp_pos _).ne',
      pos_of_mul_pos_right h1 (Real.exp_pos _).le⟩
  have hI : Set.OrdConnected ((fun y ↦ (g y).im) '' S) :=
    isPreconnected_iff_ordConnected.1 (hS.image _ (Complex.continuous_im.comp_continuousOn hg))
  have h0 : (0 : ℝ) ∈ (fun y ↦ (g y).im) '' S := ⟨x₀, hx₀, hg₀⟩
  have h1 : (g x).im ∈ (fun y ↦ (g y).im) '' S := ⟨x, hx, rfl⟩
  have hcos : ∀ v ∈ (fun y ↦ (g y).im) '' S, 0 < Real.cos v := by
    rintro v ⟨y, hy, rfl⟩
    exact (key y hy).2
  rcases lt_trichotomy (g x).im 0 with hlt | heq | hgt
  · exfalso
    by_cases hπ : (g x).im ≤ -(Real.pi / 2)
    · have h := hcos _ (hI.out h1 h0 ⟨hπ, by linarith [Real.pi_pos]⟩)
      rw [Real.cos_neg, Real.cos_pi_div_two] at h
      exact lt_irrefl _ h
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [Real.pi_pos])).ne (key x hx).1
  · exact heq
  · exfalso
    by_cases hπ : Real.pi / 2 ≤ (g x).im
    · have h := hcos _ (hI.out h0 h1 ⟨by linarith [Real.pi_pos], hπ⟩)
      rw [Real.cos_pi_div_two] at h
      exact lt_irrefl _ h
    · exact (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [Real.pi_pos])).ne' (key x hx).1
