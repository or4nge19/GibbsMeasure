/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LandauChart

/-!
# The uniform reset of the Landau-chart amplitude

T. Bałaban, CMP 99 (1985), 75, Theorem 2, the induction of §D–F. The scaled norms of the Landau
representative obey the a-priori inequality (1.59) (pp. 86–87): for each component `X` of
`Y = max (‖A‖, ‖∇A‖, ‖D*DA‖, ‖ΔA‖)` (the layer-scaled norms of research note rs28 §4.2), with `G`
the gradient component and `b` the weak scaled amplitude,

  `X ≤ B₀ (2 α₀ + 2 d L α₁ + 36 d b G + 50 d b³ + 10 d α₀ b + C₂ b²)`.

This file proves its scalar consequence (rs28 (L2.12)–(L2.16)):

* `le_reset_of_le_bracket` (L2.14): if `72 d B₀ b ≤ 1`, `50 d b ≤ 1` and
  `20 d α₀ b + 2 (1 + C₂) b² ≤ α₀ + α₁` (L2.13), every component is at most
  `B₀ (4 α₀ + 4 d L α₁ + 20 d α₀ b + 2 (1 + C₂) b²) ≤ 5 d L B₀ (α₀ + α₁)`: the amplitude is reset to
  `B₁ (α₀ + α₁)`, `B₁ = 5 d L B₀`, whatever the temporary amplitude `b`.
* `bracket_small_of_amplitude_le` ((L2.16) ⇒ (L2.13)): for the temporary amplitude `b = K B₁ a` of
  the input shifted by one layer ((1.110)–(1.111), `K = L (2 + 16 B₀′)`), `α₀ ≤ a`, the three
  products `72 d B₀ K B₁ a`, `50 d K B₁ a`, `(20 d K B₁ + 2 (1 + C₂) K² B₁²) a` at most `1` give
  (L2.13).

The multiplier `K` is paid once per step and reset by (L2.14); it is never raised to the depth. This
is a reduction: (1.59) at the native operators of the Landau chart is owed (rs28 §5, step 5).
-/

@[expose] public section

namespace LatticeGauge.Multiscale

/-- **The amplitude reset** (research note rs28 (L2.12)–(L2.14), from CMP 99 (1985), 75, (1.59)):
if the gradient component `G ≥ 0` and a component `X` both satisfy (1.59) with the gradient `G` on
the right, `72 d B₀ b ≤ 1`, `50 d b ≤ 1` and `20 d α₀ b + 2 (1 + C₂) b² ≤ α₀ + α₁`, then
`X ≤ B₀ (4 α₀ + 4 d L α₁ + 20 d α₀ b + 2 (1 + C₂) b²) ≤ 5 d L B₀ (α₀ + α₁)`. -/
theorem le_reset_of_le_bracket {d L B₀ C₂ α₀ α₁ b G X : ℝ} (hd : 0 ≤ d) (hdL : 1 ≤ d * L)
    (hB₀ : 0 ≤ B₀) (hC₂ : 0 ≤ C₂) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hb : 0 ≤ b) (hG0 : 0 ≤ G)
    (hG : G ≤ B₀ * (2 * α₀ + 2 * d * L * α₁ + 36 * d * b * G + 50 * d * b ^ 3 +
      10 * d * α₀ * b + C₂ * b ^ 2))
    (hX : X ≤ B₀ * (2 * α₀ + 2 * d * L * α₁ + 36 * d * b * G + 50 * d * b ^ 3 +
      10 * d * α₀ * b + C₂ * b ^ 2))
    (hb₁ : 72 * d * B₀ * b ≤ 1) (hb₂ : 50 * d * b ≤ 1)
    (ha : 20 * d * α₀ * b + 2 * (1 + C₂) * b ^ 2 ≤ α₀ + α₁) :
    X ≤ B₀ * (4 * α₀ + 4 * d * L * α₁ + 20 * d * α₀ * b + 2 * (1 + C₂) * b ^ 2) ∧
      X ≤ 5 * d * L * B₀ * (α₀ + α₁) := by
  set R := 2 * α₀ + 2 * d * L * α₁ + 50 * d * b ^ 3 + 10 * d * α₀ * b + C₂ * b ^ 2 with hR
  have hL0 : 0 ≤ L := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hd (le_of_lt (not_le.1 h))
    linarith
  have hR0 : 0 ≤ R := by positivity
  have hBR : 0 ≤ B₀ * R := mul_nonneg hB₀ hR0
  have hκ : 0 ≤ 36 * d * B₀ * b := by positivity
  -- the gradient component first: its coefficient on the right is at most `1/2`
  have hG' : G ≤ B₀ * R + 36 * d * B₀ * b * G := by
    have e : B₀ * (2 * α₀ + 2 * d * L * α₁ + 36 * d * b * G + 50 * d * b ^ 3 +
        10 * d * α₀ * b + C₂ * b ^ 2) = B₀ * R + 36 * d * B₀ * b * G := by rw [hR]; ring
    linarith
  have hG2 : G ≤ 2 * (B₀ * R) := by
    have h := mul_le_mul_of_nonneg_right (show 36 * d * B₀ * b ≤ 1 / 2 by linarith) hG0
    linarith
  have hX2 : X ≤ 2 * (B₀ * R) := by
    have e : B₀ * (2 * α₀ + 2 * d * L * α₁ + 36 * d * b * G + 50 * d * b ^ 3 +
        10 * d * α₀ * b + C₂ * b ^ 2) = B₀ * R + 36 * d * B₀ * b * G := by rw [hR]; ring
    have h1 := mul_le_mul_of_nonneg_left hG2 hκ
    have h2 : 36 * d * B₀ * b * (2 * (B₀ * R)) ≤ B₀ * R := by
      have := mul_le_mul_of_nonneg_right hb₁ hBR
      nlinarith
    linarith
  -- `100 d b³ ≤ 2 b²`
  have hcube : 2 * R ≤ 4 * α₀ + 4 * d * L * α₁ + 20 * d * α₀ * b + 2 * (1 + C₂) * b ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hb₂ (sq_nonneg b)
    rw [hR]
    nlinarith
  have hfirst : X ≤ B₀ * (4 * α₀ + 4 * d * L * α₁ + 20 * d * α₀ * b + 2 * (1 + C₂) * b ^ 2) := by
    have := mul_le_mul_of_nonneg_left hcube hB₀
    linarith
  refine ⟨hfirst, hfirst.trans ?_⟩
  have h5 : 4 * α₀ + 4 * d * L * α₁ + 20 * d * α₀ * b + 2 * (1 + C₂) * b ^ 2 ≤
      5 * d * L * (α₀ + α₁) := by nlinarith
  have := mul_le_mul_of_nonneg_left h5 hB₀
  linarith

/-- **The smallness of the temporary amplitude** (research note rs28 (L2.15)–(L2.16), CMP 99 (1985),
75, (1.110)–(1.111)): for `b = K B₁ a` with `K B₁ ≥ 0`, `0 ≤ α₀ ≤ a`, if `72 d B₀ K B₁ a ≤ 1`,
`50 d K B₁ a ≤ 1` and `(20 d K B₁ + 2 (1 + C₂) K² B₁²) a ≤ 1`, then the hypotheses (L2.13) of
`le_reset_of_le_bracket` hold: `72 d B₀ b ≤ 1`, `50 d b ≤ 1`,
`20 d α₀ b + 2 (1 + C₂) b² ≤ a`. -/
theorem bracket_small_of_amplitude_le {d B₀ C₂ K B₁ α₀ a : ℝ} (hd : 0 ≤ d)
    (hKB : 0 ≤ K * B₁) (hα₀ : 0 ≤ α₀) (hα₀a : α₀ ≤ a)
    (h₁ : 72 * d * B₀ * (K * B₁) * a ≤ 1) (h₂ : 50 * d * (K * B₁) * a ≤ 1)
    (h₃ : (20 * d * (K * B₁) + 2 * (1 + C₂) * (K * B₁) ^ 2) * a ≤ 1) :
    72 * d * B₀ * (K * B₁ * a) ≤ 1 ∧ 50 * d * (K * B₁ * a) ≤ 1 ∧
      20 * d * α₀ * (K * B₁ * a) + 2 * (1 + C₂) * (K * B₁ * a) ^ 2 ≤ a := by
  have ha : 0 ≤ a := hα₀.trans hα₀a
  refine ⟨by linarith [show 72 * d * B₀ * (K * B₁ * a) = 72 * d * B₀ * (K * B₁) * a by ring],
    by linarith [show 50 * d * (K * B₁ * a) = 50 * d * (K * B₁) * a by ring], ?_⟩
  have hb : 0 ≤ K * B₁ * a := mul_nonneg hKB ha
  have h1 : 20 * d * α₀ * (K * B₁ * a) ≤ 20 * d * a * (K * B₁ * a) := by
    have := mul_le_mul_of_nonneg_right hα₀a (mul_nonneg (by positivity : (0 : ℝ) ≤ 20 * d) hb)
    nlinarith
  have h2 : (20 * d * (K * B₁) + 2 * (1 + C₂) * (K * B₁) ^ 2) * a * a ≤ a :=
    by nlinarith [mul_le_mul_of_nonneg_right h₃ ha]
  nlinarith

end LatticeGauge.Multiscale
