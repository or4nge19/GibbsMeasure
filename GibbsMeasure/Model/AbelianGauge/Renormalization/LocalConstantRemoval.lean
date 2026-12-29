/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The removal of the locally constant part of the probe

QED3.tex 31a47c5, proof of eq:interacting-P-probe-gain (l.18240–18339), its local steps. With
`B_X = [B_j - dλ]_X`, `s_X = M(d + 3)` and `ρ_X = e_j^{-1+ε} / (3 s_X |∂B_j|_∞)`: "The function
`z ↦ E_j^d(X, z B_X) - E_j^d(X, 0)` is even, bounded by `2 C_d M³ e^{-(κ+1)d}` on `|z| < ρ_X`, and
has a double zero at zero. Apply the maximum principle after dividing by `z²`. For `|t| ≥ ρ_X`, the
local determinant bound gives the same inequality with the factor `(|t|/ρ_X)² ≥ 1`"
(l.18300–18307), which with eq:interacting-probe-derivative `e_j |∂B_j|_∞ ≤ a_j² a_*^{-3/2} C_β`
gives eq:interacting-local-constant-removal (l.18308–18313); and
`(d + 3)² e^{-(κ+1)d} ≤ 9 e^{-κ₀ d}` (l.18318).

* `norm_le_mul_div_sq_of_eq_of_even`: the maximum-principle step in both cases; the gauge
  identity `E_j^det(X, t B_j) = f(t)` on `|t| < ρ_X` (l.18285–18298) is a PREMISE. The quadratic
  gain is the carrier's `Complex.norm_le_mul_div_sq_of_mapsTo_ball_of_even`.
* `mul_div_sq_le_localConstantRemoval`: the arithmetic of eq:interacting-local-constant-removal.
* `norm_le_localConstantRemoval`: **reduction of eq:interacting-local-constant-removal** to the
  gauge identity on the disc, the analyticity and evenness of `f`, the local determinant bound on
  the disc and at `t B_j`, and eq:interacting-probe-derivative. NOT the source statement.
* `sq_add_three_mul_exp_neg_le`: `(d + 3)² e^{-(κ+1)d} ≤ 9 e^{-κ₀ d}` for `d ≥ 0`, `κ₀ ≤ κ + 1/3`
  (the print has `κ ≥ κ₀`, `decay₀_le_of_le_mul`).

Owed (not here): eq:interacting-probe-derivative and eq:interacting-probe-cube-count
(l.18246–18259), the locality reduction to the cubes of `𝒬_j` (l.18260–18262), the lifted cube and
`|B_X|_∞ ≤ 3 s_X |∂B_j|_∞` (l.18264–18283), the gauge identity (l.18285–18298, real gauge
invariance and the identity theorem), the far polymers (l.18326–18331) and the sums over the
levels (l.18318–18339).
-/

@[expose] public section

noncomputable section

open Metric Set

namespace AbelianGauge

/-- **The maximum-principle step of the probe gain** (QED3.tex 31a47c5 l.18300–18307): let `f` be
complex differentiable and even on `|z| < ρ`, with `f 0 = 0` and `|f| ≤ A` there, and let `g`
(the activity `E_j^det(X, t B_j)`) satisfy `|g| ≤ A` and `g = f(t)` when `|t| < ρ` (the gauge
identity, a PREMISE). Then `|g| ≤ A (|t| / ρ)²`: on the disc by the quadratic gain of an even
function, outside it because `(|t| / ρ)² ≥ 1`. -/
theorem norm_le_mul_div_sq_of_eq_of_even {f : ℂ → ℂ} {ρ A : ℝ} {t g : ℂ}
    (hgauge : ‖t‖ < ρ → g = f t) (hρ : 0 < ρ) (hd : DifferentiableOn ℂ f (ball 0 ρ))
    (heven : ∀ w ∈ ball (0 : ℂ) ρ, f (-w) = f w) (hf0 : f 0 = 0)
    (hA : ∀ w ∈ ball (0 : ℂ) ρ, ‖f w‖ ≤ A) (hg : ‖g‖ ≤ A) :
    ‖g‖ ≤ A * (‖t‖ / ρ) ^ 2 := by
  by_cases htρ : ‖t‖ < ρ
  · rw [hgauge htρ]
    exact Complex.norm_le_mul_div_sq_of_mapsTo_ball_of_even hd
      (fun w hw ↦ mem_closedBall_zero_iff.2 (hA w hw)) hf0 heven (mem_ball_zero_iff.2 htρ)
  · have h1 : 1 ≤ (‖t‖ / ρ) ^ 2 := one_le_pow₀ ((one_le_div hρ).2 (not_lt.1 htρ))
    have hA0 : 0 ≤ A := (norm_nonneg _).trans hg
    calc ‖g‖ ≤ A := hg
      _ = A * 1 := (mul_one A).symm
      _ ≤ A * (‖t‖ / ρ) ^ 2 := mul_le_mul_of_nonneg_left h1 hA0

/-- **The arithmetic of eq:interacting-local-constant-removal** (QED3.tex 31a47c5 l.18308–18313):
with `A = 2 C_d M³ e^{-(κ+1)d}`, `ρ_X = e^{-1+ε} / (3 M (d + 3) G)` (`e = e_j`, `G = |∂B_j|_∞`,
`s_X = M(d + 3)`) and eq:interacting-probe-derivative `e G ≤ a_j² a_*^{-3/2} C_β`,
`A (t / ρ_X)² ≤ 18 C_d M⁵ C_β² (d + 3)² e^{-(κ+1)d} t² e^{-2ε} a_j⁴ a_*^{-3}`. -/
theorem mul_div_sq_le_localConstantRemoval {Cd M d κ G e ε aj as Cβ t : ℝ} (hCd : 0 ≤ Cd)
    (hM : 0 ≤ M) (hG : 0 ≤ G) (he : 0 < e) (has : 0 ≤ as)
    (hder : e * G ≤ aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ) :
    2 * Cd * M ^ 3 * Real.exp (-(κ + 1) * d) * (t / (e ^ (-1 + ε) / (3 * (M * (d + 3)) * G))) ^ 2 ≤
      18 * Cd * M ^ 5 * Cβ ^ 2 * (d + 3) ^ 2 * Real.exp (-(κ + 1) * d) * t ^ 2 * e ^ (-2 * ε) *
        aj ^ 4 * as ^ (-3 : ℝ) := by
  have hu : (e ^ (-1 + ε))⁻¹ ^ 2 = e ^ 2 * e ^ (-2 * ε) := by
    have h1 : (e ^ (-1 + ε))⁻¹ = e * e ^ (-ε) := by
      rw [← Real.rpow_neg he.le, show -(-1 + ε) = 1 + -ε by ring, Real.rpow_add he,
        Real.rpow_one]
    have h2 : (e ^ (-ε)) ^ 2 = e ^ (-2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
      congr 1
      push_cast
      ring
    rw [h1, mul_pow, h2]
  have has2 : (as ^ (-(3 / 2 : ℝ))) ^ 2 = as ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul has]
    congr 1
    push_cast
    ring
  have hq : t / (e ^ (-1 + ε) / (3 * (M * (d + 3)) * G)) =
      t * (3 * (M * (d + 3)) * G) * (e ^ (-1 + ε))⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv]
  have hsq : (e * G) ^ 2 ≤ (aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg he.le hG) hder 2
  have hK : 0 ≤ 18 * Cd * M ^ 5 * (d + 3) ^ 2 * Real.exp (-(κ + 1) * d) * t ^ 2 *
      e ^ (-2 * ε) := by positivity
  calc 2 * Cd * M ^ 3 * Real.exp (-(κ + 1) * d) * (t / (e ^ (-1 + ε) / (3 * (M * (d + 3)) * G))) ^ 2
      = 18 * Cd * M ^ 5 * (d + 3) ^ 2 * Real.exp (-(κ + 1) * d) * t ^ 2 * G ^ 2 *
          (e ^ (-1 + ε))⁻¹ ^ 2 := by
        rw [hq]
        ring
    _ = 18 * Cd * M ^ 5 * (d + 3) ^ 2 * Real.exp (-(κ + 1) * d) * t ^ 2 * e ^ (-2 * ε) *
          (e * G) ^ 2 := by
        rw [hu]
        ring
    _ ≤ 18 * Cd * M ^ 5 * (d + 3) ^ 2 * Real.exp (-(κ + 1) * d) * t ^ 2 * e ^ (-2 * ε) *
          (aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ) ^ 2 := mul_le_mul_of_nonneg_left hsq hK
    _ = 18 * Cd * M ^ 5 * Cβ ^ 2 * (d + 3) ^ 2 * Real.exp (-(κ + 1) * d) * t ^ 2 * e ^ (-2 * ε) *
          aj ^ 4 * as ^ (-3 : ℝ) := by
        rw [mul_pow, mul_pow, has2]
        ring

/-- **Reduction of eq:interacting-local-constant-removal** (QED3.tex 31a47c5 l.18285–18313).
PREMISES (named first): the gauge identity `g = f(t)` when `|t| < ρ_X` (l.18285–18298, for
`g = E_j^det(X, t B_j)` and `f(z) = E_j^d(X, z B_X) - E_j^d(X, 0)`); `f` complex differentiable
and even on `|z| < ρ_X`; the local determinant bound `2 C_d M³ e^{-(κ+1)d}` for `f` on the disc and
for `g`; eq:interacting-probe-derivative `e_j G ≤ a_j² a_*^{-3/2} C_β` (`G = |∂B_j|_∞ > 0`,
`ρ_X = e_j^{-1+ε} / (3 M (d + 3) G)`). Then
`|g| ≤ 18 C_d M⁵ C_β² (d + 3)² e^{-(κ+1)d} |t|² e_j^{-2ε} a_j⁴ a_*^{-3}`. NOT the source
statement. -/
theorem norm_le_localConstantRemoval {f : ℂ → ℂ} {t g : ℂ} {Cd M d κ G e ε aj as Cβ : ℝ}
    (hgauge : ‖t‖ < e ^ (-1 + ε) / (3 * (M * (d + 3)) * G) → g = f t)
    (hd' : DifferentiableOn ℂ f (ball 0 (e ^ (-1 + ε) / (3 * (M * (d + 3)) * G))))
    (heven : ∀ w ∈ ball (0 : ℂ) (e ^ (-1 + ε) / (3 * (M * (d + 3)) * G)), f (-w) = f w)
    (hf0 : f 0 = 0)
    (hA : ∀ w ∈ ball (0 : ℂ) (e ^ (-1 + ε) / (3 * (M * (d + 3)) * G)),
      ‖f w‖ ≤ 2 * Cd * M ^ 3 * Real.exp (-(κ + 1) * d))
    (hg : ‖g‖ ≤ 2 * Cd * M ^ 3 * Real.exp (-(κ + 1) * d))
    (hder : e * G ≤ aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ) (hCd : 0 ≤ Cd) (hM : 0 < M)
    (hd : 0 ≤ d) (hG : 0 < G) (he : 0 < e) (has : 0 ≤ as) :
    ‖g‖ ≤ 18 * Cd * M ^ 5 * Cβ ^ 2 * (d + 3) ^ 2 * Real.exp (-(κ + 1) * d) * ‖t‖ ^ 2 *
      e ^ (-2 * ε) * aj ^ 4 * as ^ (-3 : ℝ) := by
  have hρ : 0 < e ^ (-1 + ε) / (3 * (M * (d + 3)) * G) := by
    have := Real.rpow_pos_of_pos he (-1 + ε)
    positivity
  exact (norm_le_mul_div_sq_of_eq_of_even hgauge hρ hd' heven hf0 hA hg).trans
    (mul_div_sq_le_localConstantRemoval hCd hM.le hG.le he has hder)

/-- **The polynomial prefactor** (QED3.tex 31a47c5 l.18318): `(d + 3)² e^{-(κ+1)d} ≤ 9 e^{-κ₀ d}`
for `d ≥ 0` and `κ₀ ≤ κ + 1/3`, from `(1 + d/3)² ≤ e^{2d/3}`. -/
theorem sq_add_three_mul_exp_neg_le {d κ κ₀ : ℝ} (hd : 0 ≤ d) (hκ : κ₀ ≤ κ + 1 / 3) :
    (d + 3) ^ 2 * Real.exp (-(κ + 1) * d) ≤ 9 * Real.exp (-κ₀ * d) := by
  have h1 : 1 + d / 3 ≤ Real.exp (d / 3) := by linarith [Real.add_one_le_exp (d / 3)]
  have h2 : (1 + d / 3) ^ 2 ≤ Real.exp (d / 3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : Real.exp (d / 3) ^ 2 = Real.exp (2 * d / 3) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : (d + 3) ^ 2 ≤ 9 * Real.exp (2 * d / 3) := by nlinarith [h2, h3]
  calc (d + 3) ^ 2 * Real.exp (-(κ + 1) * d)
      ≤ 9 * Real.exp (2 * d / 3) * Real.exp (-(κ + 1) * d) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 9 * Real.exp (-(κ + 1 / 3) * d) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ 9 * Real.exp (-κ₀ * d) := by
        gcongr

/-- **The hypotheses of `norm_le_mul_div_sq_of_eq_of_even` hold, with equality in its conclusion**
(witness): `f(z) = z²` is complex differentiable and even, `f 0 = 0`, `|f| ≤ ρ²` on `|z| < ρ`, and
for `g = t²`, `|t| < ρ`, the bound `|g| ≤ ρ² (|t| / ρ)²` is an equality. -/
theorem sq_witness_localConstantRemoval {ρ : ℝ} (hρ : 0 < ρ) {t : ℂ} (ht : ‖t‖ < ρ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) (ball 0 ρ) ∧ (∀ w ∈ ball (0 : ℂ) ρ, (-w) ^ 2 = w ^ 2) ∧
      (∀ w ∈ ball (0 : ℂ) ρ, ‖w ^ 2‖ ≤ ρ ^ 2) ∧ ‖t ^ 2‖ ≤ ρ ^ 2 ∧
      ‖t ^ 2‖ = ρ ^ 2 * (‖t‖ / ρ) ^ 2 := by
  have hsq : ∀ w ∈ ball (0 : ℂ) ρ, ‖w ^ 2‖ ≤ ρ ^ 2 := fun w hw ↦ by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.1 hw).le 2
  refine ⟨(differentiable_pow 2).differentiableOn, fun w _ ↦ neg_sq w, hsq,
    hsq t (mem_ball_zero_iff.2 ht), ?_⟩
  rw [norm_pow, div_pow, mul_div_assoc', mul_comm (ρ ^ 2), mul_div_assoc,
    div_self (pow_ne_zero 2 hρ.ne'), mul_one]

end AbelianGauge
