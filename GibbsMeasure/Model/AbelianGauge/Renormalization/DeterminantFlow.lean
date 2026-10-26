/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The determinant activities along the flow

Each block integration produces a determinant `δZ_j`, whose normalized quotient is the
exponential of local determinant activities, `δZ_j(a)/δZ_j(0) = exp ∑_X E_j^det(X, a)`
(`Model/ChamberDirac/LocalDeterminant`). Along the flow these activities are carried to coarser
levels by reblocking, `𝔓_{j+1}(Y) = ∑_{X̄^L = LY} (𝔓_j(X) + E_j^det(X))`, `𝔓_0 = 0`. This file
proves the two facts used for them:

* `AbelianGauge.DeterminantFlow.norm_le_of_recursion` (the accumulated bound): if
  `|E_j(X)| ≤ C e^{-κ d(X)}`, the reblocking sums obey
  `∑_{X̄^L = LY} e^{-κ d(X)} ≤ c e^{-Λ d(Y)}` with `κ ≤ Λ` and `c e^{-(Λ - κ)} ≤ 1/2`, and the
  fibres of polymers with `d(Y) ≥ 1` consist of polymers with `d(X) ≥ 1`, then
  `|𝔓_j(Y)| ≤ C e^{-κ d(Y)}` for every `j` and every `Y` with `d(Y) ≥ 1`: the weighted suprema
  satisfy `q_{j+1} ≤ (q_j + C)/2`, `q_0 = 0`. With `C = 2 C_d M³` (the bound of
  `E^det = E^d(·, a) - E^d(·, 0)`), `Λ = L (κ - κ₀ - 1)` and `c = c_rb L³` this is the bound
  `|𝔓_j(X, C)| ≤ 2 C_d M³ e^{-κ d_M(X)}`, `d_M(X) ≥ 1`.
* `AbelianGauge.DeterminantFlow.sum_eq_sum_range_sum` (the summed telescope): when every polymer
  of level `j` has exactly one reblocked image, `∑_X 𝔓_k(X) = ∑_{j < k} ∑_X E_j(X)`.
* `AbelianGauge.DeterminantFlow.div_eq_exp_sum_mul_div` (the determinant telescope): for the
  one-step identities `x_{j+1} = c_{j+1} x_j / z_j` at a connection and at zero and the normalized
  quotients `z_j / z⁰_j = exp e_j`, `x_0 / x⁰_0 = exp (∑_{j < k} e_j) · x_k / x⁰_k`: the fine
  determinant ratio is the exponential of the accumulated activities times the terminal one.

## References

* RRM1: *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §6.1,
  (interacting-P-recursion), (interacting-P-bound), (interacting-determinant-telescope),
  (interacting-P-telescope).
-/

@[expose] public section

open Finset Real

namespace AbelianGauge.DeterminantFlow

/-- **One reblocking step**: if `‖f X‖ ≤ B e^{-κ d(X)}` on the fibre of `Y`, the reblocking sum
obeys `∑ e^{-κ d(X)} ≤ c e^{-Λ d(Y)}`, `κ ≤ Λ`, `c e^{-(Λ - κ)} ≤ 1/2` and `d(Y) ≥ 1`, then
`‖∑_X f X‖ ≤ B/2 · e^{-κ d(Y)}`. -/
theorem norm_sum_le_half {α E : Type*} [SeminormedAddCommGroup E] (s : Finset α) (f : α → E)
    (d : α → ℝ) (dY κ Λ c B : ℝ) (hB : 0 ≤ B) (hf : ∀ X ∈ s, ‖f X‖ ≤ B * exp (-(κ * d X)))
    (hrb : ∑ X ∈ s, exp (-(κ * d X)) ≤ c * exp (-(Λ * dY))) (hκΛ : κ ≤ Λ)
    (hc : c * exp (-(Λ - κ)) ≤ 1 / 2) (hY : 1 ≤ dY) :
    ‖∑ X ∈ s, f X‖ ≤ B / 2 * exp (-(κ * dY)) := by
  have hc0 : 0 ≤ c * exp (-(Λ * dY)) :=
    (sum_nonneg fun X _ ↦ (exp_pos _).le).trans hrb
  have hc0' : 0 ≤ c := by
    by_contra h
    push Not at h
    nlinarith [exp_pos (-(Λ * dY))]
  have hsplit : exp (-(Λ * dY)) = exp (-((Λ - κ) * dY)) * exp (-(κ * dY)) := by
    rw [← exp_add]
    ring_nf
  have hmono : exp (-((Λ - κ) * dY)) ≤ exp (-(Λ - κ)) :=
    exp_le_exp.2 (by nlinarith [sub_nonneg.2 hκΛ])
  calc ‖∑ X ∈ s, f X‖ ≤ ∑ X ∈ s, B * exp (-(κ * d X)) :=
        (norm_sum_le _ _).trans (sum_le_sum hf)
    _ = B * ∑ X ∈ s, exp (-(κ * d X)) := (mul_sum _ _ _).symm
    _ ≤ B * (c * exp (-(Λ * dY))) := mul_le_mul_of_nonneg_left hrb hB
    _ = B * (c * exp (-((Λ - κ) * dY))) * exp (-(κ * dY)) := by rw [hsplit]; ring
    _ ≤ B * (c * exp (-(Λ - κ))) * exp (-(κ * dY)) := by gcongr
    _ ≤ B * (1 / 2) * exp (-(κ * dY)) := by gcongr
    _ = B / 2 * exp (-(κ * dY)) := by ring

/-- **The accumulated determinant activities** (RRM1 (interacting-P-bound)): for the recursion
`𝔓_{j+1}(Y) = ∑_{X ∈ fib_j(Y)} (𝔓_j(X) + E_j(X))`, `𝔓_0 = 0`, with `‖E_j(X)‖ ≤ C e^{-κ d_j(X)}`,
reblocking sums `∑_{X ∈ fib_j(Y)} e^{-κ d_j(X)} ≤ c e^{-Λ d_{j+1}(Y)}` (`κ ≤ Λ`,
`c e^{-(Λ - κ)} ≤ 1/2`) for `d_{j+1}(Y) ≥ 1`, and fibres of polymers with `d_{j+1}(Y) ≥ 1`
consisting of polymers with `d_j(X) ≥ 1`, every `𝔓_j(Y)` with `d_j(Y) ≥ 1` has
`‖𝔓_j(Y)‖ ≤ C e^{-κ d_j(Y)}`. -/
theorem norm_le_of_recursion {P : ℕ → Type*} {E : Type*} [SeminormedAddCommGroup E]
    (fib : ∀ j, P (j + 1) → Finset (P j)) (d : ∀ j, P j → ℝ) (𝔓 Act : ∀ j, P j → E)
    {κ Λ c C : ℝ} (hC : 0 ≤ C) (hκΛ : κ ≤ Λ) (hc : c * exp (-(Λ - κ)) ≤ 1 / 2)
    (h0 : ∀ X, 𝔓 0 X = 0)
    (hrec : ∀ j Y, 𝔓 (j + 1) Y = ∑ X ∈ fib j Y, (𝔓 j X + Act j X))
    (hAct : ∀ j X, ‖Act j X‖ ≤ C * exp (-(κ * d j X)))
    (hrb : ∀ j Y, 1 ≤ d (j + 1) Y → ∑ X ∈ fib j Y, exp (-(κ * d j X)) ≤
      c * exp (-(Λ * d (j + 1) Y)))
    (hfib : ∀ j Y, 1 ≤ d (j + 1) Y → ∀ X ∈ fib j Y, 1 ≤ d j X) :
    ∀ j Y, 1 ≤ d j Y → ‖𝔓 j Y‖ ≤ C * exp (-(κ * d j Y)) := by
  intro j
  induction j with
  | zero =>
    intro Y _
    rw [h0, norm_zero]
    positivity
  | succ j ih =>
    intro Y hY
    rw [hrec]
    have h := norm_sum_le_half (fib j Y) (fun X ↦ 𝔓 j X + Act j X) (d j) (d (j + 1) Y) κ Λ c
      (C + C) (by linarith) (fun X hX ↦ by
        calc ‖𝔓 j X + Act j X‖ ≤ ‖𝔓 j X‖ + ‖Act j X‖ := norm_add_le _ _
          _ ≤ C * exp (-(κ * d j X)) + C * exp (-(κ * d j X)) :=
              add_le_add (ih X (hfib j Y hY X hX)) (hAct j X)
          _ = (C + C) * exp (-(κ * d j X)) := by ring) (hrb j Y hY) hκΛ hc hY
    calc _ ≤ (C + C) / 2 * exp (-(κ * d (j + 1) Y)) := h
      _ = C * exp (-(κ * d (j + 1) Y)) := by ring

/-- **The summed recursion** (RRM1 (interacting-P-telescope)): when the fibres of the reblocking
are those of a map `img_j` (every polymer has exactly one reblocked image), the total
accumulated activity at level `k` is `∑_{j < k} ∑_X E_j(X)`. -/
theorem sum_eq_sum_range_sum {P : ℕ → Type*} [∀ j, Fintype (P j)] [∀ j, DecidableEq (P j)]
    {E : Type*} [AddCommMonoid E] (img : ∀ j, P j → P (j + 1)) (𝔓 Act : ∀ j, P j → E)
    (h0 : ∀ X, 𝔓 0 X = 0)
    (hrec : ∀ j Y, 𝔓 (j + 1) Y = ∑ X ∈ univ.filter (fun X ↦ img j X = Y), (𝔓 j X + Act j X))
    (k : ℕ) : ∑ X, 𝔓 k X = ∑ j ∈ range k, ∑ X, Act j X := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    simp_rw [hrec]
    rw [Finset.sum_fiberwise (s := univ) (g := img k) (f := fun X ↦ 𝔓 k X + Act k X),
      sum_add_distrib, ih, sum_range_succ]

/-- **The determinant telescope** (RRM1 (interacting-determinant-telescope)): if the
determinants at a connection and at zero obey the one-step identities
`x_{j+1} = c_{j+1} x_j / z_j`, `x⁰_{j+1} = c_{j+1} x⁰_j / z⁰_j` with nonzero values and the
normalized quotients are `z_j / z⁰_j = exp e_j`, then
`x_0 / x⁰_0 = exp (∑_{j < k} e_j) · x_k / x⁰_k`. -/
theorem div_eq_exp_sum_mul_div (x x₀ z z₀ c e : ℕ → ℂ) (hx₀ : ∀ j, x₀ j ≠ 0)
    (hz₀ : ∀ j, z₀ j ≠ 0) (hc : ∀ j, c j ≠ 0) (hx : ∀ j, x (j + 1) = c (j + 1) * x j / z j)
    (hx0 : ∀ j, x₀ (j + 1) = c (j + 1) * x₀ j / z₀ j) (hz : ∀ j, z j / z₀ j = Complex.exp (e j))
    (k : ℕ) : x 0 / x₀ 0 = Complex.exp (∑ j ∈ range k, e j) * (x k / x₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, sum_range_succ, Complex.exp_add, hx, hx0, ← hz k]
    have hz' : z k ≠ 0 := by
      intro h0
      have := hz k
      rw [h0, zero_div] at this
      exact Complex.exp_ne_zero _ this.symm
    field_simp [hx₀ k, hz₀ k, hc (k + 1), hz']

end AbelianGauge.DeterminantFlow
