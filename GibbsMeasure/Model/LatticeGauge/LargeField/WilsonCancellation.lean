/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.WeightedWilson

/-!
# The cancellation identity of the Wilson terms in the large-field step

T. Bałaban, CMP 122 (1989) 355, p. 360, (1.16)–(1.37): the terms of the Wilson action that the
large-field step cancels against the reference law. With `c = g_k⁻²`, the old weight `q`, the
excess `e = q - c`, the new weight `q_new` and cutoffs `ζ₀`, `ζ₁`, `ζ = ζ₀ - ζ₁`, and the old
global, localized, exterior, new, reference-law and critical fields `F`, `F_Z`, `F_O`, `F_N`,
`F_L`, `F₀`, for an action `A(F, w)` linear in its weight `w`:

  `-c A(F_L, ζ₀) - A(F, q) + c A(F₀, ζ₀)
    = -A(F_N, q_new) - A(F_Z, e ζ) - A(F_Z, q ζ₁) - Q/2 + 𝓔`   (RS18 (1.1)),

with the error `𝓔 = c A(F₀, ζ₁) - c r₀ - c r_O - r_e - c r_I - r_N` (`wilsonCancellationError`,
RS18 (1.3)) of the explicit remainders of RS18 (1.2): the localization `r₀` and `r_O` (p. 360
(1.16)–(1.17)), the excess `r_e` (p. 364), the critical expansion `r_I` with the quadratic form `Q`
((1.20), (1.23)–(1.29)) and the new-weight remainder `r_N` ((1.33)–(1.36)).

* `wilsonCancellation_eq`: the identity for every action additive and homogeneous in its weight;
  only `c ≠ 0` is used (`c r_I` contains `Q / 2`). No error is hidden in an unindexed `O(1)`.
* `norm_wilsonCancellationError_le`: `|𝓔| ≤ |c| |A(F₀, ζ₁)| + |c| (|r₀| + |r_O| + |r_I|) + |r_e|
  + |r_N|` (RS18 (1.4)).
* `weightedWilsonActionC_cancellation_eq`: the instance for the carrier's Wilson action
  `weightedWilsonActionC`, linear in its plaquette weight.

The bounds on the remainders are the obligations R1–R6 of the RS18 harvest; this file proves
the bookkeeping only.
-/

@[expose] public section

namespace LatticeGauge.LargeField

variable {𝕜 Φ P : Type*} [NormedField 𝕜]

/-- **The error of the cancellation identity** (RS18 (1.2)–(1.3)):
`𝓔 = c A(F₀, ζ₁) - c r₀ - c r_O - r_e - c r_I - r_N` with
`r₀ = A(F, ζ₀) - A(F_Z, ζ₀)`, `r_O = A(F, 1 - ζ₀) - A(F_O, 1 - ζ₀)`,
`r_e = A(F, e) - A(F_Z, e ζ₀) - A(F_O, e (1 - ζ₀))`, `r_I = A(F_Z, ζ) - A(F₀, ζ) - Q / (2c)`,
`r_N = c A(F_L, ζ₀) + A(F_O, q (1 - ζ₀)) - A(F_N, q_new)`, `e = q - c`, `ζ = ζ₀ - ζ₁`. -/
def wilsonCancellationError (A : Φ → (P → 𝕜) → 𝕜) (c : 𝕜) (q ζ₀ ζ₁ qnew : P → 𝕜)
    (F FZ FO FN FL F₀ : Φ) (Q : 𝕜) : 𝕜 :=
  c * A F₀ ζ₁ - c * (A F ζ₀ - A FZ ζ₀) - c * (A F (1 - ζ₀) - A FO (1 - ζ₀)) -
    (A F (q - fun _ ↦ c) - A FZ ((q - fun _ ↦ c) * ζ₀) -
      A FO ((q - fun _ ↦ c) * (1 - ζ₀))) -
    c * (A FZ (ζ₀ - ζ₁) - A F₀ (ζ₀ - ζ₁) - Q / (2 * c)) -
    (c * A FL ζ₀ + A FO (q * (1 - ζ₀)) - A FN qnew)

/-- **The cancellation identity** (CMP 122b p. 360, RS18 (1.1)): for an action additive and
homogeneous in its weight and `c ≠ 0`,
`-c A(F_L, ζ₀) - A(F, q) + c A(F₀, ζ₀) = -A(F_N, q_new) - A(F_Z, e ζ) - A(F_Z, q ζ₁) - Q/2 + 𝓔`.
The critical action cancels exactly. -/
theorem wilsonCancellation_eq (A : Φ → (P → 𝕜) → 𝕜)
    (hadd : ∀ F w w', A F (w + w') = A F w + A F w')
    (hsmul : ∀ F (a : 𝕜) w, A F (a • w) = a * A F w) {c : 𝕜} (hc : c ≠ 0)
    (q ζ₀ ζ₁ qnew : P → 𝕜) (F FZ FO FN FL F₀ : Φ) (Q : 𝕜) :
    -c * A FL ζ₀ - A F q + c * A F₀ ζ₀ =
      -A FN qnew - A FZ ((q - fun _ ↦ c) * (ζ₀ - ζ₁)) - A FZ (q * ζ₁) - Q / 2 +
        wilsonCancellationError A c q ζ₀ ζ₁ qnew F FZ FO FN FL F₀ Q := by
  have hsub : ∀ F w w', A F (w - w') = A F w - A F w' := fun F w w' ↦ by
    have h := hadd F (w - w') w'
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  set e : P → 𝕜 := q - fun _ ↦ c with he
  -- the splittings of the weights
  have h₁ : A F q = c * A F ζ₀ + c * A F (1 - ζ₀) + A F e := by
    rw [← hsmul, ← hsmul, ← hadd, ← hadd]
    congr 1
    funext p
    simp [he]
    ring
  have h₂ : A FO (q * (1 - ζ₀)) = c * A FO (1 - ζ₀) + A FO (e * (1 - ζ₀)) := by
    rw [← hsmul, ← hadd]
    congr 1
    funext p
    simp [he]
    ring
  have h₃ : A FZ ζ₀ = A FZ (ζ₀ - ζ₁) + A FZ ζ₁ := by
    rw [← hadd, sub_add_cancel]
  have h₄ : A FZ (e * ζ₀) = A FZ (e * (ζ₀ - ζ₁)) + A FZ (e * ζ₁) := by
    rw [← hadd, ← mul_add, sub_add_cancel]
  have h₅ : A FZ (q * ζ₁) = c * A FZ ζ₁ + A FZ (e * ζ₁) := by
    rw [← hsmul, ← hadd]
    congr 1
    funext p
    simp [he]
    ring
  have h₆ : A F₀ (ζ₀ - ζ₁) = A F₀ ζ₀ - A F₀ ζ₁ := hsub F₀ ζ₀ ζ₁
  have hQ : c * (Q / (2 * c)) = Q / 2 := by field_simp
  unfold wilsonCancellationError
  rw [← he, h₁, h₂, h₃, h₄, h₅, h₆]
  linear_combination (-1 : 𝕜) * hQ

/-- **The error is bounded by its remainders** (RS18 (1.4)). -/
theorem norm_wilsonCancellationError_le (A : Φ → (P → 𝕜) → 𝕜) (c : 𝕜) (q ζ₀ ζ₁ qnew : P → 𝕜)
    (F FZ FO FN FL F₀ : Φ) (Q : 𝕜) :
    ‖wilsonCancellationError A c q ζ₀ ζ₁ qnew F FZ FO FN FL F₀ Q‖ ≤
      ‖c‖ * ‖A F₀ ζ₁‖ +
        ‖c‖ * (‖A F ζ₀ - A FZ ζ₀‖ + ‖A F (1 - ζ₀) - A FO (1 - ζ₀)‖ +
          ‖A FZ (ζ₀ - ζ₁) - A F₀ (ζ₀ - ζ₁) - Q / (2 * c)‖) +
        ‖A F (q - fun _ ↦ c) - A FZ ((q - fun _ ↦ c) * ζ₀) -
          A FO ((q - fun _ ↦ c) * (1 - ζ₀))‖ +
        ‖c * A FL ζ₀ + A FO (q * (1 - ζ₀)) - A FN qnew‖ := by
  have key : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : 𝕜,
      ‖x₁ - x₂ - x₃ - x₄ - x₅ - x₆‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ + ‖x₆‖ :=
    fun x₁ x₂ x₃ x₄ x₅ x₆ ↦ by
      have h1 := norm_sub_le (x₁ - x₂ - x₃ - x₄ - x₅) x₆
      have h2 := norm_sub_le (x₁ - x₂ - x₃ - x₄) x₅
      have h3 := norm_sub_le (x₁ - x₂ - x₃) x₄
      have h4 := norm_sub_le (x₁ - x₂) x₃
      have h5 := norm_sub_le x₁ x₂
      linarith
  unfold wilsonCancellationError
  refine (key _ _ _ _ _ _).trans ?_
  simp only [norm_mul]
  linarith

/-! ### The instance: the carrier's Wilson action -/

section Wilson

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
  [LinearOrder ι] (e : ι → X) (τ : A →L[ℂ] ℂ) {Γ : Type*} [Group Γ] [MulAction Γ A]
  [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)

/-- **The cancellation identity for the carrier's Wilson action** `weightedWilsonActionC`, linear
in its plaquette weight (CMP 122b p. 360, RS18 (1.1)), at any background `W`. -/
theorem weightedWilsonActionC_cancellation_eq {c : ℂ} (hc : c ≠ 0)
    (q ζ₀ ζ₁ qnew : LatticePlaquette X ι → ℂ) (F FZ FO FN FL F₀ : LatticeLink X ι → A) (Q : ℂ) :
    -c * weightedWilsonActionC e τ ζ₀ W FL - weightedWilsonActionC e τ q W F +
        c * weightedWilsonActionC e τ ζ₀ W F₀ =
      -weightedWilsonActionC e τ qnew W FN -
        weightedWilsonActionC e τ ((q - fun _ ↦ c) * (ζ₀ - ζ₁)) W FZ -
        weightedWilsonActionC e τ (q * ζ₁) W FZ - Q / 2 +
        wilsonCancellationError (fun Z w ↦ weightedWilsonActionC e τ w W Z) c q ζ₀ ζ₁ qnew
          F FZ FO FN FL F₀ Q :=
  wilsonCancellation_eq (fun Z w ↦ weightedWilsonActionC e τ w W Z)
    (fun Z w w' ↦ by simp [weightedWilsonActionC, add_mul, Finset.sum_add_distrib])
    (fun Z a w ↦ by simp [weightedWilsonActionC, Finset.mul_sum, mul_assoc]) hc
    q ζ₀ ζ₁ qnew F FZ FO FN FL F₀ Q

end Wilson

end LatticeGauge.LargeField
