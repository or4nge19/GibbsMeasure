/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.MassLinkJunction

/-!
# The junction estimate from the common reading and the windows of the lower flow

QED3_supplement.tex 4c4750b, Proposition 6.3 (d) (l.4957–4964) by the argument of Step 5
(l.5075–5096) with the two flows exchanged. The print's Step 7 (l.5114–5127) follows the flow of
`(m_b; τ)` from `τ = φ_N(m_c)` to `τ = φ_N(m_b)` and uses slope one (a) for THAT flow. Here the
flow of `(m_c; τ)` is followed instead, from its tuned point `τ = φ_N(m_c)` (stop mass `0`) to
`τ = φ_N(m_b)`: slope one is asked of the flow of `m_c` only, and of the flow of `m_b` only its
reading (b) and its windows `w_k/8` at the ONE added mass `τ = φ_N(m_b)` (l.5121). Real numbers
and real sequences only. This file owns:

* `AbelianGauge.abs_le_of_mul_sq_eq`: the one-level bound behind the exchange, from the identity
  of the two readings;
* `AbelianGauge.neg_div_le_of_commonReading_of_window`: the junction estimate.

Nothing here is a claim about a mass gap.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3 l.4927–4965, proof Steps 5 and 7, l.5075–5096,
  l.5114–5127.
-/

@[expose] public section

namespace AbelianGauge

/-- **One level of the exchanged link**. Real numbers only. Let `B₁ ≥ 1/2`, `B₂ = B₁ + S` with
`0 ≤ S ≤ w/2`, `w ≥ 0`, and `|U| ≤ w/8 + δ`. If `U B₂² = V B₁² + B₁ B₂ S` (the identity of two
readings of one number, `U`, `V` the two masses less their errors, `B_i = b + m_i a` and
`S = (m₂ - m₁) a`), then `|V| ≤ (w/8 + δ)(1 + w)² + (1 + w) w/2` and
`V ≤ (w/8 + δ)(1 + w)²`. The ratio `B₂/B₁` is at most `1 + w` because `B₁ ≥ 1/2`. -/
theorem abs_le_of_mul_sq_eq {B₁ B₂ S U V w δ : ℝ} (hB₁ : 1 / 2 ≤ B₁) (hB₂ : B₂ = B₁ + S)
    (hS0 : 0 ≤ S) (hS : S ≤ w / 2) (hw : 0 ≤ w) (hU : |U| ≤ w / 8 + δ)
    (h : U * B₂ ^ 2 = V * B₁ ^ 2 + B₁ * B₂ * S) :
    |V| ≤ (w / 8 + δ) * (1 + w) ^ 2 + (1 + w) * (w / 2) ∧ V ≤ (w / 8 + δ) * (1 + w) ^ 2 := by
  have hB1 : 0 < B₁ := by linarith
  have hB2 : 0 ≤ B₂ := by
    rw [hB₂]
    linarith
  have h1w : 0 ≤ 1 + w := by linarith
  have hSw : S ≤ w * B₁ := by
    have := mul_le_mul_of_nonneg_left hB₁ hw
    linarith
  have hB2le : B₂ ≤ B₁ * (1 + w) := by
    rw [hB₂, mul_add, mul_one, mul_comm B₁ w]
    linarith
  have hsq : B₂ ^ 2 ≤ (B₁ * (1 + w)) ^ 2 := pow_le_pow_left₀ hB2 hB2le 2
  have hc0 : 0 ≤ w / 8 + δ := (abs_nonneg U).trans hU
  have hP0 : 0 ≤ B₁ * B₂ * S := mul_nonneg (mul_nonneg hB1.le hB2) hS0
  have hP : B₁ * B₂ * S ≤ B₁ * (B₁ * (1 + w)) * (w / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hB2le hB1.le) hS hS0
      (mul_nonneg hB1.le (mul_nonneg hB1.le h1w))
  have hUB : |U| * B₂ ^ 2 ≤ (w / 8 + δ) * (B₁ * (1 + w)) ^ 2 :=
    mul_le_mul hU hsq (sq_nonneg _) hc0
  have hV : V * B₁ ^ 2 = U * B₂ ^ 2 - B₁ * B₂ * S := by linear_combination (-1 : ℝ) * h
  have hsqpos : 0 < B₁ ^ 2 := pow_pos hB1 2
  constructor
  · have e1 : |V| * B₁ ^ 2 = |V * B₁ ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg B₁)]
    have h3 : |V| * B₁ ^ 2 ≤ ((w / 8 + δ) * (1 + w) ^ 2 + (1 + w) * (w / 2)) * B₁ ^ 2 := by
      rw [e1, hV]
      calc |U * B₂ ^ 2 - B₁ * B₂ * S| ≤ |U * B₂ ^ 2| + |B₁ * B₂ * S| := abs_sub _ _
        _ = |U| * B₂ ^ 2 + B₁ * B₂ * S := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg B₂), abs_of_nonneg hP0]
        _ ≤ (w / 8 + δ) * (B₁ * (1 + w)) ^ 2 + B₁ * (B₁ * (1 + w)) * (w / 2) :=
          add_le_add hUB hP
        _ = ((w / 8 + δ) * (1 + w) ^ 2 + (1 + w) * (w / 2)) * B₁ ^ 2 := by ring
    exact le_of_mul_le_mul_right h3 hsqpos
  · have h4 : V * B₁ ^ 2 ≤ ((w / 8 + δ) * (1 + w) ^ 2) * B₁ ^ 2 := by
      rw [hV]
      calc U * B₂ ^ 2 - B₁ * B₂ * S ≤ U * B₂ ^ 2 := sub_le_self _ hP0
        _ ≤ |U| * B₂ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self U) (sq_nonneg _)
        _ ≤ (w / 8 + δ) * (B₁ * (1 + w)) ^ 2 := hUB
        _ = ((w / 8 + δ) * (1 + w) ^ 2) * B₁ ^ 2 := by ring
    exact le_of_mul_le_mul_right h4 hsqpos

/-- **The junction estimate from the common reading and the windows of the lower flow**
(QED3_supplement.tex 4c4750b, Proposition 6.3 (d), l.4957–4964, by the argument of Step 5,
l.5075–5096, with the two flows exchanged; it replaces the use of slope one for the lower flow in
Step 7, l.5122–5127). Real sequences only. Let `1 ≤ K`, `0 ≤ m₁ ≤ m₂` and
`m₂ - m₁ ≤ w_K/(2 a_K)`; for `k ≤ K` let `a_k > 0`, `w_K a_k ≤ a_K w_k`, `2 δ_k ≤ w_k/8` and
`w_k ≤ 1/8`; let `b_k ≥ 1/2` for `1 ≤ k ≤ K`. The running masses `u` (the flow of `m₁`) and `v`
(the flow of `m₂`), both from ONE added mass, have one common reading `z` as in
`link_of_commonReading`, with `v_0 = u_0 - (m₂ - m₁) a_0`. If `|u_k| ≤ w_k/8` for `k ≤ K` (the
tuned flow of `m₁`, controlled and not necessarily zero at this stop) and, whenever
`|v_j| ≤ w_j` for `j < K`, `v_K = -(a_K Δ (1 + θ))` with `|θ| ≤ κ/15` (slope one for the flow of
`m₂` against its own tuned flow, whose stop mass is `0`; `Δ = φ(m₂) - φ(m₁)`), where `κ ≤ 1/48`
and `δ_K ≤ κ w_K/10⁴`, then `Δ ≥ -(w_K/a_K)/6`. Proof: by induction on the level the readings
give `|v_k| ≤ w_k` (`abs_le_of_mul_sq_eq`); at the stop they give
`v_K ≤ δ_K + (w_K/8 + δ_K)(1 + w_K)²`, and `1 + θ ≥ 719/720`. -/
theorem neg_div_le_of_commonReading_of_window {K : ℕ} {m₁ m₂ Δ κ : ℝ} {a b w δ z u v : ℕ → ℝ}
    (hK : 1 ≤ K) (hm₁ : 0 ≤ m₁) (hs : m₁ ≤ m₂) (hsK : m₂ - m₁ ≤ w K / (2 * a K))
    (ha : ∀ k ≤ K, 0 < a k) (hb : ∀ k, 1 ≤ k → k ≤ K → 1 / 2 ≤ b k)
    (haw : ∀ k ≤ K, w K * a k ≤ a K * w k) (hδ : ∀ k ≤ K, 2 * δ k ≤ w k / 8)
    (hw8 : ∀ k ≤ K, w k ≤ 1 / 8)
    (hu : ∀ k, 1 ≤ k → k ≤ K → (∀ j < k, |u j| ≤ w j) → ∃ x, |x| ≤ δ k ∧
      z k = b k * (m₁ * a k) / (b k + m₁ * a k) + b k ^ 2 / (b k + m₁ * a k) ^ 2 * (u k - x))
    (hv : ∀ k, 1 ≤ k → k ≤ K → (∀ j < k, |v j| ≤ w j) → ∃ x, |x| ≤ δ k ∧
      z k = b k * (m₂ * a k) / (b k + m₂ * a k) + b k ^ 2 / (b k + m₂ * a k) ^ 2 * (v k - x))
    (hu8 : ∀ k ≤ K, |u k| ≤ w k / 8) (hv0 : v 0 = u 0 - (m₂ - m₁) * a 0)
    (hκ : κ ≤ 1 / 48) (hδK : δ K ≤ κ * w K / 10000)
    (hslope : (∀ j < K, |v j| ≤ w j) → ∃ θ, |θ| ≤ κ / 15 ∧ v K = -(a K * Δ * (1 + θ))) :
    -(w K / a K / 6) ≤ Δ := by
  have hw0 : ∀ k ≤ K, 0 ≤ w k := fun k hk ↦ by
    have := abs_nonneg (u k)
    linarith [hu8 k hk]
  have hsa : ∀ k ≤ K, (m₂ - m₁) * a k ≤ w k / 2 := fun k hk ↦ by
    have haK := ha K le_rfl
    have h1 := mul_le_mul_of_nonneg_right hsK (ha k hk).le
    have h2 : w K / (2 * a K) * a k ≤ w k / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith [haw k hk]
    linarith
  -- the identity of the two readings and the bounds at a level `1 ≤ k ≤ K`
  have hstep : ∀ k, 1 ≤ k → k ≤ K → ∀ x₁ x₂ : ℝ, |x₁| ≤ δ k →
      z k = b k * (m₁ * a k) / (b k + m₁ * a k) + b k ^ 2 / (b k + m₁ * a k) ^ 2 * (u k - x₁) →
      z k = b k * (m₂ * a k) / (b k + m₂ * a k) + b k ^ 2 / (b k + m₂ * a k) ^ 2 * (v k - x₂) →
      |v k - x₂| ≤ (w k / 8 + δ k) * (1 + w k) ^ 2 + (1 + w k) * (w k / 2) ∧
        v k - x₂ ≤ (w k / 8 + δ k) * (1 + w k) ^ 2 := by
    intro k hk1 hk x₁ x₂ hx₁ h1 h2
    have hbk : 1 / 2 ≤ b k := hb k hk1 hk
    have hbk0 : 0 < b k := by linarith
    have hak := ha k hk
    have hB1 : 0 < b k + m₁ * a k := by
      have := mul_nonneg hm₁ hak.le
      linarith
    have hB2 : 0 < b k + m₂ * a k := by
      have := mul_nonneg (hm₁.trans hs) hak.le
      linarith
    have E1 : z k * (b k + m₁ * a k) ^ 2 =
        b k * (m₁ * a k) * (b k + m₁ * a k) + b k ^ 2 * (u k - x₁) := by
      obtain ⟨B, hB⟩ : ∃ B, B = b k + m₁ * a k := ⟨_, rfl⟩
      have hi : B⁻¹ * B = 1 := inv_mul_cancel₀ (by rw [hB]; exact hB1.ne')
      rw [h1, ← hB]
      linear_combination (b k * (m₁ * a k) * B + b k ^ 2 * (u k - x₁) * (B⁻¹ * B + 1)) * hi
    have E2 : z k * (b k + m₂ * a k) ^ 2 =
        b k * (m₂ * a k) * (b k + m₂ * a k) + b k ^ 2 * (v k - x₂) := by
      obtain ⟨B, hB⟩ : ∃ B, B = b k + m₂ * a k := ⟨_, rfl⟩
      have hi : B⁻¹ * B = 1 := inv_mul_cancel₀ (by rw [hB]; exact hB2.ne')
      rw [h2, ← hB]
      linear_combination (b k * (m₂ * a k) * B + b k ^ 2 * (v k - x₂) * (B⁻¹ * B + 1)) * hi
    have E3 : b k ^ 2 * ((u k - x₁) * (b k + m₂ * a k) ^ 2) =
        b k ^ 2 * ((v k - x₂) * (b k + m₁ * a k) ^ 2 +
          (b k + m₁ * a k) * (b k + m₂ * a k) * ((m₂ - m₁) * a k)) := by
      linear_combination (-(b k + m₂ * a k) ^ 2) * E1 + (b k + m₁ * a k) ^ 2 * E2
    have E4 := mul_left_cancel₀ (pow_ne_zero 2 hbk0.ne') E3
    have hmB : 1 / 2 ≤ b k + m₁ * a k := by
      have := mul_nonneg hm₁ hak.le
      linarith
    exact abs_le_of_mul_sq_eq (B₁ := b k + m₁ * a k) (B₂ := b k + m₂ * a k)
      (S := (m₂ - m₁) * a k) hmB (by ring) (mul_nonneg (sub_nonneg.2 hs) hak.le) (hsa k hk)
      (hw0 k hk) ((abs_sub _ _).trans (add_le_add (hu8 k hk) hx₁)) E4
  have hsq8 : ∀ k ≤ K, (1 + w k) ^ 2 ≤ 81 / 64 := fun k hk ↦ by
    have h0 := hw0 k hk
    have h8 := hw8 k hk
    calc (1 + w k) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = 81 / 64 := by norm_num
  -- the windows of `v`, by strong induction on the level
  have key : ∀ k, k ≤ K → |v k| ≤ w k := by
    intro k
    refine Nat.strong_induction_on (motive := fun k ↦ k ≤ K → |v k| ≤ w k) k ?_
    intro k ih hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h1 := abs_le.1 (hu8 0 (Nat.zero_le _))
      have h2 := hsa 0 (Nat.zero_le _)
      have h3 : 0 ≤ (m₂ - m₁) * a 0 := mul_nonneg (by linarith) (ha 0 (Nat.zero_le _)).le
      have h4 := hw0 0 (Nat.zero_le _)
      rw [hv0, abs_le]
      constructor <;> linarith [h1.1, h1.2]
    · obtain ⟨x₁, hx₁, h1⟩ := hu k hk1 hk fun j hj ↦
        (hu8 j (by omega)).trans (by linarith [hw0 j (by omega)])
      obtain ⟨x₂, hx₂, h2⟩ := hv k hk1 hk fun j hj ↦ ih j hj (by omega)
      have h3 := (hstep k hk1 hk x₁ x₂ hx₁ h1 h2).1
      have h5 : |v k| ≤ |v k - x₂| + |x₂| := by
        have := abs_add_le (v k - x₂) x₂
        rwa [sub_add_cancel] at this
      have hw0k := hw0 k hk
      have hw8k := hw8 k hk
      have hδk := hδ k hk
      have hδ0k : 0 ≤ δ k := (abs_nonneg x₂).trans hx₂
      have hc : (w k / 8 + δ k) * (1 + w k) ^ 2 ≤ (w k / 8 + δ k) * (81 / 64) :=
        mul_le_mul_of_nonneg_left (hsq8 k hk) (by linarith)
      have hd : (1 + w k) * (w k / 2) ≤ 9 / 8 * (w k / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
  -- the stop
  obtain ⟨θ, hθ, hsl⟩ := hslope fun j hj ↦ key j hj.le
  obtain ⟨x₁, hx₁, h1⟩ := hu K hK le_rfl fun j hj ↦
    (hu8 j hj.le).trans (by linarith [hw0 j hj.le])
  obtain ⟨x₂, hx₂, h2⟩ := hv K hK le_rfl fun j hj ↦ key j hj.le
  have h3 := (hstep K hK le_rfl x₁ x₂ hx₁ h1 h2).2
  have hwK := hw0 K le_rfl
  have hδ0K : 0 ≤ δ K := (abs_nonneg x₂).trans hx₂
  have hc : (w K / 8 + δ K) * (1 + w K) ^ 2 ≤ (w K / 8 + δ K) * (81 / 64) :=
    mul_le_mul_of_nonneg_left (hsq8 K le_rfl) (by linarith)
  have hx₂' := (abs_le.1 hx₂).2
  have hvK : v K ≤ δ K + (w K / 8 + δ K) * (81 / 64) := by linarith
  by_contra hcon
  have hlt : Δ < -(w K / a K / 6) := not_le.1 hcon
  have haK := ha K le_rfl
  have ha' : a K ≠ 0 := haK.ne'
  have e1 : a K * (w K / a K) = w K := by field_simp
  have e2 : a K * -(w K / a K / 6) = -(a K * (w K / a K)) / 6 := by ring
  have hX : a K * Δ < -(w K / 6) := by
    have h := mul_lt_mul_of_pos_left hlt haK
    rw [e2, e1] at h
    linarith
  have h1θ : 719 / 720 ≤ 1 + θ := by
    have := (abs_le.1 hθ).1
    linarith
  have hup : a K * Δ * (1 + θ) ≤ a K * Δ * (719 / 720) :=
    mul_le_mul_of_nonpos_left h1θ (by linarith)
  have hκw : κ * w K ≤ 1 / 48 * w K := mul_le_mul_of_nonneg_right hκ hwK
  rw [hsl] at hvK
  linarith

end AbelianGauge
