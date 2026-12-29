/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# One link and the estimate (M)

QED3_supplement.tex 4c4750b, proof of Proposition 6.3, Steps 5–7 (l.5075–5128). Real sequences
and real functions only: the flows, the reading of Proposition 6.3 (b) and slope one enter as
hypotheses in the form in which the print uses them. Here:

* `AbelianGauge.link_of_commonReading` (Step 5, l.5075–5095; Step 7, l.5123–5127): two mass
  sequences read by one common reading `z_k = d_k(μ) + Z_k(μ)(m_k - x)`, the second in the
  windows `w_k/8` and zero at the stop; the first stays in `(3/4) w_k`, and at the stop
  `u_K = s a_K θ' + r` with `1 - w_K ≤ θ' ≤ 1` and `|r| ≤ 2 δ_K`;
* `AbelianGauge.abs_sub_le_of_link` (Step 6, l.5097–5104): slope one and one link give
  `|Δφ - s| ≤ κ s/8 + (11/5) δ/a`;
* `AbelianGauge.abs_sub_sub_le_of_subdivision` (Step 6, l.5105–5112): the increment over a
  segment from the increments over the links of an equal subdivision;
* `AbelianGauge.abs_sub_sub_le_of_slope_one_of_link` (Proposition 6.3 (c), l.4950–4956): the
  estimate (M) from the tuned zero, slope one and the links.
* `AbelianGauge.abs_sub_sub_le_of_commonReading` (Proposition 6.3 (c), Steps 5–6): the estimate
  (M) from the tuned flows, slope one and the common reading (b), the links built inside.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3 l.4927–4965, proof Steps 5–7 l.5075–5128.
-/

@[expose] public section

namespace AbelianGauge

/-- **One link** (QED3_supplement.tex 4c4750b, proof of Proposition 6.3, Step 5, l.5075–5095,
and the same argument in Step 7, l.5123–5127). Real sequences only. Let `1 ≤ K`, `0 ≤ m₁ ≤ m₂`
and `s = m₂ - m₁ ≤ w_K/(2 a_K)`; for `k ≤ K` let `a_k > 0`, `b_k > 0`, `w_K a_k ≤ a_K w_k` (the
print's `a_k/w_k` nondecreasing) and `2 δ_k ≤ w_k/8`; let `b_K ≥ 1/2`. The running masses `u`, `v`
of two flows have one common reading `z`: at every level `1 ≤ k ≤ K` at which the earlier masses
of the flow lie in the windows `|·| ≤ w_j`, `z_k = d_k(μ) + Z_k(μ)(mass_k - x)` with
`|x| ≤ δ_k`, `μ = m_i a_k`, `d_k(μ) = b_k μ/(b_k + μ)` and `Z_k(μ) = b_k²/(b_k + μ)²`
(Proposition 6.3 (b)). If `|v_k| ≤ w_k/8` for `k ≤ K`, `v_K = 0` and `u_0 = v_0 + s a_0`, then
`|u_k| ≤ (3/4) w_k` for `k ≤ K`, and `u_K = s a_K θ' + r` with `1 - w_K ≤ θ' ≤ 1` and
`|r| ≤ 2 δ_K`. -/
theorem link_of_commonReading {K : ℕ} {m₁ m₂ : ℝ} {a b w δ z u v : ℕ → ℝ} (hK : 1 ≤ K)
    (hm₁ : 0 ≤ m₁) (hs : m₁ ≤ m₂) (hsK : m₂ - m₁ ≤ w K / (2 * a K))
    (ha : ∀ k ≤ K, 0 < a k) (hb : ∀ k ≤ K, 0 < b k) (hbK : 1 / 2 ≤ b K)
    (haw : ∀ k ≤ K, w K * a k ≤ a K * w k) (hδ : ∀ k ≤ K, 2 * δ k ≤ w k / 8)
    (hu : ∀ k, 1 ≤ k → k ≤ K → (∀ j < k, |u j| ≤ w j) → ∃ x, |x| ≤ δ k ∧
      z k = b k * (m₁ * a k) / (b k + m₁ * a k) + b k ^ 2 / (b k + m₁ * a k) ^ 2 * (u k - x))
    (hv : ∀ k, 1 ≤ k → k ≤ K → (∀ j < k, |v j| ≤ w j) → ∃ x, |x| ≤ δ k ∧
      z k = b k * (m₂ * a k) / (b k + m₂ * a k) + b k ^ 2 / (b k + m₂ * a k) ^ 2 * (v k - x))
    (hv8 : ∀ k ≤ K, |v k| ≤ w k / 8) (hvK : v K = 0) (hu0 : u 0 = v 0 + (m₂ - m₁) * a 0) :
    (∀ k ≤ K, |u k| ≤ 3 / 4 * w k) ∧
      ∃ θ r, u K = (m₂ - m₁) * a K * θ + r ∧ 1 - w K ≤ θ ∧ θ ≤ 1 ∧ |r| ≤ 2 * δ K := by
  have hw0 : ∀ k ≤ K, 0 ≤ w k := fun k hk ↦ by
    have := abs_nonneg (v k)
    linarith [hv8 k hk]
  have hsa : ∀ k ≤ K, (m₂ - m₁) * a k ≤ w k / 2 := fun k hk ↦ by
    have haK := ha K le_rfl
    have h1 := mul_le_mul_of_nonneg_right hsK (ha k hk).le
    have h2 : w K / (2 * a K) * a k ≤ w k / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith [haw k hk]
    linarith
  -- the reading identity and the bound at a level `1 ≤ k ≤ K`
  have hstep : ∀ k, 1 ≤ k → k ≤ K → ∀ x₁ x₂ : ℝ, |x₁| ≤ δ k → |x₂| ≤ δ k →
      z k = b k * (m₁ * a k) / (b k + m₁ * a k) + b k ^ 2 / (b k + m₁ * a k) ^ 2 * (u k - x₁) →
      z k = b k * (m₂ * a k) / (b k + m₂ * a k) + b k ^ 2 / (b k + m₂ * a k) ^ 2 * (v k - x₂) →
      (u k - x₁) * (b k + m₂ * a k) ^ 2 = (v k - x₂) * (b k + m₁ * a k) ^ 2 +
          (b k + m₁ * a k) * (b k + m₂ * a k) * ((m₂ - m₁) * a k) ∧
        |u k| ≤ 2 * δ k + (m₂ - m₁) * a k + |v k| := by
    intro k _ hk x₁ x₂ hx₁ hx₂ h1 h2
    have hbk := hb k hk
    have hak := ha k hk
    have hB1 : 0 < b k + m₁ * a k := by
      have := mul_nonneg hm₁ hak.le
      linarith
    have hB2 : 0 < b k + m₂ * a k := by
      have := mul_nonneg (hm₁.trans hs) hak.le
      linarith
    have hB12 : b k + m₁ * a k ≤ b k + m₂ * a k := by
      have := mul_le_mul_of_nonneg_right hs hak.le
      linarith
    have hsa0 : 0 ≤ (m₂ - m₁) * a k := mul_nonneg (by linarith) hak.le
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
    have E4 := mul_left_cancel₀ (pow_ne_zero 2 hbk.ne') E3
    refine ⟨E4, ?_⟩
    have hvx : |v k - x₂| ≤ |v k| + δ k := (abs_sub _ _).trans (by linarith)
    have hsq : (b k + m₁ * a k) ^ 2 ≤ (b k + m₂ * a k) ^ 2 := by
      have := mul_nonneg (sub_nonneg.2 hB12) (add_pos hB1 hB2).le
      nlinarith
    have t1 : |v k - x₂| * (b k + m₁ * a k) ^ 2 ≤ (|v k| + δ k) * (b k + m₂ * a k) ^ 2 :=
      mul_le_mul hvx hsq (sq_nonneg _) (by linarith [abs_nonneg (v k), abs_nonneg x₂])
    have t2 : (b k + m₁ * a k) * (b k + m₂ * a k) * ((m₂ - m₁) * a k) ≤
        (b k + m₂ * a k) ^ 2 * ((m₂ - m₁) * a k) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.2 hB12) hB2.le]) hsa0
    have t3 : |u k - x₁| * (b k + m₂ * a k) ^ 2 ≤
        (|v k| + δ k + (m₂ - m₁) * a k) * (b k + m₂ * a k) ^ 2 := by
      have e1 : |u k - x₁| * (b k + m₂ * a k) ^ 2 = |(u k - x₁) * (b k + m₂ * a k) ^ 2| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (b k + m₂ * a k))]
      rw [e1, E4]
      calc |(v k - x₂) * (b k + m₁ * a k) ^ 2 +
            (b k + m₁ * a k) * (b k + m₂ * a k) * ((m₂ - m₁) * a k)|
          ≤ |(v k - x₂) * (b k + m₁ * a k) ^ 2| +
            |(b k + m₁ * a k) * (b k + m₂ * a k) * ((m₂ - m₁) * a k)| := abs_add_le _ _
        _ = |v k - x₂| * (b k + m₁ * a k) ^ 2 +
            (b k + m₁ * a k) * (b k + m₂ * a k) * ((m₂ - m₁) * a k) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (b k + m₁ * a k)),
            abs_of_nonneg (mul_nonneg (mul_nonneg hB1.le hB2.le) hsa0)]
        _ ≤ (|v k| + δ k + (m₂ - m₁) * a k) * (b k + m₂ * a k) ^ 2 := by linarith
    have t4 : |u k - x₁| ≤ |v k| + δ k + (m₂ - m₁) * a k :=
      le_of_mul_le_mul_right t3 (pow_pos hB2 2)
    have t5 : |u k| ≤ |u k - x₁| + |x₁| := by
      have := abs_add_le (u k - x₁) x₁
      rwa [sub_add_cancel] at this
    linarith
  -- the windows, by strong induction on the level
  have key : ∀ k, k ≤ K → |u k| ≤ 3 / 4 * w k := by
    intro k
    refine Nat.strong_induction_on (motive := fun k ↦ k ≤ K → |u k| ≤ 3 / 4 * w k) k ?_
    intro k ih hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h1 := abs_le.1 (hv8 0 (Nat.zero_le _))
      have h2 := hsa 0 (Nat.zero_le _)
      have h3 : 0 ≤ (m₂ - m₁) * a 0 := mul_nonneg (by linarith) (ha 0 (Nat.zero_le _)).le
      have h4 := hw0 0 (Nat.zero_le _)
      rw [hu0, abs_le]
      constructor <;> linarith [h1.1, h1.2]
    · obtain ⟨x₁, hx₁, h1⟩ := hu k hk1 hk fun j hj ↦
        (ih j hj (by omega)).trans (by linarith [hw0 j (by omega)])
      obtain ⟨x₂, hx₂, h2⟩ := hv k hk1 hk fun j hj ↦
        (hv8 j (by omega)).trans (by linarith [hw0 j (by omega)])
      have h3 := (hstep k hk1 hk x₁ x₂ hx₁ hx₂ h1 h2).2
      linarith [hδ k hk, hsa k hk, hv8 k hk]
  refine ⟨key, ?_⟩
  -- the stop
  obtain ⟨x₁, hx₁, h1⟩ := hu K hK le_rfl fun j hj ↦
    (key j hj.le).trans (by linarith [hw0 j hj.le])
  obtain ⟨x₂, hx₂, h2⟩ := hv K hK le_rfl fun j hj ↦
    (hv8 j hj.le).trans (by linarith [hw0 j hj.le])
  have E4 := (hstep K hK le_rfl x₁ x₂ hx₁ hx₂ h1 h2).1
  rw [hvK, zero_sub] at E4
  have haK := ha K le_rfl
  have hbK0 := hb K le_rfl
  have hm₂a : 0 ≤ m₂ * a K := mul_nonneg (hm₁.trans hs) haK.le
  have hB1 : 0 < b K + m₁ * a K := by
    have := mul_nonneg hm₁ haK.le
    linarith
  have hB2 : 0 < b K + m₂ * a K := by linarith
  have hB12 : b K + m₁ * a K ≤ b K + m₂ * a K := by
    have := mul_le_mul_of_nonneg_right hs haK.le
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (b K + m₁ * a K) / (b K + m₂ * a K) := ⟨_, rfl⟩
  have hθB : θ * (b K + m₂ * a K) = b K + m₁ * a K := by
    rw [hθ]
    exact div_mul_cancel₀ _ hB2.ne'
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact div_nonneg hB1.le hB2.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact div_le_one_of_le₀ hB12 hB2.le
  refine ⟨θ, x₁ - θ ^ 2 * x₂, ?_, ?_, hθ1, ?_⟩
  · have h0 : (u K - ((m₂ - m₁) * a K * θ + (x₁ - θ ^ 2 * x₂))) * (b K + m₂ * a K) ^ 2 = 0 := by
      linear_combination E4 + (-((m₂ - m₁) * a K) * (b K + m₂ * a K) +
        x₂ * (θ * (b K + m₂ * a K) + (b K + m₁ * a K))) * hθB
    have := (mul_eq_zero.1 h0).resolve_right (pow_ne_zero 2 hB2.ne')
    linarith
  · have hp := mul_nonneg (sub_nonneg.2 hθ1)
      (show (0 : ℝ) ≤ b K + m₂ * a K - 1 / 2 by linarith)
    have := hsa K le_rfl
    linarith
  · have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ0 hθ1
    calc |x₁ - θ ^ 2 * x₂| ≤ |x₁| + |θ ^ 2 * x₂| := abs_sub _ _
      _ = |x₁| + θ ^ 2 * |x₂| := by rw [abs_mul, abs_of_nonneg (sq_nonneg θ)]
      _ ≤ δ K + 1 * δ K := add_le_add hx₁ (mul_le_mul hθ2 hx₂ (abs_nonneg _) zero_le_one)
      _ = 2 * δ K := by ring

/-- **The increment over one link** (QED3_supplement.tex 4c4750b, proof of Proposition 6.3,
Step 6, l.5097–5104). If `a Δ (1 + θ) = s a θ' + r` (slope one for the flow of `(m₁; φ(m₂))`
against the tuned pair of `m₁`, whose stop mass is `0`, and the link of Step 5), with `a > 0`,
`s ≥ 0`, `|θ| ≤ κ/15`, `κ ≤ 1/48`, `1 - w ≤ θ' ≤ 1`, `w ≤ κ/512` and `|r| ≤ 2 δ`, then
`|Δ - s| ≤ κ s/8 + (11/5) δ/a` (the print's `(1/8) e_⋆^ε s + 2.2 δ_⋆^♭/a_⋆`). -/
theorem abs_sub_le_of_link {Δ s a κ w δ θ θ' r : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (hκ : κ ≤ 1 / 48) (hw : w ≤ κ / 512) (hθ : |θ| ≤ κ / 15) (hθ'1 : 1 - w ≤ θ')
    (hθ'2 : θ' ≤ 1) (hr : |r| ≤ 2 * δ) (heq : a * Δ * (1 + θ) = s * a * θ' + r) :
    |Δ - s| ≤ κ / 8 * s + 11 / 5 * δ / a := by
  have hθ1 := abs_le.1 hθ
  have hr1 := abs_le.1 hr
  have hκ0 : 0 ≤ κ := by
    have := abs_nonneg θ
    linarith
  have hδ0 : 0 ≤ δ := by
    have := abs_nonneg r
    linarith
  have hpos : 0 < 1 + θ := by linarith [hθ1.1]
  have hsa : 0 ≤ s * a := mul_nonneg hs ha.le
  have h1 : a * ((Δ - s) * (1 + θ)) = s * a * (θ' - 1) - s * a * θ + r := by
    linear_combination heq
  have h2 : |a * ((Δ - s) * (1 + θ))| ≤ s * a * (w + κ / 15) + 2 * δ := by
    rw [h1]
    have e1 := mul_le_mul_of_nonneg_left hθ'2 hsa
    have e2 := mul_le_mul_of_nonneg_left hθ'1 hsa
    have e3 := mul_le_mul_of_nonneg_left hθ1.1 hsa
    have e4 := mul_le_mul_of_nonneg_left hθ1.2 hsa
    rw [abs_le]
    constructor <;> linarith [hr1.1, hr1.2]
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hpos] at h2
  have h3 := mul_le_mul_of_nonneg_left (show 719 / 720 ≤ 1 + θ by linarith [hθ1.1])
    (mul_nonneg ha.le (abs_nonneg (Δ - s)))
  have h4 := mul_le_mul_of_nonneg_left hw hsa
  have h5 := mul_nonneg hsa hκ0
  have h6 : a * |Δ - s| ≤ κ / 8 * s * a + 11 / 5 * δ := by linarith
  have h7 : |Δ - s| ≤ (κ / 8 * s * a + 11 / 5 * δ) / a := by
    rw [le_div_iff₀ ha]
    linarith
  rw [add_div, mul_div_cancel_right₀ _ ha.ne'] at h7
  exact h7

/-- **The increment over a segment from the increments over the links of a subdivision**
(QED3_supplement.tex 4c4750b, proof of Proposition 6.3, Step 6, l.5105–5112: `[m', m'']` divided
into `n` intervals of equal length, each of which is a link). If `x < y`, `0 < n`,
`y - x ≤ n ℓ` and every pair `x ≤ m₁ < m₂ ≤ y` with `m₂ - m₁ ≤ ℓ` satisfies
`|φ(m₂) - φ(m₁) - (m₂ - m₁)| ≤ α (m₂ - m₁) + β`, then
`|φ(y) - φ(x) - (y - x)| ≤ α (y - x) + n β`. -/
theorem abs_sub_sub_le_of_subdivision {φ : ℝ → ℝ} {x y ℓ α β : ℝ} {n : ℕ} (hxy : x < y)
    (hn : 0 < n) (hℓ : y - x ≤ n * ℓ)
    (hlink : ∀ m₁ m₂, x ≤ m₁ → m₁ < m₂ → m₂ ≤ y → m₂ - m₁ ≤ ℓ →
      |φ m₂ - φ m₁ - (m₂ - m₁)| ≤ α * (m₂ - m₁) + β) :
    |φ y - φ x - (y - x)| ≤ α * (y - x) + n * β := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨d, hd⟩ : ∃ d, d = (y - x) / n := ⟨_, rfl⟩
  have hnd : (n : ℝ) * d = y - x := by
    rw [hd, mul_comm, div_mul_cancel₀ _ hn0.ne']
  have hd0 : 0 < d := by
    rw [hd]
    exact div_pos (by linarith) hn0
  have hdℓ : d ≤ ℓ := by
    have h1 : (n : ℝ) * d ≤ n * ℓ := by
      rw [hnd]
      exact hℓ
    exact le_of_mul_le_mul_left h1 hn0
  have key : ∀ i : ℕ, i ≤ n → |φ (x + i * d) - φ x - i * d| ≤ α * (i * d) + i * β := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := ih (Nat.le_of_succ_le hi)
      have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hid := mul_nonneg hi0 hd0.le
      have hnd' := mul_le_mul_of_nonneg_right hi' hd0.le
      have h2 := hlink (x + i * d) (x + (i + 1) * d) (by linarith) (by linarith)
        (by linarith) (by linarith)
      push_cast
      have h3 := abs_add_le (φ (x + i * d) - φ x - i * d)
        (φ (x + (i + 1) * d) - φ (x + i * d) - ((x + (i + 1) * d) - (x + i * d)))
      have e : φ (x + i * d) - φ x - i * d +
          (φ (x + (i + 1) * d) - φ (x + i * d) - ((x + (i + 1) * d) - (x + i * d))) =
          φ (x + (i + 1) * d) - φ x - (i + 1) * d := by ring
      rw [e] at h3
      linarith
  have h := key n le_rfl
  have hy : x + (n : ℝ) * d = y := by linarith
  rw [hy, hnd] at h
  exact h

/-- **The estimate (M) from the tuned zero, slope one and the links** (QED3_supplement.tex
4c4750b, Proposition 6.3 (c), l.4950–4956; proof Step 6, l.5097–5112). Let `M(m, t)` be the stop
mass of the flow of `(m; t)` (an arbitrary function here) and `φ` a function on `[m', m'']`,
`m' < m''`. Assume, with `a > 0`, `κ ≤ 1/48`, `0 < w ≤ κ/512` and `δ ≤ κ w/10⁴` (the print's
`δ_⋆^♭/w_⋆ ≤ 10^{-4} e_⋆^ε`): the tuned zero `M(m, φ(m)) = 0` on `[m', m'']`; slope one,
`M(m₁, φ(m₂)) - M(m₁, φ(m₁)) = a (φ(m₂) - φ(m₁))(1 + θ)` with `|θ| ≤ κ/15`, and the link,
`M(m₁, φ(m₂)) = (m₂ - m₁) a θ' + r` with `1 - w ≤ θ' ≤ 1`, `|r| ≤ 2 δ`, for
`m' ≤ m₁ < m₂ ≤ m''` with `m₂ - m₁ ≤ w/(2 a)`. Then
`|φ(m'') - φ(m') - (m'' - m')| ≤ κ ((m'' - m') + w/a)`. -/
theorem abs_sub_sub_le_of_slope_one_of_link {φ : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    {m' m'' a κ w δ : ℝ} (hm : m' < m'') (ha : 0 < a) (hκ : κ ≤ 1 / 48) (hw0 : 0 < w)
    (hw : w ≤ κ / 512) (hδ : δ ≤ κ * w / 10000)
    (htuned : ∀ m, m' ≤ m → m ≤ m'' → M m (φ m) = 0)
    (hslope : ∀ m₁ m₂, m' ≤ m₁ → m₁ < m₂ → m₂ ≤ m'' → m₂ - m₁ ≤ w / (2 * a) →
      ∃ θ, |θ| ≤ κ / 15 ∧ M m₁ (φ m₂) - M m₁ (φ m₁) = a * (φ m₂ - φ m₁) * (1 + θ))
    (hlink : ∀ m₁ m₂, m' ≤ m₁ → m₁ < m₂ → m₂ ≤ m'' → m₂ - m₁ ≤ w / (2 * a) →
      ∃ θ' r, 1 - w ≤ θ' ∧ θ' ≤ 1 ∧ |r| ≤ 2 * δ ∧ M m₁ (φ m₂) = (m₂ - m₁) * a * θ' + r) :
    |φ m'' - φ m' - (m'' - m')| ≤ κ * ((m'' - m') + w / a) := by
  have hκ0 : 0 ≤ κ := by linarith
  have hℓ : 0 < w / (2 * a) := div_pos hw0 (by linarith)
  have hone : ∀ m₁ m₂, m' ≤ m₁ → m₁ < m₂ → m₂ ≤ m'' → m₂ - m₁ ≤ w / (2 * a) →
      |φ m₂ - φ m₁ - (m₂ - m₁)| ≤ κ / 8 * (m₂ - m₁) + 11 / 5 * δ / a := by
    intro m₁ m₂ h1 h2 h3 h4
    obtain ⟨θ, hθ, hsl⟩ := hslope m₁ m₂ h1 h2 h3 h4
    obtain ⟨θ', r, hθ'1, hθ'2, hr, hl⟩ := hlink m₁ m₂ h1 h2 h3 h4
    rw [htuned m₁ h1 (by linarith), sub_zero, hl] at hsl
    exact abs_sub_le_of_link ha (by linarith) hκ hw hθ hθ'1 hθ'2 hr hsl.symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈(m'' - m') / (w / (2 * a))⌉₊ := ⟨_, rfl⟩
  have hq : 0 < (m'' - m') / (w / (2 * a)) := div_pos (by linarith) hℓ
  have hn1 : (m'' - m') / (w / (2 * a)) ≤ n := by
    rw [hn]
    exact Nat.le_ceil _
  have hn2 : (n : ℝ) < (m'' - m') / (w / (2 * a)) + 1 := by
    rw [hn]
    exact Nat.ceil_lt_add_one hq.le
  have hn0 : 0 < n := by
    rw [hn]
    exact Nat.ceil_pos.2 hq
  have hsub := abs_sub_sub_le_of_subdivision hm hn0 (by rwa [div_le_iff₀ hℓ] at hn1) hone
  have hβ : 11 / 5 * δ / a ≤ 22 / 5 * (κ / 10000) * (w / (2 * a)) := by
    have h1 := div_le_div_of_nonneg_right hδ ha.le
    have h2 : κ * w / 10000 / a = 2 * (κ / 10000) * (w / (2 * a)) := by ring
    have h3 : 11 / 5 * δ / a = 11 / 5 * (δ / a) := by ring
    rw [h2] at h1
    rw [h3]
    linarith
  have hnβ := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hnℓ : (n : ℝ) * (w / (2 * a)) ≤ (m'' - m') + w / (2 * a) := by
    have h1 := mul_lt_mul_of_pos_right hn2 hℓ
    rw [add_mul, div_mul_cancel₀ _ hℓ.ne', one_mul] at h1
    exact h1.le
  have hκnℓ := mul_le_mul_of_nonneg_left hnℓ hκ0
  have hwa : w / a = 2 * (w / (2 * a)) := by ring
  have h5 := mul_nonneg hκ0 hℓ.le
  have h6 := mul_nonneg hκ0 (show (0 : ℝ) ≤ m'' - m' by linarith)
  rw [hwa]
  linarith

/-- **The estimate (M) from the tuned flows, slope one and a common reading** (QED3_supplement.tex
4c4750b, Proposition 6.3 (c), l.4950–4956; proof Steps 5–6, l.5075–5112, with (b) l.4938–4949
and (a) l.4931–4937 as hypotheses). Real sequences only. For a mass `x` and a bare mass `τ` let
`u x τ k` be the running mass at the level `k` of the flow of `(x; τ)`, with
`u x τ 0 = (τ - x) a_0` (l.4851–4852). Let `0 ≤ m' < m''` and `1 ≤ K`. Assume, for every
`x ∈ [m', m'']`: (tuned) the flow of `(x; φ(x))` has `|u_k| ≤ w_k/8` for `k ≤ K` and `u_K = 0`;
(reading) at `1 ≤ k ≤ K`, whenever the earlier masses of the flow of `(x; τ)` lie in the windows,
`z τ k = d_k(x a_k) + Z_k(x a_k)(u x τ k - ξ)` with `|ξ| ≤ δ_k`, one number `z τ k` for all such
`x`, `d_k(μ) = b_k μ/(b_k + μ)`, `Z_k(μ) = b_k²/(b_k + μ)²`; (slope one) for every bare mass `τ`
whose flow at `x` keeps `|u_j| ≤ w_j` for `j < K`, `u x τ K - u x φ(x) K = a_K (τ - φ(x))(1 + θ)`
with `|θ| ≤ κ/15`; and the numerical conditions of `link_of_commonReading` and
`abs_sub_sub_le_of_slope_one_of_link`. Then `|φ(m'') - φ(m') - (m'' - m')| ≤ κ ((m'' - m') +
w_K/a_K)`. Proof: each link is `link_of_commonReading` at the flows of `(m₁; φ(m₂))` and
`(m₂; φ(m₂))` (Step 5), which also puts the first in the windows for slope one;
`abs_sub_sub_le_of_slope_one_of_link` (Step 6). -/
theorem abs_sub_sub_le_of_commonReading {φ : ℝ → ℝ} {u : ℝ → ℝ → ℕ → ℝ} {z : ℝ → ℕ → ℝ}
    {K : ℕ} {m' m'' κ : ℝ} {a b w δ : ℕ → ℝ} (hK : 1 ≤ K) (hm : m' < m'') (hm' : 0 ≤ m')
    (ha : ∀ k ≤ K, 0 < a k) (hb : ∀ k ≤ K, 0 < b k) (hbK : 1 / 2 ≤ b K)
    (haw : ∀ k ≤ K, w K * a k ≤ a K * w k) (hδ : ∀ k ≤ K, 2 * δ k ≤ w k / 8)
    (hκ : κ ≤ 1 / 48) (hw0 : 0 < w K) (hw : w K ≤ κ / 512) (hδK : δ K ≤ κ * w K / 10000)
    (hu0 : ∀ x τ, u x τ 0 = (τ - x) * a 0)
    (htuned : ∀ x, m' ≤ x → x ≤ m'' →
      (∀ k ≤ K, |u x (φ x) k| ≤ w k / 8) ∧ u x (φ x) K = 0)
    (hread : ∀ x, m' ≤ x → x ≤ m'' → ∀ τ k, 1 ≤ k → k ≤ K → (∀ j < k, |u x τ j| ≤ w j) →
      ∃ ξ, |ξ| ≤ δ k ∧ z τ k = b k * (x * a k) / (b k + x * a k) +
        b k ^ 2 / (b k + x * a k) ^ 2 * (u x τ k - ξ))
    (hslope : ∀ x, m' ≤ x → x ≤ m'' → ∀ τ, (∀ j < K, |u x τ j| ≤ w j) →
      ∃ θ, |θ| ≤ κ / 15 ∧ u x τ K - u x (φ x) K = a K * (τ - φ x) * (1 + θ)) :
    |φ m'' - φ m' - (m'' - m')| ≤ κ * ((m'' - m') + w K / a K) := by
  have hlink : ∀ m₁ m₂, m' ≤ m₁ → m₁ < m₂ → m₂ ≤ m'' → m₂ - m₁ ≤ w K / (2 * a K) →
      (∀ k ≤ K, |u m₁ (φ m₂) k| ≤ 3 / 4 * w k) ∧ ∃ θ r, u m₁ (φ m₂) K = (m₂ - m₁) * a K * θ + r ∧
        1 - w K ≤ θ ∧ θ ≤ 1 ∧ |r| ≤ 2 * δ K := by
    intro m₁ m₂ h1 h2 h3 h4
    have ht2 := htuned m₂ (by linarith) h3
    exact link_of_commonReading (z := z (φ m₂)) hK (by linarith) h2.le h4 ha hb hbK haw hδ
      (hread m₁ h1 (by linarith) (φ m₂)) (hread m₂ (by linarith) h3 (φ m₂)) ht2.1 ht2.2
      (by rw [hu0, hu0]; ring)
  refine abs_sub_sub_le_of_slope_one_of_link (M := fun x τ ↦ u x τ K) (δ := δ K) hm (ha K le_rfl)
    hκ hw0 hw hδK (fun x h1 h2 ↦ (htuned x h1 h2).2) (fun m₁ m₂ h1 h2 h3 h4 ↦ ?_)
    (fun m₁ m₂ h1 h2 h3 h4 ↦ ?_)
  · have hw3 := (hlink m₁ m₂ h1 h2 h3 h4).1
    have ht1 := htuned m₁ h1 (by linarith)
    exact hslope m₁ h1 (by linarith) (φ m₂) fun j hj ↦ by
      have h5 := hw3 j hj.le
      have h6 := ht1.1 j hj.le
      have h7 := abs_nonneg (u m₁ (φ m₁) j)
      linarith
  · obtain ⟨θ', r, he, h1', h2', hr⟩ := (hlink m₁ m₂ h1 h2 h3 h4).2
    exact ⟨θ', r, h1', h2', hr, he⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.abs_sub_sub_le_of_commonReading'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.abs_sub_sub_le_of_commonReading
