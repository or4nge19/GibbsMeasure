/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Resummation of localized terms with a paid length certificate

A family of terms `f r`, `r` in a countable index, each bounded by `A₀ e^{-a₀ d - a₁ m_r}` and
carrying a **length certificate** `τ ≤ c₀ d + c₁ m_r` (the output length is paid by the source
length `d` and the mark cost `m_r`), resums under the rate conditions `a₀ ≥ b₀ + λ c₀`,
`a₁ ≥ σ + λ c₁` and the entropy bound `∑_r e^{-σ m_r} ≤ C` to
`‖∑_r f_r‖ ≤ A₀ C e^{-b₀ d - λ τ}` (`norm_tsum_le_of_paidCertificate`); analytic terms with a
uniform bound give an analytic sum (`analyticOnNhd_tsum_of_paidCertificate`), and terms reading
only a region give a sum reading only that region (`tsum_congr`). This is Theorem 4.1
of the research note RS1: the certificate is a datum to be kept at every later operation, not a
consequence of the numerical value of `τ` (RS1 §3: persistence fails for completed supports).

* `norm_sum_le_of_transfer`: **the finite-assignment transfer** (RS1 Theorem 6.1), the
  normed-vector form of `Balaban.RootFSpine.norm_sum_le_of_transfer` (balaban-lean): half the
  old decay pays the amplitude, the transferred length is paid by `D_a / L + C_d m_a`.
* `norm_sum_le_of_sourceEntropy`: **the outer source sum** (RS1 (W94-source), (1.3a)), and its
  repaired form with a linear entropy `C (τ + 1)` absorbed by a decay reserve `a > 0`
  (`norm_sum_le_of_linearSourceEntropy`, RS5 (3.12), (3.18)): `τ + 1 ≤ (1 + a⁻¹) e^{a τ}`
  (`add_one_le_mul_exp`).
* `norm_tsum_le_of_layeredCover`: the CMP 119 consumer bound (RS5 (3.15)–(3.17)): the layered
  cover certificate `τ_Y ≤ L⁻¹ L^j η d_X + B |C|` and the mark entropy
  `∑_{C ↦ Y} e^{-(κ₁/2 - 1)|C|} ≤ 1` give `‖F_s(Y)‖ ≤ E_s e^{-κ₀ d_X - λ τ_Y}` under
  `K - 1 ≥ κ₀ + λ c₀`, `κ₁ / 2 ≥ λ B`.
* `mul_exp_neg_le_of_le_two_mul`: the directed bridge (RS1 (W94-bridge)): a length bound
  `ℓ ≤ 2 τ` turns `E₀ e^{-2κ τ}` into `E₀ e^{-κ ℓ}`, `κ ≥ 0`.

These are the resummation steps of `LatticeGauge.LargeField.SmallFieldStepOnDomains`
(CMP 109 Theorem 3 on domains, the CMP 119 localization). The geometric certificates for the
CMP 119 layered cover, the outer source entropy, the equality of local and ambient atoms and the
comparison of the layered length with `linearSize` are inputs here.

## References

* T. Bałaban, CMP 119 (1988), (3.43); CMP 182 (1996), (4.41)–(4.51).
-/

@[expose] public section

open Real

section Certificate

variable {I E : Type*} [NormedAddCommGroup E]

/-- **One term of a paid certificate** (RS1 (4.6)–(4.7)). -/
theorem norm_le_of_paidCertificate {f : E} {m : ℝ}
    {A₀ d τ a₀ a₁ b₀ lam σ c₀ c₁ : ℝ} (hA₀ : 0 ≤ A₀) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hlam : 0 ≤ lam) (hterm : ‖f‖ ≤ A₀ * exp (-(a₀ * d) - a₁ * m)) (hgeom : τ ≤ c₀ * d + c₁ * m)
    (ha₀ : b₀ + lam * c₀ ≤ a₀) (ha₁ : σ + lam * c₁ ≤ a₁) :
    ‖f‖ ≤ A₀ * exp (-(b₀ * d) - lam * τ) * exp (-(σ * m)) := by
  refine hterm.trans ?_
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hA₀
  have h1 : (b₀ + lam * c₀) * d ≤ a₀ * d := mul_le_mul_of_nonneg_right ha₀ hd
  have h2 : (σ + lam * c₁) * m ≤ a₁ * m := mul_le_mul_of_nonneg_right ha₁ hm
  have h3 : lam * τ ≤ lam * (c₀ * d + c₁ * m) := mul_le_mul_of_nonneg_left hgeom hlam
  nlinarith

/-- **Local resummation with a paid length certificate** (RS1 Theorem 4.1, (4.5)): if
`‖f_r‖ ≤ A₀ e^{-a₀ d - a₁ m_r}`, `τ ≤ c₀ d + c₁ m_r`, `a₀ ≥ b₀ + λ c₀`, `a₁ ≥ σ + λ c₁`, and
`∑_r e^{-σ m_r} ≤ C`, then the family is absolutely summable and
`‖∑_r f_r‖ ≤ A₀ C e^{-b₀ d - λ τ}`. -/
theorem norm_tsum_le_of_paidCertificate [CompleteSpace E] {f : I → E} {m : I → ℝ}
    {A₀ C d τ a₀ a₁ b₀ lam σ c₀ c₁ : ℝ} (hA₀ : 0 ≤ A₀) (hd : 0 ≤ d) (hm : ∀ r, 0 ≤ m r)
    (hlam : 0 ≤ lam) (hterm : ∀ r, ‖f r‖ ≤ A₀ * exp (-(a₀ * d) - a₁ * m r))
    (hgeom : ∀ r, τ ≤ c₀ * d + c₁ * m r) (ha₀ : b₀ + lam * c₀ ≤ a₀) (ha₁ : σ + lam * c₁ ≤ a₁)
    (hsum : Summable fun r ↦ exp (-(σ * m r))) (hent : ∑' r, exp (-(σ * m r)) ≤ C) :
    Summable (fun r ↦ ‖f r‖) ∧ ‖∑' r, f r‖ ≤ A₀ * C * exp (-(b₀ * d) - lam * τ) := by
  have hb (r : I) := norm_le_of_paidCertificate hA₀ hd (hm r) hlam (hterm r) (hgeom r) ha₀ ha₁
  have hs : Summable fun r ↦ A₀ * exp (-(b₀ * d) - lam * τ) * exp (-(σ * m r)) :=
    hsum.mul_left _
  have hn : Summable fun r ↦ ‖f r‖ := hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb hs).trans ?_)⟩
  rw [tsum_mul_left]
  have h0 : 0 ≤ A₀ * exp (-(b₀ * d) - lam * τ) := mul_nonneg hA₀ (exp_pos _).le
  calc A₀ * exp (-(b₀ * d) - lam * τ) * ∑' r, exp (-(σ * m r))
      ≤ A₀ * exp (-(b₀ * d) - lam * τ) * C := mul_le_mul_of_nonneg_left hent h0
    _ = A₀ * C * exp (-(b₀ * d) - lam * τ) := by ring

/-- **The resummed term is analytic** (RS1 Theorem 4.1, analyticity): if every `f r` is
analytic on an open set `U` and the bounds of `norm_tsum_le_of_paidCertificate` hold uniformly
on `U`, the sum is analytic on `U` and bounded by `A₀ C e^{-b₀ d - λ τ}` there. -/
theorem analyticOnNhd_tsum_of_paidCertificate {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℕ → X → F} {U : Set X} (hU : IsOpen U) (hf : ∀ r, AnalyticOnNhd ℂ (f r) U)
    {m : ℕ → ℝ} {A₀ C d τ a₀ a₁ b₀ lam σ c₀ c₁ : ℝ} (hA₀ : 0 ≤ A₀) (hd : 0 ≤ d)
    (hm : ∀ r, 0 ≤ m r) (hlam : 0 ≤ lam)
    (hterm : ∀ r, ∀ z ∈ U, ‖f r z‖ ≤ A₀ * exp (-(a₀ * d) - a₁ * m r))
    (hgeom : ∀ r, τ ≤ c₀ * d + c₁ * m r) (ha₀ : b₀ + lam * c₀ ≤ a₀) (ha₁ : σ + lam * c₁ ≤ a₁)
    (hsum : Summable fun r ↦ exp (-(σ * m r))) (hent : ∑' r, exp (-(σ * m r)) ≤ C) :
    AnalyticOnNhd ℂ (fun z ↦ ∑' r, f r z) U ∧
      ∀ z ∈ U, ‖∑' r, f r z‖ ≤ A₀ * C * exp (-(b₀ * d) - lam * τ) := by
  refine ⟨analyticOnNhd_tsum_of_summable hU hf (hsum.mul_left (A₀ * exp (-(b₀ * d) - lam * τ)))
    fun r z hz ↦ norm_le_of_paidCertificate hA₀ hd (hm r) hlam (hterm r z hz) (hgeom r) ha₀ ha₁,
    fun z hz ↦ (norm_tsum_le_of_paidCertificate hA₀ hd hm hlam (fun r ↦ hterm r z hz) hgeom ha₀
      ha₁ hsum hent).2⟩

/-! ### The finite-assignment transfer -/

/-- **The finite-assignment transfer** (RS1 Theorem 6.1, (6.5)): if
`‖T_a‖ ≤ C B₀ e^{-κ D_a - κ_m m_a}`, `D_min ≤ D_a`, `B₀ e^{-(κ/2) D_min} ≤ 1`,
`D₊ ≤ D_a / L + C_d m_a`, and the transferred entropy
`∑_a e^{-(κ/2 - κ₊/L) D_a - (κ_m - κ₊ C_d) m_a} ≤ K`, then `‖∑_a T_a‖ ≤ C K e^{-κ₊ D₊}`. -/
theorem norm_sum_le_of_transfer {s : Finset I} {T : I → E} {D m : I → ℝ}
    {C B₀ κ κm κp Dmin Dp L Cd K : ℝ} (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) (hκ : 0 ≤ κ) (hκp : 0 ≤ κp)
    (hT : ∀ a ∈ s, ‖T a‖ ≤ C * B₀ * exp (-(κ * D a)) * exp (-(κm * m a)))
    (hmin : ∀ a ∈ s, Dmin ≤ D a) (hB : B₀ * exp (-(κ / 2 * Dmin)) ≤ 1)
    (hDp : ∀ a ∈ s, Dp ≤ D a / L + Cd * m a)
    (hent : ∑ a ∈ s, exp (-((κ / 2 - κp / L) * D a) - (κm - κp * Cd) * m a) ≤ K) :
    ‖∑ a ∈ s, T a‖ ≤ C * K * exp (-(κp * Dp)) := by
  have hpt (a) (ha : a ∈ s) : ‖T a‖ ≤
      C * exp (-(κp * Dp)) * exp (-((κ / 2 - κp / L) * D a) - (κm - κp * Cd) * m a) := by
    have h1 : B₀ * exp (-(κ / 2 * D a)) ≤ 1 := by
      refine le_trans ?_ hB
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hB₀
      have := mul_le_mul_of_nonneg_left (hmin a ha) (by linarith : 0 ≤ κ / 2)
      linarith
    have h2 : κp * Dp ≤ κp / L * D a + κp * Cd * m a := by
      have := mul_le_mul_of_nonneg_left (hDp a ha) hκp
      calc κp * Dp ≤ κp * (D a / L + Cd * m a) := this
        _ = κp / L * D a + κp * Cd * m a := by ring
    have e : exp (-(κ * D a)) = exp (-(κ / 2 * D a)) * exp (-(κ / 2 * D a)) := by
      rw [← exp_add]; ring_nf
    calc ‖T a‖ ≤ C * B₀ * exp (-(κ * D a)) * exp (-(κm * m a)) := hT a ha
      _ = C * (B₀ * exp (-(κ / 2 * D a))) * (exp (-(κ / 2 * D a)) * exp (-(κm * m a))) := by
          rw [e]; ring
      _ ≤ C * 1 * (exp (-(κ / 2 * D a)) * exp (-(κm * m a))) := by
          gcongr
      _ = C * exp (-(κ / 2 * D a) - κm * m a) := by rw [mul_one, ← exp_add]; ring_nf
      _ ≤ C * exp (-(κp * Dp) + (-((κ / 2 - κp / L) * D a) - (κm - κp * Cd) * m a)) := by
          gcongr
          linarith
      _ = C * exp (-(κp * Dp)) * exp (-((κ / 2 - κp / L) * D a) - (κm - κp * Cd) * m a) := by
          rw [exp_add]; ring
  calc ‖∑ a ∈ s, T a‖ ≤ ∑ a ∈ s, ‖T a‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ s, C * exp (-(κp * Dp)) *
          exp (-((κ / 2 - κp / L) * D a) - (κm - κp * Cd) * m a) := Finset.sum_le_sum hpt
    _ = C * exp (-(κp * Dp)) *
          ∑ a ∈ s, exp (-((κ / 2 - κp / L) * D a) - (κm - κp * Cd) * m a) := by
          rw [Finset.mul_sum]
    _ ≤ C * exp (-(κp * Dp)) * K :=
          mul_le_mul_of_nonneg_left hent (mul_nonneg hC (exp_pos _).le)
    _ = C * K * exp (-(κp * Dp)) := by ring

/-! ### The outer source sum -/

/-- **The outer source sum** (RS1 (W94-source), (1.3a)): if
`‖F_s‖ ≤ E_s e^{-κ₀ d_s - λ τ}` and `∑_s E_s e^{-κ₀ d_s} ≤ E₀`, then
`‖∑_s F_s‖ ≤ E₀ e^{-λ τ}`. -/
theorem norm_sum_le_of_sourceEntropy {s : Finset I} {F : I → E} {amp dist : I → ℝ}
    {E₀ κ₀ lam τ : ℝ} (hF : ∀ a ∈ s, ‖F a‖ ≤ amp a * exp (-(κ₀ * dist a) - lam * τ))
    (hent : ∑ a ∈ s, amp a * exp (-(κ₀ * dist a)) ≤ E₀) :
    ‖∑ a ∈ s, F a‖ ≤ E₀ * exp (-(lam * τ)) := by
  calc ‖∑ a ∈ s, F a‖ ≤ ∑ a ∈ s, amp a * exp (-(κ₀ * dist a)) * exp (-(lam * τ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ (hF a ha).trans_eq ?_)
        rw [mul_assoc, ← exp_add]; ring_nf
    _ = (∑ a ∈ s, amp a * exp (-(κ₀ * dist a))) * exp (-(lam * τ)) := by rw [Finset.sum_mul]
    _ ≤ E₀ * exp (-(lam * τ)) := mul_le_mul_of_nonneg_right hent (exp_pos _).le

/-- `τ + 1 ≤ (1 + a⁻¹) e^{a τ}` for `a > 0` and `τ ≥ 0` (RS5 §3.3). -/
theorem add_one_le_mul_exp {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) :
    τ + 1 ≤ (1 + a⁻¹) * exp (a * τ) := by
  have h1 : a * τ + 1 ≤ exp (a * τ) := add_one_le_exp _
  have h2 : 1 ≤ exp (a * τ) := one_le_exp (mul_nonneg ha.le hτ)
  have h3 : τ ≤ a⁻¹ * exp (a * τ) := by
    rw [← div_eq_inv_mul, le_div_iff₀ ha]
    linarith
  nlinarith

/-- **The repaired outer source sum** (RS5 (3.12), (3.18)): if
`‖F_s‖ ≤ E_s e^{-κ₀ d_s - (2κ + a) τ}` and the source entropy grows linearly in the output
length, `∑_s E_s e^{-κ₀ d_s} ≤ C (τ + 1)`, then `‖∑_s F_s‖ ≤ C (1 + a⁻¹) e^{-2κ τ}` for every
reserve `a > 0`. -/
theorem norm_sum_le_of_linearSourceEntropy {s : Finset I} {F : I → E} {amp dist : I → ℝ}
    {C κ₀ κ a τ : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hτ : 0 ≤ τ)
    (hF : ∀ i ∈ s, ‖F i‖ ≤ amp i * exp (-(κ₀ * dist i) - (2 * κ + a) * τ))
    (hent : ∑ i ∈ s, amp i * exp (-(κ₀ * dist i)) ≤ C * (τ + 1)) :
    ‖∑ i ∈ s, F i‖ ≤ C * (1 + a⁻¹) * exp (-(2 * κ * τ)) := by
  refine (norm_sum_le_of_sourceEntropy hF hent).trans ?_
  have h := add_one_le_mul_exp ha hτ
  calc C * (τ + 1) * exp (-((2 * κ + a) * τ)) ≤
      C * ((1 + a⁻¹) * exp (a * τ)) * exp (-((2 * κ + a) * τ)) := by gcongr
    _ = C * (1 + a⁻¹) * exp (-(2 * κ * τ)) := by
        rw [mul_assoc C, mul_assoc, mul_assoc, ← exp_add]; ring_nf

/-! ### The CMP 119 consumer bound -/

/-- **The layered-cover resummation** (RS5 (3.15)–(3.17), RS1 (4.9)–(4.21)): if the localized
atoms `f_C` of a source `X` obey `‖f_C‖ ≤ E e^{-(κ₁ - 1)|C| - (K - 1) d_X}`, the cover certifies
`τ_Y ≤ c₀ d_X + B |C|` (`c₀ = L⁻¹ L^j η`), the marks assigned to `Y` have entropy
`∑_C e^{-(κ₁/2 - 1)|C|} ≤ 1`, and `K - 1 ≥ κ₀ + λ c₀`, `κ₁ / 2 ≥ λ B`, then
`‖∑_C f_C‖ ≤ E e^{-κ₀ d_X - λ τ_Y}`. -/
theorem norm_tsum_le_of_layeredCover [CompleteSpace E] {f : I → E} {card : I → ℝ}
    {Eamp dX τ c₀ B κ₀ κ₁ K lam : ℝ} (hE : 0 ≤ Eamp) (hdX : 0 ≤ dX) (hcard : ∀ C, 0 ≤ card C)
    (hlam : 0 ≤ lam)
    (hterm : ∀ C, ‖f C‖ ≤ Eamp * exp (-((K - 1) * dX) - (κ₁ - 1) * card C))
    (hcover : ∀ C, τ ≤ c₀ * dX + B * card C) (hK : κ₀ + lam * c₀ ≤ K - 1)
    (hκ₁ : lam * B ≤ κ₁ / 2)
    (hsum : Summable fun C ↦ exp (-((κ₁ / 2 - 1) * card C)))
    (hent : ∑' C, exp (-((κ₁ / 2 - 1) * card C)) ≤ 1) :
    ‖∑' C, f C‖ ≤ Eamp * exp (-(κ₀ * dX) - lam * τ) := by
  have h := (norm_tsum_le_of_paidCertificate hE hdX hcard hlam hterm hcover hK
    (by linarith : κ₁ / 2 - 1 + lam * B ≤ κ₁ - 1) hsum hent).2
  simpa using h

/-- **The directed bridge to the linear size** (RS1 (W94-bridge)): if `ℓ ≤ 2 τ` and `κ ≥ 0`,
then `E₀ e^{-2κ τ} ≤ E₀ e^{-κ ℓ}`. -/
theorem mul_exp_neg_le_of_le_two_mul {E₀ κ τ ℓ : ℝ} (hE₀ : 0 ≤ E₀) (hκ : 0 ≤ κ)
    (hℓ : ℓ ≤ 2 * τ) : E₀ * exp (-(2 * κ * τ)) ≤ E₀ * exp (-(κ * ℓ)) := by
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hE₀
  have := mul_le_mul_of_nonneg_left hℓ hκ
  linarith

end Certificate
