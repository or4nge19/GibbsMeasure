/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopComplementConditions

/-!
# The jet conditions at the reference stop

QED3.tex 31a47c5 prop:interacting-complement (l.19067–19090): with `κ̄_1 = 6 e_*^{1/4-9ε}` and a
fixed `0 < s < 1`, the jet conditions eq:interacting-jet-conditions (l.19073–19077) ask
`2 ϖ_sep^+ ≤ κ̄_1^{N_*}` and `N_* κ̄_1^{1-s} ≤ 1/2`, with the separation error `ϖ_sep^+` of
eq:interacting-separation-errors (l.18980–18988). In prop:interacting-positive-threshold
(l.19532–19546) "the separation condition follows from `r_* ≥ v_*²`" and the family summation
condition "uses the positive rate `(1 - s)(1/4 - 9ε)`". This file states these conditions, with
`κ̄_1 ≤ 1` and `2 M_1 ≤ κ̄_1` for the one-cell error `M_1 = 3 e_*^{1/4-9ε}`
(eq:interacting-one-cell-error l.18213–18216), at the data level and at the reference stop,
below one ceiling on the charge.

* `exists_halfLine_kappaBar_le`: `κ̄_1 ≤ 1` and `N κ̄_1^{1-s} ≤ 1/2` on a half-line.
* `exists_halfLine_separationError_le`: `2 ϖ_sep^+ ≤ κ̄_1^N` on a half-line.
* `exists_halfLine_jetConditions`: the jet conditions on a half-line, at the data level.
* `exists_chargeCeiling_jetConditions_referenceStop`: the same at the reference stop, below one
  charge ceiling.
* `exists_chargeCeiling_jetConditions_referenceStop_witness`: its hypotheses together at a
  displayed datum.

## References

* QED3.tex 31a47c5: l.18213–18216, l.18980–18988, l.19067–19077, l.19532–19546.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **`κ̄_1 ≤ 1` and the family summation condition on a half-line** (QED3.tex 31a47c5
eq:interacting-jet-conditions l.19073–19077 and l.19543–19546, at the data level): for
`ε < 1/36`, `0 ≤ s < 1` and every `N` there is `V ≥ 1` such that for every `v ≥ V`, with
`κ̄_1 = 6 (e^{-v})^{1/4-9ε}`: `κ̄_1 ≤ 1` and `N κ̄_1^{1-s} ≤ 1/2` (rates `1/4 - 9ε` and
`(1 - s)(1/4 - 9ε)`). -/
theorem exists_halfLine_kappaBar_le {ε : ℝ} (hε36 : ε < 1 / 36) (N : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ v : ℝ, V ≤ v →
      6 * Real.exp (-v) ^ (1 / 4 - 9 * ε) ≤ 1 ∧
      (N : ℝ) * (6 * Real.exp (-v) ^ (1 / 4 - 9 * ε)) ^ (1 - s) ≤ 1 / 2 := by
  have hα : 0 < 1 / 4 - 9 * ε := by linarith
  obtain ⟨V₁, -, hV₁⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le (fun _ : Unit ↦ (6 : ℝ))
    (fun _ ↦ 0) (fun _ ↦ 1 / 4 - 9 * ε) (fun _ ↦ 1) (fun _ ↦ hα) (fun _ ↦ one_pos)
  obtain ⟨V₂, -, hV₂⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le
    (fun _ : Unit ↦ 6 * (N : ℝ)) (fun _ ↦ 0) (fun _ ↦ (1 / 4 - 9 * ε) * (1 - s))
    (fun _ ↦ 1 / 2) (fun _ ↦ mul_pos hα (by linarith)) (fun _ ↦ by norm_num)
  refine ⟨max 1 (max V₁ V₂), le_max_left _ _, fun v hv ↦ ?_⟩
  obtain ⟨-, hvB⟩ := max_le_iff.1 hv
  obtain ⟨hv1, hv2⟩ := max_le_iff.1 hvB
  have hq0 : 0 < Real.exp (-v) := Real.exp_pos _
  have hx0 : 0 ≤ Real.exp (-v) ^ (1 / 4 - 9 * ε) := Real.rpow_nonneg hq0.le _
  have hqa : Real.exp (-v) ^ (1 / 4 - 9 * ε) = Real.exp (-(1 / 4 - 9 * ε) * v) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · have h1 : (6 : ℝ) * v ^ (0 : ℝ) * Real.exp (-(1 / 4 - 9 * ε) * v) ≤ 1 := hV₁ v hv1 ()
    rw [Real.rpow_zero, mul_one] at h1
    rw [hqa]
    exact h1
  · have h2 : 6 * (N : ℝ) * v ^ (0 : ℝ) * Real.exp (-((1 / 4 - 9 * ε) * (1 - s)) * v) ≤
        1 / 2 := hV₂ v hv2 ()
    rw [Real.rpow_zero, mul_one] at h2
    have h6 : (6 : ℝ) ^ (1 - s) ≤ 6 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 6)
    have hx1s : (Real.exp (-v) ^ (1 / 4 - 9 * ε)) ^ (1 - s) =
        Real.exp (-((1 / 4 - 9 * ε) * (1 - s)) * v) := by
      rw [← Real.rpow_mul hq0.le, ← Real.exp_mul]
      congr 1
      ring
    calc (N : ℝ) * (6 * Real.exp (-v) ^ (1 / 4 - 9 * ε)) ^ (1 - s) =
          N * ((6 : ℝ) ^ (1 - s) * Real.exp (-((1 / 4 - 9 * ε) * (1 - s)) * v)) := by
          rw [Real.mul_rpow (by norm_num) hx0, hx1s]
      _ ≤ N * (6 * Real.exp (-((1 / 4 - 9 * ε) * (1 - s)) * v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le)
            (Nat.cast_nonneg N)
      _ = 6 * N * Real.exp (-((1 / 4 - 9 * ε) * (1 - s)) * v) := by ring
      _ ≤ 1 / 2 := h2

/-- **The separation error on a half-line** (QED3.tex 31a47c5 eq:interacting-separation-errors
l.18980–18988 and l.19532–19542, at the data level): for `L > 1`, `ε < 1/36`, `h > 0`, `m`,
`r ≥ 2`, every `N`, `C_W ≥ 0`, `ϑ_0 > 0` and `D_β ≥ 0` there is `V ≥ 1` such that for every
`v ≥ V`, every `r_* ≥ v^r` and every mesh `a ∈ {h/L, h/L²}`, with `M = L^m`,
`p_β = (D_β/a + 2M + 4)³` and `ϖ_sep^+ = 2^N C_W p_β e^{-ϑ_0 (M r_*/(8L) - 4M - 7)}`:
`2 ϖ_sep^+ ≤ κ̄_1^N` for `κ̄_1 = 6 (e^{-v})^{1/4-9ε}`. Proof: `r_* ≥ v²` and
`p_β ≤ (D_β L²/h + 2M + 4)³` give `2 ϖ_sep^+ ≤ A e^{-ϑ_0 M v²/(8L)}` (l.19535–19538), a quadratic
decay against `κ̄_1^N ≥ e^{-(1/4-9ε) N v}`. -/
theorem exists_halfLine_separationError_le {L : ℕ} (hL : 1 < L) {ε : ℝ} (hε36 : ε < 1 / 36)
    {h : ℝ} (hh : 0 < h) (m : ℕ) {r : ℕ} (hr : 2 ≤ r) (N : ℕ) {CW ϑ₀ Dβ : ℝ} (hCW : 0 ≤ CW)
    (hϑ₀ : 0 < ϑ₀) (hDβ : 0 ≤ Dβ) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ v : ℝ, V ≤ v → ∀ rs : ℝ, v ^ r ≤ rs →
      ∀ a : ℝ, (a = h / L ∨ a = h / L ^ 2) →
      2 * (2 ^ N * CW * (Dβ / a + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-ϑ₀ * (((L ^ m : ℕ) : ℝ) * rs / (8 * L) - 4 * ((L ^ m : ℕ) : ℝ) - 7))) ≤
        (6 * Real.exp (-v) ^ (1 / 4 - 9 * ε)) ^ N := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := one_pos.trans hL1
  have hLpos : 0 < L := by omega
  have hα : 0 < 1 / 4 - 9 * ε := by linarith
  obtain ⟨Pβ, hPβ⟩ : ∃ Pβ : ℝ, Pβ = (Dβ * (L : ℝ) ^ 2 / h + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 :=
    ⟨_, rfl⟩
  have hPβ0 : 0 ≤ Pβ := by
    rw [hPβ]
    positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = 2 * 2 ^ N * CW * Pβ * Real.exp (ϑ₀ * (4 * ((L ^ m : ℕ) : ℝ) + 7)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  obtain ⟨cq, hcq⟩ : ∃ cq : ℝ, cq = ϑ₀ * ((L ^ m : ℕ) : ℝ) / (8 * L) := ⟨_, rfl⟩
  have hcq0 : 0 < cq := by
    rw [hcq]
    positivity
  obtain ⟨V₃, -, hV₃⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le (fun _ : Unit ↦ A)
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ one_pos)
  refine ⟨max 1 (max V₃ (((1 / 4 - 9 * ε) * N + 1) / cq)), le_max_left _ _, ?_⟩
  intro v hv rs hrs a ha
  obtain ⟨hv1, hvB⟩ := max_le_iff.1 hv
  obtain ⟨hv3, hvc⟩ := max_le_iff.1 hvB
  have hv0 : 0 < v := by linarith
  have haL : h / (L : ℝ) ^ 2 ≤ a := by
    rcases ha with ha | ha
    · rw [ha]
      exact div_le_div_of_nonneg_left hh.le hL0 (le_self_pow₀ hL1.le two_ne_zero)
    · rw [ha]
  have ha0 : 0 < a := (div_pos hh (pow_pos hL0 2)).trans_le haL
  have hpβ : (Dβ / a + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 ≤ Pβ := by
    have hDa : Dβ / a ≤ Dβ * (L : ℝ) ^ 2 / h :=
      calc Dβ / a ≤ Dβ / (h / (L : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left hDβ (div_pos hh (pow_pos hL0 2)) haL
        _ = Dβ * (L : ℝ) ^ 2 / h := by rw [div_div_eq_mul_div]
    rw [hPβ]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hv2 : v ^ 2 ≤ rs := (pow_le_pow_right₀ hv1 hr).trans hrs
  have hexp : Real.exp (-ϑ₀ * (((L ^ m : ℕ) : ℝ) * rs / (8 * L) - 4 * ((L ^ m : ℕ) : ℝ) - 7)) ≤
      Real.exp (ϑ₀ * (4 * ((L ^ m : ℕ) : ℝ) + 7)) * Real.exp (-(cq * v ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : cq * v ^ 2 ≤ cq * rs := mul_le_mul_of_nonneg_left hv2 hcq0.le
    have h2 : cq * rs = ϑ₀ * (((L ^ m : ℕ) : ℝ) * rs / (8 * L)) := by
      rw [hcq]
      ring
    have h3 : -ϑ₀ * (((L ^ m : ℕ) : ℝ) * rs / (8 * L) - 4 * ((L ^ m : ℕ) : ℝ) - 7) =
        ϑ₀ * (4 * ((L ^ m : ℕ) : ℝ) + 7) - ϑ₀ * (((L ^ m : ℕ) : ℝ) * rs / (8 * L)) := by ring
    rw [h3]
    linarith
  have h3 : A * v ^ (0 : ℝ) * Real.exp (-1 * v) ≤ 1 := hV₃ v hv3 ()
  rw [Real.rpow_zero, mul_one, neg_one_mul] at h3
  have hcv : (1 / 4 - 9 * ε) * N + 1 ≤ cq * v := by
    have := (div_le_iff₀ hcq0).1 hvc
    linarith
  have hq2 : Real.exp (-(cq * v ^ 2)) ≤ Real.exp (-(((1 / 4 - 9 * ε) * N + 1) * v)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hcv hv0.le])
  have hsplit : Real.exp (-(((1 / 4 - 9 * ε) * N + 1) * v)) =
      Real.exp (-v) * Real.exp (N * (-(1 / 4 - 9 * ε) * v)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hqa : Real.exp (-v) ^ (1 / 4 - 9 * ε) = Real.exp (-(1 / 4 - 9 * ε) * v) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hx0 : 0 ≤ Real.exp (-v) ^ (1 / 4 - 9 * ε) := Real.rpow_nonneg (Real.exp_pos _).le _
  calc 2 * (2 ^ N * CW * (Dβ / a + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
        Real.exp (-ϑ₀ * (((L ^ m : ℕ) : ℝ) * rs / (8 * L) - 4 * ((L ^ m : ℕ) : ℝ) - 7))) ≤
      2 * (2 ^ N * CW * Pβ *
        (Real.exp (ϑ₀ * (4 * ((L ^ m : ℕ) : ℝ) + 7)) * Real.exp (-(cq * v ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpβ (by positivity))
          hexp (Real.exp_pos _).le (by positivity)) (by norm_num)
    _ = A * Real.exp (-(cq * v ^ 2)) := by
        rw [hA]
        ring
    _ ≤ A * Real.exp (-(((1 / 4 - 9 * ε) * N + 1) * v)) := mul_le_mul_of_nonneg_left hq2 hA0
    _ = A * Real.exp (-v) * Real.exp (N * (-(1 / 4 - 9 * ε) * v)) := by
        rw [hsplit]
        ring
    _ ≤ 1 * Real.exp (N * (-(1 / 4 - 9 * ε) * v)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (Real.exp (-v) ^ (1 / 4 - 9 * ε)) ^ N := by
        rw [one_mul, Real.exp_nat_mul, ← hqa]
    _ ≤ (6 * Real.exp (-v) ^ (1 / 4 - 9 * ε)) ^ N := pow_le_pow_left₀ hx0 (by linarith) N

/-- WEAKER THAN THE PRINT, said first: a statement at the data level, on a half-line of the stop
log-charge `v`; the stop facts it reads (`r_* ≥ v^r` and the mesh `a ∈ {h/L, h/L²}`) are
hypotheses on the datum; `C_W` and `ϑ_0` are binders fixed before `V` (the print fixes them from
the construction constants, l.18980–18988); `0 ≤ s < 1` in place of `0 < s < 1`; the one-cell
error is taken at its printed bound `M_1 = 3 e_*^{1/4-9ε}`.
**The jet conditions of the stop on a half-line** (QED3.tex 31a47c5 prop:interacting-complement
l.19067–19077 with eq:interacting-separation-errors l.18980–18988 and
eq:interacting-one-cell-error l.18213–18216, and their proof in
prop:interacting-positive-threshold l.19532–19546): for `L > 1`, `ε < 1/36`, `h > 0`, `m`,
`r ≥ 2`, every `N`, `0 ≤ s < 1`, `C_W ≥ 0`, `ϑ_0 > 0` and `D_β ≥ 0` there is `V ≥ 1` such that
for every `v ≥ V`, every `r_* ≥ v^r` and every mesh `a ∈ {h/L, h/L²}`, with
`κ̄_1 = 6 e_*^{1/4-9ε}` (`e_* = e^{-v}`): `0 ≤ κ̄_1`, `2 M_1 ≤ κ̄_1`, `κ̄_1 ≤ 1`,
`2 ϖ_sep^+ ≤ κ̄_1^N` and `N κ̄_1^{1-s} ≤ 1/2`, with `ϖ_sep^+` as in
`exists_halfLine_separationError_le`. BINDER ORDER: the constants; `V`; `v`; `r_*`; `a`. Proof:
`exists_halfLine_kappaBar_le` and `exists_halfLine_separationError_le` on one half-line. -/
theorem exists_halfLine_jetConditions {L : ℕ} (hL : 1 < L) {ε : ℝ} (hε36 : ε < 1 / 36) {h : ℝ}
    (hh : 0 < h) (m : ℕ) {r : ℕ} (hr : 2 ≤ r) (N : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {CW ϑ₀ Dβ : ℝ} (hCW : 0 ≤ CW) (hϑ₀ : 0 < ϑ₀) (hDβ : 0 ≤ Dβ) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ v : ℝ, V ≤ v → ∀ rs : ℝ, v ^ r ≤ rs →
      ∀ a : ℝ, (a = h / L ∨ a = h / L ^ 2) →
      0 ≤ 6 * Real.exp (-v) ^ (1 / 4 - 9 * ε) ∧
      2 * (3 * Real.exp (-v) ^ (1 / 4 - 9 * ε)) ≤ 6 * Real.exp (-v) ^ (1 / 4 - 9 * ε) ∧
      6 * Real.exp (-v) ^ (1 / 4 - 9 * ε) ≤ 1 ∧
      2 * (2 ^ N * CW * (Dβ / a + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-ϑ₀ * (((L ^ m : ℕ) : ℝ) * rs / (8 * L) - 4 * ((L ^ m : ℕ) : ℝ) - 7))) ≤
        (6 * Real.exp (-v) ^ (1 / 4 - 9 * ε)) ^ N ∧
      (N : ℝ) * (6 * Real.exp (-v) ^ (1 / 4 - 9 * ε)) ^ (1 - s) ≤ 1 / 2 := by
  obtain ⟨V₁, hV₁, H₁⟩ := exists_halfLine_kappaBar_le hε36 N hs0 hs1
  obtain ⟨V₂, -, H₂⟩ := exists_halfLine_separationError_le hL hε36 hh m hr N hCW hϑ₀ hDβ
  refine ⟨max V₁ V₂, le_max_of_le_left hV₁, fun v hv rs hrs a ha ↦ ?_⟩
  have hκ := H₁ v ((le_max_left _ _).trans hv)
  exact ⟨by positivity, le_of_eq (by ring), hκ.1,
    H₂ v ((le_max_right _ _).trans hv) rs hrs a ha, hκ.2⟩

/-- WEAKER THAN THE PRINT, said first: everything said first in `exists_halfLine_jetConditions`
and in `exists_chargeCeiling_referenceStop_scales`; the stop facts are discharged, the closed
conditions on the constants stay hypotheses, and `C_W`, `ϑ_0` are fixed before the ceiling.
**The jet conditions at the reference stop, below one charge ceiling** (QED3.tex 31a47c5
prop:interacting-positive-threshold l.19458–19469, proof l.19481–19546 and l.19594–19598, with
eq:interacting-jet-conditions l.19073–19077 and eq:interacting-separation-errors
l.18980–18988): for `L > 1`, `ε < 1/36`, `h > 0`, `m`, `r ≥ 2`, every `N`, `0 ≤ s < 1`,
`C_W ≥ 0`, `ϑ_0 > 0` and `D_β ≥ 0`, there is ONE ceiling `e₀ > 0` such that for every charge
`0 < e ≤ e₀`, with `v_K = -log(e√h)`, every reference side `T + 1 = m + i_0`, every cutoff level
`K ≥ 3` and every mesh `η` with `η L^K = h`, at the stop `k_* = stopLevel L m r T K v_K`
(`e_* = e^{-v_*}`, `κ̄_1 = 6 e_*^{1/4-9ε}`, `a_* = η L^{k_*}`, `r_* = L K'_{k_*}`, `M = L^m`):
`0 ≤ κ̄_1`, `2 M_1 ≤ κ̄_1` at `M_1 = 3 e_*^{1/4-9ε}`, `κ̄_1 ≤ 1`, `2 ϖ_sep^+ ≤ κ̄_1^N` and
`N κ̄_1^{1-s} ≤ 1/2`. BINDER ORDER: the constants; `e₀`; `e`; `v_K`; `T`, `K`; `η`. Proof: the
half-line of `exists_halfLine_jetConditions`, then `exists_chargeCeiling_referenceStop_scales`
on it (`r_* ≥ v_*^r`, the stop mesh). -/
theorem exists_chargeCeiling_jetConditions_referenceStop {L : ℕ} (hL : 1 < L) {ε : ℝ}
    (hε36 : ε < 1 / 36) {h : ℝ} (hh : 0 < h) (m : ℕ) {r : ℕ} (hr : 2 ≤ r) (N : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) {CW ϑ₀ Dβ : ℝ} (hCW : 0 ≤ CW) (hϑ₀ : 0 < ϑ₀) (hDβ : 0 ≤ Dβ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ vK : ℝ, vK = -Real.log (e * √h) →
      ∀ T K : ℕ, T + 1 = m + depthSizeExp L r vK 0 → 3 ≤ K → ∀ η : ℝ,
      η * ((L ^ K : ℕ) : ℝ) = h →
      0 ≤ 6 * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (1 / 4 - 9 * ε) ∧
      2 * (3 * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^
          (1 / 4 - 9 * ε)) ≤
        6 * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (1 / 4 - 9 * ε) ∧
      6 * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ (1 / 4 - 9 * ε) ≤ 1 ∧
      2 * (2 ^ N * CW * (Dβ / (η * ((L ^ stopLevel L m r T K vK : ℕ) : ℝ)) +
            2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-ϑ₀ * (((L ^ m : ℕ) : ℝ) *
            ((L * chamberFlowSide L m T K (stopLevel L m r T K vK) : ℕ) : ℝ) / (8 * L) -
              4 * ((L ^ m : ℕ) : ℝ) - 7))) ≤
        (6 * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^
          (1 / 4 - 9 * ε)) ^ N ∧
      (N : ℝ) * (6 * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^
        (1 / 4 - 9 * ε)) ^ (1 - s) ≤ 1 / 2 := by
  obtain ⟨V, -, HV⟩ := exists_halfLine_jetConditions hL hε36 hh m hr N hs0 hs1 hCW hϑ₀ hDβ
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_referenceStop_scales hL hh m (by omega : 1 ≤ r) V
  refine ⟨e₀, he₀, fun e he hle vK hvK T K hT hK η hη ↦ ?_⟩
  obtain ⟨-, ha, -, hV, -, -, hrs⟩ := H e he hle vK hvK T K hT hK η hη
  exact HV _ hV _ hrs _ ha

/-- **Witness of `exists_chargeCeiling_jetConditions_referenceStop` at a displayed datum**
(QED3.tex 31a47c5 l.19481–19546): for every admissible choice of the constants, below the
ceiling `e₀` of the statement there are a charge `e` and a reference side `T`
(`exists_referenceStopDatum`) such that with `K = 3` and `η = h/L³` all hypotheses of the
statement hold together; at that datum `κ̄_1 ≤ 1` and the separation condition
`2 ϖ_sep^+ ≤ κ̄_1^N` hold. SAID FIRST, what it does not show: any value of the constants (in
particular of `C_W` and `ϑ_0`); the other conclusions (`0 ≤ κ̄_1`, `2 M_1 ≤ κ̄_1`,
`N κ̄_1^{1-s} ≤ 1/2`) are not displayed at the datum, although they hold there by the same
application. -/
theorem exists_chargeCeiling_jetConditions_referenceStop_witness {L : ℕ} (hL : 1 < L) {ε : ℝ}
    (hε36 : ε < 1 / 36) {h : ℝ} (hh : 0 < h) (m : ℕ) {r : ℕ} (hr : 2 ≤ r) (N : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) {CW ϑ₀ Dβ : ℝ} (hCW : 0 ≤ CW) (hϑ₀ : 0 < ϑ₀) (hDβ : 0 ≤ Dβ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∃ e : ℝ, 0 < e ∧ e ≤ e₀ ∧ ∃ T : ℕ,
      T + 1 = m + depthSizeExp L r (-Real.log (e * √h)) 0 ∧
      h / (L : ℝ) ^ 3 * ((L ^ 3 : ℕ) : ℝ) = h ∧
      6 * Real.exp (-depthLogCharge L (-Real.log (e * √h))
        (3 - stopLevel L m r T 3 (-Real.log (e * √h)))) ^ (1 / 4 - 9 * ε) ≤ 1 ∧
      2 * (2 ^ N * CW * (Dβ / (h / (L : ℝ) ^ 3 *
            ((L ^ stopLevel L m r T 3 (-Real.log (e * √h)) : ℕ) : ℝ)) +
            2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-ϑ₀ * (((L ^ m : ℕ) : ℝ) *
            ((L * chamberFlowSide L m T 3 (stopLevel L m r T 3 (-Real.log (e * √h))) : ℕ) :
              ℝ) / (8 * L) - 4 * ((L ^ m : ℕ) : ℝ) - 7))) ≤
        (6 * Real.exp (-depthLogCharge L (-Real.log (e * √h))
          (3 - stopLevel L m r T 3 (-Real.log (e * √h)))) ^ (1 / 4 - 9 * ε)) ^ N := by
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_jetConditions_referenceStop hL hε36 hh m hr N hs0
    hs1 hCW hϑ₀ hDβ
  obtain ⟨e, he, hle, T, hT⟩ := exists_referenceStopDatum hL hh m (by omega : 1 ≤ r) he₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hη : h / (L : ℝ) ^ 3 * ((L ^ 3 : ℕ) : ℝ) = h := by
    rw [Nat.cast_pow]
    exact div_mul_cancel₀ h (pow_ne_zero 3 hL0.ne')
  obtain ⟨-, -, hκ, hsep, -⟩ := H e he hle _ rfl T 3 hT le_rfl (h / (L : ℝ) ^ 3) hη
  exact ⟨e₀, he₀, e, he, hle, T, hT, hη, hκ, hsep⟩

end AbelianGauge

/-- info:
'AbelianGauge.exists_halfLine_kappaBar_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_halfLine_kappaBar_le

/-- info:
'AbelianGauge.exists_halfLine_separationError_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_halfLine_separationError_le

/-- info:
'AbelianGauge.exists_halfLine_jetConditions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_halfLine_jetConditions

/-- info:
'AbelianGauge.exists_chargeCeiling_jetConditions_referenceStop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_jetConditions_referenceStop

/-- info:
'AbelianGauge.exists_chargeCeiling_jetConditions_referenceStop_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_jetConditions_referenceStop_witness
