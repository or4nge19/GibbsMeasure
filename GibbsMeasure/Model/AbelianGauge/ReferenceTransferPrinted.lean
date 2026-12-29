/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceTransfer

/-!
# The transferred Wick bounds at the printed constant `C_U` (current QED3.tex)

The current main manuscript (QED3.tex 31a47c5, `prop:transfer-UV-inputs` L19860–19887 and its
proof L19888–19931) replaces the reference hypothesis `|c_2| + |c_4|^{1/2} ≤ C_ref` of [VT] (used by
`referenceWickBound_le`) by the charge-dependent free-jet bounds of eq:transfer-free-input
(L19838–19845), `|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}`, and the error `C_ref(e + η^{1/4})` by
the pure `(C_β^fr + 1) e^σ` (the threshold `N_uv(e)` absorbs the mesh error, L19850–19856). This
file proves the resulting first display eq:transfer-small-Wick at the printed constant:

* `transferCU`: `C_U = max {C_Γ^tr (C_ref + 2B_4), C_Γ^tr [C_ref + 2(1 + J)B_2], C_β^fr + 1}`,
  `B_4 = 600 N_*² s_β⁴ + 16 J²`, `B_2 = 12 N_* s_β² + J` (eq:transfer-CU, L19926–19931), with
  `C_Γ^tr = referenceGammaConst L C_mat`;
* `add_two_mul_wickMoment_four_le`, `one_add_abs_mul_add_two_mul_wickMoment_two_le`: the quartic
  and quadratic entries of `C_U` (real arithmetic); `mul_le_mul_mul_rpow_sub`: the factor
  `e^δ ≤ C_Γ^tr e^{-ℓ}`;
* `referenceWickBound_le_transferCU`: under `eq:transfer-W3`, `D^mat ≤ C_mat` and
  eq:transfer-terminal-input (L19808–19816) at the printed `𝔢 = s(1/4 - 9ε) - 12ε`
  (eq:transfer-charge-exponents, `0 < s < 1`, `0 < ε ≤ 1/200`), eq:transfer-free-input and
  `v_η ≤ s_β²`: `u_4 ≤ C_U e^σ`, `(1 + |c_2|) u_2 ≤ C_U e^σ`, `|c_4 - 3c_2² - b| ≤ C_U e^σ`,
  `σ = 𝔢 - 2a_L/N_*`. A reduction of `prop:transfer-UV-inputs`, NOT the source statement: the
  free input eq:transfer-free-input (from eq:interacting-free-jet and `prop:response-fourth` with
  the threshold `N_uv(e)`) is a hypothesis here, and the translated-Wick product bound and the
  test-function clauses are not stated (Divergences QED3-RG-LEAF). No sign of `b` enters.
-/

@[expose] public section

noncomputable section

open Real

namespace AbelianGauge

/-- **The printed transfer constant** `C_U` (QED3.tex 31a47c5 eq:transfer-CU, L19926–19931):
`max {C_Γ^tr (C_ref + 2B_4), C_Γ^tr [C_ref + 2(1 + J)B_2], C_β^fr + 1}` with
`B_4 = 600 N_*² s⁴ + 16 J²`, `B_2 = 12 N_* s² + J`, `N_* = 8L³`, `s = s_β`. -/
def transferCU (L : ℕ) (Cmat Cref s J Cfr : ℝ) : ℝ :=
  max (referenceGammaConst L Cmat *
      (Cref + 2 * (600 * (8 * (L : ℝ) ^ 3) ^ 2 * s ^ 4 + 16 * J ^ 2)))
    (max (referenceGammaConst L Cmat *
      (Cref + 2 * (1 + J) * (12 * (8 * (L : ℝ) ^ 3) * s ^ 2 + J))) (Cfr + 1))

/-- The quartic entry of `C_U` (QED3.tex 31a47c5 L19926–19931, first entry): for `0 < e ≤ 1`,
`ε ≤ 1/200`, `𝔢 ≤ 1/4`, `0 ≤ v ≤ s_β²`, `|c_4| ≤ 16 J² e^{-12ε}` and `Θ ≤ C_ref e^𝔢`,
`Θ + 2e⁶(M_4 + |c_4|) ≤ (C_ref + 2B_4) e^𝔢`, `M_4 = wickMoment N v e 4`,
`B_4 = 600 N² s_β⁴ + 16 J²`. -/
theorem add_two_mul_wickMoment_four_le {e 𝔢 ε N v sβ J Cref c Θ : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) (hε200 : ε ≤ 1 / 200) (h𝔢 : 𝔢 ≤ 1 / 4) (hv0 : 0 ≤ v) (hv : v ≤ sβ ^ 2)
    (hc : |c| ≤ 16 * J ^ 2 * e ^ (-12 * ε)) (hΘ : Θ ≤ Cref * e ^ 𝔢) :
    Θ + 2 * e ^ 6 * (wickMoment N v e 4 + |c|) ≤
      (Cref + 2 * (600 * N ^ 2 * sβ ^ 4 + 16 * J ^ 2)) * e ^ 𝔢 := by
  have he0 : e ≠ 0 := he.ne'
  have hrp : ∀ a b : ℝ, b ≤ a → e ^ a ≤ e ^ b := fun a b h ↦
    Real.rpow_le_rpow_of_exponent_ge he he1 h
  have hid : 2 * e ^ 6 * (wickMoment N v e 4 + |c|) =
      2 * (600 * N ^ 2 * v ^ 2 * e ^ 2) + 2 * (e ^ 6 * |c|) := by
    simp only [wickMoment]
    field_simp
  have hv2 : v ^ 2 ≤ sβ ^ 4 :=
    calc v ^ 2 ≤ (sβ ^ 2) ^ 2 := pow_le_pow_left₀ hv0 hv 2
      _ = sβ ^ 4 := by ring
  have h2 : e ^ 2 ≤ e ^ 𝔢 := by
    rw [← Real.rpow_natCast e 2]
    exact hrp _ _ (by push_cast; linarith)
  have a1 : 600 * N ^ 2 * v ^ 2 * e ^ 2 ≤ 600 * N ^ 2 * sβ ^ 4 * e ^ 𝔢 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hv2 (by positivity)) h2 (by positivity)
      (by positivity)
  have h6 : e ^ 6 * e ^ (-12 * ε) ≤ e ^ 𝔢 := by
    rw [← Real.rpow_natCast e 6, ← Real.rpow_add he]
    exact hrp _ _ (by push_cast; linarith)
  have a2 : e ^ 6 * |c| ≤ 16 * J ^ 2 * e ^ 𝔢 :=
    calc e ^ 6 * |c| ≤ e ^ 6 * (16 * J ^ 2 * e ^ (-12 * ε)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 16 * J ^ 2 * (e ^ 6 * e ^ (-12 * ε)) := by ring
      _ ≤ 16 * J ^ 2 * e ^ 𝔢 := mul_le_mul_of_nonneg_left h6 (by positivity)
  rw [hid]
  linarith

/-- The quadratic entry of `C_U` (QED3.tex 31a47c5 L19926–19931, second entry): for `0 < e ≤ 1`,
`0 < ε ≤ 1/200`, `𝔢 ≤ 1/4`, `0 ≤ N`, `0 ≤ J`, `0 ≤ v ≤ s_β²`, `|c_2| ≤ J e^{-6ε}` and
`(1 + |c_2|) Θ ≤ C_ref e^𝔢`, `(1 + |c_2|)(Θ + 2e⁶(M_2 + |c_2|)) ≤ [C_ref + 2(1 + J)B_2] e^𝔢`,
`M_2 = wickMoment N v e 2`, `B_2 = 12 N s_β² + J`. -/
theorem one_add_abs_mul_add_two_mul_wickMoment_two_le {e 𝔢 ε N v sβ J Cref c Θ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (h𝔢 : 𝔢 ≤ 1 / 4)
    (hN : 0 ≤ N) (hJ : 0 ≤ J) (hv0 : 0 ≤ v) (hv : v ≤ sβ ^ 2) (hc : |c| ≤ J * e ^ (-6 * ε))
    (hΘ : (1 + |c|) * Θ ≤ Cref * e ^ 𝔢) :
    (1 + |c|) * (Θ + 2 * e ^ 6 * (wickMoment N v e 2 + |c|)) ≤
      (Cref + 2 * (1 + J) * (12 * N * sβ ^ 2 + J)) * e ^ 𝔢 := by
  have he0 : e ≠ 0 := he.ne'
  have hrp : ∀ a b : ℝ, b ≤ a → e ^ a ≤ e ^ b := fun a b h ↦
    Real.rpow_le_rpow_of_exponent_ge he he1 h
  have hid : 2 * e ^ 6 * (wickMoment N v e 2 + |c|) = 24 * N * v * e ^ 4 + 2 * e ^ 6 * |c| := by
    simp only [wickMoment]
    field_simp
    ring
  have h64 : e ^ 6 * e ^ (-6 * ε) ≤ e ^ 4 := by
    rw [← Real.rpow_natCast e 6, ← Real.rpow_add he, ← Real.rpow_natCast e 4]
    exact hrp _ _ (by push_cast; linarith)
  have a1 : N * v * e ^ 4 ≤ N * sβ ^ 2 * e ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hN) (by positivity)
  have a2 : e ^ 6 * |c| ≤ J * e ^ 4 :=
    calc e ^ 6 * |c| ≤ e ^ 6 * (J * e ^ (-6 * ε)) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = J * (e ^ 6 * e ^ (-6 * ε)) := by ring
      _ ≤ J * e ^ 4 := mul_le_mul_of_nonneg_left h64 hJ
  have hX : 24 * N * v * e ^ 4 + 2 * e ^ 6 * |c| ≤ 2 * (12 * N * sβ ^ 2 + J) * e ^ 4 := by
    linarith
  have hX0 : 0 ≤ 24 * N * v * e ^ 4 + 2 * e ^ 6 * |c| :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN) hv0) (by positivity))
      (mul_nonneg (by positivity) (abs_nonneg _))
  have hB2 : 0 ≤ 12 * N * sβ ^ 2 + J :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN) (sq_nonneg _)) hJ
  have hinv : 1 ≤ e ^ (-6 * ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he1 (by linarith)
  have h1c : 1 + |c| ≤ (1 + J) * e ^ (-6 * ε) :=
    calc 1 + |c| ≤ e ^ (-6 * ε) + J * e ^ (-6 * ε) := add_le_add hinv hc
      _ = (1 + J) * e ^ (-6 * ε) := by ring
  have h46 : e ^ (-6 * ε) * e ^ 4 ≤ e ^ 𝔢 := by
    rw [← Real.rpow_natCast e 4, ← Real.rpow_add he]
    exact hrp _ _ (by push_cast; linarith)
  have hY : (1 + |c|) * (24 * N * v * e ^ 4 + 2 * e ^ 6 * |c|) ≤
      2 * (1 + J) * (12 * N * sβ ^ 2 + J) * e ^ 𝔢 :=
    calc (1 + |c|) * (24 * N * v * e ^ 4 + 2 * e ^ 6 * |c|)
        ≤ ((1 + J) * e ^ (-6 * ε)) * (2 * (12 * N * sβ ^ 2 + J) * e ^ 4) :=
          mul_le_mul h1c hX hX0 (mul_nonneg (by linarith) (by positivity))
      _ = 2 * (1 + J) * (12 * N * sβ ^ 2 + J) * (e ^ (-6 * ε) * e ^ 4) := by ring
      _ ≤ 2 * (1 + J) * (12 * N * sβ ^ 2 + J) * e ^ 𝔢 :=
          mul_le_mul_of_nonneg_left h46 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hB2)
  rw [hid]
  linarith

/-- The transfer factor: `Γ ≤ C_Γ e^{-ℓ}`, `0 ≤ T ≤ A e^𝔢` give `Γ T ≤ C_Γ A e^{𝔢-ℓ}`. -/
theorem mul_le_mul_mul_rpow_sub {Γ T CΓ A e 𝔢 ℓ : ℝ} (he : 0 < e) (hCΓ : 0 ≤ CΓ)
    (hΓ : Γ ≤ CΓ * e ^ (-ℓ)) (hT : 0 ≤ T) (hTA : T ≤ A * e ^ 𝔢) :
    Γ * T ≤ CΓ * A * e ^ (𝔢 - ℓ) :=
  calc Γ * T ≤ CΓ * e ^ (-ℓ) * T := mul_le_mul_of_nonneg_right hΓ hT
    _ ≤ CΓ * e ^ (-ℓ) * (A * e ^ 𝔢) :=
        mul_le_mul_of_nonneg_left hTA (mul_nonneg hCΓ (Real.rpow_nonneg he.le _))
    _ = CΓ * A * e ^ (𝔢 - ℓ) := by rw [sub_eq_add_neg, Real.rpow_add he]; ring

variable {w : Fin 4 → ℝ} {ρ : ℝ}

/-- **eq:transfer-small-Wick at the printed `C_U`** (reduction of QED3.tex 31a47c5
`prop:transfer-UV-inputs`, first display L19867–19871, to its inputs; NOT the source statement,
see the module docstring): on the reference tori `(ℤ/n)³`, `(ℤ/Ln)³` at charge `0 < e ≤ 1/3`,
mesh `η`, side `nη ≥ 1`, under `eq:transfer-W3`, `D^mat ≤ C_mat`, eq:transfer-terminal-input
`Θ_4 ≤ C_ref e^𝔢`, `(1 + |c_2|) Θ_2 ≤ C_ref e^𝔢` at the printed `𝔢 = s(1/4 - 9ε) - 12ε`,
eq:transfer-free-input `|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}`,
`|c_4 - 3c_2² - b| ≤ (C_β^fr + 1) e^σ`, and `v_η ≤ s_β²`: the transferred bounds
`u_k = referenceWickBound … k` satisfy `u_4 ≤ C_U e^σ`, `(1 + |c_2|) u_2 ≤ C_U e^σ` and
`|c_4 - 3c_2² - b| ≤ C_U e^σ`, `σ = 𝔢 - 2a_L/N_*`, `C_U = transferCU L C_mat C_ref s_β J C_β^fr`
independent of `e`, `η`, the placement and the outer volume. -/
theorem referenceWickBound_le_transferCU {L n : ℕ} [NeZero L] [NeZero n] (p : ℕ) (hL : 5 ≤ L)
    (hn : 2 ≤ n) (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3)) (hρ : |ρ| < 1)
    (μ : ℝ) {e η : ℝ} (he : 0 < e) (he3 : e ≤ 1 / 3) (hη : 0 < η) (hR : 1 ≤ n * η)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (n * η)) * Real.log (1 / e) ≤ π ^ 2)
    {s ε : ℝ} (_hs : 0 < s) (hs1 : s < 1) (hε : 0 < ε) (hε200 : ε ≤ 1 / 200)
    {Cmat Cref sβ J Cfr : ℝ} (hJ : 0 ≤ J)
    (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) {c₂ c₄ b : ℝ}
    (hmat : matterDefect L (matterPartition n (e * √η) Matrix.pauli w ρ (μ + ρ / 2 * ∑ i, w i))
      (matterPartition (L * n) (e * √η) Matrix.pauli w ρ (μ + ρ / 2 * ∑ i, w i)) ≤ Cmat)
    (hΘ₄ : referenceRoot n p L w ρ μ (e * √η) η e c₄ v β 4 ≤
      Cref * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε))
    (hΘ₂ : (1 + |c₂|) * referenceRoot n p L w ρ μ (e * √η) η e c₂ v β 2 ≤
      Cref * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε))
    (hc₂ : |c₂| ≤ J * e ^ (-6 * ε)) (hc₄ : |c₄| ≤ 16 * J ^ 2 * e ^ (-12 * ε))
    (hcb : |c₄ - 3 * c₂ ^ 2 - b| ≤
      (Cfr + 1) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L))
    (hv0 : 0 ≤ latticeVariance η β) (hv : latticeVariance η β ≤ sβ ^ 2) :
    referenceWickBound n p L w ρ μ (e * √η) η e c₄ v β 4 ≤
        transferCU L Cmat Cref sβ J Cfr *
          e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
      (1 + |c₂|) * referenceWickBound n p L w ρ μ (e * √η) η e c₂ v β 2 ≤
        transferCU L Cmat Cref sβ J Cfr *
          e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
      |c₄ - 3 * c₂ ^ 2 - b| ≤ transferCU L Cmat Cref sβ J Cfr *
        e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) := by
  have he1 : e ≤ 1 := by linarith
  have h𝔢 : s * (1 / 4 - 9 * ε) - 12 * ε ≤ 1 / 4 := by
    have : s * (1 / 4 - 9 * ε) ≤ 1 * (1 / 4 - 9 * ε) :=
      mul_le_mul_of_nonneg_right hs1.le (by linarith)
    linarith
  have hCΓ : 0 ≤ referenceGammaConst L Cmat := by
    rw [referenceGammaConst]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hN : (0 : ℝ) ≤ 8 * (L : ℝ) ^ 3 := by positivity
  have hΓ := exp_referenceTransferExponent_le hL hn hw hw0 hw3 hρ μ he he3 hη hR hW3 hmat
  have hM : ∀ (c : ℝ) (k : ℕ),
      0 ≤ 2 * e ^ 6 * (wickMoment (8 * (L : ℝ) ^ 3) (latticeVariance η β) e k + |c|) := by
    intro c k
    refine mul_nonneg (by positivity) (add_nonneg ?_ (abs_nonneg _))
    unfold wickMoment
    split <;> first
      | exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN) hv0) (by positivity)
      | positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_le_mul_mul_rpow_sub he hCΓ hΓ
      (add_nonneg (referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _) (hM c₄ 4))
      (add_two_mul_wickMoment_four_le (N := 8 * (L : ℝ) ^ 3) he he1 hε200 h𝔢 hv0 hv hc₄ hΘ₄)
    rw [referenceWickBound]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg he.le _))
  · have h := mul_le_mul_mul_rpow_sub he hCΓ hΓ
      (mul_nonneg (by positivity) (add_nonneg (referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _)
        (hM c₂ 2)))
      (one_add_abs_mul_add_two_mul_wickMoment_two_le (N := 8 * (L : ℝ) ^ 3) he he1 hε hε200 h𝔢
        hN hJ hv0 hv hc₂ hΘ₂)
    rw [referenceWickBound]
    exact (mul_left_comm _ _ _).trans_le (h.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg he.le _)))
  · exact hcb.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg he.le _))

end AbelianGauge
