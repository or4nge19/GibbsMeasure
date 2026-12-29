/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCalibration

/-!
# The photon bound at the stop, applied at a non-zero field

QED3.tex 31a47c5 l.14864–14877 (the photon field of eq:terminal-common-gauge and its bound), at
the fourth stop condition l.14838 and the charges l.13340–13343, l.13421: the composed bound
`photonBound_terminalCalibConst_of_stop` applied at the carrier's photon constants (the kernel
clause eq:photon-kernel-regularity l.4557–4563, `exists_photonConstants`), at a curvature
threshold `p` that meets the fourth stop condition, and at one non-zero field of the small set:
the two-link field `t (δ_{(0, e₀)} - δ_{(e₁, e₀)})`, of mean zero, with curl `2t` on the
plaquette `(0; e₀, e₁)`. The bounded quantity `|q H_k A^g|` is not zero at some link.

* `AbelianGauge.exists_photonBound_terminalCalibConst_of_stop_twoLinkField`.

## References

* QED3.tex 31a47c5: l.4557–4563, l.13340–13343, l.13421, l.14833–14838, l.14864–14877.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

/-- A two-link field gives an admissible, mean-zero configuration with nonzero curl on every
torus of side at least two. The threshold is four times the amplitude. -/
theorem twoLink_mem_terminalSmall_and_curl (N : ℕ) [NeZero N] (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 < t) :
    let A := fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (if l = ⟨0, 0⟩ then t else 0) -
      if l = ⟨(Pi.single 1 1 : Fin 3 → ZMod N), 0⟩ then t else 0
    A ∈ terminalSmall (Fin 3) N (4 * t) ∧ dirMean A = 0 ∧
      Abelian.curl (Pi.single · 1) A ⟨0, 0, 1, by decide⟩ = 2 * t := by
  intro A
  have he1 : (Pi.single 1 1 : Fin 3 → ZMod N) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp only [Pi.single_eq_same, Pi.zero_apply] at h1
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero h1
  have hAv : ∀ l, A l = (if l = ⟨0, 0⟩ then t else 0) -
      if l = ⟨(Pi.single 1 1 : Fin 3 → ZMod N), 0⟩ then t else 0 := fun l ↦ by
    rfl
  have hAb : ∀ l, |A l| ≤ t := by
    intro l
    rw [hAv]
    split_ifs <;> simp [abs_of_pos ht0, ht0.le]
  have key : ∀ a b c d : ℝ, |a| ≤ t → |b| ≤ t → |c| ≤ t → |d| ≤ t →
      |a + b - c - d| ≤ 4 * t := by
    intro a b c d ha hb hc hd
    rw [abs_le] at ha hb hc hd ⊢
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]
  have hmem : A ∈ terminalSmall (Fin 3) N (4 * t) := by
    change ∀ P, |Abelian.curl (Pi.single · 1) A P| ≤ 4 * t
    intro P
    rw [Abelian.curl_apply]
    exact key _ _ _ _ (hAb _) (hAb _) (hAb _) (hAb _)
  have hsum : ∀ (μ ν : Fin 3) (x₀ : Fin 3 → ZMod N),
      ∑ z : Fin 3 → ZMod N,
        (if (⟨z, μ⟩ : LatticeLink (Fin 3 → ZMod N) (Fin 3)) = ⟨x₀, ν⟩ then t else 0) =
        if μ = ν then t else 0 := by
    intro μ ν x₀
    by_cases h : μ = ν
    · subst h
      simp
    · simp [h]
  have hmean : dirMean A = 0 := by
    funext μ
    simp only [dirMean, hAv, Finset.sum_sub_distrib, hsum, sub_self, mul_zero, Pi.zero_apply]
  have hcurl : Abelian.curl (Pi.single · 1) A ⟨0, 0, 1, by decide⟩ = 2 * t := by
    rw [Abelian.curl_apply]
    simp only [hAv]
    simp [he1, he1.symm]
    ring
  exact ⟨hmem, hmean, hcurl⟩

/-- **The photon bound at the stop at a non-zero field** (a WITNESS of
`photonBound_terminalCalibConst_of_stop`; QED3.tex 31a47c5 l.14864–14877, l.14838). NOT SHOWN,
first: that `C_P`, `γ_P` (those of `exists_photonConstants` at the Hölder exponent `0` and the
standard basis) are the constants that the calibration reads (row QED3-ORDERED-CALIBRATION); that
`p` is the print's threshold `p_* = v_*^p` (here `p = e^{-ε}/(8 C₀ N²)`, chosen to meet the fourth
stop condition); the other stop conditions; a field of the print's size; the sharpness of the
bound. SHOWN: for odd `L`, `C^F ≥ 0`, `γ^F > 0`, a stop depth `s ≤ K` with `k = K - s`, `N ≥ 2`,
the charges `q = e^{-v̂_K}`, `e = e^{-v̂_s}` and every real `ε`, the hypotheses of the bound hold
at `p` (the fourth stop condition both as `≤` and as the print's strict `<`), the field
`A = t (δ_{(0, e₀)} - δ_{(e₁, e₀)})`, `t = c_k p / 4`, lies in the small set
`|curl A| ≤ c_k p`, has mean zero and curl `2 t > 0` on the plaquette `(0; e₀, e₁)`, the bound's
two conclusions hold at `A`, and the left side `|q H_k A^g|` is positive at some link
(`Q_k H_k = 1` and `curl ∇ = 0`). -/
theorem exists_photonBound_terminalCalibConst_of_stop_twoLinkField {L : ℕ} [NeZero L]
    (hL : Odd L) :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF → ∀ {K s k : ℕ}, s ≤ K → k = K - s →
      ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ {T : ℕ} (hT : T = L ^ k * N) {vK q e ε p t : ℝ}
        {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ},
      q = Real.exp (-depthLogCharge L vK K) → e = Real.exp (-depthLogCharge L vK s) →
      p = e ^ (-ε) / (8 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2) →
      t = towerCurlScale L (Fin 3) k * p / 4 →
      A = (fun l ↦ (if l = ⟨0, 0⟩ then t else 0) -
        if l = ⟨(Pi.single 1 1 : Fin 3 → ZMod N), 0⟩ then t else 0) →
      0 ≤ p ∧ 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε) ∧
        4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p < e ^ (-ε) ∧
        A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p) ∧ dirMean A = 0 ∧
        0 < t ∧ Abelian.curl (Pi.single · 1) A ⟨0, 0, 1, by decide⟩ = 2 * t ∧
        (∀ l, |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
          (A - gradient (Pi.single · 1) (basePointPotential A 0))) l| ≤
          ((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 *
            (towerCurlScale L (Fin 3) k * p))) ∧
        2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 *
          (towerCurlScale L (Fin 3) k * p) ≤ e ^ (1 - ε) / 2 ∧
        ∃ l, 0 < |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
          (A - gradient (Pi.single · 1) (basePointPotential A 0))) l| := by
  obtain ⟨CP, γP, hC, hγ, -, hP, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one L hL (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) L))
  have hCP : 0 ≤ CP := le_trans (by positivity) hC
  refine ⟨CP, γP, hCP, hγ, hP, ?_⟩
  intro CF γF hCF hγF K s k hs hk N _ hN T hT vK q e ε p t A hq he hp ht hA
  have hC₀ : 1 ≤ terminalCalibConst CP γP CF γF := one_le_terminalCalibConst CP γP hCF hγF
  have he0 : 0 < e := by
    rw [he]
    exact Real.exp_pos _
  have hq0 : q ≠ 0 := by
    rw [hq]
    exact (Real.exp_pos _).ne'
  have hN0 : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 2
  have hden : 0 < 8 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hN0
  have hε : 0 < e ^ (-ε) := Real.rpow_pos_of_pos he0 _
  have hp0 : 0 < p := by
    rw [hp]
    exact div_pos hε hden
  have h4 : 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p = e ^ (-ε) / 2 := by
    rw [hp]
    field_simp
    ring
  have hs₄ : 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε) := by
    rw [h4]
    linarith
  have hs₄' : 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p < e ^ (-ε) := by
    rw [h4]
    linarith
  have hck : 0 < towerCurlScale L (Fin 3) k := towerCurlScale_pos k
  have ht0 : 0 < t := by
    rw [ht]
    exact div_pos (mul_pos hck hp0) (by norm_num)
  obtain ⟨hmem', hmean, hcurl⟩ := twoLink_mem_terminalSmall_and_curl N hN ht0
  rw [← hA] at hmem' hmean hcurl
  have hmem : A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p) := by
    simpa only [show 4 * t = towerCurlScale L (Fin 3) k * p by rw [ht]; ring] using hmem'
  have hAg : A - gradient (Pi.single · 1) (basePointPotential A 0) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun B ↦ Abelian.curl (Pi.single · 1) B ⟨0, 0, 1, by decide⟩) h0
    simp only [map_sub, Pi.sub_apply, Abelian.curl_gradient, Pi.zero_apply, sub_zero,
      map_zero] at h1
    rw [hcurl] at h1
    linarith
  have hH : lineLandauMinimizer L N k (A - gradient (Pi.single · 1) (basePointPotential A 0)) ≠
      0 := by
    intro h0
    apply hAg
    have h1 := iterLineAverage_lineLandauMinimizer (L := L) k
      (A - gradient (Pi.single · 1) (basePointPotential A 0))
    rw [h0, map_zero] at h1
    exact h1.symm
  have hTr : linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k
      (A - gradient (Pi.single · 1) (basePointPotential A 0))) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2 hH
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hTr
  obtain ⟨hbd, hεB⟩ := photonBound_terminalCalibConst_of_stop hCP hγ hP CF γF hL hs hk N hT hq
    he ε p hp0.le hs₄
  exact ⟨hp0.le, hs₄, hs₄', hmem, hmean, ht0, hcurl, hbd A hmem hmean, hεB, l,
    abs_pos.2 (mul_ne_zero hq0 hl)⟩

end AbelianGauge

/-- info: 'AbelianGauge.twoLink_mem_terminalSmall_and_curl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.twoLink_mem_terminalSmall_and_curl
