/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceTerminalInputPrinted
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelZeroMatch

/-!
# The transfer bounds from the reference coefficients as jets, and the level data of the stop

QED3.tex 31a47c5 prop:transfer-UV-inputs (l.19860–19871) with eq:transfer-free-input
(l.19835–19859): the transfer bounds follow from the reference roots (eq:interacting-Theta-bound),
from the reference coefficients written as the jets `c_m = (e^ℓ)^{(m)}(0)` of a function `ℓ`
(l.17911) and from Cauchy's estimate for `e^ℓ` (eq:interacting-free-jet l.18413–18421). With it,
the level data of eq:rgfl-physical-scales (l.13340: `e_{j+1} = L^{1/2} e_j`, `α_χ = π/e_j`) and
the small real facts used to read one stop through several statements.

* `referenceWickBound_le_transferCU_of_eq_iteratedDeriv_cexp`
* `levelData_of_eq_exp_neg_depthLogCharge`
* `div_le_and_le_mul_sqrt_of_eq_mul_sqrt`
* `eventually_dvd_pow_and_odd_div_and_lt_pow_and_le`
* `two_mul_mul_sq_mul_le_of_le`, `add_add_mul_sq_mul_mul_le_of_le`

## References

* QED3.tex 31a47c5: l.948–949, l.13340, l.17911, l.18413–18421, l.19835–19871.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **The transfer bounds from the jets of `e^ℓ`** (QED3.tex 31a47c5 prop:transfer-UV-inputs
l.19860–19871, eq:transfer-free-input l.19835–19859 with `c_m = N_0^{(m)}(0)` l.17911 and
eq:interacting-free-jet l.18413–18421), a REDUCTION. PREMISES, named first: `D^mat ≤ C_mat`; the
reference roots at the coefficients, `Θ_m ≤ 8 m! r^{-m} κ^s` (`m = 4, 2`); the coefficients as the
jets of `e^ℓ`, `c_m = (e^ℓ)^{(m)}(0)`; Cauchy's estimate `|(e^ℓ)^{(m)}(0)| ≤ m!·(1/2)/(4r)^m`; the
third display; the closed conditions of
`referenceWickBound_le_transferCU_of_referenceRoot_le_of_abs_le` and `e/L ≤ e_*`. CONCLUSION:
the transfer bounds at `C_ref = 3·10⁵ C_b⁴ h^{1/8}` and `J = C_b² L^{6ε}` (the print's `J`,
l.19841). -/
theorem referenceWickBound_le_transferCU_of_eq_iteratedDeriv_cexp {L n : ℕ} [NeZero L]
    [NeZero n] (p : ℕ) (hL : 5 ≤ L) (hn : 2 ≤ n) {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3)) {ρ : ℝ} (hρ : |ρ| < 1) (μ mref : ℝ) {e η : ℝ}
    (he : 0 < e) (he3 : e ≤ 1 / 3) (hη : 0 < η) (hR : 1 ≤ n * η)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (n * η)) * Real.log (1 / e) ≤ Real.pi ^ 2)
    {s ε : ℝ} (hs : 0 < s) (hs1 : s < 1) (hε : 0 < ε) (hε200 : ε ≤ 1 / 200)
    {Cmat sβ Cfr : ℝ} (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    {b r κ es Cb h : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hCb : 1 ≤ Cb)
    (hrdef : r = es ^ (3 * ε) / (4 * Cb)) (hκdef : κ = 6 * es ^ (1 / 4 - 9 * ε))
    (hE : 0 ≤ s * (1 / 4 - 9 * ε) - 12 * ε) (hh : 1 ≤ h) (hesh : es ≤ e * √h)
    (heL : e / L ≤ es)
    (hmat : matterDefect L (matterPartition n (e * √η) Matrix.pauli w ρ (μ + ρ / 2 * ∑ i, w i))
      (matterPartition (L * n) (e * √η) Matrix.pauli w ρ (μ + ρ / 2 * ∑ i, w i)) ≤ Cmat)
    {ℓ : ℂ → ℂ}
    (hid : ∀ d, (referenceFreeCoeff n p w ρ mref η v β d : ℂ) =
      iteratedDeriv d (fun s ↦ Complex.exp (ℓ s)) 0)
    (hjet : ∀ d, d ≠ 0 → ‖iteratedDeriv d (fun s ↦ Complex.exp (ℓ s)) 0‖ ≤
      (d.factorial : ℝ) * (1 / 2) / (4 * r) ^ d)
    (hΘ₄ : referenceRoot n p L w ρ μ (e * √η) η e (referenceFreeCoeff n p w ρ mref η v β 4) v β 4 ≤
      8 * (Nat.factorial 4 : ℝ) / r ^ 4 * κ ^ s)
    (hΘ₂ : referenceRoot n p L w ρ μ (e * √η) η e (referenceFreeCoeff n p w ρ mref η v β 2) v β 2 ≤
      8 * (Nat.factorial 2 : ℝ) / r ^ 2 * κ ^ s)
    (hcb : |referenceFreeCoeff n p w ρ mref η v β 4 -
        3 * referenceFreeCoeff n p w ρ mref η v β 2 ^ 2 - b| ≤
      (Cfr + 1) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L))
    (hv0 : 0 ≤ latticeVariance η β) (hv : latticeVariance η β ≤ sβ ^ 2) :
    referenceWickBound n p L w ρ μ (e * √η) η e (referenceFreeCoeff n p w ρ mref η v β 4) v β 4 ≤
        transferCU L Cmat (3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8)) sβ (Cb ^ 2 * L ^ (6 * ε))
          Cfr * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
      (1 + |referenceFreeCoeff n p w ρ mref η v β 2|) *
          referenceWickBound n p L w ρ μ (e * √η) η e (referenceFreeCoeff n p w ρ mref η v β 2) v
            β 2 ≤
        transferCU L Cmat (3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8)) sβ (Cb ^ 2 * L ^ (6 * ε))
          Cfr * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
      |referenceFreeCoeff n p w ρ mref η v β 4 -
          3 * referenceFreeCoeff n p w ρ mref η v β 2 ^ 2 - b| ≤
        transferCU L Cmat (3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8)) sβ (Cb ^ 2 * L ^ (6 * ε))
          Cfr * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) := by
  have hc : ∀ d, d ≠ 0 → |referenceFreeCoeff n p w ρ mref η v β d| ≤
      (d.factorial : ℝ) * (1 / 2) / (4 * r) ^ d := by
    intro d hd
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hid d]
    exact hjet d hd
  have hc₂ := hc 2 two_ne_zero
  have hc₄ := hc 4 four_ne_zero
  obtain ⟨-, -, hJ₂, hJ₄⟩ := abs_le_mul_rpow_of_abs_le_factorial_div hc₂ hc₄ hes0
    (lt_of_lt_of_le one_pos hCb) hrdef hε.le he (Nat.cast_pos.2 (NeZero.pos L)) heL
  exact referenceWickBound_le_transferCU_of_referenceRoot_le_of_abs_le p hL hn hw hw0 hw3 hρ μ he
    he3 hη hR hW3 hs hs1 hε hε200 (by positivity) v β hes0 hes1 hCb hrdef hκdef hE hh hesh hmat
    hΘ₄ hΘ₂ hc₂ hJ₂ hJ₄ hcb hv0 hv

/-- **The level data of the flow charges** (QED3.tex 31a47c5 eq:rgfl-physical-scales l.13340,
`e_{j+1} = L^{1/2} e_j`, and the antiperiodic seam `α_χ = π/e_j`, l.948–949), a THEOREM: at the
charges `q_j = e^{-v̂_{K-j}}` and the seam `α_χ(j) = π/q_j`, for `k ≤ K` and `q_k ≤ ē`: every
`q_j`, `j < k`, lies in `(0, ē]`; `q_{j+1} = L^{1/2} q_j` and `α_χ(j+1) = L^{-1/2} α_χ(j)`; the
character `e^{i q_j α_χ(j)}` is `-1`, so its square is `1`. -/
theorem levelData_of_eq_exp_neg_depthLogCharge {L : ℕ} [NeZero L] {vK : ℝ} {K k : ℕ}
    {q : ℕ → ℝ} {αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ} {ē : ℝ}
    (hq : ∀ i, q i = Real.exp (-depthLogCharge L vK (K - i)))
    (hαχ : ∀ i, αχ i = fun _ ↦ Real.pi / q i) (hkK : k ≤ K) (hē : q k ≤ ē) :
    (∀ j, j < k → 0 < q j ∧ q j ≤ ē) ∧
      (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) ∧
      (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) ∧
      (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) ∧
      (∀ I, Complex.exp (Complex.I * q 0 * αχ 0 I) = -1) := by
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hqpos : ∀ i, 0 < q i := fun i ↦ by
    rw [hq i]
    exact Real.exp_pos _
  have hchar : ∀ j I, Complex.exp (Complex.I * q j * αχ j I) = -1 := by
    intro j I
    rw [hαχ j]
    have hne : ((q j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hqpos j).ne'
    have hpi : ((q j : ℝ) : ℂ) * ((Real.pi : ℂ) / (q j : ℂ)) = Real.pi := by field_simp
    change Complex.exp (Complex.I * (q j : ℂ) * ((Real.pi / q j : ℝ) : ℂ)) = -1
    rw [Complex.ofReal_div, mul_assoc, hpi, mul_comm]
    exact Complex.exp_pi_mul_I
  have hsucc : ∀ j, j < k → K - j = K - (j + 1) + 1 := fun j hj ↦ by omega
  refine ⟨fun j hj ↦ ⟨hqpos j, ?_⟩, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j _ I ↦ ?_, hchar 0⟩
  · refine le_trans ?_ hē
    rw [hq j, hq k]
    exact exp_neg_depthLogCharge_le hL1 (Nat.sub_le_sub_left hj.le K)
  · rw [hq (j + 1), hq j, hsucc j hj,
      ← exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) (NeZero.pos L) (K - (j + 1)),
      Real.sqrt_eq_rpow, mul_comm]
  · funext I
    simp only [hαχ, Pi.smul_apply, smul_eq_mul]
    rw [hq (j + 1), hq j, hsucc j hj]
    exact pi_div_exp_neg_depthLogCharge_eq_rpow_mul (NeZero.pos L) vK (K - (j + 1))
  · rw [hchar j I]
    norm_num

/-- **The stop charge between `e/L` and `e √h`** (QED3.tex 31a47c5 l.19840 `e_* ≥ e/L` from
`a_* ≥ h/L²`, `h ≥ 1`), real arithmetic: for `e > 0`, `h ≥ 1`, `L ≥ 1`, `e_* = e √a_*` and
`a_* ∈ {h/L, h/L²}`: `e/L ≤ e_*`, `e_* ≤ e √h` and `a_* ≤ h`. -/
theorem div_le_and_le_mul_sqrt_of_eq_mul_sqrt {L : ℕ} [NeZero L] {e h es a : ℝ} (he : 0 < e)
    (hh : 1 ≤ h) (hes : es = e * √a) (ha : a = h / L ∨ a = h / L ^ 2) :
    e / L ≤ es ∧ es ≤ e * √h ∧ a ≤ h := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL1
  have hh0 : 0 ≤ h := le_trans zero_le_one hh
  have h0L : 0 ≤ 1 / (L : ℝ) := by positivity
  have h1L : 1 / (L : ℝ) ≤ 1 := by
    rw [div_le_one hL0]
    exact hL1
  have hsq : (1 / (L : ℝ)) ^ 2 ≤ 1 / (L : ℝ) := by
    rw [sq]
    exact mul_le_of_le_one_left h0L h1L
  have haL : (1 / (L : ℝ)) ^ 2 ≤ a ∧ a ≤ h := by
    rcases ha with ha | ha
    · rw [ha]
      refine ⟨hsq.trans ?_, div_le_self hh0 hL1⟩
      exact div_le_div_of_nonneg_right hh hL0.le
    · rw [ha]
      refine ⟨?_, div_le_self hh0 (one_le_pow₀ hL1)⟩
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_right hh (by positivity)
  have hsqrt : 1 / (L : ℝ) ≤ √a := by
    rw [← Real.sqrt_sq h0L]
    exact Real.sqrt_le_sqrt haL.1
  refine ⟨?_, ?_, haL.2⟩
  · rw [hes, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hsqrt he.le
  · rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt haL.2) he.le

/-- **The conditions on the cube side `L^m` hold eventually in `m`** (QED3.tex 31a47c5
eq:constants-M), a THEOREM: for odd `L ≥ 5` and reals `c`, `M₀`, eventually in `m`: `L ∣ L^m`,
`L^m / L` is odd, `4L < L^m`, `c ≤ L^m` and `M₀ ≤ L^m`. -/
theorem eventually_dvd_pow_and_odd_div_and_lt_pow_and_le {L : ℕ} [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (c M₀ : ℝ) :
    ∀ᶠ m in Filter.atTop, L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      c ≤ ((L ^ m : ℕ) : ℝ) ∧ M₀ ≤ ((L ^ m : ℕ) : ℝ) := by
  have hL1 : 1 < L := by omega
  have hT : Filter.Tendsto (fun n : ℕ ↦ ((L ^ n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    simp only [Nat.cast_pow]
    exact tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hL1)
  filter_upwards [Filter.eventually_ge_atTop 3, hT.eventually_ge_atTop c,
    hT.eventually_ge_atTop M₀] with m hm3 hc hM
  have hm0 : m ≠ 0 := by omega
  refine ⟨dvd_pow_self L hm0, ?_, ?_, hc, hM⟩
  · have h := Nat.pow_div (show 1 ≤ m by omega) (NeZero.pos L)
    rw [pow_one] at h
    rw [h]
    exact hL.pow
  · have h25 : 25 * L ≤ L ^ 3 := by
      calc 25 * L = 5 * 5 * L := by norm_num
        _ ≤ L * L * L := Nat.mul_le_mul (Nat.mul_le_mul hL5 hL5) le_rfl
        _ = L ^ 3 := by ring
    have h3m : L ^ 3 ≤ L ^ m := Nat.pow_le_pow_right (NeZero.pos L) hm3
    omega

/-- The smallness condition `2 g (1328 S²) x ≤ 1/2` passes from `S` to every `1 ≤ S' ≤ S`
(`g, x ≥ 0`). -/
theorem two_mul_mul_sq_mul_le_of_le {g x S S' : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x) (hS' : 1 ≤ S')
    (hS : S' ≤ S) (h : 2 * g * (1328 * S ^ 2) * x ≤ 1 / 2) :
    2 * g * (1328 * S' ^ 2) * x ≤ 1 / 2 := by
  have h1 : 1328 * S' ^ 2 ≤ 1328 * S ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hS 2) (by norm_num)
  have h2 : 2 * g * (1328 * S' ^ 2) ≤ 2 * g * (1328 * S ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  exact (mul_le_mul_of_nonneg_right h2 hx).trans h

/-- The condition `A + B + 16 g (1328 S²) p x ≤ 1/4` passes from `S` to every `1 ≤ S' ≤ S`
(`g, p, x ≥ 0`). -/
theorem add_add_mul_sq_mul_mul_le_of_le {A Bw g pβ x S S' : ℝ} (hg : 0 ≤ g) (hp : 0 ≤ pβ)
    (hx : 0 ≤ x) (hS' : 1 ≤ S') (hS : S' ≤ S)
    (h : A + Bw + 16 * g * (1328 * S ^ 2) * pβ * x ≤ 1 / 4) :
    A + Bw + 16 * g * (1328 * S' ^ 2) * pβ * x ≤ 1 / 4 := by
  have h1 : 1328 * S' ^ 2 ≤ 1328 * S ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hS 2) (by norm_num)
  have h2 : 16 * g * (1328 * S' ^ 2) ≤ 16 * g * (1328 * S ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : 16 * g * (1328 * S' ^ 2) * pβ * x ≤ 16 * g * (1328 * S ^ 2) * pβ * x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hp) hx
  linarith

end AbelianGauge
