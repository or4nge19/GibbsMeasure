/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceTerminalInputPrinted

/-!
# The terminal input of the volume transfer from the reference roots at every order

QED3.tex 31a47c5 eq:interacting-final-terminal-error (l.19346–19354, proof l.19409–19420) read off
eq:interacting-Theta-bound (thm:interacting-reference-error, l.19335–19345) in the form in which the
reference-root frames state it: for every order `1 ≤ d ≤ 4` and every real `c_0` equal to the
`d`-th jet `(e^ℓ)^{(d)}(0)` of a free logarithm `ℓ`, `Θ_d(c_0) ≤ d!/r^d (2e κ^s + ν) ≤
8 d!/r^d κ^s`. With the reference coefficients `c_m = N_0^{(m)}(0)` written as those jets (l.17911)
and the Cauchy bound of eq:interacting-free-jet (l.18413–18421), at `κ = κ̄_1 = 6 e_*^{1/4-9ε}`,
`s = 1/2` and `r = e_*^{3ε}/(4C_b)`, this gives the two displays of eq:transfer-terminal-input
(l.19808–19816), `Θ_4 ≤ C_ref e^𝔢` and `(1 + |c_2|) Θ_2 ≤ C_ref e^𝔢`, `𝔢 = (1/4 - 9ε)/2 - 12ε`, at
`C_ref = 3·10⁵ C_b⁴ h^{1/8}`: the shape of the premise on the reference roots of the leaf reduction.

* `AbelianGauge.referenceRoot_le_mul_rpow_of_forall_le_of_eq_iteratedDeriv_cexp`
* `AbelianGauge.exists_terminalInputJet_conditions`: the numerical premises at every charge.

## References

* QED3.tex 31a47c5: l.17911, l.19335–19354, l.19409–19420, l.18413–18421, l.19808–19816.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **eq:transfer-terminal-input from eq:interacting-Theta-bound at every order** (QED3.tex 31a47c5
eq:interacting-final-terminal-error l.19346–19354, proof l.19409–19420; the coefficients as jets
l.17911; eq:interacting-free-jet l.18413–18421; s = 1/2), real arithmetic on the reference roots.
PREMISES, named first: `hΘ`, the reference-root bound for every order `1 ≤ d ≤ 4` at every real
`c_0` equal to the `d`-th jet of `e^ℓ` at `0`, in the form of the conclusion of the reference-root
frames (`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement`); `hid`, the free
coefficients `c_d` of a reference torus are these jets (the form of
`exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog`); `hjet`, the
Cauchy bound `|(e^ℓ)^{(d)}(0)| ≤ d!·(1/2)/(4r)^d` (the form of
`exists_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_of_seam_flowStop`); the closed conditions
`κ = 6 e_*^{1/4-9ε}`, `s = 1/2`, `r = e_*^{3ε}/(4C_b)`, `0 < e_* ≤ 1`, `C_b ≥ 1`, `ε ≥ 0`,
`𝔢 ≥ 0`, `h ≥ 1`, `e > 0`, `e_* ≤ e √h` (met together at every charge:
`exists_terminalInputJet_conditions`). CONCLUSION: at `c_4` and `c_2`,
`Θ_4 ≤ 3·10⁵ C_b⁴ h^{1/8} e^𝔢` and `(1 + |c_2|) Θ_2 ≤ 3·10⁵ C_b⁴ h^{1/8} e^𝔢` (the print's `3·10⁴`
for the second is below it). The reference-root data (torus, period, weights, mass, charge, mesh,
placement and probe) are free, so the statement serves the frame at the top tuned pair as it is.
Proof: `hΘ` at `d = 4, 2` and `c_0 = c_d` by `hid`; `hjet` at `d = 2` by `hid`;
`le_mul_rpow_and_one_add_abs_mul_le_mul_rpow_of_abs_le`. -/
theorem referenceRoot_le_mul_rpow_of_forall_le_of_eq_iteratedDeriv_cexp {n p L : ℕ} [NeZero n]
    (w : Fin 4 → ℝ) (ρ μ q η e : ℝ) (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    {nF pF : ℕ} [NeZero nF] (wF : Fin 4 → ℝ) (ρF mref ηF : ℝ) (vF : ProbeSpace)
    (βF : Fin 3 → Fin 3 → ProbeSpace → ℝ) {ℓ : ℂ → ℂ} {rt κ sκ ν es Cb ε h : ℝ}
    (hΘ : ∀ dd : ℕ, dd ≠ 0 → dd ≤ 4 → ∀ c₀ : ℝ,
      (c₀ : ℂ) = iteratedDeriv dd (fun s ↦ Complex.exp (ℓ s)) 0 →
      referenceRoot n p L w ρ μ q η e c₀ v β dd ≤
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ ^ sκ + ν) ∧
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ ^ sκ + ν) ≤
          8 * (dd.factorial : ℝ) / rt ^ dd * κ ^ sκ)
    (hid : ∀ d, (referenceFreeCoeff nF pF wF ρF mref ηF vF βF d : ℂ) =
      iteratedDeriv d (fun s ↦ Complex.exp (ℓ s)) 0)
    (hjet : ∀ dd : ℕ, dd ≠ 0 →
      ‖iteratedDeriv dd (fun s ↦ Complex.exp (ℓ s)) 0‖ ≤
        (dd.factorial : ℝ) * (1 / 2) / (4 * rt) ^ dd)
    (hes0 : 0 < es) (hes1 : es ≤ 1) (hCb : 1 ≤ Cb) (hrt : rt = es ^ (3 * ε) / (4 * Cb))
    (hκ : κ = 6 * es ^ (1 / 4 - 9 * ε)) (hs : sκ = 1 / 2) (hε : 0 ≤ ε)
    (hE : 0 ≤ 1 / 2 * (1 / 4 - 9 * ε) - 12 * ε) (hh : 1 ≤ h) (he : 0 < e) (hesh : es ≤ e * √h) :
    referenceRoot n p L w ρ μ q η e (referenceFreeCoeff nF pF wF ρF mref ηF vF βF 4) v β 4 ≤
        3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε) ∧
      (1 + |referenceFreeCoeff nF pF wF ρF mref ηF vF βF 2|) *
          referenceRoot n p L w ρ μ q η e (referenceFreeCoeff nF pF wF ρF mref ηF vF βF 2) v β 2 ≤
        3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε) := by
  subst hs
  have H4 := hΘ 4 (by norm_num) le_rfl _ (hid 4)
  have H2 := hΘ 2 two_ne_zero (by norm_num) _ (hid 2)
  have hc₂ : |referenceFreeCoeff nF pF wF ρF mref ηF vF βF 2| ≤
      (Nat.factorial 2 : ℝ) * (1 / 2) / (4 * rt) ^ 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hid 2]
    exact hjet 2 two_ne_zero
  obtain ⟨b4, b2⟩ := le_mul_rpow_and_one_add_abs_mul_le_mul_rpow_of_abs_le (H4.1.trans H4.2)
    (H2.1.trans H2.2) (referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _) hc₂ hes0 hes1 hCb hrt hκ
    (by norm_num) (by norm_num) hε hE hh he hesh
  have hh8 : 0 ≤ h ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have hEe : 0 ≤ e ^ (1 / 2 * (1 / 4 - 9 * ε) - 12 * ε) := Real.rpow_nonneg he.le _
  have hCb4 : 0 ≤ Cb ^ 4 := pow_nonneg (by linarith) _
  exact ⟨b4, b2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hCb4) hh8) hEe)⟩

/-- **Witness of the closed premises of
`referenceRoot_le_mul_rpow_of_forall_le_of_eq_iteratedDeriv_cexp` at every charge**: for every
`0 < e ≤ 1` and every `ε ≤ 1/200`, the choices `e_* = e`, `C_b = 1`, `h = 1`, `s = 1/2`,
`κ = 6 e^{1/4-9ε}`, `r = e^{3ε}/4` meet them together (non-constant in `e`). The premises `hΘ`,
`hid`, `hjet` are the conclusions of the reference-root frames and of the stop statements of the
free coefficients and of the free jet; they are not witnessed here. -/
theorem exists_terminalInputJet_conditions {e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε200 : ε ≤ 1 / 200) :
    ∃ rt κ sκ es Cb h : ℝ, 0 < es ∧ es ≤ 1 ∧ 1 ≤ Cb ∧ rt = es ^ (3 * ε) / (4 * Cb) ∧
      κ = 6 * es ^ (1 / 4 - 9 * ε) ∧ sκ = 1 / 2 ∧ 0 ≤ 1 / 2 * (1 / 4 - 9 * ε) - 12 * ε ∧
      1 ≤ h ∧ es ≤ e * √h := by
  refine ⟨e ^ (3 * ε) / (4 * 1), 6 * e ^ (1 / 4 - 9 * ε), 1 / 2, e, 1, 1, he, he1, le_rfl, rfl,
    rfl, rfl, by linarith, le_rfl, ?_⟩
  simp only [Real.sqrt_one, mul_one, le_refl]

end AbelianGauge

/-- info:
'AbelianGauge.referenceRoot_le_mul_rpow_of_forall_le_of_eq_iteratedDeriv_cexp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceRoot_le_mul_rpow_of_forall_le_of_eq_iteratedDeriv_cexp

/-- info: 'AbelianGauge.exists_terminalInputJet_conditions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_terminalInputJet_conditions
