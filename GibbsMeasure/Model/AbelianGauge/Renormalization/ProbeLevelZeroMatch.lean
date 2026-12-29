/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellGain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity

/-!
# The probe flow at the charges and the character of the flow

The stop forms of the probe gain take the level charges `e_j` with `e_j L^{(k-j)/2} = e_*`, the
stop charge `e_* = e √a_*`, `a_* = η L^k`, and at level zero `e_0 = q = e √η` (QED3.tex 31a47c5
eq:interacting-physical-scales l.17095–17101: `η = L^{-N}`, `K = N + log_L h`, `a_j = L^{j-N}`,
`e_j = e √a_j`; "At `j = 0` the charge is `q = e √η`", l.17106). The flow of the tuned pair
carries the charges `e_j = exp(-v̂_{K-j})`, `v̂_s = v_K + (s/2) log L`, `exp(-v_K) = e √h`
(eq:rgfl-physical-scales l.13340), and the antiperiodic character `α_j = π / e_j` (l.948–949,
l.12927–12929), whose phase is `e^{i e_j α_j} = -1` and which scales as `α_{j+1} = L^{-1/2} α_j`.

* `exp_neg_depthLogCharge_mul_rpow_eq`: `e_j L^{(k-j)/2} = e_k` for the flow charges.
* `exp_neg_depthLogCharge_stopForm`: with `h = η L^K` the flow charges satisfy every charge
  hypothesis of the stop forms: `e_k = e √(η L^k)`, `e_0 = e √η`, `e_k ≤ e √h`.
* `ofReal_exp_neg_depthLogCharge_mul_levelFamily_zero_eq`: the level-zero member of the probe
  flow times the flow charge `e_0 = exp(-v̂_K)` is `t √η S`.
* `cexp_I_mul_mul_pi_div`, `pi_div_exp_neg_depthLogCharge_eq_rpow_mul`: the antiperiodic
  character of the flow, `e^{i q (π/q)} = -1`, and `π/e_{j+1} = L^{-1/2} π/e_j`.
* `linkPhaseC_levelFamily_zero_add_chamberSeamField`: the phases of the level-zero argument
  `A_0 + A_χ` (the probe connection plus the seam) are `e^{i t √η S}` times the seam phases.
-/

@[expose] public section

noncomputable section

open Finset CubicalCochain

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian Extraction AffineSignedPerm

section LevelZeroMatch

/-- **The flow charges in the stop relation** (QED3.tex 31a47c5 l.17939–17940 `e_j L^{(k-j)/2}
= e_*` at the charges `e_j = exp(-v̂_{K-j})` of eq:rgfl-physical-scales l.13340, l.13421), a
THEOREM: for `0 < L` and `j ≤ k ≤ K`, `exp(-v̂_{K-j}) L^{(k-j)/2} = exp(-v̂_{K-k})`. -/
theorem exp_neg_depthLogCharge_mul_rpow_eq {L : ℕ} (hL : 0 < L) (vK : ℝ) {K j k : ℕ}
    (hjk : j ≤ k) (hkK : k ≤ K) :
    Real.exp (-depthLogCharge L vK (K - j)) * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) =
      Real.exp (-depthLogCharge L vK (K - k)) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  rw [Real.rpow_def_of_pos hL', ← Real.exp_add]
  congr 1
  have e : ((K - j : ℕ) : ℝ) = ((K - k : ℕ) : ℝ) + ((k - j : ℕ) : ℝ) := by
    rw [← Nat.cast_add, Nat.sub_add_sub_cancel hkK hjk]
  rw [depthLogCharge, depthLogCharge, e]
  ring

/-- **The flow charges satisfy the charge hypotheses of the stop forms** (QED3.tex 31a47c5
eq:interacting-physical-scales l.17095–17101 and l.17106 with eq:rgfl-physical-scales l.13340),
a THEOREM. With `h = η L^K` (the print: `η = L^{-N}`, `K = N + log_L h`) and `exp(-v_K) = e √h`,
for `k ≤ K`, at the flow charges `e_j = exp(-v̂_{K-j})`: `e_j L^{(k-j)/2} = e_k` for `j < k`;
`e_0 L^{k/2} = e_k`; `e_k = e √(η L^k)` (the stop charge `e_* = e √a_*`, `a_* = η L^k`);
`e_0 = e √η` (`= q`); `e_k ≤ e √h`. -/
theorem exp_neg_depthLogCharge_stopForm {L : ℕ} (hL : 0 < L) {e η vK : ℝ} {K k : ℕ}
    (hkK : k ≤ K) (he : 0 < e) (hη : 0 < η) (hvK : Real.exp (-vK) = e * √(η * (L : ℝ) ^ K)) :
    (∀ j < k, Real.exp (-depthLogCharge L vK (K - j)) * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) =
        Real.exp (-depthLogCharge L vK (K - k))) ∧
      Real.exp (-depthLogCharge L vK K) * (L : ℝ) ^ ((k : ℝ) / 2) =
        Real.exp (-depthLogCharge L vK (K - k)) ∧
      Real.exp (-depthLogCharge L vK (K - k)) = e * √(η * ((L ^ k : ℕ) : ℝ)) ∧
      Real.exp (-depthLogCharge L vK K) = e * √η ∧
      Real.exp (-depthLogCharge L vK (K - k)) ≤ e * √(η * (L : ℝ) ^ K) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hstop : ∀ k' ≤ K, Real.exp (-depthLogCharge L vK (K - k')) =
      e * √(η * ((L ^ k' : ℕ) : ℝ)) := by
    intro k' hk'
    have h1 := exp_neg_depthLogCharge_sq_mul_pow (vK := vK) hL k' (K - k')
    rw [Nat.add_sub_of_le hk', hvK] at h1
    have hpos : 0 ≤ e * √(η * ((L ^ k' : ℕ) : ℝ)) := mul_nonneg he.le (Real.sqrt_nonneg _)
    refine (pow_left_inj₀ (Real.exp_pos _).le hpos two_ne_zero).1 ?_
    have hLK : (0 : ℝ) < (L : ℝ) ^ K := pow_pos hL' K
    refine mul_right_cancel₀ hLK.ne' ?_
    rw [h1, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hη hLK).le,
      Real.sq_sqrt (mul_pos hη (Nat.cast_pos.2 (pow_pos hL k'))).le]
    push_cast
    ring
  have h0 := hstop 0 (Nat.zero_le K)
  simp only [Nat.sub_zero, pow_zero, Nat.cast_one, mul_one] at h0
  have hle : Real.exp (-depthLogCharge L vK (K - k)) ≤ Real.exp (-depthLogCharge L vK 0) :=
    exp_neg_depthLogCharge_le (Nat.one_le_iff_ne_zero.2 hL.ne') (Nat.zero_le _)
  rw [depthLogCharge_zero, hvK] at hle
  have hj0 := exp_neg_depthLogCharge_mul_rpow_eq hL vK (Nat.zero_le k) hkK
  simp only [Nat.sub_zero] at hj0
  exact ⟨fun j hj ↦ exp_neg_depthLogCharge_mul_rpow_eq hL vK hj.le hkK, hj0, hstop k hkK, h0, hle⟩

/-- **The level-zero member of the probe flow at the flow charge** (QED3.tex 31a47c5 l.18003–18007
with `q = e √η`, l.17106, at the charge `e_0 = exp(-v̂_K)` of the flow), a THEOREM: the
composition of `ofReal_mul_levelFamily_zero_eq` with `exp_neg_depthLogCharge_stopForm`. WEAKER
than the print, said first: as `ofReal_mul_levelFamily_zero_eq` (one cell, one mark, any real `S`).
For `k ≤ K`, `exp(-v_K) = e √(η L^K)` and the family `A` of the flow with `A_k = t ĉ`,
`ĉ(l) = e⁻¹ L^{-k/2} S(l)`: `exp(-v̂_K) A_0(l) = t √η S(l)`. -/
theorem ofReal_exp_neg_depthLogCharge_mul_levelFamily_zero_eq (L m T K : ℕ) [NeZero L] (k : ℕ)
    (hkK : k ≤ K)
    (A : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
      (Fin 3) → ℂ)
    (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)))
    (hA : ∀ j (hj : j < k), A j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
        A (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
          (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
        0)).1)
    (t : ℂ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ)
    (hAk : A k = fun l ↦ t * (ĉ l : ℂ))
    (S : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) 1 →
      ℝ)
    {η e vK : ℝ} (hη : 0 < η) (he : 0 < e)
    (hĉ : ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ * S (LatticeLink.equivCubicalCell l))
    (hvK : Real.exp (-vK) = e * √(η * (L : ℝ) ^ K))
    (h : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
    (l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) (Fin 3)) :
    (Real.exp (-depthLogCharge L vK K) : ℂ) * A 0 l =
      t * ((√η * S (LatticeLink.equivCubicalCell
        (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l)) : ℝ) : ℂ) := by
  obtain ⟨-, h0k, hk, -, -⟩ := exp_neg_depthLogCharge_stopForm (NeZero.pos L) hkK he hη hvK
  exact ofReal_mul_levelFamily_zero_eq L m T K k A hlev hA t ĉ hAk S hη he hĉ rfl hk h0k h l

/-- **The antiperiodic character has phase `-1`** (QED3.tex 31a47c5 l.948–949: the antiperiodic
character `e α_χ = π`), a THEOREM: for `q ≠ 0`, `e^{i q (π/q)} = -1`; in particular its square is
`1`, the character hypothesis of the stop forms at `α_χ = π / e_j`. -/
theorem cexp_I_mul_mul_pi_div {q : ℝ} (hq : q ≠ 0) :
    Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) = -1 ∧
      Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) ^ 2 = 1 := by
  have h1 : Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) = -1 := by
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
    rw [show Complex.I * q * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast
      field_simp]
    exact Complex.exp_pi_mul_I
  exact ⟨h1, by rw [h1]; norm_num⟩

/-- **The antiperiodic character of the flow scales by `L^{-1/2}`** (QED3.tex 31a47c5 l.13421
`e_{j+1} = √L e_j`, the antiperiodic character `χ(nk) = (-1)^{k₁+k₂+k₃}` of l.948–949 as the
angle `α_j = π/e_j`), a THEOREM:
`π / exp(-v̂_s) = L^{-1/2} (π / exp(-v̂_{s+1}))`, i.e. `α_{j+1} = L^{-1/2} α_j` at depth
`s = K - (j + 1)`. -/
theorem pi_div_exp_neg_depthLogCharge_eq_rpow_mul {L : ℕ} (hL : 0 < L) (vK : ℝ) (s : ℕ) :
    Real.pi / Real.exp (-depthLogCharge L vK s) =
      (L : ℝ) ^ (-(1 / 2) : ℝ) * (Real.pi / Real.exp (-depthLogCharge L vK (s + 1))) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  rw [← exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) hL s, Real.rpow_neg hL'.le,
    Real.sqrt_eq_rpow]
  have h1 : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL' _
  have h2 := Real.exp_pos (-depthLogCharge L vK (s + 1))
  field_simp

/-- **The phases of a connection plus the seam** (the character of QED3.tex 31a47c5 l.6428–6431
added to a connection): `e^{i q (B + A_χ)} = e^{i q B} e^{i q A_χ}` link by link. -/
theorem linkPhaseC_add_chamberSeamField {T : ℕ} (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (b : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1) :
    linkPhaseC q (B + chamberSeamField T αχ) b =
      linkPhaseC q B b * linkPhaseC q (chamberSeamField T αχ) b := by
  simp only [linkPhaseC, Pi.add_apply, mul_add, Complex.exp_add]

/-- **The level-zero argument of the probe flow is the probe connection plus the seam**
(QED3.tex 31a47c5 l.18003–18007: "its connection argument is `q a(t) = √η ∑_c t_c â_c`. For a
single cell this is precisely the phase connection `B_t`"; the boundary character of
l.6428–6431, antiperiodic, l.948–949), a THEOREM. WEAKER than the print, said first: one cell, one
mark, any real `S`; the character is any `α`. At the flow charge `e_0 = exp(-v̂_K)`, the phases of
the level-zero argument `A_0 + A_χ` (`A_χ = chamberSeamField _ α`, the form of the level-zero
connections of the step) are `e^{i t √η S}` times the seam phases `e^{i e_0 A_χ}`; at
`α = π / e_0` the seam phase on a seam link is `-1` (`cexp_I_mul_mul_pi_div`). -/
theorem linkPhaseC_levelFamily_zero_add_chamberSeamField (L m T K : ℕ) [NeZero L] (k : ℕ)
    (hkK : k ≤ K)
    (A : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
      (Fin 3) → ℂ)
    (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)))
    (hA : ∀ j (hj : j < k), A j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
        A (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
          (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
        0)).1)
    (t : ℂ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ)
    (hAk : A k = fun l ↦ t * (ĉ l : ℂ))
    (S : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) 1 →
      ℝ)
    {η e vK : ℝ} (hη : 0 < η) (he : 0 < e)
    (hĉ : ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ * S (LatticeLink.equivCubicalCell l))
    (hvK : Real.exp (-vK) = e * √(η * (L : ℝ) ^ K))
    (h : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
    (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (b : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) (Fin 3) 1) :
    linkPhaseC (Real.exp (-depthLogCharge L vK K))
        (A 0 + chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) α) b =
      Complex.exp (Complex.I * (t * ((√η * S (LatticeLink.equivCubicalCell
          (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3))
            (LatticeLink.equivCubicalCell.symm b))) : ℝ) : ℂ))) *
        linkPhaseC (Real.exp (-depthLogCharge L vK K))
          (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) α) b := by
  rw [linkPhaseC_add_chamberSeamField]
  congr 1
  simp only [linkPhaseC]
  rw [mul_assoc, ofReal_exp_neg_depthLogCharge_mul_levelFamily_zero_eq L m T K k hkK A hlev hA t ĉ
    hAk S hη he hĉ hvK h]

end LevelZeroMatch

end AbelianGauge
