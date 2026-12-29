/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairUpper
public import Mathlib.Order.LiminfLimsup

/-!
# Physical upper bounds from the tuned terminal rate

The consequences in QED3_supplement.tex Theorem 5.16 (b), l.4471–4472. The terminal
charge is at most the reference charge `e sqrt(h)`. The resulting total-mass bound
holds at every cutoff, and gives the stated limsup and a positive physical constant.
The terminal-rate premise is discharged by `ChamberTunedPairSource`.
-/

@[expose] public section

noncomputable section

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Filter Topology

namespace AbelianGauge

/-- The all-cutoff terminal rate implies the printed limsup and a physical upper constant.
No lower bound on the total mass is assumed. The real limsup uses Mathlib's conditional
infimum convention if the eventual upper bounds are unbounded below. -/
theorem chamberTunedPair_physicalFromAbove_of_terminalRate
    {ρ α κd ε mbar e : ℝ} (L m : ℕ) [NeZero L] (hL : 1 < L)
    {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    [∀ a b : ℕ, LinearOrder (Extraction.ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ,
      LinearOrder (Extraction.FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (Extraction.ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (p0 : ℝ) (hε : ε ≤ 1 / 200) (hmbar : 0 < mbar) (he : 0 < e)
    (hupper : let vK := -Real.log (e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ))
      ∀ N : ℕ, (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1 ≤
        1 / 10 ^ 4 * Real.exp (-depthLogCharge L vK
          (stopDepth L m 2 (m + depthSizeExp L 2 vK 0) vK)) ^ (3 / 4 - 10 * ε) *
          mbar * (L : ℝ) ^ (-(N : ℤ))) :
    let C := mbar * (1 + 1 / 10 ^ 4 *
      (e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ)) ^ (3 / 4 - 10 * ε))
    (∀ N : ℕ, mbar * (L : ℝ) ^ (-(N : ℤ)) +
      (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1 ≤
        C * (L : ℝ) ^ (-(N : ℤ))) ∧
    Filter.limsup (fun N : ℕ ↦
      (mbar * (L : ℝ) ^ (-(N : ℤ)) +
        (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1) /
          (L : ℝ) ^ (-(N : ℤ))) atTop ≤ C ∧
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ N : ℕ in atTop,
      mbar * (L : ℝ) ^ (-(N : ℤ)) +
        (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1 ≤
          C' * (L : ℝ) ^ (-(N : ℤ)) := by
  let eK := e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ)
  let vK := -Real.log eK
  let C := mbar * (1 + 1 / 10 ^ 4 * eK ^ (3 / 4 - 10 * ε))
  have heK : 0 < eK := mul_pos he
    (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) _)))
  have hstar : Real.exp (-depthLogCharge L vK
      (stopDepth L m 2 (m + depthSizeExp L 2 vK 0) vK)) ≤ eK := by
    calc _ ≤ Real.exp (-vK) :=
        Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge hL.le _))
      _ = eK := by dsimp [vK]; rw [neg_neg, Real.exp_log heK]
  have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hstar
    (by linarith : 0 ≤ (3 / 4 : ℝ) - 10 * ε)
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound (N : ℕ) : mbar * (L : ℝ) ^ (-(N : ℤ)) +
      (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1 ≤
        C * (L : ℝ) ^ (-(N : ℤ)) := by
    have h := (hupper N).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        hmbar.le) (by positivity))
    dsimp only [C]
    linarith only [h]
  have hquot (N : ℕ) :
      (mbar * (L : ℝ) ^ (-(N : ℤ)) +
        (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1) /
          (L : ℝ) ^ (-(N : ℤ)) ≤ C :=
    (div_le_iff₀ (zpow_pos (by exact_mod_cast NeZero.pos L) _)).2 (hbound N)
  refine ⟨hbound, ?_, C, hC, Eventually.of_forall hbound⟩
  rw [Filter.limsup_eq]
  by_cases hb : BddBelow {a : ℝ | ∀ᶠ N : ℕ in atTop,
      (mbar * (L : ℝ) ^ (-(N : ℤ)) +
        (chamberTunedPair ρ L m 2 ε α κd bE mbar p0 N e).1) /
          (L : ℝ) ^ (-(N : ℤ)) ≤ a}
  · exact csInf_le hb (Eventually.of_forall hquot)
  · rw [csInf_of_not_bddBelow hb]
    simpa only [Real.sInf_empty] using hC.le

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.chamberTunedPair_physicalFromAbove_of_terminalRate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberTunedPair_physicalFromAbove_of_terminalRate
