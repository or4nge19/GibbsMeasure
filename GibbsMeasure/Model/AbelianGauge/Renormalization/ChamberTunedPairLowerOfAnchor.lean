/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairLowerNative
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairJunctionReference

/-!
# The lower bound of the native pair from the anchor, the junction estimate proved

QED3_supplement.tex 4c4750b, Proposition 6.3 and the chain of classes of the proof of
Theorem 6.1 (l.5379–5420: Step 1 l.5384–5390, the chain of classes Step 2 l.5391–5400), at the
native pair `chamberTunedPair` and the constants of the
common pair theorem (`ε = 1/200`, `α = 399/400`, `κ_d = 7κ₀ + 7`, `p₀ = 9`, `r = 2`):
`eventually_exists_chamberTunedPair_half_le_of_anchor_junction` with its premise `hjunction`
discharged by `eventually_exists_chargeCeiling_chamberTunedPair_junction`. A REDUCTION, not the
source statement: the anchor estimate (A) (Proposition 6.2 (a), l.4911–4912) at the class tops
stays a premise. Nothing here is a claim about a mass gap.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.2 (a) l.4911–4912 (the anchor estimate (A)) and
  its threshold `N_A` l.5371–5376; Proposition 6.3 l.4927–4965; the proof of Theorem 6.1
  l.5379–5420 (Step 1 l.5384–5390, the chain of classes Step 2 l.5391–5400).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- REDUCTION, premise first: `hanchor`, the anchor estimate (A) at the class tops,
`φ(L^{-i}) ≥ -C_W e²` for `N ≥ N_A(e, i)` (QED3_supplement.tex 4c4750b, Proposition 6.2 (a)
l.4911–4912; the threshold `N_A` l.5371–5376), at the
constants `ε = 1/200`, `α = 399/400`, `κ_d = 7κ₀ + 7`, `p₀ = 9`, `r = 2`. NOT the source
statement. The junction estimate (J) is NOT a premise: it is
`eventually_exists_chargeCeiling_chamberTunedPair_junction`.

**The lower bound of the tuned mass from the anchor** (QED3_supplement.tex 4c4750b, the proof of
Theorem 6.1 l.5379–5420: Step 1 l.5384–5390, the chain of classes Step 2 l.5391–5400):
eventually in the block exponent there are `C > 0` and a threshold
`N₁(e)` such that for `0 < m̄ ≤ 1`, `0 < e ≤ √(m̄/(4C))` and `N ≥ N₁(e)`,
`m̄ L^{-N} + m_{0,N}(e) ≥ m̄ L^{-N}/2`. Proof:
`eventually_exists_chamberTunedPair_half_le_of_anchor_junction` at those constants. -/
theorem eventually_exists_chamberTunedPair_half_le_of_anchor
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (hanchor : ∀ᶠ m in atTop, ∃ (ē CW : ℝ) (NA : ℝ → ℕ → ℕ), 0 < ē ∧ 0 ≤ CW ∧
      ∀ e : ℝ, 0 < e → ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → ∀ N : ℕ, NA e i ≤ N →
        -(CW * e ^ 2) ≤ ((L : ℝ) ^ i)⁻¹ +
          (L : ℝ) ^ N * (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE
            ((L : ℝ) ^ i)⁻¹ ((9 : ℕ) : ℝ) N e).1) :
    ∀ᶠ m in atTop, ∃ (C : ℝ) (N₁ : ℝ → ℕ), 0 < C ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e → e ≤ √(mbar / (4 * C)) →
      ∀ N, N₁ e ≤ N →
        mbar * (L : ℝ) ^ (-(N : ℤ)) / 2 ≤
          mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1 := by
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hα0 : (0 : ℝ) ≤ 399 / 400 := by norm_num
  have hα1 : (399 / 400 : ℝ) < 1 := by norm_num
  have hp0 : (1 : ℝ) ≤ ((9 : ℕ) : ℝ) := by norm_num
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL8r : (8 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL8
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  exact eventually_exists_chamberTunedPair_half_le_of_anchor_junction hρ hρ1 L hL hLfl hα0 hα1 bE
    hbE (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα ((9 : ℕ) : ℝ) hp0 hanchor
    (eventually_exists_chargeCeiling_chamberTunedPair_junction hρ hρ1 L hL hLfl bE hbE)

end AbelianGauge
