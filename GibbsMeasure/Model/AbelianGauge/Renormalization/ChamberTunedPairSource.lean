/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SourceChargeCeiling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairPhysical

/-!
# The tuned upper bound at a permitted source construction

Choose the cube power with all six conditions of QED3.tex eq:constants-M. Choose its
running ceiling in the allowed interval, retaining the calibrated constants, the running
threshold and the exact half-supremum terminal ceiling of prop:ordered-constants.
At this one construction, before the physical mass, charge and cutoff, Theorem 5.16 (b)
of QED3_supplement.tex has its coefficient `10⁻⁴` for every cutoff, including the zero
convention. The theorem permits any prescribed lower bound on the cube exponent.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- The source construction can be chosen so that its defined terminal ceiling gives the
upper bound of Theorem 5.16 (b) at every cutoff. All six cube-scale conditions are conclusions.
The calibrated constants and running threshold are the source's formulas; only the permitted
running ceiling is chosen smaller. Every construction choice precedes `mbar`, `e` and `N`. -/
theorem exists_sourceConstruction_chamberTunedPair_fst_le_terminalRate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hLo : Odd L) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {κd ε : ℝ} (hκ1 : 7 * decay₀ + 7 ≤ κd)
    (hκ2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 200) (hα : 1 - ε < α)
    (a' γF CPph γP : ℝ) (hγF : 0 < γF) (hγP : 0 < γP)
    (CSigma gammaSigma : ℝ → ℝ) (hγS : ∀ M, 0 < gammaSigma M) (m_min : ℕ) :
    ∃ m : ℕ, m_min ≤ m ∧
      let M : ℝ := (L : ℝ) ^ m
      let γw := topRate γF γP
      let κ' := κd + orderedKappaZero + 3 + orderedKappaZero
      let CF := fermionCalibConst L a' κ' M
      let Cw := topConst CF (photonCalibConst CPph M) γw M
      let cγ := kernelSumConst L γw
      let CT := AffineSignedPerm.reconstructionRowConstant L (1 - (L : ℝ)⁻¹)
      let CB := photonLocalConst CPph γP L M
      let CV := smallConnectionConst 1
      let Cd := determinantCalibConst CF CPph γw M
      let C0 := terminalCalibConst CPph γP CF γF
      let V₀ := runningChargeThreshold ε L M Cw cγ (sliceSumConst L) CT CB CV a' κd Cd
      (L : ℝ) ^ 2 ≤ M ∧ 4 * (L : ℝ) < M ∧ 16 ≤ γw * M ∧
      1 + Real.exp (orderedKappaHat L κd) ≤ M ^ (1 / 54 : ℝ) ∧
      AffineSignedPerm.fermionThreshold L CV a' κ' ≤ M ∧
      804 * (1 / 54 : ℝ) * Real.log M ≤ γP * M ∧
      ∃ eBar0 : ℝ, 0 < eBar0 ∧ eBar0 < Real.exp (-V₀) ∧
        let eBar1 := terminalChargeCeiling eBar0 ε L M C0 orderedKZero
          (CSigma M) (gammaSigma M)
        0 < eBar1 ∧
        eBar1 ∈ terminalCeilingSet eBar0 ε L M C0 orderedKZero (CSigma M) (gammaSigma M) ∧
        ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
        e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ eBar1 →
        let vK := -Real.log (e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ))
        let C := mbar * (1 + 1 / 10 ^ 4 *
          (e * Real.sqrt (L ^ (Int.log L mbar⁻¹).toNat : ℕ)) ^ (3 / 4 - 10 * ε))
        (∀ N : ℕ, (chamberTunedPair ρ L m 2 ε α κd bE mbar 9 N e).1 ≤
          1 / 10 ^ 4 * Real.exp (-depthLogCharge L vK
            (stopDepth L m 2 (m + depthSizeExp L 2 vK 0) vK)) ^ (3 / 4 - 10 * ε) *
            mbar * (L : ℝ) ^ (-(N : ℤ))) ∧
        (∀ N : ℕ, mbar * (L : ℝ) ^ (-(N : ℤ)) +
          (chamberTunedPair ρ L m 2 ε α κd bE mbar 9 N e).1 ≤
            C * (L : ℝ) ^ (-(N : ℤ))) ∧
        Filter.limsup (fun N : ℕ ↦
          (mbar * (L : ℝ) ^ (-(N : ℤ)) +
            (chamberTunedPair ρ L m 2 ε α κd bE mbar 9 N e).1) /
              (L : ℝ) ^ (-(N : ℤ))) atTop ≤ C ∧
        ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ N : ℕ in atTop,
          mbar * (L : ℝ) ^ (-(N : ℤ)) +
            (chamberTunedPair ρ L m 2 ε α κd bE mbar 9 N e).1 ≤
              C' * (L : ℝ) ^ (-(N : ℤ)) := by
  have hL13 : 13 ≤ L := le_trans (by norm_num)
    (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL2 : 2 ≤ L := by omega
  have HU := exists_chargeCeiling_chamberTunedPair_fst_le_terminalRate hρ hρ1 L hLo
    hα0 hα1 bE hbE hLfl κd hκ1 hκ2 ε hε hεmax hα 9 (by norm_num)
  have HM := eventually_blockScale_constantsM hL2 κd (smallConnectionConst 1) a'
    (lt_min hγF (half_pos hγP)) hγP
  obtain ⟨m, HUm, HMm, hmin⟩ := (HU.and (HM.and (eventually_ge_atTop m_min))).exists
  obtain ⟨U, hU, HUm⟩ := HUm
  let M : ℝ := (L : ℝ) ^ m
  let γw := topRate γF γP
  let κ' := κd + orderedKappaZero + 3 + orderedKappaZero
  let CF := fermionCalibConst L a' κ' M
  let Cw := topConst CF (photonCalibConst CPph M) γw M
  let cγ := kernelSumConst L γw
  let CT := AffineSignedPerm.reconstructionRowConstant L (1 - (L : ℝ)⁻¹)
  let CB := photonLocalConst CPph γP L M
  let CV := smallConnectionConst 1
  let Cd := determinantCalibConst CF CPph γw M
  let C0 := terminalCalibConst CPph γP CF γF
  let V₀ := runningChargeThreshold ε L M Cw cγ (sliceSumConst L) CT CB CV a' κd Cd
  have hM : 1 ≤ M := one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))
  obtain ⟨eBar0, he0, he0V, he1, hmem, hU1⟩ :=
    exists_runningChargeCeiling_terminalChargeCeiling_le hε
      (by simpa only [orderedEpsilon] using hεmax) hL2 hM
      a' κ' CPph γP γF orderedKZero (CSigma M) (gammaSigma M) V₀ U hγF (hγS M) hU
  refine ⟨m, hmin, HMm.1, HMm.2.1, HMm.2.2.1, HMm.2.2.2.1,
    HMm.2.2.2.2.1, HMm.2.2.2.2.2, eBar0, he0, he0V, he1, hmem, ?_⟩
  intro mbar hmbar hmbar1 e he hcharge
  have H := HUm mbar hmbar hmbar1 e he (hcharge.trans hU1)
  exact ⟨H, chamberTunedPair_physicalFromAbove_of_terminalRate L m (by omega)
    bE 9 hεmax hmbar he H⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.exists_sourceConstruction_chamberTunedPair_fst_le_terminalRate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_sourceConstruction_chamberTunedPair_fst_le_terminalRate
