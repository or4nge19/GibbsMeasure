/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants

/-!
# The ordered choice of Abelian-gauge renormalization constants

This file owns the simultaneous witness theorem for QEM1 Proposition 4.1
(`prop:ordered-constants`, lines 821--1218 of `QEM1.tex`). The nesting of its witnesses records the
manuscript order: the base scale precedes the block scale, both charge half-lines precede the
physical ceiling, and the probe ceiling is chosen last.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **All ordered constant windows have simultaneous witnesses.** Given the positive primitive
rates and the finite constants fixed before their respective choices, one can choose the base
scale, a power block scale, running and terminal charge half-lines, the physical ceiling and the
probe ceiling in the order of QEM1 Proposition 4.1 and Proposition 4.2. -/
theorem exists_orderedConstants
    {γw γP α₀ κHat MF ε Cw cGamma cC CT CB CV aPrime C0 bMinus cKappa
      CSigma gammaSigma NStar h eSharp b C : ℝ}
    (hγw : 0 < γw) (hγP : 0 < γP) (hα₀ : 0 < α₀)
    (hε : 0 < ε) (hεmax : ε ≤ orderedEpsilon) (hh : 1 ≤ h)
    (heSharp : 0 < eSharp) (hb : 0 < b) (hC : 0 < C) :
    orderedEpsilon = 1 / 200 ∧ orderedVolumeConstant = 54 ∧
      orderedKappaZero = 54 * Real.log 72 ∧
      orderedKZero = 72 ^ (54 : ℕ) / 36 ∧
    ∃ κ : ℝ, 7 * orderedKappaZero + 7 ≤ κ ∧
      ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
        2400 ≤ Real.rpow L (1 / 8 - 3 * orderedEpsilon / 2) ∧
        orderedFluctuationConstant *
            Real.rpow L (-3 / 8 + 6 * orderedEpsilon) ≤ 1 / 16 ∧
        κ ≤ L * (κ - 6 * orderedKappaZero - 4) - 1 ∧
        orderedReblockingConstant * Real.rpow L 3 *
            Real.exp (-L * (κ - orderedKappaZero - 1) + κ) ≤ 1 / 2 ∧
        ∃ n : ℕ, let M : ℝ := L ^ n
          (L : ℝ) ^ 2 ≤ M ∧ 4 * L < M ∧ 16 ≤ γw * M ∧
          1 + Real.exp κHat ≤ Real.rpow M α₀ ∧ MF ≤ M ∧
          804 * α₀ * Real.log M ≤ γP * M ∧
          ∃ eBar0 eBar1 eG eBeta : ℝ,
            0 < eBar0 ∧ 0 < eBar1 ∧ eBar1 ≤ eBar0 ∧ eBar1 ≤ 1 / 3 ∧
            eG = physicalChargeCeiling eBar1 h ∧ 0 < eG ∧
            eG * Real.sqrt h ≤ eBar1 ∧ eG * Real.sqrt h * Real.log h ≤ 1 ∧
            eBeta ≤ eG ∧ eBeta ≤ eSharp ∧ eBeta ≤ 1 ∧ 0 < eBeta ∧
            C * eBeta ^ orderedSigma L ≤ b / 2 ∧ 0 < orderedSigma L ∧
            (∀ v ≥ -Real.log eBar0,
              v ^ (9 : ℝ) * Real.exp (-(ε / 4) * v) ≤ 1 ∧
              Real.exp (-(5 * ε / 2) * v) ≤ 1 / 2 ∧
              orderedFluctuationConstant * Real.exp (-ε * v) ≤ 1 ∧
              3 * M * Real.exp (-ε * v) ≤ 1 ∧
              2 * Cw ^ 2 * cGamma ^ 2 * cC * Real.exp (-(ε / 4) * v) ≤ 1 ∧
              16 * orderedVolumeConstant * cGamma * Cw * CT ^ 2 * M ^ 3 *
                  Real.exp (-(ε / 2) * v) ≤ 1 ∧
              96 * M ^ 3 * Real.exp (-(1 / 4) * v) ≤ 1 ∧
              32 * Cw * CT * Real.exp (-(3 * ε / 2) * v) ≤ 1 ∧
              88 * M ^ 3 * Real.exp (-(1 / 4 - 6 * ε) * v) ≤ 1 ∧
              112 * Cw ^ 2 * cGamma * Real.exp (-(2 * ε) * v) ≤ 3 ∧
              orderedConnectedLogConstant κ * Real.exp (-(1 / 4 - 5 * ε) * v) ≤ 1 ∧
              orderedConnectedLogConstant κ * L ^ 3 * Real.exp (-ε * v) ≤ 1 ∧
              36 * orderedVolumeConstant ^ 2 * orderedKZero ^ 2 *
                  Real.exp (-(1 / 4 - 5 * ε) * v) ≤ 1 ∧
              Real.exp (-ε * v) ≤ 1 / 4 ∧
              3 * M * Real.exp (-(1 / 4 + ε) * v) +
                  3 * M * Real.exp (-(2 * ε) * v) ≤ 1 ∧
              Real.exp (-(1 / 4) * v) + Real.exp (-ε * v) ≤ 1 ∧
              160 * L ^ (1 + 3 * ε / 2) * M * Real.exp (-ε * v) ≤ 1 ∧
              90 * orderedVolumeConstant * L * M * Real.exp (-ε * v) ≤ 1 ∧
              9 * M * L ^ ε * Real.exp (-(2 * ε) * v) ≤ 1 ∧
              2 * M * v * Real.exp (-ε * v) +
                  32 * M * Real.exp (-ε * v) ≤ 1 ∧
              8 * CB * v ^ (19 : ℝ) * Real.exp (-(3 / 4 - 3 * ε) * v) ≤ 1 ∧
              8 * Real.exp (-(3 / 4 - 7 * ε / 2) * v) ≤ 1 ∧
              6 * L * Real.exp (-ε * v) ≤ 1 ∧
              4 * CV * aPrime * Real.exp (-ε * v) ≤ 1 ∧
              4 * Real.exp (-(1 / 4 + 2 * ε) * v) +
                  2 * Real.exp (-(3 * ε) * v) ≤ 1 ∧
              8 * orderedReblockingConstant * L ^ 3 * cC * M ^ 3 *
                  Real.exp (-(2 * ε) * v) ≤ 1) ∧
            (∀ v ≥ -Real.log eBar1,
              8 ≤ v ∧ 31 * L + 17 ≤ v ∧ 28 ≤ 9 * v ^ (8 : ℕ) ∧
              4 * C0 ^ 2 ≤ v ∧ 2 / (gammaSigma * M) ≤ v ∧
              (orderedFluctuationConstant + 2) * Real.exp (-ε * v) ≤
                (1 / 16) * (1 - L ^ (-ε / 2)) ∧
              8 * C0 ^ 2 * (L * M) ^ 6 * bMinus⁻¹ * v ^ (12 : ℝ) *
                    Real.exp (-(ε / 2) * v) +
                  8 * C0 ^ 2 * L * (L * M) ^ 7 * v ^ (14 : ℝ) *
                    Real.exp (-(ε / 2) * v) ≤ 1 ∧
              4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) *
                  (L * M) ^ 3 * v ^ (6 : ℝ) * Real.exp (-ε * v) ≤ 1 ∧
              Real.exp (-(1 / 4 - 9 * ε) * v) ≤ 1 / 8 ∧
              4 * C0 * (L * M) ^ 2 * v ^ (23 : ℝ) * Real.exp (-ε * v) ≤ 1 / 2 ∧
              24 * (L * M) ^ 3 * v ^ (6 : ℝ) * Real.exp (-v) ≤ 1 ∧
              CSigma * Real.exp (-v) ≤ 1 ∧
              L ^ 3 * M * v ^ (2 : ℝ) * Real.exp (-(2 * v)) ≤ 1 ∧
              6 * NStar * M * v ^ (3 : ℝ) * Real.exp (-(2 * v)) +
                  3 * NStar * M * v ^ (2 : ℝ) * Real.exp (-v) ≤ Real.pi ^ 2) := by
  let κ := 7 * orderedKappaZero + 7
  have hκ : 7 * orderedKappaZero + 7 ≤ κ := le_rfl
  obtain ⟨L, hLodd, hL5, hLpow, hLfl, hLlinear, hLtail⟩ :=
    exists_odd_baseScale hκ
  obtain ⟨n, hn⟩ := exists_blockScale_power (L := L) (by omega)
    (κHat := κHat) (M_F := MF) hγw hγP hα₀
  let M : ℝ := L ^ n
  change (L : ℝ) ^ 2 ≤ M ∧ 4 * L < M ∧ 16 ≤ γw * M ∧
    1 + Real.exp κHat ≤ Real.rpow M α₀ ∧ MF ≤ M ∧
      804 * α₀ * Real.log M ≤ γP * M at hn
  obtain ⟨V0, hV0, hrun⟩ := exists_runningChargeThreshold
    (L := L) (M := M) (Cw := Cw) (cGamma := cGamma) (cC := cC)
    (CT := CT) (CB := CB) (CV := CV) (aPrime := aPrime) (κ := κ) hε hεmax
  obtain ⟨VT, hVT, hterm⟩ := exists_terminalChargeThreshold
    (L := L) (M := M) (C0 := C0) (bMinus := bMinus) (cKappa := cKappa)
    (CSigma := CSigma) (gammaSigma := gammaSigma) (NStar := NStar) hε hεmax
    (by exact_mod_cast (show 1 < L by omega))
  let V1 := max V0 (max VT (Real.log 3))
  have hV0V1 : V0 ≤ V1 := le_max_left _ _
  have hVTV1 : VT ≤ V1 :=
    (le_max_left VT (Real.log 3)).trans (le_max_right V0 _)
  have hlogV1 : Real.log 3 ≤ V1 :=
    (le_max_right VT (Real.log 3)).trans (le_max_right V0 _)
  let eBar0 := Real.exp (-V0)
  let eBar1 := Real.exp (-V1)
  have heBar0 : 0 < eBar0 := Real.exp_pos _
  have heBar1 : 0 < eBar1 := Real.exp_pos _
  have hlog0 : -Real.log eBar0 = V0 := by simp [eBar0]
  have hlog1 : -Real.log eBar1 = V1 := by simp [eBar1]
  have heBar10 : eBar1 ≤ eBar0 := by
    exact Real.exp_le_exp.mpr (neg_le_neg hV0V1)
  have heBar13 : eBar1 ≤ 1 / 3 := by
    calc
      eBar1 ≤ Real.exp (-Real.log 3) :=
        Real.exp_le_exp.mpr (neg_le_neg hlogV1)
      _ = 1 / 3 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  let eG := physicalChargeCeiling eBar1 h
  have heG : 0 < eG := physicalChargeCeiling_pos heBar1 hh
  have heGspec : eG * Real.sqrt h ≤ eBar1 ∧
      eG * Real.sqrt h * Real.log h ≤ 1 := physicalChargeCeiling_spec hh le_rfl
  have hσ : 0 < orderedSigma L := orderedSigma_pos (by exact_mod_cast hL5)
  obtain ⟨eBeta, heBeta, heBetaG, heBetaSharp, heBetaOne, heBetaBound⟩ :=
    exists_probeChargeCeiling heG heSharp hb hC hσ
  refine ⟨rfl, rfl, rfl, rfl, κ, hκ, L, hLodd, hL5, hLpow, hLfl, hLlinear, hLtail,
    n, ?_⟩
  dsimp only
  refine ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1,
    hn.2.2.2.2.2, eBar0, eBar1, eG, eBeta, heBar0, heBar1, heBar10, heBar13,
    rfl, heG, heGspec.1, heGspec.2, heBetaG, heBetaSharp, heBetaOne, heBeta, heBetaBound,
    hσ, ?_, ?_⟩
  · simpa only [hlog0] using hrun
  · intro v hv
    apply hterm v
    exact hVTV1.trans (by simpa only [hlog1] using hv)

end AbelianGauge
