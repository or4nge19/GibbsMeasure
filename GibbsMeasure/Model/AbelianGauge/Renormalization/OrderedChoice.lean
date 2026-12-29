/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CalibrationConstants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OrderedBlockScale
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionRows

/-!
# The ordered choice of Abelian-gauge renormalization constants

This file owns the simultaneous choice of the construction constants of `prop:ordered-constants`.

* `exists_calibratedOrderedConstants`: **the current source's order** (QED3.tex 31a47c5
  L20869–21285): `L` (eq:constants-L) → `M` (eq:constants-M at the printed `α₀`, `κ̂`, `M_F`,
  `C_V`, `γ_w`) → the calibrated constants (`C^F`, `C^P`, `C_w`, `c_γ`, `c_C`, `C_T`, `C_B`,
  `C_d`, `C_0`) → the printed `V₀` and every `ē₀ < e^{-V₀}` (eq:constants-running-inventory) →
  `ē₁ = ½ sup 𝓔₁`
  (`terminalCeilingSet`, `terminalChargeCeiling`) → `e_G` → `e_β`.
* `terminalCeilingSet`, `terminalCeilingSet_downward`, `terminalChargeCeiling_mem`,
  `exists_min_mem_terminalCeilingSet`: the set `𝓔₁` (L21214–21224) at the printed terminal
  inventory and geometric conditions; `terminalInventory_printed`, `scaleRatio_sq_lt` give the
  printed displays from the expanded threshold lists; `terminalCeilingSet_subset_polymerSumConst`
  passes from `c_κ = K_pol` to the polymer sum `polymerSumConst` of every torus.
* `exists_orderedConstants`: the OLDER QEM1-edition ordered choice (QEM1.tex lines 821--1218),
  kept for its consumers; its mismatches with 31a47c5 are listed in its docstring.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **All ordered constant windows have simultaneous witnesses (OLD QEM1 edition).** Given the
positive primitive rates and the finite constants fixed before their respective choices, one can
choose the base scale, a power block scale, running and terminal charge half-lines, the physical
ceiling and the probe ceiling in the order of QEM1 Proposition 4.1 and Proposition 4.2.

NOT the current source's order (QED3.tex 31a47c5 L20869–21285; that is
`exists_calibratedOrderedConstants`). Mismatches with 31a47c5: (a) ORDER: `C_w`, `c_γ`, `c_C`,
`C_T`, `C_B`, `C_V`, `a'`, `C_0` are fixed BEFORE `L` and `M`, while the printed `C^F`, `C^P`,
`C_w`, `C_d`, `C_0` depend on `M` (`M^{27α₀}`, `M^{402α₀}`, L20974–21035), so this theorem cannot
be instantiated at the calibrated constants; (b) its last running entry has `c_C` where the source
has `C_d` (L21119); (c) it lacks `v^{2p₀}/2 - 7v ≥ log 12`, `v² ≥ 10L`, `v ≥ 9` (L21138–21142);
(d) its terminal list has `C_Σ e^{-v} ≤ 1` and `v ≥ 2/(γ_Σ M)` in place of the twist tail
`C_Σ ℓ² e^{-γ_Σ M v^r} ≤ e^{-v}` (L21166), which they do not imply; (e) only the reduced
superlinear bound `24(LM)³v⁶e^{-v} ≤ 1` is stated, not the printed tail (L21163–21165), and
`ē₁` is `e^{-V₁}` for a threshold `V₁`, not `½ sup 𝓔₁` (L21221); (f) `σ` is taken at `ε̄`, not
at the chosen `ε` (L20934–20946). -/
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

/-! ### The terminal ceiling set `𝓔₁` (QED3.tex 31a47c5) -/

/-- **The terminal ceiling set** `𝓔₁` (QED3.tex 31a47c5 L21214–21218): the
`e' ∈ (0, min(ē₀, 1/3)]` such that every `v ≥ -log e'` satisfies the geometric conditions (`v ≥ 8`,
the scale ratio `(1 + 3 log L/(2v))^r < L` of eq:rgfl-scale-smallness L13364–13369 and
eq:constants-scale-ratio L21205–21209, `v ≥ 31L + 17`, `p₀ v^{p₀-1} ≥ 28`, L21210–21211) and
every display of eq:constants-terminal-inventory (L21151–21169), at `r = 2`, `p₀ = 9`, `p = 19`,
`ℓ(v) = LMv^r`, `b_- = 1 - L⁻¹` (L20963) and `N_* = 8L³` (L20940). -/
def terminalCeilingSet (eBar0 ε : ℝ) (L : ℕ) (M C0 cKappa CSigma gammaSigma : ℝ) : Set ℝ :=
  {e' | 0 < e' ∧ e' ≤ min eBar0 (1 / 3) ∧ ∀ v ≥ -Real.log e',
    8 ≤ v ∧ (1 + 3 * Real.log L / (2 * v)) ^ 2 < L ∧ 31 * (L : ℝ) + 17 ≤ v ∧ 28 ≤ 9 * v ^ 8 ∧
    (orderedFluctuationConstant + 2) * Real.exp (-ε * v) ≤ 1 / 16 * (1 - (L : ℝ) ^ (-ε / 2)) ∧
    8 * C0 ^ 2 * (L * M * v ^ 2) ^ 6 * ((1 - (L : ℝ)⁻¹)⁻¹ + L * (L * M * v ^ 2)) ≤
      Real.exp (ε * v / 2) ∧
    4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) * (L * M * v ^ 2) ^ 3 ≤
      Real.exp (ε * v) ∧
    Real.exp (-(1 / 4 - 9 * ε) * v) ≤ 1 / 8 ∧
    4 * C0 * (L * M * v ^ 2) ^ 2 * v ^ 19 < Real.exp (ε * v) ∧
    12 * (L * M * v ^ 2) ^ 3 * (Real.exp (-(v ^ 9 / 2)) + Real.exp (-(v ^ 38 / (2 * C0 ^ 2)))) ≤
      Real.exp (-v) ∧
    CSigma * (L * M * v ^ 2) ^ 2 * Real.exp (-(gammaSigma * M * v ^ 2)) ≤ Real.exp (-v) ∧
    (L : ℝ) ^ 2 * Real.exp (-(2 * v)) * (L * M * v ^ 2) ≤ 1 ∧
    6 * (8 * (L : ℝ) ^ 3) * M * v ^ 2 * Real.exp (-v) * (v * Real.exp (-v) + 1 / 2) ≤
      Real.pi ^ 2}

/-- **`𝓔₁` is downward closed** (QED3.tex 31a47c5 L21218–21219). -/
theorem terminalCeilingSet_downward {eBar0 ε : ℝ} {L : ℕ} {M C0 cKappa CSigma gammaSigma e' e'' : ℝ}
    (he' : e' ∈ terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma) (he'' : 0 < e'')
    (hle : e'' ≤ e') : e'' ∈ terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma :=
  ⟨he'', hle.trans he'.2.1,
    fun v hv ↦ he'.2.2 v ((neg_le_neg (Real.log_le_log he'' hle)).trans hv)⟩

/-- **`𝓔₁` shrinks as `c_κ` grows**: the conditions at `c_κ'` imply those at `c_κ ≤ c_κ'`; at
`c_κ' = K_pol` this covers every polymer sum `1 ≤ c_κ ≤ K_pol` (QED3.tex 31a47c5 L21042). -/
theorem terminalCeilingSet_anti_cKappa {eBar0 ε : ℝ} {L : ℕ}
    {M C0 cKappa cKappa' CSigma gammaSigma : ℝ} (hc : cKappa ≤ cKappa') (hM : 0 ≤ M) :
    terminalCeilingSet eBar0 ε L M C0 cKappa' CSigma gammaSigma ⊆
      terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma := by
  rintro e ⟨h0, h1, h2⟩
  refine ⟨h0, h1, fun v hv ↦ ?_⟩
  obtain ⟨g1, g2, g3, g4, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := h2 v hv
  have hℓ : 0 ≤ (L : ℝ) * M * v ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) (sq_nonneg v)
  exact ⟨g1, g2, g3, g4, t1, t2,
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hℓ 3)) t3,
    t4, t5, t6, t7, t8, t9⟩

/-- **`𝓔₁` at `c_κ = K_pol` is inside `𝓔₁` at the polymer sum of every torus** (QED3.tex 31a47c5
L14826–14828, L21042): `c_κ ≤ K_pol` for `κ ≥ κ₀` (`polymerSumConst_le_count₀`). -/
theorem terminalCeilingSet_subset_polymerSumConst {eBar0 ε : ℝ} {L : ℕ}
    {M C0 CSigma gammaSigma : ℝ} (hM : 0 ≤ M) (N : ℕ) [NeZero N] {κ : ℝ}
    (hκ : Polymer.decay₀ ≤ κ) :
    terminalCeilingSet eBar0 ε L M C0 orderedKZero CSigma gammaSigma ⊆
      terminalCeilingSet eBar0 ε L M C0 (polymerSumConst N κ) CSigma gammaSigma :=
  terminalCeilingSet_anti_cKappa ((polymerSumConst_le_count₀ N hκ).trans
    (le_of_eq (by rw [Polymer.count₀_eq, orderedKZero]))) hM

/-- **The terminal-charge ceiling** `ē₁ = ½ sup 𝓔₁` (QED3.tex 31a47c5 L21220–21222). Its value
is meaningful once `𝓔₁` is nonempty (`terminalChargeCeiling_mem`). -/
def terminalChargeCeiling (eBar0 ε : ℝ) (L : ℕ) (M C0 cKappa CSigma gammaSigma : ℝ) : ℝ :=
  sSup (terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma) / 2

/-- **`ē₁ > 0` and `ē₁ ∈ 𝓔₁`** (QED3.tex 31a47c5 L21221–21224: "There is an element of `𝓔₁`
larger than `ē₁`; downward closure therefore gives `ē₁ ∈ 𝓔₁`"), once `𝓔₁` has an element. -/
theorem terminalChargeCeiling_mem {eBar0 ε : ℝ} {L : ℕ} {M C0 cKappa CSigma gammaSigma x : ℝ}
    (hx : x ∈ terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma) :
    0 < terminalChargeCeiling eBar0 ε L M C0 cKappa CSigma gammaSigma ∧
      terminalChargeCeiling eBar0 ε L M C0 cKappa CSigma gammaSigma ∈
        terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma := by
  have hbdd : BddAbove (terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma) :=
    ⟨1 / 3, fun y hy ↦ hy.2.1.trans (min_le_right _ _)⟩
  have hpos := hx.1.trans_le (le_csSup hbdd hx)
  have he1 : 0 < terminalChargeCeiling eBar0 ε L M C0 cKappa CSigma gammaSigma := half_pos hpos
  obtain ⟨y, hy, hlty⟩ := exists_lt_of_lt_csSup ⟨x, hx⟩ (half_lt_self hpos)
  exact ⟨he1, terminalCeilingSet_downward hy he1 hlty.le⟩

/-- `X ≤ e^a` from `X e^{-a} ≤ 1`. -/
theorem le_exp_of_mul_exp_neg_le_one {X a : ℝ} (h : X * Real.exp (-a) ≤ 1) : X ≤ Real.exp a := by
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos a).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h'

/-- `X < e^a` from `X e^{-a} < 1`. -/
theorem lt_exp_of_mul_exp_neg_lt_one {X a : ℝ} (h : X * Real.exp (-a) < 1) : X < Real.exp a := by
  have h' := mul_lt_mul_of_pos_right h (Real.exp_pos a)
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h'

/-- **The scale-ratio display** (eq:constants-scale-ratio, QED3.tex 31a47c5 L21203–21209,
`lg = ½ log L`): for `L > 1`, `r ∈ ℕ`, `v > 0` and `v ≥ 2r`,
`(1 + 3 lg/v)^r ≤ exp(3r lg/v) ≤ L^{3/4} < L`. -/
theorem scaleRatio_chain {L v : ℝ} (r : ℕ) (hL : 1 < L) (hv0 : 0 < v) (hv : 2 * r ≤ v) :
    (1 + 3 * (Real.log L / 2) / v) ^ r ≤ Real.exp (3 * r * (Real.log L / 2) / v) ∧
      Real.exp (3 * r * (Real.log L / 2) / v) ≤ L ^ (3 / 4 : ℝ) ∧ L ^ (3 / 4 : ℝ) < L := by
  have hlog : 0 < Real.log L := Real.log_pos hL
  set x := 3 * (Real.log L / 2) / v with hx
  have hx0 : 0 ≤ x := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc (1 + x) ^ r ≤ Real.exp x ^ r :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) r
      _ = Real.exp (r * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (3 * r * (Real.log L / 2) / v) := by
          congr 1
          rw [hx]
          ring
  · rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp, div_le_iff₀ hv0]
    nlinarith [mul_le_mul_of_nonneg_left hv hlog.le]
  · calc L ^ (3 / 4 : ℝ) < L ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hL (by norm_num)
      _ = L := Real.rpow_one L

/-- **The final comparison of eq:constants-scale-ratio** (QED3.tex 31a47c5 L21203–21209, `r = 2`,
`lg = ½ log L`): for `L > 1` and `v ≥ 2r = 4`, `(1 + 3 lg/v)^r < L`. NOT the full display: the
chain through `exp(3r lg/v)` and `L^{3/4}` is `scaleRatio_chain`. -/
theorem scaleRatio_sq_lt {L v : ℝ} (hL : 1 < L) (hv : 4 ≤ v) :
    (1 + 3 * Real.log L / (2 * v)) ^ 2 < L := by
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hv0 : 0 < v := by linarith
  set x := 3 * Real.log L / (2 * v) with hx
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hx0 : 0 ≤ x := by positivity
  have h2 : (1 + x) ^ 2 ≤ Real.exp (2 * x) := by
    calc (1 + x) ^ 2 ≤ Real.exp x ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (2 * x) := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : 2 * x < Real.log L := by
    have e : 2 * x = 3 * Real.log L / v := by
      rw [hx]
      field_simp
    rw [e, div_lt_iff₀ hv0]
    nlinarith
  calc (1 + x) ^ 2 ≤ Real.exp (2 * x) := h2
    _ < Real.exp (Real.log L) := Real.exp_lt_exp.2 h3
    _ = L := Real.exp_log (by linarith)

/-- **Entries 2, 3, 5, 8, 9 of the terminal inventory and the scale ratio, printed from their
expanded forms** (QED3.tex 31a47c5 eq:constants-terminal-inventory L21151–21169, flux expansion
L21177–21180, final comparison of the scale ratio L21203–21209): the entries of
`exists_terminalChargeThreshold` (each display multiplied by the exponential, `ℓ(v) = LMv²`
expanded, `N_* = 8L³`) give those displays as printed. A conversion lemma, NOT the full
inventory: the complete membership is `exists_min_mem_terminalCeilingSet`. -/
theorem terminalInventory_printed {ε L M C0 cKappa v : ℝ} (hL : 1 < L) (h8 : 8 ≤ v)
    (t2 : 8 * C0 ^ 2 * (L * M) ^ 6 * (1 - L⁻¹)⁻¹ * v ^ (12 : ℝ) * Real.exp (-(ε / 2) * v) +
        8 * C0 ^ 2 * L * (L * M) ^ 7 * v ^ (14 : ℝ) * Real.exp (-(ε / 2) * v) ≤ 1)
    (t3 : 4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) * (L * M) ^ 3 *
        v ^ (6 : ℝ) * Real.exp (-ε * v) ≤ 1)
    (t5 : 4 * C0 * (L * M) ^ 2 * v ^ (23 : ℝ) * Real.exp (-ε * v) ≤ 1 / 2)
    (t8 : L ^ 3 * M * v ^ (2 : ℝ) * Real.exp (-(2 * v)) ≤ 1)
    (t9 : 6 * (8 * L ^ 3) * M * v ^ (3 : ℝ) * Real.exp (-(2 * v)) +
        3 * (8 * L ^ 3) * M * v ^ (2 : ℝ) * Real.exp (-v) ≤ Real.pi ^ 2) :
    (1 + 3 * Real.log L / (2 * v)) ^ 2 < L ∧
    8 * C0 ^ 2 * (L * M * v ^ 2) ^ 6 * ((1 - L⁻¹)⁻¹ + L * (L * M * v ^ 2)) ≤
      Real.exp (ε * v / 2) ∧
    4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) * (L * M * v ^ 2) ^ 3 ≤
      Real.exp (ε * v) ∧
    4 * C0 * (L * M * v ^ 2) ^ 2 * v ^ 19 < Real.exp (ε * v) ∧
    L ^ 2 * Real.exp (-(2 * v)) * (L * M * v ^ 2) ≤ 1 ∧
    6 * (8 * L ^ 3) * M * v ^ 2 * Real.exp (-v) * (v * Real.exp (-v) + 1 / 2) ≤ Real.pi ^ 2 := by
  have r2 : v ^ (2 : ℝ) = v ^ 2 := by exact_mod_cast Real.rpow_natCast v 2
  have r3 : v ^ (3 : ℝ) = v ^ 3 := by exact_mod_cast Real.rpow_natCast v 3
  have r6 : v ^ (6 : ℝ) = v ^ 6 := by exact_mod_cast Real.rpow_natCast v 6
  have r12 : v ^ (12 : ℝ) = v ^ 12 := by exact_mod_cast Real.rpow_natCast v 12
  have r14 : v ^ (14 : ℝ) = v ^ 14 := by exact_mod_cast Real.rpow_natCast v 14
  have r23 : v ^ (23 : ℝ) = v ^ 23 := by exact_mod_cast Real.rpow_natCast v 23
  have e2 : Real.exp (-(2 * v)) = Real.exp (-v) * Real.exp (-v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨scaleRatio_sq_lt hL (by linarith), le_exp_of_mul_exp_neg_le_one ?_,
    le_exp_of_mul_exp_neg_le_one ?_, lt_exp_of_mul_exp_neg_lt_one ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) t2
    rw [r12, r14, show -(ε / 2) * v = -(ε * v / 2) by ring]
    ring
  · refine le_trans (le_of_eq ?_) t3
    rw [r6, neg_mul]
    ring
  · refine lt_of_le_of_lt (le_of_eq ?_) (t5.trans_lt (by norm_num))
    rw [r23, neg_mul]
    ring
  · refine le_trans (le_of_eq ?_) t8
    rw [r2]
    ring
  · refine le_trans (le_of_eq ?_) t9
    rw [r2, r3, e2]
    ring

/-- **`𝓔₁` has a positive element at the calibrated `C_0`** (QED3.tex 31a47c5 L21210–21217:
"these bounds give a finite threshold `V₁` … It contains `min(ē₀, 1/3, exp(-V₁)) > 0`"), for
`L ≥ 2`, `M ≥ 1`, `γ^F > 0`, `γ_Σ > 0`, `0 < ε ≤ 1/200`, `ē₀ > 0`, and every `c_κ`, `C_Σ`.
The threshold `V₁` is that of `exists_terminalInventory_calibrated`, not the printed maximum. -/
theorem exists_min_mem_terminalCeilingSet {ε : ℝ} (hε : 0 < ε) (hεmax : ε ≤ orderedEpsilon)
    {L : ℕ} (hL : 2 ≤ L) {M : ℝ} (hM : 1 ≤ M) (a' κ' CPph γP : ℝ) {γF : ℝ} (hγF : 0 < γF)
    (cKappa CSigma : ℝ) {gammaSigma : ℝ} (hγS : 0 < gammaSigma) {eBar0 : ℝ} (he0 : 0 < eBar0) :
    ∃ V₁ > 0, min eBar0 (min (1 / 3) (Real.exp (-V₁))) ∈ terminalCeilingSet eBar0 ε L M
      (terminalCalibConst CPph γP (fermionCalibConst L a' κ' M) γF) cKappa CSigma gammaSigma := by
  obtain ⟨V, hV, h⟩ := exists_terminalInventory_calibrated hε hεmax hL hM a' κ' CPph γP hγF
    cKappa CSigma hγS (8 * (L : ℝ) ^ 3)
  have hx0 : 0 < min eBar0 (min (1 / 3) (Real.exp (-V))) :=
    lt_min he0 (lt_min (by norm_num) (Real.exp_pos _))
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  refine ⟨V, hV, hx0, min_le_min le_rfl (min_le_left _ _), fun v hv ↦ ?_⟩
  have hvV : V ≤ v := by
    have hlog := Real.log_le_log hx0 ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.log_exp] at hlog
    linarith
  obtain ⟨h8, h31, h28, -, -, t1, t2, t3, t4, t5, -, -, t8, t9, T6, T7⟩ := h v hvV
  obtain ⟨g2, p2, p3, p5, p8, p9⟩ := terminalInventory_printed hL1 h8 t2 t3 t5 t8 t9
  exact ⟨h8, g2, h31, h28, t1, p2, p3, t4, p5, T6, T7, p8, p9⟩

/-! ### The current-source ordered choice -/

/-- **The construction constants in the source order at the calibrated constants** (the choices
of the proof of [QED3] `prop:ordered-constants`, QED3.tex 31a47c5 L20869–21285). For every
`κ ≥ 7κ₀ + 7` (L20876–20879): an odd `L ≥ 5` with eq:constants-L (L20881–20890); after `L`, the
constants `a'`, `γ^F`, `C_P^ph`, `γ_P` of the photon and fermion estimates (L20900–20902,
L20949–20956; here functions of `L`), the printed `C_V = 2e(42 + 6b)` at `b = 1` and
`γ_w = min(γ^F, γ_P/2)` (eq:rgcov-top-constants); a power `M = L^n` with eq:constants-M at the
printed `α₀ = 1/54`, `κ̂`, `κ' = κ_w + κ₀` and `M_F` (L20903–20921); after `M`, the calibrated
`C^F`, `C^P`, `C_w`, `c_γ`, `c_C`, `C_T` (at `b_- = 1 - L⁻¹`), `C_B`, `C_d`, `C_0`
(L20958–21035) and the twist constants `C_Σ`, `γ_Σ` (L21047–21052; here functions of `(L, M)`);
for every `0 < ε ≤ ε̄` (the source's `1 - α < ε ≤ ε̄` is a case, L20932–20933): the printed
`V₀ = runningChargeThreshold` (the maximum of L21143–21146) with eq:constants-running-inventory
and L21138–21142 at every `v ≥ V₀`, and for every ceiling `0 < ē₀ < e^{-V₀}`, `-log ē₀ > V₀`
(L21146–21149); a threshold `V₁` with `min(ē₀, 1/3, e^{-V₁}) ∈ 𝓔₁`, and
`ē₁ = ½ sup 𝓔₁ ∈ 𝓔₁`, `ē₁ > 0` (L21210–21225; `c_κ` at its bound `K_pol`, L21042, which covers
the polymer sum of every torus, `terminalCeilingSet_subset_polymerSumConst`);
`σ = (1/2)(1/4 - 9ε) - 12ε - 2a_L/N_*
> 0` (L20934–20946); for every `h ≥ 1`, `e_G` of eq:constants-physical-charge with
`e√h ≤ ē₁`, `e√h log h ≤ 1` on `e ≤ e_G` (L21229–21238); for every probe threshold
`e_♯(β) > 0`, `C_U > 0` and `b(dd*β) > 0`, the largest `e_β` of eq:constants-probe-charge
(`C_f = 8C_U + 3C_U²`, L20851–20852) with `C_f e^σ ≤ b(dd*β)/2` on `[0, e_β]` (L21271–21283).

Reduction, NOT `prop:ordered-constants` itself: its terminal conditions on the tori and
eq:transfer-small-Wick need the flow (Divergences QED3-RG-FLOW); `V₁` is the threshold of
`exists_terminalInventory_calibrated`, since the source prints no maximum for it (L21208–21210:
"these bounds give a finite threshold `V₁`. Its maximum includes `2r`"; only `max(4, 4C_0²)`,
the twist-tail maximum, `2r`, `8`, `31L + 17` are printed, the polynomial-exponential terminal
conditions have none); the identifications of `a'`
(DEF-CHAMBER-HK-PHASE), `γ^F`, `C_P^ph`, `γ_P`, `C_Σ`, `γ_Σ`, `e_♯(β)`, `C_U` with carrier
objects are owed (QED3-ORDERED-CALIBRATION); `C_B` bounds the local gauges at the photon
constants (`exists_photonConstants_isLocallyRegular_lineLandauMinimizer_photonLocalConst`); `c_γ`
bounds the two kernel sums (`sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le_kernelSumConst`,
`sum_exp_neg_mul_norm_valMinAbs_bond_le_kernelSumConst`). -/
theorem exists_calibratedOrderedConstants (a' γF CPph γP : ℕ → ℝ) (CSigma gammaSigma : ℕ → ℝ → ℝ)
    (hγF : ∀ L, 0 < γF L) (hγP : ∀ L, 0 < γP L) (hγS : ∀ L M, 0 < gammaSigma L M)
    {κ : ℝ} (hκ : 7 * orderedKappaZero + 7 ≤ κ) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      2400 ≤ Real.rpow L (1 / 8 - 3 * orderedEpsilon / 2) ∧
      orderedFluctuationConstant * Real.rpow L (-3 / 8 + 6 * orderedEpsilon) ≤ 1 / 16 ∧
      κ ≤ L * (κ - 6 * orderedKappaZero - 4) - 1 ∧
      orderedReblockingConstant * Real.rpow L 3 *
          Real.exp (-L * (κ - orderedKappaZero - 1) + κ) ≤ 1 / 2 ∧
    ∃ n : ℕ,
      let M : ℝ := (L : ℝ) ^ n
      let γw := topRate (γF L) (γP L)
      let κ' := κ + orderedKappaZero + 3 + orderedKappaZero
      let CF := fermionCalibConst L (a' L) κ' M
      let Cw := topConst CF (photonCalibConst (CPph L) M) γw M
      let cγ := kernelSumConst L γw
      let CT := AffineSignedPerm.reconstructionRowConstant L (1 - (L : ℝ)⁻¹)
      let CB := photonLocalConst (CPph L) (γP L) L M
      let CV := smallConnectionConst 1
      let Cd := determinantCalibConst CF (CPph L) γw M
      let C0 := terminalCalibConst (CPph L) (γP L) CF (γF L)
      (L : ℝ) ^ 2 ≤ M ∧ 4 * (L : ℝ) < M ∧ 16 ≤ γw * M ∧
      1 + Real.exp (orderedKappaHat L κ) ≤ M ^ (1 / 54 : ℝ) ∧
      AffineSignedPerm.fermionThreshold L CV (a' L) κ' ≤ M ∧
      804 * (1 / 54 : ℝ) * Real.log M ≤ γP L * M ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ orderedEpsilon →
      let V₀ := runningChargeThreshold ε L M Cw cγ (sliceSumConst L) CT CB CV (a' L) κ Cd
      15 ≤ V₀ ∧
        (∀ v ≥ V₀,
          v ^ (9 : ℝ) * Real.exp (-(ε / 4) * v) ≤ 1 ∧
          Real.exp (-(5 * ε / 2) * v) ≤ 1 / 2 ∧
          orderedFluctuationConstant * Real.exp (-ε * v) ≤ 1 ∧
          3 * M * Real.exp (-ε * v) ≤ 1 ∧
          2 * Cw ^ 2 * cγ ^ 2 * sliceSumConst L * Real.exp (-(ε / 4) * v) ≤ 1 ∧
          16 * orderedVolumeConstant * cγ * Cw * CT ^ 2 * M ^ 3 * Real.exp (-(ε / 2) * v) ≤ 1 ∧
          96 * M ^ 3 * Real.exp (-(1 / 4) * v) ≤ 1 ∧
          32 * Cw * CT * Real.exp (-(3 * ε / 2) * v) ≤ 1 ∧
          88 * M ^ 3 * Real.exp (-(1 / 4 - 6 * ε) * v) ≤ 1 ∧
          112 * Cw ^ 2 * cγ * Real.exp (-(2 * ε) * v) ≤ 3 ∧
          orderedConnectedLogConstant κ * Real.exp (-(1 / 4 - 5 * ε) * v) ≤ 1 ∧
          orderedConnectedLogConstant κ * (L : ℝ) ^ 3 * Real.exp (-ε * v) ≤ 1 ∧
          36 * orderedVolumeConstant ^ 2 * orderedKZero ^ 2 *
              Real.exp (-(1 / 4 - 5 * ε) * v) ≤ 1 ∧
          Real.exp (-ε * v) ≤ 1 / 4 ∧
          3 * M * Real.exp (-(1 / 4 + ε) * v) + 3 * M * Real.exp (-(2 * ε) * v) ≤ 1 ∧
          Real.exp (-(1 / 4) * v) + Real.exp (-ε * v) ≤ 1 ∧
          160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * Real.exp (-ε * v) ≤ 1 ∧
          90 * orderedVolumeConstant * L * M * Real.exp (-ε * v) ≤ 1 ∧
          9 * M * (L : ℝ) ^ ε * Real.exp (-(2 * ε) * v) ≤ 1 ∧
          2 * M * v * Real.exp (-ε * v) + 32 * M * Real.exp (-ε * v) ≤ 1 ∧
          8 * CB * v ^ (19 : ℝ) * Real.exp (-(3 / 4 - 3 * ε) * v) ≤ 1 ∧
          8 * Real.exp (-(3 / 4 - 7 * ε / 2) * v) ≤ 1 ∧
          6 * L * Real.exp (-ε * v) ≤ 1 ∧
          4 * CV * a' L * Real.exp (-ε * v) ≤ 1 ∧
          4 * Real.exp (-(1 / 4 + 2 * ε) * v) + 2 * Real.exp (-(3 * ε) * v) ≤ 1 ∧
          8 * orderedReblockingConstant * (L : ℝ) ^ 3 * Cd * M ^ 3 *
              Real.exp (-(2 * ε) * v) ≤ 1 ∧
          Real.log 12 ≤ v ^ 18 / 2 - 7 * v ∧ 10 * (L : ℝ) ≤ v ^ 2 ∧ 9 ≤ v) ∧
      ∀ eBar0 : ℝ, 0 < eBar0 → eBar0 < Real.exp (-V₀) → V₀ < -Real.log eBar0 ∧
      ∃ V₁ > 0,
        min eBar0 (min (1 / 3) (Real.exp (-V₁))) ∈
          terminalCeilingSet eBar0 ε L M C0 orderedKZero (CSigma L M) (gammaSigma L M) ∧
        let eBar1 := terminalChargeCeiling eBar0 ε L M C0 orderedKZero (CSigma L M)
          (gammaSigma L M)
        let σ := 1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L
        0 < eBar1 ∧
        eBar1 ∈ terminalCeilingSet eBar0 ε L M C0 orderedKZero (CSigma L M) (gammaSigma L M) ∧
        0 < σ ∧
        ∀ h : ℝ, 1 ≤ h →
          let eG := physicalChargeCeiling eBar1 h
          0 < eG ∧ (∀ e, e ≤ eG → e * Real.sqrt h ≤ eBar1 ∧ e * Real.sqrt h * Real.log h ≤ 1) ∧
          ∀ eSharp CU b : ℝ, 0 < eSharp → 0 < CU → 0 < b →
            let eβ := probeChargeCeiling eG eSharp b (8 * CU + 3 * CU ^ 2) σ
            0 < eβ ∧ eβ ≤ eG ∧ eβ ≤ eSharp ∧ eβ ≤ 1 ∧
              ∀ e, 0 ≤ e → e ≤ eβ → (8 * CU + 3 * CU ^ 2) * e ^ σ ≤ b / 2 := by
  obtain ⟨L, hLodd, hL5, hL1, hL2, hL3, hL4⟩ := exists_odd_baseScale hκ
  have hL2' : 2 ≤ L := by omega
  obtain ⟨n, hn⟩ := (eventually_blockScale_constantsM hL2' κ (smallConnectionConst 1) (a' L)
    (γ_w := topRate (γF L) (γP L)) (lt_min (hγF L) (half_pos (hγP L))) (hγP L)).exists
  refine ⟨L, hLodd, hL5, hL1, hL2, hL3, hL4, n, ?_⟩
  intro M γw κ' CF Cw cγ CT CB CV Cd C0
  obtain ⟨hM1, hM2, hM3, hM4, hM5, hM6⟩ := hn
  refine ⟨hM1, hM2, hM3, hM4, hM5, hM6, fun ε hε hεmax ↦ ?_⟩
  have hMone : 1 ≤ M := (one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))).trans hM1
  intro V₀
  refine ⟨fifteen_le_runningChargeThreshold .., fun v hv ↦
    runningInventory_of_runningChargeThreshold_le hε hεmax L M Cw cγ (sliceSumConst L) CT CB CV
      (a' L) κ Cd hv,
    fun eBar0 he0 he0V ↦ ⟨?_, ?_⟩⟩
  · have h := Real.log_lt_log he0 he0V
    rw [Real.log_exp] at h
    linarith
  obtain ⟨V₁, hV₁, hmem⟩ := exists_min_mem_terminalCeilingSet hε hεmax hL2' hMone (a' L) κ'
    (CPph L) (γP L) (hγF L) orderedKZero (CSigma L M) (hγS L M) he0
  obtain ⟨he1, he1mem⟩ := terminalChargeCeiling_mem hmem
  refine ⟨V₁, hV₁, hmem, ?_⟩
  intro eBar1 σ
  have hσ : 0 < σ := sigma_pos_of_le_orderedEpsilon (by exact_mod_cast hL5) hεmax
  refine ⟨he1, he1mem, hσ, fun h hh ↦ ?_⟩
  intro eG
  have heG : 0 < eG := physicalChargeCeiling_pos he1 hh
  refine ⟨heG, fun e he ↦ physicalChargeCeiling_spec hh he, fun eSharp CU b hS hCU hb ↦ ?_⟩
  intro eβ
  have hCf : 0 < 8 * CU + 3 * CU ^ 2 := by positivity
  exact ⟨probeChargeCeiling_pos heG hS hb hCf, probeChargeCeiling_le_physical ..,
    probeChargeCeiling_le_sharp .., probeChargeCeiling_le_one ..,
    fun e he0' he ↦ mul_rpow_le_half_of_le_probeChargeCeiling hb hCf hσ he0' he⟩

end AbelianGauge
