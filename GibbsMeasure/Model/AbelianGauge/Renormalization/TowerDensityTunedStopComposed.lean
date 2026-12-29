/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCalibrationStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalStopConditions
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityTunedTerminal

/-!
# `Y_* > 0` at the stop of the tuned trajectory from the terminal ceiling set

QED3_supplement.tex l.5162 (Proposition 6.2, proof, Step 1 (i)): "Both measures can be
normalised, as `𝓕_{k⋆}(A'; 0) ≠ 0` and `Y_*(A') > 0`". The statement
`exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop_wilson` proves it under
numerical premises. Here those premises are derived, as the print derives them (QED3.tex
31a47c5 l.14844-14850, prop:ordered-constants l.20853-20866), from the membership of a charge
ceiling `e'` in the terminal ceiling set `terminalCeilingSet` (eq:constants-terminal-inventory,
l.21151-21169) and `e_K = e^{-v_K} ≤ e'`:

* the decay of the Landau minimizer is `exists_abs_lineLandauMinimizer_one_single_le`, and its
  constants `C_P`, `γ_P` are bound first;
* the stop conditions eq:term-stop-conditions (l.14831-14843) are
  `stopConditions_of_mem_terminalCeilingSet` at the stop depth `s_* = K - k_*`, with the side
  `ℓ_* = L^{T+s_*} = L M K'` (`unitSide_eq_chamberFlowSide`) and the mass `μ_* = L^{k_*} μ_K`;
* the polymer sum is `Polymer.sum_exp_neg_mul_size_le` (`c_κ = K_pol`), the fluctuation
  constant is `orderedFluctuationConstant`, the weight is its formula, the cube side is
  `K' = L K'_{k_*}`;
* `M₀ ≤ L^m` and `m ≥ 1` hold for all large `m`; `226 𝒮² ≤ C_0²` holds for `C^F ≥ 𝒮`,
  `γ^F ≤ 24`; the calibration premise `2 e_* C_0 ℓ_*² P ≤ c_δ` holds for `e_* ≤ (2 c_δ)²`, which
  enters the charge ceiling.

* `AbelianGauge.exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet`:
  the instance `ρ = 1/2` of its form at every Wilson parameter `0 < ρ < 1` (the same name with
  the suffix `_wilson`).

The print has `0 < ρ < 1` (QED3_supplement.tex l.4412; QED3.tex 31a47c5 l.10244, l.20855) and
fixes `ρ = 1/2` only for its main theorem (QED3.tex l.949-950, l.21403).

## References

* QED3_supplement.tex: l.5139-5184, l.5270, l.5286.
* QED3.tex 31a47c5: l.13352-13453, l.14814-14850, l.14961-14971, l.20853-20866, l.21028-21045,
  l.21151-21219.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- WEAKER THAN THE PRINT, said first: the integers `r = 2`, `p = 19` and `b_- = 1 - L⁻¹` of the
carrier's terminal ceiling set; the pair is the carrier's tuned initial pair
`chamberTunedFlowPair`; the external families `𝔓_i` are parameters vanishing at the zero
connection; `C^F ≥ 𝒮`, `γ^F ≤ 24` are free (the print's `C_0` is the calibrated constant,
l.21028-21035).

**`Y_*(A + c_θ) = R_θ (1 + vrem)` and `Y_*(A + c_θ) > 0` at the stop of the tuned trajectory,
with no numerical premise, at every Wilson parameter `0 < ρ < 1`** (QED3_supplement.tex l.5162,
l.5286, at the supplement's `0 < ρ < 1`, l.4412; QED3.tex 31a47c5 l.14961-14971 with
l.14844-14850): there are the constants `C_P`, `γ_P` of the Landau minimizer and `𝒮 ≥ 1` such
that for odd `L` with the flow condition, all large cube exponents `m` and a charge ceiling
`ē > 0`: for every ceiling `e'` of the terminal ceiling set at
`C_0 = terminalCalibConst C_P γ_P C^F γ^F`, `c_κ = K_pol`, with `e^{-v_K} ≤ e'`, on every side
with `𝔫_0 ≤ 0`, every cutoff `K > s_*`, and `e_* ≤ ē`: at the stop level `j + 1 = k_*`, for
every `θ` and every mean-zero real `A` with `|curl A| ≤ P ≤ v_*^{19}`, the three conclusions of
`exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop_wilson` hold: (1)
`Y = R_θ (1 + δ)`, `|δ| ≤ e_*^{1/4-9ε} / 2`; (2) `Y > 0`; (3) `∫_{Box} det 𝒟_0` is a positive
real number. GENERALISATION of the statement at `ρ = 1/2`, its instance below; the proof uses of
`ρ` only what that statement uses. -/
theorem exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet_wilson
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      (∃ δ : ℂ, berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j +
        1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 (towerDensity L bE ρ
        (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
        (depthMass L mbar K) (((chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).2 : ℝ)
        : ℂ) (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).1 j (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K -
        (j + 1))) * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))) =
        ((((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T
        K (j + 1))))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (fun ν ↦ ((θ ν +
        Real.pi : ℝ) : ℂ))).det.re / (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * (L * (L ^
        m * chamberFlowSide L m T K (j + 1))))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ ((L ^
        (j + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) * (1 + δ) ∧ ‖δ‖ ≤ 1 / 2 * Real.exp
        (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε)) ∧
      0 < berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 (towerDensity L bE ρ (Real.exp
        (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L
        mbar K) (((chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).2 : ℝ) : ℂ)
        (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).1 j (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K -
        (j + 1))) * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))) ∧
      ∃ Z : ℝ, 0 < Z ∧ ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) (L * (L ^ m * chamberFlowSide L m
        T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0), (∑ i,
        bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K
        (j + 1))) (j + 1))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j +
        1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (Real.exp (-depthLogCharge L vK K)) (fun
        _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A +
        fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) * ((L * (L ^ m * chamberFlowSide L
        m T K (j + 1)) : ℕ) : ℝ)))) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) z ⟨i, l⟩)) i + (((depthMass L mbar K) +
        (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).1 : ℝ) : ℂ) • 1).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = (Z : ℂ) := by
  obtain ⟨C, γP, hγP, hLanC⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := Fin 3)
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop_wilson hρ hρ1
      hα0 hα1
  refine ⟨max C 0, γP, le_max_right _ _, hγP, 𝒮, h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, -⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := by omega
  have hL1 : 1 < L := by omega
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL1
  refine ((H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).and
    ((eventually_ge_atTop 1).and
      ((tendsto_pow_atTop_atTop_of_one_lt hLr).eventually_ge_atTop M₀))).mono fun m hm ↦ ?_
  obtain ⟨Hm, hm1, hM0m⟩ := hm
  obtain ⟨ē, hē, H'⟩ := Hm ((19 : ℕ) : ℝ)
  refine ⟨min ē ((2 * cδ) ^ 2), lt_min hē (by positivity), ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop 𝔓 h𝔓 j hj P hP0 hPle θ A hA hmean
  have hCF0 : 0 ≤ CF := (zero_le_one.trans h𝒮).trans hCF
  have hC1 : 1 ≤ terminalCalibConst (max C 0) γP CF γF := one_le_terminalCalibConst _ _ hCF0 hγF
  have hC0 : 0 ≤ terminalCalibConst (max C 0) γP CF γF := zero_le_one.trans hC1
  have hcK0 : 0 ≤ orderedKZero := by
    unfold orderedKZero
    positivity
  have hcfl0 : 0 ≤ orderedFluctuationConstant := by
    unfold orderedFluctuationConstant orderedVolumeConstant orderedKZero
    positivity
  have hck : count₀ = orderedKZero := by rw [Polymer.count₀_eq, orderedKZero]
  -- the scales of the stop
  obtain ⟨-, h8K, hlogK, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  obtain ⟨-, -, g31, -⟩ := he'.2.2 vK hlogK
  have hvK0 : 0 < vK := by linarith only [h8K]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h15 : 15 ≤ vK := by linarith only [g31, hL0]
  have h31 : (31 * L + 16 : ℝ) < vK ^ 2 := by nlinarith only [g31, h8K, sq_nonneg (vK - 8)]
  obtain ⟨hk1, -⟩ := stopLevel_eq hL1 hvK0 hscale hT hK
  have hKs : K - (j + 1) = stopDepth L m 2 T vK := by omega
  have hjK : j + 1 ≤ K := by omega
  obtain ⟨hunit, -, h13s⟩ := unitSide_eq_chamberFlowSide (K := K) (j := j + 1) hL13 hL hvK0
    hscale h31 hT (le_of_eq hKs.symm)
  have hN : L * (L ^ m * chamberFlowSide L m T K (j + 1)) = L ^ (T + (K - (j + 1))) := by
    rw [← mul_assoc, ← hunit]
  -- the stop conditions at the letters of the stop
  obtain ⟨c1, c2, c3, c4, -, -, -, -, -, he0, he1, -, -, -, -, -⟩ :=
    stopConditions_of_mem_terminalCeilingSet (mbar := mbar) he' hvK hT hmbar hC0 hcK0 hCS hgS
      rfl rfl rfl rfl rfl rfl
  rw [← hKs] at c1 c2 c3 c4 he0 he1
  rw [← hN] at c1 c2 c4
  obtain ⟨-, -, -, -, t1, -⟩ := he'.2.2 (depthLogCharge L vK (K - (j + 1)))
    (hlogK.trans (le_depthLogCharge hL1.le _))
  have hc : (orderedFluctuationConstant + 2) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 := by
    rw [← Real.exp_mul]
    have ht : -depthLogCharge L vK (K - (j + 1)) * ε = -ε * depthLogCharge L vK (K - (j + 1)) :=
      by ring
    rw [ht]
    linarith only [t1]
  have hcX : 61 * (sizeConst * count₀) ≤ orderedFluctuationConstant := by
    rw [hck]
    unfold orderedFluctuationConstant orderedVolumeConstant sizeConst
    exact le_of_eq (by ring)
  have hstop' : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ min ē ((2 * cδ) ^ 2) := by
    rw [hj]
    exact hstop
  -- the mass of the stop
  have hpm : ∀ n s : ℕ, (L : ℝ) ^ n * depthMass L mbar (s + n) = depthMass L mbar s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [pow_succ, ← add_assoc, mul_assoc, mul_comm (L : ℝ), depthMass_succ_mul (NeZero.pos L),
        ih]
  have hμe : (L : ℝ) ^ (j + 1) * depthMass L mbar K = depthMass L mbar (K - (j + 1)) := by
    have h := hpm (j + 1) (K - (j + 1))
    rwa [Nat.sub_add_cancel hjK] at h
  -- the calibration premises
  have hδ2 : 4 * terminalCalibConst (max C 0) γP CF γF *
      ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) :=
    (mul_le_mul_of_nonneg_left hPle
      (mul_nonneg (mul_nonneg (by norm_num) hC0) (sq_nonneg _))).trans c4.le
  have hδ1 : 2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) *
      terminalCalibConst (max C 0) γP CF γF *
      ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ := by
    have h1 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 + -ε) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge he0 he1 (by linarith only [hεbar])
    have h2 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 2 : ℝ) ≤ 2 * cδ := by
      rw [← Real.sqrt_eq_rpow]
      calc √(Real.exp (-depthLogCharge L vK (K - (j + 1))))
          ≤ √((2 * cδ) ^ 2) := Real.sqrt_le_sqrt (hstop'.trans (min_le_right _ _))
        _ = 2 * cδ := Real.sqrt_sq (by positivity)
    have h3 : Real.exp (-depthLogCharge L vK (K - (j + 1))) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) =
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 + -ε) := by
      rw [Real.rpow_add he0, Real.rpow_one]
    have h4 := mul_le_mul_of_nonneg_left hδ2 (half_pos he0).le
    linarith only [h1, h2, h3, h4]
  -- the cube relations
  have ha1 : 1 ≤ L ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
  have hb13 : 13 ≤ L ^ m := hL13.trans (by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm1)
  have h3c : 3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤
      L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) := by
    have h := Nat.mul_le_mul hL13 (Nat.mul_le_mul (le_refl (L ^ m)) h13s)
    have hh : 3 * L ^ m + 1 ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) := by
      linarith only [h, hb13]
    calc 3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) = L ^ (j + 1) * (3 * L ^ m + 1) := by ring
      _ ≤ L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) :=
        Nat.mul_le_mul_left _ hh
  have h4c : 4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m := by
    calc 4 * L ^ (j + 1) < L ^ (j + 1) * 13 := by linarith only [ha1]
      _ ≤ L ^ (j + 1) * L ^ m := Nat.mul_le_mul_left _ hb13
  have hM0 : M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, mul_comm M₀]
    exact mul_le_mul_of_nonneg_left (by rw [Nat.cast_pow]; exact hM0m) (Nat.cast_nonneg _)
  have hrs : 𝒮 ≤ responseScaleConst CF γF := by
    unfold responseScaleConst
    have h1 : (1 : ℝ) ≤ (24 / γF) ^ 3 := one_le_pow₀ ((one_le_div hγF).2 hγF24)
    calc 𝒮 ≤ CF := hCF
      _ = CF * 1 := (mul_one _).symm
      _ ≤ CF * (24 / γF) ^ 3 := mul_le_mul_of_nonneg_left h1 hCF0
  have h226 : 226 * 𝒮 ^ 2 ≤ terminalCalibConst (max C 0) γP CF γF ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h𝒮) hrs 2)
      (by norm_num)).trans (responseConst_le_sq_terminalCalibConst _ _ hCF0 hγF)
  have hκ0 : decay₀ ≤ κd := by linarith only [hκd1, decay₀_nonneg]
  -- the weight
  obtain ⟨wt, hwt⟩ : ∃ wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
      (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ, ∀ g, wt g =
        (terminalCalibConst (max C 0) γP CF γF)⁻¹ *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-(1 / 4) + ε) :=
    ⟨fun _ ↦ _, fun _ ↦ rfl⟩
  have : Fact (∀ g, 0 < wt g) := ⟨fun g ↦ by
    rw [hwt g]
    exact mul_pos (inv_pos.2 (zero_lt_one.trans_le hC1)) (Real.rpow_pos_of_pos he0 _)⟩
  exact H' (CP := max C 0) (γP := γP) (le_max_right _ _) hγP
    (fun n N _ _ _ z' ν y μ ↦ (hLanC n N z' ν y μ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (inv_nonneg.2 (Nat.cast_nonneg _))) (Real.exp_pos _).le))
    hCF0 hγF 2 T K vK mbar orderedFluctuationConstant (by rw [← hj]; exact hc) h15 le_rfl hscale
    h31 hT hK hcX hp0 hmbar (by rw [← hj]; exact hstop'.trans (min_le_left _ _)) 𝔓 h𝔓 j hj P hP0
    (by rw [Real.rpow_natCast]; exact hPle) (L * chamberFlowSide L m T K (j + 1)) orderedKZero
    orderedFluctuationConstant wt hδ1 hδ2 (by ring) (dvd_mul_right _ _)
    (by rw [Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos L) _)]; exact hL.pow) h3c h4c hM0 h226
    hcK0 hcfl0
    (mul_inv_blockPenaltyCoeff_add_inv_le_of_one_sub_inv hL1 (Nat.succ_le_succ (Nat.zero_le j))
      hμe c1) c2 c3
    (fun y ↦ (Polymer.sum_exp_neg_mul_size_le y _ (fun _ hX ↦ ⟨(Finset.mem_filter.1 hX).2,
      mem_connectedPolymers.1 (Finset.mem_filter.1 hX).1⟩) hκ0).trans_eq hck) hwt θ A hA hmean

/-- **`Y_*(A + c_θ) = R_θ (1 + vrem)` and `Y_*(A + c_θ) > 0` at the stop of the tuned trajectory,
with no numerical premise, at `ρ = 1/2`** (the value QED3.tex 31a47c5 l.949–950 fixes for the
continuum theorem): the instance `ρ = 1/2` of
`exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet_wilson`, with its
weaker-than-print items. -/
theorem exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      (∃ δ : ℂ, berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j +
        1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 (towerDensity L bE (1 / 2)
        (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
        (depthMass L mbar K) (((chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 2).2 : ℝ)
        : ℂ) (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 2).1 j (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K -
        (j + 1))) * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))) =
        ((((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T
        K (j + 1))))) chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (fun ν ↦ ((θ ν +
        Real.pi : ℝ) : ℂ))).det.re / (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * (L * (L ^
        m * chamberFlowSide L m T K (j + 1))))) chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^
        (j + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) * (1 + δ) ∧ ‖δ‖ ≤ 1 / 2 * Real.exp
        (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε)) ∧
      0 < berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 (towerDensity L bE (1 / 2) (Real.exp
        (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L
        mbar K) (((chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 2).2 : ℝ) : ℂ)
        (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 2).1 j (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K -
        (j + 1))) * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))) ∧
      ∃ Z : ℝ, 0 < Z ∧ ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) (L * (L ^ m * chamberFlowSide L m
        T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0), (∑ i,
        bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K
        (j + 1))) (j + 1))) chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) (towerSeamLinkField L (j +
        1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (Real.exp (-depthLogCharge L vK K)) (fun
        _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A +
        fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) * ((L * (L ^ m * chamberFlowSide L
        m T K (j + 1)) : ℕ) : ℝ)))) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) z ⟨i, l⟩)) i + (((depthMass L mbar K) +
        (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 2).1 : ℝ) : ℂ) • 1).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = (Z : ℂ) :=
  exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet_wilson
    (ρ := 1 / 2) (by norm_num) (by norm_num) hα0 hα1

/-- **A datum at which the hypotheses of
`exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet` after its
charge ceiling hold** (a WITNESS): for every value of its constants `C_P`, `γ_P`, `𝒮 ≥ 1` and
of the ceiling `ē > 0`, every `L ≥ 2`, cube exponent `m` and `0 < ε ≤ 1/200`: the calibrated
fermion constant `C^F = fermionCalibConst L 𝒮 0 L^m ≥ 𝒮` at `γ^F = 1`, a ceiling `e'` of the
terminal ceiling set at `C_Σ = 0`, `γ_Σ = 1` (`exists_min_mem_terminalCeilingSet`, lowered to
`ē` by `terminalCeilingSet_downward`), `v_K = -log e'`, the top side `T = m + i_0`, the cutoff
`K = s_* + 1` and `m̄ = 1`. It does not show that the constants are those of the statement
(they are free here), nor the conditions on `L`, `κ_d`, `α` and the basis. -/
theorem exists_stopDatum_mem_terminalCeilingSet (CP γP : ℝ) {𝒮 ē ε : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hē : 0 < ē) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) {L : ℕ} (hL : 2 ≤ L) (m : ℕ) :
    ∃ (CF γF : ℝ) (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ),
      𝒮 ≤ CF ∧ 0 < γF ∧ γF ≤ 24 ∧ 0 ≤ CSigma ∧ 0 ≤ gammaSigma ∧
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma ∧
      Real.exp (-vK) ≤ e' ∧ depthSizeIndex L m 2 T vK 0 ≤ 0 ∧ stopDepth L m 2 T vK < K ∧
      0 < mbar ∧ Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨V₁, -, hmem⟩ := exists_min_mem_terminalCeilingSet (ε := ε) (L := L)
    (M := (L : ℝ) ^ m) (γF := 1) (eBar0 := 1 / 3) hε
    (hεbar.trans (by unfold orderedEpsilon; norm_num)) hL (one_le_pow₀ hL1) 𝒮 0 CP γP one_pos
    orderedKZero 0 (gammaSigma := 1) one_pos (by norm_num)
  have hx0 : 0 < min (min (1 / 3 : ℝ) (min (1 / 3) (Real.exp (-V₁)))) ē :=
    lt_min hmem.1 hē
  obtain ⟨x, hx, hxmem, hxē⟩ : ∃ x : ℝ, 0 < x ∧
      x ∈ terminalCeilingSet (1 / 3) ε L ((L : ℝ) ^ m)
        (terminalCalibConst CP γP (fermionCalibConst L 𝒮 0 ((L : ℝ) ^ m)) 1) orderedKZero 0 1 ∧
      x ≤ ē :=
    ⟨_, hx0, terminalCeilingSet_downward hmem hx0 (min_le_left _ _), min_le_right _ _⟩
  have hexp : Real.exp (-(-Real.log x)) = x := by rw [neg_neg, Real.exp_log hx]
  have he1 : (1 : ℝ) ≤ 608 * Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨fermionCalibConst L 𝒮 0 ((L : ℝ) ^ m), 1, m + depthSizeExp L 2 (-Real.log x) 0,
    stopDepth L m 2 (m + depthSizeExp L 2 (-Real.log x) 0) (-Real.log x) + 1, -Real.log x, 1,
    1 / 3, 0, 1, x, ?_, one_pos, by norm_num, le_rfl, zero_le_one, hxmem, hexp.le, ?_,
    Nat.lt_succ_self _, one_pos, ?_⟩
  · calc 𝒮 = 1 * 𝒮 := (one_mul _).symm
      _ ≤ 608 * Real.exp 1 * 𝒮 := mul_le_mul_of_nonneg_right he1 (zero_le_one.trans h𝒮)
      _ ≤ fermionCalibConst L 𝒮 0 ((L : ℝ) ^ m) := mul_le_fermionCalibConst L 𝒮 0 _
  · simp only [depthSizeIndex]
    omega
  · refine le_trans (Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge (by omega) _))) ?_
    rw [hexp]
    exact hxē

end AbelianGauge

/-- info:
'AbelianGauge.exists_stopDatum_mem_terminalCeilingSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_stopDatum_mem_terminalCeilingSet

/-- info:
'AbelianGauge.exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet

/-- info:
'AbelianGauge.exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet_wilson'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet_wilson
