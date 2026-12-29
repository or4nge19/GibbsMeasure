/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeInputsLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopJetConditions
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopComplementConditions
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceCompensatedMGFCellBox
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalReferenceRemainder

/-!
# The closed conditions of the reference-root frame at the top tuned pair, at the leaf's data

QED3.tex 31a47c5 prop:interacting-positive-threshold (l.19458–19470, proof l.19476–19598) at the
data of the leaf reduction (eq:rgfl-physical-scales l.13338–13342, eq:rgfl-reference-stop
l.13484–13491): below one charge ceiling, chosen after the block exponent, the mass, the probe's
support radius and derivative bound and the constants of the frame, the closed conditions of the
reference-root frame at the top tuned pair hold together at the frame's choices: the regime and
scale conditions, the level and side data, the cell fit, the stop charge and mesh, the response
smallness, the complement conditions of eq:interacting-complement-constants (l.19052–19062) and
the jet conditions of eq:interacting-jet-conditions (l.19073–19078) with `ν = λ_L`.

* `exists_chargeCeiling_topPairFrame_closedConditions_leafData`
* `exists_leafData_probeBall_witness`: a probe and a leaf datum meeting the premises of the
  statements at the leaf's data together, below every charge ceiling.

## References

* QED3.tex 31a47c5: l.13338–13342, l.13484–13491, l.17147, l.19052–19078, l.19335–19337,
  l.19458–19598.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCochain
open scoped Real ContDiff

namespace AbelianGauge

open Extraction Polymer

/-- WEAKER THAN THE PRINT, said first: a statement at the data level; the constants `𝒮`, `C_d`,
`C_W`, `ϑ_0` of the frame and its ceiling `ē` are binders fixed before the ceiling (the frame
fixes them); `0 < ϑ_0`; the conditions that are immediate at the choices (`r_f = 2`, `c_f = c_fl`,
`p₀ = 9 ≥ 1`, `0 ≤ r`, `0 < B`, `h > 0`, `e > 0`, `D_β = 2r + 4`, `C₀ = 1`, `𝐃 = 48 B² D_β³`,
`s = 1/2`, `0 < q_0`) and the equational premises (`k₀`, `q`, `α_χ`, `C_d`, `ĉ`, `C_β`, `R_sf`,
`L_c`, `Φ`) are not repeated here.
**The closed conditions of the reference-root frame at the top tuned pair, at the leaf's data**
(QED3.tex 31a47c5 prop:interacting-positive-threshold l.19458–19470 with its proof l.19476–19598:
the threshold scales eq:interacting-threshold-scales l.19481–19495, the complement constants
eq:interacting-complement-constants l.19052–19062, the jet conditions eq:interacting-jet-conditions
l.19073–19078 and `λ_L ≤ κ̄_1^s` of thm:interacting-reference-error l.19335–19337; the cell box `{0,
…, 2L-1}³` of l.17147), a THEOREM: no premise is another statement's conclusion. For odd `L` with
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16`, eventually in `m`, for every `0 < m̄ ≤ 1`, `r ≥ 0`, `B > 0`,
`𝒮`, `C_d ≥ 0`, `C_W ≥ 0`, `ϑ_0 > 0`, `ē > 0` and the full cell box `F` there is a ceiling `e₀ > 0`
such that for every charge `0 < e ≤ e₀` and every leaf datum, at the stop `k₀ + 1 = k_*` with `η =
L^{-N}`, `h = L^{⌊log_L m̄⁻¹⌋}`, `e_* = e^{-v_*}`, `v_* = v̂_{K-k_*}`, `μ_* = L^{k_*} μ̂_K`, `C_β =
2√h (1 + h + 3h²) B`, `t_x = e_*^{3ε̄}/(1 + √h C_β)`, the print's `t_2 = e min{N_*^{-1/2}, C_β⁻¹,
(2√(N_* 𝐃))⁻¹}`, `p_* = v_*^{19}`, `κ̄_1 = 6 e_*^{1/4-9ε̄}`: the regime (`(c_fl + 2) e_*^{ε̄} ≤ (1 -
L^{-ε̄/2})/16`, `v_K ≥ 15`, the scale condition, `v_K² > 31L + 16`, `𝔫_0 ≤ 0`, `s_* < K`, `e_* ≤
ē`), the level data and side bounds, the mesh, the cell fit and the torus, the cell box, the stop
charge and mesh, the mass and response conditions (with `D_β`), `28 ≤ 9 v_*^8`, `1 ≤ p_* ≤
v_*^{19}`, the four `t_2` conditions, `ϖ_0 ≤ 1/4`, `λ_L ≤ κ̄_1^{1/2}`, the reference torus and
weights, `0 ≤ κ̄_1`, `2 M_1 ≤ κ̄_1` at `M_1 = 3 e_*^{1/4-9ε̄}`, `κ̄_1 ≤ 1`, `2 ϖ'_sep ≤ κ̄_1^{N_*}`,
`N_* κ̄_1^{1/2} ≤ 1/2` and `N_* ≥ 2`, in the tokens of the frame
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog`. Proof:
`exists_chargeCeiling_leafData_regime`, `stopConditions_stopLevel_of_mem_terminalCeilingSet`,
`exists_chargeCeiling_stopSmallness_referenceStop` (at `p₀ = 9`),
`exists_chargeCeiling_jetConditions_referenceStop` and
`exists_chargeCeiling_complementConditions_referenceStop` (at `N_* = (2L)³`, `p = 19`) below one
ceiling; the level data (`chamberFlowSide_data_of_stopDepth_lt`, `stopLevel_scales_of_three_le`), `ℓ
≥ v_K` (`le_natCast_of_mul_eq_pow_depthSizeExp`) and the cell box
(`exists_equiv_referenceCellBox_ofReal_referenceCompensatedMGF_comp_symm_eq`). -/
theorem exists_chargeCeiling_topPairFrame_closedConditions_leafData {L : ℕ} [NeZero L]
    (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16) :
    ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ r B : ℝ, 0 ≤ r → 0 < B →
    ∀ 𝒮 Cd CW ϑ₀ ē : ℝ, 0 ≤ Cd → 0 ≤ CW → 0 < ϑ₀ → 0 < ē →
    ∀ F : Finset (Fin 3 → ℕ), F = Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (2 * L)) →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ (vK : ℝ) (Tr N K ℓ : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m 2 Tr K vK →
    let η : ℝ := (L : ℝ) ^ (-(N : ℤ))
    let h : ℝ := ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)
    let qs : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))
    let vt : ℝ := depthLogCharge L vK (K - (k₀ + 1))
    let μm : ℝ := (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K
    let Cβ : ℝ := 2 * √h * (1 + h + 3 * h ^ 2) * B
    let pβ : ℝ := ((2 * r + 4) / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let tx : ℝ := qs ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
    let Nt : ℝ := ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ)
    let rs : ℝ := ((L * chamberFlowSide L m Tr K (k₀ + 1) : ℕ) : ℝ)
    let Dj : ℝ := 48 * B ^ 2 * (2 * r + 4) ^ 3
    let t₂ : ℝ := e * min (√(Fintype.card ↥F : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(Fintype.card ↥F * Dj))⁻¹)
    let ϖ₀ : ℝ := 18 * Nt ^ 3 * Real.exp (-vt ^ 9 / 2) +
      6 * Nt ^ 3 * Real.exp (-(vt ^ 19 - 1) ^ 2 / (2 * 1 ^ 2))
    let κ₁ : ℝ := 6 * qs ^ (1 / 4 - 9 * orderedEpsilon)
    (orderedFluctuationConstant + 2) *
        Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 Tr K vK)) ^ orderedEpsilon ≤
      (1 - (L : ℝ) ^ (-orderedEpsilon / 2)) / 16 ∧
    15 ≤ vK ∧ (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L) ∧
    (31 * L + 16 : ℝ) < vK ^ 2 ∧ depthSizeIndex L m 2 Tr vK 0 ≤ 0 ∧
    stopDepth L m 2 Tr vK < K ∧
    Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 Tr K vK)) ≤ ē ∧
    (∀ j, j < k₀ + 1 → j + 1 ≤ K ∧ m + 2 ≤ Tr + (K - (j + 1))) ∧
    2 ≤ chamberFlowSide L m Tr K (k₀ + 1) ∧ 31 * (L : ℝ) + 16 < rs ∧
    (∀ j ≤ k₀ + 1, (L : ℝ) ^ j * depthMass L mbar K ≤ 1) ∧
    0 < η ∧ η ≤ 1 ∧
    2 * (r + 3 * η / 2 + η) <
      ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) : ℕ) : ℝ) * η ∧
    L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) = L * (ℓ * L ^ N) ∧
    (∀ c ∈ F, ∀ μ, c μ < 2 * L) ∧
    qs ≤ 1 ∧ qs = e * √(η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) ∧
    (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) ∧
    0 < μm ∧
    2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * qs ^ (2 * orderedEpsilon) ≤ 1 / 2 ∧
    48 * qs ^ (2 * orderedEpsilon) ≤ μm ∧
    2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * (2 * r + 4) ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
          8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * qs ^ (4 * orderedEpsilon) +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ * Real.exp (-rs) +
        16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * pβ * qs ^ (2 * orderedEpsilon) ≤
      1 / 4 ∧
    28 ≤ ((9 : ℕ) : ℝ) * vt ^ (9 - 1) ∧ 1 ≤ vt ^ 19 ∧ vt ^ 19 ≤ vt ^ ((19 : ℕ) : ℝ) ∧
    0 < t₂ ∧ 8 * (Fintype.card ↥F : ℝ) * t₂ ≤ tx ∧ (Fintype.card ↥F : ℝ) * t₂ ^ 2 ≤ e ^ 2 ∧
    4 * (Fintype.card ↥F : ℝ) * Dj * t₂ ^ 2 ≤ e ^ 2 ∧ ϖ₀ ≤ 1 / 4 ∧
    ((√ϖ₀ * Real.exp (Dj / 2)) ^ (1 / 3 : ℝ) * (2 + Real.exp (Dj / 2)) ^ (2 / 3 : ℝ)) ^
        (1 / Fintype.card ↥F : ℝ) * 5 * (2 * Fintype.card ↥F * (tx / 4) / t₂) ^ 4 ≤
      κ₁ ^ (1 / 2 : ℝ) ∧
    2 ≤ L * (ℓ * L ^ N) ∧ (∀ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i ≠ 0) ∧
    0 ≤ (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) 0 ∧
    0 ≤ (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3) ∧
    0 ≤ κ₁ ∧ 2 * (3 * qs ^ (1 / 4 - 9 * orderedEpsilon)) ≤ κ₁ ∧ κ₁ ≤ 1 ∧
    2 * (2 ^ Fintype.card ↥F * CW * pβ *
        Real.exp (-ϑ₀ * (((L ^ m : ℕ) : ℝ) * rs / (8 * L) - 4 * ((L ^ m : ℕ) : ℝ) - 7))) ≤
      κ₁ ^ Fintype.card ↥F ∧
    (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - 1 / 2 : ℝ) ≤ 1 / 2 ∧ 2 ≤ Fintype.card ↥F := by
  obtain ⟨hL8, -, hL2, -⟩ := leafData_flowParameters hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm2
  intro mbar hmbar hmbar1 r B hr hB 𝒮 Cd CW ϑ₀ ē hCd hCW hϑ₀ hē F hF
  obtain ⟨hFc, -, hF2, -⟩ :=
    exists_equiv_referenceCellBox_ofReal_referenceCompensatedMGF_comp_symm_eq hL hF
  have hh : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 hh
  have hc₀ : (0 : ℝ) ≤ count₀ := by
    rw [Polymer.count₀_eq]
    positivity
  have hCβ0 : 0 < 2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
      (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
        3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * B := by positivity
  have hDj : (0 : ℝ) < 48 * B ^ 2 * (2 * r + 4) ^ 3 := by positivity
  have hN1 : 1 ≤ Fintype.card ↥F := by omega
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  obtain ⟨ec, hec, -, hecS, -⟩ := exists_chargeCeiling_stopConditions_reference_top hε0 le_rfl
    hL2 m (le_refl (1 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) one_pos
  obtain ⟨es, hes, S⟩ := exists_chargeCeiling_stopSmallness_referenceStop hL1 hε0
    (by norm_num [orderedEpsilon]) 𝒮 Cd count₀
    (2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) * (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
      3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * B) (2 * r + 4) hCd hc₀ (by linarith)
    hh m (r := 2) (p₀ := 9) (by norm_num) (by norm_num)
  obtain ⟨ej, hej, J⟩ := exists_chargeCeiling_jetConditions_referenceStop hL1
    (by norm_num [orderedEpsilon] : orderedEpsilon < 1 / 36) hh m (r := 2) le_rfl
    (Fintype.card ↥F) (s := 1 / 2) (by norm_num) (by norm_num) hCW hϑ₀
    (by linarith : (0 : ℝ) ≤ 2 * r + 4)
  obtain ⟨ecc, hecc, C⟩ := exists_chargeCeiling_complementConditions_referenceStop hL1 hε0
    (by norm_num [orderedEpsilon]) hh m (r := 2) (p₀ := 9) (by norm_num) (by norm_num)
    (ps := ((19 : ℕ) : ℝ)) (by norm_num) (C₀ := 1) le_rfl hN1 hCβ0 hDj (s := 1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨min (min eb (min ec (min ē (Real.exp (-(2 * r + 6))))) /
    √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) (min es (min ej ecc)),
    lt_min (div_pos (lt_min heb (lt_min hec (lt_min hē (Real.exp_pos _)))) hsh)
      (lt_min hes (lt_min hej hecc)), ?_⟩
  intro e he he₀ vK Tr N K ℓ hvK hTr hℓ hKN hK3 k₀ hk₀
  have hc : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤
      min eb (min ec (min ē (Real.exp (-(2 * r + 6))))) :=
    (le_div_iff₀ hsh).1 (he₀.trans (min_le_left _ _))
  have hceb := hc.trans (min_le_left _ _)
  have hcec := (hc.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcē := ((hc.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcr := ((hc.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hes' : e ≤ es := (he₀.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hej' : e ≤ ej :=
    ((he₀.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hecc' : e ≤ ecc :=
    ((he₀.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨hv15, hscale, h31, hT0, hsK, -, hexp⟩ := R mbar e vK Tr K hmbar he hceb hvK hTr hK3
  have hexpv : Real.exp (-vK) = e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hvK, neg_neg, Real.exp_log (mul_pos he hsh)]
  have A1 := (stopConditions_stopLevel_of_mem_terminalCeilingSet hecS (hexpv.trans_le hcec) hT0
    hsK hmbar zero_le_one le_rfl le_rfl zero_le_one hk₀).2.2.2.2.2.2.2
  have A11 : Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 Tr K vK)) ≤ ē :=
    (hexp _).trans hcē
  have hLN : (L : ℝ) ^ (-(N : ℤ)) * (L : ℝ) ^ N = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hL0.ne')]
  have hη : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ K : ℕ) : ℝ) =
      ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hKN]
    simp only [Nat.cast_pow]
    rw [pow_add, ← mul_assoc, hLN, one_mul]
  obtain ⟨-, ha, hcharge, hcharge1, hB0, hf3, hf4, h28⟩ :=
    S e he hes' vK hvK Tr K hTr hK3 mbar _ hmbar hη
  obtain ⟨j0, j1, j2, j3, j4⟩ := J e he hej' vK hvK Tr K hTr hK3 _ hη
  obtain ⟨⟨t1, t2, t3, t4⟩, Cp⟩ := C e he hecc' vK hvK Tr K hTr hK3 _ hη
  have hvK0 : 0 < vK := by linarith
  have hvK1 : 1 ≤ vK := by linarith
  obtain ⟨-, hkK, hlev, hside⟩ :=
    chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT0 hsK
  obtain ⟨-, -, -, ⟨hKs, hN, -, hsep, -⟩, -, hup⟩ :=
    stopLevel_scales_of_three_le hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  rw [← hk₀] at ha hcharge hcharge1 hB0 hf3 hf4 h28 j0 j1 j2 j3 j4 t2 Cp
  rw [← hk₀] at hkK hlev hside hKs hN hsep hup
  have hd1 : L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) =
      L * (ℓ * L ^ N) := by
    rw [hN, ← pow_add, ← mul_assoc, hℓ, ← pow_add]
    congr 1
    omega
  have hb2 : 2 ≤ chamberFlowSide L m Tr K (k₀ + 1) := by
    have := (hside (k₀ + 1) le_rfl).2
    omega
  have h2v : vK ≤ depthLogCharge L vK (K - (k₀ + 1)) := le_depthLogCharge hL1.le _
  have hb3 : 31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m Tr K (k₀ + 1) : ℕ) : ℝ) := by
    have hcast : ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ) =
        (L : ℝ) ^ m * ((L * chamberFlowSide L m Tr K (k₀ + 1) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast] at hsep
    have h1 := le_of_mul_le_mul_left hsep (pow_pos hL0 m)
    have h3 : vK ^ 2 ≤ depthLogCharge L vK (K - (k₀ + 1)) ^ 2 := pow_le_pow_left₀ hvK0.le h2v 2
    linarith
  have hb4 : ∀ j ≤ k₀ + 1, (L : ℝ) ^ j * depthMass L mbar K ≤ 1 := fun j hj ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1r hj) (depthMass_pos hL1 hmbar K).le).trans
      hup
  have hη0 : 0 < (L : ℝ) ^ (-(N : ℤ)) := zpow_pos hL0 _
  have hη1 : (L : ℝ) ^ (-(N : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hL1r (by simp)
  have hℓv : vK ≤ ℓ := le_natCast_of_mul_eq_pow_depthSizeExp hL1 hm2 hvK1 hTr hℓ
  have hvr : 2 * r + 6 ≤ vK := by
    have h2 := Real.log_le_log (mul_pos he hsh) hcr
    rw [Real.log_exp] at h2
    rw [hvK]
    linarith
  have hc9 : 2 * (r + 3 * (L : ℝ) ^ (-(N : ℤ)) / 2 + (L : ℝ) ^ (-(N : ℤ))) <
      ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) : ℕ) : ℝ) *
        (L : ℝ) ^ (-(N : ℤ)) := by
    rw [hd1]
    have hp : ((L * (ℓ * L ^ N) : ℕ) : ℝ) * (L : ℝ) ^ (-(N : ℤ)) = (L : ℝ) * ℓ := by
      push_cast
      linear_combination ((L : ℝ) * ℓ) * hLN
    rw [hp]
    have hLℓ : (ℓ : ℝ) ≤ L * ℓ := le_mul_of_one_le_left (Nat.cast_nonneg _) hL1r
    linarith
  have hμ : 0 < (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K :=
    mul_pos (pow_pos hL0 _) (depthMass_pos hL1 hmbar K)
  have hvt1 : 1 ≤ depthLogCharge L vK (K - (k₀ + 1)) := hvK1.trans h2v
  have hpt := Cp (depthLogCharge L vK (K - (k₀ + 1)) ^ 19) (Real.rpow_natCast _ 19).le
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hX : 1 ≤ ℓ * L ^ N := by
    have := Nat.mul_le_mul hℓ1 (Nat.one_le_pow N L (by omega))
    simpa using this
  have hnR : 2 ≤ L * (ℓ * L ^ N) :=
    calc 2 ≤ L := hL2
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * (ℓ * L ^ N) := Nat.mul_le_mul_left L hX
  exact ⟨A1, hv15, hscale, h31, hT0, hsK, A11, hlev, hb2, hb3, hb4, hη0, hη1, hc9, hd1, hFc,
    hcharge1, hcharge, ha, hμ, hf3, hf4, hB0, h28, one_le_pow₀ hvt1, (Real.rpow_natCast _ 19).ge,
    t1, t2, t3, t4, hpt.1, hpt.2, hnR, fun i ↦ (AffineSignedPerm.standardWeights_pos i).ne',
    (AffineSignedPerm.standardWeights_pos 0).le, (AffineSignedPerm.standardWeights_pos _).le, j0,
    j1, j2, j3, j4, hF2⟩

/-- **A probe and a leaf datum meeting the premises of the statements at the leaf's data, below
every charge ceiling** (a witness at non-constant data for
`exists_chargeCeiling_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog_leafData`,
`exists_chargeCeiling_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_leafData` and
`exists_chargeCeiling_topPairFrame_closedConditions_leafData`; QED3.tex 31a47c5 l.13338–13342,
l.13484–13491, l.17134–17142): for `L ≥ 13`, every block exponent `m ≥ 2`, every
`0 < m̄ ≤ 1` and every ceiling `e₀ > 0`, the two-form `β` with `β_{01} = φ`, `β_{10} = -φ`
(`φ` the smooth bump at `0` with radii `1/2` and `1`, `β_{01}(0) = 1`) is smooth, supported in the
closed unit ball and has first and second partial derivatives bounded by some `B > 0`; and there
are a charge `0 < e ≤ e₀`, `v_K = -log(e√h)`, a reference side `T_r + 1 = m + i_0`, a spacing `ℓ`
with `L ℓ = L^{T_r + ⌊log_L m̄⁻¹⌋}`, `N = 3`, `K = N + ⌊log_L m̄⁻¹⌋ ≥ 3`, a stop `k₀ + 1 = k_*`
and a lattice point `x` whose ball `B(ηx, 3)` lies in `[pη/16, 7pη/16]³`. The datum moves with the
ceiling. SAID FIRST, what it does not show: the equational premises (`q`, `α_χ`, `ĉ₀`) hold by
their definitions and are not displayed. Proof: `exists_chargeCeiling_leafData_regime` below
`min e₀ (min e_b e^{-30}/√h)`; `ℓ ≥ v_K ≥ 30` (`le_natCast_of_mul_eq_pow_depthSizeExp`);
`exists_latticePoint_cellFit_and_admitted` at `r = 1`; `exists_abs_partialDeriv_le`,
`exists_abs_partialDeriv_partialDeriv_le`. -/
theorem exists_leafData_probeBall_witness {L : ℕ} [NeZero L] (hL13 : 13 ≤ L) {m : ℕ}
    (hm : 2 ≤ m) {mbar : ℝ} (hmbar : 0 < mbar) {e₀ : ℝ} (he₀ : 0 < e₀) :
    ∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (B : ℝ), 0 < B ∧ (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) ∧
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - 0‖ ≤ 1) ∧ (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) ∧
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) ∧ β 0 1 0 = 1 ∧
    ∃ (e vK : ℝ) (Tr N K ℓ k₀ : ℕ) (x : ProbeLattice), 0 < e ∧ e ≤ e₀ ∧
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) ∧
      Tr + 1 = m + depthSizeExp L 2 vK 0 ∧ L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) ∧
      K = N + (Int.log L mbar⁻¹).toNat ∧ 3 ≤ K ∧ k₀ + 1 = stopLevel L m 2 Tr K vK ∧
      ∀ y : ProbeSpace,
        ‖y - ((0 : ProbeSpace) + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ 1 + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8 := by
  have hL1 : 1 < L := by omega
  have hL2 : 2 ≤ L := by omega
  let φ : ContDiffBump (0 : ProbeSpace) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  have hφs : ∀ y, φ y ≠ 0 → ‖y - 0‖ ≤ 1 := fun y hy ↦ by
    have h1 : y ∈ Function.support φ := hy
    rw [φ.support_eq, Metric.mem_ball, dist_eq_norm] at h1
    exact h1.le
  have h₀ : ∀ μ ν : Fin 3, ContDiff ℝ ∞ ((fun μ ν ↦ if μ = 0 ∧ ν = 1 then ⇑φ else
      if μ = 1 ∧ ν = 0 then -⇑φ else 0 : Fin 3 → Fin 3 → ProbeSpace → ℝ) μ ν) ∧
      HasCompactSupport ((fun μ ν ↦ if μ = 0 ∧ ν = 1 then ⇑φ else
      if μ = 1 ∧ ν = 0 then -⇑φ else 0 : Fin 3 → Fin 3 → ProbeSpace → ℝ) μ ν) := by
    intro μ ν
    dsimp only
    split_ifs
    · exact ⟨φ.contDiff, φ.hasCompactSupport⟩
    · exact ⟨φ.contDiff.neg, φ.hasCompactSupport.neg⟩
    · exact ⟨contDiff_const, HasCompactSupport.zero⟩
  obtain ⟨B₁, hB₁⟩ := exists_abs_partialDeriv_le h₀
  obtain ⟨B₂, hB₂⟩ := exists_abs_partialDeriv_partialDeriv_le h₀
  refine ⟨fun μ ν ↦ if μ = 0 ∧ ν = 1 then ⇑φ else if μ = 1 ∧ ν = 0 then -⇑φ else 0,
    max (max B₁ B₂) 1, lt_max_of_lt_right one_pos, fun μ ν ↦ (h₀ μ ν).1,
    fun μ ν y hy ↦ ?_, fun i μ ν y ↦ (hB₁ i μ ν y).trans ((le_max_left _ _).trans
      (le_max_left _ _)), fun i i' μ ν y ↦ (hB₂ i i' μ ν y).trans ((le_max_right _ _).trans
      (le_max_left _ _)), by simp [hφ0], ?_⟩
  · dsimp only at hy
    split_ifs at hy with h1 h2
    · exact hφs y hy
    · exact hφs y fun h ↦ hy (by simp [h])
    · exact (hy rfl).elim
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  have hh : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 hh
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min e₀ (min eb (Real.exp (-30)) /
      √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]
    exact lt_min he₀ (div_pos (lt_min heb (Real.exp_pos _)) hsh)
  have hce : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ min eb (Real.exp (-30)) := by
    refine (le_div_iff₀ hsh).1 ?_
    rw [he]
    exact min_le_right _ _
  obtain ⟨vK, hvK⟩ : ∃ vK : ℝ, vK = -Real.log (e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) :=
    ⟨_, rfl⟩
  have hv30 : 30 ≤ vK := by
    have h2 := Real.log_le_log (mul_pos he0 hsh) (hce.trans (min_le_right _ _))
    rw [Real.log_exp] at h2
    rw [hvK]
    linarith
  have hi : 0 < depthSizeExp L 2 vK 0 := by
    unfold depthSizeExp
    rw [depthLogCharge_zero]
    refine Nat.clog_pos hL1 (Nat.lt_ceil.2 ?_)
    have h2 : (2 : ℝ) ≤ vK ^ 2 := by nlinarith
    push_cast
    linarith
  obtain ⟨Tr, hTr⟩ : ∃ Tr : ℕ, Tr + 1 = m + depthSizeExp L 2 vK 0 :=
    ⟨m + depthSizeExp L 2 vK 0 - 1, by omega⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) :=
    ⟨L ^ (Tr + (Int.log L mbar⁻¹).toNat - 1), by rw [← pow_succ']; congr 1; omega⟩
  have hK3 : 3 ≤ 3 + (Int.log L mbar⁻¹).toNat := Nat.le_add_right _ _
  obtain ⟨-, -, -, -, -, hk1, -⟩ := R mbar e vK Tr (3 + (Int.log L mbar⁻¹).toNat) hmbar he0
    (hce.trans (min_le_left _ _)) hvK hTr hK3
  have hℓv : vK ≤ ℓ := le_natCast_of_mul_eq_pow_depthSizeExp hL1 hm (by linarith) hTr hℓ
  obtain ⟨x, -, hx⟩ := exists_latticePoint_cellFit_and_admitted (L := L) (ℓ := ℓ) 3
    (r := 1) zero_le_one (by linarith)
  exact ⟨e, vK, Tr, 3, 3 + (Int.log L mbar⁻¹).toNat, ℓ,
    stopLevel L m 2 Tr (3 + (Int.log L mbar⁻¹).toNat) vK - 1, x, he0,
    by rw [he]; exact min_le_left _ _, hvK, hTr, hℓ, rfl, hK3, Nat.sub_add_cancel hk1, hx⟩

end AbelianGauge

/-- info:
'AbelianGauge.exists_chargeCeiling_topPairFrame_closedConditions_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_topPairFrame_closedConditions_leafData

/-- info: 'AbelianGauge.exists_leafData_probeBall_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_leafData_probeBall_witness
