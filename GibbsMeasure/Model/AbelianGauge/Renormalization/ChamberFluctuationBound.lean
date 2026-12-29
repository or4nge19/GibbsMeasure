/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CouplingLipschitz

/-!
# The bound on the local terms of the fluctuation step, exported at every decay rate

[NL1, eq:rgnl-F-bound] (QED3.tex 31a47c5 l.11823–11824, in prop:rgnl-finite-bounds
l.11816–11827, with `a₂ = κ - 2κ₀ - 2` and `H_cl = 36 c_X² K_pol² e^{1/4-5ε}` at l.11780–11782):
`‖F(Y)‖_{(h/4; w_W)} ≤ H_cl exp(-a₂ d_M(Y))` for the local terms `F(z, Y)` of the fluctuation
integral at every box point `z`. On the carrier this bound is
`weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le` (PhotonDomainPreservation),
a reduction to the FBM1 bounds, the photon box bound and the domains, and it is discharged at the
chain constants only inside the proof of
`exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le` (CouplingLipschitz),
as the premise `hFb` of the holomorphy of `E_k^#`. This file exports it as a clause of the chain
(the premise `hFb` of `fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm`),
for EVERY decay rate `κ_d` of the window:

* `AbelianGauge.exists_pow_chargeCeiling_activityNorm_conditions_of_rate`: the hypotheses of the
  constants theorem hold, after `L` and the six constants, for every rate `κ_d` (the merged
  `exists_pow_chargeCeiling_activityNorm_conditions` fixes `κ_d = 9 κ₀ + 7`); only the threshold
  of `M` and the charge ceiling depend on `κ_d`.
* `AbelianGauge.exists_constants_weightedCoeffNorm_chamberFiniteActivity_le`: at the constants of
  `exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le` and under its
  hypotheses, the bound on the local terms at every box point, for the generic incoming datum and
  at NLM1's data (the clause `hFb`, which the merged theorem uses inside its proof only).
* `AbelianGauge.exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le`,
  `AbelianGauge.exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_torusBlocks`: the
  same clauses, with the charge condition `c_S e^{1/4-5ε} ≤ 1`, at the ordered constants and at the
  torus blocks, for EVERY decay rate `κ_d` of the window (the twins of the merged ordered and
  torus-block theorems, which fix one rate).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian ZMod

section Rate

open Filter Topology Polymer

/-- **The hypotheses of the constants theorem at every decay rate** (the twin of
`exists_pow_chargeCeiling_activityNorm_conditions` with the rate free, in the order of
prop:ordered-constants, QED3.tex:20899–20923, 21138–21149 at 31a47c5). For odd `L > 1` and the
constants `(ϑ, C, C_V, C_C, C_P, γ_P)` of
`exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le`, for EVERY polymer
decay rate `κ_d` every sufficiently large power `M` of `L` satisfies the instance's form of
eq:constants-M at `κ_d` (`M ≥ L²`, `M > 4L`, `M ≥ (128 C_C C)²`,
`M ≥ 128 C_C C e^{27(κ_d + 2κ₀ + 3)}`, `804 α₀ log M ≤ γ_P M`,
`M^{α₀} ≥ 1 + e^{(2L+1)³ κ_d} 6 c_X`); the printed weight `C_w` of eq:rgcov-top-constants is
at least `1` and above the fermion rows and `C^P`; and for every `c_γ`, `C_T` and `0 < ε ≤ 1/200`
there
is a charge ceiling `ē > 0` below which every charge condition of the instance holds at `κ_d`.
The constants are fixed before `κ_d`; the threshold of `M` and the ceiling `ē` depend on it. The
window `7 κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6κ₀ - 4) - 1` is not used here: the consumers carry it. -/
theorem exists_pow_chargeCeiling_activityNorm_conditions_of_rate (L : ℕ) (hL : Odd L) (hL1 : 1 < L)
    (b ϑ C CV CC CP : ℝ) {γP : ℝ} (hγP : 0 < γP) :
    ∀ κd : ℝ, ∀ᶠ M in Filter.map (L ^ ·) atTop, L ^ 2 ≤ M ∧ 4 * L < M ∧ (128 * CC * C) ^ 2 ≤ M ∧
      128 * CC * C * Real.exp (27 * (κd + decay₀ + 3 + decay₀)) ≤ M ∧
      804 * (1 / 54 : ℝ) * Real.log M ≤ γP * M ∧
      Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * sizeConst)) ≤ (M : ℝ) ^ (1 / 54 : ℝ) - 1 ∧
      ∀ Dc Rπ γw CF : ℝ, 0 ≤ γw →
      b * Real.exp (1 / 2) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * (640 + 32 * Real.pi) * C ≤ CF →
      (∀ b' : ℝ, 1 - (L : ℝ)⁻¹ ≤ b' → b' ≤ 1 →
        b * b' * Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C) *
          Real.exp (ϑ * Dc) * (Real.exp (κd + decay₀ + 3))⁻¹ ≤ CF ∧
        2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 /
          54 : ℝ)) ^ 27 * C)) * Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ CF) →
      ∀ Cw : ℝ, Cw = topConst CF (116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402) γw M → 1 ≤ Cw ∧
      b * Real.exp (1 / 2) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * (640 + 32 * Real.pi) * C ≤ Cw ∧
      (∀ b' : ℝ, 1 - (L : ℝ)⁻¹ ≤ b' → b' ≤ 1 →
        b * b' * Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C) *
          Real.exp (ϑ * Dc) * (Real.exp (κd + decay₀ + 3))⁻¹ ≤ Cw ∧
        2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 /
          54 : ℝ)) ^ 27 * C)) * Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ Cw) ∧
      116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402 ≤ Cw ∧
      ∀ cγ CT ε : ℝ, 0 < ε → ε ≤ 1 / 200 → ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
        e ≤ 1 ∧
        88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 ∧
        160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1 ∧
        e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 ∧
        10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1 ∧
        10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 * e ^ ε ≤ 1 ∧
        2 * CV * C * (1 + 3 * L) * e ^ ε ≤ 1 ∧
        128 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C * (144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ *
          (3 * L))) * e ^ ε ≤ 1 ∧
        32 * Cw * CT * e ^ (3 * ε / 2) ≤ 1 ∧
        16 * sizeConst * cγ * Cw * CT ^ 2 * M ^ 3 * e ^ (ε / 2) ≤ 1 ∧
        112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 ∧
        2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 := by
  have hL3 : 3 ≤ L := by obtain ⟨r, rfl⟩ := hL; omega
  intro κd
  have hLt : Tendsto (fun j : ℕ ↦ ((L ^ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hL1)
  have hlog : ∀ᶠ x : ℝ in atTop, 804 * (1 / 54 : ℝ) * Real.log x ≤ γP * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound
      (show 0 < γP / (804 * (1 / 54)) by positivity), eventually_ge_atTop 0] with x hx hx0
    simp only [Real.norm_eq_abs, id, abs_of_nonneg hx0] at hx
    calc 804 * (1 / 54 : ℝ) * Real.log x ≤ 804 * (1 / 54) * (γP / (804 * (1 / 54)) * x) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (by norm_num)
      _ = γP * x := by field_simp
  have hexp : ∀ᶠ x : ℝ in atTop, Real.exp ((2 * L + 1) ^ 3 * κd +
      Real.log (6 * sizeConst)) ≤ x ^ (1 / 54 : ℝ) - 1 :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 54)).eventually_ge_atTop
      (Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * sizeConst)) + 1)).mono
      fun x hx ↦ by linarith
  refine Filter.eventually_map.2 ?_
  filter_upwards [eventually_ge_atTop 3, hLt.eventually (eventually_ge_atTop ((128 * CC * C) ^ 2)),
    hLt.eventually (eventually_ge_atTop
      (128 * CC * C * Real.exp (27 * (κd + decay₀ + 3 + decay₀)))),
    hLt.eventually hlog, hLt.eventually hexp] with j hj h1 h1' h2 h3
  have hL2 : L ^ 2 ≤ L ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  have h4L : 4 * L < L ^ j := by
    have h9 : 9 ≤ L * L := Nat.mul_le_mul hL3 hL3
    calc 4 * L < 9 * L := by omega
      _ ≤ L * L * L := Nat.mul_le_mul_right L h9
      _ = L ^ 3 := by ring
      _ ≤ L ^ j := Nat.pow_le_pow_right (by omega) hj
  refine ⟨hL2, h4L, h1, h1', h2, h3, fun Dc Rπ γw CF hγw hCFJ hCFGΓ Cw hCw ↦ ?_⟩
  subst hCw
  have hM1 : (1 : ℝ) ≤ ((L ^ j : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))
  refine ⟨one_le_topConst hγw hM1,
    le_topConst_of_le_topConst₁ hγw hM1 (hCFJ.trans (le_topConst₁_left _ _ _ _)),
    fun b' hb'1 hb'2 ↦ ⟨le_topConst_of_le_topConst₁ hγw hM1
      ((hCFGΓ b' hb'1 hb'2).1.trans (le_topConst₁_left _ _ _ _)),
      le_topConst_of_le_topConst₁ hγw hM1
        ((hCFGΓ b' hb'1 hb'2).2.trans (le_topConst₁_left _ _ _ _))⟩,
    le_topConst_of_le_topConst₁ hγw hM1 (le_topConst₁_right _ _ _ _),
    fun cγ CT ε hε hε' ↦ exists_pos_forall_le_of_eventually_nhdsGT ?_⟩
  have h6 : 0 < 1 / 4 - 6 * ε := by linarith
  have h5 : 0 < 1 / 4 - 5 * ε := by linarith
  have hch : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 :=
    ((eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)).and
      (eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2) hε)).mono fun e he ↦ by
        rw [one_mul, one_mul] at he; linarith [he.1, he.2]
  exact ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and <|
    (eventually_mul_rpow_le _ one_pos h6).and <| (eventually_mul_rpow_le _ one_pos hε).and <|
    hch.and <| (eventually_mul_rpow_le _ one_pos h5).and <|
    (eventually_mul_rpow_le _ one_pos hε).and <| (eventually_mul_rpow_le _ one_pos hε).and <|
    (eventually_mul_rpow_le _ one_pos hε).and <|
    (eventually_mul_rpow_le _ one_pos (by positivity)).and <|
    (eventually_mul_rpow_le _ one_pos (by positivity)).and <|
    (eventually_mul_rpow_le _ (by norm_num) (by positivity)).and <|
    eventually_mul_rpow_le _ one_pos (by positivity)

end Rate

section Frame

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven

/-- **The bound on the local terms at the chain constants** (the clause `hFb` of the chain,
exported; reduction of [NL1, eq:rgnl-F-bound], QED3.tex 31a47c5 l.11823–11824 with
`a₂ = κ - 2κ₀ - 2`, `H_cl = 36 c_X² K_pol² e^{1/4-5ε}` at l.11780–11782, to the structural data,
exactly as `exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le`, whose
statement up to its clauses this theorem repeats verbatim). At the same constants
`(ϑ, C, C_V, C_C, C_P, γ_P)` and under the same hypotheses (every decay rate `κ_d ≥ 7κ₀ + 7` of
that theorem):
(0) the box-coordinate continuity of the local terms (the first clause of that theorem, the
premise `hV` of the logarithm identity);
(1) for every incoming datum `(m', E, y)` of the localized fluctuation activity with the premises
of the holomorphy clause, at every `ζ ∈ R̃_k^- × 𝔛_k`, every wall-connected `Y` and every box
point `z ∈ [-p₀, p₀]`, the local term `F(z, Y; ζ)` at the weakened photon fluctuation of `z`
satisfies `‖F(z, Y; ζ)‖_{(w_l; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ_d - 2κ₀ - 2) d_M(Y)}`
(`weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le`, discharged at the chain
constants by the steps of the merged proof);
(2) the same at NLM1's data `(m_k + m₀, R𝓔(· - c), -m'⟨ψ̄, ψ⟩_□)` for every incoming activity `𝓔`
with the premises of the norm clause on `Ball_k^x(4)` and every translation `c` keeping the
connection domain (the discharges of
`activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_ball`). This is the premise `hFb` of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm` at `κ := κ_d`, with
`c_X = sizeConst`, `κ₀ = decay₀`, `K₀ = count₀` and `d_M = Polymer.size` by definition. -/
theorem exists_constants_weightedCoeffNorm_chamberFiniteActivity_le
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {b κ : ℝ} (hb : 0 ≤ b) (hκpos : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ * L ≤ 1 / 6 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∀ {M k Kc K' sc : ℕ} [NeZero M] [NeZero Kc] [NeZero K'] {B Bc : Type*} [DecidableEq B]
          [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
          (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
          (Γ : Matrix s s ℂ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a b' : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
          (bT μT hT ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      ∀ (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
          (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Fin 3 → ZMod (L * Kc)) {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
          (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) {dom' : Set D'},
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
        ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) →
      M * (L * Kc) = L * (M * K') →
      (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      0 < b' →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      ∀ {κd : ℝ},
      ℓ₁ = L ^ k →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * ℓ₁) →
      ∀ {θ₀ θ₁ : ℝ} {dY : (Fin 3 → ZMod (L * (M * K'))) → (Fin 3 → ZMod (L * (M * K'))) → ℝ}
          {Dc : ℝ},
      (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + Dc * ℓ₁) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ {Rπ : ℝ},
      (∀ z z', π z = π z' → dY z z' ≤ Rπ) →
      ∀ {cγ : ℝ},
      (∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ) →
      ∀ {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)},
      (∀ x, cube (β₁ x) = cubeIndex sc (L * Kc) x) →
      ∀ {e ε CT : ℝ},
      0 < e →
      e ≤
        1 →
      0 ≤ ε →
      ε ≤ 1 / 200 →
      88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
      |q| = e →
      Λ ≤ 3 * (L * ℓ₁) →
      160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1 →
      θ₀ * ℓ₁ = e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) →
      Fintype.card s ≤ 4 →
      e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 →
      (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) →
      (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ (M : ℝ) ^ (1 / 54 : ℝ) -
        1 →
      wW ≤ 7 →
      wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * sc ^ 3) = M ^ 3 →
      L ^ 2 ≤ M →
      ∀ {b₀ : ℝ},
      0 < b₀ →
      b₀ ≤ bT →
      0 ≤ μT →
      μT ≤ 1 →
      |hT| ≤ 1 →
      reconstructionRowConstant L b₀ = CT →
      7 * decay₀ + 7 ≤ κd →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1 →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (X : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {J : Type*} [Fintype J] [LinearOrder J]
          (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)
            →ₗ[ℂ]
            (J → ℂ)) {w' : J → ℝ},
      0 ≤ w' →
      (∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
        (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
          →
      κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 * e ^ ε ≤ 1 →
      (∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
        (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      sc = M * ℓ₁ →
      4 * L < M →
      ∀ {Cw γw : ℝ},
      1 ≤ Cw →
      1 ≤ cγ →
      b * Real.exp (1 / 2) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * (640 + 32 * Real.pi) * C ≤ Cw →
      b * b' * Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C) * Real.exp (ϑ * Dc) *
        (Real.exp (κd + decay₀ + 3))⁻¹ ≤ Cw →
      2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 / 54 :
        ℝ)) ^ 27 * C)) * Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ Cw →
      116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402 ≤ Cw →
      0 < γw →
      γw ≤ γP / 2 →
      (∀ x : Fin 3 → ZMod (L * (M * K')), ∑ j : LatticeLink (Fin 3 → ZMod (L * (M * K'))) (Fin 3),
        Real.exp (-(γw * ‖fun σ ↦ (x σ - j.site σ).valMinAbs‖)) ≤ cγ) →
      (∀ Υ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'), ∑ Υ' : (Fin 3 → ZMod
        (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'), Real.exp (-γw * setTorusSupDist
        (sliceBasisSites L (M * K') Υ) (sliceBasisSites L (M * K') Υ')) ≤ cγ) →
      (128 * CC * C) ^ 2 ≤ M →
      804 * (1 / 54 : ℝ) * Real.log M ≤ γP * M →
      2 * CV * C * (1 + 3 * L) * e ^ ε ≤ 1 →
      128 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C * (144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ * (3 *
        L))) * e ^ ε ≤ 1 →
      32 * Cw * CT * e ^ (3 * ε / 2) ≤ 1 →
      16 * sizeConst * cγ * Cw * CT ^ 2 * M ^ 3 * e ^ (ε / 2) ≤ 1 →
      112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 →
      2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ [Nonempty s] {𝒮 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      ∀ σ : Finset (Fin 3 → ZMod (L * Kc)) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ,
      (∀ X v, ‖σ X v‖ = 1) →
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * Kc)))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous
            (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT
              hT ν'
                m' E y
                𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          m' E
            y 𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * Kc)),
        ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT
            ν' m' E y 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * Kc) Y)) ∧
      ∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold
          e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1
          + 3 * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M)
          θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
        ∀ (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M
        * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)) {m₀ : ℂ},
        IsAnalyticOn U 𝓔 →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X
          ↦ 𝓔 X 0) c = m₀ • 1) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * Kc)),
        ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT
            ν' (mₖ + m₀)
            (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔 X (ζ.1 - c, ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0) 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * Kc) Y) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  obtain ⟨ϑ, hϑ, hϑ6, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_weakenedFamiliesC_covariance_spec_of_gauge γ w ρ hγ hγγ hw hρ hw0 L hb hκpos hα0 hα1
      (6 * L : ℝ)⁻¹ (inv_pos.2 (mul_pos (by norm_num) hL0))
  have hϑL : ϑ * L ≤ 1 / 6 :=
    calc ϑ * L ≤ (6 * L : ℝ)⁻¹ * L := mul_le_mul_of_nonneg_right hϑ6 hL0.le
      _ = 1 / 6 := by field_simp
  obtain ⟨CP, γP, hCP, hγP, hγP1, -, -, -, -, hW⟩ :=
    exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation hθ0 hθ1 L hL bE
  refine ⟨ϑ, hϑ, hϑL, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, ?_⟩
  intro M k Kc K' sc _ _ _ B Bc _ _ p β β₁ m Γ τ π q a b' ℓ₁ _ _ _ c' V V' bT μT hT ν' 𝒳 p₀ _
    wW wl _ _ hwW _ _ _ _ _ _ _ _ _ hsK _ hMK _ hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc'
    hdy hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 κd hℓ₁ hQPQ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc hfr
    hτcr
    hτcb hΛcL θ₀ θ₁ dY Dc
    hd htri Rπ hπ cγ hcγ cube hcubeβ e ε CT he he1 hε hε' hsmall hq hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4
    hcharge hV hV' U hdomU h𝒳 hR' hwW7 hwl hν' hvol hLM b₀ hb₀ hbT hμ0
    hμ1 hhT hCTdef hκ _ _ _ _ _ _ _ _ _ _ _ _ _ hcSL _ hscℓ hM4L Cw γw hCw1 hcγ1
    hCwJ hCwG hCwΓ hCwP hγw hγwP hrow hbas hMF hMlog hFV hFH hsJ hG₁ hCW hph hp₀
  have hℓ1 : (1 : ℝ) ≤ ℓ₁ := Nat.one_le_cast.2 NeZero.one_le
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 NeZero.one_le
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hR1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 54 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hL1' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hL3 : 3 ≤ L := by rcases hL with ⟨j, hj⟩; omega
  have hM9 : 9 ≤ M := le_trans (by norm_num) ((Nat.pow_le_pow_left hL3 2).trans hLM)
  have hscR : (sc : ℝ) = M * ℓ₁ := by rw [hscℓ, Nat.cast_mul]
  have hcs := card_mul_weight_le (Nat.cast_nonneg (Fintype.card s)) (by exact_mod_cast hs4) hw3 hρ1
  -- the coarse frame: `Λ_c ≥ 0`
  have hΛc0 : 0 ≤ Λc := by
    have h := hτcb 0 0 1 (fun _ ↦ by simp)
    simpa using h
  have hU := smallCharge_of_uniform (c := blockPenaltyCoeffs a b' c' 0)
    (S' := (1 + (Fintype.card s : ℝ)) / 2) (X₀ := sizeConst) (W := κd + decay₀ + 3) (CC := CC)
    (Dc := Dc) (Rπ := Rπ) he he1 hε hℓ1 hq hθ₀ℓ hθ₁ℓ hΛ hΛL hΛc0 hΛcL h160 hL1' hb
    hdy hdi hfi
    hb' hCV hC hϑ.le hcs.1 hcs.2.1 hcs.2.2 (one_le_pow₀ hR1) (rpow_one_div_fiftyFour_pow_sq hM0.le)
    hscR (by norm_num [sizeConst]) (hCTdef ▸ (reconstructionRowConstant_pos L hb₀).le) hcγ1 hCw1
    hMF hFV hFH hCwJ hCwG hCwΓ hsJ hG₁ hCW
  have hlog : 2 * 402 * Real.log ((M : ℝ) ^ (1 / 54 : ℝ)) ≤ γP * M := by
    rw [Real.log_rpow hM0]; linarith only [hMlog]
  have hZbox := hW (L ^ k) (M * K') M (L * Kc) M K' k hL.pow hMK hM9
    (le_trans (by omega) (Nat.le_mul_of_pos_right L (NeZero.pos Kc))) rfl hM9
    ((M : ℝ) ^ (1 / 54 : ℝ)) hR1 hlog hlog hCwP hγw hγwP hrow hbas he (Fact.out : 0 < p₀).le hp₀ hph
  intro _ 𝒮 h𝒮 σ hσ
  have hR : (3 * sc / 2 + 3 * (L * ℓ₁) + ℓ₁ + 1) / ℓ₁ ≤ (L : ℝ) * M :=
    halo_div_le_mul hℓ1 (by exact_mod_cast hL3) (by exact_mod_cast hLM) hscR.le
  have hLK : L * K' = L * Kc := by
    have h := hMK
    rw [Nat.mul_left_comm L M K'] at h
    exact (Nat.eq_of_mul_eq_mul_left (NeZero.pos M) h).symm
  have hF : ∀ {U' : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U' →
      ∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U' E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * Kc)),
        ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT
            ν' m' E y 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * Kc) Y) := by
    intro U' hdomU' m' E y hE hn hy hy1 hEe hye hm' ζ h₁ h₂ Y hY z
    exact weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le
      (γ := γ) (w := w) (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τ)
      (π := π) (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁) (hα0 := hα0) (hα1 := hα1)
      (hC := hC) (hbd := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).1)
      (hcov := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).2) (hp := hp) (hβt := hβt)
      (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc')
      (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi) (hci := hci)
      (hm0 := hm0) (hm1 := hm1) (hNK := hsK) (hdvd := hdvd) (hodd := hodd) (hN3 := hN3)
      (hsc := four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ)
      (hκd := by linarith only [hκ, decay₀_nonneg]) (hκ₀ := decay₀_nonneg)
      (hrκ := exp_add_decay₀_le_of_parameterRadius hL1' hκ hR') (hℓ₁ := hℓ₁) (hQPQ := hQPQ)
      (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr) (hτb := hτb) (τf := τf) (τc := τc)
      (Λc := Λc) (hfr := hfr) (hτcr := hτcr) (hτcb := hτcb) (e₀ := b / ℓ₁) (hey := hU.1)
      (hei := hU.2.1) (h1 := hU.2.2.1) (hvG := hU.2.2.2.1) (hrq := hU.2.2.2.2.1)
      (D := Dc * ℓ₁) (hd := hd) (htri := htri) (hπ := hπ) (hcγ := hcγ) (hcubeβ := hcubeβ)
      (he := he) (he1 := he1) (hε := hε) (hε' := hε') (hsmall := hsmall) (hq := hq)
      (hscM := hscR.le) (hΛL := hΛL) (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ)
      (hcard := hcard) (hs4 := hs4) (hG₁ := hU.2.2.2.2.2.1) (hsJ := hU.2.2.2.2.2.2.1)
      (hcharge := hcharge) (hA := h₁) (hCc := h₂) (bE := bE) (hZbox := hZbox) (hV := hV)
      (hV' := hV') (hdomU := hdomU') (hE := hE) (hnorm := hn) (hy := hy) (hy1 := hy1)
      (hEe := hEe) (hye := hye) (hLK := hLK) (𝒳 := 𝒳) (h𝒳 := h𝒳) (hR'r := le_rfl)
      (hR' := hR') (hκ := by linarith only [hκ, decay₀_nonneg])
      (hwW := zero_lt_one.trans_le hwW) (hwW7 := hwW7)
      (hwl0 := fun j ↦ ((Fact.out : ∀ j, 0 < wl j) j).le) (hwl := hwl)
      (hCW := hU.2.2.2.2.2.2.2) (hν' := hν') (hvol := hvol) (hm' := hm') (hw := hw)
      (hγ := hγ) (hγγ := hγγ) (hw3 := hw3) (hρ1 := hρ1) (hL := hL) (hL1 := hL1) (hR := hR)
      (hb₀ := hb₀) (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT) (hCTdef := hCTdef)
      (Y := Y) (hY := hY) (z := z)
  refine ⟨fun m' E y hE hEe hye ζ h₁ h₂ Y z ↦ ?_, hF hdomU, ?_⟩
  · exact val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation (γ := γ) (w := w)
      (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τ) (π := π) (q := q) (a := a)
      (b' := b') (α := α) (ℓ₁ := ℓ₁) (hbd := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).1)
      (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb')
      (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi) (hci := hci)
      (hm0 := hm0) (hm1 := hm1) (hNK := hsK) (hdvd := hdvd) (hodd := hodd) (hN3 := hN3)
      (hsc := four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ) (hr := hR1) (hℓ₁ := hℓ₁)
      (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr) (hτb := hτb)
      (τf := τf) (τc := τc) (hfr := hfr) (e₀ := b / ℓ₁) (hey := hU.1) (hei := hU.2.1) (h1 :=
      hU.2.2.1) (hvG := hU.2.2.2.1)
      (hrq := hU.2.2.2.2.1) (D := Dc * ℓ₁) (hd := hd) (htri := htri) (hπ := hπ) (he := he)
      (he1 := he1) (hε := hε) (hε' := hε') (hsmall := hsmall) (hq := hq) (hscM := hscR.le)
      (hΛL := hΛL) (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcharge := hcharge) (hA := h₁)
      (hCc := h₂) (hθ := hθ0) (hR := hR) (bE := bE) (hZbox := hZbox) (V := V) (V' := V')
      (hdomU := hdomU) (hE := hE) (hEe := hEe) (hye := hye) (bT := bT) (μT := μT) (hT := hT)
      (ν' := ν') (m' := m') (𝒳 := 𝒳) (Y := Y) (bN := _) (wv := _) (z := z)
  intro c hc mₖ 𝓔 m₀ hE h𝓔 hEe hm₀ hm
  have hκd : 0 ≤ κd := by linarith only [hκ, decay₀_nonneg]
  have hκ0 : decay₀ ≤ κd := by linarith only [hκ, decay₀_nonneg]
  have hCT0 : 0 ≤ CT := hCTdef ▸ (reconstructionRowConstant_pos L hb₀).le
  have he' : ∀ x : ℝ, 0 < e ^ x := fun x ↦ Real.rpow_pos_of_pos he x
  have hK := count₀_mul_rpow_le_pow_of_small he hκd hL1' hM1 hcSL
  have hlw : 0 ≤ legWeight (N := L ^ k * (L * (M * K'))) (sc := sc) (s := s)
      (B₁ := Fin 3 → ZMod (L * (M * K'))) (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ))
      (e ^ (-1 / 4 + ε)) :=
    legWeight_nonneg (mul_nonneg hCT0 (he' _).le) (he' _).le (he' _).le
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain _ _ (connectionThreshold_pos he 1) (connectionThreshold_pos he 2)
      (connectionThreshold_pos he 3) (he' _) (he' _)
  have hνpos : 0 < ν' := lt_of_le_of_ne hν' fun h ↦ by
    rw [← h, zero_mul] at hvol
    exact (pow_pos hM0 3).ne hvol
  have hne : ∀ X ∈ 𝒮, (sitesOver (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex sc (L * Kc) x.1) X).Nonempty := fun X hX ↦
    Finset.card_pos.1 (Nat.pos_of_ne_zero fun hc ↦ by
      have hv := le_polymerVolume_cubeIndex hsK hν' hvol
        (let ⟨x⟩ := (h𝒮 X hX).nonempty; ⟨x.1, x.2⟩)
      rw [polymerVolume, hc, Nat.cast_zero, mul_zero] at hv
      exact absurd hv (not_le.2 (pow_pos hM0 3)))
  have hwE := he' (1 / 4 - 7 * ε)
  have hmx := (norm_le_of_massCounterterm_eq_smul_one hsK he hCT0 hν' hvol hM0 hκ0
    (mul_nonneg zero_le_four hwE.le) h𝒮 σ hσ h0 h𝓔 0 (hm₀ 0)).trans
    (mul_div_le_mul_div_of_mul_rpow_le he hM0 (mul_nonneg zero_le_four hwE.le) hK)
  rw [mul_div_assoc, div_self hwE.ne', mul_one] at hmx
  have hm' : ‖mₖ + m₀‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) :=
    (norm_add_le _ _).trans (by linarith only [hm, hmx])
  have hRm := activityNorm_remainderFamily_le (ordinaryGen_injective 0) (ordinaryGen_injective 1)
    ordinaryGen_one_ne_zero hlw (h := e ^ (-1 / 4 : ℝ)) (fun _ ↦ rfl) (fun _ ↦ rfl) hνpos σ hσ
    hne (κ := κd) (Polymer.size (L * Kc)) h0 𝓔
  have h2 : (2 : ENNReal) * ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) =
      ENNReal.ofReal (2 * (4 * e ^ (1 / 4 - 7 * ε))) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hn := hRm.trans ((mul_le_mul_right h𝓔 2).trans (h2.trans_le (ENNReal.ofReal_le_ofReal
    (show 2 * (4 * e ^ (1 / 4 - 7 * ε)) ≤ 12 * e ^ (1 / 4 - 7 * ε) by linarith only [hwE]))))
  have hY := fun X ↦ (weightedCoeffNorm_localInteraction_zero_le (B₁ := Fin 3 → ZMod (L * (M * K')))
    hsK he hCT0 hν' hvol hs4
    zero_le_four (show ‖mₖ + m₀‖ ≤ 4 * (2 * e ^ (3 / 4 - 8 * ε)) by linarith only [hm']) X).trans_eq
    (show (4 : ℝ) * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) = 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε) by ring)
  exact hF (U' := {p | (p.1 - c, p.2) ∈ U}) (fun ζ hζ ↦ hdomU (hc ζ hζ)) (mₖ + m₀)
    (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
      (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
      (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔 X (ζ.1 - c, ζ.2))
    (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
      (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
      (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
    ((isAnalyticOn_remainderFamily hE).comp_sub_fst c)
    ((Extraction.activityNorm_comp_sub_fst_le c hc _).trans hn) hY
    (fun X hX ↦ exists_eq_singleton_of_localInteraction_zero_ne_zero _ _ _ _ _ X hX)
    (fun X ζ ↦ remainderFamily_mem_even _ _ _ 𝒮 ν' σ 0 hEe X (ζ.1 - c, ζ.2))
    (fun X ↦ localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) (mₖ + m₀) X) hm'

end Frame

section Ordered

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter

/-- **The bound on the local terms at the ordered constants, at every decay rate** (reduction
of [NL1, eq:rgnl-F-bound], QED3.tex 31a47c5 l.11823–11824, to the structural data; the twin of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le`, whose statement
it repeats verbatim with its rate `κ_d` quantified universally): after `L` and the data there are
the fermion and photon constants `(ϑ, C, C_V, C_C, C_P, γ_P)` such that for EVERY decay rate `κ_d`
of the window `7κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6κ₀ - 4) - 1`, every sufficiently large power `M` of `L`
and all `D_c, R_π, b₀, ε` there is a charge ceiling `ē > 0` below which, besides the charge
condition `c_S e^{1/4-5ε} ≤ 1` at `κ_d` (`c_S = 10⁵ c_X⁵ K₀⁵ e^{6κ_d}`, the premise `hcS` of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm`), the clauses of
`exists_constants_weightedCoeffNorm_chamberFiniteActivity_le` hold: the box-coordinate continuity
of the local terms and the bound
`‖F(z, Y; ζ)‖ ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ_d - 2κ₀ - 2) d_M(Y)}` on the local terms, for the
generic incoming datum and at NLM1's data. The constants are fixed before `κ_d`; the threshold of
`M` and the ceiling depend on `κ_d` (`exists_pow_chargeCeiling_activityNorm_conditions_of_rate`).
-/
theorem exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {b κ : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hκpos : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (Dc Rπ b₀ ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      0 ≤ Dc → 0 ≤ Rπ → Dc + 2 * Rπ ≤ 6 * L →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k Kc K' sc : ℕ} [NeZero Kc] [NeZero K'] {B Bc : Type*} [DecidableEq B] [DecidableEq Bc]
          (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
          (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
          (Γ : Matrix s s ℂ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (b' c' : ℝ) (V V' : Matrix s s ℂ)
          (bT μT hT ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      ∀ (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
          (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Fin 3 → ZMod (L * Kc)) {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
          (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) {dom' : Set D'},
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
        ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) →
      M * (L * Kc) = L * (M * K') →
      (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      1 - (L : ℝ)⁻¹ ≤ b' →
      b' ≤ 1 →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      ℓ₁ = L ^ k →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * ℓ₁) →
      ∀ {θ₀ θ₁ : ℝ},
      (∀ x x', (ℓ₁ : ℝ) * torusDist (β₁ x) (β₁ x') ≤ torusDist x x' + Dc * ℓ₁) →
      (∀ z z', π z = π z' → torusDist z z' ≤ Rπ) →
      ∀ {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)},
      (∀ x, cube (β₁ x) = cubeIndex sc (L * Kc) x) →
      ∀ {CT : ℝ},
      |q| = e →
      Λ ≤ 3 * (L * ℓ₁) →
      θ₀ * ℓ₁ = e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) →
      Fintype.card s ≤ 4 →
      (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) →
      (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      wW ≤ 7 →
      wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * sc ^ 3) = M ^ 3 →
      0 < b₀ →
      b₀ ≤ bT →
      0 ≤ μT →
      μT ≤ 1 →
      |hT| ≤ 1 →
      reconstructionRowConstant L b₀ = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (X : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {J : Type*} [Fintype J] [LinearOrder J]
          (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)
            →ₗ[ℂ]
            (J → ℂ)) {w' : J → ℝ},
      0 ≤ w' →
      (∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
        (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
          →
      (∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
        (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      sc = M * ℓ₁ →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ [Nonempty s] {𝒮 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      ∀ σ : Finset (Fin 3 → ZMod (L * Kc)) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ,
      (∀ X v, ‖σ X v‖ = 1) →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1 ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * Kc)))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous
            (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT
              hT ν'
                m' E y
                𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          m' E
            y 𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * Kc)),
        ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT
            ν' 
            m' E y 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * Kc) Y)) ∧
      ∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold
          e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1
          + 3 * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M)
          θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
        ∀ (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M
        * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)) {m₀ : ℂ},
        IsAnalyticOn U 𝓔 →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X
          ↦ 𝓔 X 0) c = m₀ • 1) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * Kc)),
        ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT
            ν' 
            (mₖ + m₀)
            (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔 X (ζ.1 - c, ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0) 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * Kc) Y) := by
  obtain ⟨ϑ, hϑ, hϑL, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, hinst⟩ :=
    exists_constants_weightedCoeffNorm_chamberFiniteActivity_le γ w ρ hγ hγγ hw hρ
      hw0 hw3 hρ1 L hL hL1 hb hκpos hα0 hα1 hθ0 hθ1 bE
  have hγw : 0 < topRate ϑ γP := lt_min hϑ (half_pos hγP)
  obtain ⟨cγ, hcγ1, hrows⟩ := exists_summabilityConstant L κb hγw hϑ
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, fun κd hκ hLκ ↦
    (exists_pow_chargeCeiling_activityNorm_conditions_of_rate L hL hL1 b ϑ C CV CC CP hγP
      κd).mono fun M hM ↦ ?_⟩
  intro _ Dc Rπ b₀ ε hε hε' hDc hRπ hDR
  obtain ⟨hLM, hM4L, hMF, -, hMlog, hR', hCw⟩ := hM
  -- the printed `C^F` of eq:constants-fermion-calibration at `a' = 2 C`, `κ' = κ_w + κ₀`
  have hrate := fermionRate_conditions_of_mul_le hϑ.le hϑL hDc hRπ hDR
    (by linarith [decay₀_nonneg] : (0 : ℝ) ≤ κd)
  have hr : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 54 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.2 NeZero.one_le) (by norm_num)
  obtain ⟨CΓ, hCΓ⟩ : ∃ CΓ : ℝ, CΓ = 2 * (1 + 2 * Real.exp 1) / (1 - (L : ℝ)⁻¹) +
      128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C) := ⟨_, rfl⟩
  obtain ⟨CF, hCF⟩ : ∃ CF : ℝ, CF = 2 * max (max (304 * Real.exp 1 * max 1 b * (2 * C) *
      ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) (max (CΓ * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27)
        (32 * Real.exp 1 * max 1 (b ^ 2) * (2 * C) * Real.exp (27 * (κd + decay₀ + 3 + decay₀)))))
      (max ((1 + 2 * Real.exp 1) * Real.sqrt 2 * max 1 (1 - (L : ℝ)⁻¹)⁻¹)
        (max (304 * Real.exp 1 * max 1 b * (2 * C))
          (max CΓ (Real.exp 1 * b ^ 2 * (32 * (2 * C)) ^ 2)))) :=
    ⟨_, rfl⟩
  obtain ⟨hCFJ, hCFGΓ⟩ := fermionRows_le_printedFermionConstant (L := L) (by omega) hb hb1 hC
    (le_mul_of_one_le_left hC one_le_two) hr hrate.1 hrate.2.1 hrate.2.2 CΓ CF hCΓ hCF
  obtain ⟨Cw, hCwdef⟩ : ∃ Cw : ℝ,
      Cw = topConst CF (116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402) (topRate ϑ γP) M := ⟨_, rfl⟩
  obtain ⟨hCw1, hCwJ, hCwGΓ, hCwP, hch⟩ := hCw Dc Rπ _ CF hγw.le hCFJ hCFGΓ Cw hCwdef
  obtain ⟨ē, hē, hē'⟩ := hch cγ (reconstructionRowConstant L b₀) ε hε hε'
  refine ⟨ē, hē, fun e he heē ↦ ?_⟩
  obtain ⟨he1, hsmall, h160, hcharge, hcS, hcSL, hFV, hFH, hsJ, hG₁, hCW, hph⟩ := hē' e he heē
  intro k Kc K' sc _ _ B Bc _ _ p β β₁ m Γ τ π q a ℓ₁ _ _ _ b' c' V V' bT μT hT ν' 𝒳 p₀ _ wW wl
    _ _ hwW blk lblk 𝒴 h𝒴 D' _ _ scale dom' hsK hblk hMK hlblk hp hβt hβ₁t hL₁ hΓ hΓΓ hb'1 hb'2 hc'
    hdy
    hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 hℓ₁ hQPQ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr
    hτcb hΛcL θ₀ θ₁ hd hπ
    cube
    hcubeβ CT hq hΛL hθ₀ℓ hθ₁ℓ hcard hs4 hV hV' U hdomU h𝒳 hwW7 hwl hν' hvol hb₀ hbT hμ0 hμ1 hhT
    hCTdef Λp hΛp 𝒳' h𝒳' J _ _ f w' hw' hf hdom hscℓ hp₀
  obtain ⟨hrow, hbas, hcγ⟩ := hrows (M * K')
  obtain ⟨hCwG, hCwΓ⟩ := hCwGΓ b' hb'1 hb'2
  have hb' : 0 < b' := (sub_pos.2 (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hL1))).trans_le hb'1
  subst hCTdef
  intro _ 𝒮 h𝒮 σ hσ
  exact ⟨hcS, hinst (M := M) (κd := κd) (dY := torusDist) (Dc := Dc) (Rπ := Rπ)
    (cγ := cγ) (e := e) (ε := ε)
    (b₀ := b₀) (Cw := Cw) (γw := topRate ϑ γP) p β β₁ m Γ τ π q a b' ℓ₁ c' V V' bT μT hT ν' 𝒳 p₀
    wW wl hwW blk lblk h𝒴 scale hsK hblk hMK hlblk hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi
    hfi hci hm0 hm1 hdvd hodd hN3 hℓ₁ hQPQ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hΛcL hd
    torusDist_triangle hπ hcγ hcubeβ
    he he1 hε.le hε' hsmall hq hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4 hcharge hV hV' hdomU h𝒳 hR' hwW7 hwl hν'
    hvol hLM hb₀ hbT hμ0 hμ1 hhT rfl hκ hcS hΛp h𝒳' f hw' hf hLκ hcSL
    hdom hscℓ hM4L hCw1 hcγ1 hCwJ hCwG hCwΓ hCwP hγw (topRate_le_right ϑ γP) hrow hbas hMF hMlog
    hFV hFH hsJ hG₁ hCW hph hp₀ h𝒮 σ hσ⟩

/-- **The bound on the local terms at the torus blocks, at every decay rate** (the twin of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_torusBlocks`, whose
statement it repeats verbatim with `κ_d` quantified universally; reduction of [NL1,
eq:rgnl-F-bound], QED3.tex 31a47c5 l.11823–11824): the clauses of
`exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le` at the block maps of the torus
(`torusBlockIndex`, `d_Y` the torus distance), for every rate `κ_d` of the window. -/
theorem exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_torusBlocks
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {b κ : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hκpos : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (b₀ ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k Kc K' sc : ℕ} [NeZero Kc] [NeZero K']
          (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K'))))) (m : ℝ)
          (Γ : Matrix s s ℂ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (q a : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (b' c' : ℝ) (V V' : Matrix s s ℂ)
          (bT μT hT ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      ∀ (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
          (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Fin 3 → ZMod (L * Kc)) {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
          (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) {dom' : Set D'},
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ v d, torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) d) =
        torusBlockIndex L (M * K') v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
        ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) →
      M * (L * Kc) = L * (M * K') →
      (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      1 - (L : ℝ)⁻¹ ≤ b' →
      b' ≤ 1 →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      ℓ₁ = L ^ k →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x) =
        torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x') → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) y) =
          torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) v.1) →
          ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * ℓ₁) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)},
      (∀ x, cube (torusBlockIndex (L ^ k) (L * (M * K')) x) = cubeIndex sc (L * Kc) x) →
      ∀ {CT : ℝ},
      |q| = e →
      Λ ≤ 3 * (L * ℓ₁) →
      θ₀ * ℓ₁ = e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) →
      Fintype.card s ≤ 4 →
      (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) →
      (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      wW ≤ 7 →
      wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * sc ^ 3) = M ^ 3 →
      0 < b₀ →
      b₀ ≤ bT →
      0 ≤ μT →
      μT ≤ 1 →
      |hT| ≤ 1 →
      reconstructionRowConstant L b₀ = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (X : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {J : Type*} [Fintype J] [LinearOrder J]
          (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)
            →ₗ[ℂ]
            (J → ℂ)) {w' : J → ℝ},
      0 ≤ w' →
      (∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
        (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
          →
      (∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
        (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      sc = M * ℓ₁ →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ [Nonempty s] {𝒮 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      ∀ σ : Finset (Fin 3 → ZMod (L * Kc)) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ,
      (∀ X v, ‖σ X v‖ = 1) →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1 ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * Kc)))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous
            (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity γ w ρ p (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τf
                (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
                𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity γ w ρ p (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * Kc)),
        ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity γ w ρ p (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' 
            m' E y 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * Kc) Y)) ∧
      ∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold
          e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1
          + 3 * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M)
          θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
        ∀ (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M
        * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)) {m₀ : ℂ},
        IsAnalyticOn U 𝓔 →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X
          ↦ 𝓔 X 0) c = m₀ • 1) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * Kc)),
        ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity γ w ρ p (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' 
            (mₖ + m₀)
            (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔 X (ζ.1 - c, ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0) 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * Kc) Y) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, hev⟩ :=
    exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le γ w ρ hγ hγγ hw
      hρ hw0 hw3 hρ1 L hL hL1 hb hb1 hκpos hα0 hα1 hθ0 hθ1 bE
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, fun κd hκ hLκ ↦
    (hev κd hκ hLκ).mono fun M hM ↦ ?_⟩
  intro _ b₀ ε hε hε'
  have hL1' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (by omega)
  obtain ⟨ē, hē, hē'⟩ := hM (Fintype.card (Fin 3)) (Fintype.card (Fin 3) * ((L : ℝ) - 1)) b₀ ε
    hε hε' (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    (by simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith)
  refine ⟨ē, hē, fun e he heē ↦ ?_⟩
  intro k Kc K' sc _ _ p m Γ τ q a ℓ₁ _ _ _ b' c' V V' bT μT hT ν' 𝒳 p₀ _ wW wl _ _ hwW blk
    lblk 𝒴 h𝒴 D' _ _ scale dom' hsK hblk hMK hlblk hp hΓ hΓΓ hb'1 hb'2 hc' hdy hfy hcy hdi hfi hci
    hm0
    hm1 hdvd hodd hN3 hℓ₁ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hΛcL θ₀ θ₁ cube
    hcubeβ
  subst hℓ₁
  exact hē' e he heē p
    (fun x ↦ torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x))
    (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ (torusBlockIndex L (M * K')) q a (L ^ k) b' c'
    V V' bT μT hT ν' 𝒳 p₀ wW wl hwW blk lblk h𝒴 scale hsK hblk hMK hlblk hp
    (isTorusBlocks_torusBlockIndex_comp (L ^ k) L (M * K'))
    (isTorusBlocks_torusBlockIndex (L ^ k) (L * (M * K')))
    (blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
        torusBlockIndex (L ^ k) (L * (M * K')) v.1) (torusBlockIndex L (M * K')))
    hΓ hΓΓ hb'1 hb'2 hc' hdy hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 rfl
    (fun ψ ↦ blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits (s := s)
      (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
        torusBlockIndex (L ^ k) (L * (M * K')) v.1) card_filter_torusBlockIndex_fst_eq
      (torusBlockIndex L (M * K')) ψ)
    hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hΛcL mul_torusDist_torusBlockIndex_le_add_card_mul
    (fun _ _ h ↦ torusDist_le_of_torusBlockIndex_eq h) hcubeβ

end Ordered

end AbelianGauge
