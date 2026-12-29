/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepWindowEstimates
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionLipschitzRate

/-!
# The window estimates of the printed step map at levels `k ≥ 1`, at every decay rate

eq:rgfl-window-estimates (QED3.tex 31a47c5 l.13552–13573) holds at every rate `κ` of
eq:rg-contraction-polymer-parameters that the print leaves free in its window (l.10016–10019,
`7 κ₀ + 7 ≤ κ ≤ L (κ - 6 κ₀ - 4) - 1`). The ONE statement of the membership, size and Lipschitz
lines at `k ≥ 1`, `exists_chargeCeiling_chamberSingleStepActivity_windowEstimates`
(ChamberSingleStepWindowEstimates), is at the ONE existential rate of the one-rate correction.
This file states it for EVERY rate of the window:

* `exists_chargeCeiling_chamberSingleStepActivity_windowEstimates_of_rate`: the membership, size
  and Lipschitz lines at every rate `κ_d` of the window; `C^F`, the threshold of `M` and the charge
  ceiling are chosen after the rate. Proof: the proof of the one-rate statement from the every-rate
  correction
  `exists_restrictFamily_chamberSingleScaledCorrection_mem_and_activityNorm_sub_le_of_rate`
  (ChamberScaledCorrectionLipschitzRate); lane C9-B's determinant theorem
  `exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem` is stated for every
  rate `κ₀ ≤ κ ≤ L (κ - κ₀ - 1)` and is applied at `κ_d` as in the one-rate proof.

This is the fifth link of the every-rate chain (after the ordered, the torus-block and the analytic
theorems and the correction; next: the levels of the tuned flow). No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGFL eq:rgfl-window-estimates (l.13552–13573), its proof
  (l.13574–13588); eq:rg-contraction-polymer-parameters (l.10016–10019).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer OddCover SimpleGraph

section EveryRate

/-- **Label RV127-d.** "RV124-a with its first clause replaced: at EVERY rate κ_d of the printed
window (l.10016–10019); for each rate and each ε an existential C^F (bound after κ_d and ε) inside
the fixed charge condition, an existential threshold on M = L^j (after C^F) and an existential
ceiling (after M); that the print's conditions imply them is not shown. (a) and (b) use lane C9-B's
determinant theorem inside the proof (the statement has no determinant premise); that theorem is on
the carrier's cornered convention. Not stated: the first two entries of the display, the ‖·‖^x size
clause (l.13574), j = 0 (l.13587–13588), Φ^x. The parameter choice (l.10187–10188, l.13377), the
fixed charge condition (l.12689–12691) and the volume condition are hypotheses. The contraction on
the one-connection space is READING / OPEN."

WEAKER than the print, said first: the existential frame (for each rate an existential `C^F`
inside the fixed charge condition, an existential threshold on `M = L^j` and an existential ceiling,
all chosen after the rate; that the print's conditions imply them is not shown); the `‖·‖^x` size
clause (l.13574), the first two entries of the display, `j = 0` (l.13587–13588) and `Φ^x` are not
stated. (a) and (b) use lane C9-B's determinant theorem inside the proof (no determinant premise);
that theorem is on the carrier's cornered convention (membership, reality and norm of `𝓛E^det`,
through the norm bound of
`exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem`); the determinant-free
form of (c) is `norm_sub_le_window_of_restrictFamily_chamberSingleStepActivity_of_parts`
(ChamberSingleStepWindowEstimates), while in this statement (c) sits under the common hypotheses.
The parameter choice `c_fl L^{-3/8+6ε̄} ≤ 1/16` (l.10187–10188, l.13377), the fixed charge
condition `8 c_rb L³ C_d M³ e_k^{2ε} ≤ 1` (l.12689–12691) and the volume condition are hypotheses.
READING / OPEN for the contraction part (the contraction on `K_k` is the pair proof read at one
connection). The rate is NOT a weakening here: every rate of the window.

**eq:rgfl-window-estimates for `Φ_k` at every level `k ≥ 1` and EVERY decay rate: membership, size
and Lipschitz lines as ONE statement** (QED3.tex 31a47c5 l.13552–13573, proof l.13574–13588). For
EVERY rate `κ_d` with eq:rg-contraction-polymer-parameters (l.10016–10019), with the quantifiers,
data and hypotheses of `exists_chargeCeiling_chamberSingleStepActivity_windowEstimates` at that
rate, for REAL data in the unit ball: (a) the restriction of `Φ_k(m, E)` to `R̃_{k+1}` is the family
of a member `F` of `K_{k+1}`; (b) every such `F` has
`‖F‖_{k+1} ≤ w_{k+1}^E (‖E‖_k / (16 w_k^E) + 2 e_{k+1}^ε)`; (c) every two such `F`, `F'` have
`‖F - F'‖_{k+1} ≤ w_{k+1}^E (d_E / 16 + e_{k+1}^ε (d_m + d_E))`. THE TEXT IS A COPY (python): the
statement is ChamberSingleStepWindowEstimates L1205–1283 verbatim except the one line L1210,
`∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧`, which reads here
`∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →`; the proof is L1284–1406
with the elimination of the one-rate correction (L1287–1293) replaced by the introduction of the
rate and that correction's every-rate twin at it, and the refine of L1303 by an introduction.

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_chamberSingleStepActivity_windowEstimates_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16) :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α → ∃ CF : ℝ,
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      ∀ {k K' : ℕ} [NeZero K'] (m₀ : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
        [Fact (0 < p₀)]
        [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
          (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
          (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
        [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false]
        [Fact (∀ g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
          0 < (activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
        [Fact (∀ g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
          0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)],
      1 ≤ k → Odd K' → 13 * L ≤ K' → (M : ℝ) * (-Real.log q) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF 0 0 M * (M : ℝ) ^ 3 *
        q ^ (2 * ε) ≤ 1 →
      0 ≤ m₀ → m₀ ≤ 1 / (L ^ k : ℕ) → p₀ ≤ q ^ (-ε / 4) →
      (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
      (∀ (μ : ℝ) (E : chamberRealSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd
          ((L : ℝ) * M)),
        |μ| ≤ q ^ (3 / 4 - 8 * ε) → ‖E‖ ≤ q ^ (1 / 4 - 7 * ε) →
        ∃ F : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E.1.1)) ∧
      (∀ (μ : ℝ) (E : chamberRealSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd
          ((L : ℝ) * M)),
        |μ| ≤ q ^ (3 / 4 - 8 * ε) → ‖E‖ ≤ q ^ (1 / 4 - 7 * ε) →
        ∀ F : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E.1.1) →
          ‖F‖ ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
            (‖E‖ / q ^ (1 / 4 - 7 * ε) / 16 + 2 * ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ ε)) ∧
      ∀ (μ μ' : ℝ) (E E' : chamberRealSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd
          ((L : ℝ) * M)),
        |μ| ≤ q ^ (3 / 4 - 8 * ε) → |μ'| ≤ q ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ q ^ (1 / 4 - 7 * ε) → ‖E'‖ ≤ q ^ (1 / 4 - 7 * ε) →
        ∀ F : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ E.1.1) →
        ∀ F' : chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K'
            ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd ((L : ℝ) * M),
          F'.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
            (chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ μ' E'.1.1) →
          ‖F - F'‖ ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
            (‖E - E'‖ / q ^ (1 / 4 - 7 * ε) / 16 + ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ ε *
              (|μ - μ'| / q ^ (3 / 4 - 8 * ε) + ‖E - E'‖ / q ^ (1 / 4 - 7 * ε))) := by
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  -- the existentials are eliminated with `Exists.elim` (no `cases` on the large goal)
  intro κd hκd1 hκd2
  have HE :=
    exists_restrictFamily_chamberSingleScaledCorrection_mem_and_activityNorm_sub_le_of_rate
      ![6, 6 * √2, 6 * √2, 6] ρ sum_smul_bondDirection_standard hρ standardWeights_pos
      (by rw [show (Fin.last (2 + 1) : Fin 4) = 3 from rfl]; norm_num)
      (abs_le.2 ⟨by linarith, hρ1⟩) L hL hL8 hα0 hα1 hα0 hα1 bE hbE κd hκd1 hκd2
  have hd0 : 0 ≤ decay₀ := by
    unfold decay₀
    have := Real.log_nonneg (show (1 : ℝ) ≤ 72 by norm_num)
    positivity
  have hκ0 : decay₀ ≤ κd := by linarith
  have hκL : κd ≤ L * (κd - decay₀ - 1) := by
    have h : (L : ℝ) * (κd - 6 * decay₀ - 4) ≤ L * (κd - decay₀ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  intro ε hε hεbar hα
  refine (exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem hρ hρ1 L hL
    hL5 hε hεbar hαh0 hαh1).elim fun γd hγ ↦ hγ.2.elim fun a' ha ↦ ?_
  refine (ha.2.2 κd hκ0 hκL).elim fun ē₀ hē ↦ ?_
  have hē₀ := hē.1
  have H2 := hē.2
  refine ⟨32 * a' * Real.exp (27 * (κd + 2)), ?_⟩
  have hT : ∀ᶠ M in Filter.map (L ^ ·) atTop, L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧ Odd M ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2) ≤ (M : ℝ) := by
    rw [Filter.eventually_map]
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt
      (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2))
      (by exact_mod_cast hL1 : (1 : ℝ) < L)
    filter_upwards [eventually_ge_atTop (j + 2)] with i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hdiv : L ^ (j + 2 + d) / L = L ^ (j + 1 + d) := by
      rw [show j + 2 + d = (j + 1 + d) + 1 by ring, pow_succ, Nat.mul_div_cancel _ (by omega)]
    refine ⟨dvd_pow_self L (by omega), by rw [hdiv]; exact hL.pow, ?_, hL.pow, ?_⟩
    · calc 4 * L < L * L := by nlinarith
        _ = L ^ 2 := (sq L).symm
        _ ≤ L ^ (j + 2 + d) := Nat.pow_le_pow_right (by omega) (by omega)
    · calc fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2) ≤ (L : ℝ) ^ j := hj.le
        _ ≤ (L : ℝ) ^ (j + 2 + d) :=
          pow_le_pow_right₀ (by exact_mod_cast hL1.le) (by omega)
        _ = ((L ^ (j + 2 + d) : ℕ) : ℝ) := by push_cast; rfl
  filter_upwards [HE, hT] with M hME hMT
  intro _
  have hLM := hMT.1
  have hMLodd := hMT.2.1
  have h4L := hMT.2.2.1
  have hModd := hMT.2.2.2.1
  have hthr := hMT.2.2.2.2
  refine (hME ε hε hεbar).elim fun ē₁ h₁ ↦ ?_
  refine (exists_chargeCeiling_contractionConditions hε (L : ℝ) (M : ℝ)).elim fun ē₂ h₂ ↦ ?_
  refine (exists_chargeCeiling_levelZeroDeterminantGain hε (M : ℝ)).elim fun ē₃ h₃ ↦ ?_
  have hē₁ := h₁.1
  have H1 := h₁.2
  have hē₂ := h₂.1
  have H3 := h₂.2
  have hē₃ := h₃.1
  have H4 := h₃.2
  refine ⟨min (min ē₁ ē₀) (min ē₂ ē₃), lt_min (lt_min hē₁ hē₀) (lt_min hē₂ hē₃),
    fun q hq hqē k K' _ m₀ αχ p₀ _ _ _ _ _ _ _ _ _ _ hk hK'o hK'L hvol hfix hm0 hm1 hp₀ hχ ↦
      ?_⟩
  have hq1 : q ≤ ē₁ := hqē.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq0 : q ≤ ē₀ := hqē.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq2 : q ≤ ē₂ := hqē.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq3 : q ≤ ē₃ := hqē.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hH3 := H3 q hq hq2
  have he4 := hH3.1
  have h160 := hH3.2.1
  have h9 := hH3.2.2.1
  have h90 := hH3.2.2.2
  have hH4 := H4 q hq hq3
  have hlog := hH4.1
  have hgain := hH4.2.2
  have hN : 13 * L ^ 2 * M ≤ L * (M * K') := by
    calc 13 * L ^ 2 * M = L * M * (13 * L) := by ring
      _ ≤ L * M * K' := Nat.mul_le_mul_left _ hK'L
      _ = L * (M * K') := by ring
  have hν : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) k
    positivity
  have hν48 : ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 * (48 * ((L ^ k * M : ℕ) : ℝ) ^ 3) =
      (M : ℝ) ^ 3 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) k
    push_cast at this ⊢
    have h' : (L : ℝ) ^ k ≠ 0 := this.ne'
    field_simp
  -- the one-rate correction and the determinant term at these data
  have hcorA := H1 q hq hq1 (k := k) (K' := K') m₀ (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (connectedPolymers (L * K')) p₀ 1
    (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
    le_rfl (by omega) hK'o hk (𝒴 := connectedPolymers (L * K')) (fun Y ↦ mem_connectedPolymers)
    hm0 hm1 (CT := reconstructionRowConstant L (1 - (L : ℝ)⁻¹)) (fun X ↦ mem_connectedPolymers)
    (by norm_num) rfl hν.le hν48 rfl (Λp := connectedPolymers (L * K'))
    (fun Y ↦ mem_connectedPolymers) (𝒳' := connectedPolymers (L * K'))
    (fun X ↦ mem_connectedPolymers) hp₀ (fun ν ↦ hχ _)
  have hdetA := (H2 (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl M K' hLM hMLodd
    h4L hthr hK'o (by omega) k m₀ hm0 hm1 q hq hq0 hlog he4 hgain hvol α hα0 αχ
    (fun I ↦ by rw [hχ I]; norm_num)
    (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
      (show L ^ k * M ≤ L * L ^ k * M by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
    (connectedPolymers (L * K')) (fun X ↦ mem_connectedPolymers))
  have hdet := hdetA.1
  have hdetn := hdetA.2.1
  have hdetr := hdetA.2.2
  simp only [reblockFamily_algebraMap] at hdet hdetn hdetr
  have hcL : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2) ≤ 1 / 16 := by
    have hc0 : 0 ≤ 61 * (sizeConst * count₀) := by
      unfold sizeConst count₀
      positivity
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hL1.le) (by linarith)) hc0).trans hLfl
  exact ⟨exists_mem_chamberRealSingleActivitySpace_restrictFamily_chamberSingleStepActivity_of_parts
      ρ L α bE M k K' m₀ q ε αχ p₀ hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9 h90 hN hκd1 hκd2
      hcL hfix hdet hdetn hdetr hcorA.1,
    norm_le_window_of_restrictFamily_chamberSingleStepActivity_of_parts ρ L α bE M k K' m₀ q ε αχ
      p₀ hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9 h90 hN hκd1 hκd2 hcL hfix hdet hdetn hdetr
      hcorA.1,
    norm_sub_le_window_of_restrictFamily_chamberSingleStepActivity_of_parts ρ L α bE M k K' m₀ q
      ε αχ p₀ hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9 h90 hN hκd1 hκd2 hcL hcorA.2⟩

end EveryRate

end AbelianGauge
