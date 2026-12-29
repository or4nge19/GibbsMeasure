/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepMembership

/-!
# The size line of the window estimates for the printed step map at levels `k ≥ 1`

The size line (b) of eq:rgfl-window-estimates
(QED3.tex 31a47c5 l.13566–13567, with its proof l.13574–13581) for the printed one-connection map
`Φ_k(m, E) = 𝓛(R E)^nat + 𝓛 E^det + E^*(m, E)` (lane QED-FLOW's `chamberSingleStepActivity`).

* `toReal_le_window_of_le_add_add`: the arithmetic of the three parts (the linear factor at most
  `1/16`, the two source ratios at most `e_{k+1}^ε`);
* `exists_chargeCeiling_activityNorm_restrictFamily_chamberSingleStepActivity_le_window`: (b) at
  every level `k ≥ 1` on `Ball_k(4)`, together with the membership (a), in the shape of the premise
  `hΦ` of `chamberTunedFlowPair_spec`. A REDUCTION on the cornered convention of lane C9-B's
  determinant term (its norm bound,
  `exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem`), at ONE decay rate
  (weaker than the print).

## References

* QED3.tex (31a47c5): §RG prop:rg-activity-contraction; §RGNL eq:rgnl-reblocked-determinant,
  prop:rgnl-scaled-correction; §RGFL eq:rgfl-window-estimates.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer OddCover SimpleGraph

section Window

/-- **The size line from the three parts** (the arithmetic of QED3.tex 31a47c5 l.13574–13581):
for `0 < q ≤ 1`, `L_h ≥ 1` and `0 ≤ 7ε ≤ 1/4`, let `a ≤ a_C + a_D + a_S` where `a_C` satisfies the
window bound `a_C / w' ≤ c_L (a_E / w)` with `c_L ≤ 1/16` (`w = q^{1/4-7ε}`,
`w' = (L_h q)^{1/4-7ε}`, `a_E` finite), `a_D ≤ c_d q^{1/4}` with the fixed charge condition
`c_d q^{2ε} ≤ 1`, and `a_S ≤ q^{1/4-6ε}`. Then `a ≤ w' (a_E / (16 w) + 2 (L_h q)^ε)`, in `ℝ`
through `toReal`. The two source terms are bounded through
`c_d q^{1/4} ≤ q^{1/4-2ε} ≤ q^{1/4-6ε} ≤ (L_h q)^{1/4-6ε} = w' (L_h q)^ε`. -/
theorem toReal_le_window_of_le_add_add {a aC aD aS aE : ℝ≥0∞} {q Lh cL cd ε : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hLh : 1 ≤ Lh) (hε : 0 ≤ ε) (hε7 : 7 * ε ≤ 1 / 4) (ha : a ≤ aC + aD + aS)
    (hE : aE ≠ ⊤)
    (hC : aC / ENNReal.ofReal ((Lh * q) ^ (1 / 4 - 7 * ε)) ≤
      ENNReal.ofReal cL * (aE / ENNReal.ofReal (q ^ (1 / 4 - 7 * ε))))
    (hcL : cL ≤ 1 / 16) (hD : aD ≤ ENNReal.ofReal (cd * q ^ (1 / 4 : ℝ)))
    (hcd : cd * q ^ (2 * ε) ≤ 1) (hS : aS ≤ ENNReal.ofReal (q ^ (1 / 4 - 6 * ε))) :
    a.toReal ≤ (Lh * q) ^ (1 / 4 - 7 * ε) *
      (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16 + 2 * (Lh * q) ^ ε) := by
  have hLq : 0 < Lh * q := mul_pos (by linarith) hq
  have hw : 0 < q ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos hq _
  have hw' : 0 < (Lh * q) ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos hLq _
  have hw0 : ENNReal.ofReal (q ^ (1 / 4 - 7 * ε)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hw
  have hw'0 : ENNReal.ofReal ((Lh * q) ^ (1 / 4 - 7 * ε)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hw'
  have hC' : aC ≤ ENNReal.ofReal cL * (aE / ENNReal.ofReal (q ^ (1 / 4 - 7 * ε))) *
      ENNReal.ofReal ((Lh * q) ^ (1 / 4 - 7 * ε)) :=
    (ENNReal.div_le_iff_le_mul (Or.inl hw'0) (Or.inl ENNReal.ofReal_ne_top)).1 hC
  have hfinC : ENNReal.ofReal cL * (aE / ENNReal.ofReal (q ^ (1 / 4 - 7 * ε))) *
      ENNReal.ofReal ((Lh * q) ^ (1 / 4 - 7 * ε)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.div_lt_top hE hw0).ne)
      ENNReal.ofReal_ne_top
  have hCr : aC.toReal ≤
      max cL 0 * (aE.toReal / q ^ (1 / 4 - 7 * ε)) * (Lh * q) ^ (1 / 4 - 7 * ε) := by
    have h := ENNReal.toReal_mono hfinC hC'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal hw.le,
      ENNReal.toReal_ofReal hw'.le, ENNReal.toReal_ofReal'] at h
  have hCfin : aC ≠ ⊤ := ne_top_of_le_ne_top hfinC hC'
  have hDfin : aD ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  have hSfin : aS ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
  have hDr : aD.toReal ≤ max (cd * q ^ (1 / 4 : ℝ)) 0 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
    rwa [ENNReal.toReal_ofReal'] at h
  have hSr : aS.toReal ≤ q ^ (1 / 4 - 6 * ε) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    rwa [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hq _).le] at h
  have hCD : aC + aD ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hCfin, hDfin⟩
  have har : a.toReal ≤ aC.toReal + aD.toReal + aS.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hCD, hSfin⟩) ha
    rwa [ENNReal.toReal_add hCD hSfin, ENNReal.toReal_add hCfin hDfin] at h
  have h26 : q ^ (1 / 4 - 2 * ε) ≤ q ^ (1 / 4 - 6 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith)
  have h6 : q ^ (1 / 4 - 6 * ε) ≤ (Lh * q) ^ (1 / 4 - 7 * ε) * (Lh * q) ^ ε := by
    rw [← Real.rpow_add hLq, show 1 / 4 - 7 * ε + ε = 1 / 4 - 6 * ε by ring]
    exact Real.rpow_le_rpow hq.le (le_mul_of_one_le_left hq.le hLh) (by linarith)
  have hD2 : max (cd * q ^ (1 / 4 : ℝ)) 0 ≤ q ^ (1 / 4 - 2 * ε) := by
    refine max_le ?_ (Real.rpow_pos_of_pos hq _).le
    have hsplit : q ^ (1 / 4 : ℝ) = q ^ (2 * ε) * q ^ (1 / 4 - 2 * ε) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_pos_of_pos hq _).le hcd
  have hx : 0 ≤ aE.toReal / q ^ (1 / 4 - 7 * ε) := div_nonneg ENNReal.toReal_nonneg hw.le
  have hC2 : max cL 0 * (aE.toReal / q ^ (1 / 4 - 7 * ε)) * (Lh * q) ^ (1 / 4 - 7 * ε) ≤
      (Lh * q) ^ (1 / 4 - 7 * ε) * (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16) :=
    calc max cL 0 * (aE.toReal / q ^ (1 / 4 - 7 * ε)) * (Lh * q) ^ (1 / 4 - 7 * ε) ≤
          1 / 16 * (aE.toReal / q ^ (1 / 4 - 7 * ε)) * (Lh * q) ^ (1 / 4 - 7 * ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (max_le hcL (by norm_num)) hx)
          hw'.le
      _ = (Lh * q) ^ (1 / 4 - 7 * ε) * (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16) := by ring
  have hR : (Lh * q) ^ (1 / 4 - 7 * ε) *
      (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16 + 2 * (Lh * q) ^ ε) =
      (Lh * q) ^ (1 / 4 - 7 * ε) * (aE.toReal / q ^ (1 / 4 - 7 * ε) / 16) +
        2 * ((Lh * q) ^ (1 / 4 - 7 * ε) * (Lh * q) ^ ε) := by ring
  rw [hR]
  linarith [hCr, hDr, hSr, har, h26, h6, hD2, hC2]

end Window

section Size

/-- REDUCTION, NAMED FIRST: the determinant part is read through the norm bound of lane C9-B's
`exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem`, which is stated for
the cornered convention of the determinant term. WEAKER than the print: at ONE decay rate `κ_d`
(the existential rate of the one-connection correction
`exists_restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace`), not at every
rate of eq:rg-contraction-polymer-parameters. READING / OPEN for the contraction part: the print
does not write the contraction on the one-connection space `K_k` on which eq:rgfl-window-estimates
is stated (l.13552–13573); it cites the pair statement prop:rg-activity-contraction (l.10013–10039,
eq:rg-contraction-window l.10032–10036, cited at l.13579–13581), whose proof (l.10041–10203) is on
the pair spaces, and the restriction sentences (l.8673–8678, l.10037–10038, l.13544–13546), which
bound only restrictions of pair activities; the contraction on `K_k` is that proof read at one
connection.

**The size line (b) of eq:rgfl-window-estimates for `Φ_k` at every level
`k ≥ 1`** (QED3.tex 31a47c5 l.13566–13567, proof l.13574–13581), with the membership (a): with the
quantifiers and data of
`exists_chargeCeiling_restrictFamily_chamberSingleStepActivity_mem_chamberSingleActivitySpace`, the
printed parameter choice `c_fl L^{-3/8+6ε̄} ≤ 1/16` (`c_fl = 61 c_X K₀`, l.10187–10188, l.13377)
for the fixed `L`, the constant `C_d = determinantCalibConst C^F 0 0 M` of the determinant term
(one `C^F` for each `ε`, before the cube side) and the printed fixed charge condition
`8 c_rb L³ C_d M³ e_k^{2ε} ≤ 1` (l.12689–12691) as hypotheses, for every `(m, E) ∈ Ball_k(4)` (the
print states the line on the unit ball, l.13555–13556, which is contained in it): the restriction
of `Φ_k(m, E)` to `R̃_{k+1}` lies in `K_{k+1}^ℂ` and
`‖Φ_k(m, E)‖_{k+1} ≤ w_{k+1}^E (‖E‖_k / (16 w_k^E) + 2 e_{k+1}^ε)`, `w_j^E = e_j^{1/4-7ε}`,
`e_k = q`, `e_{k+1} = L^{1/2} q` (finite norms, written in `ℝ` as the premise `hΦ` of
`chamberTunedFlowPair_spec`). Proof: the three parts (`chamberSingleStepActivity_eq_add`), the
triangle inequality, the window form of the contraction on `K_k` with its linear factor
`c_fl L^{-3/8+11ε/2} ≤ c_fl L^{-3/8+6ε̄} ≤ 1/16`, the determinant norm
`8 c_rb L³ C_d M³ q^{1/4}` with the fixed charge condition, the correction's norm `q^{1/4-6ε}`
(both source terms at most `q^{1/4-6ε} ≤ w_{k+1}^E e_{k+1}^ε`),
`toReal_le_window_of_le_add_add`. -/
theorem exists_chargeCeiling_activityNorm_restrictFamily_chamberSingleStepActivity_le_window
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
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
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false],
      1 ≤ k → Odd K' → 13 * L ≤ K' → (M : ℝ) * (-Real.log q) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF 0 0 M * (M : ℝ) ^ 3 *
        q ^ (2 * ε) ≤ 1 →
      0 ≤ m₀ → m₀ ≤ 1 / (L ^ k : ℕ) → p₀ ≤ q ^ (-ε / 4) →
      (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
      ∀ (m : ℝ) (E : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
        (connectionThreshold q ε 3) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ E ≤ ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) →
      |m| ≤ 4 * q ^ (3 / 4 - 8 * ε) →
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m E Y A) ∈
        chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
          ((L : ℝ) * M) ∧
      (activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
        (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m E Y A))).toReal ≤
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 7 * ε) *
          ((activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
            (ofLex g).1) κd (size (L * K')) Set.univ E).toReal / q ^ (1 / 4 - 7 * ε) / 16 +
          2 * ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ ε) := by
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  obtain ⟨κd, hκd1, hκd2, HE⟩ :=
    exists_restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace
      ![6, 6 * √2, 6 * √2, 6] ρ sum_smul_bondDirection_standard hρ standardWeights_pos
      (by rw [show (Fin.last (2 + 1) : Fin 4) = 3 from rfl]; norm_num)
      (abs_le.2 ⟨by linarith, hρ1⟩) L hL hL8 hα0 hα1 hα0 hα1 bE hbE
  have hd0 : 0 ≤ decay₀ := by
    unfold decay₀
    have := Real.log_nonneg (show (1 : ℝ) ≤ 72 by norm_num)
    positivity
  have hκ0 : decay₀ ≤ κd := by linarith
  have hκL : κd ≤ L * (κd - decay₀ - 1) := by
    have h : (L : ℝ) * (κd - 6 * decay₀ - 4) ≤ L * (κd - decay₀ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  refine ⟨κd, hκd1, hκd2, fun ε hε hεbar hα ↦ ?_⟩
  obtain ⟨γd, -, a', -, -, H⟩ :=
    exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem hρ hρ1 L hL hL5 hε
      hεbar hαh0 hαh1
  obtain ⟨ē₀, hē₀, H2⟩ := H κd hκ0 hκL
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
  obtain ⟨hLM, hMLodd, h4L, hModd, hthr⟩ := hMT
  obtain ⟨ē₁, hē₁, H1⟩ := hME ε hε hεbar
  obtain ⟨ē₂, hē₂, H3⟩ := exists_chargeCeiling_contractionConditions hε (L : ℝ) (M : ℝ)
  obtain ⟨ē₃, hē₃, H4⟩ := exists_chargeCeiling_levelZeroDeterminantGain hε (M : ℝ)
  refine ⟨min (min ē₁ ē₀) (min ē₂ ē₃), lt_min (lt_min hē₁ hē₀) (lt_min hē₂ hē₃),
    fun q hq hqē k K' _ m₀ αχ p₀ _ _ _ _ _ _ _ _ hk hK'o hK'L hvol hfix hm0 hm1 hp₀ hχ m E hE hEB
      hm ↦ ?_⟩
  have hq1 : q ≤ ē₁ := hqē.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq0 : q ≤ ē₀ := hqē.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq2 : q ≤ ē₂ := hqē.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq3 : q ≤ ē₃ := hqē.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨he4, h160, h9, h90⟩ := H3 q hq hq2
  obtain ⟨hlog, -, hgain⟩ := H4 q hq hq3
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
  -- the contraction on `K_k`
  have hconA := (chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace
    (n := L ^ k) (L := L) (M := M) (Nc := K') hL.pow hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9
    h90 hN hκd1 hκd2 hν hE)
  obtain ⟨hcon, -, -, hwin, -⟩ := hconA
  -- the determinant term of lane C9-B, bridged to the determinant summand
  have hdetA := (H2 (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl M K' hLM hMLodd h4L hthr
    hK'o (by omega) k m₀ hm0 hm1 q hq hq0 hlog he4 hgain hvol α hα0 αχ
    (fun I ↦ by rw [hχ I]; norm_num)
    (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
      (show L ^ k * M ≤ L * L ^ k * M by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
    (connectedPolymers (L * K')) (fun X ↦ mem_connectedPolymers))
  have hdet := hdetA.1
  have hdetn := hdetA.2.1
  simp only [reblockFamily_algebraMap] at hdet hdetn
  -- the one-connection correction
  have hcorA := (H1 q hq hq1 (k := k) (K' := K') m₀ (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (connectedPolymers (L * K')) p₀ 1
    (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
    le_rfl (by omega) hK'o hk (𝒴 := connectedPolymers (L * K')) (fun Y ↦ mem_connectedPolymers)
    hm0 hm1 (CT := reconstructionRowConstant L (1 - (L : ℝ)⁻¹)) (fun X ↦ mem_connectedPolymers)
    (by norm_num) rfl hν.le hν48 rfl (Λp := connectedPolymers (L * K'))
    (fun Y ↦ mem_connectedPolymers) (𝒳' := connectedPolymers (L * K'))
    (fun X ↦ mem_connectedPolymers) hp₀ (fun ν ↦ hχ _) (m : ℂ) E hE hEB
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hm))
  have hcor := hcorA.1
  have hcorn := hcorA.2.1
  have hsplit : restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (fun Y A ↦ chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m E Y A) =
    restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (fun Y A ↦ chamberContraction (rfl : M * K' = M * K') q α (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (polymerLiftSign (L ^ k * M) (L * K')) (connectedPolymers (L * K'))
        (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ E X ζ.1) Y (A, 0)) +
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (fun Y A ↦ algebraMap ℂ _ (∑ X ∈ connectedPolymers (L * K') with
        X.image (torusCoarse L K') = Y, determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ)
          X (connectionScale L (L ^ k) (M * K') (A, 0)))) +
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
        (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
        (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
        (m : ℂ) E) := by
    funext Y A
    simp only [restrictFamily, Pi.add_apply]
    exact chamberSingleStepActivity_eq_add ρ L α bE M k K' m₀ q ε αχ p₀ m E Y A
  rw [hsplit]
  refine ⟨add_mem (add_mem hcon hdet) hcor, ?_⟩
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hwn : 0 ≤ fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    activityLegWeight_nonneg (Real.rpow_pos_of_pos he' _).le (Real.rpow_pos_of_pos he' _).le _
  have hq1 : q ≤ 1 := by
    by_contra h
    have h' := Real.one_lt_rpow (lt_of_not_ge h) hε
    linarith
  have hLh : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hL1.le) (by norm_num)
  have hcL : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2) ≤ 1 / 16 := by
    have hc0 : 0 ≤ 61 * (sizeConst * count₀) := by
      unfold sizeConst count₀
      positivity
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hL1.le) (by linarith)) hc0).trans hLfl
  exact toReal_le_window_of_le_add_add hq hq1 hLh hε.le (by linarith)
    ((activityNorm_add_le hwn _ _).trans (add_le_add (activityNorm_add_le hwn _ _) le_rfl))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEB) hwin hcL hdetn hfix hcorn


end Size

end AbelianGauge
