/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellLogDisc
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedWitness

/-!
# A witness of the one-cell free logarithm on the printed disc

`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam` (prop:interacting-one-cell, QED3.tex
31a47c5 l.18195–18200 at `θ = 0`) APPLIED at a datum where all its hypotheses hold jointly, at
its own constants (the threshold `a'`, the ceiling `ē₀`, `𝒮` and `M₀`, taken once).

* `exists_ceiling_mul_rpow_le_half`: a ceiling below `ē₀` under which `G x^{2ε} ≤ 1/2`.
* `exists_analyticOnNhd_oneCellFreeLog_seam_witness`: the witness.

## References

* QED3.tex 31a47c5: l.17133–17158, l.17923, l.18189–18200.
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **A charge ceiling for a condition `G x^{2ε} ≤ 1/2`**: for `G, ε, c, ē₀ > 0` there is
`0 < ē₁ ≤ ē₀` such that every `0 < x ≤ ē₁ c` has `G x^{2ε} ≤ 1/2`
(`ē₁ = min ē₀ ((2G)^{-1/(2ε)}/c)`). -/
theorem exists_ceiling_mul_rpow_le_half {G ε c ē₀ : ℝ} (hG : 0 < G) (hε : 0 < ε) (hc : 0 < c)
    (hē₀ : 0 < ē₀) : ∃ ē₁ : ℝ, 0 < ē₁ ∧ ē₁ ≤ ē₀ ∧
      ∀ x : ℝ, 0 < x → x ≤ ē₁ * c → G * x ^ (2 * ε) ≤ 1 / 2 := by
  have h2G : 0 < (2 * G)⁻¹ := inv_pos.2 (by linarith)
  have hy : 0 < (2 * G)⁻¹ ^ (1 / (2 * ε)) := Real.rpow_pos_of_pos h2G _
  refine ⟨min ē₀ ((2 * G)⁻¹ ^ (1 / (2 * ε)) / c), lt_min hē₀ (div_pos hy hc), min_le_left _ _,
    fun x hx hxc ↦ ?_⟩
  have h1 : x ≤ (2 * G)⁻¹ ^ (1 / (2 * ε)) :=
    hxc.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le).trans_eq
      (div_mul_cancel₀ _ hc.ne'))
  have h2 : x ^ (2 * ε) ≤ ((2 * G)⁻¹ ^ (1 / (2 * ε))) ^ (2 * ε) :=
    Real.rpow_le_rpow hx.le h1 (by linarith)
  have h3 : ((2 * G)⁻¹ ^ (1 / (2 * ε))) ^ (2 * ε) = (2 * G)⁻¹ := by
    rw [← Real.rpow_mul h2G.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
  calc G * x ^ (2 * ε) ≤ G * (2 * G)⁻¹ := mul_le_mul_of_nonneg_left (h2.trans h3.le) hG.le
    _ = 1 / 2 := by
      rw [mul_inv, ← mul_assoc, mul_comm G 2⁻¹, mul_assoc, mul_inv_cancel₀ hG.ne', mul_one,
        one_div]

/-- **The one-cell free logarithm on the printed disc, APPLIED** (witness of
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam`; QED3.tex 31a47c5 l.18195–18200 at
`θ = 0`, under l.18190). A WITNESS BY ITS PROOF: the constants of the theorem are taken once and
its body is applied, but the statement shows only features of the datum and the conclusion; that
the hypotheses of the theorem hold at the datum at its constants (the threshold, the ceiling,
`M₀ ≤ L^m`, l.18190 at `𝒮`) is in the proof, not in the statement. NOT shown, said first: that
`ℓ₀` is not constant or not zero; evenness,
reality, the independence of the cell and of the placement (l.18200–18202) and the bounds
l.18204–18208; that the datum's `η` is `L^{-K}`, or that the print's frame implies the theorem's
existential constants; the calibrated `𝒮` (l.17440); the twisted base `g_D^θ`; a charge other than
`q = e_*` (the hypothesis `|q| ≤ e_*` is used at equality). Shown: for odd `L ≥ 5`, `0 < ε ≤ 1`,
`0 < α_h < 1` and every stop level `k ≥ 1`, the theorem is applied AT ITS OWN CONSTANTS (`a'`,
`ē₀`, `𝒮`, `M₀`, taken once) at the frame of `exists_probeGain_stop_markedField_witness` (as in
`exists_probeGain_flowFrame_witness`: `K = k + 1`, the smooth bump, an admitted placement, the
nonzero copy `ĉ` of the cell `0`), with its threshold at `max a' (M₀/(108 π C_V))` (so the
threshold of the theorem and `M₀ ≤ L^m` hold), its ceiling at `ē₁ ≤ ē₀` of
`exists_ceiling_mul_rpow_le_half` (so l.18190 holds at the theorem's `𝒮`, `μ₋ = 1`), the masses
`depthMass L 1 K` (`m̄ = 1`), the characters `α_χ = π/e_j`, the coarse mass `μ = μ₋ = 1`, the
coarse charge `q = e_*` and the antiperiodic seam character `α_s = π/e_*`; the radius is
positive. -/
theorem exists_analyticOnNhd_oneCellFreeLog_seam_witness {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (m T K : ℕ) (mbar : ℝ) (ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
      (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) (h es B μ q : ℝ) (αs : Set.powersetCard (Fin 3) 1 → ℝ),
      K = k + 1 ∧ mbar = 1 ∧ (∀ j < k, 0 < ej j ∧ ∀ I, αχ j I = Real.pi / ej j) ∧ ĉ ≠ 0 ∧
      (∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (η e : ℝ) (p : ℕ) (v : ProbeSpace), ∀ l,
        ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l)) ∧
      0 < es ∧ μ = 1 ∧ q = es ∧ (∀ I, αs I = Real.pi / es) ∧
      0 < es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ∧
      AnalyticOnNhd ℂ (fun t : ℂ ↦ (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
            (depthMass L mbar K) (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ))) +
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q
              (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))
            (chamberSitePhase L k q
              (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs)))⁻¹ *
            ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))
              (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
                chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))) -
              (coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                  (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q
                  (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))
                (chamberSitePhase L k q
                  (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αs))))) ^
              i).trace / i)
        (Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) := by
  obtain ⟨a', ha', ē₀, hē₀, 𝒮, h𝒮, M₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_seam hρ hρ1 L hL hL5 hε hε1 hαh0 hαh1
  have h5 : (5 : ℝ) ≤ L := by exact_mod_cast hL5
  have hL0 : (0 : ℝ) < L := by linarith
  have hk0 : 0 < k := hk
  have hG : 0 < 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) := by
    have h1 : 0 < (1 - (L : ℝ)⁻¹)⁻¹ :=
      inv_pos.2 (by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < L)])
    have h2 : 0 < 𝒮 ^ 2 := pow_pos (zero_lt_one.trans_le h𝒮) 2
    exact mul_pos (mul_pos two_pos (add_pos h1 (by norm_num))) (mul_pos (by norm_num) h2)
  obtain ⟨ē₁, hē₁, hē₁₀, hē₁c⟩ := exists_ceiling_mul_rpow_le_half hG hε
    (Real.rpow_pos_of_pos hL0 (((k - 0 : ℕ) : ℝ) / 2)) hē₀
  obtain ⟨_, _, _, _, m, T, K, hK, hLM, hoddM, h4, hthr, _, _, hlev, hside, g, z, η, r,
    B, _, hη, hr, hB, hg, hgz, hB₁, hB₂, hη1, p, v, hp, hadm, F, _, _, _, h0F, _, _, hcopy, _, as,
    es, h, _, _, e, _, _, _, hh, he, _, has, hash, hes, hes1, _, _, _, _, ej, _, aj, hdata,
    haj, _⟩ := exists_probeGain_stop_markedField_witness hL hL5 k
      (max a' (M₀ / (108 * Real.pi * (2 * Real.exp 1 * (42 + 6 * 1))))) 0 ē₁ ε hē₁
  rw [zero_add] at hthr
  have hCV : (0 : ℝ) < 2 * Real.exp 1 * (42 + 6 * 1) := by positivity
  have hthr' : fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) :=
    (fermionThreshold_mono hCV.le ha' (le_max_left _ _)).trans hthr
  have hM₀ : M₀ ≤ ((L ^ m : ℕ) : ℝ) := by
    have h1 := mul_exp_le_of_fermionThreshold_le (κw := 0) hCV (le_max_of_le_left ha')
      (le_max_right _ _) (by norm_num) hthr
    rwa [mul_zero, Real.exp_zero, mul_one] at h1
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v g 0) (LatticeLink.equivCubicalCell l) :=
    ⟨_, fun _ ↦ rfl⟩
  have hĉ0 : ĉ ≠ 0 := by
    obtain ⟨l0, hl0⟩ := hcopy 0 h0F
    intro h0
    have h1 := congrFun h0 l0
    rw [Pi.zero_apply, hĉ] at h1
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hLk).ne'))
      hl0 h1
  have hdata' : ∀ j < k, 0 < ej j ∧ ej j ≤ ē₀ ∧ ∀ _I : Set.powersetCard (Fin 3) 1,
      Complex.exp (Complex.I * ej j * ((Real.pi / ej j : ℝ) : ℂ)) ^ 2 = 1 := by
    intro j hj
    have hej := (hdata j hj).2.2.1
    have hej0 : (ej j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hej.ne'
    refine ⟨hej, (hdata j hj).2.2.2.1.trans hē₁₀, fun _ ↦ ?_⟩
    have e1 : Complex.I * (ej j : ℂ) * ((Real.pi / ej j : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      rw [mul_assoc, mul_comm (ej j : ℂ), Complex.ofReal_div, div_mul_cancel₀ _ hej0, mul_comm]
    rw [e1, Complex.exp_pi_mul_I]
    norm_num
  have has0 : 0 < as := by
    rw [← has]
    exact mul_pos hη hLk
  have hes0 : 0 < es := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 has0)
  have hash' : as ≤ h := by
    rcases hash with h1 | h1
    · rw [h1]
      exact div_le_self hh.le (by linarith)
    · rw [h1]
      exact div_le_self hh.le (one_le_pow₀ (by linarith))
  have hesh : es ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hash') he.le
  have hah : η * ((L ^ k : ℕ) : ℝ) ≤ h := by
    rw [has]
    exact hash'
  have hK' : 2 ≤ chamberFlowSide L m T K k := by
    by_contra hcon
    have h1 : chamberFlowSide L m T K k ≤ 1 := by omega
    have h2 : L * chamberFlowSide L m T K k ≤ L :=
      (Nat.mul_le_mul_left L h1).trans_eq (mul_one L)
    have h3 : ((L * chamberFlowSide L m T K k : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
    linarith
  have hesc : es ≤ ē₁ * (L : ℝ) ^ (((k - 0 : ℕ) : ℝ) / 2) := by
    rw [← (haj 0 hk0).2.2]
    exact mul_le_mul_of_nonneg_right (hdata 0 hk0).2.2.2.1 (Real.rpow_pos_of_pos hL0 _).le
  have hcond := hē₁c es hes0 hesc
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have h13 : 0 < 1 + h + 3 * h ^ 2 := by
    have := sq_nonneg h
    linarith
  refine ⟨m, T, K, 1, ej, fun j _ ↦ Real.pi / ej j, ĉ, h, es, B, 1, es, fun _ ↦ Real.pi / es, hK,
    rfl, fun j hj ↦ ⟨(hdata j hj).2.2.1, fun _ ↦ rfl⟩, hĉ0, ⟨g, η, e, p, v, hĉ⟩, hes0, rfl, rfl,
    fun _ ↦ rfl, div_pos (Real.rpow_pos_of_pos hes0 _)
      (mul_pos hsh (mul_pos (mul_pos (mul_pos two_pos hsh) h13) hB)), ?_⟩
  exact H m T K k hLM hoddM h4 hthr' hlev 1 one_pos ej (fun j _ ↦ Real.pi / ej j) hdata' g z η r B
    hη hη1 hr hB hg hgz hB₁ hB₂ p v 0 hp hadm h e es he hes0 hes1 hesh hah
    (fun j hj ↦ (haj j hj).2.2) ĉ hĉ hk hM₀ hK' 1 1 one_pos le_rfl le_rfl es
    (fun _ ↦ Real.pi / es) (abs_of_pos hes0).le hcond

end AbelianGauge
