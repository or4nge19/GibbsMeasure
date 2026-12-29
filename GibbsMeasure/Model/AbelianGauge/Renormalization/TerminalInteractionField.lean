/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInteractionConstant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderCalibrated
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCalibrationWilson

/-!
# The evaluated interaction at the photon field of a twisted block field

QED3_supplement.tex, Theorem 5.16, proof, Step 9, first display (l.4596–4600), in the form of
Proposition 6.2, proof, Step 1 (l.5150: "in Step 9, the bound on `∑_X E_{k⋆}` in the norm
`|·|_{aw₂}`", carried out at `A_{k⋆} = A' = A + c_θ`). `TerminalInteractionConstant` has the
bound at a constant field. Here the field is the photon field of `A^g + c_θ` for a real block
field `A^g` whose photon field is small in lattice units: the field rows of both substitutions
are `exists_sum_norm_evalMatrix_chamberPhotonField_le_wilson` (QED3.tex 31a47c5
eq:interacting-global-field-rows l.17424–17431 at the connection of eq:terminal-common-gauge
l.14871–14875), and the weight is `aw₂ = C₀⁻¹ q^{-1/4+ε}` for every `C₀ ≥ 4 𝒮`.

* `AbelianGauge.weightedCoeffNorm_chamberStepInteraction_le_of_rows`: the bound from the rows.
* `AbelianGauge.exists_weightedCoeffNorm_chamberStepInteraction_photonField_le_wilson`: at every
  Wilson parameter `ρ > 0`; the statement at `ρ = 1/2`
  (`exists_weightedCoeffNorm_chamberStepInteraction_photonField_le`) is its instance.

## References

* QED3_supplement.tex: l.4596–4600, l.5139–5152.
* QED3.tex 31a47c5: l.14871–14877, l.14937–14946, l.17424–17431.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm ZMod

namespace AbelianGauge

open Extraction Polymer

/-- REDUCTION, NOT the source statement. PREMISES, named first: (ROWS) the column sums of both
substitution matrices at `B = 𝒜 + A_χ` are at most `C₀` (QED3.tex 31a47c5
eq:interacting-global-field-rows l.17424–17431); (DOMAIN) the pair `(𝒜, 0)` lies in the
connection domain of the activity.

**The evaluated interaction of a pair activity at a field with bounded rows** (QED3.tex
31a47c5 l.14937–14946; QED3_supplement.tex l.4596–4600): for every pair activity `E`, mass
`m`, character and link field `𝒜`, at the weight `C₀⁻¹ q^{-1/4+ε}`,
`‖I_k^x[m, E](𝒜, 0)‖ ≤ 4 |m| N³ q^{2(-1/4+ε)} + ‖E‖ K_pol (N/M)³`. The polymer count and the
comparison of the weights are discharged; no bound on the activity is assumed. -/
theorem weightedCoeffNorm_chamberStepInteraction_le_of_rows (ρ : ℝ) (L : ℕ) [NeZero L]
    (k N M K' : ℕ) [NeZero N] [NeZero M] [NeZero K'] (μ α : ℝ) {q ε κ C₀ : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hε : 0 ≤ ε) (hκ : decay₀ ≤ κ) (hC : 0 < C₀)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * N) (L ^ k * M) (Fin 2 ⊕ Fin 2))] :
    haveI := fact_activityLegWeight_pos
      (N := L ^ k * N) (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (ε := ε) hq
    ∀ (E : chamberRealActivitySpace (L ^ k) N M K' q ε α κ ((L : ℝ) * M)) (ms : ℂ)
      (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
      (𝒜 : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ),
    (𝒜, 0) ∈ connectionDomain (ι := Fin 3) (L ^ k) N M ((L : ℝ) * M) α
      (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
      (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
    (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (torusCast (L ^ k * N)) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC q (𝒜 + 0 + chamberSeamField (L ^ k * N) αχ))
      (chamberSitePhase L k q (𝒜 + 0 + chamberSeamField (L ^ k * N) αχ)))
      (chamberPairQuotient L k (L ^ k * M) q α (𝒜 + 0 + chamberSeamField (L ^ k * N) αχ))
      i j‖ ≤ C₀) →
    (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (torusCast (L ^ k * N)) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC q (𝒜 + 0 + chamberSeamField (L ^ k * N) αχ))
      (chamberSitePhase L k q (𝒜 + 0 + chamberSeamField (L ^ k * N) αχ)))
      (chamberPairQuotient L k (L ^ k * M) q α (-(𝒜 + 0 + chamberSeamField (L ^ k * N) αχ)))
      i j‖ ≤ C₀) →
    weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (fun _ ↦ C₀⁻¹ * q ^ (-1 / 4 + ε))
      (chamberStepInteraction ρ μ L k N (L ^ k * M) rfl
        (fun x ↦ cubeIndex (L ^ k * M) K' x.1) q α αχ ms (connectedPolymers K')
        (extendFamily _ E.1.1) 𝒜 0) ≤
      4 * ‖ms‖ * (N : ℝ) ^ 3 * (q ^ (-1 / 4 + ε)) ^ 2 + ‖E‖ * (count₀ * (K' : ℝ) ^ 3) := by
  have := fact_activityLegWeight_pos
    (N := L ^ k * N) (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (ε := ε) hq
  have hw : ∀ g : ActivityLeg (L ^ k * N) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      C₀ * (C₀⁻¹ * q ^ (-1 / 4 + ε)) ≤
        activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1 := by
    intro g
    rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
    rcases (ofLex g).1 with ξ | ζ
    · exact Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith only [hε])
    · exact le_rfl
  have hne : ∀ Z ∈ connectedPolymers K', Z.Nonempty := by
    intro Z hZ
    obtain ⟨⟨x, hx⟩⟩ := (mem_connectedPolymers.1 hZ).nonempty
    exact ⟨x, hx⟩
  have hcount : ∀ c, ∑ Z ∈ connectedPolymers K' with c ∈ Z,
      Real.exp (-κ * size K' Z) ≤ count₀ := by
    intro c
    exact sum_exp_neg_mul_size_le c _ (fun Z hZ ↦
      ⟨(mem_filter.1 hZ).2, mem_connectedPolymers.1 (mem_filter.1 hZ).1⟩) hκ
  have ha : 0 ≤ C₀⁻¹ * q ^ (-1 / 4 + ε) :=
    mul_nonneg (inv_nonneg.2 hC.le) (Real.rpow_pos_of_pos hq _).le
  intro E ms αχ 𝒜 hζ hH hHb
  have hn := chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le hq E le_rfl
  have hn' : activityNorm
      (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
      κ (size K')
      (connectionDomain (ι := Fin 3) (L ^ k) N M ((L : ℝ) * M) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
        (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)))
      (extendFamily _ E.1.1) ≤ ENNReal.ofReal ‖E‖ := by
    rw [← activityNorm_restrictFamily, restrictFamily_extendFamily]
    exact hn
  have hI := weightedCoeffNorm_chamberStepInteraction_le ρ μ L k N (L ^ k * M) rfl
    (fun x ↦ cubeIndex (L ^ k * M) K' x.1) q α αχ ms (connectedPolymers K')
    (extendFamily _ E.1.1) 𝒜 0 hn' hζ (M₀ := ‖ms‖) le_rfl (norm_nonneg E) ha hC.le hH hHb hw hne
    hcount
  rw [mul_inv_cancel_left₀ hC.ne'] at hI
  simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow] using hI

/-- REDUCTION, NOT the source statement. PREMISES, named first: (PHOTON) the photon field of
`A^g` is at most `L^{-k} ε_B` in lattice units on every link, with `ε_B ≤ c_δ`
(`photonBound_terminalCalibConst` delivers it at the stop, QED3.tex 31a47c5 l.14864–14877);
(DOMAIN) the pair `(H_k^ph(A^g + c_θ), 0)` lies in the connection domain of the activity
(`exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow` delivers
it at the stop). WEAKER than the print, besides: `𝒮`, `M₀`, `c_δ` existential after `ρ` and the
Hölder exponent `α`; the carrier's geometric window.

**The evaluated interaction at the photon field of `A^g + c_θ`, at every Wilson parameter
`ρ > 0`** (QED3_supplement.tex l.4596–4600 at a general block field, l.5150; the supplement's
Wilson parameter `0 < ρ < 1`, l.73): for every pair activity `E`, every mass `m`, every twist `θ`
and character, at the weight `C₀⁻¹ q^{-1/4+ε}` with `C₀ ≥ 4 𝒮`,
`‖I_k^x[m, E](H_k^ph(A^g + c_θ), 0)‖ ≤ 4 |m| N³ q^{2(-1/4+ε)} + ‖E‖ K_pol (N/M)³`. No bound on
the activity is assumed; the field rows
(`exists_sum_norm_evalMatrix_chamberPhotonField_le_wilson`) and the polymer count are
discharged. GENERALISATION of the statement at `ρ = 1/2`, which is its instance below; the proof
uses of `ρ` only `ρ > 0` (the field rows). -/
theorem exists_weightedCoeffNorm_chamberStepInteraction_photonField_le_wilson {ρ : ℝ}
    (hρ : 0 < ρ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L →
      ∀ (k N M K' : ℕ) [NeZero N] [NeZero M] [NeZero K'], 1 ≤ k →
      M * K' = N → Odd M → 4 < M → 3 * M + 1 ≤ N → M₀ ≤ M →
      ∀ (μ q ε κ C₀ : ℝ), 0 ≤ μ → μ ≤ 1 → ∀ hq : 0 < q, q ≤ 1 → 0 ≤ ε → decay₀ ≤ κ →
      4 * 𝒮 ≤ C₀ →
      ∀ [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ k * N) (L ^ k * M) (Fin 2 ⊕ Fin 2))],
      haveI := fact_activityLegWeight_pos
        (N := L ^ k * N) (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (ε := ε) hq
      ∀ (E : chamberRealActivitySpace (L ^ k) N M K' q ε α κ ((L : ℝ) * M)) (ms : ℂ)
        (θ : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (Ag : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (εB : ℝ),
      (∀ l, |q * linkTransport ((towerSize_eq k).trans (rfl : L ^ k * N = L ^ k * N).symm)
        (lineLandauMinimizer L N k Ag) l| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB) → εB ≤ cδ →
      (chamberPhotonField L k N rfl (Ag + fun l ↦ θ l.dir / (q * N)), 0) ∈
        connectionDomain (ι := Fin 3) (L ^ k) N M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (fun _ ↦ C₀⁻¹ * q ^ (-1 / 4 + ε))
        (chamberStepInteraction ρ μ L k N (L ^ k * M) rfl
          (fun x ↦ cubeIndex (L ^ k * M) K' x.1) q α αχ ms (connectedPolymers K')
          (extendFamily _ E.1.1)
          (chamberPhotonField L k N rfl (Ag + fun l ↦ θ l.dir / (q * N))) 0) ≤
        4 * ‖ms‖ * (N : ℝ) ^ 3 * (q ^ (-1 / 4 + ε)) ^ 2 + ‖E‖ * (count₀ * (K' : ℝ) ^ 3) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_sum_norm_evalMatrix_chamberPhotonField_le_wilson hρ hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, ?_⟩
  intro L _ hLo hL k N M K' _ _ _ hk hNK hMo hM4 hN3 hM₀ μ q ε κ C₀ hμ hμ1 hq hq1 hε hκ hC₀ _ _
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hLkr : (0 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hC : 0 < C₀ := by linarith only [h𝒮, hC₀]
  have hsc : (L ^ k * M) * K' = L ^ k * N := by rw [mul_assoc, hNK]
  have hodd : Odd (L ^ k * M / L ^ k) := by
    rw [Nat.mul_div_cancel_left M hLk]
    exact hMo
  have h3 : 3 * (L ^ k * M) + L ^ k ≤ L ^ k * N := by nlinarith only [hN3, hLk]
  have h4 : 4 * L ^ k < L ^ k * M := by nlinarith only [hM4, hLk]
  have hMrow : M₀ * ((L ^ k : ℕ) : ℝ) ≤ ((L ^ k * M : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hM₀ hLkr
  have key := weightedCoeffNorm_chamberStepInteraction_le_of_rows ρ L k N M K' μ α hq hq1
    hε hκ hC
  intro E ms θ αχ Ag εB hph hεδ hζ
  have hrows := H L hLo hL k hk N rfl μ hμ hμ1 (L ^ k * M) K' hsc
    (dvd_mul_right _ _) hodd h3 h4 hMrow q θ αχ Ag εB hph hεδ
  exact key E ms αχ _ hζ (fun j ↦ (hrows.1 j).trans hC₀) (fun j ↦ (hrows.2 j).trans hC₀)

/-- **The evaluated interaction at the photon field of `A^g + c_θ`, at `ρ = 1/2`** (the value
QED3.tex 31a47c5 l.949–950 fixes for the continuum theorem): the instance `ρ = 1/2` of
`exists_weightedCoeffNorm_chamberStepInteraction_photonField_le_wilson`, with its premises and
its weaker-than-print items. -/
theorem exists_weightedCoeffNorm_chamberStepInteraction_photonField_le {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L →
      ∀ (k N M K' : ℕ) [NeZero N] [NeZero M] [NeZero K'], 1 ≤ k →
      M * K' = N → Odd M → 4 < M → 3 * M + 1 ≤ N → M₀ ≤ M →
      ∀ (μ q ε κ C₀ : ℝ), 0 ≤ μ → μ ≤ 1 → ∀ hq : 0 < q, q ≤ 1 → 0 ≤ ε → decay₀ ≤ κ →
      4 * 𝒮 ≤ C₀ →
      ∀ [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ k * N) (L ^ k * M) (Fin 2 ⊕ Fin 2))],
      haveI := fact_activityLegWeight_pos
        (N := L ^ k * N) (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (ε := ε) hq
      ∀ (E : chamberRealActivitySpace (L ^ k) N M K' q ε α κ ((L : ℝ) * M)) (ms : ℂ)
        (θ : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (Ag : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (εB : ℝ),
      (∀ l, |q * linkTransport ((towerSize_eq k).trans (rfl : L ^ k * N = L ^ k * N).symm)
        (lineLandauMinimizer L N k Ag) l| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB) → εB ≤ cδ →
      (chamberPhotonField L k N rfl (Ag + fun l ↦ θ l.dir / (q * N)), 0) ∈
        connectionDomain (ι := Fin 3) (L ^ k) N M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (fun _ ↦ C₀⁻¹ * q ^ (-1 / 4 + ε))
        (chamberStepInteraction (1 / 2) μ L k N (L ^ k * M) rfl
          (fun x ↦ cubeIndex (L ^ k * M) K' x.1) q α αχ ms (connectedPolymers K')
          (extendFamily _ E.1.1)
          (chamberPhotonField L k N rfl (Ag + fun l ↦ θ l.dir / (q * N))) 0) ≤
        4 * ‖ms‖ * (N : ℝ) ^ 3 * (q ^ (-1 / 4 + ε)) ^ 2 + ‖E‖ * (count₀ * (K' : ℝ) ^ 3) :=
  exists_weightedCoeffNorm_chamberStepInteraction_photonField_le_wilson (ρ := 1 / 2) (by norm_num)
    hα0 hα1

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.exists_weightedCoeffNorm_chamberStepInteraction_photonField_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_weightedCoeffNorm_chamberStepInteraction_photonField_le

/-- info:
'AbelianGauge.exists_weightedCoeffNorm_chamberStepInteraction_photonField_le_wilson'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_weightedCoeffNorm_chamberStepInteraction_photonField_le_wilson

/-- info:
'AbelianGauge.weightedCoeffNorm_chamberStepInteraction_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.weightedCoeffNorm_chamberStepInteraction_le_of_rows
