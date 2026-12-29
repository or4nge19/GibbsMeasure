/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepScalars

/-!
# The mass and vacuum bounds of the step at the chamber extractions

thm:rgnl-current-step (QED3.tex 31a47c5 l.12695–12742), "Moreover" sentence, its last two lines
(l.12723–12728): `m⁺ = L (m + m(𝓔))` and `ε^{v,+} = L³ (ε^v + ε_v(𝓔) + δε_k⁰)`
(eq:rgnl-full-step l.12651–12658) satisfy
`|m⁺ - L m| ≤ L c_fl e_k^{1/2} ‖𝓔‖_k^x` (eq:rgnl-mass-step-bound) and
`|ε^{v,+} - L³ ε^v| ≤ L³ (c_fl ‖𝓔‖_k^x + e_k⁷)` (eq:rgnl-vacuum-step-bound). The proof
(l.12861–12866): "Extraction gives the mass/vacuum bounds, using `0 ≤ δε_k⁰ ≤ 12 exp(-p_{0,k}²/2)
≤ e_k⁷`". This file states both at the chamber objects of record: the extractions
`chamberMassExtraction`, `chamberVacuumExtraction` at the step's site measure `ν_k = L^{-3k}/48`,
the box energy `δε_k⁰ = sliceBoxEnergy (Fin 3) L κ N (-log e_k)^{p₀}` (`p_{0,k}`, l.6237–6238),
the printed constant `c_fl = 61 c_X K_pol` (`61 * (sizeConst * count₀)`, l.10029, l.20876), and
the activity spaces `K_k^{x,ℂ}` (`chamberActivitySpace`) and `K_k^ℂ` (`chamberSingleActivitySpace`,
the space of the flow, l.13528–13531).

* `chamberStepSiteMeasure_spec`: the step's site measure meets the volume convention
  `ν_k (48 (L^k M)³) = M³`;
* `norm_chamberMassStep_sub_le_of_mem_chamberSingleActivitySpace`,
  `norm_chamberVacuumStep_sub_le_of_mem_chamberSingleActivitySpace`: the two bounds on `K_k^ℂ`;
* `norm_chamberMassStep_sub_le_of_mem_chamberActivitySpace`,
  `norm_chamberVacuumStep_sub_le_of_mem_chamberActivitySpace`: the two bounds on `K_k^{x,ℂ}`, the
  print's statement, through the restriction to `𝒞 = 0` (the extractions read only `𝒞 = 0`, and
  the restriction has norm at most one).

The level-zero clause (l.12735–12736, `0 ≤ ε^{v,+} - L³ ε^v ≤ L³ q⁷`) is `levelZeroStepScalars`.
The suppliers are RN1's counterterm bounds on `K_k^ℂ`
(`norm_chamberMassExtraction_le_of_mem_chamberSingleActivitySpace`,
`norm_chamberVacuumExtraction_le_of_mem_chamberSingleActivitySpace`), the scalar reductions
`norm_massStep_sub_le`, `norm_vacuumStep_sub_le` and the box energy at the printed threshold
`e_k ≤ e^{-15}` (`sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven_of_le`).

## References

* NLM1 (*The nonlinear renormalization step*), now §RGNL of `QED3.tex` (31a47c5),
  thm:rgnl-current-step; RN1, prop:rg-scalar-counterterms.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian Extraction Polymer

/-- **The site measure of the step meets the volume convention** (the step's
`ν_k = η_k³/48 = L^{-3k}/48`, l.10863–10866): `ν_k ≥ 0` and `ν_k (48 (L^k M)³) = M³`, the
hypotheses `hν'`, `hvol` of RN1's counterterm bounds at the step's data. -/
theorem chamberStepSiteMeasure_spec (L k M : ℕ) [NeZero L] :
    0 ≤ ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 ∧
      ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 * (48 * ((L ^ k * M : ℕ) : ℝ) ^ 3) = (M : ℝ) ^ 3 := by
  have h : ((L ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero k (NeZero.ne L))
  refine ⟨by positivity, ?_⟩
  calc ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 * (48 * ((L ^ k * M : ℕ) : ℝ) ^ 3)
      = (((L ^ k : ℕ) : ℝ)⁻¹ * ((L ^ k : ℕ) : ℝ)) ^ 3 * (M : ℝ) ^ 3 := by
        rw [Nat.cast_mul]
        ring
    _ = (M : ℝ) ^ 3 := by rw [inv_mul_cancel₀ h, one_pow, one_mul]

/-- **eq:rgnl-mass-step-bound on `K_k^ℂ`** (QED3.tex 31a47c5 l.12723–12724 with
eq:rgnl-full-step l.12654 and eq:rg-counterterm-bounds l.8851–8855; the one-connection form of the
flow, eq:rgfl-coupling-recursion l.13528): for a positive charge `e`, odd `L` and `M`,
`K' ≥ 13`, `κ ≥ κ₀`, every `E ∈ K_k^ℂ` and every mass `m`, the next mass
`m⁺ = L (m + m(E))` (extraction at the step's site measure) has
`|m⁺ - L m| ≤ L c_fl e^{1/2} ‖E‖_k`, `c_fl = 61 c_X K_pol`. From
`|m(E)| ≤ K_pol M^{-3} e^{1/2} ‖E‖_k` and `K_pol M^{-3} ≤ c_fl` (`norm_massStep_sub_le`).
GENERALISATION: every `E` of the complex space (no ball) and every complex `m`. -/
theorem norm_chamberMassStep_sub_le_of_mem_chamberSingleActivitySpace {L k M K' : ℕ} [NeZero L]
    [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] {e ε θ κ R₀ : ℝ} (he : 0 < e) (hL : Odd L) (hM : Odd M)
    (hK' : 13 ≤ K') (hκ : decay₀ ≤ κ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀) (m : ℂ) :
    ‖(L : ℂ) * (m + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) E) - L * m‖ ≤
      L * (61 * (sizeConst * count₀) * e ^ (1 / 2 : ℝ) *
        (activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
          (ofLex g).1).toNNReal : ℝ)) κ (size (L * K')) Set.univ E).toReal) := by
  obtain ⟨hν, hvol⟩ := chamberStepSiteMeasure_spec L k M
  have hK : 2 * (L + 2) ≤ L * K' := by
    have h13 := Nat.mul_le_mul (le_refl L) hK'
    have hL1 := NeZero.pos L
    omega
  have hM3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos M))
  have h := norm_chamberMassExtraction_le_of_mem_chamberSingleActivitySpace he (hL.pow.mul hM)
    hK hν hvol hκ hE
  have hm : ‖chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) E‖ ≤
      Real.exp decay₀ / 36 * (activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ)) κ (size (L * K')) Set.univ E).toReal /
        (M : ℝ) ^ 3 * e ^ (1 / 2 : ℝ) := by
    refine h.trans_eq ?_
    rw [count₀]
    ring
  have key := norm_massStep_sub_le (m := m) (Nat.cast_nonneg L) he.le ENNReal.toReal_nonneg hM3 hm
  rw [Complex.ofReal_natCast] at key
  rw [sizeConst, count₀]
  exact key

/-- **eq:rgnl-vacuum-step-bound on `K_k^ℂ`** (QED3.tex 31a47c5 l.12726–12728 with
eq:rgnl-full-step l.12655–12658, eq:rg-counterterm-bounds l.8851–8855 and the proof's
`0 ≤ δε_k⁰ ≤ 12 exp(-p_{0,k}²/2) ≤ e_k⁷`, l.12862–12866): for a positive charge `e ≤ e^{-15}`
(the printed threshold of the box bound, l.21136–21142), odd `L` and `M`, `κ ≥ κ₀`, every
`E ∈ K_k^ℂ`, the block basis, every box lattice `(ℤ/N)³`, every exponent `p₀ ≥ 1` of the box
radius `p_{0,k} = (-log e)^{p₀}` and every vacuum `ε^v`, the next vacuum
`ε^{v,+} = L³ (ε^v + ε_v(E) + δε_k⁰)` has `|ε^{v,+} - L³ ε^v| ≤ L³ (c_fl ‖E‖_k + e⁷)`,
`c_fl = 61 c_X K_pol`. GENERALISATION: every `E` of the complex space, every complex `ε^v` and
every `N`. -/
theorem norm_chamberVacuumStep_sub_le_of_mem_chamberSingleActivitySpace {L k M K' : ℕ}
    [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {e ε θ κ R₀ : ℝ} (he : 0 < e) (he15 : e ≤ Real.exp (-15)) (hL : Odd L) (hM : Odd M)
    (hκ : decay₀ ≤ κ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (N : ℕ)
    [NeZero N] {p₀ : ℝ} (hp₀ : 1 ≤ p₀) (εv : ℂ) :
    ‖(L : ℂ) ^ 3 * (εv + chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) E +
        (sliceBoxEnergy (Fin 3) L κb N ((-Real.log e) ^ p₀) : ℂ)) - L ^ 3 * εv‖ ≤
      L ^ 3 * (61 * (sizeConst * count₀) *
        (activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
          (ofLex g).1).toNNReal : ℝ)) κ (size (L * K')) Set.univ E).toReal + e ^ 7) := by
  obtain ⟨hν, hvol⟩ := chamberStepSiteMeasure_spec L k M
  obtain ⟨hδ0, hδ⟩ := sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven_of_le b N hp₀ he he15
  have hM3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos M))
  have h := norm_chamberVacuumExtraction_le_of_mem_chamberSingleActivitySpace he (hL.pow.mul hM)
    hν hvol hκ hE
  have hv : ‖chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) E‖ ≤
      Real.exp decay₀ / 36 * (activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ)) κ (size (L * K')) Set.univ E).toReal /
        (M : ℝ) ^ 3 := by
    refine h.trans_eq ?_
    rw [count₀]
    ring
  have key := norm_vacuumStep_sub_le (εv := εv) (Nat.cast_nonneg L) hM3 ENNReal.toReal_nonneg hv
    hδ0 hδ
  rw [Complex.ofReal_natCast] at key
  rw [sizeConst, count₀]
  exact key

/-- **eq:rgnl-mass-step-bound** (QED3.tex 31a47c5 l.12723–12724, the print's statement on
`K_k^{x,ℂ}`): under the hypotheses of
`norm_chamberMassStep_sub_le_of_mem_chamberSingleActivitySpace`, for every `𝓔 ∈ K_k^{x,ℂ}` and
every mass `m`, `m⁺ = L (m + m(𝓔))` has `|m⁺ - L m| ≤ L c_fl e^{1/2} ‖𝓔‖_k^x`. The extraction
reads `𝓔` only at `𝒞 = 0` (`chamberMassExtraction_restrictZeroFamily`), `𝓔|₀ ∈ K_k^ℂ` with
`‖𝓔|₀‖_k ≤ ‖𝓔‖_k^x` (`restrictZeroFamily_mem_chamberSingleActivitySpace`). GENERALISATION: every
`𝓔` of the complex space (the print: `(m, 𝓔) ∈ Ball_k^x(1)`, `𝓔` real) and every complex `m`. -/
theorem norm_chamberMassStep_sub_le_of_mem_chamberActivitySpace {L k M K' : ℕ} [NeZero L]
    [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] {e ε θ κ R₀ : ℝ} (he : 0 < e) (hL : Odd L) (hM : Odd M)
    (hK' : 13 ≤ K') (hκ : decay₀ ≤ κ)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀) (m : ℂ) :
    ‖(L : ℂ) * (m + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔) - L * m‖ ≤
      L * (61 * (sizeConst * count₀) * e ^ (1 / 2 : ℝ) *
        (activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
          (ofLex g).1) κ (size (L * K')) Set.univ 𝓔).toReal) := by
  obtain ⟨hE, hn⟩ := restrictZeroFamily_mem_chamberSingleActivitySpace he h𝓔
  have h := norm_chamberMassStep_sub_le_of_mem_chamberSingleActivitySpace he hL hM hK' hκ hE m
  rw [chamberMassExtraction_restrictZeroFamily _ (by intro A hA; exact hA.1) 𝓔] at h
  have hw : ∀ g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_nonneg he.le _)
      (Real.rpow_nonneg he.le _) _)
  simp only [hw] at h hn
  have hc : 0 ≤ 61 * (sizeConst * count₀) * e ^ (1 / 2 : ℝ) := by
    rw [sizeConst, count₀]
    positivity
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (activityNorm_lt_top_of_mem_chamberActivitySpace he.le h𝓔).ne hn) hc)
    (Nat.cast_nonneg L))

/-- **eq:rgnl-vacuum-step-bound** (QED3.tex 31a47c5 l.12726–12728, the print's statement on
`K_k^{x,ℂ}`): under the hypotheses of
`norm_chamberVacuumStep_sub_le_of_mem_chamberSingleActivitySpace`, for every `𝓔 ∈ K_k^{x,ℂ}`,
`ε^{v,+} = L³ (ε^v + ε_v(𝓔) + δε_k⁰)` has `|ε^{v,+} - L³ ε^v| ≤ L³ (c_fl ‖𝓔‖_k^x + e⁷)`, through the
restriction to `𝒞 = 0` (`chamberVacuumExtraction_restrictZeroFamily`,
`restrictZeroFamily_mem_chamberSingleActivitySpace`). GENERALISATION as there. -/
theorem norm_chamberVacuumStep_sub_le_of_mem_chamberActivitySpace {L k M K' : ℕ}
    [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {e ε θ κ R₀ : ℝ} (he : 0 < e) (he15 : e ≤ Real.exp (-15)) (hL : Odd L) (hM : Odd M)
    (hκ : decay₀ ≤ κ)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (N : ℕ)
    [NeZero N] {p₀ : ℝ} (hp₀ : 1 ≤ p₀) (εv : ℂ) :
    ‖(L : ℂ) ^ 3 * (εv + chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔 +
        (sliceBoxEnergy (Fin 3) L κb N ((-Real.log e) ^ p₀) : ℂ)) - L ^ 3 * εv‖ ≤
      L ^ 3 * (61 * (sizeConst * count₀) *
        (activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
          (ofLex g).1) κ (size (L * K')) Set.univ 𝓔).toReal + e ^ 7) := by
  obtain ⟨hE, hn⟩ := restrictZeroFamily_mem_chamberSingleActivitySpace he h𝓔
  have h := norm_chamberVacuumStep_sub_le_of_mem_chamberSingleActivitySpace he he15 hL hM hκ hE b
    N hp₀ εv
  rw [chamberVacuumExtraction_restrictZeroFamily _ (by intro A hA; exact hA.1) 𝓔] at h
  have hw : ∀ g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_nonneg he.le _)
      (Real.rpow_nonneg he.le _) _)
  simp only [hw] at h hn
  have hc : 0 ≤ 61 * (sizeConst * count₀) := by
    rw [sizeConst, count₀]
    positivity
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (activityNorm_lt_top_of_mem_chamberActivitySpace he.le h𝓔).ne hn) hc)
    _) (pow_nonneg (Nat.cast_nonneg L) 3))

end AbelianGauge
