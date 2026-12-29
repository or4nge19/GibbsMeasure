/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationChain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationShift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMembership

/-!
# The frame of route step B2 off the trivial instance

Route step B2 (`exists_chargeCeiling_chamberStep_eq_secondEvaluation_sum_chamberFiniteActivity`,
FirstLocalizationChain; QED3.tex 31a47c5 l.12744–12810 with the data of thm:rgnl-current-step,
l.12695–12702) quantifies over a charge below a ceiling, a cube side above a threshold, a level,
the next background `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}`, the printed mass, the character, a box point
and an activity `𝓔 ∈ K_k^{x,ℂ}`. This file shows that nothing in that frame forces the trivial
instance: for every ceiling and threshold the frame is inhabited at a NONZERO background, a NONZERO
box point and a NONZERO activity of every ball.

* `exists_chamberStep_frame_ne_zero`: the witness.

## References

* NLM1 (*The nonlinear renormalization step*), now §RGNL of `QED3.tex` (31a47c5),
  thm:rgnl-current-step and its proof.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **The frame of route step B2 is inhabited off the trivial instance** (witness of
`exists_chargeCeiling_chamberStep_eq_secondEvaluation_sum_chamberFiniteActivity`; QED3.tex
31a47c5 l.12695–12702: "`(m, 𝓔) ∈ Ball_k^x(1)` … For `A' ∈ Dom_{k+1}` with arbitrary harmonic
part and `𝒞' ∈ 𝔛_{k+1}`"): for odd `L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1`, the
block basis, EVERY charge ceiling `ē₀ > 0` and cube threshold `M₀` (in particular those of
route step B2), every rate `κ` and every radius `B > 0`, there are a charge `0 < q ≤ ē₀` and a
cube side `M` with the theorem's side conditions (`9 ≤ M`, `L ∣ M`, `M/L` odd, `4 L < M`,
`M₀ ≤ M`) such that at every level `k`, with `K' = 13`: a NONZERO `A' ∈ Dom_{k+1}` at the charge
`L^{1/2} q`, `𝒞' = 0 ∈ 𝔛_{k+1}`, the printed mass `μ = 1/2 = L^k m₀`, the antiperiodic character
`α_χ = π / q`, a NONZERO point `z` of the box of radius `p₀ = q^{-ε/4}` (the corner `z ≡ p₀`),
and, for every order of the activity legs, a NONZERO `𝓔 ∈ K_k^{x,ℂ}` with `‖𝓔‖_k^x ≤ B`.
Suppliers: `secondEvaluation_comp_fluctuationShift_chamberStep_data_ne` (the background and the
scalars), `exists_chargeCeiling_ne_zero_mem_chamberPhotonDomain_chamberBlockField` (the box point,
below the least of the two ceilings) and `exists_ne_zero_mem_chamberActivitySpace_activityNorm_le`
(the activity; `M` is odd as `L` and `M / L` are). -/
theorem exists_chamberStep_frame_ne_zero (L : ℕ) [NeZero L] (hL : Odd L)
    (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M₀ ē₀ : ℝ) (hē₀ : 0 < ē₀)
    (κ B : ℝ) (hB : 0 < B) :
    ∃ q : ℝ, 0 < q ∧ q ≤ ē₀ ∧ ∃ (M : ℕ) (_ : NeZero M), 9 ≤ M ∧ L ∣ M ∧ Odd (M / L) ∧
      4 * L < M ∧ M₀ ≤ M ∧ ∀ k : ℕ,
      (∃ A' : LatticeLink (Fin 3 → ZMod (M * 13)) (Fin 3) → ℝ, A' ≠ 0 ∧
        A' ∈ chamberPhotonDomain L (k + 1) (M * 13) (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α) ∧
      (0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * 13))) (Fin 3) → ℂ) ∈
        differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) ∧
      (∃ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ ∧ 0 < μ ∧ μ ≤ 1) ∧
      (∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ, ∀ I, Complex.exp (Complex.I * q * αχ I) = -1) ∧
      (∃ z : (Fin 3 → ZMod (M * 13)) × κb ⊕ NoncentralFace (Fin 3) L (M * 13) → ℝ, z ≠ 0 ∧
        z ∈ Set.univ.pi fun _ ↦ Set.Icc (-(q ^ (-ε / 4))) (q ^ (-ε / 4))) ∧
      ∀ [LinearOrder (ActivityLeg (L ^ k * (L * (M * 13))) (L ^ k * M) (Fin 2 ⊕ Fin 2))],
      ∃ 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * 13)) M (L * 13) q ε α κ ((L : ℝ) * M),
        𝓔 ≠ 0 ∧ activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
          (ofLex g).1) κ (size (L * 13)) Set.univ 𝓔 ≤ ENNReal.ofReal B := by
  obtain ⟨ē, hē, hP⟩ := exists_chargeCeiling_ne_zero_mem_chamberPhotonDomain_chamberBlockField L hL
    hL38 hε hε' hα0 hα1 bE
  obtain ⟨q, hq, hqē, M, _, hM9, hLM, hodd, h4, hM₀, hk⟩ :=
    secondEvaluation_comp_fluctuationShift_chamberStep_data_ne L hL hL38 hε hε' hα0 hα1 bE M₀
      (min ē₀ ē) (lt_min hē₀ hē)
  have hMo : Odd M := by
    rw [← Nat.mul_div_cancel' hLM]
    exact hL.mul hodd
  refine ⟨q, hq, hqē.trans (min_le_left _ _), M, inferInstance, hM9, hLM, hodd, h4, hM₀,
    fun k ↦ ?_⟩
  obtain ⟨hA', hC', hμ, hχ⟩ := hk k
  obtain ⟨-, -, -, z, hz0, hz, -⟩ := hP q hq (hqē.trans (min_le_right _ _)) M k 13 hM9 le_rfl
  have hp : 0 < q ^ (-ε / 4) := Real.rpow_pos_of_pos hq _
  refine ⟨hA', hC', hμ, hχ, ⟨z, hz0, Set.mem_univ_pi.2 fun c ↦ ?_⟩, ?_⟩
  · exact ⟨by linarith [hz c], by linarith [hz c]⟩
  · exact exists_ne_zero_mem_chamberActivitySpace_activityNorm_le (by ring) hL.pow hMo hq hB

end AbelianGauge
