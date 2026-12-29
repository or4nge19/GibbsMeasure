/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatContraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairReferenceAgree

/-!
# The reblocked natural remainder of the pair step preserves agreement on flat polymers

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison (l.13216–13222 and l.13294–13317) at the
data of the pair step `chamberFlowPairStepSucc`, its first term `𝓛(R𝓔_j)^nat`
(eq:rgfl-slot-recursion l.13536–13540): on two sides `T₁`, `T₂` at a level `j + 1`, the
normalized contractions of two incoming activities related by `chamberFlowPairAgree`, restricted
to the outgoing connection domains `R̃_{j+2} × 𝔛_{j+2}` of the step (charge `L^{1/2} e_{j+1}`),
agree on flat polymers at the margin `14 (2L + 1)` with cubes of side `L L^{j+1} L^m`.

* `agreeOnFlat_chamberContraction_chamberFlowPair`: for `L ≥ 3` and `K'_{j+1} ≥ 13` on both
  sides, the radius and side conditions of the connection scaling (RN1's
  eq:rg-scaled-domain-inclusion, `chamberScale_conditions`);
* `agreeOnFlat_chamberContraction_chamberFlowPair_of_stop`: at every level below the stops of
  both sides, where `31 L + 16 < L K'_{j+1}` (l.13503–13505) gives `K'_{j+1} ≥ 13`.

The determinant term, the connected logarithm, the sum of the three terms, the move `castSide` to
the next level and the truncation of the step are not compared here.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction Polymer

/-- **The first term of the pair step preserves agreement on flat polymers** (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13216–13222 and l.13294–13317, at the first term
`𝓛(R𝓔_j)^nat` of eq:rgfl-slot-recursion l.13536–13540): on the sides `T₁`, `T₂` at a level
`j + 1`, with `L ≥ 3` and `K'_{j+1} ≥ 13` on both, if the incoming activities are related by
`chamberFlowPairAgree`, then the normalized contractions `chamberContraction` at the data of
`chamberFlowPairStepSucc` (charge `e_{j+1} = exp(-v̂_{K-(j+1)})`, weight `L^{-3(j+1)}/48`,
extraction signs `polymerLiftSign`, the wall-connected polymers), restricted to the step's
outgoing connection domains, agree on flat polymers at the margin `14 (2L + 1)` with cubes of side
`L L^{j+1} L^m`. The zero connection pair lies in the incoming domains and the connection scaling
maps the outgoing domains into them (`connectionScale_mem` under `chamberScale_conditions`).
WEAKER THAN THE PRINT: the first term alone, before the sum with the other two terms, the move to
the next level and the truncation of the step. -/
theorem agreeOnFlat_chamberContraction_chamberFlowPair (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ) (hε : ε ≤ 1) (hα : 0 ≤ α)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] (j : ℕ)
    (h₁ : 13 ≤ chamberFlowSide L m T₁ K (j + 1)) (h₂ : 13 ≤ chamberFlowSide L m T₂ K (j + 1))
    (E₁ : chamberFlowPairSpace L m T₁ K vK ε α κ (j + 1))
    (E₂ : chamberFlowPairSpace L m T₂ K vK ε α κ (j + 1))
    (h : chamberFlowPairAgree L m T₁ T₂ K vK ε α κ (j + 1) E₁ E₂) :
    AgreeOnFlat (L * L ^ (j + 1) * L ^ m) (14 * (2 * L + 1))
      (restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T₁ K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 3 * ε)))
        (fun Y ζ ↦ chamberContraction (rfl : L ^ m * chamberFlowSide L m T₁ K (j + 1) =
            L ^ m * chamberFlowSide L m T₁ K (j + 1))
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (j + 1)))
          (connectedPolymers (L * chamberFlowSide L m T₁ K (j + 1))) (extendFamily _ E₁.1.1) Y ζ))
      (restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T₂ K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 3 * ε)))
        (fun Y ζ ↦ chamberContraction (rfl : L ^ m * chamberFlowSide L m T₂ K (j + 1) =
            L ^ m * chamberFlowSide L m T₂ K (j + 1))
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (j + 1)))
          (connectedPolymers (L * chamberFlowSide L m T₂ K (j + 1))) (extendFamily _ E₂.1.1)
          Y ζ)) := by
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hM1 : 1 ≤ L ^ m := Nat.one_le_pow _ _ (NeZero.pos L)
  have hs₁ := chamberScale_conditions (L := L) (M := L ^ m) hL hM1 h₁
  have hs₂ := chamberScale_conditions (L := L) (M := L ^ m) hL hM1 h₂
  have hR0 : (0 : ℝ) ≤ (L : ℝ) * ((L ^ m : ℕ) : ℝ) := by positivity
  have h' : AgreeOnFlat (L ^ (j + 1) * L ^ m) (14 * (2 * L + 1)) E₁.1.1 E₂.1.1 := h
  refine agreeOnFlat_chamberContraction (n := L ^ (j + 1)) (L := L) (M := L ^ m)
    (Nc₁ := chamberFlowSide L m T₁ K (j + 1)) (Nc₂ := chamberFlowSide L m T₂ K (j + 1)) rfl rfl
    (r := 14 * (2 * L + 1)) (by omega) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
    (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_) ?_ ?_ h'
  · rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three] at hζ
    rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three]
    exact (connectionScale_mem he hε hα (NeZero.pos (L ^ m)) hR0 hs₁.1 hs₁.2 hζ).2
  · rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three] at hζ
    rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three]
    exact (connectionScale_mem he hε hα (NeZero.pos (L ^ m)) hR0 hs₂.1 hs₂.2 hζ).2
  · rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three]
    exact zero_mem_connectionDomain _ _ (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
  · rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three]
    exact zero_mem_connectionDomain _ _ (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)

/-- **The first term of the pair step preserves agreement on flat polymers below the stops**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13216–13222 and l.13294–13317, at the
levels of the proof of thm:rgfl-common-pair l.13775–13789): for odd `L ≥ 13`, `v_K > 0` with the
scale condition and `v_K^r > 31 L + 16`, on two sides `T₁`, `T₂` of the side family at a level
`j + 1` whose depth `K - (j + 1)` is at least the stop depth of both, the conclusion of
`agreeOnFlat_chamberContraction_chamberFlowPair`: `31 L + 16 < L K'_{j+1}` (l.13503–13505,
`lt_mul_chamberFlowSide`) gives `K'_{j+1} ≥ 13` on both sides. WEAKER THAN THE PRINT: as there. -/
theorem agreeOnFlat_chamberContraction_chamberFlowPair_of_stop (L : ℕ) [NeZero L]
    (hL13 : 13 ≤ L) (hL : Odd L) (m r T₁ T₂ K : ℕ) (vK ε α κ : ℝ) (hε : ε ≤ 1) (hα : 0 ≤ α)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT₁ : depthSizeIndex L m r T₁ vK 0 ≤ 0)
    (hT₂ : depthSizeIndex L m r T₂ vK 0 ≤ 0) (j : ℕ)
    (hj₁ : stopDepth L m r T₁ vK ≤ K - (j + 1)) (hj₂ : stopDepth L m r T₂ vK ≤ K - (j + 1))
    (E₁ : chamberFlowPairSpace L m T₁ K vK ε α κ (j + 1))
    (E₂ : chamberFlowPairSpace L m T₂ K vK ε α κ (j + 1))
    (h : chamberFlowPairAgree L m T₁ T₂ K vK ε α κ (j + 1) E₁ E₂) :
    AgreeOnFlat (L * L ^ (j + 1) * L ^ m) (14 * (2 * L + 1))
      (restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T₁ K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 3 * ε)))
        (fun Y ζ ↦ chamberContraction (rfl : L ^ m * chamberFlowSide L m T₁ K (j + 1) =
            L ^ m * chamberFlowSide L m T₁ K (j + 1))
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (j + 1)))
          (connectedPolymers (L * chamberFlowSide L m T₁ K (j + 1))) (extendFamily _ E₁.1.1) Y ζ))
      (restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T₂ K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
            Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 + 3 * ε)))
        (fun Y ζ ↦ chamberContraction (rfl : L ^ m * chamberFlowSide L m T₂ K (j + 1) =
            L ^ m * chamberFlowSide L m T₂ K (j + 1))
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (j + 1)))
          (connectedPolymers (L * chamberFlowSide L m T₂ K (j + 1))) (extendFamily _ E₂.1.1)
          Y ζ)) := by
  have hside (T : ℕ) (hT : depthSizeIndex L m r T vK 0 ≤ 0)
      (hj : stopDepth L m r T vK ≤ K - (j + 1)) : 13 ≤ chamberFlowSide L m T K (j + 1) := by
    have h31' := lt_mul_chamberFlowSide hL13 hL hvK hscale h31 hT hj
    by_contra hlt
    have hle : L * chamberFlowSide L m T K (j + 1) ≤ L * 12 := Nat.mul_le_mul_left L (by omega)
    omega
  exact agreeOnFlat_chamberContraction_chamberFlowPair L (by omega) m T₁ T₂ K vK ε α κ hε hα j
    (hside T₁ hT₁ hj₁) (hside T₂ hT₂ hj₂) E₁ E₂ h

end AbelianGauge
