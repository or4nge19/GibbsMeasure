/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmOfFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairProducedMasses

/-!
# The pair step maps and the pair trajectory at a sequence of photon fluctuation families

REVIEWED (review RV222, ruling 224): the definitions of this file are new and stand alongside the
existing objects (nothing existing is edited or redefined). NOTHING IS COUNTED: none of them is a
step of the print's proof until the agreement theorem between the top torus's flow and the flow
at the projected sequence of families exists.

The pair trajectory of QED3.tex 31a47c5 §RGFL (l.13520–13540: `m_{j+1} = L(m_j + m(E_j))`,
`𝓔_{j+1} = 𝓛(R𝓔_j)^nat + 𝓛δE_j^det + E_j^*(m_j, 𝓔_j)`, eq:rgfl-slot-recursion) reads the photon
fluctuation of level `j` only through the scaled correction `E_j^*`, at the composite field
`Z_j(s')ζ` of eq:rgnl-weakened-photon (l.11271–11276). The carrier's pair step maps and trajectory
fix it to the torus's own field at every level. Here they take a sequence `Z = (Z_j)_j` of field
families, one per level, on the side `T` of the objects:

* `chamberFlowPairStepSuccOf`, `chamberFlowPairStepZeroOf`: the two pair step maps at the one
  family of the incoming level (`k = j + 1 ≥ 1`, resp. `k = 0`);
* `chamberFlowPairStepOf`: the step maps by level, the level-`j` map at `Z j`;
* `chamberFlowPairActivityOf`, `chamberFlowPairProducedOf`, `chamberFlowPairVacuumOf`: the
  trajectory at a mass sequence, the produced pairs and the produced vacua.

Each comes with the theorem that at the torus's own sequence it IS the existing object (`rfl`, by
cases, by induction), and with the statement that the level-`j` map reads `Z j` only, the activity
and the produced pair at level `j` read `Z i`, `i < j`, only, and the produced vacuum at level `j`
reads `Z i`, `i + 1 < j`, only; the activity at level `j` reads the masses below `j` only
(`chamberFlowPairActivityOf_congr_of_forall_lt`). The definitional
choices of the existing objects (the truncation of the step maps, the real part of the extraction)
are inherited unchanged. Nothing here is a step of the print's proof: the sequence is an argument
and no property of it is assumed or used.

## References

* QED3.tex 31a47c5: l.11269–11276, l.13520–13556.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

section StepOf

open Extraction Polymer OddCover SimpleGraph

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

open Classical in
/-- REVIEWED DEFINITION (RV222; data only; a function of the family and of the data of the
existing object). **`Φ_k^x` at a level `k = j + 1 ≥ 1` at a photon fluctuation family**
(QED3.tex 31a47c5
eq:rgfl-slot-recursion l.13536–13540, l.13552–13554, the correction `E_k^*` read at the field
`Z(s')ζ` of eq:rgnl-weakened-photon l.11271–11273 on the side `T`): the body of
`chamberFlowPairStepSucc` (ChamberFlowPairStep.lean:93), its truncation and its membership
condition included, with `chamberScaledCorrectionOf` at the family `Z` of level `j + 1` in the
place of `chamberScaledCorrection` at the basis `bE` (its line 179). At the torus's own family
`weakenedBasisFluctuation (L ^ (j + 1)) L (L ^ m) (L K'_{j+1}) (L ^ m) K'_{j+1} (j + 1) bE` it IS
the existing map (`chamberFlowPairStepSuccOf_weakenedBasisFluctuation`, `rfl`). At a family that is
not a weakened fluctuation family the value is the same formula at that family; no statement is
made about it. The membership condition of the truncation (a member `F` of the next pair space
whose family is the restricted three-term sum) is read AT the family `Z`: at a family for which
the membership theorem (the twin of
`exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace`) is not proved, the value may
be `0`. -/
def chamberFlowPairStepSuccOf (j : ℕ)
    (Z :
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K (j + 1))) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K (j + 1)) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1))) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K (j + 1))) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))))
          (Fin 3) → ℂ)
    (μ : ℝ) (E : chamberFlowPairSpace L m T K vK ε α κ (j + 1)) :
    chamberFlowPairSpace L m T K vK ε α κ (j + 1 + 1) :=
  if h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
      m + 2 ≤ T + (K - (j + 1 + 1)) then
    have hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    have hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    have hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    have hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    have hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    have hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
    if h' : (|μ| ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) ∧
        ‖E‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε)) ∧
        ∃ F : chamberRealActivitySpace (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
          F.1.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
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
            (fun Y ζ ↦
              chamberContraction (rfl : L ^ m * chamberFlowSide L m T K (j + 1) =
                  L ^ m * chamberFlowSide L m T K (j + 1))
                (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (extendFamily _ E.1.1) Y ζ +
              reblockFamily (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K (j + 1))))
                (chamberLegScaling
                  (show L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) =
                    L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
                  (show L ^ (j + 1) * L ^ m ≤ L * L ^ (j + 1) * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1)))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ
                    (ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                      (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K (j + 1)) (j + 1) (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))) X ζ)) Y ζ +
              chamberScaledCorrectionOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
                (chamberFlowSide L m T K (j + 1)) Z (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
                (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
                    Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
                  (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
                  (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
                (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
                (coarseTransportMap (ZMod.torusCast _) L (j + 1)
                  (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (μ : ℂ) E.1.1 Y ζ) then
      chamberRealActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        h'.2.choose
    else 0
  else 0

open Classical in
/-- REVIEWED DEFINITION (RV222; data only; a function of the family and of the data of the
existing object). **`Φ_0^x(m, 0)` at level zero at a photon fluctuation family** (QED3.tex
31a47c5
eq:rgfl-slot-recursion at `j = 0`, l.13524, l.12730–12734, the correction `E_0^*` read at the field
of eq:rgnl-weakened-photon l.11271–11276, diagonal at `k = 0`, on the side `T`): the body of
`chamberFlowPairStepZero` (ChamberFlowPairStep.lean:229), its truncation and its membership
condition included, with `levelZeroScaledCorrectionOf` at the family `Z` of level `0` in the place
of `levelZeroScaledCorrection` at the basis `bE` (its line 287). At the torus's own family
`weakenedBasisFluctuation (L ^ 0) L (L ^ m) (L K'_0) (L ^ m) K'_0 0 bE` it IS the existing map
(`chamberFlowPairStepZeroOf_weakenedBasisFluctuation`, `rfl`). At a family that is not a weakened
fluctuation family the value is the same formula at that family; no statement is made about it.
The membership condition of the truncation (a member `F` of the next pair space whose family is
the restricted two-term sum) is read AT the family `Z`: at a family for which the membership
statement (the twin of `exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace`)
is not proved, the value may be `0`. -/
def chamberFlowPairStepZeroOf
    (Z :
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K 0)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K 0) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K 0)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K 0)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
          (Fin 3) → ℂ)
    (μ : ℝ) : chamberFlowPairSpace L m T K vK ε α κ (0 + 1) :=
  if h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)) then
    have hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    have hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    have hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    have hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    have hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
    if h' : |μ| ≤ 4 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) ∧
        ∃ F : chamberRealActivitySpace (L * L ^ 0)
          (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
          F.1.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)))
            (fun Y ζ ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                    L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                  (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK K))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y ζ +
              levelZeroScaledCorrectionOf chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Z
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ) then
      chamberRealActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        h'.2.choose
    else 0
  else 0

/-- REVIEWED DEFINITION (RV222; data only). **The pair step maps by level at a sequence of photon
fluctuation families** `Φ_j^x` (QED3.tex 31a47c5 eq:rgfl-slot-recursion l.13536–13540,
l.13552–13554): `chamberFlowPairStepZeroOf` at `Z 0` for `j = 0`, `chamberFlowPairStepSuccOf` at
`Z (j + 1)` for `j + 1 ≥ 1`: the map of level `j` reads the family of level `j` only. Generalises
`chamberFlowPairStep` (ChamberFlowPairStep.lean:324); at the torus's own sequence it IS that map
(`chamberFlowPairStepOf_weakenedBasisFluctuation`). At a sequence whose members are not weakened
fluctuation families the value is the same formula; no statement is made about it. -/
def chamberFlowPairStepOf
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ) :
    ∀ j, ℝ → chamberFlowPairSpace L m T K vK ε α κ j →
      chamberFlowPairSpace L m T K vK ε α κ (j + 1)
  | 0 => fun μ _ ↦ chamberFlowPairStepZeroOf ρ L m T K vK ε α κ mbar p0 (Z 0) μ
  | j + 1 => fun μ E ↦ chamberFlowPairStepSuccOf ρ L m T K vK ε α κ mbar p0 j (Z (j + 1)) μ E

/-- REVIEWED DEFINITION (RV222; data only). **The activities of the pair trajectory at a mass
sequence and a sequence of photon fluctuation families** (QED3.tex 31a47c5 l.13524,
eq:rgfl-slot-recursion l.13536–13540): `𝓔_0 = 0`, `𝓔_{j+1} = Φ_j^x(μ_j, 𝓔_j)` with the step maps
`chamberFlowPairStepOf` at `Z`. Generalises `chamberFlowPairActivity`
(ChamberFlowPairStep.lean:340), with its reading (a GIVEN mass sequence; truncated steps continue
from `0`); at the torus's own sequence it IS that family
(`chamberFlowPairActivityOf_weakenedBasisFluctuation`). At other sequences the same formula; no
statement is made about it. -/
def chamberFlowPairActivityOf
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)
    (μ : ℕ → ℝ) : ∀ j, chamberFlowPairSpace L m T K vK ε α κ j
  | 0 => 0
  | j + 1 => chamberFlowPairStepOf ρ L m T K vK ε α κ mbar p0 Z j (μ j)
      (chamberFlowPairActivityOf Z μ j)

omit [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] in
/-- **At the torus's own photon family, `chamberFlowPairStepSuccOf` is the pair step map at
`k = j + 1`** (`chamberFlowPairStepSucc` at the basis `bE`), by definition. -/
theorem chamberFlowPairStepSuccOf_weakenedBasisFluctuation
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (j : ℕ) (μ : ℝ) (E : chamberFlowPairSpace L m T K vK ε α κ (j + 1)) :
    chamberFlowPairStepSuccOf ρ L m T K vK ε α κ mbar p0 j
        (weakenedBasisFluctuation (L ^ (j + 1)) L (L ^ m) (L * chamberFlowSide L m T K (j + 1))
          (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) bE) μ E =
      chamberFlowPairStepSucc ρ L m T K vK ε α κ bE mbar p0 j μ E :=
  rfl

omit [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] in
/-- **At the torus's own photon family, `chamberFlowPairStepZeroOf` is the pair step map at
level zero** (`chamberFlowPairStepZero` at the basis `bE`), by definition. -/
theorem chamberFlowPairStepZeroOf_weakenedBasisFluctuation
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (μ : ℝ) :
    chamberFlowPairStepZeroOf ρ L m T K vK ε α κ mbar p0
        (weakenedBasisFluctuation (L ^ 0) L (L ^ m) (L * chamberFlowSide L m T K 0)
          (L ^ m) (chamberFlowSide L m T K 0) 0 bE) μ =
      chamberFlowPairStepZero ρ L m T K vK ε α κ bE mbar p0 μ :=
  rfl

/-- **At the torus's own sequence of photon families, `chamberFlowPairStepOf` is the pair step
map of every level** (`chamberFlowPairStep` at the basis `bE`): by cases on the level, each
case by definition. -/
theorem chamberFlowPairStepOf_weakenedBasisFluctuation
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (j : ℕ) (μ : ℝ) (E : chamberFlowPairSpace L m T K vK ε α κ j) :
    chamberFlowPairStepOf ρ L m T K vK ε α κ mbar p0
        (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i)
          (L ^ m) (chamberFlowSide L m T K i) i bE) j μ E =
      chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 j μ E := by
  cases j <;> rfl

/-- **The pair step map of level `j` reads the family of level `j` only**: two sequences with the
same member at level `j` give the same map at level `j`. -/
theorem chamberFlowPairStepOf_congr {Z Z' : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ}
    {j : ℕ} (h : Z j = Z' j) (μ : ℝ) (E : chamberFlowPairSpace L m T K vK ε α κ j) :
    chamberFlowPairStepOf ρ L m T K vK ε α κ mbar p0 Z j μ E =
      chamberFlowPairStepOf ρ L m T K vK ε α κ mbar p0 Z' j μ E := by
  cases j <;> simp only [chamberFlowPairStepOf, h]

/-- **At the torus's own sequence of photon families, `chamberFlowPairActivityOf` is the
trajectory at a mass sequence** (`chamberFlowPairActivity` at the basis `bE`), by induction on the
level. -/
theorem chamberFlowPairActivityOf_weakenedBasisFluctuation
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (μ : ℕ → ℝ) : ∀ j,
    chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0
        (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i)
          (L ^ m) (chamberFlowSide L m T K i) i bE) μ j =
      chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ j
  | 0 => rfl
  | j + 1 => by
    simp only [chamberFlowPairActivityOf, chamberFlowPairActivity_succ,
      chamberFlowPairActivityOf_weakenedBasisFluctuation bE μ j,
      chamberFlowPairStepOf_weakenedBasisFluctuation]

/-- **The activity of the trajectory at level `j` reads the families of the levels below `j`
only**: two sequences that agree at every level `i < j` give the same activity at level `j`, at
every mass sequence (by induction, with `chamberFlowPairStepOf_congr`). -/
theorem chamberFlowPairActivityOf_congr {Z Z' : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ}
    (μ : ℕ → ℝ) : ∀ j, (∀ i < j, Z i = Z' i) →
      chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ j =
        chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z' μ j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [chamberFlowPairActivityOf,
      chamberFlowPairActivityOf_congr μ j fun i hi ↦ h i (by omega),
      chamberFlowPairStepOf_congr ρ L m T K vK ε α κ mbar p0 (h j (by omega))]

end StepOf

section ProducedOf

open Extraction Polymer SimpleGraph

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

/-- REVIEWED DEFINITION (RV222; data only). **The produced masses and activities of the pair
trajectory at a sequence of photon fluctuation families** (QED3.tex 31a47c5 l.13520–13540:
`(m_0, 𝓔_0) = (m_in, 0)`, `m_{j+1} = L(m_j + m(E_j))`, `𝓔_{j+1} = Φ_j^x(m_j, 𝓔_j)`), with the step
maps `chamberFlowPairStepOf` at `Z`. Generalises `chamberFlowPairProduced`
(ChamberFlowPairProducedMasses.lean:123, the step at its line 127), with its definitional choices
(truncated step maps, the real part of the extraction); at the torus's own sequence it IS that
object (`chamberFlowPairProducedOf_weakenedBasisFluctuation`). At other sequences the same
formula; no statement is made about it. -/
def chamberFlowPairProducedOf
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)
    (min : ℝ) : ∀ j, ℝ × chamberFlowPairSpace L m T K vK ε α κ j
  | 0 => (min, 0)
  | j + 1 => ((L : ℝ) * ((chamberFlowPairProducedOf Z min j).1 +
        (chamberFlowPairMassExtraction L m T K vK ε α κ j
          (chamberFlowPairProducedOf Z min j).2).re),
      chamberFlowPairStepOf ρ L m T K vK ε α κ mbar p0 Z j (chamberFlowPairProducedOf Z min j).1
        (chamberFlowPairProducedOf Z min j).2)

/-- REVIEWED DEFINITION (RV222; data only). **The produced vacua of the pair trajectory at a
sequence of photon fluctuation families** (QED3.tex 31a47c5 l.13529–13531:
`ε^v_{j+1} = L³(ε^v_j + ε_v(E_j) + δε_j^0)` from `ε_in^v`), along `chamberFlowPairProducedOf` at
`Z`; the box energy `δε_j^0` is that of the existing object and reads no family. Generalises
`chamberFlowPairVacuum` (ChamberFlowPairProducedMasses.lean:144); at the torus's own sequence it IS
that object (`chamberFlowPairVacuumOf_weakenedBasisFluctuation`). At other sequences the same
formula; no statement is made about it. -/
def chamberFlowPairVacuumOf
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)
    (min εin : ℝ) : ℕ → ℝ
  | 0 => εin
  | j + 1 => (L : ℝ) ^ 3 * (chamberFlowPairVacuumOf Z min εin j +
      (chamberFlowPairVacuumExtraction L m T K vK ε α κ j
        (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min j).2).re +
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K j)
        (depthLogCharge L vK (K - j) ^ p0))

/-- **At the torus's own sequence of photon families, `chamberFlowPairProducedOf` is the produced
pair** (`chamberFlowPairProduced` at the basis `bE`), by induction on the level. -/
theorem chamberFlowPairProducedOf_weakenedBasisFluctuation
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (min : ℝ) : ∀ j,
    chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0
        (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i)
          (L ^ m) (chamberFlowSide L m T K i) i bE) min j =
      chamberFlowPairProduced ρ L m T K vK ε α κ bE mbar p0 min j
  | 0 => rfl
  | j + 1 => by
    simp only [chamberFlowPairProducedOf, chamberFlowPairProduced,
      chamberFlowPairProducedOf_weakenedBasisFluctuation bE min j,
      chamberFlowPairStepOf_weakenedBasisFluctuation]

/-- **At the torus's own sequence of photon families, `chamberFlowPairVacuumOf` is the produced
vacuum** (`chamberFlowPairVacuum` at the basis `bE`), by induction on the level. -/
theorem chamberFlowPairVacuumOf_weakenedBasisFluctuation
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (min εin : ℝ) : ∀ j,
    chamberFlowPairVacuumOf ρ L m T K vK ε α κ mbar p0
        (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i)
          (L ^ m) (chamberFlowSide L m T K i) i bE) min εin j =
      chamberFlowPairVacuum ρ L m T K vK ε α κ bE mbar p0 min εin j
  | 0 => rfl
  | j + 1 => by
    simp only [chamberFlowPairVacuumOf, chamberFlowPairVacuum,
      chamberFlowPairVacuumOf_weakenedBasisFluctuation bE min εin j,
      chamberFlowPairProducedOf_weakenedBasisFluctuation]

/-- **The produced pair at level `j` reads the families of the levels below `j` only**: two
sequences that agree at every level `i < j` give the same produced pair at level `j` (by induction,
with `chamberFlowPairStepOf_congr`). -/
theorem chamberFlowPairProducedOf_congr {Z Z' : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ}
    (min : ℝ) : ∀ j, (∀ i < j, Z i = Z' i) →
      chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min j =
        chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z' min j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [chamberFlowPairProducedOf,
      chamberFlowPairProducedOf_congr min j fun i hi ↦ h i (Nat.lt_succ_of_lt hi),
      chamberFlowPairStepOf_congr ρ L m T K vK ε α κ mbar p0 (h j (Nat.lt_succ_self j))]

/-- **The produced vacuum at level `j` reads the families of the levels `i` with `i + 1 < j`
only**: two sequences that agree at every such level give the same produced vacuum at level `j`
(by induction, with `chamberFlowPairProducedOf_congr`; the box energy reads no family). -/
theorem chamberFlowPairVacuumOf_congr {Z Z' : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ}
    (min εin : ℝ) : ∀ j, (∀ i, i + 1 < j → Z i = Z' i) →
      chamberFlowPairVacuumOf ρ L m T K vK ε α κ mbar p0 Z min εin j =
        chamberFlowPairVacuumOf ρ L m T K vK ε α κ mbar p0 Z' min εin j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [chamberFlowPairVacuumOf,
      chamberFlowPairVacuumOf_congr min εin j fun i hi ↦ h i (by omega),
      chamberFlowPairProducedOf_congr ρ L m T K vK ε α κ mbar p0 min j
        fun i hi ↦ h i (by omega)]

end ProducedOf

section MassCongruence

open Extraction Polymer

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
  (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)

/-- **The activity trajectory at a sequence of photon fluctuation families reads the masses below
its level only** (QED3.tex 31a47c5 eq:rgfl-slot-recursion l.13536–13540: `𝓔_{j+1} = Φ_j^x(μ_j,
𝓔_j)`): two mass sequences that agree below the level `j` give the same activity
`chamberFlowPairActivityOf` at the level `j`. At the torus's own sequence this is
`chamberFlowPairActivity_congr` (`Renormalization/ChamberFlowPairDefinedTo`). -/
theorem chamberFlowPairActivityOf_congr_of_forall_lt {μ μ' : ℕ → ℝ} (j : ℕ)
    (h : ∀ i < j, μ i = μ' i) :
    chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ j =
      chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : ∀ ν : ℕ → ℝ, chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z ν (j + 1) =
        chamberFlowPairStepOf ρ L m T K vK ε α κ mbar p0 Z j (ν j)
          (chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z ν j) := fun _ ↦ rfl
    rw [e, e, ih fun i hi ↦ h i (by omega), h j (Nat.lt_succ_self j)]

end MassCongruence

end AbelianGauge
