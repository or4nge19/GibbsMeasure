/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairLevels
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberPairStepRate
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPair

/-!
# The pair step maps and the pair trajectory of prop:rgfl-continuation

The full trajectory of §RGFL (QED3.tex 31a47c5 l.13520–13550) carries the activities `𝓔_j`, which
depend on the external connection: `𝓔_0 = 0` (l.13524) and
`𝓔_{j+1} = 𝓛(R𝓔_j)^nat + 𝓛δE_j^det + E_j^*(m_j, 𝓔_j)` (eq:rgfl-slot-recursion, l.13536–13540), "the
corresponding maps proved earlier" (l.13546); "the trajectory exists up to a level if every
preceding `(m_j, 𝓔_j)` lies in `Ball_j^x(4)`" (l.13547–13548). prop:rgfl-continuation
(l.13602–13634) bounds it. This file defines it on the pair levels `chamberFlowPairSpace`:

* `chamberFlowPairStepSucc`, `chamberFlowPairStepZero`, `chamberFlowPairStep` (definitions,
  labels RV130-f, -m, -n): `Φ_j^x` of l.13552–13554, the printed three-term sum (at level zero
  `𝓛δE_0^det + E_0^*(m, 0)`, l.12730–12734), restricted to the next connection domain and moved
  to the next level by `castSide`, when the level data are non-degenerate, `(m, 𝓔) ∈ Ball_j^x(4)`
  and the restricted sum is the family of a member of the next pair space; `0` otherwise;
* `chamberFlowPairActivity` (definition, label RV130-o): the activities of the trajectory AT A
  GIVEN MASS SEQUENCE `μ`: `𝓔_0 = 0`, `𝓔_{j+1} = Φ_j^x(μ_j, 𝓔_j)`. The recursively produced
  masses `m_{j+1} = L(m_j + m(E_j))` (l.13528) are not defined here: the statements below hold for
  every mass sequence in the mass window, the produced one included;
* `exp_neg_depthLogCharge_le_succ`: `e_j ≤ e_{j+1}` below the cutoff;
* `norm_chamberFlowPairActivity_le_of_window` (REDUCTION on the pair window line, about the
  truncated maps, label RV130-ad):
  eq:rgfl-activity-bound (l.13605–13610) without its first inequality, by the induction of the
  print (l.13617–13625) and `tunedActivity_le`.

## References

* QED3.tex (31a47c5): §RGFL l.13520–13634; §RGNL thm:rgnl-current-step (l.12695–12741).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer OddCover SimpleGraph

section Step

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

open Classical in
/-- Label RV130-f. DEFINITIONAL CHOICE, the pair copy of label RV115-b on Ball(4). QED3.tex 31a47c5
l.13536–13540, l.13552–13554 (Φ_j^x), l.13547–13548 (the trajectory exists while (m_j, 𝓔_j) ∈
Ball_j^x(4)), l.12525–12532. The value is the three-term sum of
exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace at the level data (the carrier's
chamberContraction, the reblocked determinantShift of chamberDeterminantTerm,
chamberScaledCorrection; their identity with the printed 𝓛(R𝓔)^nat, 𝓛δE^det, E^* is that of their
own labels), restricted to R̃_{k+1} × 𝔛_{k+1} and moved by castSide, when (i) the level data are
non-degenerate, (ii) |μ| ≤ 4 e_k^{3/4−8ε} and ‖𝓔‖ ≤ 4 e_k^{1/4−7ε}, (iii) the restricted sum is the
family of a member of K_{k+1}^x (that member is unique); 0 otherwise. The print makes none of these
choices. (iii) is the 'Moreover' membership (l.12717), compiled below a charge ceiling at abstract
level data; its application at the level data of the flow is OWED. Until it is compiled, a statement
about chamberFlowPairStep is a statement about the truncated map, and the zero map satisfies the
size line of eq:rgfl-window-estimates. The one-connection map is truncated at the unit ball, so
Φ_k(m, 𝓔|₀) = Φ_k^x(m, 𝓔)|₀ can hold on the unit ball only.

DEFINITIONAL CHOICE off the ball, as the print makes none (QED3.tex 31a47c5 l.13547–13548,
l.13552–13556).

**`Φ_k^x` at a level `k = j + 1 ≥ 1`** (eq:rgfl-slot-recursion l.13536–13540,
`Φ_j^x(m, 𝓔) = 𝓛(R𝓔)^nat + 𝓛δE_j^det + E_j^*(m, 𝓔)`, l.13552–13554): when (i) the level data are
non-degenerate (`1 < L`, `v̂_{K-k} > 0`, `k + 1 ≤ K`, `m + 2 ≤ T + (K - (k + 1))`, so that
`K'_k = L K'_{k+1}`), (ii) `(μ, 𝓔) ∈ Ball_k^x(4)` (`|μ| ≤ 4 e_k^{3/4-8ε}`, `‖𝓔‖ ≤ 4 e_k^{1/4-7ε}`,
the domain of `E_k^*`, l.12525, and the existence condition l.13547–13548) and (iii) the printed sum
of `exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace` at the level data (cube
side `M = L^m`, block side `K'_k`, charge `e_k = exp(-v̂_{K-k})`, bare mass `depthMass`, character
`π / e_k`, box radius `v̂_{K-k}^{p₀}`, incoming mass `μ`, incoming activity `𝓔`), restricted to
`R̃_{k+1} × 𝔛_{k+1}`, is the family of a member `F` of `K_{k+1}^x` at the step's output torus: that
member moved to level `k + 1` (`castSide`). `0` otherwise. (iii) is the "Moreover" sentence
(l.12717–12720), a theorem below the charge ceiling for every rate of the window
(`exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate`); the definition does
not use it. -/
def chamberFlowPairStepSucc (j : ℕ) (μ : ℝ) (E : chamberFlowPairSpace L m T K vK ε α κ (j + 1)) :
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
              chamberScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
                (chamberFlowSide L m T K (j + 1)) (depthMass L mbar K)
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
/-- Label RV130-m. DEFINITIONAL CHOICE, as label RV130-f at level zero. QED3.tex 31a47c5
l.12730–12734 (𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)), l.13524, l.8688–8690. The family is that of
exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace at the level data, with all
four polymer sets the connected polymers, the generator map chamberLegScaling, and the box radius
written v̂_K^{p₀} (that statement writes (−log e)^p; equal at e = exp(−v̂_K)); as the printed 𝓔⁺ it
carries the REDUCTION named in that statement's docstring (DEF-W111-CHAR (a); the density
identities). 0 at degenerate level data, for |μ| > 4 e_0^{3/4−8ε}, and where the restricted family
is not a member of K_1^x.

DEFINITIONAL CHOICE off the ball, as the print makes none (QED3.tex 31a47c5 l.13547–13548,
l.13552–13556).

**`Φ_0^x(m, 0)` at level zero** (eq:rgfl-slot-recursion at `j = 0` with `𝓔_0 = 0`, l.13524; the
level-zero outgoing activity `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)`, l.12730–12734, at both connections):
when the level data are non-degenerate, `|μ| ≤ 4 e_0^{3/4-8ε}` and the pair family
`(𝒜, 𝒞) ↦ 𝓛δE_0^det(Y; 𝒜, 𝒞) + E_0^*(Y; 𝒜, 𝒞)` of
`exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace` at the level data
(charge `e_0 = exp(-v̂_K)`, bare mass `depthMass`, character `π / e_0`, box radius `v̂_K^{p₀}`,
leg weights `(e_0^{-1/4}/4, e_0^{-1/4+ε}/4)`, all polymer sets the connected polymers), restricted
to the level-`1` connection domain, is the family of a member of `K_1^x`: that member moved to
level `1`; `0` otherwise. -/
def chamberFlowPairStepZero (μ : ℝ) : chamberFlowPairSpace L m T K vK ε α κ (0 + 1) :=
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
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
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

/-- Label RV130-n. The two maps by level (labels RV130-m, RV130-f); at level 0 the activity argument
(the one point) is ignored.

**The pair step maps of the flow** `Φ_j^x : ℝ × K_j^x → K_{j+1}^x` (QED3.tex 31a47c5
eq:rgfl-slot-recursion l.13536–13540, l.13552–13554): `chamberFlowPairStepZero` at `j = 0`,
`chamberFlowPairStepSucc` at `j ≥ 1` (`0` off the ball, at degenerate level data and where the
restricted printed sum is not a member of the next pair space). -/
def chamberFlowPairStep : ∀ j, ℝ → chamberFlowPairSpace L m T K vK ε α κ j →
    chamberFlowPairSpace L m T K vK ε α κ (j + 1)
  | 0 => fun μ _ ↦ chamberFlowPairStepZero ρ L m T K vK ε α κ bE mbar p0 μ
  | j + 1 => fun μ E ↦ chamberFlowPairStepSucc ρ L m T K vK ε α κ bE mbar p0 j μ E

/-- Label RV130-o. AUXILIARY: the slot recursion (l.13524, l.13536–13540) driven by a GIVEN mass
sequence μ. The print's 𝓔_j is its value at the recursively produced masses m_{j+1} = L(m_j +
m(E_j)) (l.13528), which are not defined on the carrier. Where a step is truncated (label RV130-f)
the value is 0 and the recursion continues from 0: such a value is no activity of the print.

**The activities of the pair trajectory at a mass sequence**
(QED3.tex 31a47c5 l.13524, eq:rgfl-slot-recursion l.13536–13540): `𝓔_0 = 0` and
`𝓔_{j+1} = Φ_j^x(μ_j, 𝓔_j)`, for a GIVEN sequence of masses `μ`. The print's trajectory takes the
recursively produced masses `m_{j+1} = L(m_j + m(E_j))` (l.13528); they are not defined here, and
the statements on this family hold for every `μ` in the mass window. Off the balls the step maps
are `0` (`chamberFlowPairStepSucc`), so the family is total. -/
def chamberFlowPairActivity (μ : ℕ → ℝ) : ∀ j, chamberFlowPairSpace L m T K vK ε α κ j
  | 0 => 0
  | j + 1 => chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 j (μ j)
      (chamberFlowPairActivity μ j)

/-- `𝓔_0 = 0` (QED3.tex 31a47c5 l.13524). -/
theorem chamberFlowPairActivity_zero (μ : ℕ → ℝ) :
    chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ 0 = 0 :=
  rfl

/-- `𝓔_{j+1} = Φ_j^x(μ_j, 𝓔_j)` with the truncated step maps (label RV130-f) (QED3.tex 31a47c5
eq:rgfl-slot-recursion l.13536–13540). -/
theorem chamberFlowPairActivity_succ (μ : ℕ → ℝ) (j : ℕ) :
    chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ (j + 1) =
      chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 j (μ j)
        (chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ j) :=
  rfl

end Step

/-- **`e_j ≤ e_{j+1}` below the cutoff** (QED3.tex 31a47c5 eq:rgfl-physical-scales l.13340,
`e_{j+1} = L^{1/2} e_j`): for `j + 1 ≤ K`, `exp(-v̂_{K-j}) ≤ exp(-v̂_{K-(j+1)})`
(`exp_neg_depthLogCharge_succ_mul_sqrt` and `√L ≥ 1`). -/
theorem exp_neg_depthLogCharge_le_succ {L : ℕ} [NeZero L] {vK : ℝ} {K j : ℕ} (hj : j + 1 ≤ K) :
    Real.exp (-depthLogCharge L vK (K - j)) ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) := by
  have hs : K - j = K - (j + 1) + 1 := by omega
  rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1))]
  refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
  rw [Real.one_le_sqrt]
  exact Nat.one_le_cast.2 (NeZero.pos L)

section Continuation

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

/-- Label RV130-ad. REDUCTION on hΦ, ABOUT THE TRUNCATED MAPS (label RV130-f). hΦ: the second line
of eq:rgfl-window-estimates (QED3.tex 31a47c5 l.13566–13568) in the pair norm (l.13574) for
chamberFlowPairStep at every level i < t on the unit ball; where a step is truncated to 0 it holds
trivially, so hΦ is the printed line only together with the membership at the level data (owed).
Conclusion: eq:rgfl-activity-bound (l.13606–13610) without its first inequality, for
chamberFlowPairActivity μ — the print's 𝓔_j only where no step below j is truncated. NOT STATED of
prop:rgfl-continuation: "the trajectory is defined to j" (l.13605: the absence of truncation),
‖E_j‖_j ≤ ‖𝓔_j‖_j^x, E_j = 𝓔_j|₀, the mass and vacuum spaces. Hypotheses: |μ_i| ≤ w_i^m for i < t
(GENERALISATION: any mass sequence); 4e_i^ε ≤ 1 for i ≤ t (implied by l.13598–13600); t ≤ K. No
constant is existential: 1/16, 2, 32/15, 4 are the printed numbers at every level.

REDUCTION on the pair window line `hΦ`, named first: PREMISE `hΦ` is the second line of
eq:rgfl-window-estimates (QED3.tex 31a47c5 l.13566–13568) in the pair norm ("The size bound holds
also in the norm `‖·‖_{j+1}^x`", l.13574) for the step maps `chamberFlowPairStep` at every level
`i < t`, on the unit ball: `‖Φ_i^x(ν, 𝓔)‖/w_{i+1}^E ≤ (1/16) ‖𝓔‖/w_i^E + 2 e_{i+1}^ε` for
`|ν| ≤ w_i^m`, `‖𝓔‖ ≤ w_i^E`. It is not proved here: at `i ≥ 1` it follows from the every-rate pair
step `exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate` at the level data
with the arithmetic of l.13575–13584; at `i = 0` from the level-zero pair step. WEAKER than the
print, said next: the first inequality `‖E_j‖_j ≤ ‖𝓔_j‖_j^x` of eq:rgfl-activity-bound (the
identification `E_j = 𝓔_j|₀`) is not stated; the consequence `4 e_i^ε ≤ 1` of the charge condition
(l.13598–13600) is a hypothesis; the stop `t` is any level `t ≤ K`. GENERALISATION: every mass
sequence `μ` with `|μ_i| ≤ w_i^m` for `i < t`, the recursively produced one included.

**prop:rgfl-continuation, eq:rgfl-activity-bound** (QED3.tex 31a47c5 l.13602–13610, proof
l.13617–13625): with `e_i = exp(-v̂_{K-i})`, `w_i^m = e_i^{3/4-8ε}`, `w_i^E = e_i^{1/4-7ε}`
(l.13517–13519), for every `j ≤ t` the pair trajectory `𝓔_j = chamberFlowPairActivity μ j` obeys
`‖𝓔_j‖ ≤ (32/15) e_j^ε w_j^E ≤ 4 e_j^{1/4-6ε} ≤ w_j^E`. In particular every `(μ_i, 𝓔_i)`, `i < t`,
lies in the unit ball, where the step applies ("induction justifies every preceding application
of the step", l.13626–13627). Proof: the print's induction, `A_i = ‖𝓔_i‖/w_i^E`, `A_0 = 0`,
`A_{i+1} ≤ A_i/16 + 2 e_{i+1}^ε` from `hΦ` (the ball from the induction hypothesis), and
`tunedActivity_le` (Tuning); `e_i^ε` is nondecreasing (`exp_neg_depthLogCharge_le_succ`). -/
theorem norm_chamberFlowPairActivity_le_of_window (μ : ℕ → ℝ) {t : ℕ} (htK : t ≤ K)
    (hε : 0 ≤ ε)
    (hΦ : ∀ i < t, ∀ (ν : ℝ) (𝓔 : chamberFlowPairSpace L m T K vK ε α κ i),
      |ν| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) →
      ‖𝓔‖ ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) →
      ‖chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 i ν 𝓔‖ /
          Real.exp (-depthLogCharge L vK (K - (i + 1))) ^ (1 / 4 - 7 * ε) ≤
        ‖𝓔‖ / Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) / 16 +
          2 * Real.exp (-depthLogCharge L vK (K - (i + 1))) ^ ε)
    (hμ : ∀ i < t, |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
    (h4 : ∀ i ≤ t, 4 * Real.exp (-depthLogCharge L vK (K - i)) ^ ε ≤ 1) :
    ∀ j ≤ t,
      ‖chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ j‖ ≤
          32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
            Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ∧
        32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
            Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ≤
          4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
        4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ≤
          Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) := by
  have hepos : ∀ i, 0 < Real.exp (-depthLogCharge L vK (K - i)) := fun i ↦ Real.exp_pos _
  have hwpos : ∀ i, 0 < Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) :=
    fun i ↦ Real.rpow_pos_of_pos (hepos i) _
  have hmono : ∀ i < t, Real.exp (-depthLogCharge L vK (K - i)) ^ ε ≤
      Real.exp (-depthLogCharge L vK (K - (i + 1))) ^ ε := fun i hi ↦
    Real.rpow_le_rpow (hepos i).le (exp_neg_depthLogCharge_le_succ (by omega)) hε
  have key : ∀ j ≤ t, ∀ i ≤ j,
      ‖chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ i‖ /
          Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) ≤
        32 / 15 * Real.exp (-depthLogCharge L vK (K - i)) ^ ε := by
    intro j hj
    induction j with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [chamberFlowPairActivity_zero, norm_zero, zero_div]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hepos 0).le _)
    | succ j ih =>
      have ih' := ih (by omega)
      have hstep : ∀ i < j + 1,
          ‖chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ (i + 1)‖ /
              Real.exp (-depthLogCharge L vK (K - (i + 1))) ^ (1 / 4 - 7 * ε) ≤
            ‖chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ i‖ /
                Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) / 16 +
              2 * Real.exp (-depthLogCharge L vK (K - (i + 1))) ^ ε := by
        intro i hi
        have hA := ih' i (by omega)
        have h4i := h4 i (by omega)
        have hball : ‖chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ i‖ ≤
            Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) :=
          (div_le_one (hwpos i)).1 (by linarith)
        rw [chamberFlowPairActivity_succ]
        exact hΦ i (by omega) (μ i) _ (hμ i (by omega)) hball
      have H := tunedActivity_le
        (A := fun i ↦ ‖chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ i‖ /
          Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
        (κ := fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ ε) (t := j + 1)
        (by simp only [chamberFlowPairActivity_zero, norm_zero, zero_div])
        (Real.rpow_nonneg (hepos 0).le _) (fun i hi ↦ hmono i (by omega)) hstep
      exact fun i hi ↦ H i hi
  intro j hj
  have hA := key j hj j le_rfl
  have hw := hwpos j
  have he := hepos j
  have ha : 0 ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ ε := Real.rpow_nonneg he.le _
  have hsplit : Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) =
      Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
        Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) := by
    rw [← Real.rpow_add he]
    ring_nf
  have haw : 0 ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
      Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) := mul_nonneg ha hw.le
  refine ⟨?_, ?_, ?_⟩
  · have h := (div_le_iff₀ hw).1 hA
    linarith
  · rw [hsplit]
    linarith
  · rw [hsplit]
    have h4w := mul_le_mul_of_nonneg_right (h4 j hj) hw.le
    linarith

end Continuation

end AbelianGauge
