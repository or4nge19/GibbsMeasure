/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairAgreeOne
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionCover

/-!
# The step comparison at the levels `k ≥ 1`, reduced to its determinant and logarithm entries

The induction step of QED3.tex 31a47c5, proof of thm:rgfl-common-pair (l.13779–13789), at a level
`k = j + 1 ≥ 1`: thm:rgcov-step-comparison (l.13179–13193) for the pair step
`Φ_k^x(m, 𝓔) = 𝓛(R𝓔)^nat + 𝓛δE_k^det + E_k^*(m, 𝓔)` (eq:rgfl-slot-recursion l.13536–13540) on two
sides, each run at a photon fluctuation family (a binder; at the torus's own family the step is
`chamberFlowPairStepSucc`, `chamberFlowPairStepSuccOf_weakenedBasisFluctuation`). The incoming
activities agree on flat polymers and are not zero.

REDUCTION, said first. Two entries of the step and the two memberships are PREMISES of the main
statement: (D) the determinant shifts of the two sides at level `k` agree on flat polymers at the
scaled connections of the outgoing domains (the comparison of the local determinants at `k ≥ 1`,
l.13224–13243); (L) the connected logarithms at the activity legs `E_k^#(m, 𝓔_i)` of the two sides
agree on flat polymers at the scaled connections (the local calculus, l.13245–13288: the incoming
activities at the shifted connections, the first localization with `M_k` and `Ψ`, the kernel
coefficients, the Mayer identification); (M) on each side the restricted three-term sum is the
family of a member of the next pair space (the "Moreover" of thm:rgnl-current-step, l.12717;
proved at the torus's own family,
`exists_chargeCeiling_chamberFlowPairStepSucc_eq_castSide_of_rate`; at the projected family of
the reference torus it is not on the carrier at `k ≥ 1`).
Proved here: the first term (`agreeOnFlat_chamberContraction_chamberFlowPair`, from the incoming
agreement), the reblocking of the second and third terms, the sum of the three terms, the move to
the next level and the truncation of the step on the ball.

* `chamberFlowPairAgree_succ_iff`: the relation at a level `j + 1` is `AgreeOnFlat` (`Iff.rfl`).
* `chamberRealActivitySpace.agreeOnFlat_castSide_of_add_add`: three agreeing summands, moved by
  `castSide`, agree.
* `chamberFlowPairStepSuccOf_eq_castSide_of_mem`: on `Ball_k^x(4)` the pair step at a photon
  fluctuation family is the member of its membership condition, moved to the next level.
* `chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat`: the step comparison at `k = j + 1` from (D),
  (L) and (M).

NARROWER THAN THE PRINT: the photon family only; the fermion families are those of each torus.
Nothing here is a step of the print's proof until (D), (L) and (M) are theorems at the flow's
data. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

/-- **The relation at a level `j + 1` is agreement on flat polymers** at the cubes of side
`L^{j+1} L^m` and the margin `14 (2L + 1)` (`chamberFlowPairAgree` at a successor level; the form
of `chamberFlowPairAgree_one_iff` at every level `≥ 1`). -/
theorem chamberFlowPairAgree_succ_iff (L : ℕ) [NeZero L] (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] (j : ℕ)
    (E₁ : chamberFlowPairSpace L m T₁ K vK ε α κ (j + 1))
    (E₂ : chamberFlowPairSpace L m T₂ K vK ε α κ (j + 1)) :
    chamberFlowPairAgree L m T₁ T₂ K vK ε α κ (j + 1) E₁ E₂ ↔
      AgreeOnFlat (L ^ (j + 1) * L ^ m) (14 * (2 * L + 1)) E₁.1.1 E₂.1.1 :=
  Iff.rfl

/-- **Three agreeing summands, moved by `castSide`, agree** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13309–13312: "Each of the three terms ... agrees before scaling ...
Their outgoing sums agree"): the form of `chamberRealActivitySpace.agreeOnFlat_castSide_of_add`
for members whose families are the restrictions of sums `f_i + g_i + h_i` of three families, each
pair of which agrees on flat polymers after restriction. -/
theorem chamberRealActivitySpace.agreeOnFlat_castSide_of_add_add {M : ℕ}
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] {ε α κ R₀ : ℝ}
    {n n' N₁ N₁' K₁ K₁' N₂ N₂' K₂ K₂' : ℕ} [NeZero n] [NeZero n'] [NeZero N₁] [NeZero N₁']
    [NeZero K₁] [NeZero K₁'] [NeZero N₂] [NeZero N₂'] [NeZero K₂] [NeZero K₂']
    {e₁ e₁' e₂ e₂' : ℝ}
    {_ : Fact (∀ g : ActivityLeg (n * N₁) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₁ ^ (-1 / 4 : ℝ)) (e₁ ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    {_ : Fact (∀ g : ActivityLeg (n' * N₁') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₁' ^ (-1 / 4 : ℝ)) (e₁' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    {_ : Fact (∀ g : ActivityLeg (n * N₂) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₂ ^ (-1 / 4 : ℝ)) (e₂ ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    {_ : Fact (∀ g : ActivityLeg (n' * N₂') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e₂' ^ (-1 / 4 : ℝ)) (e₂' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)}
    (hn : n = n') (hN₁ : N₁ = N₁') (hK₁ : K₁ = K₁') (he₁ : e₁ = e₁') (hN₂ : N₂ = N₂')
    (hK₂ : K₂ = K₂') (he₂ : e₂ = e₂') {r : ℕ}
    (E₁ : chamberRealActivitySpace n N₁ M K₁ e₁ ε α κ R₀)
    (E₂ : chamberRealActivitySpace n N₂ M K₂ e₂ ε α κ R₀)
    {A₁ : chamberRealActivitySpace n' N₁' M K₁' e₁' ε α κ R₀}
    {A₂ : chamberRealActivitySpace n' N₂' M K₂' e₂' ε α κ R₀}
    (hA₁ : A₁ = chamberRealActivitySpace.castSide (α := α) (κ := κ) (R₀ := R₀) hn hN₁ hK₁ he₁ E₁)
    (hA₂ : A₂ = chamberRealActivitySpace.castSide (α := α) (κ := κ) (R₀ := R₀) hn hN₂ hK₂ he₂ E₂)
    {f₁ g₁ h₁ : Finset (Fin 3 → ZMod K₁) → (LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N₁) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {f₂ g₂ h₂ : Finset (Fin 3 → ZMod K₂) → (LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N₂) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE₁ : E₁.1.1 = restrictFamily (connectionDomain (ι := Fin 3) n N₁ M R₀ α
      (connectionThreshold e₁ ε 1) (connectionThreshold e₁ ε 2) (connectionThreshold e₁ ε 3)
      (e₁ ^ (-1 + 2 * ε)) (e₁ ^ (-1 + 3 * ε))) (fun Y ζ ↦ f₁ Y ζ + g₁ Y ζ + h₁ Y ζ))
    (hE₂ : E₂.1.1 = restrictFamily (connectionDomain (ι := Fin 3) n N₂ M R₀ α
      (connectionThreshold e₂ ε 1) (connectionThreshold e₂ ε 2) (connectionThreshold e₂ ε 3)
      (e₂ ^ (-1 + 2 * ε)) (e₂ ^ (-1 + 3 * ε))) (fun Y ζ ↦ f₂ Y ζ + g₂ Y ζ + h₂ Y ζ))
    (hf : AgreeOnFlat (n * M) r
      (restrictFamily (connectionDomain (ι := Fin 3) n N₁ M R₀ α (connectionThreshold e₁ ε 1)
        (connectionThreshold e₁ ε 2) (connectionThreshold e₁ ε 3) (e₁ ^ (-1 + 2 * ε))
        (e₁ ^ (-1 + 3 * ε))) f₁)
      (restrictFamily (connectionDomain (ι := Fin 3) n N₂ M R₀ α (connectionThreshold e₂ ε 1)
        (connectionThreshold e₂ ε 2) (connectionThreshold e₂ ε 3) (e₂ ^ (-1 + 2 * ε))
        (e₂ ^ (-1 + 3 * ε))) f₂))
    (hg : AgreeOnFlat (n * M) r
      (restrictFamily (connectionDomain (ι := Fin 3) n N₁ M R₀ α (connectionThreshold e₁ ε 1)
        (connectionThreshold e₁ ε 2) (connectionThreshold e₁ ε 3) (e₁ ^ (-1 + 2 * ε))
        (e₁ ^ (-1 + 3 * ε))) g₁)
      (restrictFamily (connectionDomain (ι := Fin 3) n N₂ M R₀ α (connectionThreshold e₂ ε 1)
        (connectionThreshold e₂ ε 2) (connectionThreshold e₂ ε 3) (e₂ ^ (-1 + 2 * ε))
        (e₂ ^ (-1 + 3 * ε))) g₂))
    (hh : AgreeOnFlat (n * M) r
      (restrictFamily (connectionDomain (ι := Fin 3) n N₁ M R₀ α (connectionThreshold e₁ ε 1)
        (connectionThreshold e₁ ε 2) (connectionThreshold e₁ ε 3) (e₁ ^ (-1 + 2 * ε))
        (e₁ ^ (-1 + 3 * ε))) h₁)
      (restrictFamily (connectionDomain (ι := Fin 3) n N₂ M R₀ α (connectionThreshold e₂ ε 1)
        (connectionThreshold e₂ ε 2) (connectionThreshold e₂ ε 3) (e₂ ^ (-1 + 2 * ε))
        (e₂ ^ (-1 + 3 * ε))) h₂)) :
    AgreeOnFlat (n' * M) r A₁.1.1 A₂.1.1 := by
  exact chamberRealActivitySpace.agreeOnFlat_castSide_of_add hn hN₁ hK₁ he₁ hN₂ hK₂ he₂ E₁ E₂ hA₁
    hA₂ (f₁ := fun Y ζ ↦ f₁ Y ζ + g₁ Y ζ) (g₁ := h₁) (f₂ := fun Y ζ ↦ f₂ Y ζ + g₂ Y ζ) (g₂ := h₂)
    hE₁ hE₂ (Extraction.agreeOnFlat_add hf hg) hh

open Classical in
/-- **On `Ball_k^x(4)` the pair step map at a photon fluctuation family, at a level
`k = j + 1 ≥ 1`, is the member of its membership condition** (the twin of
`chamberFlowPairStepSucc_eq_castSide_of_mem` with `chamberFlowPairStepSuccOf` at a family `Z`;
REDUCTION on the membership `hF`, named first; QED3.tex 31a47c5 eq:rgfl-slot-recursion
l.13536–13540, the step maps l.13552–13554, the existence condition l.13547–13548): if `F` is a
member of `K_{k+1}^x` at the step's output torus whose family is the sum
`𝓛(R𝓔)^nat + 𝓛δE_k^det + E_k^*(μ, 𝓔)` with `E_k^*` at `Z`, restricted to `R̃_{k+1} × 𝔛_{k+1}`, then
under the non-degenerate level data `h`, `|μ| ≤ 4 e_k^{3/4-8ε}` and `‖𝓔‖ ≤ 4 e_k^{1/4-7ε}` the
truncated map at `Z` is `F` moved to level `k + 1` (`castSide`). The membership at a family other
than the torus's own is not proved on the carrier at `k ≥ 1`. -/
theorem chamberFlowPairStepSuccOf_eq_castSide_of_mem (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ)
    (vK ε α κ : ℝ) {κb : Type*} [Fintype κb] (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    (j : ℕ)
    (Z :
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K (j + 1))) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K (j + 1)) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1))) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K (j + 1))) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))))
          (Fin 3) → ℂ)
    (μ : ℝ) (E : chamberFlowPairSpace L m T K vK ε α κ (j + 1))
    (h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
      m + 2 ≤ T + (K - (j + 1 + 1))) :
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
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
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
        ∀ F : chamberRealActivitySpace (L * L ^ (j + 1))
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
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (μ : ℂ) E.1.1 Y ζ) →
      |μ| ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
      ‖E‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
      chamberFlowPairStepSuccOf ρ L m T K vK ε α κ mbar p0 j Z μ E =
      chamberRealActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F := by
  intro F hF hμ hE
  unfold chamberFlowPairStepSuccOf
  refine (dite_eq_left h).trans ?_
  exact dite_and_exists_choose_eq _ 0 ⟨hμ, hE⟩ hF
    (fun F' hF' ↦ Subtype.ext (Subtype.ext (hF'.trans hF.symm)))

open Classical in
/-- **The step comparison at a level `k = j + 1 ≥ 1`, REDUCED to its determinant and logarithm
entries** (QED3.tex 31a47c5, proof of thm:rgfl-common-pair l.13779–13789 at its induction step,
with thm:rgcov-step-comparison l.13179–13193 and the assembly of its proof l.13294–13313): on two
sides `T`, `S` with `L ≥ 3`, `ε ≤ 1`, `α ≥ 0`, at least `13` blocks per side and non-degenerate
level data, each side with its photon fluctuation family (`Z` on `T`, `W` on `S`), let `(μ, 𝓔)`
and `(μ, 𝓖)` lie in the balls `Ball_k^x(4)` with ONE mass `μ`. PREMISES, said first: (M) `F`, `H`
are members of the next pair spaces whose families are the restricted three-term sums of the two
sides; (D) the determinant shifts of `chamberDeterminantTerm` at level `k` agree on flat polymers
at the scaled connections of the outgoing domains; (L) the logarithms at the activity legs
`chamberActivityLogarithmOf` at `(μ, 𝓔)`, `(μ, 𝓖)` and the two families agree on flat polymers at
the scaled connections. IF the incoming activities agree on flat polymers
(`chamberFlowPairAgree` at level `j + 1`), THEN the outgoing activities
`chamberFlowPairStepSuccOf` of the two sides agree on flat polymers (`chamberFlowPairAgree` at
level `j + 2`). Proof: both steps are the members moved to the next level
(`chamberFlowPairStepSuccOf_eq_castSide_of_mem`); the first terms agree by
`agreeOnFlat_chamberContraction_chamberFlowPair` (from the incoming agreement), the second by
`agreeOnFlat_determinantTerm_chamberFlowPair` (reblocking of (D)), the third by
`agreeOnFlat_chamberScaledCorrectionOf_of_activityLogarithm` (reblocking of (L)); sums and
`castSide` keep agreement. None of (M) at a family other than the torus's own, (D), (L) is proved
on the carrier at `k ≥ 1`. NARROWER THAN THE PRINT: the photon family only; the fermion families
are those of each torus. -/
theorem chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat (ρ : ℝ) (L : ℕ) [NeZero L]
    (hL : 3 ≤ L) (m T S K : ℕ) (vK ε α κ : ℝ) (hε : ε ≤ 1) (hα : 0 ≤ α)
    {κb κc : Type*} [Fintype κb] [Fintype κc] (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    (j : ℕ)
    (Z :
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K (j + 1))) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K (j + 1)) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1))) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K (j + 1))) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))))
          (Fin 3) → ℂ)
    (W :
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m S K (j + 1))) × κc ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m S K (j + 1)) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m S K (j + 1))) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m S K (j + 1))) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m S K (j + 1)))))
          (Fin 3) → ℂ)
    (μ : ℝ) (E : chamberFlowPairSpace L m T K vK ε α κ (j + 1))
    (G : chamberFlowPairSpace L m S K vK ε α κ (j + 1))
    (hsT : 13 ≤ chamberFlowSide L m T K (j + 1)) (hsS : 13 ≤ chamberFlowSide L m S K (j + 1))
    (h₁ : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
      m + 2 ≤ T + (K - (j + 1 + 1)))
    (h₂ : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
      m + 2 ≤ S + (K - (j + 1 + 1))) :
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h₁.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h₁.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI lT : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI l'T : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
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
    haveI fT : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI f'T := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
    haveI lS : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m S K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m S K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI l'S : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m S K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m S K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m S K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI fS : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m S K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI f'S := chamberFlowSpace.fact_weight_pos L m S K vK ε (j + 1);
        ∀ F : chamberRealActivitySpace (L * L ^ (j + 1))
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
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (μ : ℂ) E.1.1 Y ζ) →
        ∀ H : chamberRealActivitySpace (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m S K (j + 1)) (L ^ m) (chamberFlowSide L m S K (j + 1))
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
          H.1.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m S K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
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
              chamberContraction (rfl : L ^ m * chamberFlowSide L m S K (j + 1) =
                  L ^ m * chamberFlowSide L m S K (j + 1))
                (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m S K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m S K (j + 1)))
                (extendFamily _ G.1.1) Y ζ +
              reblockFamily (connectedPolymers (L * chamberFlowSide L m S K (j + 1)))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m S K (j + 1))))
                (chamberLegScaling
                  (show L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m S K (j + 1))) =
                    L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m S K (j + 1)) by ring)
                  (show L ^ (j + 1) * L ^ m ≤ L * L ^ (j + 1) * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m S K (j + 1)))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ
                    (ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m S K (j + 1))))
                      (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m S K (j + 1)) (j + 1) (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))) X ζ)) Y ζ +
              chamberScaledCorrectionOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
                (chamberFlowSide L m S K (j + 1)) W (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (connectedPolymers (L * chamberFlowSide L m S K (j + 1)))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
                (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
                    Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
                  (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
                  (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
                (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
                (coarseTransportMap (ZMod.torusCast _) L (j + 1)
                  (L * (L ^ m * chamberFlowSide L m S K (j + 1))))
                (connectedPolymers (L * chamberFlowSide L m S K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m S K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m S K (j + 1))) (μ : ℂ) G.1.1 Y ζ) →
      |μ| ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
      ‖E‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
      ‖G‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
      chamberFlowPairAgree L m T S K vK ε α κ (j + 1) E G →
      AgreeOnFlat (L ^ (j + 1) * L ^ m) (14 * (2 * L + 1))
        (fun X (ζ : connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1)) ''
            connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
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
              (-1 + 3 * ε))) ↦
          algebraMap ℂ (ExteriorAlgebra ℂ
            (ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
              (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
            (determinantShift (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1))
              (j + 1) (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))) X ζ.1))
        (fun X (ζ : connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m S K (j + 1)) ''
            connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m S K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 3 * ε))) ↦
          algebraMap ℂ (ExteriorAlgebra ℂ
            (ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m S K (j + 1))))
              (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
            (determinantShift (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m S K (j + 1))
              (j + 1) (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))) X ζ.1)) →
      AgreeOnFlat (L ^ (j + 1) * L ^ m) (14 * (2 * L + 1))
        (fun X (ζ : connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1)) ''
            connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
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
              (-1 + 3 * ε))) ↦
          chamberActivityLogarithmOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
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
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (μ : ℂ) E.1.1 X ζ.1)
        (fun X (ζ : connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m S K (j + 1)) ''
            connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m S K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 3 * ε))) ↦
          chamberActivityLogarithmOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
          (chamberFlowSide L m S K (j + 1)) W (depthMass L mbar K)
          (Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (connectedPolymers (L * chamberFlowSide L m S K (j + 1)))
          (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
              Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L (j + 1)
            (L * (L ^ m * chamberFlowSide L m S K (j + 1))))
          (connectedPolymers (L * chamberFlowSide L m S K (j + 1)))
          (connectedPolymers (L * chamberFlowSide L m S K (j + 1))) (μ : ℂ) G.1.1 X ζ.1) →
      chamberFlowPairAgree L m T S K vK ε α κ (j + 1 + 1)
        (chamberFlowPairStepSuccOf ρ L m T K vK ε α κ mbar p0 j Z μ E)
        (chamberFlowPairStepSuccOf ρ L m S K vK ε α κ mbar p0 j W μ G) := by
  intro F hF H hH hμ hE hG hagree hdet hlog
  have hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h₁.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
      (by exact_mod_cast h₁.1)))) (Real.rpow_pos_of_pos he _)) four_pos
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have lT : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
    ⟨legWeight_pos hw hw₁ hw₂⟩
  have l'T : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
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
  have lS : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
      chamberFlowSide L m S K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m S K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
    ⟨legWeight_pos hw hw₁ hw₂⟩
  have l'S : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m S K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m S K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m S K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact one_pos
      · exact legWeight_pos hw hw₁ hw₂ b⟩
  have e₁ := chamberFlowPairStepSuccOf_eq_castSide_of_mem ρ L m T K vK ε α κ mbar p0 j Z μ E h₁ F
    hF hμ hE
  have e₂ := chamberFlowPairStepSuccOf_eq_castSide_of_mem ρ L m S K vK ε α κ mbar p0 j W μ G h₂ H
    hH hμ hG
  have hc := agreeOnFlat_chamberContraction_chamberFlowPair L hL m T S K vK ε α κ hε hα j hsT hsS
    E G hagree
  have hd := agreeOnFlat_determinantTerm_chamberFlowPair ρ L m T S K vK ε α mbar j hdet
  have hs := agreeOnFlat_chamberScaledCorrectionOf_of_activityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ
    L α (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1)) (chamberFlowSide L m S K (j + 1))
    (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1 (μ : ℂ)
    Z _ _ _ _ _ _ E.1.1 W _ _ _ _ _ _ G.1.1 (fun ζ hζ ↦ Set.mem_image_of_mem _ hζ)
    (fun ζ hζ ↦ Set.mem_image_of_mem _ hζ) (by omega : 2 ≤ 14 * (2 * L + 1)) hlog
  exact (chamberFlowPairAgree_succ_iff L m T S K vK ε α κ (j + 1) _ _).2
    (chamberRealActivitySpace.agreeOnFlat_castSide_of_add_add _ _ _ _ _ _ _ F H e₁ e₂ hF hH hc hd
      hs)

end AbelianGauge
