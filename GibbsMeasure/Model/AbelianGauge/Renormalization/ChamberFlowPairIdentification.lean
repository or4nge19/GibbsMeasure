/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairContinuation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData

/-!
# The identification `E_j = 𝓔_j|₀` along the two trajectories

prop:rgfl-continuation (QED3.tex 31a47c5 l.13602–13634) states `‖E_j‖_j ≤ ‖𝓔_j‖_j^x` and
`E_j = 𝓔_j|_{𝒞=0}` (l.13605–13612); thm:rgfl-terminal-zero-pair identifies its fixed-point
sequence with the restriction of the full trajectory, "inductively, the identified mass admits the
next full step, whose restriction is the prescribed activity" (l.13700–13705). This file proves it
for every one-connection trajectory produced by the step maps `chamberFlowStep` along a mass
sequence in the mass window, against the pair trajectory `chamberFlowPairActivity` along the same
masses:

* `chamberRealActivitySpace.castSide_restrictZeroFamily`: the identification of equal tori
  commutes with the restriction to `𝒞 = 0`;
* `chamberRealSingleActivitySpace.norm_le_of_eq_restrictZeroFamily`: the restriction does not raise
  the norm (l.8676–8678, l.13626–13627), in the spaces;
* `exists_chargeCeiling_chamberFlowStepSucc_restrictZero_of_rate`,
  `exists_chargeCeiling_chamberFlowStepZero_restrictZero_of_rate`: one step, at the levels `k ≥ 1`
  and at level zero: `Φ_k(m, 𝓔|₀) = Φ_k^x(m, 𝓔)|₀` on the unit ball, every rate;
* `exists_chargeCeiling_restrictZero_chamberFlowPairActivity_of_rate`: `E_j = 𝓔_j|₀` at every
  level `1 ≤ j ≤ k_*` and the whole of eq:rgfl-activity-bound
  `‖E_j‖ ≤ ‖𝓔_j‖^x ≤ (32/15) e_j^ε w_j^E ≤ 4 e_j^{1/4-6ε} ≤ w_j^E` for `j ≤ k_*`.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGFL prop:rgfl-continuation (l.13602–13634), thm:rgfl-terminal-zero-pair
  (l.13647–13733); [RN1, §2.2] the restriction (l.8673–8678); §RGNL the restriction of the step
  (l.12869–12876).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

section Transport

variable {M : ℕ} [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] {ε α κ R₀ : ℝ}

/-- **The identification of equal tori commutes with the restriction to `𝒞 = 0`** (no printed
line: `castSide` is the identity transported along equalities of the torus data): if
`E = 𝓔|₀` (`restrictZeroFamily`, [RN1, §2.2], QED3.tex 31a47c5 l.8675), then
`castSide E = (castSide 𝓔)|₀` at the transported data. -/
theorem chamberRealActivitySpace.castSide_restrictZeroFamily {n N K n' N' K' : ℕ} [NeZero n]
    [NeZero N] [NeZero K] [NeZero n'] [NeZero N'] [NeZero K'] {e e' : ℝ}
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (n' * N') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e' ^ (-1 / 4 : ℝ)) (e' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (hn : n = n') (hN : N = N') (hK : K = K') (he : e = e')
    (E : chamberRealSingleActivitySpace n N M K e ε α κ R₀)
    (𝓔 : chamberRealActivitySpace n N M K e ε α κ R₀)
    (h : E.1.1 = restrictZeroFamily _ _ 𝓔.1.1) :
    (chamberRealSingleActivitySpace.castSide (α := α) (κ := κ) (R₀ := R₀) hn hN hK he E).1.1 =
      restrictZeroFamily _ _
        (chamberRealActivitySpace.castSide (α := α) (κ := κ) (R₀ := R₀) hn hN hK he 𝓔).1.1 := by
  subst hn hN hK he
  exact h

/-- **The restriction to `𝒞 = 0` does not raise the norm, in the spaces** ([RN1, §2.2], QED3.tex
31a47c5 l.8676–8678; "restriction, which does not increase the norm", l.13626–13627): if
`E ∈ K_k` is the restriction `𝓔|₀` of `𝓔 ∈ K_k^x` at the same data, then `‖E‖_k ≤ ‖𝓔‖_k^x`
(`norm_restrictZeroFamily_le`). -/
theorem chamberRealSingleActivitySpace.norm_le_of_eq_restrictZeroFamily {n N K : ℕ} [NeZero n]
    [NeZero N] [NeZero K] {e : ℝ} (he : 0 < e)
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E : chamberRealSingleActivitySpace n N M K e ε α κ R₀)
    (𝓔 : chamberRealActivitySpace n N M K e ε α κ R₀)
    (h : E.1.1 = restrictZeroFamily _ _ 𝓔.1.1) : ‖E‖ ≤ ‖𝓔‖ := by
  have hE : E.1 = ⟨_, (restrictZeroFamily_mem_chamberSingleActivitySpace he 𝓔.2.2).1.1⟩ :=
    Subtype.ext h
  exact (congrArg norm hE).trans_le (norm_restrictZeroFamily_le he 𝓔.2.2)

omit [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] in
/-- **The restriction of a restricted pair family read at `𝒞 = 0`** (QED3.tex 31a47c5 l.8675,
`𝓔|₀(X; 𝒜) = 𝓔(X; 𝒜, 0)`, on the chamber domains): for a positive charge `e`, if
`F(X; 𝒜, 0) = g(X; 𝒜)` for all `X, 𝒜`, then `(F|_{R̃ × 𝔛})|₀ = g|_{R̃}`
(`restrictZeroFamily_restrictFamily` with `(𝒜, 0) ∈ R̃ × 𝔛`,
`zero_mem_differenceDomain_chamber`). -/
theorem restrictZeroFamily_restrictFamily_of_apply_zero {n N M : ℕ} {R₀ e : ℝ} (he : 0 < e)
    {C G : Type*}
    (F : Finset C → (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (G → ℂ))
    (g : Finset C → (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (G → ℂ))
    (hg : ∀ X A, F X (A, 0) = g X A) :
    restrictZeroFamily (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (restrictFamily (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) F) =
      restrictFamily (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) g := by
  refine (restrictZeroFamily_restrictFamily F ?_).trans ?_
  · exact fun A hA ↦ ⟨hA, zero_mem_differenceDomain_chamber he⟩
  · exact congrArg (restrictFamily _) (funext fun X ↦ funext fun A ↦ hg X A)

end Transport

section Ball

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

omit [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] in
/-- **On the ball the one-connection step at a level `k = j + 1 ≥ 1` is the restriction of the pair
member** (REDUCTION on the pair membership `hF`, named first; QED3.tex 31a47c5 l.12869–12876, "The
restriction to zero external connection commutes with all three terms", l.13611–13612). PREMISE
`hF`: `F ∈ K_{k+1}^x` at the step's output torus has the printed pair sum of `(μ, 𝓔)` restricted to
`R̃_{k+1} × 𝔛_{k+1}` as its family. Under the non-degenerate level data `h`, for `E = 𝓔|₀`,
`|μ| ≤ w_k^m` and `‖𝓔‖ ≤ w_k^E`, the one-connection step map `chamberFlowStepSucc` is the member
`F|₀ ∈ K_{k+1}` moved to level `k + 1`: `F|₀` has the printed one-connection output at
`𝓔|₀ = E` as its family (`restrictZeroFamily_restrictFamily_of_apply_zero`,
`pairStepSum_apply_zero_eq_chamberSingleStepActivity`), and `‖E‖ ≤ ‖𝓔‖ ≤ w_k^E`
(`chamberRealSingleActivitySpace.norm_le_of_eq_restrictZeroFamily`), so
`chamberFlowStepSucc_eq_castSide_of_mem` applies. -/
theorem chamberFlowStepSucc_eq_castSide_restrictZero_of_mem
    (j : ℕ) (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κ (j + 1))
    (𝓔 : chamberFlowPairSpace L m T K vK ε α κ (j + 1))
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
    haveI he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) :=
      mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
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
                (extendFamily _ 𝓔.1.1) Y ζ +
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
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (μ : ℂ) 𝓔.1.1 Y ζ) →
      E.1.1 = restrictZeroFamily _ _ 𝓔.1.1 →
      |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
      ‖𝓔‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
      chamberFlowStepSucc ρ L m T K vK ε α κ bE mbar p0 j μ E =
      chamberRealSingleActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        ⟨_, restrictZeroFamily_mem_chamberRealSingleActivitySpace he' F.2⟩ := by
  intro F hF hR hμ h𝓔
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
  let hd : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦
      S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
    fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have hL0' : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) :=
    mul_pos (Real.rpow_pos_of_pos hL0' _) he
  have hEball : ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) :=
    (chamberRealSingleActivitySpace.norm_le_of_eq_restrictZeroFamily he E 𝓔 hR).trans h𝓔
  exact chamberFlowStepSucc_eq_castSide_of_mem ρ L m T K vK ε α κ bE mbar p0 j μ E h
    ⟨_, restrictZeroFamily_mem_chamberRealSingleActivitySpace he' F.2⟩ (by
      change restrictZeroFamily _ _ F.1.1 = _
      refine (congrArg (restrictZeroFamily _ _) hF).trans ?_
      refine restrictZeroFamily_restrictFamily_of_apply_zero he' _ _ ?_
      intro Y A
      exact (pairStepSum_apply_zero_eq_chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1)
        (chamberFlowSide L m T K (j + 1)) (depthMass L mbar K)
        (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
        (depthLogCharge L vK (K - (j + 1)) ^ p0) μ
        (fun A h ↦ mem_gaugeDomain_of_mem_connectionDomain_zero h) 𝓔.1.1 Y A).trans
        (congrArg (fun x ↦ chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1)
          (chamberFlowSide L m T K (j + 1)) (depthMass L mbar K)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (depthLogCharge L vK (K - (j + 1)) ^ p0) μ x Y A) hR.symm)) hμ hEball

/-- The defining equation of `chamberFlowStep` at a level `j + 1` (TunedPair). -/
theorem chamberFlowStep_succ (j : ℕ) (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κ (j + 1)) :
    chamberFlowStep ρ L m T K vK ε α κ bE mbar p0 (j + 1) μ E =
      chamberFlowStepSucc ρ L m T K vK ε α κ bE mbar p0 j μ E := by
  simp only [chamberFlowStep]

/-- The defining equation of `chamberFlowStep` at level zero (TunedPair). -/
theorem chamberFlowStep_zero (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κ 0) :
    chamberFlowStep ρ L m T K vK ε α κ bE mbar p0 0 μ E =
      chamberFlowStepZero ρ L m T K vK ε α κ bE mbar p0 μ := by
  simp only [chamberFlowStep]

/-- The defining equation of `chamberFlowPairStep` at a level `j + 1` (ChamberFlowPairStep). -/
theorem chamberFlowPairStep_succ (j : ℕ) (μ : ℝ)
    (𝓔 : chamberFlowPairSpace L m T K vK ε α κ (j + 1)) :
    chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 (j + 1) μ 𝓔 =
      chamberFlowPairStepSucc ρ L m T K vK ε α κ bE mbar p0 j μ 𝓔 := by
  simp only [chamberFlowPairStep]

/-- The defining equation of `chamberFlowPairStep` at level zero (ChamberFlowPairStep). -/
theorem chamberFlowPairStep_zero (μ : ℝ) (𝓔 : chamberFlowPairSpace L m T K vK ε α κ 0) :
    chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 0 μ 𝓔 =
      chamberFlowPairStepZero ρ L m T K vK ε α κ bE mbar p0 μ := by
  simp only [chamberFlowPairStep]

/-- **The two step maps moved by the same identification of tori** (no printed line; the
`castSide` steps of `chamberFlowStepSucc` and `chamberFlowPairStepSucc`): if at a level
`k = j + 1 ≥ 1` the one-connection step map is `castSide X` and the pair step map is `castSide Y`
for members `X ∈ K_{k+1}`, `Y ∈ K_{k+1}^x` of the step's output torus with `X = Y|₀`, then
`Φ_k(μ, E) = Φ_k^x(μ, 𝓔)|₀` (`chamberRealActivitySpace.castSide_restrictZeroFamily`). -/
theorem chamberFlowStep_restrictZero_of_castSide
    (j : ℕ) (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κ (j + 1))
    (𝓔 : chamberFlowPairSpace L m T K vK ε α κ (j + 1))
    (h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
      m + 2 ≤ T + (K - (j + 1 + 1))) :
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _))
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
    ∀ (X : chamberRealSingleActivitySpace (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)))
      (Y : chamberRealActivitySpace (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ))),
      chamberFlowStepSucc ρ L m T K vK ε α κ bE mbar p0 j μ E =
        chamberRealSingleActivitySpace.castSide (pow_succ' L (j + 1)).symm
          (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
          (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
          (by
            have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
            rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
              Real.sqrt_eq_rpow, mul_comm]) X →
      chamberFlowPairStepSucc ρ L m T K vK ε α κ bE mbar p0 j μ 𝓔 =
        chamberRealActivitySpace.castSide (pow_succ' L (j + 1)).symm
          (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
          (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
          (by
            have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
            rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
              Real.sqrt_eq_rpow, mul_comm]) Y →
      X.1.1 = restrictZeroFamily _ _ Y.1.1 →
      (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0 (j + 1) μ E).1.1 =
        restrictZeroFamily _ _
          (chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 (j + 1) μ 𝓔).1.1 := by
  intro X Y h₁ h₂ hXY
  have hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _))
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
  have k₁ := congrArg (fun x : chamberFlowSpace L m T K vK ε α κ (j + 1 + 1) ↦ x.1.1)
    ((chamberFlowStep_succ ρ L m T K vK ε α κ bE mbar p0 j μ E).trans h₁)
  have k₂ := congrArg (fun x : chamberFlowPairSpace L m T K vK ε α κ (j + 1 + 1) ↦ x.1.1)
    ((chamberFlowPairStep_succ ρ L m T K vK ε α κ bE mbar p0 j μ 𝓔).trans h₂)
  exact k₁.trans ((chamberRealActivitySpace.castSide_restrictZeroFamily _ _ _ _ X Y hXY).trans
    (congrArg (restrictZeroFamily _ _) k₂.symm))

/-- **The two level-zero step maps moved by the same identification of tori** (no printed line):
if `chamberFlowStepZero μ = castSide X` and `chamberFlowPairStepZero μ = castSide Y` for members
`X ∈ K_1`, `Y ∈ K_1^x` of the step's output torus with `X = Y|₀`, then
`Φ_0(μ, 0) = Φ_0^x(μ, 0)|₀` (`chamberRealActivitySpace.castSide_restrictZeroFamily`). -/
theorem chamberFlowStepZero_restrictZero_of_castSide
    (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κ 0) (𝓔 : chamberFlowPairSpace L m T K vK ε α κ 0)
    (h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1))) :
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _))
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
    ∀ (X : chamberRealSingleActivitySpace (L * L ^ 0)
          (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)))
      (Y : chamberRealActivitySpace (L * L ^ 0)
          (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ))),
      chamberFlowStepZero ρ L m T K vK ε α κ bE mbar p0 μ =
        chamberRealSingleActivitySpace.castSide (by ring)
          (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
          (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
          (by
            have hs : K = K - (0 + 1) + 1 := by omega
            rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
              ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
              Real.sqrt_eq_rpow, mul_comm]) X →
      chamberFlowPairStepZero ρ L m T K vK ε α κ bE mbar p0 μ =
        chamberRealActivitySpace.castSide (by ring)
          (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
          (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
          (by
            have hs : K = K - (0 + 1) + 1 := by omega
            rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
              ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
              Real.sqrt_eq_rpow, mul_comm]) Y →
      X.1.1 = restrictZeroFamily _ _ Y.1.1 →
      (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0 0 μ E).1.1 =
        restrictZeroFamily _ _ (chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 0 μ 𝓔).1.1 := by
  intro X Y h₁ h₂ hXY
  have hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
      (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _))
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
  have k₁ := congrArg (fun x : chamberFlowSpace L m T K vK ε α κ (0 + 1) ↦ x.1.1)
    ((chamberFlowStep_zero ρ L m T K vK ε α κ bE mbar p0 μ E).trans h₁)
  have k₂ := congrArg (fun x : chamberFlowPairSpace L m T K vK ε α κ (0 + 1) ↦ x.1.1)
    ((chamberFlowPairStep_zero ρ L m T K vK ε α κ bE mbar p0 μ 𝓔).trans h₂)
  exact k₁.trans ((chamberRealActivitySpace.castSide_restrictZeroFamily _ _ _ _ X Y hXY).trans
    (congrArg (restrictZeroFamily _ _) k₂.symm))

/-- **One step of the identification at a level `k = j + 1 ≥ 1`, given the pair member** (REDUCTION
on the membership `hF`, named first; QED3.tex 31a47c5 l.13611–13612, l.13700–13705, the restriction
of the step l.12869–12876). PREMISE `hF`: `F ∈ K_{k+1}^x` at the step's output torus has the printed
pair sum of `(μ, 𝓔)` restricted to `R̃_{k+1} × 𝔛_{k+1}` as its family — the "Moreover" in pair form,
a theorem below the charge ceiling
(`exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate`). Under the
non-degenerate level data `h`, for `E = 𝓔|₀`, `|μ| ≤ w_k^m` and `‖𝓔‖ ≤ w_k^E`:
`Φ_k(μ, E) = Φ_k^x(μ, 𝓔)|₀`. Proof: `F|₀ ∈ K_{k+1}` has the printed one-connection output at
`𝓔|₀ = E` as its family (`restrictZeroFamily_restrictFamily_of_apply_zero`,
`pairStepSum_apply_zero_eq_chamberSingleStepActivity`); the two ball identities
(`chamberFlowStepSucc_eq_castSide_of_mem`, with `‖E‖ ≤ ‖𝓔‖`;
`chamberFlowPairStepSucc_eq_castSide_of_mem`) and
`chamberRealActivitySpace.castSide_restrictZeroFamily`. -/
theorem chamberFlowStepSucc_restrictZero_of_mem
    (j : ℕ) (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κ (j + 1))
    (𝓔 : chamberFlowPairSpace L m T K vK ε α κ (j + 1))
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
                (extendFamily _ 𝓔.1.1) Y ζ +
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
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (μ : ℂ) 𝓔.1.1 Y ζ) →
      E.1.1 = restrictZeroFamily _ _ 𝓔.1.1 →
      |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
      ‖𝓔‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
      (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0 (j + 1) μ E).1.1 =
        restrictZeroFamily _ _
          (chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 (j + 1) μ 𝓔).1.1 := by
  intro F hF hR hμ h𝓔
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hμ4 : |μ| ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) :=
    hμ.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  have h𝓔4 : ‖𝓔‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) :=
    h𝓔.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  exact chamberFlowStep_restrictZero_of_castSide ρ L m T K vK ε α κ bE mbar p0 j μ E 𝓔 h _ F
    (chamberFlowStepSucc_eq_castSide_restrictZero_of_mem ρ L m T K vK ε α κ bE mbar p0
      j μ E 𝓔 h F hF hR hμ h𝓔)
    (chamberFlowPairStepSucc_eq_castSide_of_mem ρ L m T K vK ε α κ bE mbar p0 j μ 𝓔
      h F hF hμ4 h𝓔4) rfl

omit [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] in
/-- **On `|m| ≤ w_0^m` the one-connection step at level zero is the restriction of the pair member**
(REDUCTION on the pair membership `hF`, named first; QED3.tex 31a47c5 l.12730–12733 and
"Restriction to `𝒞 = 0` gives the one-connection correction formed from `(m, 𝓔|_0)`",
l.12542–12543). PREMISE `hF`: `F ∈ K_1^x` at the step's output torus has
`𝓛δE_0^det + E_0^*(μ, ·)` restricted to the level-`1` connection domain as its family. Under the
non-degenerate level data `h` and `|μ| ≤ w_0^m`, `chamberFlowStepZero` is `F|₀ ∈ K_1` moved to
level `1`: `F|₀` has the level-zero one-connection family (`levelZeroSingleScaledCorrection` is
`levelZeroScaledCorrection` at `(𝒜, 0)` by definition), so
`chamberFlowStepZero_eq_castSide_of_mem` applies. -/
theorem chamberFlowStepZero_eq_castSide_restrictZero_of_mem
    (μ : ℝ) (h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1))) :
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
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
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
    haveI he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
      mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
        ∀ F : chamberRealActivitySpace (L * L ^ 0)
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
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ) →
      |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
      chamberFlowStepZero ρ L m T K vK ε α κ bE mbar p0 μ =
      chamberRealSingleActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        ⟨_, restrictZeroFamily_mem_chamberRealSingleActivitySpace he' F.2⟩ := by
  intro F hF hμ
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
  have hL0' : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
    mul_pos (Real.rpow_pos_of_pos hL0' _) he
  exact chamberFlowStepZero_eq_castSide_of_mem ρ L m T K vK ε α κ bE mbar p0 μ h
    ⟨_, restrictZeroFamily_mem_chamberRealSingleActivitySpace he' F.2⟩ (by
      change restrictZeroFamily _ _ F.1.1 = _
      refine (congrArg (restrictZeroFamily _ _) hF).trans ?_
      refine restrictZeroFamily_restrictFamily_of_apply_zero he' _ _ ?_
      intro Y A
      rfl) hμ

/-- **One step of the identification at level zero, given the pair member** (REDUCTION on the
membership `hF`, named first; QED3.tex 31a47c5 l.13611–13612 at `j = 1`, the level-zero outgoing
activity l.12730–12733 and its restriction l.12542–12543). PREMISE `hF`: `F ∈ K_1^x` at the step's
output torus has `𝓛δE_0^det + E_0^*(μ, ·)` restricted to the level-`1` connection domain as its
family — a theorem below the charge ceiling
(`exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace`). Under the
non-degenerate level data `h` and `|μ| ≤ w_0^m`: `Φ_0(μ, 0) = Φ_0^x(μ, 0)|₀`. Proof: `F|₀ ∈ K_1`
has the level-zero one-connection family (`levelZeroSingleScaledCorrection` is
`levelZeroScaledCorrection` at `(𝒜, 0)` by definition), the two ball identities and
`chamberRealActivitySpace.castSide_restrictZeroFamily`. -/
theorem chamberFlowStepZero_restrictZero_of_mem
    (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κ 0) (𝓔 : chamberFlowPairSpace L m T K vK ε α κ 0)
    (h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1))) :
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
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
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
        ∀ F : chamberRealActivitySpace (L * L ^ 0)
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
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ) →
      |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
      (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0 0 μ E).1.1 =
        restrictZeroFamily _ _ (chamberFlowPairStep ρ L m T K vK ε α κ bE mbar p0 0 μ 𝓔).1.1 := by
  intro F hF hμ
  have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
  have hμ4 : |μ| ≤ 4 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) :=
    hμ.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  exact chamberFlowStepZero_restrictZero_of_castSide ρ L m T K vK ε α κ bE mbar p0 μ E 𝓔 h _ F
    (chamberFlowStepZero_eq_castSide_restrictZero_of_mem ρ L m T K vK ε α κ bE mbar p0
      μ h F hF hμ)
    (chamberFlowPairStepZero_eq_castSide_of_mem ρ L m T K vK ε α κ bE mbar p0 μ h F hF hμ4) rfl

end Ball

section EveryRate

/-- WEAKER than the print, said first: the existential frame (for each rate `κ_d` and each `ε`, an
existential threshold on the exponent `m` of the cube side `L^m`, and for each `p₀` one existential
charge ceiling `ē`, asked of `e_k`); the level data are non-degenerate by hypothesis (below the
stop they are, `chamberFlowLevelData_of_lt_stopLevel`); the volume condition and `m̄ > 0` are
hypotheses; the steps use lane C9-B's determinant theorem inside the proof, on the carrier's
cornered convention of `chamberDeterminantTerm`. The rate is NOT a weakening.

ORDER OF THE BINDERS: the rate `κ_d` first (exactly `7 κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6 κ₀ - 4) - 1`),
then `ε`, then the threshold on `m` (eventually), then `p₀`, then the ceiling `ē`, then the data
`T, K, v_K, m̄`, the level `j` and its level data, then the incoming point.

**One step of the identification at a level `k = j + 1 ≥ 1`, at EVERY decay rate** (QED3.tex
31a47c5 l.13611–13612 `E_j = 𝓔_j|_{𝒞=0}`, l.13700–13705 "the identified mass admits the next full
step, whose restriction is the prescribed activity"; the restriction of the step, l.12869–12876):
for every rate `κ_d` of the window, every `0 < ε ≤ 1/200` with `1 - ε < α`, every large `m` and
every `p₀` there is a charge ceiling `ē > 0` such that, at every level `k = j + 1` with
non-degenerate level data, `e_k ≤ ē`, the volume condition and `m̄ > 0`, for every real
`|ν| ≤ w_k^m`, every `𝓔 ∈ K_k^x` with `‖𝓔‖ ≤ w_k^E` and every `E ∈ K_k` with `E = 𝓔|₀`, the
one-connection step is the restriction of the pair step: `Φ_k(ν, E) = Φ_k^x(ν, 𝓔)|₀`. Proof: the
"Moreover" in pair form gives the member `F` of the printed pair sum; its restriction `F|₀` is a
member of `K_{k+1}` (`restrictZeroFamily_mem_chamberRealSingleActivitySpace`) whose family is the
printed one-connection output at `𝓔|₀ = E` (`restrictZeroFamily_restrictFamily`,
`pairStepSum_apply_zero_eq_chamberSingleStepActivity`); both ball identities
(`chamberFlowStepSucc_eq_castSide_of_mem` at `F|₀`, with `‖E‖ ≤ ‖𝓔‖ ≤ w_k^E`;
`chamberFlowPairStepSucc_eq_castSide_of_mem` at `F`) and
`chamberRealActivitySpace.castSide_restrictZeroFamily`.

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_chamberFlowStepSucc_restrictZero_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (T K : ℕ) (vK mbar : ℝ) (j : ℕ), 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧
        j + 1 + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1 + 1)) → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK (K - (j + 1))))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) →
      ∀ (ν : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (j + 1))
        (𝓔 : chamberFlowPairSpace L m T K vK ε α κd (j + 1)),
      E.1.1 = restrictZeroFamily _ _ 𝓔.1.1 →
      |ν| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
      ‖𝓔‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
      (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 (j + 1) ν E).1.1 =
        restrictZeroFamily _ _
          (chamberFlowPairStep ρ L m T K vK ε α κd bE mbar p0 (j + 1) ν 𝓔).1.1 := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL0' : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL1
  intro κd hκd1 hκd2 ε hε hεbar hα
  obtain ⟨γd, -, a', -, -, H⟩ :=
    exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate hρ hρ1 L hL hL8
      hL2400 hα0 hα1 (αh := 1 / 2) (by norm_num) (by norm_num) bE hbE κd hκd1 hκd2 ε hε hεbar hα
  refine (Filter.eventually_map.1 H).mono fun m hm p0 ↦ ?_
  obtain ⟨ē₁, hē₁, H₁⟩ := @hm ⟨pow_ne_zero m (NeZero.ne L)⟩
  obtain ⟨ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_fixedChargeCondition (32 * a' * Real.exp (27 * (κd + 2))) hε L (L ^ m)
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_chargeCeiling_rpow_le_exp_neg_rpow p0 hε
  refine ⟨min (min ē₁ ē₂) ē₃, lt_min (lt_min hē₁ hē₂) hē₃,
    fun T K vK mbar j h hmbar hq hvol ν E 𝓔 hR hν h𝓔 ↦ ?_⟩
  have hq₁ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₁ :=
    hq.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq₂ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₂ :=
    hq.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq₃ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₃ := hq.trans (min_le_right _ _)
  have h13 : 13 * L ≤ chamberFlowSide L m T K (j + 1) :=
    thirteen_mul_le_chamberFlowSide hL13 h.2.2.1 h.2.2.2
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
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have hν4 : |ν| ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) :=
    hν.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  have h𝓔4 : ‖𝓔‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) :=
    h𝓔.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  have hEB := chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le he 𝓔
    ((chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd j 𝓔).symm.trans_le h𝓔4)
  obtain ⟨F, hFmem, hFeq, -⟩ := H₁ (Real.exp (-depthLogCharge L vK (K - (j + 1)))) he hq₁
    (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl (H₂ _ he hq₂) (k := j + 1)
    (K' := chamberFlowSide L m T K (j + 1)) (depthMass L mbar K)
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    (depthLogCharge L vK (K - (j + 1)) ^ p0) (by omega) hL.pow h13 hvol
    (depthMass_pos hL1 hmbar K).le (depthMass_le_one_div_pow_of_succ_le hL1 hmbar (by omega))
    (H₃ _ hq₃) (fun _ ↦ exp_I_mul_ofReal_mul_ofReal_pi_div he.ne') ν 𝓔.1.1 𝓔.2.2
    (mem_realActivitySpace.1 𝓔.2.1) hEB hν4
  exact chamberFlowStepSucc_restrictZero_of_mem ρ L m T K vK ε α κd bE mbar p0 j ν E 𝓔 h
    ⟨F, hFmem⟩ hFeq hR hν h𝓔

/-- WEAKER than the print, said first: the existential frame (as
`exists_chargeCeiling_chamberFlowStepSucc_restrictZero_of_rate`); the level data are
non-degenerate by hypothesis; the volume condition at level zero and `m̄ > 0` are hypotheses; the
level-zero steps use lane C9-B's determinant fold at `k = 0` inside the proof, on the carrier's
cornered convention. The rate is NOT a weakening.

ORDER OF THE BINDERS: the rate `κ_d` first, then `ε`, then the threshold on `m` (eventually), then
`p₀`, then the ceiling `ē`, then the data `T, K, v_K, m̄` and the level data, then the incoming
point.

**One step of the identification at level zero, at EVERY decay rate** (QED3.tex 31a47c5
l.13611–13612 at `j = 1`; the level-zero outgoing activity `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)`,
l.12730–12733, and its restriction "Restriction to `𝒞 = 0` gives the one-connection correction
formed from `(m, 𝓔|_0)`", l.12542–12543): for every rate `κ_d` of the window, every
`0 < ε ≤ 1/200`, every large `m` and every `p₀` there is a charge ceiling `ē > 0` such that, at
non-degenerate level data with `e_0 ≤ ē`, the volume condition at level zero and `m̄ > 0`, for every
real `|ν| ≤ w_0^m`, `Φ_0(ν, 0) = Φ_0^x(ν, 0)|₀` (the level-zero spaces are the zero spaces). Proof:
the level-zero pair step gives the member `F` of `𝓛δE_0^det + E_0^*(ν, ·)`; `F|₀` is a member of
`K_1` whose family is the level-zero one-connection family (`levelZeroSingleScaledCorrection` is
`levelZeroScaledCorrection` at `(𝒜, 0)` by definition); both ball identities and
`chamberRealActivitySpace.castSide_restrictZeroFamily`.

HYPOTHESIS ON `L`, named: `4 ^ 8 ≤ L`, beside the print's odd `L ≥ 13` (l.13358) with
`c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): that the print's conditions
imply it is not shown. -/
theorem exists_chargeCeiling_chamberFlowStepZero_restrictZero_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (T K : ℕ) (vK mbar : ℝ), 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (0 + 1)) → 0 < mbar →
      Real.exp (-depthLogCharge L vK K) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) →
      ∀ (ν : ℝ) (E : chamberFlowSpace L m T K vK ε α κd 0)
        (𝓔 : chamberFlowPairSpace L m T K vK ε α κd 0),
      |ν| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
      (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 0 ν E).1.1 =
        restrictZeroFamily _ _ (chamberFlowPairStep ρ L m T K vK ε α κd bE mbar p0 0 ν 𝓔).1.1 := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL0' : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL1
  intro κd hκd1 hκd2 ε hε hεbar
  obtain ⟨γd, -, a', -, -, H⟩ :=
    exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace ρ hρ hρ1 hκd1 L hL hL5
      hκd2 hα0 hα1 hbE hε hεbar (αh := 1 / 2) (by norm_num) (by norm_num)
  refine (Filter.eventually_map.1 H).mono fun m hm p0 ↦ ?_
  obtain ⟨ē₁, hē₁, H₁⟩ := @hm ⟨pow_ne_zero m (NeZero.ne L)⟩ p0
  obtain ⟨ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_fixedChargeCondition (32 * a' * Real.exp (27 * (κd + 2))) hε L (L ^ m)
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun T K vK mbar h hmbar hq hvol ν E 𝓔 hν ↦ ?_⟩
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
  have hq₁ : Real.exp (-depthLogCharge L vK K) ≤ ē₁ := hq.trans (min_le_left _ _)
  have hq₂ : Real.exp (-depthLogCharge L vK K) ≤ ē₂ := hq.trans (min_le_right _ _)
  have h13 : 13 ≤ chamberFlowSide L m T K 0 := by
    unfold chamberFlowSide
    exact le_trans hL13 ((le_self_pow (by omega : 1 ≤ L) (by norm_num : (2 : ℕ) ≠ 0)).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hm1 : depthMass L mbar K ≤ 1 :=
    (depthMass_le_one_div_pow_of_succ_le hL1 hmbar (j := 0) h.2.2.1).trans
      (div_le_one_of_le₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (NeZero.pos L))) (by positivity))
  have hpl : Fact (0 < (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ p0) :=
    ⟨by rw [Real.log_exp, neg_neg]; exact Real.rpow_pos_of_pos h.2.1 _⟩
  have hν4 : |ν| ≤ 4 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) :=
    hν.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  have hν8 : ‖(ν : ℂ)‖ ≤ 8 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hν.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  obtain ⟨F, hFmem, hFeq, -⟩ := H₁ (Real.exp (-depthLogCharge L vK K)) he hq₁
    (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl (H₂ _ he hq₂)
    (chamberFlowSide L m T K 0) (depthMass L mbar K) (depthMass_pos hL1 hmbar K).le hm1 h13
    hL.pow hvol α hα0 (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    (fun _ ↦ exp_I_mul_ofReal_mul_ofReal_pi_div he.ne') (ν : ℂ) hν8 (Complex.conj_ofReal ν)
    (fun _ ↦ mem_connectedPolymers) (fun _ ↦ mem_connectedPolymers)
    (fun _ ↦ mem_connectedPolymers) (fun _ ↦ mem_connectedPolymers)
    (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
    (fun _ ↦ rfl)
    (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
        L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
      (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
  simp only [Real.log_exp, neg_neg] at hFeq
  exact chamberFlowStepZero_restrictZero_of_mem ρ L m T K vK ε α κd bE mbar p0 ν E 𝓔 h
    ⟨F, hFmem⟩ hFeq hν

/-- Label RV133-z. E_j = 𝓔_j|_{𝒞=0} AND THE FOUR INEQUALITIES OF eq:rgfl-activity-bound, FOR A GIVEN
ONE-CONNECTION TRAJECTORY. QED3.tex 31a47c5 l.13606–13612 (and l.13700–13705): for every μ in the
mass window and every family E with E_{j+1} = chamberFlowStep j (μ_j, E_j) below the stop — a
HYPOTHESIS: the forward recursion with the one-connection maps of label RV115-b — E_j =
restrictZeroFamily(𝓔_j) for 1 ≤ j ≤ k_*, and ‖E_j‖ ≤ ‖𝓔_j‖^x ≤ (32/15)e_j^ε w_j^E ≤ 4e_j^{1/4−6ε} ≤
w_j^E for j ≤ k_*. NOT STATED: that the tuned fixed point satisfies the forward recursion
(tunedFlow_spec, under its own premises); 𝔓_j(X,0) = 0 and the mass and vacuum spaces
(l.13613–13614). Frame, hypotheses and binder order as label RV133-w, with E after μ.

WEAKER than the print, said first: the existential frame (for each rate `κ_d` and each `ε`, an
existential threshold on the exponent `m` of the cube side `L^m`, and for each `p₀` one existential
charge ceiling `ē`, asked of the charge `e_{k_*}` at the stop: that the print's
`e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies `e_{k_*} ≤ ē` is not shown); the hypotheses of
prop:rgfl-scales at `v_K` and the parameter choice `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) are
hypotheses; the steps use lane C9-B's determinant theorems inside the proofs, on the carrier's
cornered convention of `chamberDeterminantTerm`. GENERALISATION: `E` is ANY one-connection
trajectory produced by the step maps `chamberFlowStep` along ANY mass sequence `μ` in the mass
window (the forward recursion is a hypothesis; the print's trajectory, and the fixed point of
thm:rgfl-terminal-zero-pair at its masses, are such sequences), and `𝓔` is the pair trajectory
along the same `μ`. NOT SHOWN here: that the tuned fixed point satisfies the forward recursion
(that is `tunedFlow_spec`, under its own window premises).

ORDER OF THE BINDERS: the rate `κ_d` first (exactly the window), then `ε`, then the threshold on
`m` (eventually), then `p₀`, then the ceiling `ē`, then the data `r, T, K, v_K, m̄` with their
hypotheses, then the mass sequence `μ` and the one-connection trajectory `E` (the trajectory after
the ceiling).

**prop:rgfl-continuation: `E_j = 𝓔_j|_{𝒞=0}` and eq:rgfl-activity-bound, at EVERY decay
rate** (QED3.tex 31a47c5 l.13602–13612, proof l.13617–13627; the identification of
thm:rgfl-terminal-zero-pair, l.13700–13705): for every rate `κ_d` of the window, every
`0 < ε ≤ 1/200` with `1 - ε < α`, every large `m` and every `p₀` there is a charge ceiling `ē > 0`
such that, for all `r, T, K, v_K, m̄` with the hypotheses of prop:rgfl-scales, `m̄ > 0` and
`e_{k_*} ≤ ē`, every mass sequence `μ` with `|μ_i| ≤ w_i^m` for `i < k_*` and every one-connection
trajectory `E` with `E_{j+1} = Φ_j(μ_j, E_j)` for `j < k_*`: `E_j = 𝓔_j|₀` at every level
`1 ≤ j ≤ k_*`, and `‖E_j‖ ≤ ‖𝓔_j‖^x ≤ (32/15) e_j^ε w_j^E ≤ 4 e_j^{1/4-6ε} ≤ w_j^E` for every
`j ≤ k_*`. Proof: induction on the level with the one-step identifications at level zero and at
`k ≥ 1`, the trajectory in the unit ball by
`exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate`, the level data below the stop
(`chamberFlowLevelData_of_lt_stopLevel`), and
`chamberRealSingleActivitySpace.norm_le_of_eq_restrictZeroFamily`.

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_restrictZero_chamberFlowPairActivity_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ E : ∀ j, chamberFlowSpace L m T K vK ε α κd j,
      (∀ j < stopLevel L m r T K vK,
        E (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (μ j) (E j)) →
      (∀ j, j + 1 ≤ stopLevel L m r T K vK →
        (E (j + 1)).1.1 = restrictZeroFamily _ _
          (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1) ∧
      ∀ j ≤ stopLevel L m r T K vK,
        ‖E j‖ ≤ ‖chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ j‖ ∧
        ‖chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ j‖ ≤
            32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
              Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ∧
          32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
              Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ≤
            4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
          4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ≤
            Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate hρ hρ1 L hL hL8
      hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_chamberFlowStepSucc_restrictZero_of_rate hρ hρ1 L hL hL8 hL2400 hα0 hα1
      bE hbE κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_chamberFlowStepZero_restrictZero_of_rate hρ hρ1 L hL hL8 hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hεbar] with m H2 H1 H0
  intro p0
  obtain ⟨ē₂, hē₂, H₂⟩ := H2 p0
  obtain ⟨ē₁, hē₁, H₁⟩ := H1 p0
  obtain ⟨ē₀, hē₀, H₀⟩ := H0 p0
  refine ⟨min (min ē₂ ē₁) ē₀, lt_min (lt_min hē₂ hē₁) hē₀,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ E hE ↦ ?_⟩
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  have hle : ∀ i ≤ stopLevel L m r T K vK, Real.exp (-depthLogCharge L vK (K - i)) ≤
      min (min ē₂ ē₁) ē₀ := fun i hi ↦
    (exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi).trans hstop
  have hB := H₂ r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans ((min_le_left _ _).trans (min_le_left _ _))) μ hμ
  have hvol0 : ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
      ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) := by
    have hv := sq_depthLogCharge_le_unitSide hL13 hvK hr hscale h31 hT (s := K) hK.le
    rw [Real.log_exp, neg_neg]
    have hM : (0 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((L ^ m : ℕ) : ℝ) * depthLogCharge L vK K ^ 2
        ≤ ((L ^ m : ℕ) : ℝ) * ((L : ℝ) * (L : ℝ) ^ (T + K - m - 1)) :=
          mul_le_mul_of_nonneg_left hv hM
      _ = ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) := by
          unfold chamberFlowSide
          rw [Nat.sub_zero]
          push_cast
          ring
  have hrel : ∀ j, j + 1 ≤ stopLevel L m r T K vK → (E (j + 1)).1.1 = restrictZeroFamily _ _
      (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [hE 0 hj, chamberFlowPairActivity_succ]
      exact H₀ T K vK mbar
        (chamberFlowLevelData_of_lt_stopLevel hL13 hL hvK0 hscale h31 hT hK hj) hmbar
        ((hle 0 (Nat.zero_le _)).trans (min_le_right _ _)) hvol0 (μ 0) (E 0)
        (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ 0) (hμ 0 hj)
    | succ j ih =>
      intro hj
      have hBj := hB (j + 1) (by omega)
      rw [hE (j + 1) hj, chamberFlowPairActivity_succ]
      exact H₁ T K vK mbar j
        (chamberFlowLevelData_of_lt_stopLevel hL13 hL hvK0 hscale h31 hT hK hj) hmbar
        ((hle (j + 1) (by omega)).trans ((min_le_left _ _).trans (min_le_right _ _)))
        (natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel hL13 hvK hr hscale h31 hT hK hj)
        (μ (j + 1)) (E (j + 1)) (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1))
        (ih (by omega)) (hμ (j + 1) hj) (hBj.1.trans (hBj.2.1.trans hBj.2.2))
  refine ⟨hrel, fun j hj ↦ ⟨?_, hB j hj⟩⟩
  rcases j with _ | j
  · have h0 : E 0 = 0 := Subsingleton.elim (α := Unit) _ _
    rw [h0, norm_zero]
    exact norm_nonneg _
  · have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε j
    exact chamberRealSingleActivitySpace.norm_le_of_eq_restrictZeroFamily he (E (j + 1))
      (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)) (hrel j hj)

end EveryRate

end AbelianGauge
