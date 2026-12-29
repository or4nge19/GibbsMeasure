/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMember
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairOfFamily

/-!
# The trajectory is defined to every level below the stop

QED3.tex 31a47c5 prop:rgfl-continuation, l.13603–13605: "If the recursively produced masses
satisfy `|m_i| ≤ w_i^m` for `i < j ≤ k_*(R)`, then the trajectory is defined to `j`", at each level
`j ≤ k_*`, alongside the statement at the stop
(`exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate`, where the mass bound is asked
at every `i < k_*`).

* `chamberFlowPairActivity_congr`: the activities to the level `j` depend on the masses below `j`
  only.
* `exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate_of_le`: the sentence at every
  level `n ≤ k_*`, with the mass bound asked below `n` only.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- **The activities to the level `j` depend on the masses below `j` only** (QED3.tex 31a47c5
eq:rgfl-slot-recursion l.13536–13540: `𝓔_{j+1} = Φ_j^x(μ_j, 𝓔_j)`, `𝓔_0 = 0`, l.13524): two mass
sequences that agree at every `i < j` give the same `𝓔_j`. The case at the torus's own sequence
(`chamberFlowPairActivityOf_weakenedBasisFluctuation`) of
`chamberFlowPairActivityOf_congr_of_forall_lt`. -/
theorem chamberFlowPairActivity_congr (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (mbar p0 : ℝ) [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {μ μ' : ℕ → ℝ} :
    ∀ j : ℕ, (∀ i, i < j → μ i = μ' i) →
      chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ j =
        chamberFlowPairActivity ρ L m T K vK ε α κ bE mbar p0 μ' j := fun j h ↦
  (chamberFlowPairActivityOf_weakenedBasisFluctuation ρ L m T K vK ε α κ mbar p0 bE μ j).symm.trans
    ((chamberFlowPairActivityOf_congr_of_forall_lt ρ L m T K vK ε α κ mbar p0 _ j h).trans
      (chamberFlowPairActivityOf_weakenedBasisFluctuation ρ L m T K vK ε α κ mbar p0 bE μ' j))

open Classical in
/-- WEAKER than the print, said first: the existential frame of
`exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate` (for each rate `κ_d` and each
`ε`, a threshold on the exponent `m` of `L^m` and, for each `p₀`, one charge ceiling `ē` asked of
`e_{k_*}`: that the print's `e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies `e_{k_*} ≤ ē` is not
shown); the hypotheses of prop:rgfl-scales at `v_K`, `m̄ > 0` and `c_fl L^{-3/8+6/200} ≤ 1/16`
(l.13377); the hypotheses on `L`, `4^8 ≤ L` and `2400 ≤ L^{1/8 - 3/400}`, beside the print's odd
`L ≥ 13` (l.13358) and l.13377–13378: they follow from the third
(`four_pow_le_and_le_rpow_of_flowParameter`); `1 - ε < α` at the levels `≥ 1`, beside
`1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not decided
against the print. The mass sequence is GIVEN: the produced masses `m_{j+1} = L(m_j + m(E_j))`
(l.13528) are not defined here.

**prop:rgfl-continuation, "the trajectory is defined to `j`", at each level `j ≤ k_*`** (QED3.tex
31a47c5 l.13603–13605: "If the recursively produced masses satisfy `|m_i| ≤ w_i^m` for
`i < j ≤ k_*(R)`, then the trajectory is defined to `j`"): in the frame of
`exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate`, for every `n ≤ k_*` and every
mass sequence `μ` with `|μ_i| ≤ w_i^m` for `i < n` ONLY: (i) every level `i < n` has `(μ_i, 𝓔_i)`
in the unit ball and non-degenerate level data; (ii) if `n > 0`, `𝓔_1` is the printed level-zero
member moved to the level `1`; (iii) for `j + 1 < n`, `𝓔_{j+2}` is the printed member of the step
at `(μ_{j+1}, 𝓔_{j+1})` moved to the level `j + 2`. At `n = k_*` this is the statement at the stop.
Proof: the sequence `μ'` equal to `μ` below `n` and to `0` from `n` on lies in the window at every
level `< k_*`; the statement at the stop at `μ'`; the activities to the level `n` depend on the
masses below `n` only (`chamberFlowPairActivity_congr`).
ORDER OF THE BINDERS: as the statement at the stop, with the level `n` before the mass sequence. -/
theorem exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate_of_le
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
      ∀ n, n ≤ stopLevel L m r T K vK → ∀ μ : ℕ → ℝ, (∀ i < n,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      (∀ i < n,
        ‖chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ i‖ ≤
            Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) ∧
          1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧ m + 2 ≤ T + (K - (i + 1))) ∧
      (0 < n →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)),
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
        ∃ F : chamberRealActivitySpace (L * L ^ 0)
          (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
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
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ) ∧
      chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (0 + 1) =
      chamberRealActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F) ∧
      ∀ j, j + 1 < n →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (j + 1 + 1)),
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
        ∃ F : chamberRealActivitySpace (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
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
                (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
                  (j + 1)).1.1) Y ζ +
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
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (μ (j + 1) : ℂ)
                  (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 Y ζ) ∧
      chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1 + 1) =
      chamberRealActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  refine (((exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate hρ hρ1 L hL hL8
      hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and
    (exists_chargeCeiling_chamberFlowPairStepSucc_eq_castSide_of_rate hρ hρ1 L hL hL8 hL2400 hα0
      hα1 bE hbE κd hκd1 hκd2 ε hε hεbar hα)).and
    (exists_chargeCeiling_chamberFlowPairStepZero_eq_castSide_of_rate hρ hρ1 L hL hL8 hα0 hα1 bE
      hbE κd hκd1 hκd2 ε hε hεbar)).mono fun m hm p0 ↦ ?_
  refine (hm.1.1 p0).elim fun ē₂ h₂ ↦ (hm.1.2 p0).elim fun ē₁ h₁ ↦ (hm.2 p0).elim fun ē₀ h₀ ↦ ?_
  have H₂ := h₂.2
  have H₁ := h₁.2
  have H₀ := h₀.2
  refine ⟨min (min ē₂ ē₁) ē₀, lt_min (lt_min h₂.1 h₁.1) h₀.1,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop n hn μ hμ ↦ ?_⟩
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  have hle : ∀ i ≤ stopLevel L m r T K vK, Real.exp (-depthLogCharge L vK (K - i)) ≤
      min (min ē₂ ē₁) ē₀ := fun i hi ↦
    (exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi).trans hstop
  refine (show ∃ μ' : ℕ → ℝ, ∀ i, μ' i = if i < n then μ i else 0 from
    ⟨_, fun _ ↦ rfl⟩).elim fun μ' hμ' ↦ ?_
  have hagree : ∀ i, i < n → μ' i = μ i := fun i hi ↦ by
    rw [hμ' i]
    simp only [hi, ↓reduceIte]
  have hwin : ∀ i < stopLevel L m r T K vK,
      |μ' i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := by
    intro i _
    rw [hμ' i]
    split_ifs with h
    · exact hμ i h
    · rw [abs_zero]
      positivity
  have hact : ∀ i, i ≤ n → chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ' i =
      chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ i := fun i hi ↦
    chamberFlowPairActivity_congr ρ L m T K vK ε α κd bE mbar p0 i
      fun l hl ↦ hagree l (by omega)
  have hB := H₂ r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans ((min_le_left _ _).trans (min_le_left _ _))) μ' hwin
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
  refine ⟨fun i hi ↦ ?_, fun hk h ↦ ?_, fun j hj h ↦ ?_⟩
  · have hBi := hB i (by omega)
    rw [hact i hi.le] at hBi
    exact ⟨hBi.1.trans (hBi.2.1.trans hBi.2.2),
      chamberFlowLevelData_of_lt_stopLevel hL13 hL hvK0 hscale h31 hT hK (by omega)⟩
  · refine (H₀ T K vK mbar hmbar
      ((hle 0 (Nat.zero_le _)).trans (min_le_right _ _)) hvol0 (μ 0) (hμ 0 hk) h).elim
      fun F hF ↦ ?_
    exact ⟨F, hF.1, (chamberFlowPairActivity_succ ρ L m T K vK ε α κd bE mbar p0 μ 0).trans
      ((chamberFlowPairStep_zero ρ L m T K vK ε α κd bE mbar p0 (μ 0) _).trans hF.2)⟩
  · have hj' : j + 1 < stopLevel L m r T K vK := by omega
    have hBj := hB (j + 1) hj'.le
    rw [hact (j + 1) (by omega)] at hBj
    refine (H₁ T K vK mbar j hmbar
      ((hle (j + 1) hj'.le).trans ((min_le_left _ _).trans (min_le_right _ _)))
      (natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel hL13 hvK hr hscale h31 hT hK hj')
      (μ (j + 1)) (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1))
      (hμ (j + 1) hj) (hBj.1.trans (hBj.2.1.trans hBj.2.2)) h).elim fun F hF ↦ ?_
    exact ⟨F, hF.1, (chamberFlowPairActivity_succ ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).trans
      ((chamberFlowPairStep_succ ρ L m T K vK ε α κd bE mbar p0 j (μ (j + 1)) _).trans hF.2)⟩

end AbelianGauge
