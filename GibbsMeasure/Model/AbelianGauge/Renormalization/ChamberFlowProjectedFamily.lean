/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroStepActivityOf
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairOfFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMember
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowSideDivisibility

/-!
# The flow's projected sequence of photon fluctuation families

The reference trajectory of QED3.tex 31a47c5 is run on the smaller torus with the projection of
the top system (l.13494–13500; the projection l.12953–12972). On the photon side, at level `j`,
that is the projection `projectedFluctuationFamily` to the side `T` of the own weakened photon
family of the torus with the side `T + 1` (the top torus's own family when `T` is the reference
side): `chamberFlowProjectedFamily`, the sequence the objects
`chamberFlowPairStepOf`, `chamberFlowPairProducedOf` take. NARROWER THAN THE PRINT: the photon
family only; the fermion families are the torus's own.

* `chamberFlowProjectedFamily`: DEFINITION (data; reviewed in coordinator ruling 231):
  the sequence `Z_j`, by the divisibility of the sides `chamberFlowSide_dvd_chamberFlowSide`.
* `exists_isWeakenedFluctuationFamily_chamberFlowProjectedFamily`: every member is a weakened
  photon fluctuation family under the native charge ceiling, with the photon constants of the top
  torus's own family (`exists_isWeakenedFluctuationFamily_projectedFluctuationFamily_
  weakenedBasisFluctuation`); the sides are powers of the odd `L`, hence odd.
* `chamberFlowPairStepZeroOf_eq_castSide_of_mem`: at any family, on `|μ| ≤ 4 w_0^m` with a member
  `F` of the condition, the level-zero pair step at the family is `F` moved to level `1`.
* `exists_chargeCeiling_chamberFlowPairStepZeroOf_projected_eq_castSide_of_rate`: condition (iii)
  of `chamberFlowPairStepZeroOf` holds at `Z_0` below one ceiling, and the step at `Z_0` is the
  member (S1 at the flow's data).
* `exists_isWeakenedFluctuationFamily_chamberFlowProjectedFamily_witness`: the instance at level
  zero on a cover of degree `3` (off the print's sizes).

Nothing here is a step of the print's proof until the agreement of the top flow with the flow at
this sequence exists.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

section Sequence

/-- DEFINITION (data; reviewed in coordinator ruling 231).
**The flow's projected sequence of photon fluctuation
families** `Z_j` (QED3.tex 31a47c5 l.13494–13500 with l.12953–12972): at level `j`, the
projection (`projectedFluctuationFamily`) to the side `K'_j(T)` of the own weakened photon family
`weakenedBasisFluctuation (L^j) L (L^m) (L K'_j(T+1)) (L^m) K'_j(T+1) j bE` of the torus with the
side `K'_j(T+1)` (the top torus's own family when `T` is the reference side), typed by
`chamberFlowSide_dvd_chamberFlowSide` (`T ≤ T + 1`). It is the composite of the two image-sum
kernels of that family; away from full strength it is not the smaller torus's own family. -/
def chamberFlowProjectedFamily (L : ℕ) [NeZero L] (hL : Odd L) (m T K : ℕ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (j : ℕ) :
    ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
        NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
      ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
        (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) →
        ℂ :=
  projectedFluctuationFamily hL (chamberFlowSide_dvd_chamberFlowSide L m K j (Nat.le_succ T))
    (weakenedBasisFluctuation (L ^ j) L (L ^ m) (L * chamberFlowSide L m (T + 1) K j) (L ^ m)
      (chamberFlowSide L m (T + 1) K j) j bE)

/-- **Every member of the flow's projected sequence is a weakened photon fluctuation family under
the native charge ceiling** (the instance `exists_isWeakenedFluctuationFamily_projectedFluctuation
Family_weakenedBasisFluctuation` at `M = L^m`, `K' = K'_j(T)`, `K'' = K'_j(T+1)`, level `j`; the
sides are powers of the odd `L`): for odd `L` and `0 ≤ θ < 1` there are photon constants `C ≥ 0`,
`γ > 0` (those of the top torus's own family, uniform in the sides and the level) such that at
every `m, T, K, j` with `9 ≤ L^j L^m`, `2 ≤ L K'_j(T)`, `2 ≤ L^m`, every radius `r ≥ 1` with
`n_P log r ≤ γ L^m / 2`, `n_R log r ≤ γ L L^m / 2`, every charge `e > 0`, exponent `ε` and box
radius `0 ≤ p₀ ≤ e^{-ε/4}` under `2 C r^{n_P + n_R} e^{ε/4} ≤ 1`, `Z_j` satisfies every clause of
`IsWeakenedFluctuationFamily` at the side `K'_j(T)`. -/
theorem exists_isWeakenedFluctuationFamily_chamberFlowProjectedFamily {L : ℕ} [NeZero L]
    (hL : Odd L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ m T K j : ℕ, 9 ≤ L ^ j * L ^ m →
      2 ≤ L * chamberFlowSide L m T K j → 2 ≤ L ^ m → ∀ r : ℝ, 1 ≤ r →
      minimizerParamCount (Fin 3) * Real.log r ≤ γ / 2 * ((L ^ m : ℕ) : ℝ) →
      rootParamCount (Fin 3) * Real.log r ≤ γ / 2 * (L * ((L ^ m : ℕ) : ℝ)) →
      ∀ {e ε p₀ : ℝ}, 0 < e → 0 ≤ p₀ → p₀ ≤ e ^ (-ε / 4) →
      2 * (C * r ^ (minimizerParamCount (Fin 3) + rootParamCount (Fin 3))) * e ^ (ε / 4) ≤ 1 →
      IsWeakenedFluctuationFamily L j (L ^ m) (chamberFlowSide L m T K j) bE r p₀ e ε θ
        (chamberFlowProjectedFamily L hL m T K bE j) := by
  obtain ⟨C, γ, hC, hγ, H⟩ :=
    exists_isWeakenedFluctuationFamily_projectedFluctuationFamily_weakenedBasisFluctuation hL hθ0
      hθ1 bE
  refine ⟨C, γ, hC, hγ, fun m T K j h9 hK2 hM2 r hr hl₁ hl₂ e ε p₀ he hp₀ hp hch ↦ ?_⟩
  exact H (L ^ m) (chamberFlowSide L m T K j) (chamberFlowSide L m (T + 1) K j) j
    (chamberFlowSide_dvd_chamberFlowSide L m K j (Nat.le_succ T)) hL.pow
    (by unfold chamberFlowSide; exact hL.pow) h9 hK2 hM2 r hr hl₁ hl₂ he hp₀ hp hch

/-- **Witness of the instance at level zero on a cover of degree `3`**: at `L = 3`, `m = 2`
(`M = 9`), `T = 3`, `K = 1`, level `j = 0` (sides `K'_0(3) = 3`, `K'_0(4) = 9`), the radius
`r = 1`, `ε = 1/200`, `θ = 0` and the box radius `p₀ = 0`, some charge `e > 0` makes `Z_0` a
weakened fluctuation family at the side `3`, for every orthonormal basis of the axial kernel. Not
witnessed: that `Z_0` is nonzero or differs from the smaller torus's own family; the print's sizes
(`L ≥ 4^8`, `4 L < M`). -/
theorem exists_isWeakenedFluctuationFamily_chamberFlowProjectedFamily_witness {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) 3)) :
    ∃ e : ℝ, 0 < e ∧ IsWeakenedFluctuationFamily 3 0 (3 ^ 2) (chamberFlowSide 3 2 3 1 0) bE 1 0 e
      (1 / 200) 0 (chamberFlowProjectedFamily 3 ⟨1, rfl⟩ 2 3 1 bE 0) := by
  obtain ⟨C, γ, -, hγ, H⟩ :=
    exists_isWeakenedFluctuationFamily_chamberFlowProjectedFamily (L := 3) ⟨1, rfl⟩ le_rfl one_pos
      bE
  obtain ⟨ē, hē, hP⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_mul_rpow_le (2 * (C * (1 : ℝ) ^ (minimizerParamCount (Fin 3) +
      rootParamCount (Fin 3)))) one_pos (by norm_num : (0 : ℝ) < 1 / 200 / 4))
  have hK2 : 2 ≤ 3 * chamberFlowSide 3 2 3 1 0 := by
    unfold chamberFlowSide
    norm_num
  have hl₁ : minimizerParamCount (Fin 3) * Real.log 1 ≤ γ / 2 * (((3 ^ 2 : ℕ) : ℝ)) := by
    rw [Real.log_one, mul_zero]
    positivity
  have hl₂ : rootParamCount (Fin 3) * Real.log 1 ≤ γ / 2 * ((3 : ℕ) * (((3 ^ 2 : ℕ) : ℝ))) := by
    rw [Real.log_one, mul_zero]
    positivity
  exact ⟨ē, hē, H 2 3 1 0 (by norm_num) hK2 (by norm_num) 1 le_rfl hl₁ hl₂ hē le_rfl
    (Real.rpow_nonneg hē.le _) (hP ē hē le_rfl)⟩

end Sequence

section Ball

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

omit [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] in
open Classical in
/-- **On `|m| ≤ 4 w_0^m` the level-zero pair step map at a photon fluctuation family is the
member of the level-zero family at that family** (`chamberFlowPairStepZero_eq_castSide_of_mem`
with `chamberFlowPairStepZeroOf` at the family `Z`; REDUCTION on the membership `hF`, named first;
QED3.tex 31a47c5 eq:rgfl-slot-recursion at `j = 0`, l.13524, l.13536–13540): if `F` is a member of
`K_1^x` whose family is `𝓛δE_0^det + E_0^*(μ, ·)` with `E_0^*` at `Z`, then under the
non-degenerate level data `h` and `|μ| ≤ 4 e_0^{3/4-8ε}` the truncated map at `Z` is `F` moved to
level `1` (`castSide`). -/
theorem chamberFlowPairStepZeroOf_eq_castSide_of_mem
    (Z : ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K 0)) × κb ⊕
        NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K 0) → ℝ) →
      ((Fin 3 → ZMod (L * chamberFlowSide L m T K 0)) ⊕
        (Fin 3 → ZMod (chamberFlowSide L m T K 0)) → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
        (Fin 3) → ℂ)
    (μ : ℝ)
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
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ) →
      |μ| ≤ 4 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
      chamberFlowPairStepZeroOf ρ L m T K vK ε α κ mbar p0 Z μ =
      chamberRealActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F := by
  intro F hF hμ
  unfold chamberFlowPairStepZeroOf
  refine (dite_eq_left h).trans ?_
  exact dite_and_exists_choose_eq _ 0 hμ hF
    (fun F' hF' ↦ Subtype.ext (Subtype.ext (hF'.trans hF.symm)))

end Ball

section EveryRate

open Classical in
/-- **Condition (iii) of `chamberFlowPairStepZeroOf` holds at the flow's projected family
`Z_0`, and the level-zero pair step at `Z_0` IS the member** (the twin of
`exists_chargeCeiling_chamberFlowPairStepZero_eq_castSide_of_rate` with `E_0^*` read at
`chamberFlowProjectedFamily L hL m T K bE 0`, the projection of the top torus's own photon family
on the side `T + 1`; QED3.tex 31a47c5 l.12717, l.12730–12734 at `k = 0`, l.13494–13500): for
every rate `κ_d` of the window, every `0 < ε ≤ 1/200`, every large `m` and every `p₀` there is a
charge ceiling `ē > 0` such that, for all `T, K, v_K, m̄ > 0` with `e_0 = exp(-v̂_K) ≤ ē` and the
volume condition at level zero on the side `T`, every real `|μ| ≤ w_0^m`, at non-degenerate level
data: there is a member `F` of `K_1^x` whose family is `𝓛δE_0^det + E_0^*(μ, ·)` at `Z_0`
restricted to the level-`1` connection domain, and `Φ_0^x(μ, 0)` at `Z_0`
(`chamberFlowPairStepZeroOf`) is `F` moved to level `1`. Proof:
`exists_chargeCeiling_projected_levelZeroStepActivityOf_mem_chamberRealActivitySpace` at the
sides `K'_0(T) ∣ K'_0(T+1)` (odd: powers of `L`) and `chamberFlowPairStepZeroOf_eq_castSide_of_mem`.
The existential frame and the hypothesis `4^8 ≤ L` are those of the source (WEAKER than the
print in the same way). NARROWER THAN THE PRINT: the photon family only. -/
theorem exists_chargeCeiling_chamberFlowPairStepZeroOf_projected_eq_castSide_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (T K : ℕ) (vK mbar : ℝ), 0 < mbar →
      Real.exp (-depthLogCharge L vK K) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) →
      ∀ μ : ℝ, |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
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
              levelZeroScaledCorrectionOf chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (chamberFlowProjectedFamily L hL m T K bE 0)
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ) ∧
      chamberFlowPairStepZeroOf ρ L m T K vK ε α κd mbar p0
        (chamberFlowProjectedFamily L hL m T K bE 0) μ =
      chamberRealActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  intro κd hκd1 hκd2 ε hε hεbar
  refine (exists_chargeCeiling_projected_levelZeroStepActivityOf_mem_chamberRealActivitySpace ρ hρ
      hρ1 hκd1 L
      hL hL5 hκd2 hα0 hα1 hbE hε hεbar (αh := 1 / 2) (by norm_num) (by norm_num)).elim
    fun γd hγ ↦ hγ.2.elim fun a' ha ↦ ?_
  refine (Filter.eventually_map.1 ha.2.2).mono fun m hm p0 ↦ ?_
  refine (@hm ⟨pow_ne_zero m (NeZero.ne L)⟩ p0).elim fun ē₁ h₁ ↦ ?_
  refine (exists_chargeCeiling_fixedChargeCondition (32 * a' * Real.exp (27 * (κd + 2))) hε L
      (L ^ m)).elim fun ē₂ h₂ ↦ ?_
  have H₁ := h₁.2
  have H₂ := h₂.2
  refine ⟨min ē₁ ē₂, lt_min h₁.1 h₂.1, fun T K vK mbar hmbar hq hvol μ hμ h ↦ ?_⟩
  have hq₁ : Real.exp (-depthLogCharge L vK K) ≤ ē₁ := hq.trans (min_le_left _ _)
  have hq₂ : Real.exp (-depthLogCharge L vK K) ≤ ē₂ := hq.trans (min_le_right _ _)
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
  have h13 : 13 ≤ chamberFlowSide L m T K 0 := by
    unfold chamberFlowSide
    exact le_trans hL13 ((le_self_pow (by omega : 1 ≤ L) (by norm_num : (2 : ℕ) ≠ 0)).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hm1 : depthMass L mbar K ≤ 1 :=
    (depthMass_le_one_div_pow_of_succ_le hL1 hmbar (j := 0) h.2.2.1).trans
      (div_le_one_of_le₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (NeZero.pos L))) (by positivity))
  have hpl : Fact (0 < (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ p0) :=
    ⟨by rw [Real.log_exp, neg_neg]; exact Real.rpow_pos_of_pos h.2.1 _⟩
  have hμ4 : |μ| ≤ 4 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) :=
    hμ.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  have hμ8 : ‖(μ : ℂ)‖ ≤ 8 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hμ.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  refine (H₁ (Real.exp (-depthLogCharge L vK K)) he hq₁
    (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl (H₂ _ he hq₂)
    (chamberFlowSide L m T K 0) (chamberFlowSide L m (T + 1) K 0)
    (chamberFlowSide_dvd_chamberFlowSide L m K 0 (Nat.le_succ T))
    (by unfold chamberFlowSide; exact hL.pow)
    (depthMass L mbar K) (depthMass_pos hL1 hmbar K).le hm1 h13
    hL.pow hvol α hα0 (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    (fun _ ↦ exp_I_mul_ofReal_mul_ofReal_pi_div he.ne') (μ : ℂ) hμ8 (Complex.conj_ofReal μ)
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
    ).elim fun F hF ↦ ?_
  have hFeq := hF.2.1
  simp only [Real.log_exp, neg_neg] at hFeq
  exact ⟨⟨F, hF.1⟩, hFeq, chamberFlowPairStepZeroOf_eq_castSide_of_mem ρ L m T K vK ε α κd mbar
    p0 (chamberFlowProjectedFamily L hL m T K bE 0) μ h ⟨F, hF.1⟩ hFeq hμ4⟩

end EveryRate

end AbelianGauge
