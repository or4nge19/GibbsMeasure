/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepFullStrengthDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBlockPhase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonDomainPreservation
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge
public import GibbsMeasure.Model.ChamberDirac.DeterminantExpansionGauge

/-!
# The local Dirac primitives of the step summed over the polymers of the print

Route step B1, conjunct 3, on the print's index set (QED3.tex 31a47c5 l.12748–12751:
"`∑_X M_k(X, B) = b_k - D_k(B)` for `k ≥ 1`", the sum over the polymers `𝒫_k`, l.7541; review
RV106 finding F5, required edit E6, meeting point M4).

* `AbelianGauge.exists_chargeCeiling_sum_connectedPolymers_weakenedDiracPrimitive_chamberStep`:
  in the frame of `exists_chargeCeiling_chamberWeakenedFamilies_one_eq_chamberStep`, at the
  parameter cubes `cubeNeighbours` of the chain, at the step connections `B(ζ)` (`ζ` in the box)
  and `𝒯 + A_χ`, the local Dirac primitives summed over the face-connected polymers
  `connectedPolymers (L K')` (the index set of the first localization `G₁`) are
  `b_k - D_k(B)`. B1's conjunct 3 sums over all label sets; the primitives of a polymer that is
  not face-connected vanish (`connected_of_weakenedDiracPrimitive_apply_ne_zero`, the operator
  `F_∞` of sup range `L^{k+1}` on the aligned torus blocks, `2 L^{k+1} ≤ L^k M`).

## References

* QED3.tex 31a47c5: l.7541 (`𝒫_k`), l.12748–12751.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace AbelianGauge

open Function CubicalCell ChamberDirac AffineSignedPerm Extraction LatticeGauge
  LatticeGauge.Abelian

/-- **The local Dirac primitives of the step vanish off the face-connected polymers**: at the
step's torus data (`p = torusCast`, the aligned blocks of sides `L^k` and `L^{k+1}`, cubes of side
`L^k M`, `4 L < M`) and the parameter cubes `cubeNeighbours`, for any link field `z`, fine phases
`ψ` and coarse phases `ψ_L`, the sum of the primitives over all label sets is their sum over
`connectedPolymers (L K')`: in the source frame (`weakenedDiracPrimitive_coarsePhase`, coarse
phases `1`) `F_∞` has sup range `L^{k+1}` on the aligned blocks and `2 L^{k+1} ≤ L^k M`
(`connected_of_weakenedDiracPrimitive_apply_ne_zero`). -/
theorem sum_connectedPolymers_weakenedDiracPrimitive_chamber (L M k K' : ℕ) [NeZero L] [NeZero M]
    [NeZero K'] (h4L : 4 * L < M) (ρ m a b : ℝ)
    (z : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ)
    (ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ)
    (ψL : (Fin 3 → ZMod (L * (M * K'))) → ℂˣ) :
    ∑ Z ∈ connectedPolymers (L * K'), weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k) (torusBlockIndex (L ^ k) (L * (M * K')))
        m (L ^ k * M) chamberGammaFive (cubeNeighbours (N := L * K')) (torusBlockIndex L (M * K'))
        ψL a b z ψ Z =
      ∑ Z, weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k) (torusBlockIndex (L ^ k) (L * (M * K')))
        m (L ^ k * M) chamberGammaFive (cubeNeighbours (N := L * K')) (torusBlockIndex L (M * K'))
        ψL a b z ψ Z := by
  have hβ : ∀ x : Fin 3 → ZMod (L ^ k * (L * (M * K'))), ∃ k₀,
      Injective (photonCubeSite (ZMod.torusCast (L ^ k * (L * (M * K')))) k₀ (L * L ^ k)) ∧
      ({x' | torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x') =
          torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x)} : Finset _) =
        photonCube (ZMod.torusCast (L ^ k * (L * (M * K')))) k₀ (L * L ^ k) := fun x ↦
    (isTorusBlocks_torusBlockIndex_comp (L ^ k) L (M * K')).exists_photonCube
      (Nat.pos_of_ne_zero (NeZero.ne _)) (ZMod.torusCast_single _) x
  have hnest : ∀ x x' : Fin 3 → ZMod (L ^ k * (L * (M * K'))),
      torusBlockIndex (L ^ k) (L * (M * K')) x = torusBlockIndex (L ^ k) (L * (M * K')) x' →
        torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x) =
          torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x') :=
    fun _ _ h ↦ (isTorusBlocks_torusBlockIndex_comp (L ^ k) L (M * K')).nest
      (isTorusBlocks_torusBlockIndex (L ^ k) (L * (M * K'))) h
  have hR : 2 * (L * L ^ k) ≤ L ^ k * M := by
    have : 2 * L ≤ M := by omega
    calc 2 * (L * L ^ k) = 2 * L * L ^ k := by ring
      _ ≤ M * L ^ k := Nat.mul_le_mul_right _ this
      _ = L ^ k * M := by ring
  have hQPQ : ∀ φ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * (M * K')) v.1) φ *
          blockMeanUnits (torusBlockIndex L (M * K')) 1 *
          blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * (M * K')) v.1) φ =
        blockMeanUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
          torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) φ :=
    fun φ ↦ blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits (s := Fin 2 ⊕ Fin 2)
      (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
        torusBlockIndex (L ^ k) (L * (M * K')) v.1) card_filter_torusBlockIndex_fst_eq
      (torusBlockIndex L (M * K')) φ
  have hA : ∀ d e, penalizedOperatorC chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ k * (L * (M * K')))) (torusBlockIndex (L ^ k) (L * (M * K'))) m
      chamberGammaFive (torusBlockIndex L (M * K')) 1 z
      (fun v ↦ ψ v * ψL (torusBlockIndex (L ^ k) (L * (M * K')) v.1))
      (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ L * L ^ k := fun d e h ↦
    torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      _ (ZMod.torusCast_single _) (Nat.pos_of_ne_zero (NeZero.ne _))
      (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero (ZMod.torusCast_single _) hβ
        hnest chamberGammaFive (torusBlockIndex L (M * K')) hQPQ _) h
  refine Finset.sum_subset (Finset.subset_univ _) fun Z _ hZ ↦ ?_
  ext y y'
  rw [Matrix.zero_apply]
  by_contra hne
  rw [weakenedDiracPrimitive_coarsePhase chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k) (torusBlockIndex (L ^ k) (L * (M * K'))) m
    (L ^ k * M) chamberGammaFive (cubeNeighbours (N := L * K')) (torusBlockIndex L (M * K')) ψL a
    b z ψ (ZMod.torusCast_single _) Z, Matrix.mul_diagonal, Matrix.diagonal_mul] at hne
  have hne' : weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k) (torusBlockIndex (L ^ k) (L * (M * K')))
        m (L ^ k * M) chamberGammaFive (cubeNeighbours (N := L * K')) (torusBlockIndex L (M * K'))
        1 a b z (fun v ↦ ψ v * ψL (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) Z y y' ≠ 0 :=
    fun h ↦ hne (by rw [h, mul_zero, zero_mul])
  exact hZ (mem_connectedPolymers.2 (connected_of_weakenedDiracPrimitive_apply_ne_zero chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
    (torusBlockIndex (L ^ k) (L * (M * K'))) m (L ^ k * M) chamberGammaFive
    (torusBlockIndex L (M * K')) 1 a b z
    (fun v ↦ ψ v * ψL (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) (by ring)
    (Nat.pos_of_ne_zero (NeZero.ne _)) hA hR hne'))

/-- **B1(3) on the polymers of the print** (QED3.tex 31a47c5 l.12748–12751 with l.7541; route
step B1 at the step connections, the restriction M4 of review RV106): for `ρ > 0`, odd `L` with
`L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there are a charge ceiling
`ē₀ > 0` and a cube threshold `M₀` (uniform in the level, as the print needs, l.6250–6252; also
uniform in the side `M ≥ M₀`, which is more than the print's order, where `M` is fixed before
`ē₀`) such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, side `M ≥ 9` (`L ∣ M`, `M/L` odd,
`4 L < M`, `M ≥ M₀`), `K' ≥ 13`, `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`,
printed mass `μ = L^k m₀ ∈ [0, 1]`, character `α_χ` and connection `B = B(ζ)` (`ζ` in the box of
radius `p₀ ≤ q^{-ε/4}`) or `B = 𝒯 + A_χ`, the local Dirac primitives `M_k(X, B)` of the chain at
the parameter cubes `cubeNeighbours`, summed over the face-connected polymers
`X ∈ connectedPolymers (L K')`, are `b_k - D_k(B)`. -/
theorem exists_chargeCeiling_sum_connectedPolymers_weakenedDiracPrimitive_chamberStep {ρ : ℝ}
    (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
      ((∃ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) ∧ ∃ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀,
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl
              (chamberBlockFluctuation L (M * K') k bE ζ) +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ) ∨
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ) →
      ∑ Z ∈ connectedPolymers (L * K'), weakenedDiracPrimitive chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (L ^ k * M) chamberGammaFive (cubeNeighbours (N := L * K'))
          (torusBlockIndex L (M * K'))
          (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
        (blockPenaltyCoeff L k : ℂ) • 1 -
          coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_chamberWeakenedFamilies_one_eq_chamberStep hρ L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ
    hμ0 hμ1 αχ B hB ↦ ?_⟩
  obtain ⟨-, -, h3, -⟩ := H q hq hqē M k K' hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ hμ0
    hμ1 αχ (Fin 3 → ZMod (L * K')) (cubeNeighbours (N := L * K')) B hB
  exact (sum_connectedPolymers_weakenedDiracPrimitive_chamber L M k K' h4L ρ _ _ _ _ _ _).trans h3

end AbelianGauge
