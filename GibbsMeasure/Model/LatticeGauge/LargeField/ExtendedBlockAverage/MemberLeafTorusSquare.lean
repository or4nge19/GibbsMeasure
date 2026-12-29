/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorus

/-!
# The squared-propagator frame theorems on the leaf's torus

The frame theorems listed below (the abstract forms of T. Bałaban, CMP 99 (1985), 389, §3, stated
for a uniformly averaging frame family) applied on the torus `(ℤ/2L^p)⁴` of the leaf
`exists_isBalabanRepresentation_ofAt`, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended` (its constants chosen from `L`, `rBary`,
`εBary`, before `m'`), one `example` each, as the template of `MemberLeafTorus.lean`: the torus
read as the tower of depth `k` over `N' = 2 L^{p-k}` (`castSite`, `castLink`), the leaf's domain
sequence and plaquette class read through the cast, the frame of the tower over `N'` at the cast
field the leaf's tower `finestAverageTower L 𝓜` at the levels `p - k + j`. EVERY guard on the
theorems' constants is discharged (BLOCK-SPIN r43, `EventuallyChosenAt.of_eventually_le_pow_m₁'`):
the constants are bounded by `L^{m'₁}` and the smallness lies above the class constant `εᵥ`, as
stated; the cube side is `M = L^m` with `m'₁ ≤ m ≤ m'` (the large cubes `M₁` of the tower condition
(iv) and the cubes `M = L^{m'}` of the domains; see `MemberLeafTorus.lean` for why not `L^{m'}`
alone), so the guards `5 ≤ M`, `5 (d L + 2) ≤ 2 M`, `ϱc ≤ M`, `M₁ ≤ M` are derived; `ϱc ≤ ϱ`
from `13 d M L < ϱ` or, where the theorem has no such hypothesis, from `L^{m'₁} ≤ ϱ`; `ϱc ≤ 2 A`
from `L^{m'₁} ≤ 2 A`; `ν L^k ≤ 2 L^p` from the level guard; `ε ≤ ε₂` from `ε ≤ εᵥ`. Over a
multiscale geometry (no hypothesis of the theorem reads `M`) the cube side is free.

* `IsUniformAveragingFrame.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le`
  (MultiscaleAveragingFrameSquare.lean:76);
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le`
  (MultiscaleAveragingFrameSquare.lean:237);
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le`
  (MultiscaleAveragingFrameSquare.lean:460);
* `IsUniformAveragingFrame.exists_weightedRowNorm_exp_coverBump_pieces_le`
  (MultiscaleAveragingFrameSquare.lean:672);
* `IsUniformAveragingFrame.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le`
  (MultiscaleAveragingFrameSquare.lean:930);
* `IsUniformAveragingFrame.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le`
  (MultiscaleAveragingFrameSquare.lean:1102);
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le`
  (MultiscaleAveragingFrameSquare.lean:1224);
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le`
  (MultiscaleAveragingFrameSquare.lean:1345);
* `IsUniformAveragingFrame.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`
  (MultiscaleAveragingFrameSquare.lean:1428);
* `IsUniformAveragingFrame.exists_weightedRowNorm_ringInverse_cornerGreenSq_le`
  (MultiscaleAveragingFrameSquare.lean:1636);
* `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`
  (MultiscaleAveragingFrameSquare.lean:1815);
* `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq`
  (MultiscaleAveragingFrameSquare.lean:2095).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameSquare:76, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at any cube
side `M` (no hypothesis of the theorem reads `M`), the remaining hypotheses on the leaf's objects
and every `SU(N)`-field `U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion
of the theorem on the torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the
cast data, objects quantified in the conclusion on that torus), with the kernel of the leaf's own
tower `finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `ϱc ≤ ϱ` from `L^{m'₁} ≤ ϱ`, `ε ≤ ε₂`
from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's data and letters of the order chosen
after `L`, `rBary`, `εBary`. The multiscale geometry and its separation are those of the cast domain
sequence (`IsDomainSequence.isMultiscaleGeometry`, `IsDomainSequence.separated_of_one_le`). The
constants are functions of `(L, rBary, εBary)`, chosen before every later letter of the order (RV342
F1: `choose!` at the package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (c t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L
        𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤
      𝔭.m' ∧
      ∀ (p k M N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → 𝔭.volumeFloor L y + k ≤ p →
      IsDomainSequence L 2 p M ϱ Ω →
      ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      let Q := cellKernelMatrix L k Ω' (fun c' x ↦ Φ (layer k Ω' c') x); IsUnit (cornerGreenSq univ
        L
        k Ω' Uρ Q a) ∧ (∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) → ∀ x : CornerIndex L k Ω' univ
        κ, ∑ y : CornerIndex
        L k Ω' univ κ, Real.sqrt (layerScale L k Ω' x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.sqrt
        (layerScale L k Ω' y.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.exp (t * layerDist (addCayley
        (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k
        Ω' x.1.1 y.1.1) * ‖Ring.inverse (cornerGreenSq univ L k Ω' Uρ Q a) x y‖ ≤ (c L 𝔭.rBary
        𝔭.εBary)) ∧ (∀ t : ℝ, 0 ≤
        t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) → (weightedRowNorm (fun x y : CornerIndex L k Ω' univ κ ↦
        (Real.sqrt (layerScale
        L k Ω' y.1.1 ^ (Fintype.card (Fin 4) + 4)) / Real.sqrt (layerScale L k Ω' x.1.1 ^
        (Fintype.card (Fin 4) + 4)) * Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4)
        ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1 y.1.1)).toNNReal)
        (Ring.inverse (cornerGreenSq univ L k Ω' Uρ Q a)) : ℝ) ≤ (c L 𝔭.rBary 𝔭.εBary)) := by
  classical
  choose! c t₀ ϱc ε₂ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  refine ⟨c, t₀, ϱc, ε₂, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨(ϱc L rB εB), (ε₂ L rB εB), hc2,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hϱc1 := hD
  refine ⟨hc0, hc1, hc2, hϱc1, hev, hm₁', fun p k M N' _ y ϱ Ω hN' hguard hΩ hϱm F hF
    U ε hε hεv hU ↦ ?_⟩
  subst hN'
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k Ω' ϱ hΩ'.isMultiscaleGeometry h3 (hϱc1.trans hϱm)
    hΩ'.separated_of_one_le F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k)
    (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameSquare:237, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `ϱc ≤ ϱ` from
`13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining
hypotheses read only the leaf's data and letters of the order chosen after `L`, `rBary`, `εBary`.
The constants are functions of `(L, rBary, εBary)`, chosen before every later letter of the order
(RV342 F1: `choose!` at the package, `forall_imp_of_eventually_rBary_εBary`).
-/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (B₀ b ϱc ε₂ : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (B₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (b L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L
        𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤
      𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b' : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b' z ρ
      ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' k)))), D = (range (k + 1) ×ˢ univ).filter
        (fun β ↦ β.2 ∈ coverCentres L N' k M Ω' β.1) → ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod
        (towerSize L N' k))), (∀ β n, Ωl β n = Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A
        β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) → ∀ (π : ∀ β,
        CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω' univ κ), (∀ β, π β = (ofInjOn
        Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) →
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun c x ↦ Φ (layer k (Ωl β) c) x);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let h := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2
        x.1.1; ∀ τ : ℝ, 0 < τ → τ ≤ (b L 𝔭.rBary 𝔭.εBary) → 2 * Fintype.card (Fin 4) * Real.log L ≤
        τ / 2 / 2 * (ϱ - 1)
        → ∀ (η : ℝ) (X : D → Matrix (CornerIndex L k Ω' univ κ) (CornerIndex L k Ω' univ κ) ℂ), 0 ≤
        η → (∀ β (x : CornerIndex L k Ω' univ κ), ∑ z : CornerIndex L k Ω' univ κ, (if h β z ≠ 0
        then Real.exp (τ * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin
        4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1 z.1.1) / (Real.sqrt (layerScale L k Ω'
        x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.sqrt (layerScale L k Ω' z.1.1 ^ (Fintype.card
        (Fin 4) + 4))) else 0) * ‖X β x z‖ ≤ η) → ∀ t : ℝ, 0 ≤ t → t ≤ τ / 2 → (weightedRowNorm (fun
        x y : CornerIndex L k Ω' univ κ ↦ (Real.sqrt (layerScale L k Ω' y.1.1 ^ (Fintype.card (Fin
        4) + 4)) / Real.sqrt (layerScale L k Ω' x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.exp (t *
        layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize
        L N' k)))) (L : ℝ) k Ω' x.1.1 y.1.1)).toNNReal) (∑ β, (X β * cutoffDiagonal (h β) *
        chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map (‖·‖)) : ℝ) ≤ ((3 * 2 ^ Fintype.card
        (Fin 4) : ℕ) : ℝ) * ((B₀ L 𝔭.rBary 𝔭.εBary) * η * ((Fintype.card κ : ℝ) * layerSumConst
        (Fintype.card (Fin 4)) L
        (τ / 2))) := by
  classical
  choose! B₀ b ϱc ε₂ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  refine ⟨B₀, b, ϱc, ε₂, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) ((ϱc L rB εB)), (ε₂ L rB εB), hc2,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_right _ _).trans (hD)
  refine ⟨hc0, hc1, hc2, hϱc1, hev, hm₁', fun p k m M M₀ A N' _ y ϱ Ω hN' hMm hm₁m
    hmm' hguard hΩ h0 hϱ13 hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 h5 hdvd hle hM hϱ13
    (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13) (hϱc1.trans
    (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A (fun j hj ↦ (hpatch j hj).trans_eq hT)
    F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) ε hε
    (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le` on the leaf's
torus, every guard on the constants discharged** (MultiscaleAveragingFrameSquare:460, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of choice
with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as stated by
`L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `ϱc ≤ ϱ` from
`13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining
hypotheses read only the leaf's data and letters of the order chosen after `L`, `rBary`, `εBary`.
The constants are functions of `(L, rBary, εBary)`, chosen before every later letter of the order
(RV342 F1: `choose!` at the package, `forall_imp_of_eventually_rBary_εBary`).
-/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (B₀ b ϱc ε₂ : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (B₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (b L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L
        𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤
      𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b' : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b' z ρ
      ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' k)))), D = (range (k + 1) ×ˢ univ).filter
        (fun β ↦ β.2 ∈ coverCentres L N' k M Ω' β.1) → ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod
        (towerSize L N' k))), (∀ β n, Ωl β n = Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A
        β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) → ∀ (π : ∀ β,
        CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω' univ κ), (∀ β, π β = (ofInjOn
        Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) →
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun c x ↦ Φ (layer k (Ωl β) c) x);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let h := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2
        x.1.1; ∀ τ : ℝ, 0 < τ → τ ≤ (b L 𝔭.rBary 𝔭.εBary) → 2 * Fintype.card (Fin 4) * Real.log L ≤
        τ / 2 / 2 * (ϱ - 1)
        → ∀ (η : ℝ) (X : D → Matrix (CornerIndex L k Ω' univ κ) (CornerIndex L k Ω' univ κ) ℂ), 0 ≤
        η → (∀ β (x : CornerIndex L k Ω' univ κ), ∑ z : CornerIndex L k Ω' univ κ, (if h β z ≠ 0
        then Real.exp (τ * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin
        4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1 z.1.1) / (Real.sqrt (layerScale L k Ω'
        x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.sqrt (layerScale L k Ω' z.1.1 ^ (Fintype.card
        (Fin 4) + 4))) else 0) * ‖X β x z‖ ≤ η) → ∀ t : ℝ, 0 ≤ t → t ≤ τ / 2 → (weightedRowNorm (fun
        x y : CornerIndex L k Ω' univ κ ↦ (Real.sqrt (layerScale L k Ω' y.1.1 ^ (Fintype.card (Fin
        4) + 4)) / Real.sqrt (layerScale L k Ω' x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.exp (t *
        layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize
        L N' k)))) (L : ℝ) k Ω' x.1.1 y.1.1)).toNNReal) (∑ β, X β * cutoffDiagonal (h β) *
        chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤ ((3 * 2 ^ Fintype.card (Fin 4) : ℕ)
        : ℝ) * ((B₀ L 𝔭.rBary 𝔭.εBary) * η * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card
        (Fin 4)) L (τ / 2))) := by
  classical
  choose! B₀ b ϱc ε₂ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨B₀, b, ϱc, ε₂, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) ((ϱc L rB εB)), (ε₂ L rB εB), hc2,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_right _ _).trans (hD)
  refine ⟨hc0, hc1, hc2, hϱc1, hev, hm₁', fun p k m M M₀ A N' _ y ϱ Ω hN' hMm hm₁m
    hmm' hguard hΩ h0 hϱ13 hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 h5 hdvd hle hM hϱ13
    (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13) (hϱc1.trans
    (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A (fun j hj ↦ (hpatch j hj).trans_eq hT)
    F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) ε hε
    (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_exp_coverBump_pieces_le` on the leaf's torus,
every guard on the constants discharged** (MultiscaleAveragingFrameSquare:672, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of choice
with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as stated by
`L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `ϱc ≤ ϱ` from
`13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ν₁ L^k ≤ 2 L^p` from
`volumeFloor L y + k ≤ p`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The constants are functions of
`(L, rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the
package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (B₁ B₂ C₁ C₂ t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ) (ν₁ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (B₁ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (B₂ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (C₁ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (C₂
        L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L 𝔭.rBary
        𝔭.εBary)
      ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ (ν₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧
        𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N' k → ∀ c ∈ coverCentres L N' k M
        Ω' j, ∀ (Ωc : ℕ → Finset ((Fin 4) → ZMod (towerSize L N' k))), (∀ n, Ωc n = Ω' n ∩ torusBox
        (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N' k))) (2 * patchRadius L M A j n))
        → ∀ (σ : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ Ωc 0} ≃. {x : ((Fin 4) → ZMod
        (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' k)))}), σ =
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm →
      let Δ := multiscaleOperatorOn univ L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω'
        b) z)) a;
      let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc Uρ (cellKernelMatrix L k Ωc (fun b z ↦ Φ (layer k
        Ωc b) z)) a;
      let χ := fun x : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset ((Fin 4)
        → ZMod (towerSize L N' k)))} ↦ coverBump (6 * (M * L ^ j)) c x.1.1; ∀ t : ℝ, 0 ≤ t → t ≤ (t₀
        L 𝔭.rBary 𝔭.εBary)
        → (weightedRowNorm (fun u v : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ :
        Finset ((Fin 4) → ZMod (towerSize L N' k)))} ↦ (⟨(layerScale L k Ω' v.1.1 ^ 2)⁻¹ * Real.exp
        (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod
        (towerSize L N' k)))) (L : ℝ) k Ω' u.1.1 v.1.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _))
        (Real.exp_pos _).le⟩ : ℝ≥0)) (Ring.inverse Δ) : ℝ) ≤ (B₁ L 𝔭.rBary 𝔭.εBary) * Real.sqrt
        (Fintype.card κ) ∧
        (weightedRowNorm (fun u v : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ :
        Finset ((Fin 4) → ZMod (towerSize L N' k)))} ↦ (⟨(layerScale L k Ω' v.1.1 ^ 2)⁻¹ * Real.exp
        (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod
        (towerSize L N' k)))) (L : ℝ) k Ω' u.1.1 v.1.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _))
        (Real.exp_pos _).le⟩ : ℝ≥0)) (chartInverse σ Δl) : ℝ) ≤ (B₁ L 𝔭.rBary 𝔭.εBary) * Real.sqrt
        (Fintype.card κ) ∧
        (weightedRowNorm (fun u v : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ :
        Finset ((Fin 4) → ZMod (towerSize L N' k)))} ↦ (⟨(layerScale L k Ω' u.1.1 / layerScale L k
        Ω' v.1.1) ^ 2 * Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ
        1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' u.1.1 v.1.1), mul_nonneg (sq_nonneg _)
        (Real.exp_pos _).le⟩ : ℝ≥0)) (⁅cutoffDiagonal χ, Δ⁆ * chartInverse σ Δl * cutoffDiagonal χ)
        : ℝ) ≤ (Fintype.card (Fin 4) * (1 + (L : ℝ) ^ 2) * ((C₁ L 𝔭.rBary 𝔭.εBary) * L / M) +
        Fintype.card (Fin 4) * (C₂ L 𝔭.rBary 𝔭.εBary)
        * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 + a * (Fintype.card (Fin 4) * ((C₁ L 𝔭.rBary 𝔭.εBary) * L / M)))
        * ((B₂ L 𝔭.rBary 𝔭.εBary) * Real.sqrt
        (Fintype.card κ)) := by
  classical
  choose! B₁ B₂ C₁ C₂ t₀ ϱc ε₂ ν₁ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_exp_coverBump_pieces_le h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨B₁, B₂, C₁, C₂, t₀, ϱc, ε₂, ν₁, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max (ϱc L rB εB) (((ν₁ L rB εB) :
    ℝ))), (ε₂ L rB εB), hc5,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans (hD))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hc3, hc4, hc5, hϱc1, hν1, hev, hm₁', fun p
    k m M M₀ A N' _ y ϱ Ω hN' hMm hm₁m _ hguard hΩ h0 hk0 hϱ13 hAm hM₀N hM₀L hM₀A F hF U ε hε hεv hU
    ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 (by omega) hϱ13
    (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13) (hϱc1.trans
    (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A
    ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁' hguard).trans_eq hT) F hF
    (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) ε hε
    (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameSquare:930, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `ϱc ≤ ϱ` from
`13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ν₁ L^k ≤ 2 L^p` from
`volumeFloor L y + k ≤ p`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The constants are functions of
`(L, rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the
package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (B₀ X t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ) (ν₁ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (B₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (X L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂
        L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      (ν₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N' k → ∀ c ∈ coverCentres L N' k M
        Ω' j, ∀ (Ωc : ℕ → Finset ((Fin 4) → ZMod (towerSize L N' k))), (∀ n, Ωc n = Ω' n ∩ torusBox
        (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N' k))) (2 * patchRadius L M A j n))
        → ∀ (σ : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ Ωc 0} ≃. {x : ((Fin 4) → ZMod
        (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' k)))}), σ =
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm →
      let Δ := multiscaleOperatorOn univ L k Ω' Uρ (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω'
        b) z)) a;
      let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc Uρ (cellKernelMatrix L k Ωc (fun b z ↦ Φ (layer k
        Ωc b) z)) a;
      let r := fun u : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset ((Fin 4)
        → ZMod (towerSize L N' k)))} ↦ if layerCorner L k Ω' u.1.1 ∈ torusBox (c - fun _ ↦ ((2 * (M
        * L ^ j) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ j))) then (1 : ℝ) else 0;
      let s := fun v : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset ((Fin 4)
        → ZMod (towerSize L N' k)))} ↦ if coverCutoff L N' k M Ω' j c (layerCorner L k Ω' v.1.1) ≠ 0
        then (1 : ℝ) else 0; ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) → (weightedRowNorm (fun u y
        : {x : ((Fin 4) →
        ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' k)))} ↦
        (⟨((L : ℝ) ^ 2 * layerScale L k Ω' u.1.1 ^ 2 * layerScale L k Ω' y.1.1 ^ 2)⁻¹ * Real.exp (t
        * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod
        (towerSize L N' k)))) (L : ℝ) k Ω' u.1.1 y.1.1), mul_nonneg (inv_nonneg.2 (by positivity))
        (Real.exp_pos _).le⟩ : ℝ≥0)) (cutoffDiagonal r * (Ring.inverse Δ * Ring.inverse Δ -
        chartInverse σ Δl * chartInverse σ Δl) * cutoffDiagonal s) : ℝ) ≤ 2 * (B₀ L 𝔭.rBary 𝔭.εBary)
        * (B₀ L 𝔭.rBary 𝔭.εBary) * ((X L 𝔭.rBary 𝔭.εBary) / M +
        Real.exp (-(2 * (t₀ L 𝔭.rBary 𝔭.εBary) * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  classical
  choose! B₀ X t₀ ϱc ε₂ ν₁ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le h.1 h.2.1 h.2.2.1 hCρ hρ hL
        ha
  refine ⟨B₀, X, t₀, ϱc, ε₂, ν₁, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max (ϱc L rB εB) (((ν₁ L rB εB) :
    ℝ))), (ε₂ L rB εB), hc3,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans (hD))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hc3, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A N' _ y ϱ
    Ω hN' hMm hm₁m _ hguard hΩ h0 hk0 hϱ13 hAm hM₀N hM₀L hM₀A F hF U ε hε hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 (by omega) hM hϱ13
    (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13) (hϱc1.trans
    (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A
    ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁' hguard).trans_eq hT) F hF
    (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) ε hε
    (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameSquare:1102, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `ϱc ≤ ϱ` from
`13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ν₁ L^k ≤ 2 L^p` from
`volumeFloor L y + k ≤ p`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The constants are functions of
`(L, rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the
package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (B₀ X r t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ) (ν₁ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (B₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (X L 𝔭.rBary 𝔭.εBary) ∧ 0 < (r L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L
        𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' :
      ℕ) : ℝ) ∧ (ν₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N' k → ∀ c ∈ coverCentres L N' k M
        Ω' j, ∀ (Ωc : ℕ → Finset ((Fin 4) → ZMod (towerSize L N' k))), (∀ n, Ωc n = Ω' n ∩ torusBox
        (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N' k))) (2 * patchRadius L M A j n))
        → ∀ (σ : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ Ωc 0} ≃. {x : ((Fin 4) → ZMod
        (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset ((Fin 4) → ZMod (towerSize L N' k)))}), σ =
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm →
      let Q := cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z);
      let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc Uρ (cellKernelMatrix L k Ωc (fun b z ↦ Φ (layer k
        Ωc b) z)) a;
      let h := fun x : CornerIndex L k Ω' univ κ ↦ coverCutoff L N' k M Ω' j c x.1.1;
      let e := fun x : CornerIndex L k Ω' univ κ ↦ if x.1.1 ∈ torusBox (c - fun _ ↦ ((2 * (M * L ^
        j) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ j))) then (1 : ℝ) else 0; ∀ t : ℝ, 0
        ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) → ∀ x : CornerIndex L k Ω' univ κ, ∑ z : CornerIndex L k Ω'
        univ κ, (if h z ≠ 0
        then Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin
        4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1 z.1.1) / (Real.sqrt (layerScale L k Ω'
        x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.sqrt (layerScale L k Ω' z.1.1 ^ (Fintype.card
        (Fin 4) + 4))) else 0) * ‖(cutoffDiagonal e * (cornerGreenSq univ L k Ω' Uρ Q a - averageOn
        univ L k Ω' Q * (chartInverse σ Δl * chartInverse σ Δl) * (averageOn univ L k Ω' Q)ᴴ)) x z‖
        ≤ (B₀ L 𝔭.rBary 𝔭.εBary) * ((X L 𝔭.rBary 𝔭.εBary) / M + Real.exp (-((r L 𝔭.rBary 𝔭.εBary) *
        (2 * (M : ℝ) / (5 * L) - 2)))) := by
  classical
  choose! B₀ X r t₀ ϱc ε₂ ν₁ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  refine ⟨B₀, X, r, t₀, ϱc, ε₂, ν₁, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max (ϱc L rB εB) (((ν₁ L rB εB) :
    ℝ))), (ε₂ L rB εB), hc4,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans (hD))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hc3, hc4, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A
    N' _ y ϱ Ω hN' hMm hm₁m _ hguard hΩ h0 hk0 hϱ13 hAm hM₀N hM₀L hM₀A F hF U ε hε hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 (by omega) hM hϱ13
    (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13) (hϱc1.trans
    (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A
    ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁' hguard).trans_eq hT) F hF
    (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) ε hε
    (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le` on the leaf's
torus, every guard on the constants discharged** (MultiscaleAveragingFrameSquare:1224, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `ϱc ≤ ϱ` from
`13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ν₁ L^k ≤ 2 L^p` from
`volumeFloor L y + k ≤ p`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The constants are functions of
`(L, rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the
package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (c₁ X r₁ t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ) (ν₁ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c₁ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (X L 𝔭.rBary 𝔭.εBary) ∧ 0 < (r₁ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀
        L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁'
      : ℕ) : ℝ) ∧ (ν₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' k)))), D = (range (k + 1) ×ˢ univ).filter
        (fun β ↦ β.2 ∈ coverCentres L N' k M Ω' β.1) → ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod
        (towerSize L N' k))), (∀ β n, Ωl β n = Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A
        β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) → ∀ (π : ∀ β,
        CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω' univ κ), (∀ β, π β = (ofInjOn
        Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) → ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' k)) ×
        κ // x.1 ∈ Ωl β 0} ≃. {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset
        ((Fin 4) → ZMod (towerSize L N' k)))}), (∀ β, σ β = (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) →
      let Q := cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z);
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun b z ↦ Φ (layer k (Ωl β) b) z);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let Kg := fun β : D ↦ averageOn univ L k Ω' Q * (chartInverse (σ β) (multiscaleOperatorOn (Ωl
        β 0) L k (Ωl β) Uρ (Ql β) a) * chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β)
        Uρ (Ql β) a)) * (averageOn univ L k Ω' Q)ᴴ;
      let h := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2
        x.1.1;
      let e := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1))) then (1 :
        ℝ) else 0; ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) → (weightedRowNorm (fun x y :
        CornerIndex L k Ω' univ κ ↦
        (Real.sqrt (layerScale L k Ω' y.1.1 ^ (Fintype.card (Fin 4) + 4)) / Real.sqrt (layerScale L
        k Ω' x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.exp (t * layerDist (addCayley (Set.range fun
        μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1
        y.1.1)).toNNReal) (∑ β, (cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω' Uρ Q a - Kg β) *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map (‖·‖)) : ℝ) ≤
        (c₁ L 𝔭.rBary 𝔭.εBary) * ((X L 𝔭.rBary 𝔭.εBary) / M + Real.exp (-((r₁ L 𝔭.rBary 𝔭.εBary) *
        (2 * (M : ℝ) / (5 * L) - 2)))) := by
  classical
  choose! c₁ X r₁ t₀ ϱc ε₂ ν₁ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨c₁, X, r₁, t₀, ϱc, ε₂, ν₁, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max (ϱc L rB εB) (((ν₁ L rB εB) :
    ℝ))), (ε₂ L rB εB), hc4,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans (hD))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hc3, hc4, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A
    N' _ y ϱ Ω hN' hMm hm₁m hmm' hguard hΩ h0 hk0 hϱ13 hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU
    ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 h5 hdvd hle hM hϱ13
    (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13) (hϱc1.trans
    (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A
    ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁' hguard).trans_eq hT) (fun j
    hj ↦ (hpatch j hj).trans_eq hT) F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k))
    k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le` on the leaf's
torus, every guard on the constants discharged** (MultiscaleAveragingFrameSquare:1345, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `ϱc ≤ ϱ` from
`13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ν₁ L^k ≤ 2 L^p` from
`volumeFloor L y + k ≤ p`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The constants are functions of
`(L, rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the
package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (c₁ X r₁ t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ) (ν₁ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c₁ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (X L 𝔭.rBary 𝔭.εBary) ∧ 0 < (r₁ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀
        L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁'
      : ℕ) : ℝ) ∧ (ν₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' k)))), D = (range (k + 1) ×ˢ univ).filter
        (fun β ↦ β.2 ∈ coverCentres L N' k M Ω' β.1) → ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod
        (towerSize L N' k))), (∀ β n, Ωl β n = Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A
        β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) → ∀ (π : ∀ β,
        CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω' univ κ), (∀ β, π β = (ofInjOn
        Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) → ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' k)) ×
        κ // x.1 ∈ Ωl β 0} ≃. {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset
        ((Fin 4) → ZMod (towerSize L N' k)))}), (∀ β, σ β = (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) →
      let Q := cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z);
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun b z ↦ Φ (layer k (Ωl β) b) z);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let Kg := fun β : D ↦ averageOn univ L k Ω' Q * (chartInverse (σ β) (multiscaleOperatorOn (Ωl
        β 0) L k (Ωl β) Uρ (Ql β) a) * chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β)
        Uρ (Ql β) a)) * (averageOn univ L k Ω' Q)ᴴ;
      let h := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2
        x.1.1;
      let e := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1))) then (1 :
        ℝ) else 0; ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) → (weightedRowNorm (fun x y :
        CornerIndex L k Ω' univ κ ↦
        (Real.sqrt (layerScale L k Ω' y.1.1 ^ (Fintype.card (Fin 4) + 4)) / Real.sqrt (layerScale L
        k Ω' x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.exp (t * layerDist (addCayley (Set.range fun
        μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1
        y.1.1)).toNNReal) (∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω' Uρ Q a - Kg β) *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤ (c₁ L
        𝔭.rBary 𝔭.εBary) * ((X L 𝔭.rBary 𝔭.εBary) / M
        + Real.exp (-((r₁ L 𝔭.rBary 𝔭.εBary) * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  classical
  choose! c₁ X r₁ t₀ ϱc ε₂ ν₁ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le h.1 h.2.1 h.2.2.1 hCρ hρ hL
        ha
  refine ⟨c₁, X, r₁, t₀, ϱc, ε₂, ν₁, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max (ϱc L rB εB) (((ν₁ L rB εB) :
    ℝ))), (ε₂ L rB εB), hc4,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans (hD))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hc3, hc4, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A
    N' _ y ϱ Ω hN' hMm hm₁m hmm' hguard hΩ h0 hk0 hϱ13 hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU
    ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 h5 hdvd hle hM hϱ13
    (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13) (hϱc1.trans
    (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A
    ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁' hguard).trans_eq hT) (fun j
    hj ↦ (hpatch j hj).trans_eq hT) F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k))
    k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameSquare:1428, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `M₁ ≤ M`, `ϱc ≤ ϱ`
from `13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ν₁ L^k ≤ 2 L^p` from
`volumeFloor L y + k ≤ p`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The constants are functions of
`(L, rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the
package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ) (ν₁ M₁ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (M₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧
        (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧
      (ν₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' k)))), D = (range (k + 1) ×ˢ univ).filter
        (fun β ↦ β.2 ∈ coverCentres L N' k M Ω' β.1) → ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod
        (towerSize L N' k))), (∀ β n, Ωl β n = Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A
        β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) → ∀ (π : ∀ β,
        CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω' univ κ), (∀ β, π β = (ofInjOn
        Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) → ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' k)) ×
        κ // x.1 ∈ Ωl β 0} ≃. {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset
        ((Fin 4) → ZMod (towerSize L N' k)))}), (∀ β, σ β = (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) →
      let Q := cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z);
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun b z ↦ Φ (layer k (Ωl β) b) z);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let Kg := fun β : D ↦ averageOn univ L k Ω' Q * (chartInverse (σ β) (multiscaleOperatorOn (Ωl
        β 0) L k (Ωl β) Uρ (Ql β) a) * chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β)
        Uρ (Ql β) a)) * (averageOn univ L k Ω' Q)ᴴ;
      let h := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2
        x.1.1;
      let e := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1))) then (1 :
        ℝ) else 0;
      let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ coverCutoff L N' k M Ω' β.1.1
        β.1.2 y.1.1;
      let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
        fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1)))
        then (1 : ℝ) else 0;
      let R := -(∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω' Uρ Q a * cutoffDiagonal
        (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) + ∑ β, cutoffDiagonal (e β) *
        (cornerGreenSq univ L k Ω' Uρ Q a - Kg β) * cutoffDiagonal (h β) * chartInverse (π β) (K' β)
        * cutoffDiagonal (h β) + ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β)
        * K' β, cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) * ((π
        β).toMatrix : Matrix _ _ ℂ)); (∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) →
        (weightedRowNorm (fun x y :
        CornerIndex L k Ω' univ κ ↦ (Real.sqrt (layerScale L k Ω' y.1.1 ^ (Fintype.card (Fin 4) +
        4)) / Real.sqrt (layerScale L k Ω' x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.exp (t *
        layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize
        L N' k)))) (L : ℝ) k Ω' x.1.1 y.1.1)).toNNReal) R : ℝ) < 1 / 2) ∧ IsUnit (cornerGreenSq univ
        L k Ω' Uρ Q a) ∧ HasSum (fun n : ℕ ↦ (∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β)
        * cutoffDiagonal (h β)) * R ^ n) (Ring.inverse (cornerGreenSq univ L k Ω' Uρ Q a)) := by
  classical
  choose! t₀ ϱc ε₂ ν₁ M₁ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq h.1 h.2.1 h.2.2.1 hCρ
        hρ hL ha
  refine ⟨t₀, ϱc, ε₂, ν₁, M₁, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max ((M₁ L rB εB) : ℝ) (max (ϱc L rB
    εB) (((ν₁ L rB εB) : ℝ)))), (ε₂ L rB εB),
    hc1,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hM₁1r := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hM₁1 := Nat.cast_le.1 hM₁1r
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hM₁1, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A N' _ y ϱ Ω hN'
    hMm hm₁m hmm' hguard hΩ h0 hk0 hϱ13 hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 (hM₁1.trans hup) hdvd
    hle hM hϱ13 (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13)
    (hϱc1.trans (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A
    ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁' hguard).trans_eq hT) (fun j
    hj ↦ (hpatch j hj).trans_eq hT) F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k))
    k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_ringInverse_cornerGreenSq_le` on the leaf's
torus, every guard on the constants discharged** (MultiscaleAveragingFrameSquare:1636, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `M₁ ≤ M`, `ϱc ≤ ϱ`
from `13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ν₁ L^k ≤ 2 L^p` from
`volumeFloor L y + k ≤ p`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The constants are functions of
`(L, rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the
package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (c₀ t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ) (ν₁ M₁ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (M₁ L
        𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁'
      : ℕ) : ℝ) ∧ (ν₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' k)))), D = (range (k + 1) ×ˢ univ).filter
        (fun β ↦ β.2 ∈ coverCentres L N' k M Ω' β.1) → ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod
        (towerSize L N' k))), (∀ β n, Ωl β n = Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A
        β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) → ∀ (π : ∀ β,
        CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω' univ κ), (∀ β, π β = (ofInjOn
        Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) → ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' k)) ×
        κ // x.1 ∈ Ωl β 0} ≃. {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset
        ((Fin 4) → ZMod (towerSize L N' k)))}), (∀ β, σ β = (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) →
      let Q := cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z);
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun b z ↦ Φ (layer k (Ωl β) b) z);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let Kg := fun β : D ↦ averageOn univ L k Ω' Q * (chartInverse (σ β) (multiscaleOperatorOn (Ωl
        β 0) L k (Ωl β) Uρ (Ql β) a) * chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β)
        Uρ (Ql β) a)) * (averageOn univ L k Ω' Q)ᴴ;
      let h := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2
        x.1.1;
      let e := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1))) then (1 :
        ℝ) else 0;
      let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ coverCutoff L N' k M Ω' β.1.1
        β.1.2 y.1.1;
      let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
        fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1)))
        then (1 : ℝ) else 0;
      let R := -(∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω' Uρ Q a * cutoffDiagonal
        (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) + ∑ β, cutoffDiagonal (e β) *
        (cornerGreenSq univ L k Ω' Uρ Q a - Kg β) * cutoffDiagonal (h β) * chartInverse (π β) (K' β)
        * cutoffDiagonal (h β) + ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β)
        * K' β, cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) * ((π
        β).toMatrix : Matrix _ _ ℂ));
      let C₀ := ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β);
      let w := fun (t : ℝ) (x y : CornerIndex L k Ω' univ κ) ↦ (Real.sqrt (layerScale L k Ω' y.1.1 ^
        (Fintype.card (Fin 4) + 4)) / Real.sqrt (layerScale L k Ω' x.1.1 ^ (Fintype.card (Fin 4) +
        4)) * Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin
        4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1 y.1.1)).toNNReal; ∀ t : ℝ, 0 ≤ t → t ≤
        (t₀ L 𝔭.rBary 𝔭.εBary)
        → (weightedRowNorm (w t) C₀ : ℝ) ≤ (c₀ L 𝔭.rBary 𝔭.εBary) ∧ (∀ n : ℕ, (weightedRowNorm (w t)
        (C₀ * R ^ n) : ℝ) ≤
        (c₀ L 𝔭.rBary 𝔭.εBary) * (1 / 2) ^ n) ∧ (weightedRowNorm (w t) (Ring.inverse (cornerGreenSq
        univ L k Ω' Uρ Q a))
        : ℝ) ≤ 2 * (c₀ L 𝔭.rBary 𝔭.εBary) := by
  classical
  choose! c₀ t₀ ϱc ε₂ ν₁ M₁ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_ringInverse_cornerGreenSq_le h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨c₀, t₀, ϱc, ε₂, ν₁, M₁, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max ((M₁ L rB εB) : ℝ) (max (ϱc L rB
    εB) (((ν₁ L rB εB) : ℝ)))), (ε₂ L rB εB),
    hc2,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hM₁1r := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hM₁1 := Nat.cast_le.1 hM₁1r
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hM₁1, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A N' _ y
    ϱ Ω hN' hMm hm₁m hmm' hguard hΩ h0 hk0 hϱ13 hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 (hM₁1.trans hup) hdvd
    hle hM hϱ13 (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13)
    (hϱc1.trans (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A
    ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁' hguard).trans_eq hT) (fun j
    hj ↦ (hpatch j hj).trans_eq hT) F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k))
    k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameSquare:1815, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `M₁ ≤ M`, `ϱc ≤ ϱ`
from `13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ν₁ L^k ≤ 2 L^p` from
`volumeFloor L y + k ≤ p`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The constants are functions of
`(L, rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the
package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (c₀ t₀ ϱc ε₂ c₁ r₁ c₂ X r₂ c₃ : ℕ → ℝ → ℝ → ℝ) (ν₁ M₁ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (c₁
        L 𝔭.rBary 𝔭.εBary) ∧ 0 < (r₁ L 𝔭.rBary 𝔭.εBary) ∧
      0 ≤ (c₂ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (X L 𝔭.rBary 𝔭.εBary) ∧ 0 < (r₂ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (c₃
        L 𝔭.rBary 𝔭.εBary) ∧ (M₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^
        𝔭.m₁' : ℕ) : ℝ) ∧ (ν₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^
      𝔭.m₁' ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' k)))), D = (range (k + 1) ×ˢ univ).filter
        (fun β ↦ β.2 ∈ coverCentres L N' k M Ω' β.1) → ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod
        (towerSize L N' k))), (∀ β n, Ωl β n = Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A
        β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) → ∀ (π : ∀ β,
        CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω' univ κ), (∀ β, π β = (ofInjOn
        Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) → ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' k)) ×
        κ // x.1 ∈ Ωl β 0} ≃. {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset
        ((Fin 4) → ZMod (towerSize L N' k)))}), (∀ β, σ β = (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) →
      let Q := cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z);
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun b z ↦ Φ (layer k (Ωl β) b) z);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let Kg := fun β : D ↦ averageOn univ L k Ω' Q * (chartInverse (σ β) (multiscaleOperatorOn (Ωl
        β 0) L k (Ωl β) Uρ (Ql β) a) * chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β)
        Uρ (Ql β) a)) * (averageOn univ L k Ω' Q)ᴴ;
      let h := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2
        x.1.1;
      let e := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1))) then (1 :
        ℝ) else 0;
      let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ coverCutoff L N' k M Ω' β.1.1
        β.1.2 y.1.1;
      let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
        fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1)))
        then (1 : ℝ) else 0;
      let P := fun β : D ↦ cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β);
      let T := fun β : D ↦ -((1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω' Uρ Q a *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) + cutoffDiagonal (e
        β) * (cornerGreenSq univ L k Ω' Uρ Q a - Kg β) * cutoffDiagonal (h β) * chartInverse (π β)
        (K' β) * cutoffDiagonal (h β) + ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e'
        β) * K' β, cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) * ((π
        β).toMatrix : Matrix _ _ ℂ));
      let w := fun (t : ℝ) (x y : CornerIndex L k Ω' univ κ) ↦ (Real.sqrt (layerScale L k Ω' y.1.1 ^
        (Fintype.card (Fin 4) + 4)) / Real.sqrt (layerScale L k Ω' x.1.1 ^ (Fintype.card (Fin 4) +
        4)) * Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin
        4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1 y.1.1)).toNNReal;
      let q := (c₁ L 𝔭.rBary 𝔭.εBary) * Real.exp (-((r₁ L 𝔭.rBary 𝔭.εBary) * (((M : ℝ) - 1) / L))) +
        (c₂ L 𝔭.rBary 𝔭.εBary) * ((X L 𝔭.rBary 𝔭.εBary) / M + Real.exp (-((r₂ L 𝔭.rBary 𝔭.εBary) *
        (2 * (M
        : ℝ) / (5 * L) - 2)))) + (c₃ L 𝔭.rBary 𝔭.εBary) * (L : ℝ) ^ 2 / M; q < 1 / 2 ∧ IsUnit
        (cornerGreenSq univ L k Ω'
        Uρ Q a) ∧ HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → D) ↦ walkProd P T ω.2) (Ring.inverse
        (cornerGreenSq univ L k Ω' Uρ Q a)) ∧ ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) →
        (weightedRowNorm (w t) (∑ β,
        (P β).map (‖·‖)) : ℝ) ≤ (c₀ L 𝔭.rBary 𝔭.εBary) ∧ (weightedRowNorm (w t) (∑ β, (T β).map
        (‖·‖)) : ℝ) ≤ q ∧ ∀ n :
        ℕ, (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) : ℝ) ≤ (c₀ L
        𝔭.rBary 𝔭.εBary) * q
        ^ n := by
  classical
  choose! c₀ t₀ ϱc ε₂ c₁ r₁ c₂ X r₂ c₃ ν₁ M₁ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  refine ⟨c₀, t₀, ϱc, ε₂, c₁, r₁, c₂, X, r₂, c₃, ν₁, M₁, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max ((M₁ L rB εB) : ℝ) (max (ϱc L rB
    εB) (((ν₁ L rB εB) : ℝ)))), (ε₂ L rB εB),
    hc2,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hM₁1r := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hM₁1 := Nat.cast_le.1 hM₁1r
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
    hc8, hM₁1, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A N' _ y ϱ Ω hN' hMm hm₁m hmm' hguard hΩ h0 hk0
    hϱ13 hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 (hM₁1.trans hup) hdvd
    hle hM hϱ13 (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13)
    (hϱc1.trans (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A
    ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁' hguard).trans_eq hT) (fun j
    hj ↦ (hpatch j hj).trans_eq hT) F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k))
    k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq` on the leaf's torus,
every guard on the constants discharged** (MultiscaleAveragingFrameSquare:2095, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of choice
with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as stated by
`L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `5 (d L + 2) ≤ 2 M`, `M₁ ≤ M`, `ϱc ≤ ϱ`
from `13 d M L < ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ν₁ L^k ≤ 2 L^p` from
`volumeFloor L y + k ≤ p`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The constants are functions of
`(L, rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the
package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (c₀ t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ) (ν₁ M₁ : ℕ → ℝ → ℝ → ℕ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (M₁ L
        𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁'
      : ℕ) : ℝ) ∧ (ν₁ L 𝔭.rBary 𝔭.εBary) ≤ L ^ 𝔭.m₁' ∧ εᵥ ≤ (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      0 < k →
      13 * Fintype.card (Fin 4) * M * L < ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L 2 p) →
      ∀ (F : (Fin 4 → ℤ) → Finset (List (Fin 4 × Bool))), IsContourChoice F →
      ∀ (U : LevelField (Fin 4) (Fin N) L 2 p) (ε : ℝ), 0 ≤ ε →
      ε ≤ εᵥ →
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' k)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' k) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' k)) ↦
        contourFrameOfTower _ L N' k F
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - k + j)) l))) b z ρ
      ∀ (D : Finset (ℕ × ((Fin 4) → ZMod (towerSize L N' k)))), D = (range (k + 1) ×ˢ univ).filter
        (fun β ↦ β.2 ∈ coverCentres L N' k M Ω' β.1) → ∀ (Ωl : D → ℕ → Finset ((Fin 4) → ZMod
        (towerSize L N' k))), (∀ β n, Ωl β n = Ω' n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A
        β.1.1 n : ZMod (towerSize L N' k))) (2 * patchRadius L M A β.1.1 n)) → ∀ (π : ∀ β,
        CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω' univ κ), (∀ β, π β = (ofInjOn
        Subtype.val univ Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) → ∀ (σ : ∀ β, {x : ((Fin 4) → ZMod (towerSize L N' k)) ×
        κ // x.1 ∈ Ωl β 0} ≃. {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset
        ((Fin 4) → ZMod (towerSize L N' k)))}), (∀ β, σ β = (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).trans (ofInjOn Subtype.val univ
        Subtype.val_injective.injOn).symm) →
      let Q := cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z);
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun b z ↦ Φ (layer k (Ωl β) b) z);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let Kg := fun β : D ↦ averageOn univ L k Ω' Q * (chartInverse (σ β) (multiscaleOperatorOn (Ωl
        β 0) L k (Ωl β) Uρ (Ql β) a) * chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β)
        Uρ (Ql β) a)) * (averageOn univ L k Ω' Q)ᴴ;
      let h := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2
        x.1.1;
      let e := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1))) then (1 :
        ℝ) else 0;
      let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ coverCutoff L N' k M Ω' β.1.1
        β.1.2 y.1.1;
      let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
        fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1)))
        then (1 : ℝ) else 0;
      let P := fun β : D ↦ cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β);
      let T := fun β : D ↦ -((1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω' Uρ Q a *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) + cutoffDiagonal (e
        β) * (cornerGreenSq univ L k Ω' Uρ Q a - Kg β) * cutoffDiagonal (h β) * chartInverse (π β)
        (K' β) * cutoffDiagonal (h β) + ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e'
        β) * K' β, cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) * ((π
        β).toMatrix : Matrix _ _ ℂ));
      let w := fun (t : ℝ) (x y : CornerIndex L k Ω' univ κ) ↦ (Real.sqrt (layerScale L k Ω' y.1.1 ^
        (Fintype.card (Fin 4) + 4)) / Real.sqrt (layerScale L k Ω' x.1.1 ^ (Fintype.card (Fin 4) +
        4)) * Real.exp (t * layerDist (addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin
        4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1 y.1.1)).toNNReal; IsUnit (cornerGreenSq
        univ L k Ω' Uρ Q a) ∧ HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → D) ↦ walkProd P T ω.2)
        (Ring.inverse (cornerGreenSq univ L k Ω' Uρ Q a)) ∧ ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary
        𝔭.εBary) →
        (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ (c₀ L 𝔭.rBary 𝔭.εBary) ∧
        (weightedRowNorm (w t) (∑ β, (T
        β).map (‖·‖)) : ℝ) < 1 / 2 ∧ ∀ n : ℕ, (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D,
        (walkProd P T ω).map (‖·‖)) : ℝ) ≤ (c₀ L 𝔭.rBary 𝔭.εBary) * (1 / 2) ^ n := by
  classical
  choose! c₀ t₀ ϱc ε₂ ν₁ M₁ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_isUnit_hasSum_walkProd_cornerGreenSq h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨c₀, t₀, ϱc, ε₂, ν₁, M₁, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) (max ((M₁ L rB εB) : ℝ) (max (ϱc L rB
    εB) (((ν₁ L rB εB) : ℝ)))), (ε₂ L rB εB),
    hc2,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hM₁1r := (le_max_left _ _).trans ((le_max_right _ _).trans (hD))
  have hM₁1 := Nat.cast_le.1 hM₁1r
  have hϱc1 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hD)))
  have hν1 := Nat.cast_le.1 hν1r
  refine ⟨hc0, hc1, hc2, hM₁1, hϱc1, hν1, hev, hm₁', fun p k m M M₀ A N' _ y
    ϱ Ω hN' hMm hm₁m hmm' hguard hΩ h0 hk0 hϱ13 hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU ↦ ?_⟩
  subst hN' hMm
  intro Ω' Uρ Φ
  have hkp : k ≤ p := by
    have := 𝔭.add_le_of_volumeFloor_add_le hguard
    omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hup : L ^ 𝔭.m₁' ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm₁m
  have hupR : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_le.2 hup
  obtain ⟨hdvd, hle⟩ :=
    pow_dvd_towerSize_sub_and_two_mul_pow_le (L := L) (by omega) (show m + k ≤ p by
      have := 𝔭.add_le_of_volumeFloor_add_le hguard
      omega)
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have hM : 5 * (Fintype.card (Fin 4) * L + 2) ≤ 2 * L ^ m :=
    (Nat.cast_le.1 (hD5.trans hupR)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h5 : 5 ≤ L ^ m := by
    have h' := hM
    simp only [Fintype.card_fin] at h'
    omega
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 hk0 (hM₁1.trans hup) hdvd
    hle hM hϱ13 (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13)
    (hϱc1.trans (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A
    ((𝔭.mul_pow_le_towerSize_of_volumeFloor_add_le (by omega) hν1 hm₁' hguard).trans_eq hT) (fun j
    hj ↦ (hpatch j hj).trans_eq hT) F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k))
    k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin N)) hT L k Ω U hU)
  have hfam : (fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
      (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
        (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) (towerSize L 2 (p - k)) k
        (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) j l)) =
      fun (j : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) j))
        (Fin 4)) ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - k + j)
          (castLink (towerSize L (towerSize L 2 (p - k)) j) (towerSize L 2 (p - k + j)) l)) := by
    funext j l
    exact congrArg _ (finestAverageTower_towerSize_castLink _ 2 (p - k) k p (by omega) U j l)
  rw [hfam] at key
  exact key

end LatticeGauge
