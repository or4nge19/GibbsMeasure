/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorus

/-!
# The averaging-frame bounds and parametrices on the leaf's torus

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
from `L^{m'₁} ≤ 2 A`; `ϱK ≤ ϱ` from `L^{m'₁} ≤ ϱ`; `ε ≤ ε₂`, `ε ≤ εK` from `ε ≤ εᵥ`. Over a
multiscale geometry (no hypothesis of the theorem reads `M`) the cube side is free.

* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le`
  (MultiscaleAveragingFrameBound.lean:68);
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le`
  (MultiscaleAveragingFrameBound.lean:342);
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le`
  (MultiscaleAveragingFrameBound.lean:414);
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le`
  (MultiscaleAveragingFrameBound.lean:799);
* `IsUniformAveragingFrame.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq`
  (MultiscaleAveragingFrameBound.lean:1057);
* `IsUniformAveragingFrame.exists_ringInverse_mul_coverBump_sq_sub_eq`
  (MultiscaleAveragingFrameBound.lean:1202);
* `IsUniformAveragingFrame.exists_norm_cornerGreenSq_apply_le`
  (MultiscaleAveragingFrameParametrix.lean:52);
* `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`
  (MultiscaleAveragingFrameParametrix.lean:132).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open Finset in
open Multiscale Abelian in
open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameBound:68, at the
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
    ∃ (c₁ r₁ t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c₁ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (r₁ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂
        L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (ε₂ L 𝔭.rBary
        𝔭.εBary)
      ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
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
        Subtype.val_injective.injOn).symm) →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x);
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun c x ↦ Φ (layer k (Ωl β) c) x);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let h := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2
        x.1.1;
      let e := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1))) then (1 :
        ℝ) else 0; ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) → (weightedRowNorm (fun x y :
        CornerIndex L k Ω' univ κ ↦
        (Real.sqrt (layerScale L k Ω' y.1.1 ^ (Fintype.card (Fin 4) + 4)) / Real.sqrt (layerScale L
        k Ω' x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.exp (t * layerDist (addCayley (Set.range fun
        μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1
        y.1.1)).toNNReal) (∑ β, ((1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω' Uρ Q a *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map (‖·‖)) : ℝ) ≤
        (c₁ L 𝔭.rBary 𝔭.εBary) * Real.exp (-((r₁ L 𝔭.rBary 𝔭.εBary) * (((M : ℝ) - 1) / L))) := by
  classical
  choose! c₁ r₁ t₀ ϱc ε₂ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  refine ⟨c₁, r₁, t₀, ϱc, ε₂, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) ((ϱc L rB εB)), (ε₂ L rB εB), hc3,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_right _ _).trans (hD)
  refine ⟨hc0, hc1, hc2, hc3, hϱc1, hev, hm₁', fun p k m M M₀ A N' _ y ϱ Ω hN'
    hMm hm₁m hmm' hguard hΩ h0 hϱ13 hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU ↦ ?_⟩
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
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameBound:342, at the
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
    ∃ (c₁ r₁ t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c₁ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (r₁ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂
        L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (ε₂ L 𝔭.rBary
        𝔭.εBary)
      ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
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
        Subtype.val_injective.injOn).symm) →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x);
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun c x ↦ Φ (layer k (Ωl β) c) x);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let h := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ coverCutoff L N' k M Ω' β.1.1 β.1.2
        x.1.1;
      let e := fun (β : D) (x : CornerIndex L k Ω' univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1))) then (1 :
        ℝ) else 0; ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) → (weightedRowNorm (fun x y :
        CornerIndex L k Ω' univ κ ↦
        (Real.sqrt (layerScale L k Ω' y.1.1 ^ (Fintype.card (Fin 4) + 4)) / Real.sqrt (layerScale L
        k Ω' x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.exp (t * layerDist (addCayley (Set.range fun
        μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω' x.1.1
        y.1.1)).toNNReal) (∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω' Uρ Q a *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤ (c₁ L
        𝔭.rBary 𝔭.εBary) *
        Real.exp (-((r₁ L 𝔭.rBary 𝔭.εBary) * (((M : ℝ) - 1) / L))) := by
  classical
  choose! c₁ r₁ t₀ ϱc ε₂ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le h.1 h.2.1 h.2.2.1 hCρ
        hρ hL ha
  refine ⟨c₁, r₁, t₀, ϱc, ε₂, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) ((ϱc L rB εB)), (ε₂ L rB εB), hc3,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_right _ _).trans (hD)
  refine ⟨hc0, hc1, hc2, hc3, hϱc1, hev, hm₁', fun p k m M M₀ A N' _ y ϱ Ω hN'
    hMm hm₁m hmm' hguard hΩ h0 hϱ13 hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU ↦ ?_⟩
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
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameBound:414, at the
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
    ∃ (c₃ t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c₃ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L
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
        Subtype.val_injective.injOn).symm) →
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun c x ↦ Φ (layer k (Ωl β) c) x);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ coverCutoff L N' k M Ω' β.1.1
        β.1.2 y.1.1;
      let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
        fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1)))
        then (1 : ℝ) else 0; ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) → (weightedRowNorm (fun x y
        : CornerIndex L k
        Ω' univ κ ↦ (Real.sqrt (layerScale L k Ω' y.1.1 ^ (Fintype.card (Fin 4) + 4)) / Real.sqrt
        (layerScale L k Ω' x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.exp (t * layerDist (addCayley
        (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k
        Ω' x.1.1 y.1.1)).toNNReal) (∑ β, (((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal
        (e' β) * K' β, cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) * ((π
        β).toMatrix : Matrix _ _ ℂ)).map (‖·‖)) : ℝ) ≤ (c₃ L 𝔭.rBary 𝔭.εBary) * (L : ℝ) ^ 2 / M :=
        by
  classical
  choose! c₃ t₀ ϱc ε₂ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  refine ⟨c₃, t₀, ϱc, ε₂, EventuallyChosenAt.of_eventually_le_pow_m₁'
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
/-- **`IsUniformAveragingFrame.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le` on the leaf's
torus, every guard on the constants discharged** (MultiscaleAveragingFrameBound:799, at the package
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
    ∃ (c₃ t₀ ϱc ε₂ : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c₃ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (t₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L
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
        Subtype.val_injective.injOn).symm) →
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun c x ↦ Φ (layer k (Ωl β) c) x);
      let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) Uρ (Ql β) a;
      let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ coverCutoff L N' k M Ω' β.1.1
        β.1.2 y.1.1;
      let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
        fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N' k))) (2 * (2 * (M * L ^ β.1.1)))
        then (1 : ℝ) else 0; ∀ t : ℝ, 0 ≤ t → t ≤ (t₀ L 𝔭.rBary 𝔭.εBary) → (weightedRowNorm (fun x y
        : CornerIndex L k
        Ω' univ κ ↦ (Real.sqrt (layerScale L k Ω' y.1.1 ^ (Fintype.card (Fin 4) + 4)) / Real.sqrt
        (layerScale L k Ω' x.1.1 ^ (Fintype.card (Fin 4) + 4)) * Real.exp (t * layerDist (addCayley
        (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k
        Ω' x.1.1 y.1.1)).toNNReal) (∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e'
        β) * K' β, cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) * ((π
        β).toMatrix : Matrix _ _ ℂ)) : ℝ) ≤ (c₃ L 𝔭.rBary 𝔭.εBary) * (L : ℝ) ^ 2 / M := by
  classical
  choose! c₃ t₀ ϱc ε₂ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨c₃, t₀, ϱc, ε₂, EventuallyChosenAt.of_eventually_le_pow_m₁'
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
/-- **`IsUniformAveragingFrame.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq` on the leaf's
torus, every guard on the constants discharged** (MultiscaleAveragingFrameBound:1057, at the package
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
`L^{m'₁} ≤ ϱ`, `ϱc ≤ 2 A` from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining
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
    ∃ (ϱc ε₂ : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (ε₂ L
        𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k m M M₀ A N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → M = L ^ m → 𝔭.m₁' ≤ m → m ≤ 𝔭.m' →
      𝔭.volumeFloor L y + k ≤ p → IsDomainSequence L 2 p M ϱ Ω →
      Ω 0 = Finset.univ →
      8 * Fintype.card (Fin 4) * M ≤ ϱ * L →
      ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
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
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x);
      let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun c x ↦ Φ (layer k (Ωl β) c) x);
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
        then (1 : ℝ) else 0; (∀ β, IsUnit (K' β)) ∧ cornerGreenSq univ L k Ω' Uρ Q a * ∑ β,
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) = 1 + ∑ β, (1 -
        cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω' Uρ Q a * cutoffDiagonal (h β) *
        chartInverse (π β) (K' β) * cutoffDiagonal (h β) + ∑ β, cutoffDiagonal (e β) *
        (cornerGreenSq univ L k Ω' Uρ Q a - Kg β) * cutoffDiagonal (h β) * chartInverse (π β) (K' β)
        * cutoffDiagonal (h β) + ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β)
        * K' β, cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) * ((π
        β).toMatrix : Matrix _ _ ℂ) := by
  classical
  choose! ϱc ε₂ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨ϱc, ε₂, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) ((ϱc L rB εB)), (ε₂ L rB εB), hc0,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_right _ _).trans (hD)
  refine ⟨hc0, hϱc1, hev, hm₁', fun p k m M M₀ A N' _ y ϱ Ω hN' hMm hm₁m hmm' hguard hΩ h0
    hϱ8 hϱm hAm hM₀N hM₀L hM₀A hpatch F hF U ε hε hεv hU ↦ ?_⟩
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
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 (by omega) hdvd hle hϱ8
    (hϱc1.trans hϱm) (hϱc1.trans (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A (fun j hj
    ↦ (hpatch j hj).trans_eq hT) F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k)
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
/-- **`IsUniformAveragingFrame.exists_ringInverse_mul_coverBump_sq_sub_eq` on the leaf's torus,
every guard on the constants discharged** (MultiscaleAveragingFrameBound:1202, at the package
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
    ∃ (ϱc ε₂ : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 < (ε₂ L 𝔭.rBary 𝔭.εBary) ∧ (ϱc L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (ε₂ L
        𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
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
        → ZMod (towerSize L N' k)))} ↦ coverBump (6 * (M * L ^ j)) c x.1.1; IsUnit Δ ∧ IsUnit Δl ∧
        Ring.inverse Δ * (cutoffDiagonal χ * cutoffDiagonal χ) - cutoffDiagonal χ * chartInverse σ
        Δl * cutoffDiagonal χ = Ring.inverse Δ * ⁅cutoffDiagonal χ, Δ⁆ * chartInverse σ Δl *
        cutoffDiagonal χ := by
  classical
  choose! ϱc ε₂ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_ringInverse_mul_coverBump_sq_sub_eq h.1 h.2.1 hL ha
  refine ⟨ϱc, ε₂, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max ((5 * (Fintype.card (Fin 4) * L + 2) : ℕ) : ℝ) ((ϱc L rB εB)), (ε₂ L rB εB), hc0,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hD5 := (le_max_left _ _).trans (hD)
  have hϱc1 := (le_max_right _ _).trans (hD)
  refine ⟨hc0, hϱc1, hev, hm₁', fun p k m M M₀ A N' _ y ϱ Ω hN' hMm hm₁m _ hguard hΩ h0 hϱ13
    hAm hM₀N hM₀L hM₀A F hF U ε hε hεv hU ↦ ?_⟩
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
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 (by omega) hϱ13
    (le_of_le_natCast_of_thirteen_mul_lt (hϱc1.trans hupR) (by simp) (by omega) hϱ13) (hϱc1.trans
    (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A F hF (fun l ↦ U (castLink (towerSize L
    (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) ε hε (hεv.trans hev)
    (norm_plaquetteHolonomy_castLink_sub_one_le (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
    hT L k Ω U hU)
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

open Real Finset in
open Multiscale Abelian in
/-- **`IsUniformAveragingFrame.exists_norm_cornerGreenSq_apply_le` on the leaf's torus, every guard
on the constants discharged** (MultiscaleAveragingFrameParametrix:52, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order of choice
with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as stated by
`L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at any cube
side `M` (no hypothesis of the theorem reads `M`), the remaining hypotheses on the leaf's objects
and every `SU(N)`-field `U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion
of the theorem on the torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the
cast data, objects quantified in the conclusion on that torus), with the kernel of the leaf's own
tower `finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `ϱK ≤ ϱ` from `L^{m'₁} ≤ ϱ`, `ε ≤ εK`
from `ε ≤ εᵥ`; the remaining hypotheses read only the leaf's data and letters of the order chosen
after `L`, `rBary`, `εBary`. The multiscale geometry and its separation are those of the cast domain
sequence (`IsDomainSequence.isMultiscaleGeometry`, `IsDomainSequence.separated_of_one_le`, at the
depth `K = k`). The constants are functions of `(L, rBary, εBary)`, chosen before every later letter
of the order (RV342 F1: `choose!` at the package, `forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (cK rK ϱK εK : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (cK L 𝔭.rBary 𝔭.εBary) ∧ 0 < (rK L 𝔭.rBary 𝔭.εBary) ∧ 1 < (ϱK L 𝔭.rBary 𝔭.εBary) ∧ 0 < (εK
        L 𝔭.rBary 𝔭.εBary) ∧ (ϱK L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (εK L 𝔭.rBary
        𝔭.εBary) ∧
      𝔭.m₁' ≤ 𝔭.m' ∧
      ∀ (p k M N' : ℕ) [NeZero N'] (y ϱ : ℝ)
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
      towerSize L 2 (p - k) = N' → 𝔭.volumeFloor L y + k ≤ p →
      IsDomainSequence L 2 p M ϱ Ω →
      ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
      ∀ (o : List (Fin 4)), o.Nodup →
      (∀ μ, μ ∈ o) →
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
      ∀ (S : Finset ((Fin 4) → ZMod (towerSize L N' k))) (i j : CornerIndex L k Ω' S κ),
        ‖cornerGreenSq S L k Ω' Uρ (cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x)) a i j‖ ≤
        (cK L 𝔭.rBary 𝔭.εBary) * (Real.sqrt (layerScale L k Ω' i.1.1 ^ (Fintype.card (Fin 4) + 4)) *
        Real.sqrt
        (layerScale L k Ω' j.1.1 ^ (Fintype.card (Fin 4) + 4))) * Real.exp (-((rK L 𝔭.rBary 𝔭.εBary)
        * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod
        (towerSize L N' k)))) (L : ℝ) k Ω' i.1.1 j.1.1)) := by
  classical
  choose! cK rK ϱK εK hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_norm_cornerGreenSq_apply_le h.1 h.2.1 hL ha
  refine ⟨cK, rK, ϱK, εK, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨(ϱK L rB εB), (εK L rB εB), hc3,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hϱK1 := hD
  refine ⟨hc0, hc1, hc2, hc3, hϱK1, hev, hm₁', fun p k M N' _ y ϱ Ω hN' hguard hΩ
    hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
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
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 (fun j hj1 hjk x
    hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hϱK1.trans hϱm) (by positivity))
    (hΩ'.separated_of_one_le j hj1 hjk x hx y hy)) o ho ho' F hF (fun l ↦ U (castLink (towerSize L
    (towerSize L 2 (p - k)) k) (towerSize L 2 p) l)) ε hε (hεv.trans hev)
    (norm_plaquetteHolonomy_castLink_sub_one_le (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
    hT L k Ω U hU)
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

open Real Finset in
open Multiscale Abelian in
open scoped ComplexOrder in
/-- **`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le` on the
leaf's torus, every guard on the constants discharged** (MultiscaleAveragingFrameParametrix:132, at
the package `eventually_exists_nonneg_isUniformAveragingFrame_extended`): far enough along the order
of choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at `M = L^m`
with `m'₁ ≤ m ≤ m'` (the large cubes `M₁ = L^{m'₁}` of the tower condition (iv) and the cubes
`M = L^{m'}` of the domains), the remaining hypotheses on the leaf's objects and every `SU(N)`-field
`U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the conclusion of the theorem on the
torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data, objects
quantified in the conclusion on that torus), with the kernel of the leaf's own tower
`finestAverageTower L 𝓜` at the levels `p - k + j`. The guards on the theorem's constants are
discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `ϱc ≤ ϱ` from `L^{m'₁} ≤ ϱ`, `ϱc ≤ 2 A`
from `L^{m'₁} ≤ 2 A`, `ϱc ≤ M`, `ε ≤ ε₂` from `ε ≤ εᵥ`; the remaining hypotheses read only the
leaf's data and letters of the order chosen after `L`, `rBary`, `εBary`. The centre `c` is a site of
the leaf's torus on the grid of side `M L^j`, read through `castSite` (`val_castSite_of_eq`). The
constants are functions of `(L, rBary, εBary)`, chosen before every later letter of the order (RV342
F1: `choose!` at the package, `forall_imp_of_eventually_rBary_εBary`). -/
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
      ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ϱ →
      L ^ 𝔭.m₁' ≤ 2 * A →
      M₀ ∣ N' →
      M₀ * L ∣ M →
      M₀ ∣ A →
      ∀ (j : ℕ) (c : Fin 4 → ZMod (towerSize L 2 p)), (∀ ν, M * L ^ j ∣ (c ν).val) →
      2 * patchRadius L M A j 0 ≤ towerSize L 2 p →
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
      ∀ Ωc : ℕ → Finset ((Fin 4) → ZMod (towerSize L N' k)), Ωc = (fun n ↦ Ω' n ∩ torusBox (castSite
        (Fin 4) (towerSize L 2 p) (towerSize L N' k) c - fun _ ↦ (patchRadius L M A j n : ZMod
        (towerSize L N' k))) (2 * patchRadius L M A j n)) → IsUnit (cornerGreenSq (Ωc 0) L k Ωc Uρ
        (cellKernelMatrix L k Ωc (fun c x ↦ Φ (layer k Ωc c) x)) a) ∧ ∀ i i' : CornerIndex L k Ωc
        (Ωc 0) κ, ‖(cornerGreenSq (Ωc 0) L k Ωc Uρ (cellKernelMatrix L k Ωc (fun c x ↦ Φ (layer k Ωc
        c) x)) a)⁻¹ i i'‖ * (Real.sqrt (layerScale L k Ωc i.1.1 ^ (Fintype.card (Fin 4) + 4)) *
        Real.sqrt (layerScale L k Ωc i'.1.1 ^ (Fintype.card (Fin 4) + 4))) ≤ (B₀ L 𝔭.rBary 𝔭.εBary)
        * Real.exp (-((b L 𝔭.rBary 𝔭.εBary) *
        layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) →
        ZMod (towerSize L N' k)))) (L : ℝ) k Ωc i.1.1 i'.1.1)) := by
  classical
  choose! B₀ b ϱc ε₂ hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le h.1 h.2.1 h.2.2.1 hCρ hρ
        hL ha
  refine ⟨B₀, b, ϱc, ε₂, EventuallyChosenAt.of_eventually_le_pow_m₁'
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
  refine ⟨hc0, hc1, hc2, hϱc1, hev, hm₁', fun p k m M M₀ A N' _ y ϱ Ω hN' hMm hm₁m _
    hguard hΩ h0 hϱm hAm hM₀N hM₀L hM₀A j c hc hpj F hF U ε hε hεv hU ↦ ?_⟩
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
  have hΩ0 : Ω' 0 = Finset.univ := by
    simp only [Ω', h0]
    exact image_castSite_univ hT
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k (L ^ m) M₀ A ϱ Ω' hΩ' hΩ0 h3 (hϱc1.trans hϱm) (hϱc1.trans
    (by exact_mod_cast hAm)) (hϱc1.trans hupR) hM₀N hM₀L hM₀A j (castSite (Fin 4) (towerSize L 2 p)
    (towerSize L (towerSize L 2 (p - k)) k) c) (fun ν ↦ val_castSite_of_eq hT c ν ▸ hc ν)
    (hpj.trans_eq hT) F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p - k)) k) (towerSize L
    2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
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
