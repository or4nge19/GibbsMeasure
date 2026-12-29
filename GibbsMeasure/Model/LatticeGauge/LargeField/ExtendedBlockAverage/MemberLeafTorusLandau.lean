/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorus
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandau

/-!
# The Landau projection and the `1`-form Green function on the leaf's torus

The frame theorems of `MultiscaleAveragingFrameLandau.lean` (rs17 (25.5), (25.7) and the
background Green decay of the `1`-form operator, stated for a uniformly averaging frame family)
applied on the torus `(ℤ/2L^p)⁴` of the leaf `exists_isBalabanRepresentation_ofAt`, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended` (its constants chosen from `L`, `rBary`,
`εBary`, before `m'`), one `example` each, in the form of `MemberLeafTorusBound.lean` (BLOCK-SPIN
r43): the torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`castSite`, `castLink`), the
leaf's domain sequence and plaquette class read through the cast, the frame of the tower over `N'`
at the cast field the leaf's tower `finestAverageTower L 𝓜` at the levels `p - k + j`. EVERY guard
on the theorems' constants is discharged (`EventuallyChosenAt.of_eventually_le_pow_m₁'`): `ϱK ≤ ϱ`
from `L^{m'₁} ≤ ϱ` (the leaf's separation `ϱ`, in particular `R₁ = L^{r'₁}`), `ε ≤ εK` from
`ε ≤ εᵥ`. No hypothesis of these theorems reads the cube side `M`, which is free (in particular
`M = M₁ = L^{m'₁}`, ruling 675). The rate `ν` stays a binder with its conditions at the leaf's `ϱ`,
and the head carries `1 + 16 d log L / min λ λ_K ≤ L^{m'₁}`, so that an admissible rate exists at
every separation `ϱ ≥ L^{m'₁}` (`Multiscale.exists_rate_of_one_add_le`; the first `example` below
applies it at the leaf's `ϱ`). In the last example the lower bound with `K₃` stays the premise named
first; its witness at the frame's averaging is
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`
(MultiscaleAveragingFrameCoercive), and the leaf form with it discharged is
`eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended` (MemberLeafTorusCoercive).

* `IsUniformAveragingFrame.exists_blockSchurNorm_landau_le`
  (MultiscaleAveragingFrameLandau.lean:143);
* `IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le`
  (MultiscaleAveragingFrameLandau.lean:284);
* `IsUniformAveragingFrame.exists_blockSchurNorm_scale_oneFormMass_le`
  (MultiscaleAveragingFrameLandau.lean:360);
* `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le`
  (MultiscaleAveragingFrameLandau.lean:452).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **`IsUniformAveragingFrame.exists_blockSchurNorm_landau_le` on the leaf's torus, every guard on
the constants discharged** (MultiscaleAveragingFrameLandau:143, at the package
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
from `ε ≤ εᵥ`, `1 + 16 d log L / min λ λ_K ≤ L^{m'₁}`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The multiscale geometry and its
separation are those of the cast domain sequence (`IsDomainSequence.isMultiscaleGeometry`,
`IsDomainSequence.separated_of_one_le`, at the depth `K = k`). The constants are functions of `(L,
rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the package,
`forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (c_g c₀ c_K lam lamK ϱK εK : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c_g L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (c₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (c_K L 𝔭.rBary 𝔭.εBary) ∧ 0 <
        (lam L 𝔭.rBary 𝔭.εBary) ∧ 0 < (lamK L 𝔭.rBary 𝔭.εBary) ∧ 1 < (ϱK L 𝔭.rBary 𝔭.εBary) ∧ 0
      < (εK L 𝔭.rBary 𝔭.εBary) ∧ (ϱK L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ 1 + 16 *
        Fintype.card (Fin 4) * Real.log L / min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary)
      ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (εK L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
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
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ (lam L 𝔭.rBary 𝔭.εBary) → 4 * ν ≤ (lamK L 𝔭.rBary 𝔭.εBary) → Real.log
        L / (ϱ - 1) ≤ ν → 2 * Fintype.card (Fin
        4) * Real.log L ≤ ν / 2 * (ϱ - 1) → ∀ (S : Finset ((Fin 4) → ZMod (towerSize L N' k))), (∀
        x, layerCorner L k Ω' x ∈ S → x ∈ S) →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x); (blockSchurNorm (expWeight ν
        (layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) →
        ZMod (towerSize L N' k)))) (L : ℝ) k Ω')) (fun b : (((Fin 4) → ZMod (towerSize L N' k)) ×
        (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (fun i : CornerIndex L k Ω' S κ ↦ i.1.1) (diagonal
        (fun b : (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ (layerScale L k Ω' b.1.1 :
        ℂ)) * (torusDiffMatrix Uρ).submatrix id Subtype.val * (multiscaleOperatorOn S L k Ω' Uρ Q
        a)⁻¹ * (averageOn S L k Ω' Q)ᴴ * diagonal fun i : CornerIndex L k Ω' S κ ↦ (Real.sqrt
        (layerScale L k Ω' i.1.1 ^ (Fintype.card (Fin 4) + 4)) : ℂ)⁻¹) : ℝ) ≤ (c_g L 𝔭.rBary
        𝔭.εBary) * L *
        layerSumConst (Fintype.card (Fin 4)) L ν ∧ (blockSchurNorm (expWeight ν (layerDist
        (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod
        (towerSize L N' k)))) (L : ℝ) k Ω')) (fun b : (((Fin 4) → ZMod (towerSize L N' k)) × (Fin
        4)) × κ ↦ layerCorner L k Ω' b.1.1) (fun x : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ //
        x.1 ∈ S} ↦ layerCorner L k Ω' x.1.1) (diagonal (fun b : (((Fin 4) → ZMod (towerSize L N' k))
        × (Fin 4)) × κ ↦ (layerScale L k Ω' b.1.1 : ℂ)⁻¹) * (torusDiffMatrix Uρ).submatrix id
        Subtype.val * (multiscaleOperatorOn S L k Ω' Uρ Q a)⁻¹) : ℝ) ≤ (c_g L 𝔭.rBary 𝔭.εBary) * L *
        layerSumConst
        (Fintype.card (Fin 4)) L ν ∧ (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley
        (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k
        Ω')) (fun x : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ S} ↦ layerCorner L k Ω'
        x.1.1) (fun i : CornerIndex L k Ω' S κ ↦ i.1.1) ((multiscaleOperatorOn S L k Ω' Uρ Q a)⁻¹ *
        (averageOn S L k Ω' Q)ᴴ * diagonal fun i : CornerIndex L k Ω' S κ ↦ (Real.sqrt (layerScale L
        k Ω' i.1.1 ^ (Fintype.card (Fin 4) + 4)) : ℂ)⁻¹) : ℝ) ≤ (c₀ L 𝔭.rBary 𝔭.εBary) * L *
        layerSumConst (Fintype.card
        (Fin 4)) L ν ∧ (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun
        μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω')) (fun i :
        CornerIndex L k Ω' S κ ↦ i.1.1) (fun i : CornerIndex L k Ω' S κ ↦ i.1.1) (diagonal (fun i :
        CornerIndex L k Ω' S κ ↦ (Real.sqrt (layerScale L k Ω' i.1.1 ^ (Fintype.card (Fin 4) + 4)) :
        ℂ)) * (cornerGreenSq S L k Ω' Uρ Q a)⁻¹ * diagonal (fun i : CornerIndex L k Ω' S κ ↦
        (Real.sqrt (layerScale L k Ω' i.1.1 ^ (Fintype.card (Fin 4) + 4)) : ℂ))) : ℝ) ≤ (c_K L
        𝔭.rBary 𝔭.εBary) *
        layerSumConst (Fintype.card (Fin 4)) L ν := by
  classical
  choose! c_g c₀ c_K lam lamK ϱK εK hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_blockSchurNorm_landau_le h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max (ϱK L rB εB) ((1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L rB εB) (lamK L
    rB εB))), (εK L rB εB), hc6,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hϱK1 := (le_max_left _ _).trans (hD)
  have hνR1 := (le_max_right _ _).trans (hD)
  refine ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hϱK1, hνR1, hev, hm₁',
    fun p k M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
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
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 ϱ (hϱK1.trans
    hϱm) hΩ'.separated_of_one_le o ho ho' F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p -
    k)) k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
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

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **`IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le` on the leaf's torus, every
guard on the constants discharged** (MultiscaleAveragingFrameLandau:284, at the package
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
from `ε ≤ εᵥ`, `1 + 16 d log L / min λ λ_K ≤ L^{m'₁}`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The multiscale geometry and its
separation are those of the cast domain sequence (`IsDomainSequence.isMultiscaleGeometry`,
`IsDomainSequence.separated_of_one_le`, at the depth `K = k`). The constants are functions of `(L,
rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the package,
`forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (c_g c₀ c_K lam lamK ϱK εK : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c_g L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (c₀ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (c_K L 𝔭.rBary 𝔭.εBary) ∧ 0 <
        (lam L 𝔭.rBary 𝔭.εBary) ∧ 0 < (lamK L 𝔭.rBary 𝔭.εBary) ∧ 1 < (ϱK L 𝔭.rBary 𝔭.εBary) ∧ 0
      < (εK L 𝔭.rBary 𝔭.εBary) ∧ (ϱK L 𝔭.rBary 𝔭.εBary) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ 1 + 16 *
        Fintype.card (Fin 4) * Real.log L / min (lam L 𝔭.rBary 𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary)
      ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (εK L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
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
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ (lam L 𝔭.rBary 𝔭.εBary) → 4 * ν ≤ (lamK L 𝔭.rBary 𝔭.εBary) → Real.log
        L / (ϱ - 1) ≤ ν → 2 * Fintype.card (Fin
        4) * Real.log L ≤ ν / 2 * (ϱ - 1) → ∀ (S : Finset ((Fin 4) → ZMod (towerSize L N' k))), (∀
        x, layerCorner L k Ω' x ∈ S → x ∈ S) →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x); (blockSchurNorm (expWeight ν
        (layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) →
        ZMod (towerSize L N' k)))) (L : ℝ) k Ω')) (fun b : (((Fin 4) → ZMod (towerSize L N' k)) ×
        (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (fun b : (((Fin 4) → ZMod (towerSize L N' k)) ×
        (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (diagonal (fun b : (((Fin 4) → ZMod (towerSize L N'
        k)) × (Fin 4)) × κ ↦ (layerScale L k Ω' b.1.1 : ℂ)) * (torusDiffMatrix Uρ).submatrix id
        Subtype.val * (1 - multiscaleLandauProjection S L k Ω' Uρ Q a) * ((torusDiffMatrix
        Uρ).submatrix id (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ S} →
        ((Fin 4) → ZMod (towerSize L N' k)) × κ))ᴴ * diagonal (fun b : (((Fin 4) → ZMod (towerSize L
        N' k)) × (Fin 4)) × κ ↦ (layerScale L k Ω' b.1.1 : ℂ))) : ℝ) ≤ ((c_g L 𝔭.rBary 𝔭.εBary) * L
        * layerSumConst
        (Fintype.card (Fin 4)) L ν) ^ 2 * ((c_K L 𝔭.rBary 𝔭.εBary) * layerSumConst (Fintype.card
        (Fin 4)) L ν) ∧
        (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦
        (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω')) (fun x : {x : ((Fin 4)
        → ZMod (towerSize L N' k)) × κ // x.1 ∈ S} ↦ layerCorner L k Ω' x.1.1) (fun x : {x : ((Fin
        4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ S} ↦ layerCorner L k Ω' x.1.1)
        (multiscaleLandauProjection S L k Ω' Uρ Q a) : ℝ) ≤ 1 + ((c₀ L 𝔭.rBary 𝔭.εBary) * L *
        layerSumConst
        (Fintype.card (Fin 4)) L ν) ^ 2 * ((c_K L 𝔭.rBary 𝔭.εBary) * layerSumConst (Fintype.card
        (Fin 4)) L ν) := by
  classical
  choose! c_g c₀ c_K lam lamK ϱK εK hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_blockSchurNorm_landauProjection_le h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max (ϱK L rB εB) ((1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L rB εB) (lamK L
    rB εB))), (εK L rB εB), hc6,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hϱK1 := (le_max_left _ _).trans (hD)
  have hνR1 := (le_max_right _ _).trans (hD)
  refine ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hϱK1, hνR1, hev, hm₁',
    fun p k M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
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
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 ϱ (hϱK1.trans
    hϱm) hΩ'.separated_of_one_le o ho ho' F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p -
    k)) k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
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

/-- **An admissible rate at the leaf's separation** (the rate conditions of the leaf forms below,
jointly): for `L ≥ 2`, rates `λ, λ_K > 0` with `1 + 16 d log L / min λ λ_K ≤ L^{m'₁}` (the conjunct
of the leaf forms' heads) and every separation `ϱ ≥ L^{m'₁}` of a domain sequence of the leaf
(e.g. `R₁ = L^{r'₁}`), some `ν` has `ν > 0`, `4 ν ≤ λ`, `4 ν ≤ λ_K`, `log L / (ϱ - 1) ≤ ν` and the
counting condition at `ν` (`Multiscale.exists_rate_of_one_add_le`, `ν = min λ λ_K / 4`). -/
example {L m : ℕ} (hL : 2 ≤ L) {lam lamK ϱ : ℝ} (hlam : 0 < lam) (hlamK : 0 < lamK)
    (hD : 1 + 16 * Fintype.card (Fin 4) * Real.log L / min lam lamK ≤ ((L ^ m : ℕ) : ℝ))
    (hϱ : ((L ^ m : ℕ) : ℝ) ≤ ϱ) :
    ∃ ν : ℝ, 0 < ν ∧ 4 * ν ≤ lam ∧ 4 * ν ≤ lamK ∧ Real.log L / (ϱ - 1) ≤ ν ∧
      2 * Fintype.card (Fin 4) * Real.log L ≤ ν / 2 * (ϱ - 1) :=
  exists_rate_of_one_add_le (by simp) (by exact_mod_cast hL) hlam hlamK (hD.trans hϱ)

attribute [local instance] instDecidableEqLevelBondRows

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **`IsUniformAveragingFrame.exists_blockSchurNorm_scale_oneFormMass_le` on the leaf's torus,
every guard on the constants discharged** (MultiscaleAveragingFrameLandau:360, at the package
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
from `ε ≤ εᵥ`, `1 + 16 d log L / min λ λ_K ≤ L^{m'₁}`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The multiscale geometry and its
separation are those of the cast domain sequence (`IsDomainSequence.isMultiscaleGeometry`,
`IsDomainSequence.separated_of_one_le`, at the depth `K = k`). The constants are functions of `(L,
rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the package,
`forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (c_g c_K lam lamK ϱK εK : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c_g L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (c_K L 𝔭.rBary 𝔭.εBary) ∧ 0 < (lam L 𝔭.rBary 𝔭.εBary) ∧ 0 <
        (lamK L 𝔭.rBary 𝔭.εBary) ∧ 1 < (ϱK L 𝔭.rBary 𝔭.εBary) ∧ 0 < (εK L 𝔭.rBary 𝔭.εBary) ∧ (ϱK L
        𝔭.rBary 𝔭.εBary) ≤
      ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ 1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L 𝔭.rBary
        𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) ≤ ((L ^
      𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (εK L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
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
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ (lam L 𝔭.rBary 𝔭.εBary) → 4 * ν ≤ (lamK L 𝔭.rBary 𝔭.εBary) → Real.log
        L / (ϱ - 1) ≤ ν → 2 * Fintype.card (Fin
        4) * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card (Fin 4) * L ≤ ϱ → ∀ (E : Matrix ((((Fin
        4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ) ((((Fin 4) → ZMod (towerSize L N' k)) × (Fin
        4)) × κ) ℂ) (e₀ : ℝ), (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley
        (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k
        Ω')) (fun b : (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ layerCorner L k Ω'
        b.1.1) (fun b : (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ layerCorner L k Ω'
        b.1.1) (diagonal (fun b : (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ (layerScale
        L k Ω' b.1.1 : ℂ)) * E * diagonal (fun b : (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) ×
        κ ↦ (layerScale L k Ω' b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x); (blockSchurNorm (expWeight ν
        (layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) →
        ZMod (towerSize L N' k)))) (L : ℝ) k Ω')) (fun b : (((Fin 4) → ZMod (towerSize L N' k)) ×
        (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (fun b : (((Fin 4) → ZMod (towerSize L N' k)) ×
        (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (diagonal (fun b : (((Fin 4) → ZMod (towerSize L N'
        k)) × (Fin 4)) × κ ↦ (layerScale L k Ω' b.1.1 : ℂ)) * ((levelLineSumMatrix univ o L k Ω'
        Uρ)ᴴ * diagonal (fun r : LevelBond univ L k Ω' × κ ↦ ((levelBondWeight (Fintype.card (Fin
        4)) L r.1.1.1.1 a : ℝ) : ℂ)) * levelLineSumMatrix univ o L k Ω' Uρ - (torusDiffMatrix
        Uρ).submatrix id (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ
        : Finset ((Fin 4) → ZMod (towerSize L N' k)))} → ((Fin 4) → ZMod (towerSize L N' k)) × κ) *
        (1 - multiscaleLandauProjection univ L k Ω' Uρ Q a) * ((torusDiffMatrix Uρ).submatrix id
        (Subtype.val : {x : ((Fin 4) → ZMod (towerSize L N' k)) × κ // x.1 ∈ (univ : Finset ((Fin 4)
        → ZMod (towerSize L N' k)))} → ((Fin 4) → ZMod (towerSize L N' k)) × κ))ᴴ + E) * diagonal
        (fun b : (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ (layerScale L k Ω' b.1.1 :
        ℂ))) : ℝ) ≤ a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) :
        ℝ) * Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 + ((c_g L 𝔭.rBary 𝔭.εBary) * L *
        layerSumConst
        (Fintype.card (Fin 4)) L ν) ^ 2 * ((c_K L 𝔭.rBary 𝔭.εBary) * layerSumConst (Fintype.card
        (Fin 4)) L ν) + e₀ := by
  classical
  choose! c_g c_K lam lamK ϱK εK hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_blockSchurNorm_scale_oneFormMass_le h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨c_g, c_K, lam, lamK, ϱK, εK, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max (ϱK L rB εB) ((1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L rB εB) (lamK L
    rB εB))), (εK L rB εB), hc5,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hϱK1 := (le_max_left _ _).trans (hD)
  have hνR1 := (le_max_right _ _).trans (hD)
  refine ⟨hc0, hc1, hc2, hc3, hc4, hc5, hϱK1, hνR1, hev, hm₁', fun p k
    M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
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
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 ϱ (hϱK1.trans
    hϱm) hΩ'.separated_of_one_le o ho ho' F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p -
    k)) k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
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

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **`IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le` on the leaf's
torus, every guard on the constants discharged** (MultiscaleAveragingFrameLandau:452, at the package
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
from `ε ≤ εᵥ`, `1 + 16 d log L / min λ λ_K ≤ L^{m'₁}`; the remaining hypotheses read only the leaf's
data and letters of the order chosen after `L`, `rBary`, `εBary`. The multiscale geometry and its
separation are those of the cast domain sequence (`IsDomainSequence.isMultiscaleGeometry`,
`IsDomainSequence.separated_of_one_le`, at the depth `K = k`). The constants are functions of `(L,
rBary, εBary)`, chosen before every later letter of the order (RV342 F1: `choose!` at the package,
`forall_imp_of_eventually_rBary_εBary`). -/
example (N : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (c_g c_K lam lamK ϱK εK : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 ≤ (c_g L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (c_K L 𝔭.rBary 𝔭.εBary) ∧ 0 < (lam L 𝔭.rBary 𝔭.εBary) ∧ 0 <
        (lamK L 𝔭.rBary 𝔭.εBary) ∧ 1 < (ϱK L 𝔭.rBary 𝔭.εBary) ∧ 0 < (εK L 𝔭.rBary 𝔭.εBary) ∧ (ϱK L
        𝔭.rBary 𝔭.εBary) ≤
      ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ 1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L 𝔭.rBary
        𝔭.εBary) (lamK L 𝔭.rBary 𝔭.εBary) ≤ ((L ^
      𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ (εK L 𝔭.rBary 𝔭.εBary) ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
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
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ (lam L 𝔭.rBary 𝔭.εBary) → 4 * ν ≤ (lamK L 𝔭.rBary 𝔭.εBary) → Real.log
        L / (ϱ - 1) ≤ ν → 2 * Fintype.card (Fin
        4) * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card (Fin 4) * L ≤ ϱ → ∀ K₃ e₀ t : ℝ, 0 < K₃
        → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 → 2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 + 4 *
        Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t + t * (Real.exp (2 * Fintype.card (Fin 4)
        * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) * (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4))
        (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) * Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^
        2 + ((c_g L 𝔭.rBary 𝔭.εBary) * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 * ((c_K L
        𝔭.rBary 𝔭.εBary) * layerSumConst
        (Fintype.card (Fin 4)) L ν) + e₀) ≤ K₃⁻¹ / 4 → ∀ E : Matrix ((((Fin 4) → ZMod (towerSize L
        N' k)) × (Fin 4)) × κ) ((((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ) ℂ,
        (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦
        (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω')) (fun b : (((Fin 4) →
        ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (fun b : (((Fin 4) →
        ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (diagonal (fun b :
        (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ (layerScale L k Ω' b.1.1 : ℂ)) * E *
        diagonal (fun b : (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ (layerScale L k Ω'
        b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x); (∀ v : BondOn (univ : Finset
        ((Fin 4) → ZMod (towerSize L N' k))) κ → ℂ, ∑ i, (layerScale L k Ω' i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^
        2 ≤ K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω' Uρ Q
        (levelLineSumMatrix univ o L k Ω' Uρ) a + E.submatrix Subtype.val Subtype.val) *ᵥ v))) →
        IsUnit (multiscaleOneFormOperator univ L k Ω' Uρ Q (levelLineSumMatrix univ o L k Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val) ∧ ∀ y z : (Fin 4) → ZMod (towerSize L N' k),
        layerCorner L k Ω' z = z → blockNorm (fun i : BondOn (univ : Finset ((Fin 4) → ZMod
        (towerSize L N' k))) κ ↦ layerCorner L k Ω' i.1.1.1) (fun i : BondOn (univ : Finset ((Fin 4)
        → ZMod (towerSize L N' k))) κ ↦ layerCorner L k Ω' i.1.1.1) (diagonal (fun i : BondOn (univ
        : Finset ((Fin 4) → ZMod (towerSize L N' k))) κ ↦ (((layerScale L k Ω' i.1.1.1)⁻¹ : ℝ) : ℂ))
        * (multiscaleOneFormOperator univ L k Ω' Uρ Q (levelLineSumMatrix univ o L k Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val)⁻¹ * diagonal (fun i : BondOn (univ : Finset ((Fin 4) →
        ZMod (towerSize L N' k))) κ ↦ (((layerScale L k Ω' i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤ 2 * K₃ *
        Real.exp (2 * Fintype.card (Fin 4) * t) * Real.exp (-(t * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k
        Ω' y z)) := by
  classical
  choose! c_g c_K lam lamK ϱK εK hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le h.1 h.2.1 h.2.2.1 hCρ hρ hL
        ha
  refine ⟨c_g, c_K, lam, lamK, ϱK, εK, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max (ϱK L rB εB) ((1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L rB εB) (lamK L
    rB εB))), (εK L rB εB), hc5,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hϱK1 := (le_max_left _ _).trans (hD)
  have hνR1 := (le_max_right _ _).trans (hD)
  refine ⟨hc0, hc1, hc2, hc3, hc4, hc5, hϱK1, hνR1, hev, hm₁', fun p k
    M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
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
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 ϱ (hϱK1.trans
    hϱm) hΩ'.separated_of_one_le o ho ho' F hF (fun l ↦ U (castLink (towerSize L (towerSize L 2 (p -
    k)) k) (towerSize L 2 p) l)) ε hε (hεv.trans hev) (norm_plaquetteHolonomy_castLink_sub_one_le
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
