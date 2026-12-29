/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorusJoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameCoercive

/-!
# The coercivity of the `1`-form operator on the leaf's torus, and a joint example

The frame theorem `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_plaquette`
(MultiscaleAveragingFrameCoercive.lean: the background Green decay of the `1`-form operator with
the kernel of a uniformly averaging frame family, its lower bound `K₃` proved) on the torus
`(ℤ/2L^p)⁴` of the leaf `exists_isBalabanRepresentation_ofAt`, at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`, in the form of
`MemberLeafTorusLandau.lean` (BLOCK-SPIN r44): the torus read as the tower of depth `k` over
`N' = 2 L^{p-k}`, the frame of the leaf's tower `finestAverageTower L 𝓜` at the levels `p - k + j`;
every guard on the constants discharged; the volume hypothesis `4 L^k ≤ 2 L^p` of the coercivity
follows from the leaf's level guard (`p ≥ 11 + m' + k`).

* `exists_fun_eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended`: the leaf form with its
  constants as functions of `(L, rBary, εBary)` outside the order of choice (RV342 F1);
* `eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended`: the leaf form (r44's fourth form of
  `MemberLeafTorusLandau.lean` with its premise `K₃` discharged), its corollary;
* the `example`: at the leaf's data on a curved `SU(N)`-field (`k = 1`, `p = volumeFloor L 1 + 1`,
  `M = M₁ = L^{m'₁}`, `ϱ = R₁ = L^{r'₁}`, `ε = εᵥ`, `E = 0`) there are a rate `ν > 0` and `t > 0`
  meeting every hypothesis of the leaf form together, and the conclusion holds there.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **`eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended` with its constants as functions
of `(L, rBary, εBary)` outside the order of choice** (RV342 F1): there are functions
`K₃, c_g, c_K, λ, λ_K, ϱK, εK` of `(L, rBary, εBary)` such that, far enough along the order with
the class constant `εᵥ`, for `L ≥ 2` the values at `(L, 𝔭.rBary, 𝔭.εBary)` satisfy every
conclusion of that leaf form. The constants are thus chosen before every later letter of the order
(`m'₁`, `r'₁`, `εᵥ`, `m'`, the radii `α₁`, `α₀`, …), as the print's "constants dependent on `d`
and `L` only" (T. Bałaban, CMP 99 (1985), 389, Theorem 3.1, p. 397) requires, and a later smallness
against them (for instance `e₀ ≤ K₃⁻¹` for a part `E` of size `O(α₀)`) is derivable at the leaf.
Proof: `choose!` on the frame theorem at the package (`forall_imp_of_eventually_rBary_εBary`), then
the proof of the leaf form at the chosen values. -/
theorem exists_fun_eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended (N : ℕ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ (K₃ c_g c_K lam lamK ϱK εK : ℕ → ℝ → ℝ → ℝ),
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      0 < (K₃ L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (c_g L 𝔭.rBary 𝔭.εBary) ∧ 0 ≤ (c_K L 𝔭.rBary 𝔭.εBary) ∧ 0 <
        (lam L 𝔭.rBary 𝔭.εBary) ∧ 0 < (lamK L 𝔭.rBary 𝔭.εBary) ∧ 1 < (ϱK L 𝔭.rBary 𝔭.εBary) ∧
      0 < (εK L 𝔭.rBary 𝔭.εBary) ∧ (ϱK L 𝔭.rBary 𝔭.εBary) ≤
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
        4) * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card (Fin 4) * L ≤ ϱ → ∀ e₀ t : ℝ, e₀ ≤ (K₃
        L 𝔭.rBary 𝔭.εBary)⁻¹
        → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 → 2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 + 4 *
        Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t + t * (Real.exp (2 * Fintype.card (Fin 4)
        * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) * (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4))
        (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) * Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^
        2 + ((c_g L 𝔭.rBary 𝔭.εBary) * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 * ((c_K L
        𝔭.rBary 𝔭.εBary) * layerSumConst
        (Fintype.card (Fin 4)) L ν) + e₀) ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ / 4 → ∀ E : Matrix ((((Fin 4) →
        ZMod (towerSize L
        N' k)) × (Fin 4)) × κ) ((((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ) ℂ,
        (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦
        (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω')) (fun b : (((Fin 4) →
        ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (fun b : (((Fin 4) →
        ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (diagonal (fun b :
        (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ (layerScale L k Ω' b.1.1 : ℂ)) * E *
        diagonal (fun b : (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ (layerScale L k Ω'
        b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x);
        IsUnit (multiscaleOneFormOperator univ L k Ω' Uρ Q (levelLineSumMatrix univ o L k Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val) ∧ ∀ y z : (Fin 4) → ZMod (towerSize L N' k),
        layerCorner L k Ω' z = z → blockNorm (fun i : BondOn (univ : Finset ((Fin 4) → ZMod
        (towerSize L N' k))) κ ↦ layerCorner L k Ω' i.1.1.1) (fun i : BondOn (univ : Finset ((Fin 4)
        → ZMod (towerSize L N' k))) κ ↦ layerCorner L k Ω' i.1.1.1) (diagonal (fun i : BondOn (univ
        : Finset ((Fin 4) → ZMod (towerSize L N' k))) κ ↦ (((layerScale L k Ω' i.1.1.1)⁻¹ : ℝ) : ℂ))
        * (multiscaleOneFormOperator univ L k Ω' Uρ Q (levelLineSumMatrix univ o L k Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val)⁻¹ * diagonal (fun i : BondOn (univ : Finset ((Fin 4) →
        ZMod (towerSize L N' k))) κ ↦ (((layerScale L k Ω' i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤ 2 * (K₃ L
        𝔭.rBary 𝔭.εBary) *
        Real.exp (2 * Fintype.card (Fin 4) * t) * Real.exp (-(t * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : (Fin 4) ↦ (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k
        Ω' y z)) := by
  classical
  choose! K₃ c_g c_K lam lamK ϱK εK hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_isUnit_and_blockNorm_inv_add_le_of_plaquette h.1 h.2.1 h.2.2.1 hCρ hρ hL ha
  refine ⟨K₃, c_g, c_K, lam, lamK, ϱK, εK, EventuallyChosenAt.of_eventually_le_pow_m₁'
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha) fun L rB εB hpk ↦ ?_⟩
  by_cases hL : 2 ≤ L
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hK₃, hc0, hc1, hc2, hc3, hc4, hc5, HM⟩ := hspec L rB εB hpk this hL
  refine ⟨max (ϱK L rB εB) ((1 + 16 * Fintype.card (Fin 4) * Real.log L / min (lam L rB εB) (lamK L
    rB εB))), (εK L rB εB), hc5,
    fun 𝔭 εᵥ _ hrB hεB hD hm₁' hev _ _ ↦ ?_⟩
  subst hrB hεB
  have hϱK1 := (le_max_left _ _).trans (hD)
  have hνR1 := (le_max_right _ _).trans (hD)
  refine ⟨hK₃, hc0, hc1, hc2, hc3, hc4, hc5, hϱK1, hνR1, hev,
    hm₁', fun p k M N' _ y ϱ Ω hN' hguard hΩ hϱm o ho ho' F hF U ε hε hεv hU ↦ ?_⟩
  subst hN'
  intro Ω' Uρ Φ
  have hkp' := 𝔭.add_le_of_volumeFloor_add_le hguard
  have hkp : k ≤ p := by omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have h2 : 2 ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  have h3 : 3 ≤ L * towerSize L 2 (p - k) :=
    le_trans (by norm_num) (Nat.mul_le_mul hL h2)
  have h4 : 4 * L ^ k ≤ towerSize L (towerSize L 2 (p - k)) k := by
    have hpk : 2 ≤ L ^ (p - k) := hL.trans (Nat.le_self_pow (by omega) L)
    rw [towerSize_eq, towerSize_eq]
    calc 4 * L ^ k = L ^ k * (2 * 2) := by ring
      _ ≤ L ^ k * (L ^ (p - k) * 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 hpk)
  have hΩ' := hΩ.image_castSite hkp hT
  have key := HM (towerSize L 2 (p - k)) k k Ω' hΩ'.isMultiscaleGeometry le_rfl h3 h4 ϱ (hϱK1.trans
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
/-- **`IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_plaquette` on the leaf's
torus, every guard on the constants discharged** (at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`; r44's leaf form of
`IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_oneFormOperator_add_le` with its premise
`K₃` discharged, `K₃` now among the constants and `e₀ ≤ K₃⁻¹`): far enough along the order of
choice with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as
stated by `L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at any cube
side `M` (no hypothesis reads `M`, in particular `M = M₁`), the remaining hypotheses on the leaf's
objects and every `SU(N)`-field `U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ`: the
conclusion of the theorem on the torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`,
`Uρ` the cast data), with the kernel of the leaf's own tower `finestAverageTower L 𝓜` at the
levels `p - k + j`. The volume hypothesis `4 L^k ≤ L^k N'` of the theorem holds since the level
guard gives `p ≥ 11 + m' + k > k` (`BalabanParameters.add_le_of_volumeFloor_add_le`). The
corollary of `exists_fun_eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended` (the
constants as functions of `(L, rBary, εBary)` outside the order, RV342 F1). -/
theorem eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended (N : ℕ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ K₃ c_g c_K lam lamK ϱK εK : ℝ, 0 < K₃ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧
      0 < εK ∧ ϱK ≤
      ((L ^ 𝔭.m₁' : ℕ) : ℝ) ∧ 1 + 16 * Fintype.card (Fin 4) * Real.log L / min lam lamK ≤ ((L ^
      𝔭.m₁' : ℕ) : ℝ) ∧ εᵥ ≤ εK ∧ 𝔭.m₁' ≤ 𝔭.m' ∧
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
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν → 2 * Fintype.card (Fin
        4) * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card (Fin 4) * L ≤ ϱ → ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹
        → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 → 2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 + 4 *
        Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε) * t + t * (Real.exp (2 * Fintype.card (Fin 4)
        * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) * (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4))
        (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) * Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^
        2 + (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 * (c_K * layerSumConst
        (Fintype.card (Fin 4)) L ν) + e₀) ≤ K₃⁻¹ / 4 → ∀ E : Matrix ((((Fin 4) → ZMod (towerSize L
        N' k)) × (Fin 4)) × κ) ((((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ) ℂ,
        (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : (Fin 4) ↦
        (Pi.single μ 1 : (Fin 4) → ZMod (towerSize L N' k)))) (L : ℝ) k Ω')) (fun b : (((Fin 4) →
        ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (fun b : (((Fin 4) →
        ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ layerCorner L k Ω' b.1.1) (diagonal (fun b :
        (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ (layerScale L k Ω' b.1.1 : ℂ)) * E *
        diagonal (fun b : (((Fin 4) → ZMod (towerSize L N' k)) × (Fin 4)) × κ ↦ (layerScale L k Ω'
        b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x);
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
  obtain ⟨K₃, c_g, c_K, lam, lamK, ϱK, εK, H⟩ :=
    exists_fun_eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended N ρ hCρ hρ ha
  exact H.mono fun L 𝔭 _ _ h _ hL ↦ ⟨K₃ L 𝔭.rBary 𝔭.εBary, c_g L 𝔭.rBary 𝔭.εBary, c_K L 𝔭.rBary
    𝔭.εBary, lam L 𝔭.rBary 𝔭.εBary, lamK L 𝔭.rBary 𝔭.εBary, ϱK L 𝔭.rBary 𝔭.εBary, εK L 𝔭.rBary
      𝔭.εBary, h hL⟩

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **Every hypothesis of the leaf form, jointly, at the leaf's data on a curved field, and its
conclusion there** (the JOINT example of ruling 452 for
`eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended`): far enough along the order of choice
with the class constant `εᵥ`, for every `N ≥ 2`, `L ≥ 2` and coupling `a > 0`, the leaf form is
applied at the level `k = 1` with `p = volumeFloor L 1 + 1`, the large cubes `M = M₁ = L^{m'₁}` of
the tower condition (iv), the leaf's separation `ϱ = R₁ = L^{r'₁}`, the domain sequence
`isDomainSequence_univ_cube_empty` (`Ω₁` nonempty and proper), the contour choice
`contourFamily`, the axial order `univ.toList`, `ε = εᵥ`, the one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at `κ₀ = εᵥ` (its
plaquette at the origin in the plane `(0, 1)` is not `1`), `E = 0`, `e₀ = 0`, the rate
`ν = min λ λ_K / 4` (`Multiscale.exists_rate_of_one_add_le`) and `t = min (1/2) (ν/2) (K₃⁻¹/4/X)`:
there `G⁻¹` of the kernel of the leaf's frame is invertible with the decay
`2 K₃ e^{2 d t} e^{-t D}` at a rate `t > 0`. The hypotheses whose satisfiability depends on the
regime, with the facts that give them: `13 d M L < ϱ` and `L^{m'₁} ≤ ϱ` (`r'₁ ≥ m'₁ + 7`,
`eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'`), the rate conditions at `ϱ` (the head conjunct
`1 + 16 d log L / min λ λ_K ≤ L^{m'₁} ≤ L^{r'₁}`), `4 d L ≤ ϱ` (`r'₁ ≥ 8`), the volume
`4 L ≤ 2 L^p` (`p ≥ 12 + m'`), `ε ≤ εK` (`εᵥ ≤ εK` in the head), `ε ≥ 0` (`εᵥ > 0`), the budget
(`t` small), `e₀ = 0 ≤ K₃⁻¹`. -/
example (N : ℕ) (hN : 2 ≤ N) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (K₃ ν t : ℝ) (p N' : ℕ) (_ : NeZero N')
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (U : LevelField (Fin 4) (Fin N) L 2 p),
      0 < K₃ ∧ 0 < ν ∧ 0 < t ∧ towerSize L 2 (p - 1) = N' ∧ p = 𝔭.volumeFloor L 1 + 1 ∧
      IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω ∧ (Ω 1).Nonempty ∧
      (∃ x, x ∉ Ω 1) ∧
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ εᵥ / layerScale L 1 Ω q.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 1)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' 1))
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' 1)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' 1) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 1)) ↦
        contourFrameOfTower _ L N' 1 contourFamily
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - 1 + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - 1 + j)) l))) b z ρ
      let Q := cellKernelMatrix L 1 Ω' (fun c x ↦ Φ (layer 1 Ω' c) x)
      IsUnit (multiscaleOneFormOperator univ L 1 Ω' Uρ Q
          (levelLineSumMatrix univ Finset.univ.toList L 1 Ω' Uρ) a) ∧
      ∀ y z : Fin 4 → ZMod (towerSize L N' 1), layerCorner L 1 Ω' z = z →
        blockNorm (fun i : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 1))) κ ↦
            layerCorner L 1 Ω' i.1.1.1)
          (fun i : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 1))) κ ↦
            layerCorner L 1 Ω' i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 1))) κ ↦
              (((layerScale L 1 Ω' i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L 1 Ω' Uρ Q
              (levelLineSumMatrix univ Finset.univ.toList L 1 Ω' Uρ) a)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 1))) κ ↦
              (((layerScale L 1 Ω' i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * K₃ * Real.exp (2 * Fintype.card (Fin 4) * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
              (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 1)))) (L : ℝ) 1 Ω' y z)) := by
  classical
  refine (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and
    (eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended N ρ hCρ hρ ha)).mono
    fun L 𝔭 εᵥ _ h _ hL ↦ ?_
  obtain ⟨⟨-, hm₁, hr₁, hm', hεᵥ⟩, H⟩ := h
  obtain ⟨K₃, c_g, c_K, lam, lamK, ϱK, εK, hK₃, hcg, hcK, hlam, hlamK, -, -, -, hνR, -, -, HL⟩ :=
    H hL
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  -- the leaf's data (BLOCK-SPIN r43's joint example)
  obtain ⟨p, hp⟩ : ∃ p, p = 𝔭.volumeFloor L 1 + 1 := ⟨_, rfl⟩
  have hguard : 𝔭.volumeFloor L 1 + 1 ≤ p := hp.ge
  have h11 := 𝔭.add_le_of_volumeFloor_add_le hguard
  have h2p : 2 ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦ ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L) = 0)
      else ∅ := ⟨_, rfl⟩
  obtain ⟨U, hU, hne⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L 2 p) h2p (show (0 : Fin 4) < 1 by decide) (L := L) (k := 1)
    (by omega) Ω hεᵥ
  have hX : 0 < L ^ 𝔭.m₁' := pow_pos (by omega) _
  have hXL : 0 < L ^ 𝔭.m₁' * L := Nat.mul_pos hX (by omega)
  have h16 : 16 ≤ L ^ 4 :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ L ^ 4 := Nat.pow_le_pow_left hL 4
  have h64 : 64 ≤ L ^ 6 :=
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ L ^ 6 := Nat.pow_le_pow_left hL 6
  have hpow4 : L ^ 𝔭.m₁' * L * L ^ 4 ≤ L ^ p := by
    rw [← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpow6 : L ^ 𝔭.m₁' * L * L ^ 6 ≤ L ^ 𝔭.r₁' := by
    rw [← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h16' : 16 * (L ^ 𝔭.m₁' * L) ≤ L ^ 𝔭.m₁' * L * L ^ 4 := by
    rw [mul_comm 16]
    exact Nat.mul_le_mul_left _ h16
  have h64' : 64 * (L ^ 𝔭.m₁' * L) ≤ L ^ 𝔭.m₁' * L * L ^ 6 := by
    rw [mul_comm 64]
    exact Nat.mul_le_mul_left _ h64
  have hlt : L ^ 𝔭.m₁' * L < towerSize L 2 p := by
    rw [towerSize_eq]
    omega
  have hΩds : IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω := by
    rw [hΩ]
    exact isDomainSequence_univ_cube_empty (ι := Fin 4) (L := L) (N := 2) (K := p) _ _
  have hΩ1 : (Ω 1).Nonempty := by
    refine ⟨0, ?_⟩
    rw [hΩ]
    simp only [one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and]
    intro μ
    rw [Pi.zero_apply, ZMod.val_zero, Nat.zero_div]
  have hΩ1' : ∃ x, x ∉ Ω 1 := by
    refine ⟨fun _ ↦ ((L ^ 𝔭.m₁' * L : ℕ) : ZMod (towerSize L 2 p)), ?_⟩
    simp only [hΩ, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall]
    refine ⟨0, ?_⟩
    rw [ZMod.val_cast_of_lt hlt, Nat.div_self hXL]
    exact one_ne_zero
  -- the separation, the rate `ν` and `4 d L ≤ ϱ`
  have hϱm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  obtain ⟨ν, hν, hνl, hνK, hθ, hcount⟩ := exists_rate_of_one_add_le (d := Fintype.card (Fin 4))
    (by simp) hL1 hlam hlamK (hνR.trans hϱm)
  have h16L : 16 * L ≤ L ^ 𝔭.r₁' :=
    calc 16 * L ≤ L ^ 4 * L := Nat.mul_le_mul_right L h16
      _ = L ^ 5 := by ring
      _ ≤ L ^ 𝔭.r₁' := Nat.pow_le_pow_right (by omega) (by omega)
  have h4dL : 4 * (Fintype.card (Fin 4) : ℝ) * L ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    have e : 4 * (Fintype.card (Fin 4) : ℝ) * L = ((16 * L : ℕ) : ℝ) := by
      rw [Fintype.card_fin]
      push_cast
      ring
    rw [e]
    exact_mod_cast h16L
  -- the rate `t > 0` of the budget
  have hκν := layerSumConst_nonneg (Fintype.card (Fin 4)) L ν
  have hcν : 0 ≤ Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν) := by
    positivity
  have hm : 0 ≤ a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) :
      ℝ) * Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) := by positivity
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 2 * Fintype.card (Fin 4) * Real.exp 1 +
      4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * εᵥ) +
      Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν) *
        (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
        (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card (Fin 4)) L ν)) + 1 := ⟨_, rfl⟩
  have hρε : 0 ≤ 4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * εᵥ) := by positivity
  have hX0 : 0 < X := by
    rw [hXdef]
    exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (by positivity) hρε)
      (mul_nonneg hcν hm)) one_pos
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min (1 / 2) (min (ν / 2) (K₃⁻¹ / 4 / X)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [htdef]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht1 : t ≤ 1 / 2 := by
    rw [htdef]
    exact min_le_left _ _
  have htν : t ≤ ν / 2 := by
    rw [htdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htX : t * X ≤ K₃⁻¹ / 4 := (le_div_iff₀ hX0).1 (by
    rw [htdef]
    exact (min_le_right _ _).trans (min_le_right _ _))
  have ht2 : t ^ 2 ≤ t := pow_le_of_le_one ht0.le (ht1.trans (by norm_num)) two_ne_zero
  have hB : 2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 ≤
      2 * Fintype.card (Fin 4) * Real.exp 1 * t := mul_le_mul_of_nonneg_left ht2 (by positivity)
  have hXt : t * X = t * (2 * Fintype.card (Fin 4) * Real.exp 1 +
      4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * εᵥ) +
      Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν) *
        (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
        (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card (Fin 4)) L ν)) + 1) := by rw [hXdef]
  have hbud : 2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
      4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * εᵥ) * t +
      t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
        (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
          (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
            (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) + 0) ≤ K₃⁻¹ / 4 := by
    linarith
  -- `E = 0`
  have hz : ∀ y y' : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 1)) 1),
      blockNorm (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 1)) 1)) × Fin 4) × κ ↦
          layerCorner L 1 (fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p)
            (towerSize L (towerSize L 2 (p - 1)) 1))) b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 1)) 1)) × Fin 4) × κ ↦
          layerCorner L 1 (fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p)
            (towerSize L (towerSize L 2 (p - 1)) 1))) b.1.1)
        (0 : Matrix (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 1)) 1)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 1)) 1)) × Fin 4) × κ) ℂ) y y' = 0 :=
    fun y y' ↦ l2_blockNorm_eq_zero_of_apply_eq_zero fun _ _ _ _ ↦ rfl
  have key := HL p 1 (L ^ 𝔭.m₁') (towerSize L 2 (p - 1)) 1 ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω rfl hguard
    hΩds hϱm Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) contourFamily isContourChoice_contourFamily
    U εᵥ hεᵥ.le le_rfl hU ν hν hνl hνK hθ hcount h4dL 0 t (inv_pos.2 hK₃).le ht0.le ht1 htν hbud
    0 (by
      rw [Matrix.mul_zero, Matrix.zero_mul]
      exact l2_blockSchurNorm_le_of_sum_mul_le le_rfl
        (fun y ↦ by simp only [hz, mul_zero, sum_const_zero, le_refl])
        (fun y' ↦ by simp only [hz, mul_zero, sum_const_zero, le_refl]))
  simp only [Matrix.submatrix_zero, Pi.zero_apply, add_zero] at key
  exact ⟨K₃, ν, t, p, towerSize L 2 (p - 1), inferInstance, Ω, U, hK₃, hν, ht0, rfl, hp, hΩds,
    hΩ1, hΩ1', hU, hne, key⟩

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended

/-- info:
'LatticeGauge.exists_fun_eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fun_eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended
