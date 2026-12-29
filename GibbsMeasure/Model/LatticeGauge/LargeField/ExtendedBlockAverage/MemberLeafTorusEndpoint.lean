/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorusJoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameEndpoint
public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Distance
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurDiagonal
public
import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLeafTorusCoercive

/-!
# The `L²` gradient endpoints of the `1`-form Green operator on the leaf's torus

The frame theorem `IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le_of_plaquette`
(MultiscaleAveragingFrameEndpoint.lean: entries 2, 3, 5 of (3.46), printed in `L²` norms, p. 398,
of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, reductions by setting only, for the operator
with the kernel of a uniformly averaging frame family and the covariant line sums, every premise
discharged) on the torus `(ℤ/2L^p)⁴` of the leaf `exists_isBalabanRepresentation_ofAt`, at the
package `eventually_exists_nonneg_isUniformAveragingFrame_extended`, in the form of
`MemberLeafTorusCoercive.lean` (BLOCK-SPIN r45): the torus read as the tower of depth `k` over
`N' = 2 L^{p-k}`, the frame of the leaf's tower `finestAverageTower L 𝓜` at the levels `p - k + j`;
every guard on the constants discharged. AGAINST THE PRINT, FIRST: the torus in the place of `Ω₀`
with Dirichlet conditions, the plaquettes only in the place of (3.35), the line sums the covariant
model (ANOTHER OBJECT than the print's `Q_j(U)` of (3.15)).

* `exists_fun_eventuallyChosenAt_endpoints_inv_add_le_extended`: the leaf form with its constants
  as functions of `(L, rBary, εBary)` outside the order of choice (RV342 F1);
* `eventuallyChosenAt_endpoints_inv_add_le_extended`: the leaf form, its corollary;
* the `example`: at the leaf's data on a curved `SU(N)`-field (`k = 1`, `p = volumeFloor L 1 + 1`,
  `M = M₁ = L^{m'₁}`, `ϱ = R₁ = L^{r'₁}`, `ε = εᵥ`, `E = 0`) there are a rate `ν > 0`, `t > 0` and a
  constant `B` with every hypothesis of the leaf form met together, and the three endpoint bounds
  hold there;
* `isDomainSequence_univ_cube_cube`, `lt_towerSize_of_add_four_le` and the second `example` (RV342
  F6): the joint example at depth `k = 2` with `Ω₂` nonempty and `Ω₁` proper (the separation of the
  domain sequence at `j = 1` exercised), a nonzero Hermitian `E` with one diagonal entry and
  `0 < 𝒩_ν(S E S) = e₀ = K₃⁻¹`, at the leaf form with its constants as functions of
  `(L, rBary, εBary)`, and the constant `b_t` of the bounds displayed;
* the third `example` (RV342 F6 for the coercive form): the joint example of
  `exists_fun_eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended`
  (`MemberLeafTorusCoercive.lean`, imported for it; its one-line `public import` would exceed the
  line bar, so `public` and `import` stand on two lines) at the same depth-two data with the same
  nonzero Hermitian `E`: `T` invertible and its inverse decaying with the function `K₃` of the
  theorem.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **`eventuallyChosenAt_endpoints_inv_add_le_extended` with its constants as functions of
`(L, rBary, εBary)` outside the order of choice** (RV342 F1): there are functions
`K₃, c_g, c_K, λ, λ_K, ϱK, εK` of `(L, rBary, εBary)` such that, far enough along the order with
the class constant `εᵥ`, for `L ≥ 2` the values at `(L, 𝔭.rBary, 𝔭.εBary)` satisfy every
conclusion of that leaf form (the three weighted `L²` endpoint bounds, entries 2, 3, 5 of CMP 99b
(3.46), p. 398, Theorem 3.3, p. 399, reductions by setting only). The constants are thus chosen
before every later letter of the order (`m'₁`, `r'₁`, `εᵥ`, `m'`, the radii `α₁`, `α₀`, …), and
a later smallness against them (for instance `e₀ ≤ K₃⁻¹` for a part `E` of size `O(α₀)`) is
derivable at the leaf. Proof: `choose!` on the frame theorem at the
package (`forall_imp_of_eventually_rBary_εBary`), then the proof of the leaf form at the chosen
values. -/
theorem exists_fun_eventuallyChosenAt_endpoints_inv_add_le_extended (N : ℕ) {κ : Type*}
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
        b.1.1 : ℂ))) : ℝ) ≤ e₀ → E.IsHermitian →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x)
      let bt : ℝ := √(1 + (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4))
            (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
            ((c_g L 𝔭.rBary 𝔭.εBary) * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
              ((c_K L 𝔭.rBary 𝔭.εBary) * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀ +
          Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε)) / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) +
        √(Fintype.card (Fin 4)) * Real.exp 1 * t / √((K₃ L 𝔭.rBary 𝔭.εBary)⁻¹)
      let D := of fun (r : Fin 4 × (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ))
          (b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ↦
        if r.1 = b.1.2 then torusDiffMatrix Uρ r.2 (b.1.1, b.2) else 0
      let Dv := D.submatrix id
        (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ →
          ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ)
      let T := multiscaleOneFormOperator univ L k Ω' Uρ Q (levelLineSumMatrix univ o L k Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' k))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ → ℂ)
          (J : Fin 4 × (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω' Fs hFs r.2.1.1) →
        ‖star J ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ 2 * bt / √((K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω' i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' k))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (g : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ → ℂ)
          (J : Fin 4 × (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) → ℂ),
        (∀ r, J r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω' Fs hFs i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J))‖ ≤ 2 * bt / √((K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) * Real.exp (-D₀) *
          (√(∑ i, layerScale L k Ω' i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' k))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (J₁ J₂ : Fin 4 × (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) → ℂ),
        (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω' Fs hFs r.2.1.1) →
        ‖star J₁ ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J₂)))‖ ≤ 2 * bt ^ 2 * Real.exp (-D₀) *
          (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2))) := by
  classical
  choose! K₃ c_g c_K lam lamK ϱK εK hspec using forall_imp_of_eventually_rBary_εBary
    (eventually_exists_nonneg_isUniformAveragingFrame_extended N ρ hCρ hρ ha)
    fun L _ _ hpk (_ : NeZero L) (hL : 2 ≤ L) ↦
      (hpk hL).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦
        h.2.2.2.exists_endpoints_inv_oneFormOperator_add_le_of_plaquette h.1 h.2.1 h.2.2.1 hCρ hρ hL
        ha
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
/-- **`IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le_of_plaquette` on the
leaf's torus, every guard on the constants discharged** (at the package
`eventually_exists_nonneg_isUniformAveragingFrame_extended`, in the form of
`eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended`): far enough along the order of choice
with the class constant `εᵥ`, for `L ≥ 2`, with the constants of the theorem (bounded as stated by
`L^{m'₁}`, the smallness above `εᵥ`), for every level `k` read by the leaf
(`volumeFloor L y + k ≤ p`), every domain sequence `Ω` of the leaf's torus `(ℤ/2L^p)⁴` at any cube
side `M` (no hypothesis reads `M`, in particular `M = M₁`), the remaining hypotheses on the leaf's
objects, every `SU(N)`-field `U` of the leaf's torus in the plaquette class at `ε ≤ εᵥ` and every
Hermitian `E` with `𝒩_ν(S E S) ≤ e₀ ≤ K₃⁻¹`: the three weighted `L²` endpoint bounds of the theorem
on the torus read as the tower of depth `k` over `N' = 2 L^{p-k}` (`Ω'`, `Uρ` the cast data), with
the kernel of the leaf's own tower `finestAverageTower L 𝓜` at the levels `p - k + j`. The volume
hypothesis `4 L^k ≤ L^k N'` holds since the level guard gives `p ≥ 11 + m' + k > k`. The corollary
of `exists_fun_eventuallyChosenAt_endpoints_inv_add_le_extended` (the constants as functions of
`(L, rBary, εBary)` outside the order, RV342 F1). -/
theorem eventuallyChosenAt_endpoints_inv_add_le_extended (N : ℕ) {κ : Type*}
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
        b.1.1 : ℂ))) : ℝ) ≤ e₀ → E.IsHermitian →
      let Q := cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x)
      let bt : ℝ := √(1 + (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4))
            (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
            (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
              (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) + e₀ +
          Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * ε)) / K₃⁻¹) +
        √(Fintype.card (Fin 4)) * Real.exp 1 * t / √(K₃⁻¹)
      let D := of fun (r : Fin 4 × (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ))
          (b : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ↦
        if r.1 = b.1.2 then torusDiffMatrix Uρ r.2 (b.1.1, b.2) else 0
      let Dv := D.submatrix id
        (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ →
          ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ)
      let T := multiscaleOneFormOperator univ L k Ω' Uρ Q (levelLineSumMatrix univ o L k Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' k))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ → ℂ)
          (J : Fin 4 × (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω' Fs hFs r.2.1.1) →
        ‖star J ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ 2 * bt / √(K₃⁻¹) * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω' i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' k))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (g : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' k))) κ → ℂ)
          (J : Fin 4 × (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) → ℂ),
        (∀ r, J r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω' Fs hFs i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J))‖ ≤ 2 * bt / √(K₃⁻¹) * Real.exp (-D₀) *
          (√(∑ i, layerScale L k Ω' i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' k))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (J₁ J₂ : Fin 4 × (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) → ℂ),
        (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω' Fs hFs r.2.1.1) →
        ‖star J₁ ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J₂)))‖ ≤ 2 * bt ^ 2 * Real.exp (-D₀) *
          (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2))) := by
  obtain ⟨K₃, c_g, c_K, lam, lamK, ϱK, εK, H⟩ :=
    exists_fun_eventuallyChosenAt_endpoints_inv_add_le_extended N ρ hCρ hρ ha
  exact H.mono fun L 𝔭 _ _ h _ hL ↦ ⟨K₃ L 𝔭.rBary 𝔭.εBary, c_g L 𝔭.rBary 𝔭.εBary, c_K L 𝔭.rBary
    𝔭.εBary, lam L 𝔭.rBary 𝔭.εBary, lamK L 𝔭.rBary 𝔭.εBary, ϱK L 𝔭.rBary 𝔭.εBary, εK L 𝔭.rBary
      𝔭.εBary, h hL⟩

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **Every hypothesis of the leaf form, jointly, at the leaf's data on a curved field, and its
conclusion there** (the JOINT example of ruling 452 for
`eventuallyChosenAt_endpoints_inv_add_le_extended`, on the data of the joint example of
`MemberLeafTorusCoercive.lean`): far enough along the order of choice with the class constant `εᵥ`,
for every `N ≥ 2`, `L ≥ 2` and coupling `a > 0`, the leaf form is applied at the level `k = 1` with
`p = volumeFloor L 1 + 1`, the large cubes `M = M₁ = L^{m'₁}` of the tower condition (iv), the
leaf's separation `ϱ = R₁ = L^{r'₁}`, the domain sequence `isDomainSequence_univ_cube_empty` (`Ω₁`
nonempty and proper), the contour choice `contourFamily`, the axial order `univ.toList`, `ε = εᵥ`,
the one-link `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at `κ₀ = εᵥ` (its
plaquette at the origin in the plane `(0, 1)` is not `1`), `E = 0` (Hermitian), `e₀ = 0`, the rate
`ν = min λ λ_K / 4` (`Multiscale.exists_rate_of_one_add_le`) and `t = min (1/2) (ν/2) (K₃⁻¹/4/X)`:
there the three weighted `L²` endpoint bounds of `G = (G⁻¹)⁻¹` of the kernel of the leaf's frame
hold with a constant `B` at a rate `t > 0`. The hypotheses whose satisfiability depends on the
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
      ∃ (K₃ ν t B : ℝ) (p N' : ℕ) (_ : NeZero N')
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
      let D := of fun (r : Fin 4 × (((Fin 4 → ZMod (towerSize L N' 1)) × Fin 4) × κ))
          (b : ((Fin 4 → ZMod (towerSize L N' 1)) × Fin 4) × κ) ↦
        if r.1 = b.1.2 then torusDiffMatrix Uρ r.2 (b.1.1, b.2) else 0
      let Dv := D.submatrix id
        (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 1))) κ →
          ((Fin 4 → ZMod (towerSize L N' 1)) × Fin 4) × κ)
      let T := multiscaleOneFormOperator univ L 1 Ω' Uρ Q
        (levelLineSumMatrix univ Finset.univ.toList L 1 Ω' Uρ) a
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' 1))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 1))) κ → ℂ)
          (J : Fin 4 × (((Fin 4 → ZMod (towerSize L N' 1)) × Fin 4) × κ) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L 1 Ω' Fs hFs r.2.1.1) →
        ‖star J ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ 2 * B / √(K₃⁻¹) * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L 1 Ω' i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' 1))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (g : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 1))) κ → ℂ)
          (J : Fin 4 × (((Fin 4 → ZMod (towerSize L N' 1)) × Fin 4) × κ) → ℂ),
        (∀ r, J r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L 1 Ω' Fs hFs i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J))‖ ≤ 2 * B / √(K₃⁻¹) * Real.exp (-D₀) *
          (√(∑ i, layerScale L 1 Ω' i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' 1))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (J₁ J₂ : Fin 4 × (((Fin 4 → ZMod (towerSize L N' 1)) × Fin 4) × κ) → ℂ),
        (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L 1 Ω' Fs hFs r.2.1.1) →
        ‖star J₁ ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J₂)))‖ ≤ 2 * B ^ 2 * Real.exp (-D₀) *
          (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2))) := by
  classical
  refine (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and
    (eventuallyChosenAt_endpoints_inv_add_le_extended N ρ hCρ hρ ha)).mono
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
        (fun y' ↦ by simp only [hz, mul_zero, sum_const_zero, le_refl])) Matrix.isHermitian_zero
  simp only [Matrix.submatrix_zero, Pi.zero_apply, add_zero] at key
  exact ⟨K₃, ν, t, _, p, towerSize L 2 (p - 1), inferInstance, Ω, U, hK₃, hν, ht0, rfl, hp, hΩds,
    hΩ1, hΩ1', hU, hne, key⟩

open Finset in
/-- **The whole torus, a cube with a margin, a cube of the next scale, then nothing, is a domain
sequence** at every separation `ϱ ≤ A` (`M ≥ 1`): `Ω₀` the torus,
`Ω₁ = {x | ∀ μ, x_μ < ((A + 1) L + A) M L}` (a union of cubes of side `M L`),
`Ω₂ = {x | ∀ μ, A M L² ≤ x_μ < (A + 1) M L²}` (one cube of side `M L²`), `Ω_j = ∅` for `j ≥ 3`.
The separation at `j = 1`: a site outside `Ω₁` has a coordinate at least `((A + 1) L + A) M L`, a
site of `Ω₂` has every coordinate in `[A M L², (A + 1) M L²)`, so their periodic distance in that
coordinate exceeds `A M L ≥ ϱ L` on one side and `A M L² ≥ ϱ L` on the other. -/
theorem isDomainSequence_univ_cube_cube {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
    [NeZero L] [NeZero N] (M A : ℕ) (hM : 1 ≤ M) {ϱ : ℝ} (hϱ : ϱ ≤ A)
    [DecidablePred fun x : ι → ZMod (towerSize L N K) ↦
      ∀ μ, (x μ).val / (M * L) < (A + 1) * L + A]
    [DecidablePred fun x : ι → ZMod (towerSize L N K) ↦ ∀ μ, (x μ).val / (M * L ^ 2) = A] :
    IsDomainSequence L N K M ϱ (fun j ↦ if j = 0 then univ else if j = 1 then
      univ.filter (fun x : ι → ZMod (towerSize L N K) ↦
        ∀ μ, (x μ).val / (M * L) < (A + 1) * L + A)
      else if j = 2 then
        univ.filter (fun x : ι → ZMod (towerSize L N K) ↦ ∀ μ, (x μ).val / (M * L ^ 2) = A)
      else ∅) where
  antitone j _ := by
    rcases j with _ | _ | j
    · simp
    · intro x hx
      simp only [zero_add, Nat.reduceAdd, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1),
        ↓reduceIte, mem_filter, mem_univ,
        true_and, one_ne_zero] at hx ⊢
      intro μ
      have hML : 0 < M * L := Nat.mul_pos (by omega) (Nat.pos_of_neZero L)
      have h1 : (x μ).val < (A + 1) * (M * L ^ 2) := by
        have := Nat.lt_mul_div_succ (x μ).val (Nat.mul_pos (by omega) (pow_pos
          (Nat.pos_of_neZero L) 2) : 0 < M * L ^ 2)
        rw [hx μ] at this
        linarith
      have h2 : (x μ).val / (M * L) < (A + 1) * L := by
        rw [Nat.div_lt_iff_lt_mul hML]
        calc (x μ).val < (A + 1) * (M * L ^ 2) := h1
          _ = (A + 1) * L * (M * L) := by ring
      omega
    · intro x hx
      simp at hx
  cubes j _ x y hxy hx := by
    rcases j with _ | _ | _ | j
    · simp
    · simp only [zero_add, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and,
        pow_one] at hx hxy ⊢
      intro μ
      rw [← hxy μ]
      exact hx μ
    · simp only [zero_add, Nat.reduceAdd, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1),
        ↓reduceIte, mem_filter, mem_univ,
        true_and] at hx hxy ⊢
      intro μ
      rw [← hxy μ]
      exact hx μ
    · simp at hx
  separated j _ x hx y hy := by
    rcases j with _ | _ | j
    · simp at hx
    · simp only [zero_add, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall,
        not_lt, Nat.reduceAdd, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1)] at hx hy
      obtain ⟨μ, hμ⟩ := hx
      have hML : 0 < M * L := Nat.mul_pos (by omega) (Nat.pos_of_neZero L)
      have hML2 : 0 < M * L ^ 2 := Nat.mul_pos (by omega) (pow_pos (Nat.pos_of_neZero L) 2)
      have hx1 : ((A + 1) * L + A) * (M * L) ≤ (x μ).val := (Nat.le_div_iff_mul_le hML).1 hμ
      have hy1 : A * (M * L ^ 2) ≤ (y μ).val := by
        have := Nat.div_mul_le_self (y μ).val (M * L ^ 2)
        rw [hy μ] at this
        exact this
      have hy2 : (y μ).val < (A + 1) * (M * L ^ 2) := by
        have := Nat.lt_mul_div_succ (y μ).val hML2
        rw [hy μ] at this
        linarith
      have hyx : (y μ).val ≤ (x μ).val := by nlinarith
      have hv := ZMod.val_sub hyx
      have hxlt := ZMod.val_lt (x μ)
      have hmin := ZMod.valMinAbs_natAbs_eq_min (x μ - y μ)
      rw [hv] at hmin
      have hA1 : A * L + 1 ≤ (x μ).val - (y μ).val := by
        have : A * L ≤ A * (M * L) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left L (by omega))
        have e : ((A + 1) * L + A) * (M * L) = (A + 1) * (M * L ^ 2) + A * (M * L) := by ring
        omega
      have hA2 : A * L + 1 ≤ towerSize L N K - ((x μ).val - (y μ).val) := by
        have : A * L ≤ A * (M * L ^ 2) := Nat.mul_le_mul_left _ (by
          calc L ≤ L * L := Nat.le_mul_of_pos_left L (Nat.pos_of_neZero L)
            _ = 1 * L ^ 2 := by ring
            _ ≤ M * L ^ 2 := Nat.mul_le_mul_right _ hM)
        omega
      have hcoord : A * L + 1 ≤ (x μ - y μ).valMinAbs.natAbs := by
        rw [hmin]
        exact le_min hA1 hA2
      have hsum : (((x μ - y μ).valMinAbs.natAbs : ℕ) : ℝ) ≤ torusDist x y :=
        single_le_sum (f := fun ν ↦ (((x ν - y ν).valMinAbs.natAbs : ℕ) : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ μ)
      rw [Multiscale.torusDist_eq_dist] at hsum
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have h3 : ϱ * (L : ℝ) ^ (0 + 1) ≤ (A : ℝ) * L := by
        rw [zero_add, pow_one]
        exact mul_le_mul_of_nonneg_right hϱ hL0
      have h4 : ((A * L + 1 : ℕ) : ℝ) ≤ (((x μ - y μ).valMinAbs.natAbs : ℕ) : ℝ) :=
        Nat.cast_le.2 hcoord
      push_cast at h4
      linarith
    · simp at hy

/-- **The two cubes of `isDomainSequence_univ_cube_cube` fit in the leaf's torus**: at `A = L^r`,
`M = L^m`, `L ≥ 2` and `r + m + 4 ≤ p`, the corner `A M L²` of the cube `Ω₂` and the first
coordinate `((A + 1) L + A) M L` outside `Ω₁` are below the side `2 L^p` of the torus
(`((A + 1) L + A) M L ≤ 3 A M L² ≤ A M L⁴ = L^{r+m+4}`). -/
theorem lt_towerSize_of_add_four_le {L r m p : ℕ} (hL : 2 ≤ L) (h : r + m + 4 ≤ p) :
    L ^ r * (L ^ m * L ^ 2) < towerSize L 2 p ∧
      ((L ^ r + 1) * L + L ^ r) * (L ^ m * L) < towerSize L 2 p := by
  have hA : 1 ≤ L ^ r := Nat.one_le_pow _ _ (by omega)
  have hM : 1 ≤ L ^ m := Nat.one_le_pow _ _ (by omega)
  have hp : L ^ (r + m + 4) ≤ L ^ p := Nat.pow_le_pow_right (by omega) h
  have hp2 : L ^ p < towerSize L 2 p := by
    rw [towerSize_eq]
    have : 0 < L ^ p := pow_pos (by omega) _
    omega
  have e4 : L ^ (r + m + 4) = L ^ r * (L ^ m * L ^ 2) * L ^ 2 := by ring
  have hL2 : 4 ≤ L ^ 2 := by nlinarith
  constructor
  · calc L ^ r * (L ^ m * L ^ 2) ≤ L ^ r * (L ^ m * L ^ 2) * L ^ 2 :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ = L ^ (r + m + 4) := e4.symm
      _ < towerSize L 2 p := lt_of_le_of_lt hp hp2
  · have h1 : (L ^ r + 1) * L + L ^ r ≤ 3 * (L ^ r * L) := by nlinarith
    calc ((L ^ r + 1) * L + L ^ r) * (L ^ m * L) ≤ 3 * (L ^ r * L) * (L ^ m * L) :=
          Nat.mul_le_mul_right _ h1
      _ = 3 * (L ^ r * (L ^ m * L ^ 2)) := by ring
      _ ≤ L ^ 2 * (L ^ r * (L ^ m * L ^ 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (r + m + 4) := by rw [e4]; ring
      _ < towerSize L 2 p := lt_of_le_of_lt hp hp2

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **Every hypothesis of the endpoint leaf form, jointly, at depth two, with a nonzero local `E`
and the constant `b_t` displayed** (RV342 F6; the JOINT example of ruling 452 for
`exists_fun_eventuallyChosenAt_endpoints_inv_add_le_extended`): there are functions `K₃, c_g, c_K`
of `(L, rBary, εBary)` (those of the theorem) such that, far enough along the order of choice with
the class constant `εᵥ`, for every `N ≥ 2`, colour `κ₀`, `L ≥ 2` and coupling `a > 0`, the leaf form
applies at the level `k = 2` with `p = volumeFloor L 1 + 2 + m'`, the large cubes `M = M₁ =
L^{m'₁}`, the leaf's separation `ϱ = R₁ = L^{r'₁}`, the domain sequence
`isDomainSequence_univ_cube_cube` at `A = L^{r'₁}` (`Ω₂` nonempty and `Ω₁` proper: the separation at
`j = 1` is exercised), the contour choice `contourFamily`, the axial order, `ε = εᵥ`, the one-link
curved `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at depth `2`, the rate
`ν` of `Multiscale.exists_rate_of_one_add_le`, `e₀ = K₃⁻¹`, `t = min (1/2) (ν/2) (K₃⁻¹/4/X)` and the
Hermitian `E ≠ 0` with the single diagonal entry `e₀ ℓ(0)⁻²` at the bond `b₀ = ((0, 0), κ₀)`, so
that `𝒩_ν(S E S) = K₃⁻¹ = e₀ > 0`; there the three weighted `L²` endpoint bounds hold with the
constant `b_t` of the theorem. The hypotheses whose satisfiability depends on the regime, with the
facts that give them: `L^{m'₁} ≤ ϱ` and `16 L ≤ ϱ` (`m'₁ + 7 ≤ r'₁`,
`eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'`), the rate conditions at `ϱ` (the head conjunct `1 +
16 d log L / min λ λ_K ≤ L^{m'₁}`), the fit of both cubes in the torus (`r'₁ + m'₁ + 4 ≤ p`, from `p
≥ 13 + 2 m'` and `m'₁ ≤ r'₁ ≤ m'`), `ε = εᵥ > 0`, `e₀ = K₃⁻¹`, the budget (`t` small). -/
example (N : ℕ) (hN : 2 ≤ N) {κ : Type*} [Fintype κ] [DecidableEq κ] (κ₀ : κ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ c_g c_K : ℕ → ℝ → ℝ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (ν t : ℝ) (p N' : ℕ) (_ : NeZero N')
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (U : LevelField (Fin 4) (Fin N) L 2 p)
        (E : Matrix (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ℂ),
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 < ν ∧ 0 < t ∧ towerSize L 2 (p - 2) = N' ∧
      p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' ∧
      IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω ∧ (Ω 2).Nonempty ∧
      (∃ x, x ∉ Ω 1) ∧
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ εᵥ / layerScale L 2 Ω q.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      E.IsHermitian ∧ E ≠ 0 ∧
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 2)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' 2))
      0 < (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ ∧
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' 2)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' 2) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 2)) ↦
        contourFrameOfTower _ L N' 2 contourFamily
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - 2 + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - 2 + j)) l))) b z ρ
      let Q := cellKernelMatrix L 2 Ω' (fun c x ↦ Φ (layer 2 Ω' c) x)
      let bt : ℝ := √(1 + (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4))
            (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
              Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
            (c_g L 𝔭.rBary 𝔭.εBary * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
              (c_K L 𝔭.rBary 𝔭.εBary * layerSumConst (Fintype.card (Fin 4)) L ν) +
              (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ +
          Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * εᵥ)) / (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) +
        √(Fintype.card (Fin 4)) * Real.exp 1 * t / √((K₃ L 𝔭.rBary 𝔭.εBary)⁻¹)
      let D := of fun (r : Fin 4 × (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ))
          (b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ↦
        if r.1 = b.1.2 then torusDiffMatrix Uρ r.2 (b.1.1, b.2) else 0
      let Dv := D.submatrix id
        (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ →
          ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
      let T := multiscaleOneFormOperator univ L 2 Ω' Uρ Q
        (levelLineSumMatrix univ Finset.univ.toList L 2 Ω' Uρ) a +
        E.submatrix Subtype.val Subtype.val
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' 2))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ → ℂ)
          (J : Fin 4 × (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L 2 Ω' Fs hFs r.2.1.1) →
        ‖star J ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ 2 * bt / √((K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L 2 Ω' i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' 2))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (g : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ → ℂ)
          (J : Fin 4 × (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) → ℂ),
        (∀ r, J r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L 2 Ω' Fs hFs i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J))‖ ≤ 2 * bt / √((K₃ L 𝔭.rBary 𝔭.εBary)⁻¹) * Real.exp (-D₀) *
          (√(∑ i, layerScale L 2 Ω' i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      (∀ (Fs : Finset (Fin 4 → ZMod (towerSize L N' 2))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (J₁ J₂ : Fin 4 × (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) → ℂ),
        (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L 2 Ω' Fs hFs r.2.1.1) →
        ‖star J₁ ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J₂)))‖ ≤ 2 * bt ^ 2 * Real.exp (-D₀) *
          (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2))) := by
  classical
  obtain ⟨fK₃, fc_g, fc_K, flam, flamK, fϱK, fεK, H⟩ :=
    exists_fun_eventuallyChosenAt_endpoints_inv_add_le_extended N ρ hCρ hρ ha
  refine ⟨fK₃, fc_g, fc_K, (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and H).mono
    fun L 𝔭 εᵥ _ h _ hL ↦ ?_⟩
  obtain ⟨⟨-, hm₁, hr₁, hm', hεᵥ⟩, H⟩ := h
  have HH := H hL
  generalize fK₃ L 𝔭.rBary 𝔭.εBary = K₃ at HH ⊢
  generalize fc_g L 𝔭.rBary 𝔭.εBary = c_g at HH ⊢
  generalize fc_K L 𝔭.rBary 𝔭.εBary = c_K at HH ⊢
  generalize flam L 𝔭.rBary 𝔭.εBary = lam at HH
  generalize flamK L 𝔭.rBary 𝔭.εBary = lamK at HH
  obtain ⟨hK₃, hcg, hcK, hlam, hlamK, -, -, -, hνR, -, -, HL⟩ := HH
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  -- the leaf's data at depth `k = 2`
  obtain ⟨p, hp⟩ : ∃ p, p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' := ⟨_, rfl⟩
  have hguard : 𝔭.volumeFloor L 1 + 2 ≤ p := by omega
  have h11 := 𝔭.add_le_of_volumeFloor_add_le (j := 2 + 𝔭.m') (show 𝔭.volumeFloor L 1 +
    (2 + 𝔭.m') ≤ p by omega)
  have h2p : 2 ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L) < (L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁')
      else if j = 2 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L ^ 2) = L ^ 𝔭.r₁')
      else ∅ := ⟨_, rfl⟩
  obtain ⟨U, hU, hne⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L 2 p) h2p (show (0 : Fin 4) < 1 by decide) (L := L) (k := 2)
    (by omega) Ω hεᵥ
  have hΩds : IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω := by
    rw [hΩ]
    exact isDomainSequence_univ_cube_cube (ι := Fin 4) (L := L) (N := 2) (K := p) _ _
      (Nat.one_le_pow _ _ (by omega)) le_rfl
  have hsz := lt_towerSize_of_add_four_le (r := 𝔭.r₁') (m := 𝔭.m₁') hL (show 𝔭.r₁' + 𝔭.m₁' + 4 ≤ p
    by omega)
  have hML : 0 < L ^ 𝔭.m₁' * L := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hML2 : 0 < L ^ 𝔭.m₁' * L ^ 2 := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hΩ2 : (Ω 2).Nonempty := by
    refine ⟨fun _ ↦ ((L ^ 𝔭.r₁' * (L ^ 𝔭.m₁' * L ^ 2) : ℕ) : ZMod (towerSize L 2 p)), ?_⟩
    rw [hΩ]
    simp only [OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, mem_filter, mem_univ,
      true_and]
    intro μ
    rw [ZMod.val_cast_of_lt hsz.1, Nat.mul_div_cancel _ hML2]
  have hΩ1' : ∃ x, x ∉ Ω 1 := by
    refine ⟨fun _ ↦ ((((L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁') * (L ^ 𝔭.m₁' * L) : ℕ) :
      ZMod (towerSize L 2 p)), ?_⟩
    simp only [hΩ, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall, not_lt]
    refine ⟨0, le_of_eq ?_⟩
    rw [ZMod.val_cast_of_lt hsz.2, Nat.mul_div_cancel _ hML]
  -- the separation, the rate `ν` and `4 d L ≤ ϱ`
  have hϱm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  obtain ⟨ν, hν, hνl, hνK, hθ, hcount⟩ := exists_rate_of_one_add_le (d := Fintype.card (Fin 4))
    (by simp) hL1 hlam hlamK (hνR.trans hϱm)
  have h16 : 16 ≤ L ^ 4 :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ L ^ 4 := Nat.pow_le_pow_left hL 4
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
  -- the rate `t > 0` of the budget, with `e₀ = K₃⁻¹`
  have hκν := layerSumConst_nonneg (Fintype.card (Fin 4)) L ν
  have hcν : 0 ≤ Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν) := by
    positivity
  have hm : 0 ≤ a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) :
      ℝ) * Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) + K₃⁻¹ := by positivity
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 2 * Fintype.card (Fin 4) * Real.exp 1 +
      4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * εᵥ) +
      Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν) *
        (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
        (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) + K₃⁻¹) + 1 := ⟨_, rfl⟩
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
          (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) + K₃⁻¹) + 1) := by rw [hXdef]
  have hbud : 2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
      4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * εᵥ) * t +
      t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
        (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
          (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
            (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) + K₃⁻¹) ≤ K₃⁻¹ / 4 := by
    linarith
  -- the local perturbation `E` on the bond `((0, 0), κ₀)`, Hermitian and nonzero, `𝒩(S E S) = K₃⁻¹`
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)),
      Ω' = fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p)
        (towerSize L (towerSize L 2 (p - 2)) 2)) := ⟨_, rfl⟩
  have hℓ : 0 < layerScale L 2 Ω' 0 := layerScale_pos (by omega) _
  obtain ⟨E, hE⟩ : ∃ E : Matrix
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ) ℂ,
      E = diagonal (Pi.single ((0, 0), κ₀) (((K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2 : ℝ)) : ℂ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 < K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2 := div_pos (inv_pos.2 hK₃) (pow_pos hℓ 2)
  have hEH : E.IsHermitian := by
    rw [hE]
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    change star _ = _
    funext b
    rw [Pi.star_apply, Pi.single_apply]
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero _
  have hE0 : E ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 ((0, 0), κ₀)) ((0, 0), κ₀)
    rw [hE, diagonal_apply_eq, Pi.single_eq_same, Matrix.zero_apply] at h1
    exact (Complex.ofReal_ne_zero.2 hc0.ne') h1
  have hw₁ : ∀ y, expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y
        ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, layerDist_self (Nat.cast_nonneg L), mul_zero,
      Real.exp_zero, NNReal.coe_one]
  have hw : ∀ y y', 1 ≤ expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y' :=
    fun y y' ↦ one_le_expWeight hν.le (layerDist_nonneg (Nat.cast_nonneg L) y y')
  have hSES : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω'))
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
        diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) = K₃⁻¹ := by
    rw [hE, diagonal_mul_diagonal_single_mul_diagonal, l2_blockSchurNorm_diagonal_single hw₁ hw]
    change ‖(layerScale L 2 Ω' 0 : ℂ) * ((K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2 : ℝ) : ℂ) *
      (layerScale L 2 Ω' 0 : ℂ)‖ = K₃⁻¹
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos hℓ hc0) hℓ)]
    calc layerScale L 2 Ω' 0 * (K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2) * layerScale L 2 Ω' 0
        = K₃⁻¹ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
      _ = K₃⁻¹ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
  subst hΩ'
  have key := HL p 2 (L ^ 𝔭.m₁') (towerSize L 2 (p - 2)) 1 ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω rfl hguard
    hΩds hϱm Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) contourFamily isContourChoice_contourFamily
    U εᵥ hεᵥ.le le_rfl hU ν hν hνl hνK hθ hcount h4dL K₃⁻¹ t le_rfl ht0.le ht1 htν hbud
    E hSES.le hEH
  exact ⟨ν, t, p, towerSize L 2 (p - 2), inferInstance, Ω, U, E, hK₃, hν, ht0, rfl, hp, hΩds,
    hΩ2, hΩ1', hU, hne, hEH, hE0, (inv_pos.2 hK₃).trans_eq hSES.symm, hSES.le, key⟩

open Real Finset Matrix in
open scoped Matrix.Norms.L2Operator in
open Multiscale in
/-- **Every hypothesis of the coercive leaf form, jointly, at depth two, with a nonzero local `E`**
(RV342 F6 for `exists_fun_eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended`, the JOINT
example of ruling 452): there is a function `K₃` of `(L, rBary, εBary)` (that of the theorem) such
that, far enough along the order of choice with the class constant `εᵥ`, for every `N ≥ 2`, colour
`κ₀`, `L ≥ 2` and coupling `a > 0`, the coercive leaf form applies at the level `k = 2` with
`p = volumeFloor L 1 + 2 + m'`, the large cubes `M = M₁ = L^{m'₁}`, the leaf's separation
`ϱ = R₁ = L^{r'₁}`, the domain sequence `isDomainSequence_univ_cube_cube` at `A = L^{r'₁}` (`Ω₂`
nonempty and `Ω₁` proper: the separation at `j = 1` is exercised), the contour choice
`contourFamily`, the axial order, `ε = εᵥ`, the one-link curved `SU(N)`-field of
`Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one` at depth `2`, the rate
`ν` of `Multiscale.exists_rate_of_one_add_le`, `e₀ = K₃⁻¹`, `t = min (1/2) (ν/2) (K₃⁻¹/4/X)` and the
Hermitian `E ≠ 0` with the single diagonal entry `e₀ ℓ(0)⁻²` at the bond `b₀ = ((0, 0), κ₀)`, so
that `𝒩_ν(S E S) = K₃⁻¹ = e₀ > 0`; there `T = G⁻¹ + E` is invertible and its inverse has the decay
`2 K₃ e^{2 d t} e^{-t D}` with `K₃` the function of the theorem. The hypotheses whose
satisfiability depends on the regime, with the facts that give them, are those of the endpoint
example above: `L^{m'₁} ≤ ϱ` and `16 L ≤ ϱ` (`m'₁ + 7 ≤ r'₁`,
`eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'`), the rate conditions at `ϱ` (the head conjunct
`1 + 16 d log L / min λ λ_K ≤ L^{m'₁}`), the fit of both cubes in the torus (`r'₁ + m'₁ + 4 ≤ p`),
`ε = εᵥ > 0`, `e₀ = K₃⁻¹`, the budget (`t` small). -/
example (N : ℕ) (hN : 2 ≤ N) {κ : Type*} [Fintype κ] [DecidableEq κ] (κ₀ : κ)
    (ρ : unitary (Matrix (Fin N) (Fin N) ℂ) →*
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary (Matrix (Fin N) (Fin N) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ : ℕ → ℝ → ℝ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (ν t : ℝ) (p N' : ℕ) (_ : NeZero N')
        (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (U : LevelField (Fin 4) (Fin N) L 2 p)
        (E : Matrix (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ)
          (((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ) ℂ),
      0 < K₃ L 𝔭.rBary 𝔭.εBary ∧ 0 < ν ∧ 0 < t ∧ towerSize L 2 (p - 2) = N' ∧
      p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' ∧
      IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω ∧ (Ω 2).Nonempty ∧
      (∃ x, x ∉ Ω 1) ∧
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((Matrix.specialUnitaryGroup.toUnitary (n := Fin N)
          (plaquetteHolonomy (Pi.single · 1) U q) : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ εᵥ / layerScale L 2 Ω q.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      E.IsHermitian ∧ E ≠ 0 ∧
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' 2)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' 2))
      0 < (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ∧
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω'))
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦ layerCorner L 2 Ω' b.1.1)
        (diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
          diagonal (fun b : ((Fin 4 → ZMod (towerSize L N' 2)) × Fin 4) × κ ↦
            (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) ≤ (K₃ L 𝔭.rBary 𝔭.εBary)⁻¹ ∧
      let Uρ := fun l : LatticeLink (Fin 4 → ZMod (towerSize L N' 2)) (Fin 4) ↦
        ρ (Matrix.specialUnitaryGroup.toUnitary
          (U (castLink (towerSize L N' 2) (towerSize L 2 p) l)))
      let Φ := fun (b : ℕ) (z : Fin 4 → ZMod (towerSize L N' 2)) ↦
        contourFrameOfTower _ L N' 2 contourFamily
        (fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N) 𝔭.rBary
            𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 p U (p - 2 + j)
          (castLink (towerSize L N' j) (towerSize L 2 (p - 2 + j)) l))) b z ρ
      let Q := cellKernelMatrix L 2 Ω' (fun c x ↦ Φ (layer 2 Ω' c) x)
      IsUnit (multiscaleOneFormOperator univ L 2 Ω' Uρ Q
          (levelLineSumMatrix univ Finset.univ.toList L 2 Ω' Uρ) a +
          E.submatrix Subtype.val Subtype.val) ∧
      ∀ y z : Fin 4 → ZMod (towerSize L N' 2), layerCorner L 2 Ω' z = z →
        blockNorm (fun i : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ ↦
            layerCorner L 2 Ω' i.1.1.1)
          (fun i : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ ↦
            layerCorner L 2 Ω' i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ ↦
              (((layerScale L 2 Ω' i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L 2 Ω' Uρ Q
              (levelLineSumMatrix univ Finset.univ.toList L 2 Ω' Uρ) a +
              E.submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N' 2))) κ ↦
              (((layerScale L 2 Ω' i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * K₃ L 𝔭.rBary 𝔭.εBary * Real.exp (2 * Fintype.card (Fin 4) * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
              (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N' 2)))) (L : ℝ) 2 Ω' y z)) := by
  classical
  obtain ⟨fK₃, fc_g, fc_K, flam, flamK, fϱK, fεK, H⟩ :=
    exists_fun_eventuallyChosenAt_isUnit_and_blockNorm_inv_add_le_extended N ρ hCρ hρ ha
  refine ⟨fK₃, (eventuallyChosenAt_m₁'_add_seven_le_r₁'_le_m'.and H).mono
    fun L 𝔭 εᵥ _ h _ hL ↦ ?_⟩
  obtain ⟨⟨-, hm₁, hr₁, hm', hεᵥ⟩, H⟩ := h
  have HH := H hL
  generalize fK₃ L 𝔭.rBary 𝔭.εBary = K₃ at HH ⊢
  generalize fc_g L 𝔭.rBary 𝔭.εBary = c_g at HH
  generalize fc_K L 𝔭.rBary 𝔭.εBary = c_K at HH
  generalize flam L 𝔭.rBary 𝔭.εBary = lam at HH
  generalize flamK L 𝔭.rBary 𝔭.εBary = lamK at HH
  obtain ⟨hK₃, hcg, hcK, hlam, hlamK, -, -, -, hνR, -, -, HL⟩ := HH
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  -- the leaf's data at depth `k = 2`
  obtain ⟨p, hp⟩ : ∃ p, p = 𝔭.volumeFloor L 1 + 2 + 𝔭.m' := ⟨_, rfl⟩
  have hguard : 𝔭.volumeFloor L 1 + 2 ≤ p := by omega
  have h11 := 𝔭.add_le_of_volumeFloor_add_le (j := 2 + 𝔭.m') (show 𝔭.volumeFloor L 1 +
    (2 + 𝔭.m') ≤ p by omega)
  have h2p : 2 ≤ towerSize L 2 p := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left 2 (pow_pos (by omega) _)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L) < (L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁')
      else if j = 2 then
        univ.filter (fun x : Fin 4 → ZMod (towerSize L 2 p) ↦
          ∀ μ, (x μ).val / (L ^ 𝔭.m₁' * L ^ 2) = L ^ 𝔭.r₁')
      else ∅ := ⟨_, rfl⟩
  obtain ⟨U, hU, hne⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (n := Fin N) (M := towerSize L 2 p) h2p (show (0 : Fin 4) < 1 by decide) (L := L) (k := 2)
    (by omega) Ω hεᵥ
  have hΩds : IsDomainSequence L 2 p (L ^ 𝔭.m₁') ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω := by
    rw [hΩ]
    exact isDomainSequence_univ_cube_cube (ι := Fin 4) (L := L) (N := 2) (K := p) _ _
      (Nat.one_le_pow _ _ (by omega)) le_rfl
  have hsz := lt_towerSize_of_add_four_le (r := 𝔭.r₁') (m := 𝔭.m₁') hL (show 𝔭.r₁' + 𝔭.m₁' + 4 ≤ p
    by omega)
  have hML : 0 < L ^ 𝔭.m₁' * L := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hML2 : 0 < L ^ 𝔭.m₁' * L ^ 2 := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hΩ2 : (Ω 2).Nonempty := by
    refine ⟨fun _ ↦ ((L ^ 𝔭.r₁' * (L ^ 𝔭.m₁' * L ^ 2) : ℕ) : ZMod (towerSize L 2 p)), ?_⟩
    rw [hΩ]
    simp only [OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, mem_filter, mem_univ,
      true_and]
    intro μ
    rw [ZMod.val_cast_of_lt hsz.1, Nat.mul_div_cancel _ hML2]
  have hΩ1' : ∃ x, x ∉ Ω 1 := by
    refine ⟨fun _ ↦ ((((L ^ 𝔭.r₁' + 1) * L + L ^ 𝔭.r₁') * (L ^ 𝔭.m₁' * L) : ℕ) :
      ZMod (towerSize L 2 p)), ?_⟩
    simp only [hΩ, one_ne_zero, ↓reduceIte, mem_filter, mem_univ, true_and, not_forall, not_lt]
    refine ⟨0, le_of_eq ?_⟩
    rw [ZMod.val_cast_of_lt hsz.2, Nat.mul_div_cancel _ hML]
  -- the separation, the rate `ν` and `4 d L ≤ ϱ`
  have hϱm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ ((L ^ 𝔭.r₁' : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  obtain ⟨ν, hν, hνl, hνK, hθ, hcount⟩ := exists_rate_of_one_add_le (d := Fintype.card (Fin 4))
    (by simp) hL1 hlam hlamK (hνR.trans hϱm)
  have h16 : 16 ≤ L ^ 4 :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ L ^ 4 := Nat.pow_le_pow_left hL 4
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
  -- the rate `t > 0` of the budget, with `e₀ = K₃⁻¹`
  have hκν := layerSumConst_nonneg (Fintype.card (Fin 4)) L ν
  have hcν : 0 ≤ Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν) := by
    positivity
  have hm : 0 ≤ a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) :
      ℝ) * Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) + K₃⁻¹ := by positivity
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 2 * Fintype.card (Fin 4) * Real.exp 1 +
      4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * εᵥ) +
      Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν) *
        (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
        (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) + K₃⁻¹) + 1 := ⟨_, rfl⟩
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
          (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) + K₃⁻¹) + 1) := by rw [hXdef]
  have hbud : 2 * Fintype.card (Fin 4) * Real.exp 1 * t ^ 2 +
      4 * Fintype.card (Fin 4) * (L : ℝ) ^ 2 * (Cρ * εᵥ) * t +
      t * (Real.exp (2 * Fintype.card (Fin 4) * ν) * (2 * Fintype.card (Fin 4) + 2 / ν)) *
        (a * (2 * ((max (2 * L ^ Fintype.card (Fin 4)) (4 * Fintype.card (Fin 4)) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card (Fin 4) * L + 4))) ^ 2 +
          (c_g * L * layerSumConst (Fintype.card (Fin 4)) L ν) ^ 2 *
            (c_K * layerSumConst (Fintype.card (Fin 4)) L ν) + K₃⁻¹) ≤ K₃⁻¹ / 4 := by
    linarith
  -- the local perturbation `E` on the bond `((0, 0), κ₀)`, Hermitian and nonzero, `𝒩(S E S) = K₃⁻¹`
  obtain ⟨Ω', hΩ'⟩ : ∃ Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)),
      Ω' = fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p)
        (towerSize L (towerSize L 2 (p - 2)) 2)) := ⟨_, rfl⟩
  have hℓ : 0 < layerScale L 2 Ω' 0 := layerScale_pos (by omega) _
  obtain ⟨E, hE⟩ : ∃ E : Matrix
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ)
      (((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ) ℂ,
      E = diagonal (Pi.single ((0, 0), κ₀) (((K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2 : ℝ)) : ℂ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 < K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2 := div_pos (inv_pos.2 hK₃) (pow_pos hℓ 2)
  have hEH : E.IsHermitian := by
    rw [hE]
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    change star _ = _
    funext b
    rw [Pi.star_apply, Pi.single_apply]
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero _
  have hE0 : E ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 ((0, 0), κ₀)) ((0, 0), κ₀)
    rw [hE, diagonal_apply_eq, Pi.single_eq_same, Matrix.zero_apply] at h1
    exact (Complex.ofReal_ne_zero.2 hc0.ne') h1
  have hw₁ : ∀ y, expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y
        ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, layerDist_self (Nat.cast_nonneg L), mul_zero,
      Real.exp_zero, NNReal.coe_one]
  have hw : ∀ y y', 1 ≤ expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)))) (L : ℝ) 2 Ω') y y' :=
    fun y y' ↦ one_le_expWeight hν.le (layerDist_nonneg (Nat.cast_nonneg L) y y')
  have hSES : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range
      fun μ : Fin 4 ↦ (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2))))
        (L : ℝ) 2 Ω'))
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
        layerCorner L 2 Ω' b.1.1)
      (diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ)) * E *
        diagonal (fun b : ((Fin 4 → ZMod (towerSize L (towerSize L 2 (p - 2)) 2)) × Fin 4) × κ ↦
          (layerScale L 2 Ω' b.1.1 : ℂ))) : ℝ) = K₃⁻¹ := by
    rw [hE, diagonal_mul_diagonal_single_mul_diagonal, l2_blockSchurNorm_diagonal_single hw₁ hw]
    change ‖(layerScale L 2 Ω' 0 : ℂ) * ((K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2 : ℝ) : ℂ) *
      (layerScale L 2 Ω' 0 : ℂ)‖ = K₃⁻¹
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos hℓ hc0) hℓ)]
    calc layerScale L 2 Ω' 0 * (K₃⁻¹ / layerScale L 2 Ω' 0 ^ 2) * layerScale L 2 Ω' 0
        = K₃⁻¹ * (layerScale L 2 Ω' 0 ^ 2 / layerScale L 2 Ω' 0 ^ 2) := by ring
      _ = K₃⁻¹ := by rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
  subst hΩ'
  have key := HL p 2 (L ^ 𝔭.m₁') (towerSize L 2 (p - 2)) 1 ((L ^ 𝔭.r₁' : ℕ) : ℝ) Ω rfl hguard
    hΩds hϱm Finset.univ.toList (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) contourFamily isContourChoice_contourFamily
    U εᵥ hεᵥ.le le_rfl hU ν hν hνl hνK hθ hcount h4dL K₃⁻¹ t le_rfl ht0.le ht1 htν hbud
    E hSES.le
  exact ⟨ν, t, p, towerSize L 2 (p - 2), inferInstance, Ω, U, E, hK₃, hν, ht0, rfl, hp, hΩds,
    hΩ2, hΩ1', hU, hne, hEH, hE0, (inv_pos.2 hK₃).trans_eq hSES.symm, hSES.le, key⟩

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_endpoints_inv_add_le_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_endpoints_inv_add_le_extended

/-- info:
'LatticeGauge.exists_fun_eventuallyChosenAt_endpoints_inv_add_le_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fun_eventuallyChosenAt_endpoints_inv_add_le_extended

/-- info:
'LatticeGauge.isDomainSequence_univ_cube_cube'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isDomainSequence_univ_cube_cube

/-- info:
'LatticeGauge.lt_towerSize_of_add_four_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.lt_towerSize_of_add_four_le
