/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondEntry
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRead
public import GibbsMeasure.Model.LatticeGauge.LargeField.MeanContourFrame
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.OneStepClassAnalytic
import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondCover
import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondWardLayer

/-!
# The rows of the straightened average are in the class `IsLevelBondRows`

`eventuallyChosenAt_isLevelBondRows_of_layer`: the rows `Q = L^{4 j(c)} D` of the straightened
average (`D` the coordinates of the derivative at `0` of the evaluated straightened iterate) with
the mean-contour frame satisfy `read`, `near`, `entry` and `ward` together on the layered
plaquette class (every `N ≥ 2`), at the radius `d + 1` and every `q > 0`, the threshold the least of
those of the four fields.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

open Multiscale in
open scoped _root_.Matrix in
/-- **The rows of the straightened average and the mean-contour frame are in `IsLevelBondRows`
on the layered plaquette class** (`N ≥ 2`; the four fields of T. Bałaban, CMP 99 (1985), 389,
(3.15)–(3.19), (3.78)–(3.81), (3.115), at the averaged contour variables of CMP 109 (1987), 249,
(0.10)–(0.12)): far enough along the order of choice, for `L ≥ 2` there is `ε₁ > 0` and, for every
orthogonal basis `β` of the traceless self-adjoint matrices, `K_Q ≥ 0` such that for every `q > 0`
there is `0 < ε₀ ≤ ε₁` such that for a multiscale geometry separated by `ϱ L^j`,
`ϱ ≥ 2 (d + 1) L`, an axial order `o`, and a special unitary field whose plaquettes are within
`α ℓ(p)⁻²` of `1`, `L² α ≤ ε₀`, the rows `Q = L^{4 j(c)} D` are in `IsLevelBondRows` at the radius
`d + 1`, the parameter `q`, the constant `K_Q` and every weight `a`. -/
theorem eventuallyChosenAt_isLevelBondRows_of_layer (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
        (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace =
          if a = a' then cβ else 0) (hcβ : cβ ≠ 0), ∃ KQ : ℝ, 0 ≤ KQ ∧ ∀ q : ℝ, 0 < q →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ ε₀ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ),
        Q = Matrix.of (fun
          (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦
            (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
            (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
              straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
                  a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
              (Pi.single (castLink (towerSize L N K)
                (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                  ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) →
      ∀ a : ℝ,
        IsLevelBondRows L k Ω o (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            (layer k Ω c) x)) a (Fintype.card (Fin 4) + 1) q KQ Q := by
  have Hpos : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
      (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ self_mem_nhdsWithin
  refine ((((eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_two_le n).and
    (eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_two_le n)).and
    (eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_of_two_le n)).and
    Hpos).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro _ hL
  have he := h.1.1.1
  have hn := h.1.1.2
  have hw := h.1.2
  have hεᵥ : 0 < εᵥ := h.2
  obtain ⟨εe, hεe, He⟩ := he hL
  obtain ⟨εn, hεn, Hn⟩ := hn hL
  have Hw := hw hL
  refine ⟨min εe εn, lt_min hεe hεn, fun {κ} _ _ cβ β hβ hcβ ↦ ?_⟩
  obtain ⟨KQ, hKQ, HQ⟩ := He β
  refine ⟨KQ, hKQ, fun q hq ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hε₀n, H₀⟩ := Hn β hβ hcβ q hq
  refine ⟨min ε₀ (min εe εᵥ), lt_min hε₀ (lt_min hεe hεᵥ),
    le_min ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans hε₀n), ?_⟩
  intro N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαε hU Q hQ a
  have hϱ9 : 9 * (L : ℝ) ≤ ϱ := by
    have h10 : (2 : ℝ) * (Fintype.card (Fin 4) + 1) * L = 10 * L := by
      simp only [Fintype.card_fin]
      norm_num
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  have hαn : (L : ℝ) ^ 2 * α ≤ ε₀ := hαε.trans (min_le_left _ _)
  have hαe : (L : ℝ) ^ 2 * α ≤ εe := hαε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαv : (L : ℝ) ^ 2 * α ≤ εᵥ := hαε.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨levelBond_fderiv_straightenedIterate_block_eq_zero_of_lt_dist (tracelessComplexBasis β)
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
      (fun c ↦ (L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) Q hQ, fun c ↦ ?_,
    HQ N K hN k Ω hgeom hkK ϱ hϱ9 hsep U α hα hαe hU Q hQ,
    Hw N K hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαv hU β hβ hcβ
      (fun c ↦ (L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) Q hQ a⟩
  obtain ⟨Wc, hW⟩ := H₀ N K hN k Ω hgeom hkK ϱ hϱ9 hsep o ho ho' U α hα hαn hU Q hQ c
  refine ⟨Wc, fun v ↦ ?_⟩
  rw [Nat.cast_succ]
  exact hW v

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRows_of_layer' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRows_of_layer
