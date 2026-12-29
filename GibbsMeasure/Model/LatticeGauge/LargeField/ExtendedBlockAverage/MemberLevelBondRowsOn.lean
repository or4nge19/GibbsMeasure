/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRows
public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondWardLayer
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellKernelWardDomain

/-!
# The rows of the straightened average on a domain

`eventuallyChosenAt_isLevelBondRowsOn_of_layer`: on a domain `S ⊇ Ω₁`, the rows `Q = L^{4 j(c)} D`
of the straightened average on the bonds meeting `S`, with the mean-contour frame, are in
`IsLevelBondRowsOn S` on the layered plaquette class. They are the rows of the torus restricted to
`S` (`IsLevelBondRows.isLevelBondRowsOn_submatrix`); `ward` on `S` comes from the kernel form of
(3.115) on the torus (`levelBond_mulVec_torusDiffMatrix_mulVec_eq_zero`).
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

open Multiscale in
open scoped _root_.Matrix in
/-- **The rows of the straightened average are in `IsLevelBondRowsOn S` on every domain
`S ⊇ Ω₁`** (T. Bałaban, CMP 99 (1985), 389, (3.15)–(3.19), (3.115) on `Ω₀ = S`, at the averaged
contour variables of CMP 109 (1987), 249, (0.10)–(0.12)): under the hypotheses of
`eventuallyChosenAt_isLevelBondRows_of_layer`, at a threshold `ε₀(q)` also below the class
constant, the rows `Q = L^{4 j(c)} D` of the bonds meeting `S` with the mean-contour frame are in
the class on `S`, at the radius `d + 1`, the parameter `q`, the constant `K_Q` and every weight.
The plaquette hypothesis is read on the whole torus. -/
theorem eventuallyChosenAt_isLevelBondRowsOn_of_layer (n : ℕ) [NeZero n] :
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
      ∀ S : Finset (Fin 4 → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      ∀ (Q : Matrix (LevelBond S L k Ω × κ) (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ),
        Q = Matrix.of (fun (r : LevelBond S L k Ω × κ)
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
        IsLevelBondRowsOn S L k Ω o (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            (layer k Ω c) x)) a (Fintype.card (Fin 4) + 1) q KQ Q := by
  have Hpos : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
      (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ self_mem_nhdsWithin
  refine ((((eventuallyChosenAt_isLevelBondRows_of_layer n).and
    (eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le n)).and
    (eventuallyChosenAt_scalarTransport_mem_unitary_of_layer n)).and Hpos).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, H⟩ := @h.1.1.1 hinst hL
  refine ⟨ε₁, hε₁, fun {κ} _ _ cβ β hβ hcβ ↦ ?_⟩
  obtain ⟨KQ, hKQ, HK⟩ := H β hβ hcβ
  refine ⟨KQ, hKQ, fun q hq ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hε₀₁, H'⟩ := HK q hq
  refine ⟨min ε₀ εᵥ, lt_min hε₀ h.2, (min_le_left _ _).trans hε₀₁, ?_⟩
  intro N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαε hU S hS Q hQ a
  have hα₀ : (L : ℝ) ^ 2 * α ≤ ε₀ := hαε.trans (min_le_left _ _)
  have hαv : (L : ℝ) ^ 2 * α ≤ εᵥ := hαε.trans (min_le_right _ _)
  obtain ⟨Qt, hQt⟩ : ∃ Qt : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K)))
      L k Ω × κ) (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ,
      Qt = Matrix.of (fun (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
        (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦
          (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
          (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
            straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
              (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
                a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
            (Pi.single (castLink (towerSize L N K)
              (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) := ⟨_, rfl⟩
  have hQQ : Q = Qt.submatrix (fun r : LevelBond S L k Ω × κ ↦
      ((⟨r.1.1, r.1.2.mono (subset_univ S)⟩ :
        LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω), r.2)) id := by
    subst hQ hQt
    rfl
  rw [hQQ]
  refine (H' N K hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hα₀ hU Qt hQt
    a).isLevelBondRowsOn_submatrix hgeom hS (fun c _ ↦ surjective_meanContourFrame L N β hβ hcβ
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) (layer k Ω c) c)
    fun v hv ↦ levelBond_mulVec_torusDiffMatrix_mulVec_eq_zero β hβ hcβ hgeom hkK
      (Matrix.specialUnitaryGroup.toUnitary ∘ U) (fun c ↦ (L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) Qt hQt
      (@h.1.1.2 hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαv hU)
      (fun c x hc hx ↦ ?_) v hv
  have hlK : layer k Ω c ≤ K := (layer_le k Ω c).trans hkK
  have hcz : towerCorner L N K (K - layer k Ω c) (towerIndex L N K (K - layer k Ω c) c) = c :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K _)
      (by rw [Nat.sub_sub_self hlK]; exact hc)
  have hlc : K - (K - layer k Ω c) ≤ layer k Ω (towerCorner L N K (K - layer k Ω c)
      (towerIndex L N K (K - layer k Ω c) c)) :=
    le_of_eq (by rw [hcz, Nat.sub_sub_self hlK])
  have hxz : towerIndex L N K (K - layer k Ω c) x = towerIndex L N K (K - layer k Ω c) c := by
    rw [layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc] at hx
    rw [towerIndex_eq_iff (Nat.sub_le K _), Nat.sub_sub_self hlK]
    exact hx
  exact @h.1.2 hinst hL N K _ (by omega) k Ω hgeom.nested ϱ hϱ hsep U α hα hαv
    (K - layer k Ω c) (Nat.sub_le K _) (towerIndex L N K (K - layer k Ω c) c) hlc
    (fun p _ ↦ hU p) x hxz


end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_layer' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_layer
