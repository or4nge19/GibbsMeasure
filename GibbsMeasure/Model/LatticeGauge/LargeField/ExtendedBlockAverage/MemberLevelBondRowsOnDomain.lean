/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondDomainFields
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellKernelWardDomain

/-!
# The rows of the straightened average from the plaquettes of a domain

T. Bałaban, CMP 99 (1985), 389, assumes (3.35) on the plaquettes of `Ω₀` only (p. 396). For a
domain `S ⊇ Ω₁` separated from `Ω₁` by `ϱ`, (3.35) on the plaquettes of `S` (all their links meet
`S`) suffices for the rows of the straightened average:

* `eventuallyChosenAt_isLevelBondRows_of_layer_of_mem`: the rows of every bond of the levels are in
  `IsLevelBondRows`;
* `eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem`: the rows of the bonds meeting `S` are in
  `IsLevelBondRowsOn S`, the print's form of (3.15)–(3.19), (3.115) on `Ω₀ = S`.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open scoped _root_.Matrix in
/-- **The rows of the straightened average are in `IsLevelBondRows` from the plaquettes of a
domain**: the conclusion of `eventuallyChosenAt_isLevelBondRows_of_layer` with the plaquette bound
`α ℓ(p)⁻²` only on the plaquettes of a domain `S ⊇ Ω₁` separated from `Ω₁` by `ϱ` (a row of level
`0` does not read the field; the plaquettes read at a positive level are plaquettes of `S`). -/
theorem eventuallyChosenAt_isLevelBondRows_of_layer_of_mem (n : ℕ) [NeZero n] :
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
      ∀ S : Finset (Fin 4 → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4) ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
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
  refine ((((eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_mem n).and
    (eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_mem n)).and
    ((eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_mem n).and
      (eventuallyChosenAt_scalarTransport_mem_unitary_of_layer_of_mem n))).and Hpos).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro _ hL
  obtain ⟨εe, hεe, He⟩ := h.1.1.1 hL
  obtain ⟨εn, hεn, Hn⟩ := h.1.1.2 hL
  have Hd := h.1.2.1 hL
  have Ht := h.1.2.2 hL
  have hεᵥ : 0 < εᵥ := h.2
  refine ⟨min εe εn, lt_min hεe hεn, fun {κ} _ _ cβ β hβ hcβ ↦ ?_⟩
  obtain ⟨KQ, hKQ, HQ⟩ := He β
  refine ⟨KQ, hKQ, fun q hq ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hε₀n, H₀⟩ := Hn β hβ hcβ q hq
  refine ⟨min ε₀ (min εe εᵥ), lt_min hε₀ (lt_min hεe hεᵥ),
    le_min ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans hε₀n), ?_⟩
  intro N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαε S hS hSsep hU Q hQ a
  have hαn : (L : ℝ) ^ 2 * α ≤ ε₀ := hαε.trans (min_le_left _ _)
  have hαe : (L : ℝ) ^ 2 * α ≤ εe := hαε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαv : (L : ℝ) ^ 2 * α ≤ εᵥ := hαε.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨levelBond_fderiv_straightenedIterate_block_eq_zero_of_lt_dist (tracelessComplexBasis β)
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
      (fun c ↦ (L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) Q hQ, fun c ↦ ?_,
    HQ N K hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαe S hS hSsep hU Q hQ,
    mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_meanContourFrame β hβ hcβ hgeom hkK
      (Matrix.specialUnitaryGroup.toUnitary ∘ U) (fun c ↦ (L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) Q hQ
      (Hd N K hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαv S hS hSsep hU)
      (Ht N K hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαv S hS hSsep hU) a⟩
  obtain ⟨Wc, hW⟩ := H₀ N K hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαn S hS hSsep hU Q hQ c
  refine ⟨Wc, fun v ↦ ?_⟩
  rw [Nat.cast_succ]
  exact hW v

open scoped _root_.Matrix in
/-- **The rows of the straightened average on a domain, from the plaquettes of the domain**
(T. Bałaban, CMP 99 (1985), 389, (3.15)–(3.19), (3.115) on `Ω₀ = S`, with (3.35) on the plaquettes
of `Ω₀` only as on p. 396, at the averaged contour variables of CMP 109 (1987), 249,
(0.10)–(0.12)): the conclusion of `eventuallyChosenAt_isLevelBondRowsOn_of_layer` with the plaquette
bound `α ℓ(p)⁻²` only on the plaquettes of `S ⊇ Ω₁` (all their links meet `S`), `S` separated from
`Ω₁` by `ϱ`. -/
theorem eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem (n : ℕ) [NeZero n] :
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
      ∀ S : Finset (Fin 4 → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4) ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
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
  refine (((eventuallyChosenAt_isLevelBondRows_of_layer_of_mem n).and
    ((eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_mem n).and
      (eventuallyChosenAt_scalarTransport_mem_unitary_of_layer_of_mem n))).and Hpos).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, H⟩ := @h.1.1 hinst hL
  refine ⟨ε₁, hε₁, fun {κ} _ _ cβ β hβ hcβ ↦ ?_⟩
  obtain ⟨KQ, hKQ, HK⟩ := H β hβ hcβ
  refine ⟨KQ, hKQ, fun q hq ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hε₀₁, H'⟩ := HK q hq
  refine ⟨min ε₀ εᵥ, lt_min hε₀ h.2, (min_le_left _ _).trans hε₀₁, ?_⟩
  intro N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαε S hS hSsep hU Q hQ a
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
  exact (H' N K hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hα₀ S hS hSsep hU Qt hQt
    a).isLevelBondRowsOn_submatrix hgeom hS (fun c _ ↦ surjective_meanContourFrame L N β hβ hcβ
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) (layer k Ω c) c)
    fun v hv ↦ levelBond_mulVec_torusDiffMatrix_mulVec_eq_zero β hβ hcβ hgeom hkK
      (Matrix.specialUnitaryGroup.toUnitary ∘ U) (fun c ↦ (L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) Qt hQt
      (@h.1.2.1 hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαv S hS hSsep hU)
      (@h.1.2.2 hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαv S hS hSsep hU) v hv

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRows_of_layer_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRows_of_layer_of_mem

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem
