/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRowsOnDomain
public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRowsOnLeaf
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainGreenLeaf

/-!
# The rows on a domain of the leaf's torus, from the plaquettes of the domain

`eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem` at a fixed basis and `q > 0` with its
constants discharged by the letters of the order of choice
(`eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le_of_mem`), and on the leaf's torus
`(ℤ/2L^p)⁴` at the levels `volumeFloor L y + k ≤ p` with the leaf's own rows on the bonds meeting
the cast domain (`eventuallyChosenAt_isLevelBondRowsOn_of_volumeFloor_of_mem`).
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open scoped _root_.Matrix in
/-- **The rows on a domain at the letters of the order, from the plaquettes of the domain**
(`eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem` at a fixed basis and `q > 0`, its
constants discharged by the letters chosen after them): far enough along the order, on every torus
`(ℤ/L^K N)⁴` with `L^{m'₁} ≤ N`, for every separation `ϱ ≥ L^{m'₁}`, `L² α ≤ εᵥ` and every domain
`S ⊇ Ω₁` separated from `Ω₁` by `ϱ` on whose plaquettes the field is within `α ℓ(p)⁻²` of `1`. -/
theorem eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le_of_mem (n : ℕ) [NeZero n] {κ : Type}
    [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
    (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {q : ℝ} (hq : 0 < q) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L → ∃ KQ : ℝ, 0 ≤ KQ ∧
      ∀ (N K : ℕ) [NeZero N], L ^ 𝔭.m₁' ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, (L : ℝ) ^ 𝔭.m₁' ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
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
  refine EventuallyChosenAt.of_le_pow_m₁' (eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem n)
    fun L hB ↦ ?_
  by_cases hL : 2 ≤ L
  · obtain ⟨ε₁, hε₁, H⟩ := @hB ⟨by omega⟩ hL
    obtain ⟨KQ, hKQ, HK⟩ := H β hβ hcβ
    obtain ⟨ε₀, hε₀, -, H'⟩ := HK q hq
    refine ⟨2 * (Fintype.card (Fin 4) + 1) * L + 2, ε₀, hε₀, fun 𝔭 εᵥ γ hD _ he _ _ ↦
      ⟨KQ, hKQ, fun N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαε S hS hSsep hU Q hQ a ↦
        ?_⟩⟩
    have hLm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) = (L : ℝ) ^ 𝔭.m₁' := Nat.cast_pow L 𝔭.m₁'
    have h2 : (2 : ℝ) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) :=
      (le_add_of_nonneg_left (by positivity)).trans hD
    have hN2 : 2 ≤ N := (by exact_mod_cast h2 : 2 ≤ L ^ 𝔭.m₁').trans hN
    have hϱ' : (2 * (Fintype.card (Fin 4) + 1) * L : ℝ) ≤ ϱ :=
      (le_add_of_nonneg_right zero_le_two).trans (hD.trans (hLm.trans_le hϱ))
    exact H' N K hN2 k Ω hgeom hkK ϱ hϱ' hsep o ho ho' U α hα (hαε.trans he) S hS hSsep hU Q hQ a
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩

open Multiscale in
open scoped _root_.Matrix in
/-- **The rows on a domain on the leaf's torus, from the plaquettes of the domain**
(`eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le_of_mem` at the levels read by the
representation, `volumeFloor L y + k ≤ p`): as `eventuallyChosenAt_isLevelBondRowsOn_of_volumeFloor`
with the plaquette bound only on the plaquettes of `S ⊇ Ω₁`, `S` separated from `Ω₁` by `ϱ`. -/
theorem eventuallyChosenAt_isLevelBondRowsOn_of_volumeFloor_of_mem (n : ℕ) [NeZero n] {κ : Type}
    [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
    (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {q : ℝ} (hq : 0 < q) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L → ∃ KQ : ℝ, 0 ≤ KQ ∧
      ∀ (p k N' : ℕ) [NeZero N'] (y : ℝ), towerSize L 2 (p - k) = N' →
      𝔭.volumeFloor L y + k ≤ p →
      ∀ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, (L : ℝ) ^ 𝔭.r₁' ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L 2 p) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      ∀ S : Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      (∀ q ∈ (univ.filter fun q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) ↦
          ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      let U' : LevelField (Fin 4) (Fin n) L N' k :=
        fun l ↦ U (castLink (towerSize L N' k) (towerSize L 2 p) l)
      let S' : Finset (Fin 4 → ZMod (towerSize L N' k)) :=
        S.image (castSite (Fin 4) (towerSize L 2 p) (towerSize L N' k))
      ∀ (Q : Matrix (LevelBond S' L k Ω' × κ)
          (((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ℂ),
        Q = Matrix.of (fun
          (r : LevelBond S' L k Ω' × κ)
          (s : ((Fin 4 → ZMod (towerSize L N' k)) × Fin 4) × κ) ↦
            (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
            (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
              straightenedIterate L 2 (p - (r.1.1.1.1 : ℕ)) (p - (p - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L 2 (Nat.sub_le p (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
                  a (castLink (towerSize L N' (k - (r.1.1.1.1 : ℕ)))
                    (towerSize L 2 (p - (r.1.1.1.1 : ℕ)))
                    ⟨towerIndex L N' k (k - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩)) 0
              (Pi.single (castLink (towerSize L N' k)
                (towerSize L 2 (p - (r.1.1.1.1 : ℕ) + (p - (p - (r.1.1.1.1 : ℕ)))))
                  ⟨s.1.1, s.1.2⟩) (tracelessComplexBasis β s.2))) r.2) →
      ∀ a : ℝ, IsLevelBondRowsOn S' L k Ω' o (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
          (Matrix.specialUnitaryGroup.toUnitary (U' l)))
        (cellKernelMatrix L k Ω' (fun c x ↦ meanContourFrame L 2 β hβ hcβ
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
          (layer k Ω' c) (castSite (Fin 4) (towerSize L N' k) (towerSize L 2 p) x))) a
        (Fintype.card (Fin 4) + 1) q KQ Q := by
  have Hm := EventuallyChosenAt.of_eventuallyChosen EventuallyChosen.m₁'_le_r₁'
  have Hm' := EventuallyChosenAt.of_eventuallyChosen EventuallyChosen.m₁'_add_three_le_m'
  refine ((eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le_of_mem n β hβ hcβ hq).and
    (Hm.and Hm')).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨KQ, hKQ, H⟩ := @h.1 hinst hL
  refine ⟨KQ, hKQ, fun p k N' _ y hN' hfl Ω hgeom ϱ hϱ hsep o ho ho' U α hα hαε S hS hSsep hU ↦
    ?_⟩
  subst hN'
  intro Ω' U' S' Q hQ a
  have hr : 𝔭.m₁' ≤ 𝔭.r₁' := h.2.1
  have h3 : 𝔭.m₁' + 3 ≤ 𝔭.m' := h.2.2
  have hp := 𝔭.add_le_of_volumeFloor_add_le hfl
  have hkp : k ≤ p := by omega
  have hT : towerSize L 2 p = towerSize L (towerSize L 2 (p - k)) k :=
    (towerSize_towerSize_sub hkp).symm
  have hN : L ^ 𝔭.m₁' ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by norm_num))
  have hLr : ((L ^ 𝔭.m₁' : ℕ) : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁' := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) hr
  have hϱm : (L : ℝ) ^ 𝔭.m₁' ≤ ϱ := (Nat.cast_pow L 𝔭.m₁').symm.trans_le (hLr.trans hϱ)
  have hgeom' : IsMultiscaleGeometry L k Ω' := hgeom.image_castSite hT
  have hsep' := lt_dist_image_castSite_of_lt_dist (L := L) (k := k) hT hsep
  have hmapP : ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
      Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U q) =
        plaquetteHolonomy (Pi.single · 1) (Matrix.specialUnitaryGroup.toUnitary ∘ U) q :=
    fun q ↦ by simp [plaquetteHolonomy, squareHolonomy]
  have hmapP' : ∀ q : LatticePlaquette
      (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) k)) (Fin 4),
      Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U' q) =
        plaquetteHolonomy (Pi.single · 1) (Matrix.specialUnitaryGroup.toUnitary ∘ U') q :=
    fun q ↦ by simp [plaquetteHolonomy, squareHolonomy]
  have hU' : ∀ q ∈ (univ.filter fun q : LatticePlaquette
      (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) k)) (Fin 4) ↦
        ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
          l.site ∈ S' ∨ l.site + Pi.single l.dir 1 ∈ S'),
      ‖((plaquetteHolonomy (Pi.single · 1) U' q : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω' q.site ^ 2 := fun q hq ↦ by
    have e : ‖((plaquetteHolonomy (Pi.single · 1) (Matrix.specialUnitaryGroup.toUnitary ∘ U') q :
        unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
        α / layerScale L k Ω' q.site ^ 2 :=
      norm_plaquetteHolonomy_castLink_sub_one_le_of_mem (A := Matrix (Fin n) (Fin n) ℂ) hT L k Ω S
        (Matrix.specialUnitaryGroup.toUnitary ∘ U) (ε := α) (fun q hq ↦ by
          rw [← hmapP q, Matrix.specialUnitaryGroup.coe_toUnitary]
          exact hU q hq) q hq
    rw [← hmapP' q, Matrix.specialUnitaryGroup.coe_toUnitary] at e
    exact e
  have hSsep' := lt_dist_image_castSite_of_forall_not_mem hT hSsep
  have hQ' := hQ.trans (congrArg Matrix.of (funext fun r ↦ funext fun s ↦
    congrArg (fun F ↦ (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) * ((tracelessComplexBasis β).repr F) r.2)
      (fderiv_straightenedIterate_towerSize_castLink 2 (p - k) k p (by omega)
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
        (Fin.is_le r.1.1.1.1)
        ⟨towerIndex L (towerSize L 2 (p - k)) k (k - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩
        ⟨s.1.1, s.1.2⟩ (tracelessComplexBasis β s.2)).symm))
  have hΦ : (fun c x ↦ meanContourFrame L (towerSize L 2 (p - k)) β hβ hcβ
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U')
        (layer k Ω' c) x) =
      fun c x ↦ meanContourFrame L 2 β hβ hcβ
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
        (layer k Ω' c)
        (castSite (Fin 4) (towerSize L (towerSize L 2 (p - k)) k) (towerSize L 2 p) x) :=
    funext fun c ↦ funext fun x ↦ meanContourFrame_towerSize_castSite β hβ hcβ 2 (p - k) k p
      (by omega) (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
      (layer_le k Ω' c) x
  have hK := congrArg (cellKernelMatrix L k Ω') hΦ
  have hS' : Ω' 1 ⊆ S' := Finset.image_subset_image hS
  have H1 := H (towerSize L 2 (p - k)) k hN k Ω' hgeom' le_rfl ϱ hϱm hsep' o ho ho' U' α hα hαε
    S' hS' hSsep' hU' Q hQ' a
  rw [hK] at H1
  exact H1

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le_of_mem

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_volumeFloor_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_volumeFloor_of_mem
