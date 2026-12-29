/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRowsOn
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTracelessLeaf
public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTracelessPremisesWitness

/-!
# The rows of the straightened average on a domain of the leaf's torus

`eventuallyChosenAt_isLevelBondRowsOn_of_layer` at a fixed basis and `q > 0`, with its constants
discharged by the letters of the order of choice
(`eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le`), and on the leaf's torus `(ℤ/2L^p)⁴` at the
levels `volumeFloor L y + k ≤ p`, with the rows and the
mean-contour frame of the leaf's own tower over `2` on the bonds meeting the cast domain
(`eventuallyChosenAt_isLevelBondRowsOn_of_volumeFloor`). Its premises hold together at a curved
field with the proper domain `S = Ω₁` (`exists_premises_isLevelBondRowsOn_of_volumeFloor_witness`).
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

open Multiscale in
open scoped _root_.Matrix in
/-- **The rows on a domain at the letters of the order**
(`eventuallyChosenAt_isLevelBondRowsOn_of_layer` at a fixed basis and `q > 0`, its constants, chosen
from `L` alone, discharged by the letters chosen after them): far enough along the order with the
class constant, on every torus `(ℤ/L^K N)⁴` with
`L^{m'₁} ≤ N`, for every separation `ϱ ≥ L^{m'₁}`, `L² α ≤ εᵥ` and every domain `S ⊇ Ω₁`. -/
theorem eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le (n : ℕ) [NeZero n] {κ : Type}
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
  refine EventuallyChosenAt.of_le_pow_m₁' (eventuallyChosenAt_isLevelBondRowsOn_of_layer n)
    fun L hB ↦ ?_
  by_cases hL : 2 ≤ L
  · obtain ⟨ε₁, hε₁, H⟩ := @hB ⟨by omega⟩ hL
    obtain ⟨KQ, hKQ, HK⟩ := H β hβ hcβ
    obtain ⟨ε₀, hε₀, -, H'⟩ := HK q hq
    refine ⟨2 * (Fintype.card (Fin 4) + 1) * L + 2, ε₀, hε₀, fun 𝔭 εᵥ γ hD _ he _ _ ↦
      ⟨KQ, hKQ, fun N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαε hU S hS Q hQ a ↦ ?_⟩⟩
    have hLm : ((L ^ 𝔭.m₁' : ℕ) : ℝ) = (L : ℝ) ^ 𝔭.m₁' := Nat.cast_pow L 𝔭.m₁'
    have h2 : (2 : ℝ) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) :=
      (le_add_of_nonneg_left (by positivity)).trans hD
    have hN2 : 2 ≤ N := (by exact_mod_cast h2 : 2 ≤ L ^ 𝔭.m₁').trans hN
    have hϱ' : (2 * (Fintype.card (Fin 4) + 1) * L : ℝ) ≤ ϱ :=
      (le_add_of_nonneg_right zero_le_two).trans (hD.trans (hLm.trans_le hϱ))
    exact H' N K hN2 k Ω hgeom hkK ϱ hϱ' hsep o ho ho' U α hα (hαε.trans he) hU S hS Q hQ a
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ hL' ↦ absurd hL' hL⟩

open Multiscale in
open scoped _root_.Matrix in
/-- **The rows on a domain on the leaf's torus**
(`eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le` at the levels read by the representation,
`volumeFloor L y + k ≤ p`): far enough along the order
with the class constant, for a multiscale geometry `Ω` of depth `k` of the leaf's torus `(ℤ/2L^p)⁴`
separated by `ϱ L^j`, `ϱ ≥ R₁ = L^{r'₁}`, a special unitary field with `L² α ≤ εᵥ` and a domain
`S ⊇ Ω₁`, the leaf's own rows (at the levels `p - j`) of the bonds meeting the cast domain `S'` are
in `IsLevelBondRowsOn S'` at the cast domains `Ω'` and the cast field `U'` of the tower of depth
`k` over `N' = 2 L^{p-k}`, with the leaf's mean-contour frame. -/
theorem eventuallyChosenAt_isLevelBondRowsOn_of_volumeFloor (n : ℕ) [NeZero n] {κ : Type}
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
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω q.site ^ 2) →
      ∀ S : Finset (Fin 4 → ZMod (towerSize L 2 p)), Ω 1 ⊆ S →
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
  refine ((eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le n β hβ hcβ hq).and
    (Hm.and Hm')).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨KQ, hKQ, H⟩ := @h.1 hinst hL
  refine ⟨KQ, hKQ, fun p k N' _ y hN' hfl Ω hgeom ϱ hϱ hsep o ho ho' U α hα hαε hU S hS ↦ ?_⟩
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
  have hU' : ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L (towerSize L 2 (p - k)) k)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) U' q : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω' q.site ^ 2 := fun q ↦ by
    have e := norm_plaquetteHolonomy_castLink_sub_one_le
      (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) hT L k Ω U (ε := α)
      (fun q ↦ by rw [Matrix.specialUnitaryGroup.coe_toUnitary]; exact hU q) q
    rwa [Matrix.specialUnitaryGroup.coe_toUnitary] at e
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
    hU' S' hS' Q hQ' a
  rw [hK] at H1
  exact H1

open Multiscale in
/-- **The premises of `eventuallyChosenAt_isLevelBondRowsOn_of_volumeFloor` hold together at a
curved field with a proper domain** (`SU(2)`, the leaf's torus at depth one,
`p = volumeFloor L y + 1`, `ϱ = R₁`, `S = Ω₁` the block of the origin), at every value of the
letters of the order. Exercises: (iii) curvature `U(∂p) ≠ 1` at the plaquette `⟨0, 0, 1⟩` of
`0 ∈ S`, and `S ≠ univ` (stated); (i) premise satisfiability for the rest (the separation premise
is vacuous at depth one). -/
theorem exists_premises_isLevelBondRowsOn_of_volumeFloor_witness :
    ∃ β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)),
      (∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 2 else 0) ∧
      ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (𝔭 : BalabanParameters) (εᵥ y : ℝ), 0 < εᵥ →
      ∃ (p : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (ϱ : ℝ)
        (U : LevelField (Fin 4) (Fin 2) L 2 p) (α : ℝ),
        𝔭.volumeFloor L y + 1 ≤ p ∧ IsMultiscaleGeometry L 1 Ω ∧ (L : ℝ) ^ 𝔭.r₁' ≤ ϱ ∧
        (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
          ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L 2 p)))).dist x y : ℝ)) ∧
        0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ εᵥ ∧
        (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω q.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
        (0 : Fin 4 → ZMod (towerSize L 2 p)) ∈ Ω 1 ∧ Ω 1 ≠ univ := by
  refine ⟨Matrix.pauliTracelessBasis, fun a a' ↦ by
      rw [Matrix.coe_pauliTracelessBasis, Matrix.coe_pauliTracelessBasis]
      exact Matrix.trace_pauli_mul_pauli a a', fun L _ hL 𝔭 εᵥ y hεᵥ ↦ ?_⟩
  obtain ⟨Ω, U, α, hgeom, hl0, ⟨z, hz⟩, hα, hαε, hU, hcurv⟩ :=
    exists_curved_field_blockOfOrigin hL hεᵥ 2 (𝔭.volumeFloor L y + 1) le_rfl (by omega)
  have hmem : ∀ x, x ∈ Ω 1 ↔ 1 ≤ layer 1 Ω x := fun x ↦
    mem_iff_le_layer (x := x) hgeom.nested le_rfl le_rfl
  refine ⟨𝔭.volumeFloor L y + 1, Ω, (L : ℝ) ^ 𝔭.r₁', U, α, le_rfl, hgeom, le_rfl,
    fun j h1 h2 ↦ absurd h2 (by omega), hα, hαε, hU, hcurv, (hmem 0).2 hl0.ge, fun hΩ ↦ ?_⟩
  have hz1 := (hmem z).1 (hΩ ▸ mem_univ z)
  omega

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_pow_m₁'_le

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_volumeFloor' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_volumeFloor

/-- info:
'LatticeGauge.exists_premises_isLevelBondRowsOn_of_volumeFloor_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_premises_isLevelBondRowsOn_of_volumeFloor_witness
