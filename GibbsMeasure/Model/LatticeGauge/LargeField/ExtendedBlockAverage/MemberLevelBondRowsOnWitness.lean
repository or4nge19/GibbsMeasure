/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRowsOn
public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTracelessPremisesWitness

/-!
# The rows of the straightened average on a proper domain at a curved field

`eventuallyChosenAt_isLevelBondRowsOn_of_layer_witness`: the premises of
`eventuallyChosenAt_isLevelBondRowsOn_of_layer` hold together at a curved `SU(2)` field with the
proper domain `S = Ω₁`, and the rows of the bonds meeting `S` are in the class on `S`.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

open Multiscale in
open scoped _root_.Matrix in
/-- **The rows in `IsLevelBondRowsOn` on a proper domain at a curved field** (`SU(2)`, `d = 4`,
`N ≥ 2`, `K ≥ 1`): with the Pauli basis, the depth-one geometry and the field of
`exists_curved_field_blockOfOrigin` and `S = Ω₁`, the premises of
`eventuallyChosenAt_isLevelBondRowsOn_of_layer` hold together at `ε₀(q)`, and the rows are in the
class on `S`. Exercises: (iii) curved at the plaquette `⟨0, 0, 1⟩` of `0 ∈ S`, and `S ≠ univ`
(stated); (i) for the rest (the separation premise is vacuous at depth one). -/
theorem eventuallyChosenAt_isLevelBondRowsOn_of_layer_witness :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧
      (∃ β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)),
        ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 2 else 0) ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
        (hβ : ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace =
          if a = a' then cβ else 0) (hcβ : cβ ≠ 0), ∃ KQ : ℝ, 0 ≤ KQ ∧ ∀ q : ℝ, 0 < q →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ ∀ (N K : ℕ) [NeZero N], 2 ≤ N → 1 ≤ K →
      ∃ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K)))
        (U : LevelField (Fin 4) (Fin 2) L N K) (α : ℝ),
        IsMultiscaleGeometry L 1 Ω ∧ (0 : Fin 4 → ZMod (towerSize L N K)) ∈ Ω 1 ∧
        Ω 1 ≠ univ ∧ 0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ ε₀ ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
        ∀ (Q : Matrix (LevelBond (Ω 1) L 1 Ω × κ)
            (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ),
          Q = Matrix.of (fun (r : LevelBond (Ω 1) L 1 Ω × κ)
            (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦
              (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
              (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
                straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
                  (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U))
                    a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
                (Pi.single (castLink (towerSize L N K)
                  (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                    ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) →
        ∀ a : ℝ, IsLevelBondRowsOn (Ω 1) L 1 Ω (List.finRange 4) (fun l ↦
          Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L 1 Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U)
            (layer 1 Ω c) x)) a (Fintype.card (Fin 4) + 1) q KQ Q := by
  refine (eventuallyChosenAt_isLevelBondRowsOn_of_layer 2).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, H⟩ := @h hinst hL
  refine ⟨ε₁, hε₁, ⟨Matrix.pauliTracelessBasis, fun a a' ↦ by
      rw [Matrix.coe_pauliTracelessBasis, Matrix.coe_pauliTracelessBasis]
      exact Matrix.trace_pauli_mul_pauli a a'⟩, fun {κ} _ _ cβ β hβ hcβ ↦ ?_⟩
  obtain ⟨KQ, hKQ, HK⟩ := H β hβ hcβ
  refine ⟨KQ, hKQ, fun q hq ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hε₀₁, H'⟩ := HK q hq
  refine ⟨ε₀, hε₀, hε₀₁, fun N K _ hN hK ↦ ?_⟩
  obtain ⟨Ω, U, α, hgeom, hl0, ⟨y, hy⟩, hα, hαε, hU, hcurv⟩ :=
    exists_curved_field_blockOfOrigin hL hε₀ N K hN hK
  have hmem : ∀ x, x ∈ Ω 1 ↔ 1 ≤ layer 1 Ω x := fun x ↦
    mem_iff_le_layer (x := x) hgeom.nested le_rfl le_rfl
  have hsep : ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      (2 * (Fintype.card (Fin 4) + 1) * L : ℝ) * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j h1 h2 ↦ absurd h2 (by omega)
  refine ⟨Ω, U, α, hgeom, (hmem 0).2 hl0.ge, fun hΩ ↦ ?_, hα, hαε, hU, hcurv, fun Q hQ a ↦ ?_⟩
  · have hy1 := (hmem y).1 (hΩ ▸ mem_univ y)
    omega
  · exact H' N K hN 1 Ω hgeom hK _ le_rfl hsep (List.finRange 4) (List.nodup_finRange 4)
      (fun μ ↦ List.mem_finRange μ) U α hα hαε hU (Ω 1) subset_rfl Q hQ a

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_layer_witness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_layer_witness
