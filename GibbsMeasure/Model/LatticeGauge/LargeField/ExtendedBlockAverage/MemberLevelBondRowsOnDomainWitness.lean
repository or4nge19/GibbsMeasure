/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRowsOnDomain
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletNonpositiveWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianCoerciveLocalWitness

/-!
# The rows on a domain at a field with a plaquette of holonomy `-1` outside it

`eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem_witness`: the premises of
`eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem` hold together at an `SU(2)` field with a
plaquette of holonomy `-1` outside the domain, where the plaquette bound fails on the torus.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

open scoped _root_.Matrix in
/-- **The rows on a domain at a field with a plaquette of holonomy `-1` outside it** (`SU(2)`,
`d = 4`, `K = 1`): at the depth-one geometry of the block of the origin, the box `S` of half-width
`r > 10 L`, `α = min ε₀ 1 L^{-2}` and the field `-1` on the links transverse to the direction `0`
based on the hyperplane `x 0 = r + 2 L` and `1` elsewhere, the premises of
`eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem` hold together and the rows of the bonds
meeting `S` are in the class on `S`. Exercises: (iii) a plaquette has holonomy `-1` and the
plaquette bound fails on the torus (both stated), so `eventuallyChosenAt_isLevelBondRowsOn_of_layer`
does not apply; (i) for the rest (the field is `1` on the links meeting `S`, and the separation of
the layers is vacuous at depth one). -/
theorem eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem_witness :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧
      (∃ β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)),
        ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 2 else 0) ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
        (hβ : ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace =
          if a = a' then cβ else 0) (hcβ : cβ ≠ 0), ∃ KQ : ℝ, 0 ≤ KQ ∧ ∀ q : ℝ, 0 < q →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ ∀ (r N : ℕ) [NeZero N], 10 * L < r →
        2 * r + 3 * L ≤ L * N →
      ∃ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N 1)))
        (S : Finset (Fin 4 → ZMod (towerSize L N 1)))
        (U : LevelField (Fin 4) (Fin 2) L N 1) (α : ℝ),
        IsMultiscaleGeometry L 1 Ω ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
        (∀ x ∉ S, ∀ y ∈ Ω 1, 2 * (Fintype.card (Fin 4) + 1) * (L : ℝ) <
          ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N 1)))).dist x y : ℝ)) ∧
        0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ ε₀ ∧
        (∀ p ∈ (univ.filter fun p : LatticePlaquette (Fin 4 → ZMod (towerSize L N 1)) (Fin 4) ↦
            ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
              l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω p.site ^ 2) ∧
        (∃ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N 1)) (Fin 4),
          ((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) = -1) ∧
        ¬ (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N 1)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω p.site ^ 2) ∧
        ∀ (Q : Matrix (LevelBond S L 1 Ω × κ)
            (((Fin 4 → ZMod (towerSize L N 1)) × Fin 4) × κ) ℂ),
          Q = Matrix.of (fun (w : LevelBond S L 1 Ω × κ)
            (p : ((Fin 4 → ZMod (towerSize L N 1)) × Fin 4) × κ) ↦
              (L : ℂ) ^ (4 * (w.1.1.1.1 : ℕ)) *
              (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
                straightenedIterate L N (1 - (w.1.1.1.1 : ℕ)) (1 - (1 - (w.1.1.1.1 : ℕ)))
                  (cast (levelFieldUnits_cast_eq L N (Nat.sub_le 1 (w.1.1.1.1 : ℕ)))
                    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U))
                    a ⟨towerIndex L N 1 (1 - (w.1.1.1.1 : ℕ)) w.1.1.1.2, w.1.1.2⟩) 0
                (Pi.single (castLink (towerSize L N 1)
                  (towerSize L N (1 - (w.1.1.1.1 : ℕ) + (1 - (1 - (w.1.1.1.1 : ℕ)))))
                    ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) w.2) →
        ∀ a : ℝ, IsLevelBondRowsOn S L 1 Ω (List.finRange 4) (fun l ↦
          Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L 1 Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U)
            (layer 1 Ω c) x)) a (Fintype.card (Fin 4) + 1) q KQ Q := by
  refine (eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem 2).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, H⟩ := @h hinst hL
  refine ⟨ε₁, hε₁, ⟨Matrix.pauliTracelessBasis, fun a a' ↦ by
      rw [Matrix.coe_pauliTracelessBasis, Matrix.coe_pauliTracelessBasis]
      exact Matrix.trace_pauli_mul_pauli a a'⟩, fun {κ} _ _ cβ β hβ hcβ ↦ ?_⟩
  obtain ⟨KQ, hKQ, HK⟩ := H β hβ hcβ
  refine ⟨KQ, hKQ, fun q hq ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hε₀₁, H'⟩ := HK q hq
  refine ⟨ε₀, hε₀, hε₀₁, fun r N _ hr hNr ↦ ?_⟩
  have hL0 : 0 < L := by omega
  have hn : 2 * r + 3 * L ≤ towerSize L N 1 := by
    change 2 * r + 3 * L ≤ L * N
    exact hNr
  have hN : 2 ≤ N := by
    by_contra h2
    have h1 : N ≤ 1 := by omega
    have h3 : L * N ≤ L := by nlinarith
    omega
  obtain ⟨Ω, hΩd⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N 1)),
      Ω = fun j ↦ if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ :=
    ⟨_, rfl⟩
  have hgeom : IsMultiscaleGeometry L 1 Ω := by
    rw [hΩd]
    exact isMultiscaleGeometry_blockOfOrigin (by omega)
      (by change L ∣ L * N; exact dvd_mul_right L N)
  have hΩ1 : ∀ y ∈ Ω 1, blockCorner L 1 y = 0 := fun y hy ↦ by
    rw [hΩd] at hy
    simpa using hy
  have hv1 : (1 : ZMod (towerSize L N 1)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h1n : (1 : ZMod (towerSize L N 1)) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [hv1, ZMod.val_zero] at h'
    exact one_ne_zero h'
  obtain ⟨x₀, hx₀d⟩ : ∃ x₀ : Fin 4 → ZMod (towerSize L N 1),
      x₀ = Pi.single 0 ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1)) := ⟨_, rfl⟩
  have hx₀ : x₀ 0 + 1 = ((r + 2 * L : ℕ) : ZMod (towerSize L N 1)) := by
    rw [hx₀d, Pi.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  obtain ⟨S, hSd⟩ : ∃ S : Finset (Fin 4 → ZMod (towerSize L N 1)),
      S = univ.filter fun x ↦ ∀ μ, (x μ + (r : ZMod (towerSize L N 1))).val < 2 * r + 2 * L :=
    ⟨_, rfl⟩
  have hS : ∀ z ∈ S, z 0 ≠ x₀ 0 + 1 := fun z hz hzμ ↦ by
    rw [hSd] at hz
    have h' := (mem_filter.1 hz).2 0
    rw [hzμ, hx₀, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at h'
    omega
  have hΩS : Ω 1 ⊆ S := fun y hy ↦ by
    have hy0 := hΩ1 y hy
    rw [hSd]
    refine mem_filter.2 ⟨mem_univ _, fun μ ↦ ?_⟩
    have hyv := val_lt_of_blockCorner_one_eq_zero hL0 hy0 μ
    have hvr : ((r : ℕ) : ZMod (towerSize L N 1)).val = r := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_add, hvr, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 * (Fintype.card (Fin 4) + 1) * (L : ℝ) <
      ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N 1)))).dist x y : ℝ) := fun x hx y hy ↦ by
    have h0 := lt_torusDist_of_not_forall_val_add_lt hL0 hn
      (fun h ↦ hx (by rw [hSd]; exact mem_filter.2 ⟨mem_univ _, h⟩)) (hΩ1 y hy)
    rw [torusDist_eq_dist] at h0
    have hr' : (10 * L : ℝ) < r := by exact_mod_cast hr
    have h10 : 2 * (Fintype.card (Fin 4) + 1) * (L : ℝ) = 10 * L := by
      simp only [Fintype.card_fin]
      norm_num
    rw [h10]
    exact hr'.trans h0
  have hSne : S ≠ univ := fun h ↦ hS (x₀ + Pi.single 0 1) (by rw [h]; exact mem_univ _)
    (by simp)
  have hm2 : Even (Fintype.card (Fin 2)) := by
    rw [Fintype.card_fin]
    exact even_two
  obtain ⟨U, hUd⟩ : ∃ U : LevelField (Fin 4) (Fin 2) L N 1, U = fun l ↦
      if l.dir ≠ 0 ∧ l.site 0 = x₀ 0 + 1 then
        (⟨-1, Matrix.neg_one_mem_specialUnitaryGroup_of_even hm2⟩ :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) else 1 := ⟨_, rfl⟩
  have hUW : (fun l : LatticeLink (Fin 4 → ZMod (towerSize L N 1)) (Fin 4) ↦
      if l.dir ≠ 0 ∧ l.site 0 = x₀ 0 + 1 then (-1 : unitary (Matrix (Fin 2) (Fin 2) ℂ)) else 1) =
      Matrix.specialUnitaryGroup.toUnitary ∘ U := by
    funext l
    rw [hUd]
    dsimp only [Function.comp_apply]
    split_ifs
    · exact Subtype.ext (by simp; rfl)
    · exact (map_one _).symm
  have hmap : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N 1)) (Fin 4),
      ((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = ((plaquetteHolonomy (Pi.single · 1)
          (fun l : LatticeLink (Fin 4 → ZMod (towerSize L N 1)) (Fin 4) ↦
            if l.dir ≠ 0 ∧ l.site 0 = x₀ 0 + 1 then (-1 : unitary (Matrix (Fin 2) (Fin 2) ℂ))
              else 1) p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro p
    rw [hUW, ← Matrix.specialUnitaryGroup.coe_toUnitary]
    congr 1
  have hP1 : ∀ p ∈ (univ.filter fun p : LatticePlaquette (Fin 4 → ZMod (towerSize L N 1)) (Fin 4) ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      ((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = 1 := fun p hp ↦ by
    have hW1 : plaquetteHolonomy (Pi.single · 1)
        (fun l : LatticeLink (Fin 4 → ZMod (towerSize L N 1)) (Fin 4) ↦
          if l.dir ≠ 0 ∧ l.site 0 = x₀ 0 + 1 then (-1 : unitary (Matrix (Fin 2) (Fin 2) ℂ))
            else 1) p = 1 :=
      plaquetteHolonomy_eq_one_of_forall_mem_pathLinks p fun l hl ↦
        hyperplaneField_eq_one_of_mem x₀ 0 hS l ((mem_filter.1 hp).2 l hl)
    rw [hmap, hW1]
    rfl
  have hneg : ((plaquetteHolonomy (Pi.single · 1) U ⟨x₀, 0, 1, by decide⟩ :
      Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    have hW := plaquetteHolonomy_hyperplaneField_eq_neg_one (A := Matrix (Fin 2) (Fin 2) ℂ) h1n
      x₀ 0 (⟨x₀, 0, 1, by decide⟩ : LatticePlaquette (Fin 4 → ZMod (towerSize L N 1)) (Fin 4))
      (by rw [pathLinks_squareWord]; simp)
    rw [hmap, hW]
    rfl
  obtain ⟨α, hαd⟩ : ∃ α : ℝ, α = min ε₀ 1 / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hα : 0 ≤ α := by
    rw [hαd]
    exact div_nonneg (le_min hε₀.le zero_le_one) (sq_nonneg _)
  have hαε : (L : ℝ) ^ 2 * α ≤ ε₀ := by
    rw [hαd, mul_div_cancel₀ _ (by positivity)]
    exact min_le_left _ _
  have hα4 : α ≤ 1 / 4 := by
    rw [hαd]
    calc min ε₀ 1 / (L : ℝ) ^ 2 ≤ 1 / (L : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hUS : ∀ p ∈ (univ.filter fun p : LatticePlaquette (Fin 4 → ZMod (towerSize L N 1))
      (Fin 4) ↦ ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω p.site ^ 2 := fun p hp ↦ by
    rw [hP1 p hp, sub_self, _root_.norm_zero]
    exact div_nonneg hα (sq_nonneg _)
  have hnorm : ‖(-1 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ = 2 := by
    calc ‖(-1 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) + 1‖ := by
          rw [norm_sub_rev, sub_neg_eq_add]
      _ = ‖(2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by rw [two_smul]
      _ = 2 := by rw [norm_smul, norm_one, mul_one]; norm_num
  have hlt : α / layerScale L 1 Ω x₀ ^ 2 <
      ‖((plaquetteHolonomy (Pi.single · 1) U ⟨x₀, 0, 1, by decide⟩ :
        Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
    rw [hneg, hnorm]
    exact (div_le_self hα (one_le_pow₀ (one_le_layerScale (by omega) _))).trans_lt
      (by linarith)
  exact ⟨Ω, S, U, α, hgeom, hΩS, hSne, hsepS, hα, hαε, hUS, ⟨_, hneg⟩,
    fun hall ↦ absurd (hall ⟨x₀, 0, 1, by decide⟩) (not_le.2 hlt),
    fun Q hQ a ↦ H' N 1 hN 1 Ω hgeom le_rfl _ le_rfl (fun j hj hj1 ↦ absurd hj1 (by omega))
      (List.finRange 4) (List.nodup_finRange 4) (fun μ ↦ List.mem_finRange μ) U α hα hαε S hΩS
      hsepS hUS Q hQ a⟩

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRowsOn_of_layer_of_mem_witness
