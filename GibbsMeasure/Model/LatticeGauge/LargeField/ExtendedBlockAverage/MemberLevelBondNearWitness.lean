/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondEntry
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRead
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRowNear
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.TracelessDiagonal
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PauliTracelessBasis
public import GibbsMeasure.Model.LatticeGauge.SingleLink
public import GibbsMeasure.Model.LatticeGauge.FaceExtension
import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondNearLayer

/-!
# The field `near` of the rows at a curved field

`eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_witness`: the premises of
`eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer` hold together at a curved
`SU(2)` field of a two-layer geometry, for every `q > 0`, and its conclusion there.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

open Multiscale Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint in
open scoped _root_.Matrix in
/-- **The field `near` at a curved field of a two-layer geometry** (`SU(2)`, `d = 4`, `N ≥ 4`,
`K ≥ 1`): the Pauli basis meets the trace premise; for every orthogonal basis and every `q > 0`,
the depth-one geometry of the block of the origin, `ϱ = 9 L`, `α = min ε₀ 1 L^{-2}` and the field
`diag(e^{iθ}, e^{-iθ})`, `θ = α L^{-2}`, on the link `⟨0, 0⟩` and `1` elsewhere meet the premises
of `eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer` together at the threshold
`ε₀(q)`, and every row is within `q` of one unitary image of the covariant line sums there.

Exercises: (iii) the field is curved (`U(∂p) ≠ 1` at the plaquette `⟨0, 0, 1⟩`, stated); (i)
premise satisfiability for the rest (the separation premise is vacuous at depth one). -/
theorem eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_witness :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧
      (∃ β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)),
        ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 2 else 0) ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
        (hβ : ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace =
          if a = a' then cβ else 0) (hcβ : cβ ≠ 0) (q : ℝ), 0 < q →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ ∀ (N K : ℕ) [NeZero N], 4 ≤ N → 1 ≤ K →
      ∃ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))) (ϱ : ℝ)
        (U : LevelField (Fin 4) (Fin 2) L N K) (α : ℝ),
        IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ (∃ y, layer 1 Ω y = 0) ∧
        9 * (L : ℝ) ≤ ϱ ∧
        (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
          ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) ∧
        0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ ε₀ ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
        ∀ (Q : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L 1 Ω × κ)
            (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ),
          Q = Matrix.of (fun
            (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L 1 Ω × κ)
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
        ∀ c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L 1 Ω,
          ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
            ∀ v : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ → ℂ,
            ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) -
                (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
                  (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ (List.finRange 4) L 1 Ω
                    (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
                      (Matrix.specialUnitaryGroup.toUnitary (U l))) *ᵥ v) (c, i)))‖ ^ 2 ≤
              q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card (Fin 4) + 2) *
                ∑ x ∈ univ.filter (fun x : (Fin 4 → ZMod (towerSize L N K)) × Fin 4 ↦
                  ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
                    (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                      (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                  ‖euclideanField v x‖ ^ 2 := by
  refine (eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer 2).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, H⟩ := @h hinst hL
  refine ⟨ε₁, hε₁, ⟨Matrix.pauliTracelessBasis, fun a a' ↦ by
      rw [Matrix.coe_pauliTracelessBasis, Matrix.coe_pauliTracelessBasis]
      exact Matrix.trace_pauli_mul_pauli a a'⟩, fun {κ} _ _ cβ β hβ hcβ q hq ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hε₀₁, H'⟩ := H β hβ hcβ q hq
  refine ⟨ε₀, hε₀, hε₀₁, fun N K _ hN hK ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hLK : L ≤ L ^ K :=
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ K := pow_le_pow_right₀ hL0 hK
  have hLn : L < towerSize L N K := by
    rw [towerSize_eq]
    nlinarith
  have hLd : L ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (dvd_pow_self L (by omega)) N
  have h2n : 2 ≤ towerSize L N K := by omega
  have hm0 : 0 < min ε₀ 1 := lt_min hε₀ one_pos
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min ε₀ 1 / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos hm0 (by positivity)
  have hαε : (L : ℝ) ^ 2 * α ≤ ε₀ := by
    rw [hα, mul_div_cancel₀ _ (by positivity)]
    exact min_le_left _ _
  have hα1 : α ≤ 1 := by
    rw [hα]
    exact (div_le_self hm0.le (one_le_pow₀ hLR)).trans (min_le_right _ _)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = α / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact div_pos hα0 (by positivity)
  have hθα : θ ≤ α := by
    rw [hθ]
    exact div_le_self hα0.le (one_le_pow₀ hLR)
  have hθπ : θ < Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨g, hg⟩ : ∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, g = expI (diagonalSub 0 1 θ) :=
    ⟨_, rfl⟩
  have hgθ : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ θ := by
    rw [hg]
    exact (norm_expI_diagonalSub_sub_one_le 0 1 _).trans (abs_of_pos hθ0).le
  have hinv (P : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      ‖((P⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ =
        ‖(P : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
    have e := CStarRing.norm_coe_unitary_inv_sub_one (Matrix.specialUnitaryGroup.toUnitary P)
    rwa [← map_inv, Matrix.specialUnitaryGroup.coe_toUnitary,
      Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have hgeom := isMultiscaleGeometry_blockOfOrigin (ι := Fin 4) (by omega : 1 ≤ L) hLd
  obtain ⟨hl0, -, hy⟩ := layer_blockOfOrigin (ι := Fin 4) (by omega : 1 ≤ L) hLn
  have hsep : ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ (fun j ↦ if j = 1 then univ.filter
      (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) j,
      ∀ y ∈ (fun j ↦ if j = 1 then univ.filter
        (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) (j + 1),
      (9 * (L : ℝ)) * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j h1 h2 ↦ absurd h2 (by omega)
  have hU : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g) p :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        α / layerScale L 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
          p.site ^ 2 := by
    intro p
    have hθp : θ ≤ α / layerScale L 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
        p.site ^ 2 := by
      rw [hθ]
      refine div_le_div_of_nonneg_left hα0.le (pow_pos (layerScale_pos hL0 _) 2) ?_
      refine pow_le_pow_left₀ (layerScale_pos hL0 _).le ?_ 2
      rw [layerScale]
      exact (pow_le_pow_right₀ hLR (layer_le _ _ _)).trans_eq (pow_one _)
    refine le_trans ?_ hθp
    rcases plaquetteHolonomy_mulSingle_eq_one_or_eq_or_eq_inv (Pi.single · 1)
      (pi_single_ne_zero h2n)
      (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g p with e | e | e
    · rw [e, OneMemClass.coe_one, sub_self, _root_.norm_zero]
      exact hθ0.le
    · rw [e]
      exact hgθ
    · rw [e, hinv]
      exact hgθ
  have hcurv : plaquetteHolonomy (Pi.single · 1)
      (Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g)
      ⟨0, 0, 1, by decide⟩ ≠ 1 := by
    rw [plaquetteHolonomy_mulSingle_base (Pi.single · 1) (show (0 : Fin 4) < 1 by decide)
      (pi_single_ne_zero h2n 1), hg]
    exact expI_diagonalSub_ne_one (by decide) (by rwa [abs_of_pos hθ0])
      (by rwa [abs_of_pos hθ0])
  refine ⟨fun j ↦ if j = 1 then univ.filter
      (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ,
    9 * (L : ℝ),
    Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g, α, hgeom,
    hl0, ⟨_, hy⟩, le_rfl, hsep, hα0.le, hαε, hU, hcurv, fun Q hQ c ↦ ?_⟩
  exact H' N K hN 1 _ hgeom hK _ le_rfl hsep (List.finRange 4) (List.nodup_finRange 4)
    (fun μ ↦ List.mem_finRange μ) _ α hα0.le hαε hU Q hQ c

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_witness
