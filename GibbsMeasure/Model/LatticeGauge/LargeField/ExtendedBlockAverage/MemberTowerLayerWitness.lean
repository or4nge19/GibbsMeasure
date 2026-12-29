/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRows
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerLayer
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.TracelessDiagonal
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PauliTracelessBasis
public import GibbsMeasure.Model.LatticeGauge.SingleLink
public import GibbsMeasure.Model.LatticeGauge.FaceExtension

/-!
# The rows and the background of the extended tower at one curved field

`eventuallyChosenAt_isLevelBondRows_and_extended_eq_witness`: the premises of
`eventuallyChosenAt_isLevelBondRows_of_layer` and of
`eventuallyChosenAt_extended_eq_finestComplexAverage_of_isLevelBond` hold together at a curved
`SU(2)` field of a two-layer geometry on every torus `(ℤ/L^K N)⁴`, `N ≥ 2`, for every `q > 0`: the
rows are in the class and the extended background is the complex tower on the blocks of every
bond, at the same field.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

open Multiscale Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint in
open scoped _root_.Matrix in
/-- **The rows in `IsLevelBondRows` and the extended background at one curved field**
(`SU(2)`, `d = 4`, `N ≥ 2`, `K ≥ 1`): for every orthogonal basis and every `q > 0`, the depth-one
geometry of the block of the origin, `ϱ = 2 (d + 1) L`, `α = min ε₀ 1 L^{-2}` with
`ε₀ ≤ εᵥ` and the field `diag(e^{iθ}, e^{-iθ})`, `θ = α L^{-2}`, on the link `⟨0, 0⟩` and `1`
elsewhere meet the premises of `eventuallyChosenAt_isLevelBondRows_of_layer` and of
`eventuallyChosenAt_extended_eq_finestComplexAverage_of_isLevelBond` together; the rows are in
the class and the extended background is the complex tower on the blocks of every bond.

Exercises: (iii) the field is curved (`U(∂p) ≠ 1` at the plaquette `⟨0, 0, 1⟩`, stated); (i)
premise satisfiability for the rest (the separation premise is vacuous at depth one). -/
theorem eventuallyChosenAt_isLevelBondRows_and_extended_eq_witness :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧
      (∃ β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)),
        ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 2 else 0) ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
        (hβ : ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace =
          if a = a' then cβ else 0) (hcβ : cβ ≠ 0), ∃ KQ : ℝ, 0 ≤ KQ ∧ ∀ q : ℝ, 0 < q →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ ε₀ ≤ εᵥ ∧ ∀ (N K : ℕ) [NeZero N], 2 ≤ N → 1 ≤ K →
      ∃ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))) (ϱ : ℝ)
        (U : LevelField (Fin 4) (Fin 2) L N K) (α : ℝ),
        IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ (∃ y, layer 1 Ω y = 0) ∧
        2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ ∧
        (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
          ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) ∧
        0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ ε₀ ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
        (∀ (Q : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L 1 Ω × κ)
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
        ∀ a : ℝ, IsLevelBondRows L 1 Ω (List.finRange 4) (fun l ↦
          Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L 1 Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U)
            (layer 1 Ω c) x)) a (Fintype.card (Fin 4) + 1) q KQ Q) ∧
        ∀ c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L 1 Ω,
        ∀ t, K - (c.1.1.1 : ℕ) ≤ t → t ≤ K →
        ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N t)) (Fin 4),
          (towerIndex L N t (K - (c.1.1.1 : ℕ)) l.site =
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 ∨
            towerIndex L N t (K - (c.1.1.1 : ℕ)) l.site =
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1) →
          (towerIndex L N t (K - (c.1.1.1 : ℕ)) (l.site + Pi.single l.dir 1) =
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 ∨
            towerIndex L N t (K - (c.1.1.1 : ℕ)) (l.site + Pi.single l.dir 1) =
              towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1) →
          Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
              (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
                (n := Fin 2) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin 2) L 𝔭.εBary) L)
                N K U t l)) =
            finestComplexAverage L N K t
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U) l := by
  have Hpos : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ self_mem_nhdsWithin
  refine ((eventuallyChosenAt_isLevelBondRows_of_layer 2).and
    ((eventuallyChosenAt_extended_eq_finestComplexAverage_of_isLevelBond 2).and Hpos)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  have hεᵥ : 0 < εᵥ := h.2.2
  obtain ⟨ε₁, hε₁, H⟩ := @h.1 hinst hL
  refine ⟨ε₁, hε₁, ⟨Matrix.pauliTracelessBasis, fun a a' ↦ by
      rw [Matrix.coe_pauliTracelessBasis, Matrix.coe_pauliTracelessBasis]
      exact Matrix.trace_pauli_mul_pauli a a'⟩, fun {κ} _ _ cβ β hβ hcβ ↦ ?_⟩
  obtain ⟨KQ, hKQ, HK⟩ := H β hβ hcβ
  refine ⟨KQ, hKQ, fun q hq ↦ ?_⟩
  obtain ⟨ε₀', hε₀', hε₀₁', H'⟩ := HK q hq
  obtain ⟨ε₀, hε₀d⟩ : ∃ e : ℝ, e = min ε₀' εᵥ := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := hε₀d ▸ lt_min hε₀' hεᵥ
  have hε₀n : ε₀ ≤ ε₀' := hε₀d ▸ min_le_left _ _
  have hε₀v : ε₀ ≤ εᵥ := hε₀d ▸ min_le_right _ _
  refine ⟨ε₀, hε₀, hε₀n.trans hε₀₁', hε₀v, fun N K _ hN hK ↦ ?_⟩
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
      (2 * (Fintype.card (Fin 4) + 1) * L : ℝ) * (L : ℝ) ^ j <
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
    2 * (Fintype.card (Fin 4) + 1) * L,
    Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g, α, hgeom,
    hl0, ⟨_, hy⟩, le_rfl, hsep, hα0.le, hαε, hU, hcurv, fun Q hQ a ↦ ?_, fun c ↦ ?_⟩
  · exact H' N K hN 1 _ hgeom hK _ le_rfl hsep (List.finRange 4) (List.nodup_finRange 4)
      (fun μ ↦ List.mem_finRange μ) _ α hα0.le (hαε.trans hε₀n) hU Q hQ a
  · exact @h.2.1 hinst hL N K _ hN 1 _ hgeom hK _ le_rfl hsep _ α hα0.le (hαε.trans hε₀v) hU c

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_isLevelBondRows_and_extended_eq_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isLevelBondRows_and_extended_eq_witness
