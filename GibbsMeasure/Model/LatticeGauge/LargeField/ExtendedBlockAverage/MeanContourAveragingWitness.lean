/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MeanContourAveraging
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.TracelessDiagonal
public import GibbsMeasure.Model.LatticeGauge.SingleLink
public import GibbsMeasure.Model.LatticeGauge.FaceExtension

/-!
# The mean-contour frame at a curved field

`eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame_witness`: the premises of the
uniform averaging of `eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame` hold together
at a curved `SU(2)` field of a two-layer geometry, and its conclusion holds there.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint

/-- **The mean-contour frame at a curved field of a two-layer geometry** (`SU(2)`, `d = 4`,
`N ≥ 2`, `K ≥ 1`, a basis `β` with `tr (β a β a') = c_β δ_{a a'}`, `c_β ≠ 0`, e.g. the Pauli basis
by `trace_pauliTracelessBasis_mul`): with the constants of
`eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame`, the depth-one geometry of the
block of the origin, the axial order `univ.toList`, the contour choice `contourFamily`,
`ε = min ε₁ 1` and the field `diag(e^{iθ}, e^{-iθ})`, `θ = ε L^{-2}`, on the link `⟨0, 0⟩` and
`1` elsewhere meet the premises of the uniform averaging together, the field is curved, and the
frame kernel is an averaging kernel within `C₀ ε` and an averaging of the cells there.

Exercises: (iii) the field is curved (`U(∂p) ≠ 1` at the plaquette `⟨0, 0, 1⟩` of the box of the
cell of the origin, of layer `1`, stated); (i) premise satisfiability for the rest (the separation
premise reads the levels `1 ≤ j < k` and is vacuous at depth one). -/
theorem eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame_witness
    {κ : Type*} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    (hβ : ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ γ ε₁ ϱ C₀ : ℝ, 0 < γ ∧ 0 < ε₁ ∧ 0 ≤ C₀ ∧
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N → 1 ≤ K →
      ∃ (U : LevelField (Fin 4) (Fin 2) L N K) (ε : ℝ),
        IsMultiscaleGeometry L 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) ∧
        2 * L ≤ L * N ∧
        (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ (fun j ↦ if j = 1 then univ.filter
            (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) j,
          ∀ y ∈ (fun j ↦ if j = 1 then univ.filter
            (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) (j + 1),
          ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) ∧
        0 < ε ∧ ε ≤ ε₁ ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
          ‖((Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
            ε / layerScale L 1 (fun j ↦ if j = 1 then univ.filter
              (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
              p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
        IsAveragingKernel (univ : Finset (Fin 4)).toList L 1 (fun j ↦ if j = 1 then univ.filter
            (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
          (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (fun c x ↦ meanContourFrame L N β hβ hcβ
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U)
            (layer 1 (fun j ↦ if j = 1 then univ.filter
              (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c) x)
          (C₀ * ε) ∧
        IsCellAverage L 1 (fun j ↦ if j = 1 then univ.filter
            (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
          (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))
          (cellKernelMatrix L 1 (fun j ↦ if j = 1 then univ.filter
            (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
            (fun c x ↦ meanContourFrame L N β hβ hcβ
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U)
              (layer 1 (fun j ↦ if j = 1 then univ.filter
                (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) c)
              x)) a γ := by
  refine (eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame 2 β hβ hcβ ha).mono
    fun L _ _ _ h ↦ ?_
  intro hinst hL
  obtain ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, hF⟩ := @h hinst hL
  refine ⟨γ, ε₁, ϱ, C₀, hγ, hε₁, hC₀, fun N K _ hN hK ↦ ?_⟩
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
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min ε₁ 1 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min hε₁ one_pos
  have hεε₁ : ε ≤ ε₁ := by rw [hε]; exact min_le_left _ _
  have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_right _ _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ε / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact div_pos hε0 (by positivity)
  have hθπ : θ < Real.pi := by
    have : θ ≤ ε := by
      rw [hθ]
      exact div_le_self hε0.le (one_le_pow₀ hLR)
    linarith [Real.pi_gt_three]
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
  have hsep : ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ (fun j ↦ if j = 1 then univ.filter
      (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) j,
      ∀ y ∈ (fun j ↦ if j = 1 then univ.filter
        (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j h1 h2 ↦ absurd h2 (by omega)
  have hU : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1)
        (Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g) p) :
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        ε / layerScale L 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
          p.site ^ 2 := by
    intro p
    rw [Matrix.specialUnitaryGroup.coe_toUnitary]
    have hθp : θ ≤ ε / layerScale L 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
        p.site ^ 2 := by
      rw [hθ]
      refine div_le_div_of_nonneg_left hε0.le (pow_pos (layerScale_pos hL0 _) 2) ?_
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
  have hM : 2 * L ≤ L * N := by rw [mul_comm 2]; exact Nat.mul_le_mul_left L hN
  have key := hF N K 1 _ hgeom hK hM hsep (univ : Finset (Fin 4)).toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily
    (Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g) ε hε0.le
    hεε₁ hU
  exact ⟨_, ε, hgeom, hM, hsep, hε0, hεε₁, hU, hcurv, key.1, key.2⟩

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame_witness
