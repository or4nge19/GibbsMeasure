/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Reconstruction

/-!
# Transposition of the complex blocked reconstruction

The transpose of the blocked operator reverses the link and averaging phases and replaces
`γ` by `-γᵀ`. Consequently the left reconstruction `b Q F⁻¹`, transposed and multiplied by
the number of chamber sites per block, is the mean field for this dual spin representation.
These identities hold for arbitrary complex connections, including singular operators;
the inverse is Mathlib's matrix inverse. Balance is needed only for the diagonal part of
the Dirac stencil. No uniform block-size hypothesis is needed for the fine operator.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) (η b μ : ℝ)
  (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

include hw in
/-- The blocked transpose reverses both complex connections and transposes the spin
representation. The block projection needs no uniformity assumption on the partition. -/
theorem transpose_blockedOperatorC :
    (blockedOperatorC p γ w ρ β η b μ z ψ)ᵀ =
      blockedOperatorC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z⁻¹ ψ⁻¹ := by
  simp only [blockedOperatorC, terminalFineMaps, blockLiftUnits_mul_blockAverageUnits,
    ← chamberDiracC_eq_sum_bondDifferenceC p _ w ρ hw,
    transpose_add, transpose_smul, transpose_one, transpose_chamberDiracC,
    transpose_blockMeanUnits, Pi.inv_apply]

include hw in
/-- The transposed left field is the dual mean field divided by the block size. This
normalization follows from the average and lift and needs no inverse hypothesis. -/
theorem transpose_smul_blockAverageUnits_mul_inv_blockedOperatorC {N : ℕ}
    (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N) :
    ((b : ℂ) • (blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
        (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹))ᵀ =
      (N : ℂ)⁻¹ • meanFieldC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z⁻¹ ψ⁻¹ := by
  have hQ := transpose_blockAverageUnits_inv (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ v.1)⁻¹) hN
  simp only [inv_inv] at hQ
  rw [transpose_smul, transpose_mul, transpose_nonsing_inv,
    transpose_blockedOperatorC p γ w ρ β η b μ z ψ hw, hQ, Matrix.mul_smul]
  change (b : ℂ) • ((N : ℂ)⁻¹ • _) = (N : ℂ)⁻¹ • ((b : ℂ) • _)
  exact smul_comm _ _ _

include hw in
/-- On equal nonempty blocks, the barred mean field is the normalized transpose of the
left reconstruction. -/
theorem meanFieldC_neg_transpose_inv {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N) :
    meanFieldC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z⁻¹ ψ⁻¹ =
      (N : ℂ) • ((b : ℂ) • (blockAverageUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
          (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹))ᵀ := by
  rw [transpose_smul_blockAverageUnits_mul_inv_blockedOperatorC p γ w ρ β η b μ z ψ hw hN,
    smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN0), one_smul]

end AffineSignedPerm
