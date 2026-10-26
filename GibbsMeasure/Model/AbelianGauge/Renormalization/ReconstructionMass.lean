/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.LatticeGauge.GrassmannNorm

/-!
# The mass form after complex mean-field reconstruction

The two Grassmann legs use the actual reconstruction matrices. Their inverse estimates imply
the required field row bounds. The normalized fine-site measure cancels the mesh refinement
and the number of signed chamber labels, leaving one coarse volume times the spin multiplicity.
The two legs may have different spin matrices, connections, and averaging phases.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac ExteriorAlgebra LatticeGauge
open scoped NNReal

namespace AffineSignedPerm

/-- The normalized mass pairing of two actual mean fields, with row bounds discharged by their
unscaled inverse estimates. The factor for signed chamber labels cancels exactly. -/
theorem weightedCoeffNorm_map_massForm_meanFieldC_le
    {n ℓ J : ℕ} [NeZero ℓ] [NeZero J] {s B : Type*}
    [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]
    [LinearOrder (B × s)]
    [LinearOrder (((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s)]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (γ : Fin 2 → Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ : ℝ)
    (β : (Fin (n + 1) → ZMod (ℓ * J)) → B)
    (z : Fin 2 → CubicalCell (Fin (n + 1) → ZMod (ℓ * J)) (Fin (n + 1)) 1 → ℂ)
    (ψ : Fin 2 → (Fin (n + 1) → ZMod (ℓ * J)) → ℂˣ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {b c a : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ha : 0 ≤ a)
    {ω : B → B → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    {S : ℝ≥0}
    (hS : ∀ q, blockMajorantNorm ω
      (fun v : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s ↦ β v.1.1)
      (fun v ↦ β v.1.1)
      (terminalPropagatorMaps
        (chamberDiracC p (γ q) w ρ (ρ / 2 * ∑ i, w i + (ℓ : ℝ)⁻¹ * μ) (z q))
        (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ q v.1))
        (blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ q v.1)) ((ℓ : ℝ)⁻¹ * b)) ≤ S)
    (hψ : ∀ q x, ‖(((ψ q x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c) (m : ℂ) :
    weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) (fun _ ↦ a)
      (map (pairMap
        (meanFieldC p (γ 0) w ρ β (ℓ : ℝ)⁻¹ b μ (z 0) (ψ 0))ᵀ
        (meanFieldC p (γ 1) w ρ β (ℓ : ℝ)⁻¹ b μ (z 1) (ψ 1))ᵀ)
        (gaussianForm (@diagonal _ ℂ LinearOrder.toDecidableEq _ fun _ ↦
          m / ((ℓ : ℂ) ^ (n + 1) * Fintype.card (SignedPerm (Fin (n + 1))))))) ≤
      Fintype.card s * (J : ℝ) ^ (n + 1) * ‖m‖ *
        (a * b * ((ℓ : ℝ)⁻¹ * S) * c) ^ 2 := by
  have hℓ : 0 < (ℓ : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos ℓ))
  have hrow (q : Fin 2)
      (i : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s) :=
    sum_norm_meanFieldC_le (η := (ℓ : ℝ)⁻¹) (b := b) (S := S) p (γ q) w ρ β μ (z q) (ψ q)
    hw hℓ hb hc hw1 hwd (hS q) (hψ q) i
  apply weightedCoeffNorm_map_massForm_torus_le
    (d := n + 1) (ℓ := ℓ) (J := J) (T := SignedPerm (Fin (n + 1))) (s := s) (κ := B × s)
    (meanFieldC p (γ 0) w ρ β (ℓ : ℝ)⁻¹ b μ (z 0) (ψ 0))ᵀ
    (meanFieldC p (γ 1) w ρ β (ℓ : ℝ)⁻¹ b μ (z 1) (ψ 1))ᵀ m
    (h := a * b * ((ℓ : ℝ)⁻¹ * S) * c) (by positivity) (fun _ ↦ ha)
  · intro i
    simp only [transpose_apply, ← sum_mul]
    calc
      _ ≤ (b * ((ℓ : ℝ)⁻¹ * S) * c) * a := mul_le_mul_of_nonneg_right (hrow 0 i) ha
      _ = _ := by ring
  · intro i
    simp only [transpose_apply, ← sum_mul]
    calc
      _ ≤ (b * ((ℓ : ℝ)⁻¹ * S) * c) * a := mul_le_mul_of_nonneg_right (hrow 1 i) ha
      _ = _ := by ring

end AffineSignedPerm
