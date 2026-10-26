/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry
public import GibbsMeasure.Model.LatticeGauge.GrassmannNorm

/-!
# The Grassmann norm of a substituted polymer activity sum

The native activity norm and weighted generator bounds control the substituted sum over
wall-connected polymers by the coarse volume. The entropy bound is discharged by the torus
polymer counting theorem. Scalar terms are retained; no augmentation or nilpotence condition
is imposed on the activities.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra Module Finset SimpleGraph

namespace AbelianGauge.Extraction

/-- A contraction on generator rows sends the polymer activity sum to a Grassmann element
bounded by `B * count₀ * card Y`. The torus polymer count supplies the volume factor. -/
theorem weightedCoeffNorm_map_sum_le_count₀
    {N : ℕ} [NeZero N] {D G H : Type*}
    [Fintype G] [LinearOrder G] [Fintype H] [LinearOrder H]
    (E : Finset (Fin 3 → ZMod N) → D → ExteriorAlgebra ℂ (G → ℂ))
    (Y : Finset (Fin 3 → ZMod N)) (𝒮 : Finset (Finset (Fin 3 → ZMod N)))
    (h𝒮 : ∀ X ∈ 𝒮, X ⊆ Y ∧ X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {κ B : ℝ} (hκ : Polymer.decay₀ ≤ κ) (hB : 0 ≤ B)
    {w : G → ℝ} {v : H → ℝ} (hv : 0 ≤ v) {dom : Set D}
    (hE : activityNorm w κ (Polymer.size N) dom E ≤ ENNReal.ofReal B)
    (f : (G → ℂ) →ₗ[ℂ] (H → ℂ))
    (hf : ∀ i, ∑ j, ‖f (Pi.single i 1) j‖ * v j ≤ w i)
    {ζ : D} (hζ : ζ ∈ dom) :
    weightedCoeffNorm (Pi.basisFun ℂ H) v (map f (∑ X ∈ 𝒮, E X ζ)) ≤
      B * Polymer.count₀ * Y.card := by
  rw [map_sum]
  calc
    _ ≤ ∑ X ∈ 𝒮, weightedCoeffNorm (Pi.basisFun ℂ H) v (map f (E X ζ)) :=
      weightedCoeffNorm_sum_le hv _ _
    _ ≤ ∑ X ∈ 𝒮, B * Real.exp (-κ * Polymer.size N X) := by
      refine sum_le_sum fun X _ ↦ ?_
      exact (weightedCoeffNorm_map_le_of_sum_le hv
        (by simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using hf) _).trans
        ((activityNorm_le_iff hB).mp hE X ζ hζ)
    _ = B * ∑ X ∈ 𝒮, Real.exp (-κ * Polymer.size N X) := (mul_sum _ _ _).symm
    _ ≤ B * (Polymer.count₀ * Y.card) := mul_le_mul_of_nonneg_left
      (Polymer.sum_exp_neg_mul_size_le_mul_card Y 𝒮 h𝒮 hκ) hB
    _ = _ := (mul_assoc _ _ _).symm

/-- The normalized mass pairing and polymer sum remain bounded by coarse volume after a
two-leg substitution. The internal label count and fine mesh cancel in the mass term. -/
theorem weightedCoeffNorm_map_massForm_add_sum_le_count₀
    {ℓ J : ℕ} [NeZero ℓ] [NeZero J] {T s I Ω : Type*}
    [Fintype T] [Nonempty T] [Fintype s] [Fintype I] [LinearOrder I]
    [LinearOrder (((Fin 3 → ZMod (ℓ * J)) × T) × s)]
    (P Q : Matrix I (((Fin 3 → ZMod (ℓ * J)) × T) × s) ℂ)
    (E : Finset (Fin 3 → ZMod J) → Ω → ExteriorAlgebra ℂ
      ((((Fin 3 → ZMod (ℓ * J)) × T) × s) ×ₗ Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod J)) (𝒮 : Finset (Finset (Fin 3 → ZMod J)))
    (h𝒮 : ∀ X ∈ 𝒮, X ⊆ Y ∧ X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod J)).induce (X : Set (Fin 3 → ZMod J))).Connected)
    {κ B r h : ℝ} (hκ : Polymer.decay₀ ≤ κ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hrh : r ≤ h)
    {v : I ×ₗ Fin 2 → ℝ} (hv : 0 ≤ v) {dom : Set Ω}
    (hE : activityNorm (fun _ ↦ h) κ (Polymer.size J) dom E ≤ ENNReal.ofReal B)
    (hP : ∀ i, ∑ j, ‖P j i‖ * v (toLex (j, 0)) ≤ r)
    (hQ : ∀ i, ∑ j, ‖Q j i‖ * v (toLex (j, 1)) ≤ r)
    {ζ : Ω} (hζ : ζ ∈ dom) (m : ℂ) :
    weightedCoeffNorm (Pi.basisFun ℂ (I ×ₗ Fin 2)) v
      (map (pairMap P Q) (gaussianForm (@Matrix.diagonal _ ℂ LinearOrder.toDecidableEq _ fun _ ↦
        m / ((ℓ : ℂ) ^ 3 * Fintype.card T)) + ∑ X ∈ 𝒮, E X ζ)) ≤
      Fintype.card s * (J : ℝ) ^ 3 * ‖m‖ * r ^ 2 + B * Polymer.count₀ * Y.card := by
  have hactivity : weightedCoeffNorm (Pi.basisFun ℂ (I ×ₗ Fin 2)) v
      (map (pairMap P Q) (∑ X ∈ 𝒮, E X ζ)) ≤ B * Polymer.count₀ * Y.card := by
    rw [map_sum]
    calc
      _ ≤ ∑ X ∈ 𝒮, weightedCoeffNorm (Pi.basisFun ℂ (I ×ₗ Fin 2)) v
          (map (pairMap P Q) (E X ζ)) := weightedCoeffNorm_sum_le hv _ _
      _ ≤ ∑ X ∈ 𝒮, B * Real.exp (-κ * Polymer.size J X) := by
        refine sum_le_sum fun X _ ↦ ?_
        exact (weightedCoeffNorm_map_pairMap_le P Q (w := fun _ ↦ h) hv
          (fun i ↦ (hP i).trans hrh) (fun i ↦ (hQ i).trans hrh) _).trans
          ((activityNorm_le_iff hB).mp hE X ζ hζ)
      _ = B * ∑ X ∈ 𝒮, Real.exp (-κ * Polymer.size J X) := (mul_sum _ _ _).symm
      _ ≤ B * (Polymer.count₀ * Y.card) := mul_le_mul_of_nonneg_left
        (Polymer.sum_exp_neg_mul_size_le_mul_card Y 𝒮 h𝒮 hκ) hB
      _ = _ := (mul_assoc _ _ _).symm
  rw [map_add]
  exact (weightedCoeffNorm_add_le hv _ _).trans (add_le_add
    (LatticeGauge.weightedCoeffNorm_map_massForm_torus_le P Q m hr hv hP hQ) hactivity)

end AbelianGauge.Extraction

