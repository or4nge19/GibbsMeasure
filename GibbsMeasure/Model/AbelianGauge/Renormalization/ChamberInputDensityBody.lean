/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensityConstantMode
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianScalarPart

/-!
# The scalar coefficient of the native input density

The scalar coefficient of a Gaussian density with any even interaction is nonzero whenever
its reference determinant is nonzero. Augmentation sends the exponential, a unit in the
finite even Grassmann algebra, to a unit in `ℂ`. The native chamber input density therefore
has nonzero scalar coefficient at every field and every complex interaction mass; only the
reference mass is positive. In particular the sign of the total lattice mass is unrestricted.
-/

@[expose] public section

noncomputable section

open Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- The body of a Gaussian density is nonzero for every even interaction when the reference
matrix is nonsingular. There is no restriction on its quadratic action or its scalar exponent. -/
theorem constCoeff_val_gaussianDensity_ne_zero {κ : Type*} [Fintype κ] [LinearOrder κ]
    [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)]
    (D₀ A : Matrix κ κ ℂ) (hD₀ : D₀.det ≠ 0) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    constCoeff (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) ≠ 0 := by
  rw [WeightedEven.gaussianDensity, map_smul, map_smul, smul_eq_mul]
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero hD₀) (Complex.exp_ne_zero _)) ?_
  rw [constCoeff_apply, repr_empty_eq_algebraMapInv]
  rw [WeightedEven.algebraMapInv_val_exp]
  exact Complex.exp_ne_zero _

/-- The native density has nonzero body at every terminal and external field, for arbitrary
vacuum, external scalar family, even activity and complex interaction mass. The positive mass
belongs to the reference operator, independently of the total mass. -/
theorem constCoeff_val_chamberInputDensity_ne_zero {ρ : ℝ} (hρ : 0 ≤ ρ)
    (L : ℕ) [NeZero L] (hL : 1 < L) (k N : ℕ) [NeZero N] (hk : 1 ≤ k)
    (sc : ℕ) {T : ℕ} [NeZero T] (hT : T = L ^ k * N) {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (cube : ChamberSite T → Cb) {μ : ℝ} (hμ : 0 < μ) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))]
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    constCoeff (WeightedEven.val _ 1 (chamberInputDensity ρ ((L : ℝ) ^ k * μ) L k N sc hT
      cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C)) ≠ 0 := by
  exact constCoeff_val_gaussianDensity_ne_zero 1 _ _
    (det_coarseOperatorC_chamberSeamField_ne_zero L hρ hL hk N hT q αχ hμ) _ _

end AbelianGauge

/-- info:
'AbelianGauge.constCoeff_val_gaussianDensity_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.constCoeff_val_gaussianDensity_ne_zero

/-- info:
'AbelianGauge.constCoeff_val_chamberInputDensity_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.constCoeff_val_chamberInputDensity_ne_zero
