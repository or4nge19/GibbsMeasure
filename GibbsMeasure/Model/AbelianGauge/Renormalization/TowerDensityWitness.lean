/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityMixture
public import GibbsMeasure.Model.ChamberDirac.Cluster

/-!
# The density of several steps at explicit small data

Compiled examples, no declaration:

* the definition at two steps at the explicit data `L = 3`, `N = 1` and the radii `1` (the top
  step) and `2` (the step below it), unfolded by `rfl`: the radius `1` goes to the block
  transformation of the top step and the radius `2` to the density of one step above
  `(ℤ/3)³`, so the index of the family of radii is tested at distinct values;
* the number of chamber modes of the fine torus at the smallest case, `L = 3`, `N = 1`, one
  step: `d = 192 · 3³ = 5184`, the exponent of `L` in the constant of the mixture
  `C = e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ / (b_1^{n} L^{d})` at `j = 0` (and `b_1 = 1`).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

/-- The definition at two steps at `L = 3`, `N = 1`, with the radius `1` of the top step and the
radius `2` of the step below it. -/
example [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) 3)) (ρ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod 1) (Fin 3) → ℝ) :
    towerDensity 3 bE ρ q αχ μ εv m 1 1 ![1, 2] A =
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 1 (torusBlockIndex 3 1)
        (chamberStepBlockPhase 3 1 1 (q * towerCurlScale 3 (Fin 3) 1)
          ((towerCurlScale 3 (Fin 3) 1)⁻¹ • αχ) ((towerCurlScale 3 (Fin 3) 2)⁻¹ • A) 0)
        (1 / ((3 : ℕ) : ℝ)) 3
        (chamberStepOutgoingPhase 3 1 1 (q * towerCurlScale 3 (Fin 3) 1)
          ((towerCurlScale 3 (Fin 3) 2)⁻¹ • A))
        (fun z₀ : (Fin 3 → ZMod 1) × κb ⊕ NoncentralFace (Fin 3) 3 1 → ℝ ↦
          towerStepDensity 3 (3 * 1) rfl bE ρ 2 q αχ μ εv m
            (blockMinimizer 3 1 1 A + sliceSqrt (Fin 3) 3 1 1 *ᵥ (sliceBasis 1 bE *ᵥ z₀))) :=
  rfl

/-- The number of chamber modes of the fine torus at `L = 3`, `N = 1`, one step: `5184`. -/
example : Fintype.card (((Fin 3 → ZMod (towerSize 3 1 (0 + 1))) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2)) = 5184 := by
  rw [Fintype.card_prod, Fintype.card_prod, card_signedPerm_eq]
  simp [ZMod.card, towerSize, Nat.factorial]

end AbelianGauge
