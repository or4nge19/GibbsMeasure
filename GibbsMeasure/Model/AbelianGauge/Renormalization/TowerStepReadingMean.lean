/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerStepReading
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerBoxLaw

/-!
# PROVISIONAL: the reading number at one step against the mean of the box law

PROVISIONAL: this file is NOT part of the landing set of the photon tower; it is typed on
`AbelianGauge.towerMeanForm` of the provisional file `TowerBoxLaw` and stays with it.

* `AbelianGauge.towerReading_zero_charge_zero_eq_towerMeanForm`: at charge zero, a positive
  radius and a vector constant in the site, the reading number with no step below the top is the
  mean `towerMeanForm` of the quadratic form under the box law of one level.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4448–4451); Proposition 6.3 (b), proof (l.4985–4994).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

open Extraction

section Mean

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))

/-- **At charge zero the reading number at one step is the mean of the quadratic form under the
box law** (QED3_supplement.tex l.4448–4451 against l.4985–4994, at `q = 0`, `k = 1`): for
`ρ ≥ 0`, `L > 1`, a positive box radius, a positive reference mass and a positive lattice mass
`μ + m`, `towerReading` with no step below the top at a vector constant in the site equals
`towerMeanForm` with the same radius at the lattice mass `μ + m`. -/
theorem towerReading_zero_charge_zero_eq_towerMeanForm (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (εv : ℂ) {m : ℝ} (hm : 0 < μ + m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (u : Fin 2 ⊕ Fin 2 → ℂ) :
    towerReading L bE ρ 0 αχ μ εv m 0 N (fun _ ↦ p₀) A (fun e ↦ u e.2) =
      towerMeanForm L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE 1 N (fun _ ↦ p₀) 0 αχ (μ + m) A
        (fun e ↦ u e.2) :=
  (towerReading_zero_charge_zero L N bE hL hρ hp₀ αχ hμ εv hm A u).trans
    (towerMeanForm_chamberGamma_standard_charge_zero L bE hρ hL le_rfl N (fun _ ↦ hp₀) αχ hm A
      u).symm

end Mean

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerReading_zero_charge_zero_eq_towerMeanForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerReading_zero_charge_zero_eq_towerMeanForm
