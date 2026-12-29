/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.SharpRegion
public import GibbsMeasure.Model.LatticeGauge.LargeField.SchwarzExponent
public import GibbsMeasure.Model.LatticeGauge.Abelian.CurvatureKernel

/-!
# The tent counterterm

YM3_main.tex (upstream `5d883a6`), (II-20-16), L37390–37401: for a site `z` of level `j`, `□_z` is
its cube of `π_j` and `X_z = □_z^∼`; for `X ∈ 𝒟_j`,
`𝔄^t(X, P, z) = η_j⁻¹ ∑_p h_z^{(j)}(p) a_p(𝐔)` if `X = X_z` and `0` otherwise, with
`a_p(𝐔) = 1 - ½ tr ∂𝐔(p)` (L2920) and the tent evaluated at the barycentre of the bare plaquette
`p` (L37322–37323).

* `plaquetteTent L N K j z p`: `h_z^{(j)}(p)`, the tent of the level-`j` site `z` (period the
  level-`j` side) at the barycentre of the bare plaquette `p` in level-`j` units
  (`torusBarycentre` at spacing `L^{-j}`, the carrier's half shift).
* `tentAction D N K j X z P`: `𝔄^t(X, P, z)`; the plaquette energy is the carrier's holomorphic
  Wilson energy `matrixWilsonEnergyC`, which is `1 - ½ tr` on `SL(2, ℂ)`
  (`matrixWilsonEnergyC_eq_of_det_eq_one`), the values of the pairs of the cores.
* `tentActionPointed D N K`: the family as the existing pointed type (legacy coupling slot
  ignored).
* `tentAction_one`: `𝔄^t` vanishes at the trivial pair (II-20-18, "vanishes at the trivial
  triple"). The bound of II-20-18 is owed.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The plaquette energy on `SL(2, ℂ)` is `1 - ½ tr`** (YM3_main L2920): for a unit of
determinant one, `tr u⁻¹ = tr u` (the inverse is the adjugate), so the holomorphic Wilson energy
`1 - (tr u + tr u⁻¹)/4` is `1 - ½ tr u`. -/
theorem matrixWilsonEnergyC_eq_of_det_eq_one {u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ}
    (hu : (u : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    matrixWilsonEnergyC u = 1 - (u : Matrix (Fin 2) (Fin 2) ℂ).trace / 2 := by
  have hinv : ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (u : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, hu, Ring.inverse_one, one_smul]
  rw [matrixWilsonEnergyC, hinv, Matrix.adjugate_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fintype.card_fin]
  ring

variable (L N K j : ℕ) in
/-- **The tent of a site at a bare plaquette** `h_z^{(j)}(p)` (YM3_main II-20-6, L37312–37323):
the tent of the level-`j` site `z` (period the level-`j` side `towerSize L N (K - j)`) at the
barycentre of the bare plaquette `p` in level-`j` units (`torusBarycentre` at spacing `L^{-j}`). -/
noncomputable def plaquetteTent (z : ι → ZMod (towerSize L N (K - j)))
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) : ℝ :=
  tentWeight (towerSize L N (K - j)) z (Abelian.torusBarycentre (levelSpacing L j) p)

/-- **The tent counterterm** `𝔄^t(X, P, z)` (YM3_main (II-20-16), L37390–37401): at
`X = X_z = □_z^∼` (`touchRegion` of the cube of `z`), `η_j⁻¹ ∑_p h_z^{(j)}(p) a_p(𝐔)` over the
plaquettes of the bare torus, `a_p(𝐔)` the holomorphic Wilson energy of the holonomy
(`1 - ½ tr ∂𝐔(p)` on `SL(2, ℂ)`, `matrixWilsonEnergyC_eq_of_det_eq_one`); `0` for `X ≠ X_z`. -/
noncomputable def tentAction (D : ConstructionData ι n) [NeZero D.L] (N K j : ℕ) [NeZero N]
    (X : Region ι D.L N K D.M j) (z : ι → ZMod (towerSize D.L N (K - j)))
    (P : Pair ι n (BareSite ι D.L N K)) : ℂ := by
  classical
  exact if X = touchRegion D.L N K D.M j {levelCube D.L N K D.M j z} then
    ((levelSpacing D.L j : ℝ) : ℂ)⁻¹ * ∑ p, (plaquetteTent D.L N K j z p : ℂ) *
      matrixWilsonEnergyC (plaquetteHolonomy (Pi.single · 1) P.1 p)
  else 0

/-- **The tent counterterms as a pointed family** of the existing pointed type; the legacy
coupling slot is ignored. -/
noncomputable def tentActionPointed (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N] :
    Pointed ι n D.L N K D.M :=
  fun j X z _ P ↦ tentAction D N K j X z P

/-- **The tent counterterm vanishes at the trivial pair** `(1, 0)` (YM3_main II-20-18, L37406:
"vanishes at the trivial triple"; `triplePair_one_zero_zero`): every plaquette energy is `0`. -/
theorem tentAction_one [Nonempty n] (D : ConstructionData ι n) [NeZero D.L] (N K j : ℕ) [NeZero N]
    (X : Region ι D.L N K D.M j) (z : ι → ZMod (towerSize D.L N (K - j))) :
    tentAction D N K j X z (1, 0) = 0 := by
  classical
  have h0 : matrixWilsonEnergyC (1 : (Matrix n n ℂ)ˣ) = 0 := by
    have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [matrixWilsonEnergyC, inv_one, Units.val_one, Matrix.trace_one]
    field_simp
    ring
  have hp (p : LatticePlaquette (ι → ZMod (towerSize D.L N K)) ι) :
      plaquetteHolonomy (Pi.single · 1) ((1, 0) : Pair ι n (BareSite ι D.L N K)).1 p = 1 := by
    simp [plaquetteHolonomy, squareHolonomy]
  unfold tentAction
  split_ifs
  · simp [hp, h0]
  · rfl

end LatticeGauge.LargeField
