/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.QuadraticNorm
public import Mathlib.Data.ZMod.Basic

/-!
# The normalized lattice mass form under Grassmann substitution

On a torus of side `ℓ J` and mesh `ℓ⁻¹`, divide the site measure by the number of internal
chamber labels. The substituted mass form then has weighted norm at most
`card s * J^d * ‖m‖ * h²` when both field substitutions have weighted row bound `h`.
The fine mesh and the chamber multiplicity cancel exactly. In three dimensions with four spin
components this is the factor `4 J³`, independently of the number of chamber labels.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra Matrix Finset Module

namespace LatticeGauge

/-- The fine-site measure cancels both the mesh refinement and the internal label count in
the mass-form estimate. The matrices are transposes of the two field reconstruction maps. -/
theorem weightedCoeffNorm_map_massForm_torus_le
    {d ℓ J : ℕ} [NeZero ℓ] [NeZero J] {T s κ : Type*}
    [Fintype T] [Nonempty T] [Fintype s] [Fintype κ] [LinearOrder κ]
    [LinearOrder (((Fin d → ZMod (ℓ * J)) × T) × s)]
    (P Q : Matrix κ (((Fin d → ZMod (ℓ * J)) × T) × s) ℂ)
    (m : ℂ) {h : ℝ} (hh : 0 ≤ h) {v : κ ×ₗ Fin 2 → ℝ} (hv : 0 ≤ v)
    (hP : ∀ i, ∑ j, ‖P j i‖ * v (toLex (j, 0)) ≤ h)
    (hQ : ∀ i, ∑ j, ‖Q j i‖ * v (toLex (j, 1)) ≤ h) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) v
      (map (pairMap P Q) (gaussianForm (diagonal fun _ ↦
        m / ((ℓ : ℂ) ^ d * Fintype.card T)))) ≤
      Fintype.card s * (J : ℝ) ^ d * ‖m‖ * h ^ 2 := by
  calc
    _ ≤ ∑ _i : ((Fin d → ZMod (ℓ * J)) × T) × s,
        ‖m / ((ℓ : ℂ) ^ d * Fintype.card T)‖ * (h * h) :=
      weightedCoeffNorm_map_pairMap_gaussianForm_diagonal_le _ P Q (fun _ ↦ hh) hv hP hQ
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, norm_div, norm_mul, norm_pow,
        Complex.norm_natCast, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, Nat.cast_mul, Nat.cast_pow]
      have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
      have hT : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
      ring

end LatticeGauge
