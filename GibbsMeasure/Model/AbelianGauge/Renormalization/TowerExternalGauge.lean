/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerObservableUnits
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistBridge

/-!
# The external field of the iterated box density up to a real gradient

QED3.tex 31a47c5 eq:term-iterated-density (l.14142–14147) reads the fine weight at
`A_0^↓(A, ζ) + a` with an external connection `a` on the fine torus (l.14049–14052). The fine
weight is gauge invariant in the whole bond argument (l.14097–14100: "multiplication by
`exp(-iqλ(c))` cancels `dλ` in the external hop"), so the iterated box density sees `a` only up
to a real gradient (l.14194–14196). The carrier's `towerFineDensity` is the whole iterated
integral, so the invariance is one identity under the integral.

* `AbelianGauge.towerFineDensity_add_gradient_external`: `Y(A; a + ∇χ) = Y(A; a)` for real `χ`.
* `AbelianGauge.towerFineDensity_twist_eq_add_chamberSeamField`: the constant twisted
  antiperiodic field `(θ + π)/(qT)` and `θ/(qT) + A_χ` give the same density.
* `AbelianGauge.towerFineDensity_antiperiodicLink_eq_chamberSeamField`: at `θ = 0`, the constant
  field `π/(qT)` and the seam field `A_χ`.

## References

* QED3.tex 31a47c5: l.948–949, l.6428–6431, l.14049–14052, l.14097–14100, l.14142–14147,
  l.14194–14196, l.14732–14733.
-/

@[expose] public section

noncomputable section

open MeasureTheory LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- **The iterated box density is invariant under a real gradient of its external field**
(QED3.tex 31a47c5 l.14097–14100, the fine weight "is entire and gauge invariant"; thm:term-density
l.14194–14196): for every complex external field `a` and every real potential `χ` on the fine
torus, `Y(A; a + ∇χ) = Y(A; a)`, `Y` the iterated box density `towerFineDensity` (the right side
of eq:term-iterated-density, l.14142–14147). Every dimension, every data of the fine weight, every
box radius; no parity of `L`. Proof: `fineWeight_add_gradient` under the integral. -/
theorem towerFineDensity_add_gradient_external {n : ℕ} (k N : ℕ) [NeZero N]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L)) (qb : Fin k → ℝ)
    (εv q M m : ℝ) (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℂ)
    (χ : (Fin (n + 1) → ZMod (towerSize L N k)) → ℝ)
    (A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) :
    towerFineDensity L γ w ρ b k N qb εv q M m
        (a + fun l ↦ (gradient (Pi.single · 1) χ l : ℂ)) A =
      towerFineDensity L γ w ρ b k N qb εv q M m a A := by
  unfold towerFineDensity
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have key : (fun l ↦ ((towerFieldOfBasis (Fin (n + 1)) L b k N A z l : ℝ) : ℂ)) +
      (a + fun l ↦ (gradient (Pi.single · 1) χ l : ℂ)) =
      ((fun l ↦ ((towerFieldOfBasis (Fin (n + 1)) L b k N A z l : ℝ) : ℂ)) + a) +
        fun l ↦ (gradient (fun ν ↦ ZMod.torusCast (towerSize L N k) (Pi.single ν 1)) χ l : ℂ) := by
    rw [show (fun ν : Fin (n + 1) ↦ ZMod.torusCast (towerSize L N k) (Pi.single ν 1)) =
        (Pi.single · 1) from funext fun ν ↦ ZMod.torusCast_single _ ν, add_assoc]
  dsimp only
  rw [key, fineWeight_add_gradient]

/-- **The constant twisted antiperiodic field and the twisted seam give the same iterated box
density** (QED3.tex 31a47c5 l.14732–14733, `c_θ = θ/(e_* ℓ_*)`; the antiperiodic fermions
l.948–949 with the character of l.6428–6431): on the fine torus `(ℤ/T)³`, `T = towerSize L N k`,
for `q ≠ 0` and every twist `θ`, the iterated box density at the constant external field
`(θ + π)/(qT)` is the one at `θ/(qT) + A_χ`, `A_χ = chamberSeamField T (π/q)` the seam field of
the antiperiodic character `π/q` in every direction. The two fields differ by the real gradient of
the seam potential (`linkField_twist_add_seam_eq_sub_gradient`). -/
theorem towerFineDensity_twist_eq_add_chamberSeamField (k N : ℕ) [NeZero N]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ)
    (εv q M m : ℝ) (hq : q ≠ 0) (θ : Fin 3 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerFineDensity L γ w ρ b k N qb εv q M m
        (fun l ↦ (((θ l.dir + Real.pi) / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) A =
      towerFineDensity L γ w ρ b k N qb εv q M m
        ((fun l ↦ ((θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
          chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q)) A := by
  have hω : (fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
      (((θ l.dir + Real.pi) / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) =
      ((fun l ↦ ((θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
          chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q)) +
        fun l ↦ (gradient (Pi.single · 1) (fun y : Fin 3 → ZMod (towerSize L N k) ↦
          Real.pi / q * ∑ μ, ((y μ).val : ℝ) / (towerSize L N k : ℕ)) l : ℂ) := by
    rw [← sub_eq_iff_eq_add, ← linkField_twist_add_seam_eq_sub_gradient hq θ]
    funext l
    simp only [Pi.add_apply, chamberSeamField, Complex.ofReal_add]
  rw [hω, towerFineDensity_add_gradient_external]

/-- **At `θ = 0`: the constant antiperiodic field `π/(qT)` and the seam give the same iterated box
density** (QED3.tex 31a47c5 l.948–949, l.6428–6431, l.14049–14052): on `(ℤ/T)³`,
`T = towerSize L N k`, for `q ≠ 0`, the density at the constant external field `π/(qT)` (the
external field of the tower density in
`exists_continuousOn_towerFineDensity_eq_mul_one_add_of_stop`) is the density at the seam field
`A_χ = chamberSeamField T (π/q)` (the external field `𝒞 + A_χ` at `𝒞 = 0` of
`exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides_levelZero`). -/
theorem towerFineDensity_antiperiodicLink_eq_chamberSeamField (k N : ℕ) [NeZero N]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ)
    (εv q M m : ℝ) (hq : q ≠ 0) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerFineDensity L γ w ρ b k N qb εv q M m
        (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) A =
      towerFineDensity L γ w ρ b k N qb εv q M m
        (chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q)) A := by
  have h := towerFineDensity_twist_eq_add_chamberSeamField k N γ w ρ b qb εv q M m hq 0 A
  have h1 : (fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
      ((((0 : Fin 3 → ℝ) l.dir + Real.pi) / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) =
      fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ) := by
    funext l
    simp only [Pi.zero_apply, zero_add]
  have h2 : (fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
      (((0 : Fin 3 → ℝ) l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q) =
      chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q) := by
    funext l
    simp only [Pi.add_apply, Pi.zero_apply, zero_div, Complex.ofReal_zero, zero_add]
  rwa [h1, h2] at h

end AbelianGauge
