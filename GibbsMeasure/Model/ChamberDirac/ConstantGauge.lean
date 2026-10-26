/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Gauge
public import GibbsMeasure.Model.ChamberDirac.Symbol

/-!
# Constant connections on the covering lattice

A constant connection is the differential of a character on the integer lattice. The character
need not descend to a finite quotient: lifting a torus field before applying the gauge preserves
arbitrary boundary holonomy.
-/

@[expose] public section

open Matrix Finset CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- A constant connection becomes a pure gauge on the covering lattice. -/
theorem gaugeLinkField_exp_sum (φ : Fin (n + 1) → ℝ) :
    gaugeLinkField (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (fun x ↦ Circle.exp (∑ μ, φ μ * x μ)) = constantLink φ := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [gaugeLinkField_linkEquiv, constantLink_linkEquiv]
  have hsum : ∑ μ, φ μ * (((x + Pi.single ν 1 : Fin (n + 1) → ℤ) μ : ℤ) : ℝ) =
      (∑ μ, φ μ * x μ) + φ ν := by
    simp [Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, Pi.single_apply]
  rw [AddMonoidHom.id_apply, hsum, Circle.exp_add, inv_mul_cancel_left]

/-- Applying a constant-connection Dirac operator commutes with lifting from a finite quotient.
No injectivity or period condition on the quotient map is needed. -/
theorem finsum_chamberDirac_constant_mul_comp
    {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (φ : Fin (n + 1) → ℝ)
    (v : (X × SignedPerm (Fin (n + 1))) × s → ℂ)
    (y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ M (constantLink φ) y z *
        v ((p z.1.1, z.1.2), z.2) =
      (chamberDirac p γ w ρ M (constantLink φ) *ᵥ v) ((p y.1.1, y.1.2), y.2) := by
  have h2 : (chamberDirac p γ w ρ M (constantLink φ) *ᵥ v) ((p y.1.1, y.1.2), y.2) =
      ∑ᶠ z, chamberDirac p γ w ρ M (constantLink φ) ((p y.1.1, y.1.2), y.2) z * v z := by
    rw [finsum_eq_sum_of_fintype]
    rfl
  rw [h2, finsum_chamberDirac_mul, finsum_chamberDirac_mul]
  simp only [bondPhase, constantLink_linkEquiv, chamberNeighbor, chamberAct, AddMonoidHom.id_apply,
    map_add]

end AffineSignedPerm
