/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ImaginaryShift
public import GibbsMeasure.Model.ChamberDirac.Gauge

/-!
# Gauge covariance of the complex chamber operator

Multiplying a complex link field by a gauge coboundary conjugates its bond phases and its
chamber Dirac matrix by the diagonal site gauge. The matrix statement allows arbitrary
nonzero complex site phases, expressed as units.
-/

@[expose] public section

open Finset Matrix CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The bond phases of a gauged complex link field**: multiplying `z` by the link field of the
gauge `g` conjugates every bond phase by `g` at its two photon sites. -/
theorem bondPhaseC_mul_gaugeLinkField (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (g : X → Circle)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p (z * fun b ↦ (gaugeLinkField p g b : ℂ)) x i =
      (((Circle.toUnits (g x.1))⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i *
        (Circle.toUnits (g (chamberNeighbor p x i).1) : ℂ) := by
  have h1 : bondPhase p (1 : CubicalCell X (Fin (n + 1)) 1 → Circle) x i = 1 := by
    unfold bondPhase
    split_ifs <;> simp
  have h := bondPhase_mul_gaugeLinkField p 1 g x i
  rw [one_mul, h1, mul_one] at h
  rw [bondPhaseC_mul, bondPhaseC_coe, h, ← map_inv]
  simp only [Circle.toUnits_apply, Units.val_mk0, Circle.coe_mul]
  ring

variable [DecidableEq X] {s : Type*} [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **Gauge covariance of the complex chamber Dirac matrix**: if the bond phases of `z'` are those
of `z` conjugated by `c : X → ℂˣ` at the photon sites of the two ends, the chamber Dirac matrices
are conjugate by the site diagonal `c ∘ π`. -/
theorem chamberDiracC_eq_diagonal_mul_mul_diagonal [Fintype X] [Fintype s]
    {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ} (c : X → ℂˣ)
    (h : ∀ x i, bondPhaseC p z' x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1) :
    chamberDiracC p γ w ρ M z' = diagonal (fun a ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) *
      chamberDiracC p γ w ρ M z * diagonal (fun a ↦ (c a.1.1 : ℂ)) := by
  rw [chamberDiracC, chamberDiracC, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, diagonal_mul_diagonal, ← diagonal_one]
    congr 2
    funext a
    exact (Units.inv_mul (c a.1.1)).symm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diagonal_mul_hoppingMatrix_mul_diagonal (fun x : X × SignedPerm (Fin (n + 1)) ↦
      (((c x.1)⁻¹ : ℂˣ) : ℂ)) (fun x ↦ (c x.1 : ℂ))]
    congr 1
    funext x
    rw [h, smul_smul]
    congr 1
    ring


end AffineSignedPerm
