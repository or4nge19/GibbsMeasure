/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ImaginaryShift
public import GibbsMeasure.Mathlib.Analysis.Matrix.RowSum

/-!
# Row continuity of the complex chamber Dirac operator

Only the last chamber bond carries the link field. The row norm of a connection change is
therefore bounded by that bond's phase change times its spin row norm, in every dimension.
-/

@[expose] public section

open Matrix Finset

namespace AffineSignedPerm

/-- Changing the connection costs only the last hopping block, independently of volume. -/
theorem sum_norm_chamberDiracC_sub_le
    {n : ℕ} {X s : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ε h : ℝ} (hε : 0 ≤ ε)
    (hz : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1)) -
      bondPhaseC p z' x (Fin.last (n + 1))‖ ≤ ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ j, ‖(chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') a j‖ ≤ ε * h := by
  have he : chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z' =
      hoppingMatrix (chamberNeighbor p · (Fin.last (n + 1))) (fun x ↦
        (bondPhaseC p z' x (Fin.last (n + 1)) - bondPhaseC p z x (Fin.last (n + 1))) •
          bondHopping γ w ρ x.2 (Fin.last (n + 1))) := by
    simp only [chamberDiracC, sub_sub_sub_cancel_left, ← sum_sub_distrib]
    rw [Finset.sum_eq_single (Fin.last (n + 1))]
    · ext i j
      simp only [Matrix.sub_apply, hoppingMatrix_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · intro i _ hi
      simp [bondPhaseC, hi]
    · simp
  rw [he, Fintype.sum_prod_type]
  simp only [hoppingMatrix_apply, apply_ite norm, norm_zero,
    Matrix.smul_apply, norm_smul]
  simp only [Finset.sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true,
    ← mul_sum]
  exact mul_le_mul (by rw [norm_sub_rev]; exact hz a.1) (hhop a.1.2 a.2)
    (sum_nonneg fun _ _ ↦ norm_nonneg _) hε

end AffineSignedPerm
