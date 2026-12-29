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
therefore bounded by that bond's phase change times its spin row norm, in every dimension
(`sum_norm_chamberDiracC_sub_le`); for a Hermitian Clifford family the spin row norm of a hopping
block is at most `Fintype.card s * (|wᵢ| / 2) * (|ρ| + 1)` (`sum_norm_bondHopping_apply_le`).
-/

@[expose] public section

open Matrix Finset

namespace AffineSignedPerm

open scoped Matrix.Norms.L2Operator in
/-- **The row sums of a hopping block** for a Hermitian Clifford family `γ`:
`∑_β |w(x, x^{(i)})_{αβ}| ≤ Fintype.card s * (|wᵢ| / 2) * (|ρ| + 1)`. -/
theorem sum_norm_bondHopping_apply_le {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) (α : s) :
    ∑ β', ‖bondHopping γ w ρ r i α β'‖ ≤ Fintype.card s * (|w i| / 2 * (|ρ| + 1)) := by
  calc ∑ β', ‖bondHopping γ w ρ r i α β'‖ ≤ ∑ _β' : s, (|w i| / 2 * (|ρ| + 1)) :=
        sum_le_sum fun β' _ ↦ (norm_apply_le_l2_opNorm _ _ _).trans
          (l2_opNorm_bondHopping_le hγ hγγ w ρ r i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The difference of two complex chamber Dirac operators is precisely the external hop
with the difference of their bond phases. -/
theorem chamberDiracC_sub_eq_hoppingMatrix
    {n : ℕ} {X s : Type*} [AddCommGroup X] [DecidableEq X] [DecidableEq s]
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z' =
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
  rw [chamberDiracC_sub_eq_hoppingMatrix, Fintype.sum_prod_type]
  simp only [hoppingMatrix_apply, apply_ite norm, norm_zero,
    Matrix.smul_apply, norm_smul]
  simp only [Finset.sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true,
    ← mul_sum]
  exact mul_le_mul (by rw [norm_sub_rev]; exact hz a.1) (hhop a.1.2 a.2)
    (sum_nonneg fun _ _ ↦ norm_nonneg _) hε

end AffineSignedPerm

/-- info: 'AffineSignedPerm.chamberDiracC_sub_eq_hoppingMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.chamberDiracC_sub_eq_hoppingMatrix

/-- info: 'AffineSignedPerm.sum_norm_bondHopping_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_norm_bondHopping_apply_le

/-- info: 'AffineSignedPerm.sum_norm_chamberDiracC_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_norm_chamberDiracC_sub_le
