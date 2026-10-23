/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockMean
public import GibbsMeasure.Mathlib.Analysis.Matrix.OrthogonalProjections
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse

/-!
# Invertibility of the blocked chamber operator at real connections

FBM1 Theorem A (`thm:chamber-locality`), the invertibility of the blocked operators, at a real
connection and positive reference mass: the operator

  `F = η⁻¹ D + μ + b Π`

of the chamber Dirac matrix `D` with the Wilson mass `ρ/2 ∑ᵢ wᵢ` (the massless chamber stencil
`∑ᵢ Δᵢ` of mesh `η` for balanced weights), a reference mass `μ > 0` and a block mean `Π` with
any `U(1)` phases and coefficient `b ≥ 0` satisfies `Re ⟨v, F v⟩ ≥ μ ‖v‖²` and is invertible
(`isUnit_det_inv_smul_chamberDirac_add_smul_one_add_smul_blockMean`): the real part of the chamber
Dirac matrix is at least its mass minus `ρ/2 ∑ᵢ wᵢ` ([M] Lemma 2.10,
`mul_re_dotProduct_le_re_dotProduct_chamberDirac_mulVec`), and the mean is an orthogonal
projection (`isHermitian_blockMean`, `blockMean_mul_self`). This is the `F_∞` of RNM1 §7
(`blockedOperator`), whose determinant is a unit for every real link field and all phases.

A perturbation `V` of numerical range `|⟨v, V v⟩| ≤ ε ‖v‖²`, `ε < μ` (complex connections or
complex phases near real ones), keeps the operator invertible
(`isUnit_det_inv_smul_chamberDirac_add_smul_one_add_smul_blockMean_add`).

The uniform bounds of Theorem A (and invertibility at complex connections) are
`Model/ChamberDirac/BlockedSmallField` and `Model/ChamberDirac/BlockedParametrix`.

## References

* FBM1: *Chamber fermion locality and local integration*, Theorem A.
* [M] the QED₃ manuscript, Lemma 2.10.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) {γ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ}

/-- **The blocked chamber operator is strictly accretive**: for `η > 0`, `b ≥ 0`, `ρ ≥ 0` and
`wᵢ ≥ 0`, `Re ⟨v, (η⁻¹ D + μ + b Π) v⟩ ≥ μ ‖v‖²`, `D` the chamber Dirac matrix of Wilson mass
`ρ/2 ∑ᵢ wᵢ` of any real link field, `Π` the block mean of any phases. -/
theorem mul_re_le_re_inv_smul_chamberDirac_add_smul_one_add_smul_blockMean
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {B : Type*} [DecidableEq B]
    (β : X × SignedPerm (Fin (n + 1)) → B) (φ : X × SignedPerm (Fin (n + 1)) → Circle)
    {η μ b : ℝ} (hη : 0 < η) (hb : 0 ≤ b) (v : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    μ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (((η : ℂ)⁻¹ • chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i) u +
      (μ : ℂ) • 1 + (b : ℂ) • blockMean β φ) *ᵥ v)).re := by
  have hD := mul_re_dotProduct_le_re_dotProduct_chamberDirac_mulVec p u w ρ (ρ / 2 * ∑ i, w i)
    hγ hρ hw v
  rw [sub_self, zero_mul] at hD
  have hP := star_dotProduct_mulVec_eq_of_isHermitian_of_mul_self (isHermitian_blockMean β φ)
    (blockMean_mul_self β φ) v
  have hP0 : 0 ≤ (star v ⬝ᵥ (blockMean (s := s) β φ *ᵥ v)).re := by
    rw [hP]
    show 0 ≤ (((∑ i, ‖(blockMean (s := s) β φ *ᵥ v) i‖ ^ 2 : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, Complex.add_re,
    Complex.add_re, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h1 : 0 ≤ η⁻¹ * (star v ⬝ᵥ (chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i) u *ᵥ v)).re :=
    mul_nonneg (inv_nonneg.2 hη.le) hD
  have h2 : 0 ≤ b * (star v ⬝ᵥ (blockMean (s := s) β φ *ᵥ v)).re := mul_nonneg hb hP0
  linarith

/-- **FBM1 Theorem A, invertibility at real connections** (RNM1 §7, `F_∞ = D_A + μ + b Q♯Q`): for
`η > 0`, `μ > 0`, `b ≥ 0`, `ρ ≥ 0` and `wᵢ ≥ 0`, the operator `η⁻¹ D + μ + b Π` of the chamber
Dirac matrix `D` of Wilson mass `ρ/2 ∑ᵢ wᵢ` (any real link field) and a block mean `Π` (any
phases) has invertible determinant. -/
theorem isUnit_det_inv_smul_chamberDirac_add_smul_one_add_smul_blockMean
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {B : Type*} [DecidableEq B]
    (β : X × SignedPerm (Fin (n + 1)) → B) (φ : X × SignedPerm (Fin (n + 1)) → Circle)
    {η μ b : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hb : 0 ≤ b) :
    IsUnit ((η : ℂ)⁻¹ • chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i) u + (μ : ℂ) • 1 +
      (b : ℂ) • blockMean (s := s) β φ).det :=
  isUnit_det_of_mul_re_le hμ fun v ↦
    mul_re_le_re_inv_smul_chamberDirac_add_smul_one_add_smul_blockMean p hγ hρ hw u β φ hη hb v

/-- **Invertibility under a small perturbation** (complex connections, complex phases): if a
matrix `V` has numerical range of size at most `ε < μ`, `|⟨v, V v⟩| ≤ ε ‖v‖²`, then
`η⁻¹ D + μ + b Π + V` is invertible, since its real part is at least `μ - ε`. -/
theorem isUnit_det_inv_smul_chamberDirac_add_smul_one_add_smul_blockMean_add
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {B : Type*} [DecidableEq B]
    (β : X × SignedPerm (Fin (n + 1)) → B) (φ : X × SignedPerm (Fin (n + 1)) → Circle)
    {η μ b ε : ℝ} (hη : 0 < η) (hb : 0 ≤ b) (hεμ : ε < μ)
    (V : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hV : ∀ v, ‖star v ⬝ᵥ (V *ᵥ v)‖ ≤ ε * (star v ⬝ᵥ v).re) :
    IsUnit ((η : ℂ)⁻¹ • chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i) u + (μ : ℂ) • 1 +
      (b : ℂ) • blockMean (s := s) β φ + V).det := by
  refine isUnit_det_of_mul_re_le (sub_pos.2 hεμ) fun v ↦ ?_
  have h1 := mul_re_le_re_inv_smul_chamberDirac_add_smul_one_add_smul_blockMean (μ := μ) p hγ hρ
    hw u β φ hη hb v
  have h2 : -(star v ⬝ᵥ (V *ᵥ v)).re ≤ ε * (star v ⬝ᵥ v).re :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hV v))
  rw [add_mulVec, dotProduct_add, Complex.add_re]
  linarith

end AffineSignedPerm
