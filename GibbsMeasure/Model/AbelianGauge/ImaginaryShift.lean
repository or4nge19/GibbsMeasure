/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Exponential
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FieldReplacement

/-!
# The imaginary shift of the potential in the chamber fermion action

The contour shift of [LP1, §8.3] replaces the link potential `A` by `A - iη` on finitely many
links. The `U(1)` link field `u_b = e^{iqA(b)}` of the chamber Dirac matrix becomes the complex
field `u_b e^{qη_b}`, so the Dirac matrix must be taken with complex link weights. This file owns
that complexification and the change of the fermion action:

  `S(A - iη) - S(A) = -Q_η`,  `e^{-S(A - iη)} = e^{-S(A)} V_η`,  `V_η = e^{Q_η}`,

with `Q_η = ∑_b ∑_{(x, x') over b} [(e^{qη_b} - 1) ψ̄(x) w(x, x') U(x, x') ψ(x')
+ (e^{-qη_b} - 1) ψ̄(x') w(x', x) U(x', x) ψ(x)]` ([LP1, eq:diag-shift-fermion-polynomial],
[M] Proposition 12.5, the fermion part).

## Main definitions

* `AffineSignedPerm.bondPhaseC`, `AffineSignedPerm.chamberDiracC`: the bond phases and the
  chamber Dirac matrix of a complex link field `z` (`chamberDiracC_coe`: for a `U(1)` field they
  are `bondPhase` and `chamberDirac`).
* `AffineSignedPerm.shiftField q η = (b ↦ e^{q η_b})` and `AffineSignedPerm.shiftMatrix`: the
  matrix of `Q_η`, with entries `(e^{±qη_b} - 1) w U` on the bonds of type `n + 1` over links
  with `η_b ≠ 0` and zero elsewhere (`shiftMatrix_apply_eq_zero`).

## Main results

* `chamberDiracC_mul_shiftField` (the matrix identity): `𝒟(z e^{qη}) = 𝒟(z) - Q_η`.
* `gaussianForm_chamberDiracC_mul` (`S(A - iη) - S(A) = -Q_η` in the exterior algebra, with
  `-S = gaussianForm 𝒟 = -ψ̄ 𝒟 ψ` and `Q_η = ψ̄ Q_η ψ`).
* `exp_gaussianForm_chamberDiracC_mul` (`e^{-S(A - iη)} = e^{-S(A)} V_η`).
* `cexp_I_mul_sub_I_mul` (the observables, `P^{(η)}`): a character `e^{i⟪δ, A⟫}` becomes
  `e^{⟪δ, η⟫} e^{i⟪δ, A⟫}` at `A - iη`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3 (eq:diag-shift-fermion-polynomial and the paragraph after it).
* [M] the QED₃ manuscript, Proposition 12.5 (`.axiomatic/reference_docs/qed3_manuscript`).
-/

@[expose] public section

open Equiv Finset Function Matrix SemidirectProduct CubicalCell ExteriorAlgebra

namespace AffineSignedPerm

section Complex

variable {n : ℕ} {X : Type*} [AddCommGroup X]

/-- The **phase of a bond in a complex link field** `z`: as `bondPhase`, with `z` in place of the
`U(1)` field — `z (k, μ)` forward along the photon link, `z (k - e μ, μ)⁻¹` backward, and `1` for
bonds of type `≠ n + 1`. -/
noncomputable def bondPhaseC (p : (Fin (n + 1) → ℤ) →+ X)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : ℂ :=
  if i = Fin.last (n + 1) then
    if x.2.left (x.2.right 0) = 1 then z (linkEquiv (x.1, x.2.right 0))
    else (z (linkEquiv (x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0)))⁻¹
  else 1

theorem bondPhaseC_coe (p : (Fin (n + 1) → ℤ) →+ X)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : bondPhaseC p (fun b ↦ (u b : ℂ)) x i = bondPhase p u x i := by
  unfold bondPhaseC bondPhase
  split_ifs <;> simp

theorem bondPhaseC_mul (p : (Fin (n + 1) → ℤ) →+ X)
    (z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    bondPhaseC p (z * z') x i = bondPhaseC p z x i * bondPhaseC p z' x i := by
  unfold bondPhaseC
  split_ifs <;> simp [Pi.mul_apply, mul_comm]

/-- Inverting the complex link field inverts every bond phase, including zero-valued links. -/
theorem bondPhaseC_inv (p : (Fin (n + 1) → ℤ) →+ X)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : bondPhaseC p z⁻¹ x i = (bondPhaseC p z x i)⁻¹ := by
  unfold bondPhaseC
  split_ifs <;> simp

/-- Reversing a chamber bond inverts its complex phase. -/
theorem bondPhaseC_chamberNeighbor (p : (Fin (n + 1) → ℤ) →+ X)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : bondPhaseC p z (chamberNeighbor p x i) i = (bondPhaseC p z x i)⁻¹ := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hr := right_mul_wallReflection_last_right x.2
    have hl := left_mul_wallReflection_last_right x.2
    simp only [bondPhaseC, ite_true, chamberNeighbor_last_fst, chamberNeighbor_snd, hr, hl]
    rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h <;> rw [h]
    · simp [show (-1 : ℤˣ) ≠ 1 by decide]
    · simp [show (-1 : ℤˣ) ≠ 1 by decide, sub_eq_add_neg]
  · simp [bondPhaseC, hi]

variable [DecidableEq X] {s : Type*} [DecidableEq s] (p : (Fin (n + 1) → ℤ) →+ X)
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The chamber Dirac matrix of a complex link field** `z`:
`(𝒟 ψ)(x) = M ψ(x) - ∑ᵢ w(x, x^{(i)}) z(x, x^{(i)}) ψ(x^{(i)})`. -/
noncomputable def chamberDiracC (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (M : ℂ) • 1 - ∑ i, hoppingMatrix (chamberNeighbor p · i) fun x ↦
    bondPhaseC p z x i • bondHopping γ w ρ x.2 i

/-- The complex Dirac transpose reverses the connection and negates the transposed spin
matrices. This is an algebraic identity, without Hermitian or invertibility hypotheses. -/
theorem transpose_chamberDiracC (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    (chamberDiracC p γ w ρ M z)ᵀ =
      chamberDiracC p (fun ν ↦ -(γ ν)ᵀ) w ρ M z⁻¹ := by
  simp only [chamberDiracC, transpose_sub, transpose_smul, transpose_one, transpose_sum,
    transpose_hoppingMatrix (chamberNeighbor_involutive p _), bondPhaseC_chamberNeighbor,
    chamberNeighbor_snd, transpose_bondHopping, bondPhaseC_inv]

/-- For a `U(1)` link field the complex chamber Dirac matrix is `chamberDirac`. -/
theorem chamberDiracC_coe (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    chamberDiracC p γ w ρ M (fun b ↦ (u b : ℂ)) = chamberDirac p γ w ρ M u := by
  simp only [chamberDiracC, chamberDirac, bondPhaseC_coe]

/-- **The imaginary shift field** `b ↦ e^{q η_b}`: the factor of the link field at `A - iη`,
`e^{iq(A - iη)} = e^{iqA} e^{qη}`. -/
noncomputable def shiftField (q : ℝ) (η : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    CubicalCell X (Fin (n + 1)) 1 → ℂ :=
  fun b ↦ (Real.exp (q * η b) : ℂ)

/-- **The matrix of `Q_η`** ([LP1, eq:diag-shift-fermion-polynomial]): on the bond `x → x^{(i)}`
the block `(e(x, x^{(i)}) - 1) z(x, x^{(i)}) w(x, x^{(i)})`, `e = e^{±qη}` the shift factor of the
bond. -/
noncomputable def shiftMatrix (z e : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  ∑ i, hoppingMatrix (chamberNeighbor p · i) fun x ↦
    ((bondPhaseC p e x i - 1) * bondPhaseC p z x i) • bondHopping γ w ρ x.2 i

/-- **The matrix identity of the shift**: `𝒟(z e) = 𝒟(z) - Q`. -/
theorem chamberDiracC_mul (z e : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    chamberDiracC p γ w ρ M (z * e) =
      chamberDiracC p γ w ρ M z - shiftMatrix p γ w ρ z e := by
  simp only [chamberDiracC, shiftMatrix]
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hoppingMatrix_add]
  congr 1
  funext x
  rw [bondPhaseC_mul, ← add_smul]
  congr 1
  ring

/-- **[LP1, eq:diag-shift-fermion-polynomial], the matrix form**: at `A - iη` the chamber Dirac
matrix is `𝒟(A) - Q_η`. -/
theorem chamberDiracC_mul_shiftField (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (q : ℝ)
    (η : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    chamberDiracC p γ w ρ M (z * shiftField q η) =
      chamberDiracC p γ w ρ M z - shiftMatrix p γ w ρ z (shiftField q η) :=
  chamberDiracC_mul p γ w ρ M z _

omit [DecidableEq X] in
/-- **`Q_η` reads only the shifted links**: its block on the bond of type `i` at `x` vanishes
unless `i = n + 1` and the link under the bond has `η_b ≠ 0`. -/
theorem shiftMatrix_apply_eq_zero (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (q : ℝ)
    (η : CubicalCell X (Fin (n + 1)) 1 → ℝ) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2))
    (h : bondPhaseC p (shiftField q η) x i = 1) :
    ((bondPhaseC p (shiftField q η) x i - 1) * bondPhaseC p z x i) • bondHopping γ w ρ x.2 i =
      0 := by
  rw [h, sub_self, zero_mul, zero_smul]

omit [DecidableEq X] in
theorem bondPhaseC_shiftField_of_ne (q : ℝ) (η : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (x : X × SignedPerm (Fin (n + 1))) {i : Fin (n + 2)} (hi : i ≠ Fin.last (n + 1)) :
    bondPhaseC p (shiftField q η) x i = 1 := by
  simp [bondPhaseC, hi]

end Complex

/-! ### The fermion action -/

section Action

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

theorem gaussianForm_mem_center (D : Matrix κ κ ℂ) :
    gaussianForm D ∈ Subalgebra.center ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :=
  neg_mem (sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ Subalgebra.smul_mem _ (ι_mul_ι_mem_center _ _) _)

theorem gaussianForm_sub (D Q : Matrix κ κ ℂ) :
    gaussianForm (D - Q) = gaussianForm D - gaussianForm Q := by
  simp only [gaussianForm, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  abel

/-- **[M] Proposition 12.5, the fermion action** (`S(A - iη) = S(A) - Q_η`): with
`-S = gaussianForm 𝒟 = -ψ̄ 𝒟 ψ` and `Q_η = -gaussianForm Q = ψ̄ Q ψ`, the shifted matrix
`𝒟 - Q` has `-S(A - iη) = -S(A) + Q_η`. -/
theorem gaussianForm_sub_eq_add (D Q : Matrix κ κ ℂ) :
    gaussianForm (D - Q) = gaussianForm D + -gaussianForm Q := by
  rw [gaussianForm_sub, sub_eq_add_neg]

/-- **[LP1, §8.3]: `e^{-S(A - iη)} = e^{-S(A)} V_η`**, `V_η = e^{Q_η}` a finite polynomial by
nilpotence: the even forms commute. -/
theorem exp_gaussianForm_sub (D Q : Matrix κ κ ℂ) :
    IsNilpotent.exp (gaussianForm (D - Q)) =
      IsNilpotent.exp (gaussianForm D) * IsNilpotent.exp (-gaussianForm Q) := by
  rw [gaussianForm_sub_eq_add]
  have hc : Commute (gaussianForm D) (gaussianForm Q) :=
    Subalgebra.mem_center_iff.1 (gaussianForm_mem_center Q) _
  exact IsNilpotent.exp_add_of_commute hc.neg_right (isNilpotent_gaussianForm D)
    (isNilpotent_gaussianForm Q).neg

end Action

section Assembly

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **[LP1, §8.3], the chamber fermion**: `S(A - iη) - S(A) = -Q_η` for the chamber Dirac
matrix, `-S = gaussianForm 𝒟` and `Q_η = -gaussianForm (shiftMatrix …)`. -/
theorem gaussianForm_chamberDiracC_mul (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (q : ℝ)
    (η : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    gaussianForm (chamberDiracC p γ w ρ M (z * shiftField q η)) =
      gaussianForm (chamberDiracC p γ w ρ M z) +
        -gaussianForm (shiftMatrix p γ w ρ z (shiftField q η)) := by
  rw [chamberDiracC_mul_shiftField, gaussianForm_sub_eq_add]

/-- **[LP1, §8.3]: `e^{-S(A - iη)} = e^{-S(A)} V_η`** for the chamber fermion. -/
theorem exp_gaussianForm_chamberDiracC_mul (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (q : ℝ)
    (η : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    IsNilpotent.exp (gaussianForm (chamberDiracC p γ w ρ M (z * shiftField q η))) =
      IsNilpotent.exp (gaussianForm (chamberDiracC p γ w ρ M z)) *
        IsNilpotent.exp (-gaussianForm (shiftMatrix p γ w ρ z (shiftField q η))) := by
  rw [chamberDiracC_mul_shiftField, exp_gaussianForm_sub]

end Assembly

/-- **The shifted observables** (`P^{(η)}`, [LP1, §8.3]): a character `e^{i⟪δ, A⟫}` at
`A - iη` is `e^{⟪δ, η⟫} e^{i⟪δ, A⟫}`. -/
theorem cexp_I_mul_sub_I_mul (δA δη : ℝ) :
    Complex.exp (Complex.I * ((δA : ℂ) - Complex.I * δη)) =
      (Real.exp δη : ℂ) * Complex.exp (Complex.I * δA) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [mul_sub, ← mul_assoc, Complex.I_mul_I]
  ring

end AffineSignedPerm
