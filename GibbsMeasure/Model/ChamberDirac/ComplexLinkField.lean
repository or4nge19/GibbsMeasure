/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac

/-!
# The chamber Dirac matrix of a complex link field

The chamber Dirac matrix `chamberDirac` takes a `U(1)` link field `u_b = e^{iqA(b)}`. The
imaginary shift `A - iη` of the contour argument ([LP1, §8.3]) and the complex connections of the
coarse analysis ([FBM1, §6]) need the same matrix with complex link weights `z_b`. This file owns
those weights and that matrix; it imports only the chamber Dirac matrix itself.

## Main definitions

* `AffineSignedPerm.bondLink`: the link under a bond of type `n + 1`.
* `AffineSignedPerm.bondPhaseC`: the phase of a bond in a complex link field `z` — `z` forward
  along the photon link, `z⁻¹` backward, `1` on the bonds of type `≠ n + 1`.
* `AffineSignedPerm.chamberDiracC`: the chamber Dirac matrix of a complex link field.

## Main results

* `bondPhaseC_coe`, `chamberDiracC_coe`: for a `U(1)` field they are `bondPhase` and
  `chamberDirac`.
* `bondPhaseC_mul`, `bondPhaseC_inv`, `bondPhaseC_chamberNeighbor`: bond phases are
  multiplicative, invert with the field and under reversal of the bond;
  `transpose_chamberDiracC`: the transpose reverses the connection.
* `bondPhaseC_last`, `bondPhaseC_congr`: a bond phase reads only the link under the bond.
* `neg_const_linkField`: the negative of the constant field `z` along the direction `0` is the
  constant field `-z`.
* `chamberDiracC_apply`, `chamberDiracC_row_congr`: the entries, and equal bond phases at a site
  give equal rows.

Also here (homes of inputs): `bondPhaseC_one`, `chamberDiracC_apply_eq_zero`,
`chamberDiracC_one_apply_of_last`, `chamberDiracC_add_mass` (entries of the chamber matrix at the
unit link field).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3.
* FBM1: *Chamber fermion locality and local integration*, §6.
-/

@[expose] public section

open Equiv Finset Function Matrix SemidirectProduct CubicalCell

namespace AffineSignedPerm

section LinkField

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The link under a bond of type `n + 1`**: from `k` to `k + e ν` if the bond at `(k, r)` moves
along `+e ν` (`ν = r 0`), from `k - e ν` to `k` if it moves along `-e ν`. -/
noncomputable def bondLink (x : X × SignedPerm (Fin (n + 1))) : CubicalCell X (Fin (n + 1)) 1 :=
  if x.2.left (x.2.right 0) = 1 then linkEquiv (x.1, x.2.right 0)
  else linkEquiv (x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0)

/-- The **phase of a bond in a complex link field** `z`: as `bondPhase`, with `z` in place of the
`U(1)` field — `z (k, μ)` forward along the photon link, `z (k - e μ, μ)⁻¹` backward, and `1` for
bonds of type `≠ n + 1`. -/
noncomputable def bondPhaseC (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) : ℂ :=
  if i = Fin.last (n + 1) then
    if x.2.left (x.2.right 0) = 1 then z (linkEquiv (x.1, x.2.right 0))
    else (z (linkEquiv (x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0)))⁻¹
  else 1

theorem bondPhaseC_coe (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p (fun b ↦ (u b : ℂ)) x i = bondPhase p u x i := by
  unfold bondPhaseC bondPhase
  split_ifs <;> simp

theorem bondPhaseC_mul (z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p (z * z') x i = bondPhaseC p z x i * bondPhaseC p z' x i := by
  unfold bondPhaseC
  split_ifs <;> simp [Pi.mul_apply, mul_comm]

/-- Inverting the complex link field inverts every bond phase, including zero-valued links. -/
theorem bondPhaseC_inv (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p z⁻¹ x i = (bondPhaseC p z x i)⁻¹ := by
  unfold bondPhaseC
  split_ifs <;> simp

/-- Reversing a chamber bond inverts its complex phase. -/
theorem bondPhaseC_chamberNeighbor (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p z (chamberNeighbor p x i) i = (bondPhaseC p z x i)⁻¹ := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hr := right_mul_wallReflection_last_right x.2
    have hl := left_mul_wallReflection_last_right x.2
    simp only [bondPhaseC, ite_true, chamberNeighbor_last_fst, chamberNeighbor_snd, hr, hl]
    rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h <;> rw [h]
    · simp [show (-1 : ℤˣ) ≠ 1 by decide]
    · simp [show (-1 : ℤˣ) ≠ 1 by decide, sub_eq_add_neg]
  · simp [bondPhaseC, hi]

/-- The complex phase of the bond of type `n + 1` is that of its link, or its inverse. -/
theorem bondPhaseC_last (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) :
    bondPhaseC p z x (Fin.last (n + 1)) =
      if x.2.left (x.2.right 0) = 1 then z (bondLink p x) else (z (bondLink p x))⁻¹ := by
  simp only [bondPhaseC, ite_true, bondLink]
  split_ifs <;> rfl

/-- **A complex bond phase depends only on the link under the bond.** -/
theorem bondPhaseC_congr {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (x : X × SignedPerm (Fin (n + 1))) (h : z (bondLink p x) = z' (bondLink p x))
    (i : Fin (n + 2)) : bondPhaseC p z x i = bondPhaseC p z' x i := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    rw [bondPhaseC_last, bondPhaseC_last, h]
  · simp [bondPhaseC, hi]

/-- The negative of a constant directional field is the constant field of the negated value. -/
theorem neg_const_linkField {N : ℕ} (z : ℂ) :
    -(fun b : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 ↦
        if (linkEquiv.symm b).2 = 0 then z else 0) =
      fun b ↦ if (linkEquiv.symm b).2 = 0 then -z else 0 := by
  funext b
  simp only [Pi.neg_apply]
  split_ifs <;> simp

end LinkField

section Matrix

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ)

/-- **The chamber Dirac matrix of a complex link field** `z`:
`(𝒟 ψ)(x) = M ψ(x) - ∑ᵢ w(x, x^{(i)}) z(x, x^{(i)}) ψ(x^{(i)})`. -/
noncomputable def chamberDiracC (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (M : ℂ) • 1 - ∑ i, hoppingMatrix (chamberNeighbor p · i) fun x ↦
    bondPhaseC p z x i • bondHopping γ w ρ x.2 i

theorem chamberDiracC_apply (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    chamberDiracC p γ w ρ M z a b = (if a = b then (M : ℂ) else 0) -
      ∑ i, if chamberNeighbor p a.1 i = b.1 then
        bondPhaseC p z a.1 i * bondHopping γ w ρ a.1.2 i a.2 b.2 else 0 := by
  simp [chamberDiracC, Matrix.one_apply, hoppingMatrix_apply, Matrix.sum_apply]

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

/-- **The rows of the complex chamber Dirac matrix are local**: equal complex bond phases at `a.1`
give equal rows (`U(1)` fields: `chamberDirac_row_congr`). -/
theorem chamberDiracC_row_congr {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (a : (X × SignedPerm (Fin (n + 1))) × s)
    (h : ∀ i, bondPhaseC p z a.1 i = bondPhaseC p z' a.1 i)
    (b : (X × SignedPerm (Fin (n + 1))) × s) :
    chamberDiracC p γ w ρ M z a b = chamberDiracC p γ w ρ M z' a b := by
  rw [chamberDiracC_apply, chamberDiracC_apply]
  simp_rw [h]

end Matrix

section BondPhaseOne

variable {n N : ℕ} {s : Type*} [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- The bond phases of the zero field are one. -/
theorem bondPhaseC_one {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p (fun _ ↦ (1 : ℂ)) x i = 1 := by
  unfold bondPhaseC
  split_ifs <;> simp

end BondPhaseOne

section ChamberEntries

variable {n N : ℕ}

variable {s : Type*} [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- An entry of the chamber matrix vanishes off the diagonal and the bonds. -/
theorem chamberDiracC_apply_eq_zero {X : Type*} [AddCommGroup X] [DecidableEq X]
    (p : (Fin (n + 1) → ℤ) →+ X) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    {a b : (X × SignedPerm (Fin (n + 1))) × s} (hab : a ≠ b)
    (h : ∀ i, chamberNeighbor p a.1 i ≠ b.1) : chamberDiracC p γ w ρ M z a b = 0 := by
  rw [chamberDiracC_apply, ite_eq_right hab, Finset.sum_eq_zero fun i _ ↦ ite_eq_right (h i),
    sub_zero]

/-- The entry of the zero-field chamber matrix along an external bond is minus its hopping block. -/
theorem chamberDiracC_one_apply_of_last {X : Type*} [AddCommGroup X] [DecidableEq X]
    (p : (Fin (n + 1) → ℤ) →+ X) {a b : (X × SignedPerm (Fin (n + 1))) × s}
    (hb : chamberNeighbor p a.1 (Fin.last (n + 1)) = b.1) (hne : a.1.1 ≠ b.1.1) :
    chamberDiracC p γ w ρ M (fun _ ↦ 1) a b =
      -bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 := by
  have hab : a ≠ b := fun h ↦ hne (by rw [h])
  rw [chamberDiracC_apply, ite_eq_right hab, Finset.sum_eq_single (Fin.last (n + 1))
    (fun i _ hi ↦ ite_eq_right fun h ↦ hne ((chamberNeighbor_fst_of_ne p a.1 hi).symm.trans
      (congrArg Prod.fst h))) (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left hb,
    bondPhaseC_one, one_mul, zero_sub]

end ChamberEntries

/-- The mass enters the chamber matrix as a multiple of the identity. -/
theorem chamberDiracC_add_mass {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*}
    [DecidableEq s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ m M : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    chamberDiracC p γ w ρ (m + M) z = (m : ℂ) • 1 + chamberDiracC p γ w ρ M z := by
  simp only [chamberDiracC, Complex.ofReal_add, add_smul, add_sub_assoc]

end AffineSignedPerm
