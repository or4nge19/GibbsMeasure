/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockMean
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChainAdjustment

/-!
# Local reconstruction of the mean field

[RN1, §7] reconstructs the unit-site field from the chamber field by the map
`T_k = Q_k (b⁻¹ D_A + 1 + μ/b)`, `Q_k` the normalized block average, and splits each of its rows
over a union `Y` of cubes into the ordinary legs over `Y` and the Hölder legs of the bonds leaving
`Y`. This file builds these objects on the chamber lattice with C9's block average
`AffineSignedPerm.blockAverage` (blocks of photon sites `β`, phases `φ` on photon sites, a real
connection), the chamber Dirac operator of mesh `η` written as `η⁻¹ ∑ᵢ Δᵢ`
(`bondDifference`, `chamberDirac_eq_sum_bondDifference`), and proves:

* `reconstruction`, `reconstructionIn`, `reconstructionOut`, `holderQuotient`
  ([RN1, eq:rg-reconstruction-two-pieces]) and the local identity
  `T_Y^{(1)} + T_Y^{(2)} δ_α = T_k` (`reconstructionIn_add_reconstructionOut_mul`,
  [RN1, eq:rg-reconstruction-local-identity]);
* `blockedOperator`, `meanField` and the recovery `T_k H_k = 1`
  (`reconstruction_mul_meanField`, [RN1, thm:reconstruction (iv)], from the generic
  `Matrix.recovery_mul_eq_one` and `blockAverage_mul_blockLift`);
* the cancellation of the stencil under the average (`blockAverage_mul_sum_bondDifference_apply`):
  for balanced weights the inner differences cancel and `(Q ∑ᵢ Δᵢ)(e, x)` is
  `|E_e|⁻¹ ([x ∈ E_e] φ(x) - [x^{(l)} ∈ E_e] φ(x^{(l)}) U) w(x^{(l)}, x)`;
* the entries of the first row (`blockAverage_mul_stencilIn_apply`) and their site bound
  (`sum_norm_blockAverage_mul_stencilIn_apply_le`): a column contributes `|E|⁻¹ K` times the
  phase defect (`phaseDefect`) when both ends of its last bond lie in the block, `2` when it
  exits, `1` when it enters (`K` a row bound of the last hopping block);
* the row bounds before the geometry (`sum_norm_reconstructionIn_le`,
  `sum_norm_reconstructionOut_le`):
  `|T_Y^{(1)}|_{1,∞} ≤ |1 + μ/b| + |b η|⁻¹ |E|⁻¹ K (∑ |δ| + 3 #{bonds leaving E})` and
  `|T_Y^{(2)}|_{1,∞} ≤ |b⁻¹ η⁻¹ h| |E|⁻¹ K #{bonds leaving Y}` (`card_enter_eq_card_exit`);
* the local substitution `sub_{Y,A}` ([RN1, eq:rg-step-local-substitution]) as the generator
  substitution `Extraction.chainHom (Extraction.substImg Ψ row)` with the rows
  `Extraction.rowVector`: it decreases the coefficient norm when `∑ |T₁| w₁ + ∑ |T₂| w₂ ≤ w₃`
  (`weightedCoeffNorm_chainHom_substImg_le`, `sum_norm_rowVector_mul_le`), and it represents the
  evaluation at the mean field (`comp_chainHom_substImg`, `map_ι_rowVector`,
  `reconstructionIn_add_reconstructionOut_mul_meanField`).

Not formalized here: the face count and the curvature bound of the phase defect for the nested
phases (hence the explicit constant `C_T`), complex connections (the block average has unimodular
phases), the barred rows, and the covariance identities.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §7: Theorem B (`thm:reconstruction`), Proposition 7.1
  (`prop:rg-reconstruction-estimate`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell

namespace AffineSignedPerm

section Average

variable {V B s : Type*} [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype s] [DecidableEq s]

/-- **The entries of `Q diag(d) H`** for a block average `Q`, a diagonal weight `d` on the sites
and a hopping matrix `H` along an involution `N`. -/
theorem blockAverage_mul_diagonal_mul_hoppingMatrix_apply (β : V → B) (φ : V → Circle)
    (d : V → ℂ) {N : V → V} (hN : Involutive N) (Bm : V → Matrix s s ℂ) (a : B × s)
    (b : V × s) :
    (blockAverage (s := s) β φ * diagonal (fun v : V × s ↦ d v.1) * hoppingMatrix N Bm) a b =
      if β (N b.1) = a.1 then (φ (N b.1) : ℂ) * ((#{v | β v = a.1} : ℕ) : ℂ)⁻¹ *
        d (N b.1) * Bm (N b.1) a.2 b.2 else 0 := by
  rw [Matrix.mul_assoc, mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (N b.1)]
  · rw [Finset.sum_eq_single a.2]
    · rw [blockAverage_apply, diagonal_mul, hoppingMatrix_apply, ite_eq_left (hN b.1)]
      by_cases h : β (N b.1) = a.1
      · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h]
        ring
      · rw [ite_eq_right fun h' ↦ h h'.1, ite_eq_right h, zero_mul]
    · intro α _ hα
      rw [blockAverage_apply, ite_eq_right fun h ↦ hα h.2, zero_mul]
    · simp
  · intro v _ hv
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [diagonal_mul, hoppingMatrix_apply, ite_eq_right fun h ↦ hv (by rw [← h, hN]), mul_zero,
      mul_zero]
  · simp

/-- **The entries of `Q H`** for a hopping matrix `H` along an involution `N`. -/
theorem blockAverage_mul_hoppingMatrix_apply (β : V → B) (φ : V → Circle) {N : V → V}
    (hN : Involutive N) (Bm : V → Matrix s s ℂ) (a : B × s) (b : V × s) :
    (blockAverage (s := s) β φ * hoppingMatrix N Bm) a b =
      if β (N b.1) = a.1 then (φ (N b.1) : ℂ) * ((#{v | β v = a.1} : ℕ) : ℂ)⁻¹ *
        Bm (N b.1) a.2 b.2 else 0 := by
  have h := blockAverage_mul_diagonal_mul_hoppingMatrix_apply β φ (fun _ ↦ 1) hN Bm a b
  rw [diagonal_one, Matrix.mul_one] at h
  rw [h]
  simp only [mul_one]

end Average

end AffineSignedPerm

namespace AffineSignedPerm

section Stencil

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  (u : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- **The difference of type `i`** of the chamber stencil:
`(Δᵢ ψ)(x) = w(x, x^{(i)}) (ψ(x) - U(x, x^{(i)}) ψ(x^{(i)}))`. -/
def bondDifference (i : Fin (n + 2)) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  hoppingMatrix id (fun x ↦ bondHopping γ w ρ x.2 i) -
    hoppingMatrix (chamberNeighbor p · i) fun x ↦ (bondPhase p u x i : ℂ) • bondHopping γ w ρ x.2 i

/-- **The massless chamber Dirac matrix is the sum of the differences** for balanced weights. -/
theorem chamberDirac_eq_sum_bondDifference (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) :
    chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i) u = ∑ i, bondDifference p γ w ρ u i := by
  rw [chamberDirac_eq_smul_one_add_sum (p := p) (γ := γ) (ρ := ρ) (M := ρ / 2 * ∑ i, w i)
    (u := u) hw, sub_self, Complex.ofReal_zero, zero_smul, zero_add]
  rfl

/-- **Reversing a bond reverses the spin part of its hopping block.** -/
theorem bondHopping_mul_wallReflection_right (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondHopping γ w ρ (r * (wallReflection i).right) i = bondHopping (-γ) w ρ r i := by
  simp only [bondHopping, bondDirection_mul_wallReflection_right, Pi.neg_apply,
    Complex.ofReal_neg, neg_smul, smul_neg]

/-- **The reversed hopping blocks balance as the forward ones**: `∑ᵢ w(x^{(i)}, x) = (ρ/2) ∑ wᵢ`. -/
theorem sum_bondHopping_mul_wallReflection_right (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (r : SignedPerm (Fin (n + 1))) :
    ∑ i, bondHopping γ w ρ (r * (wallReflection i).right) i = ∑ i, bondHopping γ w ρ r i := by
  simp only [bondHopping_mul_wallReflection_right]
  rw [sum_bondHopping (-γ) hw, sum_bondHopping γ hw]

/-- **The balance of the inner differences**: the differences of the types `i ≤ n` add up to the
negative of the last one,
`∑_{i ≤ n} (w(x, x^{(i)}) - w(x^{(i)}, x)) = w(x^{(l)}, x) - w(x, x^{(l)})`. -/
theorem sum_castSucc_bondHopping_sub (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (r : SignedPerm (Fin (n + 1))) :
    ∑ j : Fin (n + 1), (bondHopping γ w ρ r j.castSucc -
      bondHopping γ w ρ (r * (wallReflection j.castSucc).right) j.castSucc) =
      bondHopping γ w ρ (r * (wallReflection (Fin.last (n + 1))).right) (Fin.last (n + 1)) -
        bondHopping γ w ρ r (Fin.last (n + 1)) := by
  have h := sum_bondHopping_mul_wallReflection_right γ w ρ hw r
  rw [Fin.sum_univ_castSucc (fun i ↦ bondHopping γ w ρ (r * (wallReflection i).right) i),
    Fin.sum_univ_castSucc (fun i ↦ bondHopping γ w ρ r i)] at h
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm (bondHopping γ w ρ _ _)]
  exact h.symm

end Stencil

end AffineSignedPerm

namespace AffineSignedPerm

section Block

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {B : Type*}
  [DecidableEq B] (β : X → B) (φ : X → Circle)

/-- **The entries of `Q Δᵢ`**. -/
theorem blockAverage_mul_bondDifference_apply (i : Fin (n + 2))
    (a : B × s) (b : (X × SignedPerm (Fin (n + 1))) × s) :
    (blockAverage (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
      bondDifference p γ w ρ u i) a b =
      ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℂ)⁻¹ *
        ((if β b.1.1 = a.1 then (φ b.1.1 : ℂ) * bondHopping γ w ρ b.1.2 i a.2 b.2 else 0) -
          (if β (chamberNeighbor p b.1 i).1 = a.1 then (φ (chamberNeighbor p b.1 i).1 : ℂ) *
            bondPhase p u (chamberNeighbor p b.1 i) i *
              bondHopping γ w ρ (chamberNeighbor p b.1 i).2 i a.2 b.2 else 0)) := by
  rw [bondDifference, Matrix.mul_sub, Matrix.sub_apply,
    blockAverage_mul_hoppingMatrix_apply _ _
      (fun _ ↦ rfl : Involutive (id : X × SignedPerm (Fin (n + 1)) → _)),
    blockAverage_mul_hoppingMatrix_apply _ _ (chamberNeighbor_involutive p i)]
  simp only [id, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The cancellation of the stencil under the average**: for balanced weights,
`(Q ∑ᵢ Δᵢ)(e, x) = |E_e|⁻¹ ([x ∈ E_e] φ(x) - [x^{(l)} ∈ E_e] φ(x^{(l)}) U(x^{(l)}, x))
w(x^{(l)}, x)`: the inner differences cancel by the balance, and only the last bond survives. -/
theorem blockAverage_mul_sum_bondDifference_apply (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (a : B × s) (b : (X × SignedPerm (Fin (n + 1))) × s) :
    (blockAverage (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
      ∑ i, bondDifference p γ w ρ u i) a b =
      ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℂ)⁻¹ *
        ((if β b.1.1 = a.1 then (φ b.1.1 : ℂ) else 0) -
          (if β (chamberNeighbor p b.1 (Fin.last (n + 1))).1 = a.1 then
            (φ (chamberNeighbor p b.1 (Fin.last (n + 1))).1 : ℂ) *
              bondPhase p u (chamberNeighbor p b.1 (Fin.last (n + 1))) (Fin.last (n + 1))
            else 0)) *
        bondHopping γ w ρ (chamberNeighbor p b.1 (Fin.last (n + 1))).2 (Fin.last (n + 1))
          a.2 b.2 := by
  set N := ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℂ)⁻¹
  rw [Matrix.mul_sum, Matrix.sum_apply]
  simp only [blockAverage_mul_bondDifference_apply]
  rw [Fin.sum_univ_castSucc]
  have hcs (j : Fin (n + 1)) :
      N * ((if β b.1.1 = a.1 then (φ b.1.1 : ℂ) * bondHopping γ w ρ b.1.2 j.castSucc a.2 b.2
          else 0) -
        (if β (chamberNeighbor p b.1 j.castSucc).1 = a.1 then
          (φ (chamberNeighbor p b.1 j.castSucc).1 : ℂ) *
            bondPhase p u (chamberNeighbor p b.1 j.castSucc) j.castSucc *
              bondHopping γ w ρ (chamberNeighbor p b.1 j.castSucc).2 j.castSucc a.2 b.2
          else 0)) =
      N * (if β b.1.1 = a.1 then (φ b.1.1 : ℂ) * (bondHopping γ w ρ b.1.2 j.castSucc -
        bondHopping γ w ρ (b.1.2 * (wallReflection j.castSucc).right) j.castSucc) a.2 b.2
        else 0) := by
    have hj := Fin.castSucc_ne_last j
    rw [chamberNeighbor_fst_of_ne p b.1 hj, chamberNeighbor_snd]
    have hU : bondPhase p u (chamberNeighbor p b.1 j.castSucc) j.castSucc = 1 := by
      simp [bondPhase, hj]
    rw [hU]
    split_ifs
    · rw [Matrix.sub_apply]
      push_cast
      ring
    · ring
  rw [Finset.sum_congr rfl fun j _ ↦ hcs j, ← Finset.mul_sum]
  have hsum : (∑ j : Fin (n + 1), if β b.1.1 = a.1 then (φ b.1.1 : ℂ) *
      (bondHopping γ w ρ b.1.2 j.castSucc -
        bondHopping γ w ρ (b.1.2 * (wallReflection j.castSucc).right) j.castSucc) a.2 b.2
        else 0) =
      if β b.1.1 = a.1 then (φ b.1.1 : ℂ) * (bondHopping γ w ρ
        (b.1.2 * (wallReflection (Fin.last (n + 1))).right) (Fin.last (n + 1)) -
          bondHopping γ w ρ b.1.2 (Fin.last (n + 1))) a.2 b.2 else 0 := by
    split_ifs
    · rw [← Finset.mul_sum, ← sum_castSucc_bondHopping_sub γ w ρ hw b.1.2, Matrix.sum_apply]
    · simp
  rw [hsum, chamberNeighbor_snd]
  split_ifs
  · rw [Matrix.sub_apply]
    ring
  · rw [Matrix.sub_apply]
    ring
  · ring
  · ring

/-! ### The reconstruction map and its two rows -/

section Rows

variable (Y : Set X) [DecidablePred (· ∈ Y)] (η b μ h : ℝ)

/-- **The leaving sites**: the chamber sites whose bond of the last type leaves `Y`. -/
def outDiag : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  diagonal fun v ↦ if (chamberNeighbor p v.1 (Fin.last (n + 1))).1 ∈ Y then 0 else 1

/-- **The reconstruction map** `T_k = Q (b⁻¹ D_A + 1 + μ/b)`
([RN1, eq:rg-reconstruction-definition]) with `D_A = η⁻¹ ∑ᵢ Δᵢ` the chamber Dirac operator of
mesh `η` (`Q` the chamber block average). -/
def reconstruction : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  blockAverage (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
    ((b : ℂ)⁻¹ • ((η : ℂ)⁻¹ • ∑ i, bondDifference p γ w ρ u i) + (1 + (μ : ℂ) / b) • 1)

/-- **The first row** `T_Y^{(1)}` ([RN1, eq:rg-reconstruction-two-pieces]): the differences of the
last type leaving `Y` removed. -/
def reconstructionIn : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  blockAverage (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
    ((b : ℂ)⁻¹ • ((η : ℂ)⁻¹ • (∑ i, bondDifference p γ w ρ u i -
      outDiag p Y * bondDifference p γ w ρ u (Fin.last (n + 1)))) + (1 + (μ : ℂ) / b) • 1)

/-- **The second row** `T_Y^{(2)}` ([RN1, eq:rg-reconstruction-two-pieces]) on the Hölder legs of
the leaving bonds, `h = η^α` their Hölder scale: `-b⁻¹ η^{α-1} Q 1_{out} w(·, ·^{(l)})`. -/
def reconstructionOut : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  -((b : ℂ)⁻¹ * (η : ℂ)⁻¹ * h) •
    (blockAverage (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
      outDiag p Y * hoppingMatrix id fun x ↦ bondHopping γ w ρ x.2 (Fin.last (n + 1)))

/-- **The covariant Hölder quotient** of the last bond, `h⁻¹ (U(x, x^{(l)}) ψ(x^{(l)}) - ψ(x))`. -/
def holderQuotient :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (h : ℂ)⁻¹ • (hoppingMatrix (chamberNeighbor p · (Fin.last (n + 1)))
    (fun x ↦ (bondPhase p u x (Fin.last (n + 1)) : ℂ) • (1 : Matrix s s ℂ)) - 1)

omit [DecidableEq B] in
theorem hoppingMatrix_mul_holderQuotient :
    (hoppingMatrix id fun x ↦ bondHopping γ w ρ x.2 (Fin.last (n + 1))) *
        holderQuotient p u h = -((h : ℂ)⁻¹ • bondDifference p γ w ρ u (Fin.last (n + 1))) := by
  rw [holderQuotient, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
    hoppingMatrix_mul_hoppingMatrix, Function.comp_id, bondDifference, ← smul_neg, neg_sub]
  have hB : (fun x : X × SignedPerm (Fin (n + 1)) ↦ bondHopping γ w ρ x.2 (Fin.last (n + 1)) *
      ((bondPhase p u (id x) (Fin.last (n + 1)) : ℂ) • (1 : Matrix s s ℂ))) =
      fun x ↦ (bondPhase p u x (Fin.last (n + 1)) : ℂ) • bondHopping γ w ρ x.2 (Fin.last (n + 1)) :=
    funext fun x ↦ by rw [Matrix.mul_smul, Matrix.mul_one, id]
  rw [hB]

/-- **The local identity** ([RN1, eq:rg-reconstruction-local-identity]): on the Hölder legs of the
evaluated field, `T_Y^{(1)} + T_Y^{(2)} δ = T_k`. -/
theorem reconstructionIn_add_reconstructionOut_mul (hh : h ≠ 0) :
    reconstructionIn p γ w ρ u β φ Y η b μ +
        reconstructionOut p γ w ρ β φ Y η b h * holderQuotient p u h =
      reconstruction p γ w ρ u β φ η b μ := by
  rw [reconstructionOut, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    hoppingMatrix_mul_holderQuotient p γ w ρ u h,
    Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, smul_neg, neg_smul, neg_neg,
    smul_smul, reconstructionIn, reconstruction]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  rw [show (b : ℂ)⁻¹ * (η : ℂ)⁻¹ * h * (h : ℂ)⁻¹ = (b : ℂ)⁻¹ * (η : ℂ)⁻¹ by field_simp]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, smul_sub, ← Matrix.mul_assoc,
    smul_smul]
  abel

/-- **The blocked operator** `F_∞ = D_A + μ + b Q♯Q` ([RN1, §7]). -/
def blockedOperator :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (η : ℂ)⁻¹ • ∑ i, bondDifference p γ w ρ u i + (μ : ℂ) • 1 +
    (b : ℂ) • blockMean (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1)

/-- **The mean-field map** `H_k = b F_∞⁻¹ Q♯`. -/
def meanField : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ :=
  (b : ℂ) • ((blockedOperator p γ w ρ u β φ η b μ)⁻¹ *
    blockLift (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1))

/-- **The recovery identity** `T_k H_k = 1` ([RN1, thm:reconstruction (iv)]) where `F_∞` is
invertible, every block nonempty. -/
theorem reconstruction_mul_meanField [Finite B] (hβ : Surjective β) (hb : b ≠ 0)
    (hF : IsUnit (blockedOperator p γ w ρ u β φ η b μ).det) :
    reconstruction p γ w ρ u β φ η b μ * meanField p γ w ρ u β φ η b μ = 1 := by
  have := Fintype.ofFinite B
  have hβ' : Surjective fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1 := fun e ↦ by
    obtain ⟨c, hc⟩ := hβ e
    exact ⟨(c, 1), hc⟩
  have hQQ := blockAverage_mul_blockLift (s := s) _ (fun v : X × SignedPerm (Fin (n + 1)) ↦ φ v.1)
    hβ'
  rw [blockedOperator, ← blockLift_mul_blockAverage] at hF
  have h := recovery_mul_eq_one (b := (b : ℂ)) (μ := (μ : ℂ)) (by exact_mod_cast hb) hQQ hF
  rw [reconstruction, meanField, blockedOperator, ← blockLift_mul_blockAverage]
  exact h

/-- **The two rows recover the mean field** ([RN1, thm:reconstruction (iv)]):
`(T_Y^{(1)} + T_Y^{(2)} δ) H_k = 1`; with `Extraction.map_ι_rowVector` the local substitution
returns the unit generators on evaluation at `ψ = H_k Φ` and its Hölder quotients. -/
theorem reconstructionIn_add_reconstructionOut_mul_meanField [Finite B] (hβ : Surjective β)
    (hb : b ≠ 0) (hh : h ≠ 0) (hF : IsUnit (blockedOperator p γ w ρ u β φ η b μ).det) :
    (reconstructionIn p γ w ρ u β φ Y η b μ +
        reconstructionOut p γ w ρ β φ Y η b h * holderQuotient p u h) *
      meanField p γ w ρ u β φ η b μ = 1 := by
  rw [reconstructionIn_add_reconstructionOut_mul p γ w ρ u β φ Y η b μ h hh]
  exact reconstruction_mul_meanField p γ w ρ u β φ η b μ hβ hb hF

/-! ### The cancellation of the first row -/

/-- **The phase defect** of the last bond at `v`: `φ(c₃) U(c₃, c) - φ(c)`. -/
def phaseDefect (v : X × SignedPerm (Fin (n + 1))) : ℂ :=
  (φ (chamberNeighbor p v (Fin.last (n + 1))).1 : ℂ) *
    bondPhase p u (chamberNeighbor p v (Fin.last (n + 1))) (Fin.last (n + 1)) - φ v.1

/-- **The entries of `Q (∑ᵢ Δᵢ - 1_{out} Δ_l)`**, the stencil part of `T_Y^{(1)}`. -/
theorem blockAverage_mul_stencilIn_apply (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (a : B × s) (x : X × SignedPerm (Fin (n + 1))) (β' : s) :
    (blockAverage (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
      (∑ i, bondDifference p γ w ρ u i -
        outDiag (s := s) p Y * bondDifference p γ w ρ u (Fin.last (n + 1))) :
      Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) a (x, β') =
      ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℂ)⁻¹ *
        (((if β x.1 = a.1 then (φ x.1 : ℂ) else 0) -
          (if β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 ∧ x.1 ∈ Y then
            (φ (chamberNeighbor p x (Fin.last (n + 1))).1 : ℂ) *
              bondPhase p u (chamberNeighbor p x (Fin.last (n + 1))) (Fin.last (n + 1))
            else 0)) *
          bondHopping γ w ρ (chamberNeighbor p x (Fin.last (n + 1))).2 (Fin.last (n + 1))
            a.2 β' -
        (if β x.1 = a.1 ∧ (chamberNeighbor p x (Fin.last (n + 1))).1 ∉ Y then (φ x.1 : ℂ)
          else 0) * bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β') := by
  rw [Matrix.mul_sub, Matrix.sub_apply, blockAverage_mul_sum_bondDifference_apply p γ w ρ u β φ hw,
    ← Matrix.mul_assoc, bondDifference, Matrix.mul_sub, Matrix.sub_apply, outDiag,
    blockAverage_mul_diagonal_mul_hoppingMatrix_apply _ _
      (fun v ↦ if (chamberNeighbor p v (Fin.last (n + 1))).1 ∈ Y then (0 : ℂ) else 1)
      (fun _ ↦ rfl : Involutive (id : X × SignedPerm (Fin (n + 1)) → _)),
    blockAverage_mul_diagonal_mul_hoppingMatrix_apply _ _
      (fun v ↦ if (chamberNeighbor p v (Fin.last (n + 1))).1 ∈ Y then (0 : ℂ) else 1)
      (chamberNeighbor_involutive p (Fin.last (n + 1)))]
  simp only [id, chamberNeighbor_chamberNeighbor, Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : β x.1 = a.1 <;> by_cases h2 : β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 <;>
    by_cases h3 : x.1 ∈ Y <;> by_cases h4 : (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ Y <;>
    simp [h1, h2, h3, h4] <;> ring

/-- **The site bound of the first row** ([RN1, prop:rg-reconstruction-estimate], the reindexing):
the column of a site `x` contributes at most `|E|⁻¹ K` times the phase defect (both ends in the
block), `2` (`x` exits), or `1` (`x` enters). -/
theorem sum_norm_blockAverage_mul_stencilIn_apply_le (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {K : ℝ} (hK : ∀ r α, ∑ β', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α β'‖ ≤ K)
    (a : B × s) (hEY : ∀ c, β c = a.1 → c ∈ Y) (x : X × SignedPerm (Fin (n + 1))) :
    ∑ β', ‖(blockAverage (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ φ v.1) * (∑ i, bondDifference p γ w ρ u i -
          outDiag (s := s) p Y * bondDifference p γ w ρ u (Fin.last (n + 1))) :
        Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) a (x, β')‖ ≤
      ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹ * K *
        ((if β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 then
            ‖phaseDefect p u φ x‖ else 0) +
          (if β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ a.1 then 2 else 0) +
          (if β x.1 ≠ a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 then 1 else 0)) := by
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hK x.2 a.2)
  simp only [blockAverage_mul_stencilIn_apply p γ w ρ u β φ Y hw]
  set N := ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℂ)⁻¹
  set A := (if β x.1 = a.1 then (φ x.1 : ℂ) else 0) -
    (if β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 ∧ x.1 ∈ Y then
      (φ (chamberNeighbor p x (Fin.last (n + 1))).1 : ℂ) *
        bondPhase p u (chamberNeighbor p x (Fin.last (n + 1))) (Fin.last (n + 1)) else 0)
  set C := if β x.1 = a.1 ∧ (chamberNeighbor p x (Fin.last (n + 1))).1 ∉ Y then (φ x.1 : ℂ)
    else 0
  have hN : ‖N‖ = ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  have hAC : ‖A‖ + ‖C‖ ≤
      (if β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 then
          ‖phaseDefect p u φ x‖ else 0) +
        (if β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ a.1 then 2 else 0) +
        (if β x.1 ≠ a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 then 1 else 0) := by
    by_cases h1 : β x.1 = a.1 <;> by_cases h2 : β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1
    · have hx := hEY _ h1
      have hx' := hEY _ h2
      have hA : A = -phaseDefect p u φ x := by
        simp only [A, phaseDefect, h1, h2, hx, and_self, ite_true]
        ring
      have hC : C = 0 := by simp [C, hx']
      rw [hA, hC, norm_neg, norm_zero]
      simp [h1, h2]
    · have hA : A = φ x.1 := by simp [A, h1, h2]
      have hC : ‖C‖ ≤ 1 := by
        simp only [C]
        split_ifs <;> simp
      rw [hA, Circle.norm_coe]
      simp only [h1, h2, and_self, ite_true, not_false_eq_true, ne_eq, ite_false,
        not_true_eq_false, and_false, zero_add, add_zero]
      linarith
    · have hA : ‖A‖ ≤ 1 := by
        simp only [A, h1, ite_false, zero_sub, norm_neg]
        split_ifs <;> simp
      have hC : C = 0 := by simp [C, h1]
      rw [hC, norm_zero]
      simp only [h1, h2, false_and, ite_false, ne_eq, not_false_eq_true, and_self, ite_true,
        zero_add, add_zero]
      linarith
    · have hA : A = 0 := by simp [A, h1, h2]
      have hC : C = 0 := by simp [C, h1]
      rw [hA, hC, norm_zero, add_zero,
        ite_eq_right (fun h : β x.1 = a.1 ∧ _ ↦ h1 h.1),
        ite_eq_right (fun h : β x.1 = a.1 ∧ _ ↦ h1 h.1),
        ite_eq_right (fun h : _ ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 ↦ h2 h.2)]
      norm_num
  calc ∑ β', ‖N * (A * bondHopping γ w ρ (chamberNeighbor p x (Fin.last (n + 1))).2
          (Fin.last (n + 1)) a.2 β' - C * bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β')‖
      ≤ ∑ β', ‖N‖ * (‖A‖ * ‖bondHopping γ w ρ (chamberNeighbor p x (Fin.last (n + 1))).2
          (Fin.last (n + 1)) a.2 β'‖ + ‖C‖ * ‖bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β'‖) :=
        Finset.sum_le_sum fun β' _ ↦ by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
          rw [norm_mul, norm_mul]
    _ = ‖N‖ * (‖A‖ * ∑ β', ‖bondHopping γ w ρ (chamberNeighbor p x (Fin.last (n + 1))).2
          (Fin.last (n + 1)) a.2 β'‖ +
          ‖C‖ * ∑ β', ‖bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β'‖) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ‖N‖ * (‖A‖ * K + ‖C‖ * K) := by
        gcongr
        · exact hK _ _
        · exact hK _ _
    _ = ‖N‖ * K * (‖A‖ + ‖C‖) := by ring
    _ ≤ _ := by
        rw [hN]
        exact mul_le_mul_of_nonneg_left hAC (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hK0)

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
/-- **As many last bonds enter a block as leave it** (the bonds are undirected). -/
theorem card_enter_eq_card_exit (e : B) :
    #{x : X × SignedPerm (Fin (n + 1)) |
        β x.1 ≠ e ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = e} =
      #{x : X × SignedPerm (Fin (n + 1)) |
        β x.1 = e ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ e} := by
  refine Finset.card_bij (fun x _ ↦ chamberNeighbor p x (Fin.last (n + 1))) (fun x hx ↦ ?_)
    (fun x _ y _ h ↦ (chamberNeighbor_involutive p _).injective h) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, chamberNeighbor_chamberNeighbor]
      at hx ⊢
    exact ⟨hx.2, hx.1⟩
  · refine ⟨chamberNeighbor p y (Fin.last (n + 1)), ?_, chamberNeighbor_chamberNeighbor p y _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, chamberNeighbor_chamberNeighbor]
      at hy ⊢
    exact ⟨hy.2, hy.1⟩

omit [AddCommGroup X] [DecidableEq X] in
/-- **The rows of the block average have total mass at most one.** -/
theorem sum_norm_blockAverage_le (a : B × s) :
    ∑ c, ‖blockAverage (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ φ v.1) a c‖ ≤ 1 := by
  rw [Fintype.sum_prod_type]
  have h (x : X × SignedPerm (Fin (n + 1))) : ∑ β', ‖blockAverage (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) a (x, β')‖ =
      if β x.1 = a.1 then ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹
        else 0 := by
    rw [Finset.sum_eq_single a.2]
    · rw [blockAverage_apply]
      split_ifs with h1 h2 h2
      · rw [norm_mul, Circle.norm_coe, one_mul, norm_inv, Complex.norm_natCast]
      · exact absurd h1.1 h2
      · exact absurd ⟨h2, rfl⟩ h1
      · rw [norm_zero]
    · intro β' _ hβ'
      rw [blockAverage_apply, ite_eq_right fun h ↦ hβ' h.2, norm_zero]
    · simp
  rw [Finset.sum_congr rfl fun x _ ↦ h x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hN : #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} = 0
  · rw [hN]
    simp
  · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN)]

/-- **The first row bound** ([RN1, prop:rg-reconstruction-estimate], before the geometry): the
row sum of `T_Y^{(1)}` at a block `E ⊆ Y` is at most
`|1 + μ/b| + |b η|⁻¹ |E|⁻¹ K (∑_{both ends in E} |δ| + 3 #{last bonds leaving E})`. -/
theorem sum_norm_reconstructionIn_le (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {K : ℝ} (hK : ∀ r α, ∑ β', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α β'‖ ≤ K)
    (a : B × s) (hEY : ∀ c, β c = a.1 → c ∈ Y) :
    ∑ c, ‖reconstructionIn p γ w ρ u β φ Y η b μ a c‖ ≤ ‖1 + (μ : ℂ) / b‖ +
      ‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹‖ *
        (((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹ * K *
          (∑ x ∈ {x : X × SignedPerm (Fin (n + 1)) |
              β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1},
            ‖phaseDefect p u φ x‖ +
          3 * #{x : X × SignedPerm (Fin (n + 1)) |
            β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ a.1})) := by
  set Q := blockAverage (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1)
  set S : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
    ∑ i, bondDifference p γ w ρ u i -
      outDiag (s := s) p Y * bondDifference p γ w ρ u (Fin.last (n + 1))
  have hT : reconstructionIn p γ w ρ u β φ Y η b μ =
      ((b : ℂ)⁻¹ * (η : ℂ)⁻¹) • (Q * S) + (1 + (μ : ℂ) / b) • Q := by
    rw [reconstructionIn, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
  have hsite (x : X × SignedPerm (Fin (n + 1))) := sum_norm_blockAverage_mul_stencilIn_apply_le
    p γ w ρ u β φ Y hw hK a hEY x
  set N := ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
    (hK 1 a.2)
  have hQS : ∑ c, ‖(Q * S) a c‖ ≤ N * K *
      (∑ x ∈ {x : X × SignedPerm (Fin (n + 1)) |
          β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1},
        ‖phaseDefect p u φ x‖ +
      3 * #{x : X × SignedPerm (Fin (n + 1)) |
        β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ a.1}) := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun x _ ↦ hsite x).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
      Finset.sum_const_zero, add_zero, add_zero, add_zero, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, card_enter_eq_card_exit p β a.1]
    ring
  calc ∑ c, ‖reconstructionIn p γ w ρ u β φ Y η b μ a c‖
      ≤ ∑ c, (‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹‖ * ‖(Q * S) a c‖ + ‖1 + (μ : ℂ) / b‖ * ‖Q a c‖) :=
        Finset.sum_le_sum fun c _ ↦ by
          rw [hT, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
            smul_eq_mul]
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp only [norm_mul]
    _ = ‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹‖ * ∑ c, ‖(Q * S) a c‖ +
          ‖1 + (μ : ℂ) / b‖ * ∑ c, ‖Q a c‖ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        rw [add_comm]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hQS (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_left (sum_norm_blockAverage_le β φ a) (norm_nonneg _)).trans
          (by rw [mul_one])

/-- **The second row bound**: the row sum of `T_Y^{(2)}` at a block is at most
`|b⁻¹ η⁻¹ h| |E|⁻¹ K #{sites of E whose last bond leaves Y}`. -/
theorem sum_norm_reconstructionOut_le {K : ℝ}
    (hK : ∀ r α, ∑ β', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α β'‖ ≤ K) (a : B × s) :
    ∑ c, ‖reconstructionOut p γ w ρ β φ Y η b h a c‖ ≤ ‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹ * h‖ *
      (((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹ * K *
        #{x : X × SignedPerm (Fin (n + 1)) |
          β x.1 = a.1 ∧ (chamberNeighbor p x (Fin.last (n + 1))).1 ∉ Y}) := by
  set N := ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hK 1 a.2)
  have hentry (x : X × SignedPerm (Fin (n + 1))) (β' : s) :
      (blockAverage (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
        outDiag (s := s) p Y * hoppingMatrix id fun x : X × SignedPerm (Fin (n + 1)) ↦
          bondHopping γ w ρ x.2 (Fin.last (n + 1))) a (x, β') =
        if β x.1 = a.1 then (φ x.1 : ℂ) * ((N : ℝ) : ℂ) *
          (if (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ Y then 0 else 1) *
            bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β' else 0 := by
    rw [outDiag, blockAverage_mul_diagonal_mul_hoppingMatrix_apply _ _
      (fun v ↦ if (chamberNeighbor p v (Fin.last (n + 1))).1 ∈ Y then (0 : ℂ) else 1)
      (fun _ ↦ rfl : Involutive (id : X × SignedPerm (Fin (n + 1)) → _))]
    simp only [id, N]
    push_cast
    rfl
  have hsite (x : X × SignedPerm (Fin (n + 1))) :
      ∑ β', ‖reconstructionOut p γ w ρ β φ Y η b h a (x, β')‖ ≤
        ‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹ * h‖ * (N * K *
          (if β x.1 = a.1 ∧ (chamberNeighbor p x (Fin.last (n + 1))).1 ∉ Y then 1 else 0)) := by
    simp only [reconstructionOut, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_neg, hentry]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h1 : β x.1 = a.1 <;> by_cases h2 : (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ Y
    · simp [h1, h2]
    · simp only [h1, h2, ite_true, ite_false, norm_mul, Circle.norm_coe, one_mul, mul_one,
        not_false_eq_true, and_self, Complex.norm_real, Real.norm_eq_abs]
      rw [← Finset.mul_sum, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hK _ _) (by positivity)
    · simp [h1]
    · simp [h1]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun x _ ↦ hsite x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]

end Rows

end Block

end AffineSignedPerm

namespace AbelianGauge.Extraction

open ExteriorAlgebra

/-! ### The local substitution of the mean field -/

section Substitution

variable {G R C P A : Type*} [LinearOrder G]

/-- **The image of a unit generator** under the local substitution
([RN1, eq:rg-step-local-substitution]): `∑_c T₁(q, c) ψ_c + ∑_π T₂(q, π) χ_π`. -/
def rowVector [Fintype C] [Fintype P] (ψ : C → G) (χ : P → G) (T₁ : Matrix R C ℂ)
    (T₂ : Matrix R P ℂ) (q : R) : G → ℂ :=
  ∑ c, T₁ q c • Pi.single (ψ c) 1 + ∑ π, T₂ q π • Pi.single (χ π) 1

/-- **The generator images of the substitution**: the unit generators `Ψ q` go to their rows,
the other generators are fixed. -/
def substImg (Ψ : R → G) (row : R → G → ℂ) : G → G → ℂ :=
  Function.extend Ψ row fun g ↦ Pi.single g 1

theorem substImg_apply {Ψ : R → G} (hΨ : Injective Ψ) (row : R → G → ℂ) (q : R) :
    substImg Ψ row (Ψ q) = row q :=
  hΨ.extend_apply _ _ q

theorem substImg_apply_of_notMem {Ψ : R → G} (row : R → G → ℂ) {g : G}
    (hg : g ∉ Set.range Ψ) : substImg Ψ row g = Pi.single g 1 :=
  Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hg ⟨q, hq⟩

/-- **The substitution decreases the norm** ([RN1, eq:rg-step-substitution-bound]): if each row
has weighted size `∑ⱼ |row(q)ⱼ| w j ≤ w' (Ψ q)` and `w ≤ w'` off the unit generators, then
`‖sub x‖_w ≤ ‖x‖_{w'}`. -/
theorem weightedCoeffNorm_chainHom_substImg_le [Fintype G] {Ψ : R → G} (hΨ : Injective Ψ)
    {row : R → G → ℂ} {w w' : G → ℝ} (hw : 0 ≤ w)
    (hrow : ∀ q, ∑ j, ‖row q j‖ * w j ≤ w' (Ψ q)) (hoff : ∀ g, g ∉ Set.range Ψ → w g ≤ w' g)
    (x : ExteriorAlgebra ℂ (G → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ G) w (chainHom (substImg Ψ row) x) ≤
      weightedCoeffNorm (Pi.basisFun ℂ G) w' x := by
  refine weightedCoeffNorm_map_le_of_sum_le hw (fun i ↦ ?_) x
  rw [Module.Basis.constr_basis]
  simp only [Pi.basisFun_repr]
  by_cases hi : i ∈ Set.range Ψ
  · obtain ⟨q, rfl⟩ := hi
    rw [substImg_apply hΨ]
    exact hrow q
  · rw [substImg_apply_of_notMem row hi]
    refine le_of_eq_of_le ?_ (hoff i hi)
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp

/-- **The weighted size of a row** is at most the weighted row sums of its two pieces. -/
theorem sum_norm_rowVector_mul_le [Fintype G] [Fintype C] [Fintype P] (ψ : C → G) (χ : P → G)
    (T₁ : Matrix R C ℂ) (T₂ : Matrix R P ℂ) (q : R) {w : G → ℝ} (hw : 0 ≤ w) :
    ∑ j, ‖rowVector ψ χ T₁ T₂ q j‖ * w j ≤
      ∑ c, ‖T₁ q c‖ * w (ψ c) + ∑ π, ‖T₂ q π‖ * w (χ π) := by
  have hsingle (g : G) (t : ℂ) : ∑ j, ‖(t • (Pi.single g 1 : G → ℂ)) j‖ * w j = ‖t‖ * w g := by
    rw [Finset.sum_eq_single g (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hcommC (f : C → G → ℝ) : ∑ j, (∑ i, f i j) * w j = ∑ i, ∑ j, f i j * w j := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  have hcommP (f : P → G → ℝ) : ∑ j, (∑ i, f i j) * w j = ∑ i, ∑ j, f i j * w j := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  calc ∑ j, ‖rowVector ψ χ T₁ T₂ q j‖ * w j
      ≤ ∑ j, ((∑ c, ‖(T₁ q c • (Pi.single (ψ c) 1 : G → ℂ)) j‖) +
          ∑ π, ‖(T₂ q π • (Pi.single (χ π) 1 : G → ℂ)) j‖) * w j := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hw j)
        simp only [rowVector, Pi.add_apply, Finset.sum_apply]
        exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    _ = ∑ c, ∑ j, ‖(T₁ q c • (Pi.single (ψ c) 1 : G → ℂ)) j‖ * w j +
          ∑ π, ∑ j, ‖(T₂ q π • (Pi.single (χ π) 1 : G → ℂ)) j‖ * w j := by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [hcommC (fun c j ↦ ‖(T₁ q c • (Pi.single (ψ c) 1 : G → ℂ)) j‖),
          hcommP (fun π j ↦ ‖(T₂ q π • (Pi.single (χ π) 1 : G → ℂ)) j‖)]
    _ = ∑ c, ‖T₁ q c‖ * w (ψ c) + ∑ π, ‖T₂ q π‖ * w (χ π) := by
        simp only [hsingle]

variable [Ring A] [Algebra ℂ A]

/-- **The substitution represents the evaluation** when every unit row evaluates to its unit
generator. -/
theorem comp_chainHom_substImg [Fintype G] {Ψ : R → G} (hΨ : Injective Ψ) {row : R → G → ℂ}
    (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A) (h : ∀ q, ev (ι ℂ (row q)) = ev (gen (Ψ q))) :
    ev.comp (chainHom (substImg Ψ row)) = ev := by
  refine comp_chainHom ev fun g ↦ ?_
  by_cases hg : g ∈ Set.range Ψ
  · obtain ⟨q, rfl⟩ := hg
    rw [substImg_apply hΨ]
    exact h q
  · rw [substImg_apply_of_notMem row hg]

/-- **The evaluated row** ([RN1, thm:reconstruction (iv)]): if the ordinary legs evaluate to
`ψ = H Φ`, the Hölder legs to `Hol ψ`, and `(T₁ + T₂ Hol) H = 1`, the row of `q` evaluates to the
unit generator `Φ_q`. -/
theorem map_ι_rowVector [Finite G] [Fintype R] [DecidableEq R] [Fintype C] [Fintype P]
    (ψ : C → G) (χ : P → G)
    {T₁ : Matrix R C ℂ} {T₂ : Matrix R P ℂ} {Hol : Matrix P C ℂ} {H : Matrix C R ℂ}
    (hTH : (T₁ + T₂ * Hol) * H = 1) (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A) (Ψ : R → G)
    (hψ : ∀ c, ev (gen (ψ c)) = ∑ r, H c r • ev (gen (Ψ r)))
    (hχ : ∀ π, ev (gen (χ π)) = ∑ c, Hol π c • ev (gen (ψ c))) (q : R) :
    ev (ι ℂ (rowVector ψ χ T₁ T₂ q)) = ev (gen (Ψ q)) := by
  simp only [rowVector, map_add, map_sum, map_smul, hχ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset P))]
  simp only [← Finset.sum_smul, ← Finset.sum_add_distrib, ← add_smul]
  have h1 (c : C) : (T₁ q c + ∑ π, T₂ q π * Hol π c) = (T₁ + T₂ * Hol) q c := by
    rw [Matrix.add_apply, Matrix.mul_apply]
  simp only [h1, hψ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h2 (r : R) : ∑ c, (T₁ + T₂ * Hol) q c * H c r = ((T₁ + T₂ * Hol) * H) q r := by
    rw [Matrix.mul_apply]
  simp only [h2, hTH, Matrix.one_apply]
  rw [Finset.sum_eq_single q (fun r _ hr ↦ by rw [ite_eq_right (Ne.symm hr), zero_smul])
    (by simp), ite_eq_left rfl, one_smul]

end Substitution

end AbelianGauge.Extraction
