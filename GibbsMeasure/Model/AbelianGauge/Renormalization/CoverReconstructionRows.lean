/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionRows

/-!
# The reconstruction rows of two lattices compared entry by entry

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13206–13210 ("The reconstruction formulas
... involve only `Δ_y`, its type-`3` bonds, and the outward boundary pair. Their membership
indicators agree by common-lift separation"): an entry `T_Y^{(i)}(e, (x, β'))` of the
reconstruction rows reads only the block relation of `x` and of its type-`3` neighbour `x^{(3)}`
to the block `e`, the memberships of `x`, `x^{(3)}` in `Y`, the phases at `x`, `x^{(3)}`, the link
of the type-`3` bond and the size of the block. Two row data on two (possibly different) chamber
lattices whose local data at a column agree have equal entries there.

* `blockAverageUnits_apply_eq_of_local`: the block average.
* `reconstructionInC_apply_eq_of_local`: the first row `T_Y^{(1)}` (no balance of the weights is
  needed: every difference of type `i` is compared on its own).
* `reconstructionOutC_apply_eq_of_local`: the second row `T_Y^{(2)}`.
* `barRow_apply`, `barRow_apply_eq_of_apply_eq`: the barred rows `C' T C` act on the spins only.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell
open scoped Kronecker

namespace AffineSignedPerm

section TwoData

variable {n : ℕ} {X₁ X₂ : Type*} [AddCommGroup X₁] [DecidableEq X₁] [Fintype X₁]
  [AddCommGroup X₂] [DecidableEq X₂] [Fintype X₂] {s : Type*} [DecidableEq s] [Fintype s]
  (p₁ : (Fin (n + 1) → ℤ) →+ X₁) (p₂ : (Fin (n + 1) → ℤ) →+ X₂)
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂] (β₁ : X₁ → B₁) (β₂ : X₂ → B₂)

omit [AddCommGroup X₁] [AddCommGroup X₂] [DecidableEq X₁] [DecidableEq X₂] [Fintype s] in
/-- **The block average at two lattices**: the entries at the columns `x₁`, `x₂` agree when the
blocks have the same size, `x₁` lies in `e₁` iff `x₂` lies in `e₂`, and the phases agree there. -/
theorem blockAverageUnits_apply_eq_of_local {ψ₁ : X₁ → ℂˣ} {ψ₂ : X₂ → ℂˣ} {e₁ : B₁} {e₂ : B₂}
    {x₁ : X₁ × SignedPerm (Fin (n + 1))} {x₂ : X₂ × SignedPerm (Fin (n + 1))}
    (hcard : #{v : X₁ × SignedPerm (Fin (n + 1)) | β₁ v.1 = e₁} =
      #{v : X₂ × SignedPerm (Fin (n + 1)) | β₂ v.1 = e₂})
    (hb : β₁ x₁.1 = e₁ ↔ β₂ x₂.1 = e₂) (hψ : β₁ x₁.1 = e₁ → (ψ₁ x₁.1 : ℂ) = ψ₂ x₂.1)
    (α β' : s) :
    blockAverageUnits (s := s) (fun v : X₁ × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ ψ₁ v.1) (e₁, α) (x₁, β') =
      blockAverageUnits (s := s) (fun v : X₂ × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
        (fun v ↦ ψ₂ v.1) (e₂, α) (x₂, β') := by
  simp only [blockAverageUnits_apply]
  by_cases h : β₁ x₁.1 = e₁
  · simp [h, hb.1 h, hψ h, hcard]
  · simp [h, mt hb.2 h]

variable (z₁ : CubicalCell X₁ (Fin (n + 1)) 1 → ℂ) (z₂ : CubicalCell X₂ (Fin (n + 1)) 1 → ℂ)
  (ψ₁ : X₁ → ℂˣ) (ψ₂ : X₂ → ℂˣ) (Y₁ : Set X₁) (Y₂ : Set X₂) [DecidablePred (· ∈ Y₁)]
  [DecidablePred (· ∈ Y₂)] (η b μ h : ℝ)

/-- **The first reconstruction row at two lattices** (QED3.tex 31a47c5 l.13206–13210): the entries
`T_Y^{(1)}(e_i, (x_i, β'))` agree when the blocks have the same size, the columns have the same
chamber label, `x_i` and `x_i^{(3)}` lie in `e_i` together, the phases agree at those of them in
the block (the phase of `x^{(3)}` times the link of its type-`3` bond), and the memberships in
`Y_i` of `x_i^{(3)}` (when `x_i` is in the block) and of `x_i` (when `x_i^{(3)}` is) agree. -/
theorem reconstructionInC_apply_eq_of_local {e₁ : B₁} {e₂ : B₂}
    {x₁ : X₁ × SignedPerm (Fin (n + 1))} {x₂ : X₂ × SignedPerm (Fin (n + 1))}
    (hcard : #{v : X₁ × SignedPerm (Fin (n + 1)) | β₁ v.1 = e₁} =
      #{v : X₂ × SignedPerm (Fin (n + 1)) | β₂ v.1 = e₂}) (hx : x₁.2 = x₂.2)
    (hb : β₁ x₁.1 = e₁ ↔ β₂ x₂.1 = e₂) (hψ : β₁ x₁.1 = e₁ → (ψ₁ x₁.1 : ℂ) = ψ₂ x₂.1)
    (hb₃ : β₁ (chamberNeighbor p₁ x₁ (Fin.last (n + 1))).1 = e₁ ↔
      β₂ (chamberNeighbor p₂ x₂ (Fin.last (n + 1))).1 = e₂)
    (hψ₃ : β₁ (chamberNeighbor p₁ x₁ (Fin.last (n + 1))).1 = e₁ →
      (ψ₁ (chamberNeighbor p₁ x₁ (Fin.last (n + 1))).1 : ℂ) *
          bondPhaseC p₁ z₁ (chamberNeighbor p₁ x₁ (Fin.last (n + 1))) (Fin.last (n + 1)) =
        (ψ₂ (chamberNeighbor p₂ x₂ (Fin.last (n + 1))).1 : ℂ) *
          bondPhaseC p₂ z₂ (chamberNeighbor p₂ x₂ (Fin.last (n + 1))) (Fin.last (n + 1)))
    (hY : β₁ (chamberNeighbor p₁ x₁ (Fin.last (n + 1))).1 = e₁ → (x₁.1 ∈ Y₁ ↔ x₂.1 ∈ Y₂))
    (hY₃ : β₁ x₁.1 = e₁ → ((chamberNeighbor p₁ x₁ (Fin.last (n + 1))).1 ∈ Y₁ ↔
      (chamberNeighbor p₂ x₂ (Fin.last (n + 1))).1 ∈ Y₂)) (α β' : s) :
    reconstructionInC p₁ γ w ρ β₁ Y₁ η b μ z₁ ψ₁ (e₁, α) (x₁, β') =
      reconstructionInC p₂ γ w ρ β₂ Y₂ η b μ z₂ ψ₂ (e₂, α) (x₂, β') := by
  have hsnd : (chamberNeighbor p₁ x₁ (Fin.last (n + 1))).2 =
      (chamberNeighbor p₂ x₂ (Fin.last (n + 1))).2 := by
    rw [chamberNeighbor_snd, chamberNeighbor_snd, hx]
  have h0 : (if β₁ x₁.1 = e₁ then (ψ₁ x₁.1 : ℂ) else 0) =
      if β₂ x₂.1 = e₂ then (ψ₂ x₂.1 : ℂ) else 0 := by
    by_cases h1 : β₁ x₁.1 = e₁
    · rw [ite_eq_left h1, ite_eq_left (hb.1 h1), hψ h1]
    · rw [ite_eq_right h1, ite_eq_right (mt hb.2 h1)]
  have key : ∀ i : Fin (n + 2),
      (blockAverageUnits (s := s) (fun v : X₁ × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₁ v.1) * bondDifferenceC p₁ γ w ρ z₁ i) (e₁, α) (x₁, β') =
        (blockAverageUnits (s := s) (fun v : X₂ × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₂ v.1) * bondDifferenceC p₂ γ w ρ z₂ i) (e₂, α) (x₂, β') := by
    intro i
    rw [blockAverageUnits_mul_bondDifferenceC_apply, blockAverageUnits_mul_bondDifferenceC_apply,
      hcard]
    have e1 : (if β₁ x₁.1 = e₁ then (ψ₁ x₁.1 : ℂ) * bondHopping γ w ρ x₁.2 i α β' else 0) =
        if β₂ x₂.1 = e₂ then (ψ₂ x₂.1 : ℂ) * bondHopping γ w ρ x₂.2 i α β' else 0 := by
      rw [hx, ← ite_zero_mul, ← ite_zero_mul, h0]
    rw [e1]
    congr 2
    by_cases hi : i = (Fin.last (n + 1))
    · subst hi
      rw [hsnd]
      by_cases h3 : β₁ (chamberNeighbor p₁ x₁ (Fin.last (n + 1))).1 = e₁
      · rw [ite_eq_left h3, ite_eq_left (hb₃.1 h3), hψ₃ h3]
      · rw [ite_eq_right h3, ite_eq_right (mt hb₃.2 h3)]
    · have hi' : i ≠ Fin.last (n + 1) := hi
      have hp₁ : bondPhaseC p₁ z₁ (chamberNeighbor p₁ x₁ i) i = 1 := by simp [bondPhaseC, hi']
      have hp₂ : bondPhaseC p₂ z₂ (chamberNeighbor p₂ x₂ i) i = 1 := by simp [bondPhaseC, hi']
      simp only [hp₁, hp₂, chamberNeighbor_fst_of_ne p₁ x₁ hi, chamberNeighbor_fst_of_ne p₂ x₂ hi,
        mul_one, chamberNeighbor_snd, hx]
      rw [← ite_zero_mul, ← ite_zero_mul, h0]
  have keyO :
      (blockAverageUnits (s := s) (fun v : X₁ × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₁ v.1) *
            (outDiag (s := s) p₁ Y₁ * bondDifferenceC p₁ γ w ρ z₁ (Fin.last (n + 1))))
          (e₁, α) (x₁, β') =
        (blockAverageUnits (s := s) (fun v : X₂ × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₂ v.1) *
            (outDiag (s := s) p₂ Y₂ * bondDifferenceC p₂ γ w ρ z₂ (Fin.last (n + 1))))
          (e₂, α) (x₂, β') := by
    rw [bondDifferenceC, bondDifferenceC, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.sub_apply, Matrix.sub_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, outDiag, outDiag,
      blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply _ _
        (fun v ↦ if (chamberNeighbor p₁ v (Fin.last (n + 1))).1 ∈ Y₁ then (0 : ℂ) else 1)
        (fun _ ↦ rfl : Involutive (id : X₁ × SignedPerm (Fin (n + 1)) → _)),
      blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply _ _
        (fun v ↦ if (chamberNeighbor p₂ v (Fin.last (n + 1))).1 ∈ Y₂ then (0 : ℂ) else 1)
        (fun _ ↦ rfl : Involutive (id : X₂ × SignedPerm (Fin (n + 1)) → _)),
      blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply _ _
        (fun v ↦ if (chamberNeighbor p₁ v (Fin.last (n + 1))).1 ∈ Y₁ then (0 : ℂ) else 1)
        (chamberNeighbor_involutive p₁ (Fin.last (n + 1))),
      blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply _ _
        (fun v ↦ if (chamberNeighbor p₂ v (Fin.last (n + 1))).1 ∈ Y₂ then (0 : ℂ) else 1)
        (chamberNeighbor_involutive p₂ (Fin.last (n + 1)))]
    simp only [id, chamberNeighbor_chamberNeighbor, Matrix.smul_apply, smul_eq_mul]
    congr 1
    · by_cases h1 : β₁ x₁.1 = e₁
      · rw [ite_eq_left h1, ite_eq_left (hb.1 h1), hψ h1, hcard, hx]
        by_cases h3 : (chamberNeighbor p₁ x₁ (Fin.last (n + 1))).1 ∈ Y₁
        · rw [ite_eq_left h3, ite_eq_left ((hY₃ h1).1 h3)]
        · rw [ite_eq_right h3, ite_eq_right (mt (hY₃ h1).2 h3)]
      · rw [ite_eq_right h1, ite_eq_right (mt hb.2 h1)]
    · by_cases h3 : β₁ (chamberNeighbor p₁ x₁ (Fin.last (n + 1))).1 = e₁
      · rw [ite_eq_left h3, ite_eq_left (hb₃.1 h3), hcard, hsnd]
        have e3 := hψ₃ h3
        by_cases h4 : x₁.1 ∈ Y₁
        · rw [ite_eq_left h4, ite_eq_left ((hY h3).1 h4)]
          ring
        · rw [ite_eq_right h4, ite_eq_right (mt (hY h3).2 h4)]
          linear_combination (((#{v : X₂ × SignedPerm (Fin (n + 1)) | β₂ v.1 = e₂} : ℕ) :
            ℂ)⁻¹ * bondHopping γ w ρ (chamberNeighbor p₂ x₂ (Fin.last (n + 1))).2
              (Fin.last (n + 1)) α β') * e3
      · rw [ite_eq_right h3, ite_eq_right (mt hb₃.2 h3)]
  have hQ := blockAverageUnits_apply_eq_of_local β₁ β₂ (ψ₁ := ψ₁) (ψ₂ := ψ₂) hcard hb hψ α β'
  rw [reconstructionInC, reconstructionInC]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul]
  rw [keyO, hQ]
  simp only [key]

/-- **The second reconstruction row at two lattices**: the entries `T_Y^{(2)}(e_i, (x_i, β'))`
agree when the blocks have the same size, the columns have the same chamber label, `x_i` lies in
`e_i` together, the phases at `x_i` agree and the memberships of `x_i^{(3)}` in `Y_i` agree. -/
theorem reconstructionOutC_apply_eq_of_local {e₁ : B₁} {e₂ : B₂}
    {x₁ : X₁ × SignedPerm (Fin (n + 1))} {x₂ : X₂ × SignedPerm (Fin (n + 1))}
    (hcard : #{v : X₁ × SignedPerm (Fin (n + 1)) | β₁ v.1 = e₁} =
      #{v : X₂ × SignedPerm (Fin (n + 1)) | β₂ v.1 = e₂}) (hx : x₁.2 = x₂.2)
    (hb : β₁ x₁.1 = e₁ ↔ β₂ x₂.1 = e₂) (hψ : β₁ x₁.1 = e₁ → (ψ₁ x₁.1 : ℂ) = ψ₂ x₂.1)
    (hY₃ : β₁ x₁.1 = e₁ → ((chamberNeighbor p₁ x₁ (Fin.last (n + 1))).1 ∈ Y₁ ↔
      (chamberNeighbor p₂ x₂ (Fin.last (n + 1))).1 ∈ Y₂)) (α β' : s) :
    reconstructionOutC p₁ γ w ρ β₁ Y₁ η b h ψ₁ (e₁, α) (x₁, β') =
      reconstructionOutC p₂ γ w ρ β₂ Y₂ η b h ψ₂ (e₂, α) (x₂, β') := by
  rw [reconstructionOutC, reconstructionOutC, Matrix.smul_apply, Matrix.smul_apply, outDiag,
    outDiag, blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply _ _
      (fun v ↦ if (chamberNeighbor p₁ v (Fin.last (n + 1))).1 ∈ Y₁ then (0 : ℂ) else 1)
      (fun _ ↦ rfl : Involutive (id : X₁ × SignedPerm (Fin (n + 1)) → _)),
    blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply _ _
      (fun v ↦ if (chamberNeighbor p₂ v (Fin.last (n + 1))).1 ∈ Y₂ then (0 : ℂ) else 1)
      (fun _ ↦ rfl : Involutive (id : X₂ × SignedPerm (Fin (n + 1)) → _))]
  simp only [id]
  congr 1
  by_cases h1 : β₁ x₁.1 = e₁
  · rw [ite_eq_left h1, ite_eq_left (hb.1 h1), hψ h1, hcard, hx]
    by_cases h3 : (chamberNeighbor p₁ x₁ (Fin.last (n + 1))).1 ∈ Y₁
    · rw [ite_eq_left h3, ite_eq_left ((hY₃ h1).1 h3)]
    · rw [ite_eq_right h3, ite_eq_right (mt (hY₃ h1).2 h3)]
  · rw [ite_eq_right h1, ite_eq_right (mt hb.2 h1)]

end TwoData

section Barred

variable {n : ℕ} {X : Type*} {s : Type*} [DecidableEq s] [Fintype s] {B : Type*} [DecidableEq B]
  [Fintype B] [DecidableEq X] [Fintype X] (C C' : Matrix s s ℂ)

omit [DecidableEq s] in
/-- **The entries of a barred row**: `(C' M C)((e, σ), (x, β)) = ∑ C'_{σσ'} M((e, σ'), (x, β''))
C_{β''β}` (`1 ⊗ C'`, `1 ⊗ C` are diagonal in the blocks and the sites). -/
theorem barRow_apply (M : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) (e : B)
    (σ : s) (x : X × SignedPerm (Fin (n + 1))) (β : s) :
    barRow C C' M (e, σ) (x, β) = ∑ β'', ∑ σ', C' σ σ' * M (e, σ') (x, β'') * C β'' β := by
  rw [barRow, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun β'' _ ↦ ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.sum_eq_single e, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    · intro e' _ he
      refine Finset.sum_eq_zero fun σ' _ ↦ ?_
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm he), zero_mul, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ e) h
  · intro y _ hy
    refine Finset.sum_eq_zero fun β'' _ ↦ ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hy, zero_mul, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ x) h

omit [DecidableEq s] in
/-- **Barred rows of two lattices agree where the rows agree** at all spins. -/
theorem barRow_apply_eq_of_apply_eq {X₂ B₂ : Type*} [DecidableEq B₂] [Fintype B₂]
    [DecidableEq X₂] [Fintype X₂] {M₁ : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {M₂ : Matrix (B₂ × s) ((X₂ × SignedPerm (Fin (n + 1))) × s) ℂ} {e₁ : B} {e₂ : B₂}
    {x₁ : X × SignedPerm (Fin (n + 1))} {x₂ : X₂ × SignedPerm (Fin (n + 1))}
    (hM : ∀ σ β, M₁ (e₁, σ) (x₁, β) = M₂ (e₂, σ) (x₂, β)) (σ β : s) :
    barRow C C' M₁ (e₁, σ) (x₁, β) = barRow C C' M₂ (e₂, σ) (x₂, β) := by
  simp only [barRow_apply, hM]

end Barred

end AffineSignedPerm
