/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlockBloch
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlochDeterminant
public import GibbsMeasure.Model.ChamberDirac.Bloch
public import GibbsMeasure.Model.ChamberDirac.BlockMean

/-!
# Bloch fibres of block-periodic chamber operators

Block means become identical cell means on the coarse block chart. The chamber operator of a
constant link field commutes with translations, hence with coarse translations. These facts
place the block-penalized operator on the native matrix Bloch decomposition.
-/

@[expose] public section

noncomputable section

open Function Matrix Finset
open scoped Kronecker

namespace AffineSignedPerm

section Means

variable {V V' B s : Type*} [Fintype V] [Fintype V'] [DecidableEq B] [DecidableEq s]

/-- Block means commute with a bijective reindexing of the sites. -/
theorem submatrix_blockMeanUnits (e : V' ≃ V) (β : V → B) (ψ : V → ℂˣ) :
    (blockMeanUnits (s := s) β ψ).submatrix (e.prodCongr (Equiv.refl s))
      (e.prodCongr (Equiv.refl s)) = blockMeanUnits (β ∘ e) (ψ ∘ e) := by
  ext ⟨v, i⟩ ⟨w, j⟩
  have hc : #{x : V | β x = β (e v)} = #{x : V' | β (e x) = β (e v)} := by
    simp only [card_filter]
    exact Fintype.sum_equiv e.symm _ _ fun x ↦ by simp
  simp only [submatrix_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    blockMeanUnits_apply, Function.comp_apply, hc]

/-- A block mean on a product partition is the identity tensored with the cell mean. -/
theorem blockMeanUnits_fst [Fintype B] (ψ : V → ℂˣ) :
    (blockMeanUnits (s := s) (Prod.fst : B × V → B) (ψ ∘ Prod.snd)).submatrix
      (Equiv.prodAssoc B V s).symm (Equiv.prodAssoc B V s).symm =
      (1 : Matrix B B ℂ) ⊗ₖ blockMeanUnits (fun _ : V ↦ ()) ψ := by
  ext ⟨a, v, i⟩ ⟨b, w, j⟩
  have hc : #{x : B × V | x.1 = a} = Fintype.card V := by
    rw [card_filter, Fintype.sum_prod_type, sum_comm]
    simp
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply, blockMeanUnits_apply, Function.comp_apply,
    hc, kronecker_apply, Matrix.one_apply, filter_true, card_univ, true_and]
  by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij]

end Means

section Chamber

variable {n M : ℕ} [NeZero M] {s : Type*} [Fintype s] [DecidableEq s]
  (pM : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M))
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)

omit [Fintype s] [NeZero M] in
/-- The chamber matrix with constant links is translation invariant on photon sites. -/
theorem isTorusInvariant_chamberDirac_constantLink (φ : Fin (n + 1) → ℝ) :
    ((chamberDirac pM γ w ρ mass (constantLink φ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).IsTorusInvariant := by
  intro x y z ⟨g, i⟩ ⟨h, j⟩
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply, chamberDirac_apply,
    chamberNeighbor_eq, bondPhase_constantLink, Prod.mk.injEq, add_left_inj]
  simp only [add_right_comm x z, add_left_inj]

/-- Multiplication by a torus character shifts the constant connection on a quotient field. -/
theorem chamberDirac_mulVec_torusChar_comp
    (hp : ∀ ν, pM (Pi.single ν 1) = Pi.single ν 1)
    {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (q : (Fin (n + 1) → ZMod M) →+ X) (φ : Fin (n + 1) → ℝ)
    (P : Fin (n + 1) → ZMod M) (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    chamberDirac pM γ w ρ mass (constantLink φ) *ᵥ
      (fun a ↦ ZMod.torusChar M P a.1.1 * f ((q a.1.1, a.1.2), a.2)) =
      fun a ↦ ZMod.torusChar M P a.1.1 *
        (chamberDirac (q.comp pM) γ w ρ mass (constantLink (blochMomentum φ P)) *ᵥ f)
          ((q a.1.1, a.1.2), a.2) := by
  funext ⟨⟨x, g⟩, α⟩
  simp only [chamberDirac, sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_sub, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro i _
    rw [hoppingMatrix_mulVec_apply, hoppingMatrix_mulVec_apply]
    simp only [chamberNeighbor_eq, AddMonoidHom.comp_apply, map_add,
      bondPhase_constantLink, coe_bondPhase_blochMomentum hp,
      ZMod.torusChar_add_right, mulVec, dotProduct, mul_sum]
    apply sum_congr rfl
    intro β _
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

end Chamber

section Blocks

variable {n ℓ J : ℕ} [NeZero ℓ] [NeZero J] {s : Type*} [DecidableEq s]

/-- The coarse block chart of a chamber field, preserving the chamber and spin labels. -/
def chamberBlockEquiv :
    (((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s) ≃
      (Fin (n + 1) → ZMod J) × (((Fin (n + 1) → ZMod ℓ) × SignedPerm (Fin (n + 1))) × s) :=
  ((ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))).prodCongr
    (Equiv.refl s)).trans (Equiv.prodAssoc _ _ _)

omit [DecidableEq s] in
@[simp]
theorem chamberBlockEquiv_symm_apply (z : Fin (n + 1) → ZMod J)
    (r : Fin (n + 1) → ZMod ℓ) (g : SignedPerm (Fin (n + 1))) (i : s) :
    (chamberBlockEquiv (ℓ := ℓ) (J := J)).symm (z, ((r, g), i)) =
      (((ZMod.piBlockEquiv ℓ J _).symm (z, r), g), i) := rfl

/-- The block mean on the fine torus becomes the same cell mean at each coarse site. -/
theorem submatrix_blockMeanUnits_chamberBlockEquiv
    (ψ : (Fin (n + 1) → ZMod ℓ) × SignedPerm (Fin (n + 1)) → ℂˣ) :
    let e := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
    (blockMeanUnits (s := s) (fun v ↦ (e v).1) (fun v ↦ ψ (e v).2)).submatrix
      chamberBlockEquiv.symm chamberBlockEquiv.symm =
      (1 : Matrix (Fin (n + 1) → ZMod J) (Fin (n + 1) → ZMod J) ℂ) ⊗ₖ
        blockMeanUnits (fun _ ↦ ()) ψ := by
  dsimp only
  let e := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
  have h := submatrix_blockMeanUnits (s := s) e.symm (fun v ↦ (e v).1)
    (fun v ↦ ψ (e v).2)
  simp only [Function.comp_def, Equiv.apply_symm_apply] at h
  change Matrix.submatrix
    (Matrix.submatrix (blockMeanUnits (fun v ↦ (e v).1) (fun v ↦ ψ (e v).2))
      (e.symm.prodCongr (Equiv.refl s)) (e.symm.prodCongr (Equiv.refl s)))
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm = _
  rw [h]
  simpa only [Function.comp_def] using blockMeanUnits_fst
    (B := Fin (n + 1) → ZMod J) (s := s) ψ

/-- Constant-link chamber operators are periodic under coarse block translations. -/
theorem isTorusInvariant_chamberDirac_blockChart
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)
    (φ : Fin (n + 1) → ℝ) :
    ((chamberDirac p γ w ρ mass (constantLink φ)).submatrix
      (chamberBlockEquiv (ℓ := ℓ) (J := J)).symm chamberBlockEquiv.symm).IsTorusInvariant := by
  intro z z' t ⟨⟨r, g⟩, i⟩ ⟨⟨r', g'⟩, j⟩
  simp only [submatrix_apply, chamberBlockEquiv_symm_apply, ZMod.piBlockEquiv_symm_add]
  exact isTorusInvariant_chamberDirac_constantLink p γ w ρ mass φ _ _ _ (g, i) (g', j)

end Blocks

end AffineSignedPerm
