/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalCurlForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalReal

/-!
# The flat variational `H` is colour-diagonal: the Kronecker link of the tower `H`

T. Bałaban, CMP 102 (1985) 277, §C at `U₀ = 1` (C.md:7–11, F.md:101), (87) (D.md:89, journal
p. 291). The carrier's flat `H = G Q* (Q G Q*)⁻¹` on the `1`-forms of the torus is defined for every
colour type `κ` (`Multiscale.flatVariationalH κ`), and the `H` of the retained rows
(`towerFlatVariationalH`) acts on `A`-valued data through the one-colour kernel
`flatVariationalH Unit`. At `U = 1` every operator of the chain is the one-colour operator
tensored with `1_κ` (`MultiscaleColourFree`), so:

* `Multiscale.flatVariationalH_apply_eq_ite`: `H_κ((y, i), (c, j)) = δ_{ij} H_Unit((y, ·), (c, ·))`
  (`H_κ = H_Unit ⊗ₖ 1_κ`);
* `towerFlatVariationalH_apply_apply_eq_mulVec`: for `A = Mat_n(ℂ)` the entry `(a, a')` of
  `H w` on a link `l` is the row `(l, (a, a'))` of `flatVariationalH (n × n)` applied to the
  vectorised data `v(c, (i, i')) = m_c^d w(c)_{i i'}` on the bonds of the levels of the retained
  rows (`retainedLevelBond`), `0` elsewhere: `vec (H w) = flatVariationalH (n × n) ⬝ vec m^d w`;
* `curlForm_mulVec_towerFlatVariationalH` ((87) on the tower `H`): with `Δ₁ = ½ Cᴴ C` at the colours
  `n × n`, `Δ₁ ⬝ vec (H w) = Qᴴ ((Q G Qᴴ)⁻¹ − a) ⬝ vec m^d w` when the operator of the `1`-forms is
  positive definite (`curlForm_mul_flatVariationalH`). This is the form in which the `(-3)` bound
  P4a of `Δ₁ H X` is posed; the bound itself (the kernel of `(Q G Qᴴ)⁻¹`, CMP 99b (3.132)) is not
  proved here.
-/

@[expose] public section

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The flat variational `H` is colour-diagonal** (CMP 102b §C at `U₀ = 1`): the entry of
`flatVariationalH κ` at the colours `(i, j)` is `δ_{ij}` times the one-colour entry,
`H_κ = H_Unit ⊗ₖ 1_κ` (`exists_multiscaleOneFormOperator_one_kronecker`,
`exists_levelLineSumMatrix_one_submatrix_kronecker`, products and inverses of pairs). -/
theorem flatVariationalH_apply_eq_ite (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (y : (ι → ZMod n) × ι)
    (hy : y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ (univ : Finset _))
    (i : κ) (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (j : κ) :
    flatVariationalH κ o L k Ω ⟨(y, i), hy⟩ (c, j) =
      if i = j then flatVariationalH Unit o L k Ω ⟨(y, ()), hy⟩ (c, ()) else 0 := by
  obtain ⟨X, hX, hX'⟩ : ∃ X,
      (flatVariationalH κ o L k Ω).submatrix (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
            y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm (Equiv.refl _).symm =
        X ⊗ₖ 1 ∧
      (flatVariationalH Unit o L k Ω).submatrix (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
            y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm (Equiv.refl _).symm =
        X ⊗ₖ 1 := by
    have hQ := exists_levelLineSumMatrix_one_submatrix_kronecker (L := L) (k := k) (Ω := Ω)
      (κ := κ) (κ' := Unit) univ o
    have hG := exists_kronecker_one_submatrix_inv
      (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
        (κ' := Unit) univ o o 1)
    unfold flatVariationalH constrainedMinimizer
    exact exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hG
      (exists_kronecker_one_submatrix_conjTranspose hQ))
      (exists_kronecker_one_submatrix_inv (exists_kronecker_one_submatrix_mul
        (exists_kronecker_one_submatrix_mul hQ hG)
        (exists_kronecker_one_submatrix_conjTranspose hQ)))
  have h1 := apply_eq_of_submatrix_eq_kronecker_one hX ⟨y, hy⟩ i c j
  have h2 := apply_eq_of_submatrix_eq_kronecker_one hX' ⟨y, hy⟩ () c ()
  simp only [Equiv.refl_symm, Equiv.refl_apply, ite_true] at h1 h2
  exact h1.trans (by rw [← h2]; rfl)

end LatticeGauge.Multiscale

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Kronecker link of the tower `H`** (CMP 102b §C at `U₀ = 1`; the `H` of the retained rows
on matrix data): on a domain sequence, the entry `(a, a')` of `H w` on the link `l`
(`towerFlatVariationalH`, `A = Mat_n(ℂ)`) is the row `(l, (a, a'))` of the colour-`n × n` flat `H`
(`Multiscale.flatVariationalH (n × n)`) applied to the vectorised data
`v(c, (i, i')) = m_c^d w(j, b)_{i i'}` on the bond `c = retainedLevelBond j b` of the levels of each
retained row (`0` on the other bonds): `vec (H w) = flatVariationalH (n × n) ⬝ vec m^d w`. -/
theorem towerFlatVariationalH_apply_apply_eq_mulVec {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (o : List ι) (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a a' : n) :
    ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o w) l a a' =
      (Multiscale.flatVariationalH (n × n) o L K Ω *ᵥ fun r ↦
          ∑ j, ∑ b : retainedBonds L N K Ω j,
            if retainedLevelBond hΩ j b = r.1 then
              ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * w j b r.2.1 r.2.2 else 0)
        ⟨((l.site, l.dir), (a, a')), Or.inl (Finset.mem_univ _)⟩ := by
  rw [towerFlatVariationalH_apply hΩ o w l, mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Multiscale.flatVariationalH_apply_eq_ite (κ := n × n), ite_mul, zero_mul]
  simp only [Fintype.sum_ite_eq, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_ite_eq]
  ring

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **CMP 102b (87) at `U₀ = 1` on the tower `H`** (D.md:89, journal p. 291, through the Kronecker
link `towerFlatVariationalH_apply_apply_eq_mulVec`): on a domain sequence, if the operator `T` of
the `1`-forms at the colours `n × n` (`a = 1`, the axial cell sum along `o`) is positive definite,
the flat curl form `Δ₁ = ½ Cᴴ C` applied to `vec (H w)` is `Qᴴ ((Q T⁻¹ Qᴴ)⁻¹ − a)` applied to the
vectorised data `vec m^d w`, `Q` the line sums of the levels and `a` the diagonal of the level
weights (`Multiscale.curlForm_mul_flatVariationalH` at `κ = n × n`). -/
theorem curlForm_mulVec_towerFlatVariationalH [Nonempty ι] {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hT : (Multiscale.multiscaleOneFormOperator univ L K Ω
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))
      (Multiscale.layerCellSumMatrix o L K Ω 1) (Multiscale.levelLineSumMatrix univ o L K Ω 1)
      1).PosDef)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ) :
    (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
        ((Multiscale.covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n))))ᴴ *
          Multiscale.covariantCurlMatrix (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))))
        (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) →
          ((ι → ZMod (towerSize L N K)) × ι) × (n × n)) Subtype.val *ᵥ
      fun b : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) ↦
        ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o w)
          ⟨b.1.1.1, b.1.1.2⟩ b.1.2.1 b.1.2.2) =
      (((Multiscale.levelLineSumMatrix univ o L K Ω
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))).submatrix id
          (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) →
            ((ι → ZMod (towerSize L N K)) × ι) × (n × n)))ᴴ *
        (((Multiscale.levelLineSumMatrix univ o L K Ω
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))).submatrix id
            (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) →
              ((ι → ZMod (towerSize L N K)) × ι) × (n × n)) *
          (Multiscale.multiscaleOneFormOperator univ L K Ω
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))
            (Multiscale.layerCellSumMatrix o L K Ω 1)
            (Multiscale.levelLineSumMatrix univ o L K Ω 1) 1)⁻¹ *
          ((Multiscale.levelLineSumMatrix univ o L K Ω
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)))).submatrix id
            (Subtype.val : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) →
              ((ι → ZMod (towerSize L N K)) × ι) × (n × n)))ᴴ)⁻¹ -
          diagonal (fun b : Multiscale.LevelBond univ L K Ω × (n × n) ↦
            ((Multiscale.levelBondWeight (Fintype.card ι) L b.1.1.1.1 1 : ℝ) : ℂ)))) *ᵥ
        fun r ↦ ∑ j, ∑ b : retainedBonds L N K Ω j,
          if retainedLevelBond hΩ j b = r.1 then
            ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * w j b r.2.1 r.2.2 else 0 := by
  have h87 := Multiscale.curlForm_mul_flatVariationalH (κ := n × n) hΩ.isMultiscaleGeometry ho
    ho' hT
  have hv : (fun b : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (n × n) ↦
      ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o w)
        ⟨b.1.1.1, b.1.1.2⟩ b.1.2.1 b.1.2.2) =
      Multiscale.flatVariationalH (n × n) o L K Ω *ᵥ fun r ↦
        ∑ j, ∑ b : retainedBonds L N K Ω j,
          if retainedLevelBond hΩ j b = r.1 then
            ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * w j b r.2.1 r.2.2 else 0 := by
    funext b
    exact towerFlatVariationalH_apply_apply_eq_mulVec hΩ o w ⟨b.1.1.1, b.1.1.2⟩ b.1.2.1 b.1.2.2
  rw [hv, mulVec_mulVec, h87]

end LatticeGauge
