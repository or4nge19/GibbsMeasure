/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Cycle
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.HalfSlab
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceListProd

/-!
# Determinants of block-cyclic matrices as transfer traces

A matrix on `Fin (N + 1) ×ₗ κ` is **block-cyclic with diagonal crossings** if it is the sum of a
block-diagonal matrix (`blockMatrix A`, the blocks `A j` on `κ`) and of crossing matrices at the
cuts between consecutive blocks (`crossMatrix j c`): at the cut `j`, from the block `j` to the
block `j + 1` (`finRotate`), the entry `((j, a), (j + 1, a))` is `-c (a, 0)` and the entry
`((j + 1, a), (j, a))` is `c (a, 1)`. Its Gaussian quadratic form splits into the forms of the
blocks and the crossing pairs `c (a, ε) ι(α (a, ε)) ι(β (a, ε))` of the crossing modes
(`gaussianForm_blockMatrix_add_crossMatrix`), and the transfer-matrix form of the Berezin
integral (`berezin_exp_cycle`) gives the **trace formula of the determinant**
(`det_blockMatrix_add_crossMatrix`):

`det = tr ∏ⱼ (𝔑[Aⱼ] diag(c_{j,I}) P_j)`,

the half-slab matrices `𝔑[Aⱼ]` of the blocks (`halfSlabMatrix`) on the Fock spaces of the crossing
modes, the diagonal crossing weights `c_{j,I} = ∏_{m ∈ I} c j m`, and the closing parity
`P = diag((-1)^{|I|})` at the last cut.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-matrix-composition`, `eq:slab-trace`, §5.1 `eq:slab-slice-determinant`.
-/

@[expose] public section

open Module Matrix

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [LinearOrder κ]

/-! ### Linearity of the Gaussian form -/

theorem gaussianForm_add (D D' : Matrix κ κ R) :
    gaussianForm (D + D') = gaussianForm D + gaussianForm D' := by
  simp only [gaussianForm, Matrix.add_apply, add_smul, Finset.sum_add_distrib, neg_add]

theorem gaussianForm_smul (r : R) (D : Matrix κ κ R) :
    gaussianForm (r • D) = r • gaussianForm D := by
  simp only [gaussianForm, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, smul_neg]

theorem gaussianForm_zero : gaussianForm (0 : Matrix κ κ R) = 0 := by
  simp [gaussianForm]

theorem gaussianForm_sum {ι : Type*} (s : Finset ι) (D : ι → Matrix κ κ R) :
    gaussianForm (∑ i ∈ s, D i) = ∑ i ∈ s, gaussianForm (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussianForm_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, gaussianForm_add, ih]

theorem gaussianForm_single (a b : κ) :
    gaussianForm (Matrix.single a b (1 : R)) =
      -(ι R (Pi.single (toLex (a, 1)) 1 : κ ×ₗ Fin 2 → R) *
        ι R (Pi.single (toLex (b, 0)) 1 : κ ×ₗ Fin 2 → R)) := by
  classical
  simp only [gaussianForm, single_apply, ite_smul, one_smul, zero_smul]
  congr 1
  rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]
  simp

/-! ### Block-cyclic matrices -/

variable {N : ℕ}

/-- **The block-diagonal matrix** with the blocks `A j` on `κ`. -/
noncomputable def blockMatrix (A : Fin (N + 1) → Matrix κ κ R) :
    Matrix (Fin (N + 1) ×ₗ κ) (Fin (N + 1) ×ₗ κ) R :=
  ∑ j, ∑ a, ∑ b, A j a b • Matrix.single (toLex (j, a)) (toLex (j, b)) 1

/-- **The crossing matrix at the cut `j`**, from the block `j` to the block `j + 1`, with the
coefficients `c` of the crossing modes: `-c (a, 0)` at `((j, a), (j + 1, a))` and `c (a, 1)` at
`((j + 1, a), (j, a))`. -/
noncomputable def crossMatrix (j : Fin (N + 1)) (c : κ ×ₗ Fin 2 → R) :
    Matrix (Fin (N + 1) ×ₗ κ) (Fin (N + 1) ×ₗ κ) R :=
  ∑ a, ((-c (toLex (a, 0))) • Matrix.single (toLex (j, a)) (toLex (finRotate (N + 1) j, a)) 1 +
    c (toLex (a, 1)) • Matrix.single (toLex (finRotate (N + 1) j, a)) (toLex (j, a)) 1)

theorem map_blockEmb_gaussianForm (j : Fin (N + 1)) (A : Matrix κ κ R) :
    map (blockEmb j) (gaussianForm A) =
      -∑ a, ∑ b, A a b • (ι R (Pi.single (toLex (toLex (j, a), 1)) 1 :
        (Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R) * ι R (Pi.single (toLex (toLex (j, b), 0)) 1)) := by
  simp only [gaussianForm, map_neg, map_sum, map_smul, map_mul, map_apply_ι, blockEmb_single]
  rfl

theorem gaussianForm_blockMatrix (A : Fin (N + 1) → Matrix κ κ R) :
    gaussianForm (blockMatrix A) = ∑ j, map (blockEmb j) (gaussianForm (A j)) := by
  simp only [blockMatrix, gaussianForm_sum, gaussianForm_smul, gaussianForm_single,
    map_blockEmb_gaussianForm, smul_neg, Finset.sum_neg_distrib]

theorem gaussianForm_crossMatrix (j : Fin (N + 1)) (c : κ ×ₗ Fin 2 → R) :
    gaussianForm (crossMatrix j c) = ∑ m, c m • (ι R (blockEmb j (loMode m)) *
      ι R (blockEmb (finRotate (N + 1) j) (upMode m))) := by
  rw [crossMatrix, gaussianForm_sum, ← (toLex : κ × Fin 2 ≃ κ ×ₗ Fin 2).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [gaussianForm_add, gaussianForm_smul, gaussianForm_smul, gaussianForm_single,
    gaussianForm_single, Fin.sum_univ_two]
  have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
  simp only [loMode, upMode, ofLex_toLex, blockEmb_single, h0, h1]
  have h := ι_add_mul_swap (R := R)
    (Pi.single (toLex (toLex (j, a), (0 : Fin 2))) 1 : (Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)
    (Pi.single (toLex (toLex (finRotate (N + 1) j, a), (1 : Fin 2))) 1)
  rw [eq_neg_of_add_eq_zero_left h, neg_smul_neg]

theorem gaussianForm_blockMatrix_add_crossMatrix (A : Fin (N + 1) → Matrix κ κ R)
    (c : Fin (N + 1) → κ ×ₗ Fin 2 → R) :
    gaussianForm (blockMatrix A + ∑ j, crossMatrix j (c j)) =
      ∑ j, map (blockEmb j) (gaussianForm (A j)) + ∑ j, ∑ m, c j m •
        (ι R (blockEmb j (loMode m)) * ι R (blockEmb (finRotate (N + 1) j) (upMode m))) := by
  rw [gaussianForm_add, gaussianForm_blockMatrix, gaussianForm_sum]
  simp only [gaussianForm_crossMatrix]

variable [Algebra ℚ R]

/-- **The transfer-matrix form of a block-cyclic determinant** ([LP]
`eq:slab-slice-determinant` before pairing the half-slabs): the determinant of the block-cyclic
matrix with diagonal crossings is `∑_I (∏ⱼ c_{j, Iⱼ}) (-1)^{|I_last|} ∏ⱼ 𝔑[Aⱼ]_{I_{j-1}, Iⱼ}`, the
sum over the crossing modes `Iⱼ` at all cuts. -/
theorem det_blockMatrix_add_crossMatrix_eq_sum (A : Fin (N + 1) → Matrix κ κ R)
    (c : Fin (N + 1) → κ ×ₗ Fin 2 → R) :
    det (blockMatrix A + ∑ j, crossMatrix j (c j)) =
      ∑ I : Fin (N + 1) → Finset (κ ×ₗ Fin 2), (∏ j, ∏ m ∈ I j, c j m) *
        (-1) ^ (I (Fin.last N)).card *
          ∏ j, halfSlabMatrix (A j) (I ((finRotate (N + 1)).symm j)) (I j) := by
  rw [← berezin_exp_gaussianForm, gaussianForm_blockMatrix_add_crossMatrix,
    berezin_exp_cycle (fun j ↦ gaussianForm (A j)) (fun j ↦ gaussianForm_mem_exteriorPower _) c
      (fun _ ↦ loMode) (fun _ ↦ upMode)]
  rfl

/-- The closing parity `P = diag((-1)^{|I|})` of the Fock space of the crossing modes. -/
noncomputable def fockParity : Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R :=
  diagonal fun I ↦ (-1) ^ I.card

/-- The diagonal crossing weights `c_I = ∏_{m ∈ I} c m` on the Fock space of the crossing
modes. -/
noncomputable def fockWeight (c : κ ×ₗ Fin 2 → R) :
    Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R :=
  diagonal fun I ↦ ∏ m ∈ I, c m

/-- **The trace formula of a block-cyclic determinant** ([LP] `eq:slab-slice-determinant` before
pairing the half-slabs): `det = tr ∏ⱼ (𝔑[Aⱼ] c_j P_j)`, the half-slab matrices of the blocks, the
diagonal crossing weights, and the closing parity `P` at the last cut. -/
theorem det_blockMatrix_add_crossMatrix (A : Fin (N + 2) → Matrix κ κ R)
    (c : Fin (N + 2) → κ ×ₗ Fin 2 → R) :
    det (blockMatrix A + ∑ j, crossMatrix j (c j)) =
      trace (List.ofFn fun j ↦ halfSlabMatrix (A j) * fockWeight (c j) *
        (if j = Fin.last (N + 1) then fockParity else 1)).prod := by
  rw [det_blockMatrix_add_crossMatrix_eq_sum, trace_list_ofFn_prod,
    ← (Equiv.arrowCongr (finRotate (N + 2)).symm (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp_apply,
    id_eq, Equiv.apply_symm_apply]
  have hM (j : Fin (N + 2)) (I I' : Finset (κ ×ₗ Fin 2)) :
      (halfSlabMatrix (A j) * fockWeight (c j) * (if j = Fin.last (N + 1) then fockParity else 1) :
        Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R) I I' =
      halfSlabMatrix (A j) I I' * (∏ m ∈ I', c j m) *
        (if j = Fin.last (N + 1) then (-1) ^ I'.card else 1) := by
    split_ifs <;> simp [fockWeight, fockParity, mul_diagonal]
  simp only [hM, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' Finset.univ (Fin.last (N + 1))]
  simp only [Finset.mem_univ, ite_true]
  ring

end ExteriorAlgebra
