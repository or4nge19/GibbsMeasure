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

Grouping the cuts in pairs (`pairedMatrix`: an upper half-slab `(i, 0)` and a lower half-slab
`(i, 1)` for each slab `i`), the trace is `tr ∏ᵢ (𝔑[uᵢ] cuᵢ 𝔑[lᵢ] clᵢ)` (`det_pairedMatrix`). If
each upper half-slab carries the adjoint of the lower block of the preceding slab, the half-slab
matrices of the two halves are adjoint (`halfSlabMatrix_conjTranspose`); with nonnegative crossing
weights `ω, ω'`, phases `φ` and one reversed slab (the antiperiodic seam, which cancels the closing
parity because the half-slab matrices conserve parity, `commute_fockParity_halfSlabMatrix`), the
determinant is the transfer trace `tr ∏ᵢ (𝔑̂_{i-1}⋆ φᵢ 𝔑̂ᵢ)` of the weighted half-slab matrices
`𝔑̂ = ω^{1/2} 𝔑 ω'^{1/2}` (`det_pairedMatrix_conjTranspose`).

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
    gaussianForm (crossMatrix j c) = ∑ m, c m • (ι R (blockEmb j (loGenerator m)) *
      ι R (blockEmb (finRotate (N + 1) j) (upGenerator m))) := by
  rw [crossMatrix, gaussianForm_sum, ← (toLex : κ × Fin 2 ≃ κ ×ₗ Fin 2).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [gaussianForm_add, gaussianForm_smul, gaussianForm_smul, gaussianForm_single,
    gaussianForm_single, Fin.sum_univ_two]
  have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
  simp only [loGenerator, upGenerator, ofLex_toLex, blockEmb_single, h0, h1]
  have h := ι_add_mul_swap (R := R)
    (Pi.single (toLex (toLex (j, a), (0 : Fin 2))) 1 : (Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)
    (Pi.single (toLex (toLex (finRotate (N + 1) j, a), (1 : Fin 2))) 1)
  rw [eq_neg_of_add_eq_zero_left h, neg_smul_neg]

theorem gaussianForm_blockMatrix_add_crossMatrix (A : Fin (N + 1) → Matrix κ κ R)
    (c : Fin (N + 1) → κ ×ₗ Fin 2 → R) :
    gaussianForm (blockMatrix A + ∑ j, crossMatrix j (c j)) =
      ∑ j, map (blockEmb j) (gaussianForm (A j)) + ∑ j, ∑ m, c j m •
        (ι R (blockEmb j (loGenerator m)) *
          ι R (blockEmb (finRotate (N + 1) j) (upGenerator m))) := by
  rw [gaussianForm_add, gaussianForm_blockMatrix, gaussianForm_sum]
  simp only [gaussianForm_crossMatrix]

theorem blockMatrix_apply (A : Fin (N + 1) → Matrix κ κ R) (j j' : Fin (N + 1)) (a b : κ) :
    blockMatrix A (toLex (j, a)) (toLex (j', b)) = if j = j' then A j a b else 0 := by
  simp only [blockMatrix, Matrix.sum_apply, Matrix.smul_apply, single_apply, toLex_inj,
    Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine (Finset.sum_eq_single j (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦
    Finset.sum_eq_zero fun z _ ↦ ite_eq_right (by rintro ⟨⟨rfl, -⟩, -⟩; exact hx rfl))
      (by simp)).trans ?_
  refine (Finset.sum_eq_single a (fun y _ hy ↦ Finset.sum_eq_zero fun z _ ↦ ite_eq_right
    (by rintro ⟨⟨-, rfl⟩, -⟩; exact hy rfl)) (by simp)).trans ?_
  refine (Finset.sum_eq_single b (fun z _ hz ↦ ite_eq_right
    (by rintro ⟨-, -, rfl⟩; exact hz rfl)) (by simp)).trans ?_
  simp

theorem sum_crossMatrix_apply (c : Fin (N + 1) → κ ×ₗ Fin 2 → R) (j j' : Fin (N + 1))
    (a b : κ) :
    (∑ i, crossMatrix i (c i)) (toLex (j, a)) (toLex (j', b)) =
      (if j' = finRotate (N + 1) j ∧ a = b then -c j (toLex (a, 0)) else 0) +
        (if j = finRotate (N + 1) j' ∧ a = b then c j' (toLex (a, 1)) else 0) := by
  simp only [crossMatrix, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, single_apply,
    toLex_inj, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  congr 1
  · refine (Finset.sum_eq_single j (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ ite_eq_right
      (by rintro ⟨⟨rfl, -⟩, -⟩; exact hx rfl)) (by simp)).trans ?_
    refine (Finset.sum_eq_single a (fun y _ hy ↦ ite_eq_right
      (by rintro ⟨⟨-, rfl⟩, -⟩; exact hy rfl)) (by simp)).trans ?_
    by_cases h : j' = finRotate (N + 1) j ∧ a = b
    · rw [ite_eq_left ⟨⟨rfl, rfl⟩, h.1.symm, h.2⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h ⟨h'.2.1.symm, h'.2.2⟩), ite_eq_right h]
  · refine (Finset.sum_eq_single j' (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ ite_eq_right
      (by rintro ⟨-, rfl, -⟩; exact hx rfl)) (by simp)).trans ?_
    refine (Finset.sum_eq_single b (fun y _ hy ↦ ite_eq_right
      (by rintro ⟨-, -, rfl⟩; exact hy rfl)) (by simp)).trans ?_
    by_cases h : j = finRotate (N + 1) j' ∧ a = b
    · rw [ite_eq_left ⟨⟨h.1.symm, h.2.symm⟩, rfl, rfl⟩, ite_eq_left h, h.2]
    · rw [ite_eq_right (fun h' ↦ h ⟨h'.1.1.symm, h'.1.2.symm⟩), ite_eq_right h]

variable [Algebra ℚ R]

/-- **The transfer-matrix form of a block-cyclic Berezin integral with even insertions** ([LP]
`eq:slab-trace` before the trace): the Gaussian of the block-cyclic matrix with diagonal
crossings times even insertions `Yⱼ` in the blocks integrates to
`∑_I (∏ⱼ c_{j, Iⱼ}) (-1)^{|I_last|} ∏ⱼ 𝔑[e^{G(Aⱼ)} Yⱼ]_{I_{j-1}, Iⱼ}`, the sum over the crossing
modes `Iⱼ` at all cuts. -/
theorem berezin_exp_blockMatrix_add_crossMatrix_mul_eq_sum (A : Fin (N + 1) → Matrix κ κ R)
    (c : Fin (N + 1) → κ ×ₗ Fin 2 → R) (Y : Fin (N + 1) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hY : ∀ j, Y j ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R))) :
    berezin (Pi.basisFun R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (blockMatrix A + ∑ j, crossMatrix j (c j))) *
          (List.ofFn fun j ↦ map (blockEmb j) (Y j)).prod) =
      ∑ I : Fin (N + 1) → Finset (κ ×ₗ Fin 2), (∏ j, ∏ m ∈ I j, c j m) *
        (-1) ^ (I (Fin.last N)).card *
          ∏ j, slabFermionMatrix (IsNilpotent.exp (gaussianForm (A j)) * Y j)
            (I ((finRotate (N + 1)).symm j)) (I j) := by
  rw [gaussianForm_blockMatrix_add_crossMatrix,
    berezin_exp_add_mul_cycle (fun j ↦ gaussianForm (A j))
      (fun j ↦ gaussianForm_mem_exteriorPower _) Y hY c (fun _ ↦ loGenerator)
      (fun _ ↦ upGenerator)]
  rfl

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
  have h := berezin_exp_blockMatrix_add_crossMatrix_mul_eq_sum A c (fun _ ↦ 1)
    fun _ ↦ Subalgebra.one_mem _
  simp only [map_one, List.ofFn_const, List.prod_replicate, one_pow, mul_one] at h
  rw [← berezin_exp_gaussianForm]
  exact h

/-- The closing parity `P = diag((-1)^{|I|})` of the Fock space of the crossing modes. -/
noncomputable def fockParity : Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R :=
  diagonal fun I ↦ (-1) ^ I.card

/-- The diagonal crossing weights `c_I = ∏_{m ∈ I} c m` on the Fock space of the crossing
modes. -/
noncomputable def fockWeight (c : κ ×ₗ Fin 2 → R) :
    Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R :=
  diagonal fun I ↦ ∏ m ∈ I, c m

omit [Algebra ℚ R] in
theorem fockWeight_mul (c d : κ ×ₗ Fin 2 → R) :
    fockWeight c * fockWeight d = fockWeight (c * d) := by
  simp [fockWeight, diagonal_mul_diagonal, Finset.prod_mul_distrib]

omit [Fintype κ] [Algebra ℚ R] in
theorem fockWeight_one : fockWeight (fun _ ↦ (1 : R) : κ ×ₗ Fin 2 → R) = 1 := by
  simp [fockWeight]

omit [Fintype κ] [Algebra ℚ R] in
theorem fockWeight_neg_one : fockWeight (fun _ ↦ (-1 : R) : κ ×ₗ Fin 2 → R) = fockParity := by
  simp [fockWeight, fockParity]

omit [Algebra ℚ R] in
theorem fockParity_mul_self : (fockParity : Matrix (Finset (κ ×ₗ Fin 2)) _ R) * fockParity = 1 := by
  rw [← fockWeight_neg_one, fockWeight_mul, ← fockWeight_one]
  congr 1
  funext m
  simp

omit [Algebra ℚ R] in
theorem commute_fockParity_fockWeight (c : κ ×ₗ Fin 2 → R) :
    Commute (fockParity : Matrix (Finset (κ ×ₗ Fin 2)) _ R) (fockWeight c) := by
  rw [← fockWeight_neg_one]
  exact (fockWeight_mul _ _).trans ((congrArg fockWeight (mul_comm _ _)).trans
    (fockWeight_mul _ _).symm)

/-- **The parity of the crossing modes is conserved** by the slab fermion matrices of even
elements. -/
theorem commute_fockParity_slabFermionMatrix {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R))) :
    Commute (fockParity : Matrix (Finset (κ ×ₗ Fin 2)) _ R) (slabFermionMatrix x) := by
  ext I I'
  simp only [fockParity, diagonal_mul, mul_diagonal]
  by_cases h : Odd (I.card + I'.card)
  · rw [slabFermionMatrix_eq_zero_of_odd hx h, mul_zero, zero_mul]
  · rw [Nat.not_odd_iff_even, Nat.even_add] at h
    rcases Nat.even_or_odd I.card with h1 | h1
    · rw [h1.neg_one_pow, (h.1 h1).neg_one_pow, one_mul, mul_one]
    · rw [h1.neg_one_pow, (Nat.not_even_iff_odd.1 fun h2 ↦ (Nat.not_even_iff_odd.2 h1)
        (h.2 h2)).neg_one_pow, neg_one_mul, mul_neg_one]

/-- **The parity of the crossing modes is conserved** by the half-slab matrices. -/
theorem commute_fockParity_halfSlabMatrix (A : Matrix κ κ R) :
    Commute (fockParity : Matrix (Finset (κ ×ₗ Fin 2)) _ R) (halfSlabMatrix A) :=
  commute_fockParity_slabFermionMatrix (exp_gaussianForm_mem_even A)

/-- **The trace formula of a block-cyclic Berezin integral with even insertions** ([LP]
`eq:slab-trace`): `∫ e^{G(M)} Y₀ ⋯ Y_{N+1} = tr ∏ⱼ (𝔑[e^{G(Aⱼ)} Yⱼ] c_j P_j)`, the slab fermion
matrices of the blocks with their insertions, the diagonal crossing weights, and the closing
parity `P` at the last cut. -/
theorem berezin_exp_blockMatrix_add_crossMatrix_mul (A : Fin (N + 2) → Matrix κ κ R)
    (c : Fin (N + 2) → κ ×ₗ Fin 2 → R) (Y : Fin (N + 2) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hY : ∀ j, Y j ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R))) :
    berezin (Pi.basisFun R ((Fin (N + 2) ×ₗ κ) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (blockMatrix A + ∑ j, crossMatrix j (c j))) *
          (List.ofFn fun j ↦ map (blockEmb j) (Y j)).prod) =
      trace (List.ofFn fun j ↦ slabFermionMatrix (IsNilpotent.exp (gaussianForm (A j)) * Y j) *
        fockWeight (c j) * (if j = Fin.last (N + 1) then fockParity else 1)).prod := by
  rw [berezin_exp_blockMatrix_add_crossMatrix_mul_eq_sum A c Y hY, trace_list_ofFn_prod,
    ← (Equiv.arrowCongr (finRotate (N + 2)).symm (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp_apply,
    id_eq, Equiv.apply_symm_apply]
  have hM (j : Fin (N + 2)) (I I' : Finset (κ ×ₗ Fin 2)) :
      (slabFermionMatrix (IsNilpotent.exp (gaussianForm (A j)) * Y j) * fockWeight (c j) *
        (if j = Fin.last (N + 1) then fockParity else 1) :
        Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R) I I' =
      slabFermionMatrix (IsNilpotent.exp (gaussianForm (A j)) * Y j) I I' *
        (∏ m ∈ I', c j m) * (if j = Fin.last (N + 1) then (-1) ^ I'.card else 1) := by
    split_ifs <;> simp [fockWeight, fockParity, mul_diagonal]
  simp only [hM, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' Finset.univ (Fin.last (N + 1))]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- **The trace formula of a block-cyclic determinant** ([LP] `eq:slab-slice-determinant` before
pairing the half-slabs): `det = tr ∏ⱼ (𝔑[Aⱼ] c_j P_j)`, the half-slab matrices of the blocks, the
diagonal crossing weights, and the closing parity `P` at the last cut. -/
theorem det_blockMatrix_add_crossMatrix (A : Fin (N + 2) → Matrix κ κ R)
    (c : Fin (N + 2) → κ ×ₗ Fin 2 → R) :
    det (blockMatrix A + ∑ j, crossMatrix j (c j)) =
      trace (List.ofFn fun j ↦ halfSlabMatrix (A j) * fockWeight (c j) *
        (if j = Fin.last (N + 1) then fockParity else 1)).prod := by
  have h := berezin_exp_blockMatrix_add_crossMatrix_mul A c (fun _ ↦ 1)
    fun _ ↦ Subalgebra.one_mem _
  simp only [map_one, List.ofFn_const, List.prod_replicate, one_pow, mul_one] at h
  rw [← berezin_exp_gaussianForm]
  exact h

/-! ### Pairs of half-slabs -/

section Paired

variable {k : ℕ}

/-- The cut of the half-slab `b` of the slab `i`: the cycle of `2 (k + 2)` cuts as `k + 2` pairs. -/
def pairIndex (k : ℕ) : Fin (k + 2) × Fin 2 ≃ Fin (2 * k + 2 + 2) :=
  finProdFinEquiv.trans (finCongr (by ring))

theorem val_pairIndex (i : Fin (k + 2)) (b : Fin 2) :
    (pairIndex k (i, b) : ℕ) = b + 2 * i := by
  simp [pairIndex, finProdFinEquiv_apply_val]

theorem finRotate_pairIndex_zero (i : Fin (k + 2)) :
    finRotate (2 * k + 2 + 2) (pairIndex k (i, 0)) = pairIndex k (i, 1) := by
  have h : pairIndex k (i, 0) ≠ Fin.last (2 * k + 2 + 1) := by
    rw [Ne, Fin.ext_iff, val_pairIndex, Fin.val_last]
    omega
  ext
  rw [coe_finRotate_of_ne_last h, val_pairIndex, val_pairIndex]
  simp
  omega

theorem finRotate_pairIndex_one (i : Fin (k + 2)) :
    finRotate (2 * k + 2 + 2) (pairIndex k (i, 1)) = pairIndex k (finRotate (k + 2) i, 0) := by
  ext
  rw [coe_finRotate, val_pairIndex, val_pairIndex, coe_finRotate]
  simp only [Fin.ext_iff, val_pairIndex, Fin.val_last, Fin.val_one, Fin.val_zero]
  split_ifs <;> omega

theorem pairIndex_last : pairIndex k (Fin.last (k + 1), 1) = Fin.last (2 * k + 2 + 1) := by
  ext
  rw [val_pairIndex, Fin.val_last, Fin.val_last]
  simp
  omega

/-- **Pairing an ordered product over the cuts.** -/
theorem list_ofFn_prod_pairIndex {M : Type*} [Monoid M] (f : Fin (2 * k + 2 + 2) → M) :
    (List.ofFn f).prod =
      (List.ofFn fun i ↦ f (pairIndex k (i, 0)) * f (pairIndex k (i, 1))).prod := by
  have h : (k + 2) * 2 = 2 * k + 2 + 2 := by ring
  rw [List.ofFn_congr h.symm, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i ↦ ?_)
  simp only [Function.comp_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]
  congr 2 <;> ext <;> simp [val_pairIndex] <;> ring

/-- The blocks (or crossings) of the half-slabs `(i, 0)` (`u i`) and `(i, 1)` (`l i`). -/
def pairBlocks {X : Type*} (u l : Fin (k + 2) → X) (j : Fin (2 * k + 2 + 2)) : X :=
  ![u, l] ((pairIndex k).symm j).2 ((pairIndex k).symm j).1

@[simp]
theorem pairBlocks_zero {X : Type*} (u l : Fin (k + 2) → X) (i : Fin (k + 2)) :
    pairBlocks u l (pairIndex k (i, 0)) = u i := by
  simp [pairBlocks]

@[simp]
theorem pairBlocks_one {X : Type*} (u l : Fin (k + 2) → X) (i : Fin (k + 2)) :
    pairBlocks u l (pairIndex k (i, 1)) = l i := by
  simp [pairBlocks]

theorem pairBlocks_const {X : Type*} (x : X) (j : Fin (2 * k + 2 + 2)) :
    pairBlocks (fun _ ↦ x) (fun _ ↦ x) j = x := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (pairIndex k).surjective j
  fin_cases b <;> simp

theorem pairBlocks_mem {X : Type*} {S : Set X} {u l : Fin (k + 2) → X} (hu : ∀ i, u i ∈ S)
    (hl : ∀ i, l i ∈ S) (j : Fin (2 * k + 2 + 2)) : pairBlocks u l j ∈ S := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (pairIndex k).surjective j
  fin_cases b
  · simpa using hu i
  · simpa using hl i

/-- The index equivalence of the half-slab pairs. -/
def pairEquiv (k : ℕ) (κ : Type*) :
    (Fin (2 * k + 2 + 2) ×ₗ κ) ≃ (Fin (k + 2) × Fin 2) × κ :=
  ofLex.trans ((pairIndex k).symm.prodCongr (Equiv.refl κ))

/-- **The block-cyclic matrix of `k + 2` slabs**, each an upper half-slab `(i, 0)` (block `u i`)
followed by a lower half-slab `(i, 1)` (block `l i`), with the crossings `cu i` between the two
halves of the slab `i` and `cl i` from the lower half of the slab `i` to the upper half of the
slab `i + 1`. -/
noncomputable def pairedMatrix (u l : Fin (k + 2) → Matrix κ κ R)
    (cu cl : Fin (k + 2) → κ ×ₗ Fin 2 → R) :
    Matrix ((Fin (k + 2) × Fin 2) × κ) ((Fin (k + 2) × Fin 2) × κ) R :=
  (blockMatrix (pairBlocks u l) + ∑ j, crossMatrix j (pairBlocks cu cl j)).submatrix
    (pairEquiv k κ).symm (pairEquiv k κ).symm

omit [Algebra ℚ R] in
theorem pairedMatrix_apply (u l : Fin (k + 2) → Matrix κ κ R)
    (cu cl : Fin (k + 2) → κ ×ₗ Fin 2 → R) (i i' : Fin (k + 2)) (b b' : Fin 2) (a a' : κ) :
    pairedMatrix u l cu cl ((i, b), a) ((i', b'), a') =
      (if pairIndex k (i, b) = pairIndex k (i', b') then pairBlocks u l (pairIndex k (i, b)) a a'
        else 0) +
      ((if pairIndex k (i', b') = finRotate _ (pairIndex k (i, b)) ∧ a = a' then
        -pairBlocks cu cl (pairIndex k (i, b)) (toLex (a, 0)) else 0) +
      (if pairIndex k (i, b) = finRotate _ (pairIndex k (i', b')) ∧ a = a' then
        pairBlocks cu cl (pairIndex k (i', b')) (toLex (a, 1)) else 0)) := by
  simp only [pairedMatrix, submatrix_apply, Matrix.add_apply]
  exact congrArg₂ (· + ·) (blockMatrix_apply _ _ _ _ _) (sum_crossMatrix_apply _ _ _ _ _)

omit [Algebra ℚ R] in
theorem pairedMatrix_apply_zero_zero (u l : Fin (k + 2) → Matrix κ κ R)
    (cu cl : Fin (k + 2) → κ ×ₗ Fin 2 → R) (i i' : Fin (k + 2)) (a a' : κ) :
    pairedMatrix u l cu cl ((i, 0), a) ((i', 0), a') = if i = i' then u i a a' else 0 := by
  rw [pairedMatrix_apply, finRotate_pairIndex_zero, finRotate_pairIndex_zero]
  simp only [(pairIndex k).injective.eq_iff, Prod.mk.injEq, pairBlocks_zero, and_true]
  simp

omit [Algebra ℚ R] in
theorem pairedMatrix_apply_one_one (u l : Fin (k + 2) → Matrix κ κ R)
    (cu cl : Fin (k + 2) → κ ×ₗ Fin 2 → R) (i i' : Fin (k + 2)) (a a' : κ) :
    pairedMatrix u l cu cl ((i, 1), a) ((i', 1), a') = if i = i' then l i a a' else 0 := by
  rw [pairedMatrix_apply, finRotate_pairIndex_one, finRotate_pairIndex_one]
  simp only [(pairIndex k).injective.eq_iff, Prod.mk.injEq, pairBlocks_one, and_true]
  simp

omit [Algebra ℚ R] in
theorem pairedMatrix_apply_zero_one (u l : Fin (k + 2) → Matrix κ κ R)
    (cu cl : Fin (k + 2) → κ ×ₗ Fin 2 → R) (i i' : Fin (k + 2)) (a a' : κ) :
    pairedMatrix u l cu cl ((i, 0), a) ((i', 1), a') =
      (if i' = i ∧ a = a' then -cu i (toLex (a, 0)) else 0) +
        (if i = finRotate _ i' ∧ a = a' then cl i' (toLex (a, 1)) else 0) := by
  rw [pairedMatrix_apply, finRotate_pairIndex_zero, finRotate_pairIndex_one]
  simp only [(pairIndex k).injective.eq_iff, Prod.mk.injEq, pairBlocks_zero, pairBlocks_one]
  simp

omit [Algebra ℚ R] in
theorem pairedMatrix_apply_one_zero (u l : Fin (k + 2) → Matrix κ κ R)
    (cu cl : Fin (k + 2) → κ ×ₗ Fin 2 → R) (i i' : Fin (k + 2)) (a a' : κ) :
    pairedMatrix u l cu cl ((i, 1), a) ((i', 0), a') =
      (if i' = finRotate _ i ∧ a = a' then -cl i (toLex (a, 0)) else 0) +
        (if i = i' ∧ a = a' then cu i (toLex (a, 1)) else 0) := by
  rw [pairedMatrix_apply, finRotate_pairIndex_one, finRotate_pairIndex_zero]
  simp only [(pairIndex k).injective.eq_iff, Prod.mk.injEq, pairBlocks_zero, pairBlocks_one]
  by_cases h : i = i'
  · subst h
    simp
  · simp [h]

/-- **The trace formula for pairs of half-slabs with even insertions** ([LP]
`eq:slab-matrix-composition`, `eq:slab-trace`): on the block-cyclic generators of `k + 2` slabs,
with even insertions `Yuᵢ`, `Ylᵢ` in the two halves of the slab `i`,
`∫ e^{G(M)} ∏ⱼ Yⱼ = tr ∏ᵢ (𝔑[e^{G(uᵢ)} Yuᵢ] cuᵢ 𝔑[e^{G(lᵢ)} Ylᵢ] clᵢ)`, with the closing parity
after the last slab. -/
theorem berezin_exp_pairBlocks_mul (u l : Fin (k + 2) → Matrix κ κ R)
    (cu cl : Fin (k + 2) → κ ×ₗ Fin 2 → R)
    (Yu Yl : Fin (k + 2) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hYu : ∀ i, Yu i ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    (hYl : ∀ i, Yl i ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R))) :
    berezin (Pi.basisFun R ((Fin (2 * k + 2 + 2) ×ₗ κ) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm
            (blockMatrix (pairBlocks u l) + ∑ j, crossMatrix j (pairBlocks cu cl j))) *
          (List.ofFn fun j ↦ map (blockEmb j) (pairBlocks Yu Yl j)).prod) =
      trace (List.ofFn fun i ↦
        slabFermionMatrix (IsNilpotent.exp (gaussianForm (u i)) * Yu i) * fockWeight (cu i) *
          (slabFermionMatrix (IsNilpotent.exp (gaussianForm (l i)) * Yl i) * fockWeight (cl i) *
            (if i = Fin.last (k + 1) then fockParity else 1))).prod := by
  rw [berezin_exp_blockMatrix_add_crossMatrix_mul _ _ _
      (pairBlocks_mem (S := (CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)) :
        Set (ExteriorAlgebra R (κ ×ₗ Fin 2 → R)))) hYu hYl),
    list_ofFn_prod_pairIndex]
  congr 3
  funext i
  have h0 : pairIndex k (i, 0) ≠ Fin.last (2 * k + 2 + 1) := by
    rw [← pairIndex_last, Ne, (pairIndex k).injective.eq_iff, Prod.mk.injEq]
    simp
  have h1 : pairIndex k (i, 1) = Fin.last (2 * k + 2 + 1) ↔ i = Fin.last (k + 1) := by
    rw [← pairIndex_last, (pairIndex k).injective.eq_iff, Prod.mk.injEq]
    simp
  simp only [pairBlocks_zero, pairBlocks_one, ite_eq_right h0, mul_one, h1]

/-- **The trace formula for pairs of half-slabs**: the determinant of the block-cyclic matrix of
`k + 2` slabs is `tr ∏ᵢ (𝔑[uᵢ] cuᵢ 𝔑[lᵢ] clᵢ)`, with the closing parity after the last slab. -/
theorem det_pairedMatrix (u l : Fin (k + 2) → Matrix κ κ R) (cu cl : Fin (k + 2) → κ ×ₗ Fin 2 → R) :
    det (pairedMatrix u l cu cl) = trace (List.ofFn fun i ↦
      halfSlabMatrix (u i) * fockWeight (cu i) * (halfSlabMatrix (l i) * fockWeight (cl i) *
        (if i = Fin.last (k + 1) then fockParity else 1))).prod := by
  have h := berezin_exp_pairBlocks_mul u l cu cl (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ Subalgebra.one_mem _) fun _ ↦ Subalgebra.one_mem _
  simp only [pairBlocks_const, map_one, List.ofFn_const, List.prod_replicate, one_pow,
    mul_one] at h
  rw [pairedMatrix, det_submatrix_equiv_self, ← berezin_exp_gaussianForm]
  exact h

end Paired

end ExteriorAlgebra

namespace List

/-- Powers of an element commuting with all factors move out of an ordered product. -/
theorem prod_ofFn_pow_mul {M : Type*} [Monoid M] {P : M} :
    ∀ {n : ℕ} (e : Fin n → ℕ) (F : Fin n → M), (∀ i, Commute P (F i)) →
      (ofFn fun i ↦ P ^ e i * F i).prod = P ^ (∑ i, e i) * (ofFn F).prod
  | 0, e, F, _ => by simp
  | n + 1, e, F, h => by
    rw [ofFn_succ, prod_cons, prod_ofFn_pow_mul (fun i ↦ e i.succ) (fun i ↦ F i.succ)
      fun i ↦ h i.succ, ofFn_succ, prod_cons, Fin.sum_univ_succ, pow_add]
    simp only [mul_assoc]
    rw [← mul_assoc (F 0), ← ((h 0).pow_left _).eq, mul_assoc]

end List

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem list_ofFn_prod_mul_mul_mul (S : Matrix ι ι R) :
    ∀ {n : ℕ} (X : Fin n → Matrix ι ι R),
      (List.ofFn fun i ↦ S * X i * S).prod * S = S * (List.ofFn fun i ↦ X i * (S * S)).prod
  | 0, X => by simp
  | n + 1, X => by
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, list_ofFn_prod_mul_mul_mul S fun i ↦ X i.succ,
      List.ofFn_succ, List.prod_cons]
    simp only [Matrix.mul_assoc]

/-- **Cyclicity of the trace moves the outer factors of a cyclic word**:
`tr ∏ᵢ (S Xᵢ S) = tr ∏ᵢ (Xᵢ S²)`. -/
theorem trace_list_ofFn_prod_mul_mul {n : ℕ} (S : Matrix ι ι R) (X : Fin (n + 1) → Matrix ι ι R) :
    trace (List.ofFn fun i ↦ S * X i * S).prod = trace (List.ofFn fun i ↦ X i * (S * S)).prod := by
  set Rest := (List.ofFn fun i : Fin n ↦ S * X i.succ * S).prod
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
  calc trace (S * X 0 * S * Rest) = trace (S * (X 0 * (S * Rest))) := by
        simp only [Matrix.mul_assoc]
    _ = trace (X 0 * (S * Rest) * S) := trace_mul_comm _ _
    _ = trace (X 0 * (S * (Rest * S))) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [list_ofFn_prod_mul_mul_mul S fun i ↦ X i.succ]
        simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem conjTranspose_mul_mul_mul_mul_mul_eq [StarRing R] {S S' A B Φ W : Matrix ι ι R}
    (hS : Sᴴ = S) (hS' : S'ᴴ = S') (hSΦ : Commute S Φ) (hW : S * S = W) :
    (S * A * S')ᴴ * Φ * (S * B * S') = S' * (Aᴴ * (W * Φ) * B) * S' := by
  rw [conjTranspose_mul, conjTranspose_mul, hS, hS', ← hW]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Φ S, ← hSΦ.eq, Matrix.mul_assoc]

end Matrix

namespace ExteriorAlgebra

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {k : ℕ}

/-- **The weighted slab fermion matrix** `𝔑̂[x] = ω^{1/2} 𝔑[x] ω'^{1/2}` ([LP] §5.1,
`\widehat N`), the crossing weights `ω` of the cut above the block and `ω'` of the cut below
it. -/
noncomputable def weightedSlabFermionMatrix (ω ω' : κ ×ₗ Fin 2 → ℝ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) ℂ :=
  fockWeight (fun m ↦ (√(ω m) : ℂ)) * slabFermionMatrix x * fockWeight (fun m ↦ (√(ω' m) : ℂ))

/-- **The weighted half-slab matrix** `𝔑̂ = ω^{1/2} 𝔑 ω'^{1/2}` ([LP] §5.1, `\widehat N`): the
weighted slab fermion matrix of the Gaussian of the block. -/
noncomputable def weightedHalfSlabMatrix (ω ω' : κ ×ₗ Fin 2 → ℝ) (B : Matrix κ κ ℂ) :
    Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) ℂ :=
  weightedSlabFermionMatrix ω ω' (IsNilpotent.exp (gaussianForm B))

omit [Fintype κ] in
theorem conjTranspose_fockParity :
    (fockParity : Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) ℂ)ᴴ = fockParity := by
  simp [fockParity, diagonal_conjTranspose]

omit [Fintype κ] in
theorem conjTranspose_fockWeight_ofReal (ω : κ ×ₗ Fin 2 → ℝ) :
    (fockWeight (fun m ↦ (ω m : ℂ)))ᴴ = fockWeight (fun m ↦ (ω m : ℂ)) := by
  simp [fockWeight, diagonal_conjTranspose, star_prod]

theorem fockWeight_sqrt_mul_self {ω : κ ×ₗ Fin 2 → ℝ} (hω : ∀ m, 0 ≤ ω m) :
    fockWeight (fun m ↦ (√(ω m) : ℂ)) * fockWeight (fun m ↦ (√(ω m) : ℂ)) =
      fockWeight (fun m ↦ (ω m : ℂ)) := by
  rw [fockWeight_mul]
  congr 1
  funext m
  simp only [Pi.mul_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hω m)]

/-- **The reflection-symmetric transfer trace with even insertions** ([LP] `eq:slab-trace`,
`eq:slab-matrix-adjoint`): on the block-cyclic generators of `k + 2` slabs, if the upper
half-slab of the slab `i` carries the adjoint of the block of the lower half-slab of the slab
`i - 1` and the reflection `Θ Y = reverse (pairConj Y)` of its even insertion, the crossings
inside a slab have the weights `ω ≥ 0` and the phases `φ i` (reversed at one slab `i₀`, the seam
of the antiperiodic closing), and the crossings between slabs have the weights `ω' ≥ 0`, then

`∫ e^{G(M)} ∏ⱼ Yⱼ = tr ∏ᵢ (𝔑̂[e^{G(B_{i-1})} Y_{i-1}]⋆ φ_i 𝔑̂[e^{G(B_i)} Y_i])`,

`𝔑̂ = ω^{1/2} 𝔑 ω'^{1/2}` the weighted slab fermion matrices (`weightedSlabFermionMatrix`). The
seam cancels the closing parity, since the slab fermion matrices of even elements conserve
parity. -/
theorem berezin_exp_pairBlocks_conjTranspose_mul (B : Fin (k + 2) → Matrix κ κ ℂ)
    (Y : Fin (k + 2) → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    (hY : ∀ i, Y i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    {ω ω' : κ ×ₗ Fin 2 → ℝ} (hω : ∀ m, 0 ≤ ω m) (hω' : ∀ m, 0 ≤ ω' m)
    (φ : Fin (k + 2) → κ ×ₗ Fin 2 → ℂ) (i₀ : Fin (k + 2)) :
    berezin (Pi.basisFun ℂ ((Fin (2 * k + 2 + 2) ×ₗ κ) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm
            (blockMatrix (pairBlocks (fun i ↦ (B ((finRotate (k + 2)).symm i))ᴴ) B) +
              ∑ j, crossMatrix j (pairBlocks
                (fun i m ↦ (if i = i₀ then -1 else 1) * (ω m : ℂ) * φ i m)
                (fun _ m ↦ (ω' m : ℂ)) j))) *
          (List.ofFn fun j ↦ map (blockEmb j) (pairBlocks
            (fun i ↦ CliffordAlgebra.reverse (mapSemilinear pairConj
              (Y ((finRotate (k + 2)).symm i)))) Y j)).prod) =
      trace (List.ofFn fun i ↦ (weightedSlabFermionMatrix ω ω'
          (IsNilpotent.exp (gaussianForm (B ((finRotate (k + 2)).symm i))) *
            Y ((finRotate (k + 2)).symm i)))ᴴ *
        fockWeight (φ i) *
          weightedSlabFermionMatrix ω ω' (IsNilpotent.exp (gaussianForm (B i)) * Y i)).prod := by
  set P : Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) ℂ := fockParity
  set W := fockWeight (fun m ↦ (ω m : ℂ))
  set W' := fockWeight (fun m ↦ (ω' m : ℂ))
  set S := fockWeight (fun m ↦ (√(ω m) : ℂ))
  set S' := fockWeight (fun m ↦ (√(ω' m) : ℂ))
  set r := (finRotate (k + 2)).symm
  set H := fun i ↦ slabFermionMatrix (IsNilpotent.exp (gaussianForm (B i)) * Y i)
  have hHe (i) : IsNilpotent.exp (gaussianForm (B i)) * Y i ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) :=
    Subalgebra.mul_mem _ (exp_gaussianForm_mem_even _) (hY i)
  have hYu (i) : CliffordAlgebra.reverse (mapSemilinear pairConj (Y (r i))) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) := by
    have h := mapSemilinear_mem_even pairConj (hY (r i))
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at h ⊢
    exact (CliffordAlgebra.reverse_mem_evenOdd_iff _).2 h
  have hPH (i) : Commute P (H i)ᴴ := by
    have h := congrArg conjTranspose (commute_fockParity_slabFermionMatrix (hHe i)).eq
    simp only [conjTranspose_mul, conjTranspose_fockParity] at h
    exact h.symm
  have hPW (c : κ ×ₗ Fin 2 → ℂ) : Commute P (fockWeight c) := commute_fockParity_fockWeight c
  have hWW (c d : κ ×ₗ Fin 2 → ℂ) : Commute (fockWeight c) (fockWeight d) := by
    change fockWeight c * fockWeight d = fockWeight d * fockWeight c
    rw [fockWeight_mul, fockWeight_mul, mul_comm]
  set T := fun i ↦ (H (r i))ᴴ * (W * fockWeight (φ i)) * H i
  have hPT (i) : Commute P (T i * W') :=
    ((((hPH _).mul_right ((hPW _).mul_right (hPW _))).mul_right
      (commute_fockParity_slabFermionMatrix (hHe i))).mul_right (hPW _))
  have hpow (b : Prop) [Decidable b] :
      (if b then P else 1) = P ^ (if b then 1 else 0) := by
    split_ifs <;> simp
  have hcu (i) : fockWeight (fun m ↦ (if i = i₀ then -1 else 1) * (ω m : ℂ) * φ i m) =
      P ^ (if i = i₀ then 1 else 0) * (W * fockWeight (φ i)) := by
    have hs : P ^ (if i = i₀ then 1 else 0) =
        fockWeight (fun _ ↦ if i = i₀ then (-1 : ℂ) else 1) := by
      split_ifs
      · rw [pow_one, fockWeight_neg_one]
      · rw [pow_zero, fockWeight_one]
    rw [hs, fockWeight_mul, fockWeight_mul]
    congr 1
    funext m
    simp only [Pi.mul_apply]
    ring
  have hfac (i) : (H (r i))ᴴ *
      fockWeight (fun m ↦ (if i = i₀ then -1 else 1) * (ω m : ℂ) * φ i m) *
      (H i * W' * if i = Fin.last (k + 1) then P else 1) =
      P ^ ((if i = i₀ then 1 else 0) + (if i = Fin.last (k + 1) then 1 else 0)) *
        (T i * W') := by
    rw [hcu, hpow, pow_add, ← Matrix.mul_assoc (H (r i))ᴴ, ← ((hPH _).pow_left _).eq]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [((hPT i).pow_left _).eq]
    simp only [T, Matrix.mul_assoc]
  rw [berezin_exp_pairBlocks_mul _ _ _ _ _ _ hYu hY]
  simp only [slabFermionMatrix_exp_gaussianForm_conjTranspose_mul]
  change trace (List.ofFn fun i ↦ (H (r i))ᴴ *
    fockWeight (fun m ↦ (if i = i₀ then -1 else 1) * (ω m : ℂ) * φ i m) *
      (H i * W' * if i = Fin.last (k + 1) then P else 1)).prod = _
  simp only [hfac]
  have h2 : ∑ i : Fin (k + 2), ((if i = i₀ then 1 else 0) +
      (if i = Fin.last (k + 1) then 1 else 0)) = 2 := by
    simp [Finset.sum_add_distrib]
  rw [List.prod_ofFn_pow_mul _ _ hPT, h2, pow_two, fockParity_mul_self, Matrix.one_mul]
  have hN (i) : (weightedSlabFermionMatrix ω ω'
      (IsNilpotent.exp (gaussianForm (B (r i))) * Y (r i)))ᴴ * fockWeight (φ i) *
      weightedSlabFermionMatrix ω ω' (IsNilpotent.exp (gaussianForm (B i)) * Y i) =
      S' * T i * S' :=
    conjTranspose_mul_mul_mul_mul_mul_eq (conjTranspose_fockWeight_ofReal _)
      (conjTranspose_fockWeight_ofReal _) (hWW _ _) (fockWeight_sqrt_mul_self hω)
  simp only [hN]
  rw [trace_list_ofFn_prod_mul_mul, fockWeight_sqrt_mul_self hω']

/-- **The determinant of a reflection-symmetric block-cyclic matrix is a transfer trace** ([LP]
`eq:slab-slice-determinant`): if the upper half-slab of the slab `i` carries the adjoint of the
block of the lower half-slab of the slab `i - 1`, the crossings inside a slab have the weights
`ω ≥ 0` and the phases `φ i` (reversed at one slab `i₀`, the seam of the antiperiodic closing),
and the crossings between slabs have the weights `ω' ≥ 0`, then

`det = tr ∏ᵢ (𝔑̂_{i-1}⋆ φ_i 𝔑̂_i)`,

`𝔑̂ = ω^{1/2} 𝔑 ω'^{1/2}` the weighted half-slab matrices (`weightedHalfSlabMatrix`). The seam
cancels the closing parity, since the half-slab matrices conserve parity. -/
theorem det_pairedMatrix_conjTranspose (B : Fin (k + 2) → Matrix κ κ ℂ)
    {ω ω' : κ ×ₗ Fin 2 → ℝ} (hω : ∀ m, 0 ≤ ω m) (hω' : ∀ m, 0 ≤ ω' m)
    (φ : Fin (k + 2) → κ ×ₗ Fin 2 → ℂ) (i₀ : Fin (k + 2)) :
    det (pairedMatrix (fun i ↦ (B ((finRotate (k + 2)).symm i))ᴴ) B
        (fun i m ↦ (if i = i₀ then -1 else 1) * ω m * φ i m) (fun _ m ↦ ω' m)) =
      trace (List.ofFn fun i ↦ (weightedHalfSlabMatrix ω ω' (B ((finRotate (k + 2)).symm i)))ᴴ *
        fockWeight (φ i) * weightedHalfSlabMatrix ω ω' (B i)).prod := by
  have h := berezin_exp_pairBlocks_conjTranspose_mul B (fun _ ↦ 1)
    (fun _ ↦ Subalgebra.one_mem _) hω hω' φ i₀
  simp only [map_one, CliffordAlgebra.reverse.map_one, pairBlocks_const, List.ofFn_const,
    List.prod_replicate, one_pow, mul_one] at h
  rw [pairedMatrix, det_submatrix_equiv_self, ← berezin_exp_gaussianForm]
  exact h

end ExteriorAlgebra
