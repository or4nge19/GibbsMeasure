/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Cycle

/-!
# Slab fermion matrices and half-slab matrices

On the Grassmann algebra of `κ ×ₗ Fin 2 → R` (generators `ψ_a = e (a, 0)`, `ψ̄_a = e (a, 1)`), the
**crossing modes** of a cut are the generators themselves: the mode `m = (a, ε)` has the upper
generator `β m = e (a, ε)` and the lower generator `α m = e (a, 1 - ε)`, so that the reflection
`pairConj` (exchange `ψ ↔ ψ̄`) carries `α m` to `β m`. For an element `x` of the Grassmann algebra
of a block, the **slab fermion matrix** is

`𝔑[x]_{I I'} = ∫ β_I x ᵗα_{I'}`,

`β_I = ∏_{m ∈ I} ι(β m)` and `ᵗα_{I'}` the reversed product of the `ι(α m)`, the modes in
increasing order (`slabFermionMatrix`). It is the matrix `N_{c,c'}[H]` of [LP]
`eq:slab-fermion-matrix` in the coordinates where the crossing bonds are diagonal. For a matrix
`A` of a block, the **half-slab matrix** `𝔑[A] = 𝔑[exp(-ψ̄ A ψ)]` is the case of the Gaussian
(`halfSlabMatrix`).

## Main results

* `slabFermionMatrix_add`, `slabFermionMatrix_smul`, `slabFermionMatrix_sum`,
  `slabFermionMatrixLinearMap`: `𝔑[x]` is linear in `x`.
* `slabFermionMatrix_eq_zero_of_odd`: for even `x`, `𝔑[x]_{I I'} = 0` when `|I| + |I'|` is odd
  (the grade involution multiplies the integrand by `(-1)^{|I| + |I'|}` and fixes the Berezin
  integral of the even number of generators); `halfSlabMatrix_eq_zero_of_odd`.
* `slabFermionMatrix_reflection` ([LP] `eq:slab-matrix-adjoint`): `𝔑[Θ x] = 𝔑[x]ᴴ` for the
  reflection `Θ x = reverse (pairConj x)`, which conjugates the Berezin integral and exchanges
  the two monomials; `halfSlabMatrix_conjTranspose`: `𝔑[Aᴴ] = 𝔑[A]ᴴ`, since `Θ` conjugate-transposes
  the quadratic form; `slabFermionMatrix_exp_gaussianForm_conjTranspose_mul`:
  `𝔑[e^{G(Aᴴ)} Θ x] = 𝔑[e^{G(A)} x]ᴴ`.
* `continuous_halfSlabMatrix` ([LP] `eq:slab-half-matrix-bound`): every entry is a polynomial in
  the block, hence continuous.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4: `eq:slab-fermion-matrix`, `eq:slab-matrix-adjoint`.
-/

@[expose] public section

open Module Matrix

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ : Type*} [LinearOrder κ]

/-- The upper generator `e (a, ε)` of the crossing mode `(a, ε)`. -/
def upGenerator (m : κ ×ₗ Fin 2) : κ ×ₗ Fin 2 → R := Pi.single m 1

/-- The lower generator `e (a, 1 - ε)` of the crossing mode `(a, ε)`. -/
def loGenerator (m : κ ×ₗ Fin 2) : κ ×ₗ Fin 2 → R :=
  Pi.single (toLex ((ofLex m).1, Fin.rev (ofLex m).2)) 1

variable [Fintype κ]

/-- The monomial `β_I = ∏_{m ∈ I} ι(β m)` of the upper generators, in increasing order. -/
noncomputable def upMonomial (I : Finset (κ ×ₗ Fin 2)) : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
  (I.sort.map fun m ↦ ι R (upGenerator m)).prod

/-- The monomial `∏_{m ∈ I} ι(α m)` of the lower generators, in increasing order. -/
noncomputable def loMonomial (I : Finset (κ ×ₗ Fin 2)) : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
  (I.sort.map fun m ↦ ι R (loGenerator m)).prod

/-- **The slab fermion matrix** of an element `x` ([LP] `eq:slab-fermion-matrix`):
`𝔑[x]_{I I'} = ∫ β_I x ᵗα_{I'}`. -/
noncomputable def slabFermionMatrix (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R :=
  Matrix.of fun I I' ↦ berezin (Pi.basisFun R (κ ×ₗ Fin 2))
    (upMonomial I * x * CliffordAlgebra.reverse (loMonomial I'))

theorem slabFermionMatrix_apply (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (I I' : Finset (κ ×ₗ Fin 2)) :
    slabFermionMatrix x I I' = berezin (Pi.basisFun R (κ ×ₗ Fin 2))
      (upMonomial I * x * CliffordAlgebra.reverse (loMonomial I')) :=
  rfl

/-! ### Linearity -/

theorem slabFermionMatrix_add (x y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    slabFermionMatrix (x + y) = slabFermionMatrix x + slabFermionMatrix y := by
  ext I I'
  simp only [slabFermionMatrix_apply, Matrix.add_apply, mul_add, add_mul, map_add]

theorem slabFermionMatrix_smul (r : R) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    slabFermionMatrix (r • x) = r • slabFermionMatrix x := by
  ext I I'
  simp only [slabFermionMatrix_apply, Matrix.smul_apply, mul_smul_comm, smul_mul_assoc,
    map_smul]

theorem slabFermionMatrix_zero :
    slabFermionMatrix (0 : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) = 0 := by
  simpa using slabFermionMatrix_smul (κ := κ) (0 : R) 0

/-- **The slab fermion matrix as a linear map** of the element. -/
noncomputable def slabFermionMatrixLinearMap :
    ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →ₗ[R]
      Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R where
  toFun := slabFermionMatrix
  map_add' := slabFermionMatrix_add
  map_smul' := slabFermionMatrix_smul

theorem slabFermionMatrix_sum {ι : Type*} (s : Finset ι)
    (x : ι → ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    slabFermionMatrix (∑ i ∈ s, x i) = ∑ i ∈ s, slabFermionMatrix (x i) :=
  map_sum slabFermionMatrixLinearMap x s

variable [Algebra ℚ R]

/-- **The half-slab matrix** `𝔑[A]_{I I'} = ∫ β_I exp(-ψ̄ A ψ) ᵗα_{I'}`: the slab fermion matrix
of the Gaussian `exp(-ψ̄ A ψ)` of the block. -/
noncomputable def halfSlabMatrix (A : Matrix κ κ R) :
    Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R :=
  slabFermionMatrix (IsNilpotent.exp (gaussianForm A))

/-- The Gaussian of a block is even. -/
theorem exp_gaussianForm_mem_even (A : Matrix κ κ R) :
    IsNilpotent.exp (gaussianForm A) ∈
      CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)) :=
  exp_mem_even (mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower A))

/-! ### Parity -/

omit [LinearOrder κ] [Fintype κ] [Algebra ℚ R] in
/-- The grade involution is the substitution `ψ ↦ -ψ` of all generators. -/
theorem involute_eq_map_neg {M : Type*} [AddCommGroup M] [Module R M] (x : ExteriorAlgebra R M) :
    CliffordAlgebra.involute x = map (-LinearMap.id) x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes]
  | ι m => simp only [CliffordAlgebra.involute_ι, map_apply_ι, LinearMap.neg_apply,
      LinearMap.id_coe, id_eq, map_neg]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

omit [LinearOrder κ] [Fintype κ] [Algebra ℚ R] in
/-- The grade involution multiplies the Berezin integral by `(-1)` to the number of generators. -/
theorem berezin_involute {I M : Type*} [Fintype I] [LinearOrder I] [AddCommGroup M] [Module R M]
    (b : Basis I R M) (x : ExteriorAlgebra R M) :
    berezin b (CliffordAlgebra.involute x) = (-1) ^ Fintype.card I * berezin b x := by
  rw [involute_eq_map_neg, berezin_map b b]
  congr 1
  have h : ((-LinearMap.id : M →ₗ[R] M) ∘ b) = fun i ↦ (-1 : R) • b i := by
    funext i
    simp
  rw [h, AlternatingMap.map_smul_univ (c := fun _ ↦ (-1 : R)), Basis.det_self,
    Finset.prod_const, Finset.card_univ, smul_eq_mul, mul_one]

omit [Fintype κ] [Algebra ℚ R] in
theorem involute_upMonomial (I : Finset (κ ×ₗ Fin 2)) :
    CliffordAlgebra.involute (upMonomial I : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) =
      (-1 : R) ^ I.card • upMonomial I := by
  have := CliffordAlgebra.involute_prod_map_ι (Q := (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    (I.sort.map (upGenerator (R := R)))
  rw [List.map_map, List.length_map, Finset.length_sort] at this
  exact this

omit [Fintype κ] [Algebra ℚ R] in
theorem involute_loMonomial (I : Finset (κ ×ₗ Fin 2)) :
    CliffordAlgebra.involute (loMonomial I : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) =
      (-1 : R) ^ I.card • loMonomial I := by
  have := CliffordAlgebra.involute_prod_map_ι (Q := (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    (I.sort.map (loGenerator (R := R)))
  rw [List.map_map, List.length_map, Finset.length_sort] at this
  exact this

/-- **Parity of the slab fermion matrix** of an even element: `𝔑[x]_{I I'} = 0` when
`|I| + |I'|` is odd. -/
theorem slabFermionMatrix_eq_zero_of_odd {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    {I I' : Finset (κ ×ₗ Fin 2)} (h : Odd (I.card + I'.card)) : slabFermionMatrix x I I' = 0 := by
  have hE : CliffordAlgebra.involute x = x := by
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
    exact CliffordAlgebra.involute_eq_of_mem_even hx
  set y := upMonomial I * x *
    CliffordAlgebra.reverse (loMonomial I' : ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
  have hy : CliffordAlgebra.involute y = (-1 : R) ^ (I.card + I'.card) • y := by
    simp only [y, map_mul, hE, involute_upMonomial, ← CliffordAlgebra.reverse_involute,
      involute_loMonomial, map_smul, pow_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]
  have hc : (-1 : R) ^ Fintype.card (κ ×ₗ Fin 2) = 1 := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]
    exact Even.neg_one_pow ⟨Fintype.card κ, by ring⟩
  have hb := berezin_involute (Pi.basisFun R (κ ×ₗ Fin 2)) y
  rw [hy, map_smul, h.neg_one_pow, hc, neg_one_smul, one_mul, neg_eq_iff_add_eq_zero,
    ← two_mul] at hb
  have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  change berezin (Pi.basisFun R (κ ×ₗ Fin 2)) y = 0
  rw [← one_mul (berezin _ y), ← h2, mul_assoc, hb, mul_zero]

/-- **Parity of the half-slab matrix**: `𝔑[A]_{I I'} = 0` when `|I| + |I'|` is odd. -/
theorem halfSlabMatrix_eq_zero_of_odd (A : Matrix κ κ R) {I I' : Finset (κ ×ₗ Fin 2)}
    (h : Odd (I.card + I'.card)) : halfSlabMatrix A I I' = 0 :=
  slabFermionMatrix_eq_zero_of_odd (exp_gaussianForm_mem_even A) h

/-! ### Continuity -/

section Continuity

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- **The half-slab matrix is polynomial in the block**, hence continuous ([LP]
`eq:slab-half-matrix-bound`: every entry is a polynomial in the link phases). -/
theorem continuous_halfSlabMatrix (I I' : Finset (κ ×ₗ Fin 2)) :
    Continuous fun A : Matrix κ κ R ↦ halfSlabMatrix A I I' := by
  have h (A : Matrix κ κ R) : halfSlabMatrix A I I' = berezin (Pi.basisFun R (κ ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm A) *
        (upMonomial I * CliffordAlgebra.reverse (loMonomial I'))) := by
    have hc := mem_center_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower A)
    have hcomm : Commute (IsNilpotent.exp (gaussianForm A))
        (upMonomial I : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :=
      IsNilpotent.commute_exp_left ((Subalgebra.mem_center_iff.1 hc _).symm)
    rw [halfSlabMatrix, slabFermionMatrix_apply, ← hcomm.eq, mul_assoc]
  simp only [h]
  set x := upMonomial I *
    CliffordAlgebra.reverse (loMonomial I' : ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
  set b := Pi.basisFun R (κ ×ₗ Fin 2)
  set N := Fintype.card (κ ×ₗ Fin 2) + 1
  have hpow (A : Matrix κ κ R) : gaussianForm A ^ N = 0 :=
    eq_zero_of_mem_exteriorPower b (SetLike.pow_mem_graded _ (gaussianForm_mem_exteriorPower A))
      (by rw [smul_eq_mul]; lia)
  have key (j : ℕ) : ∀ x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R),
      Continuous fun A : Matrix κ κ R ↦ berezin b (gaussianForm A ^ j * x) := by
    induction j with
    | zero => simpa only [pow_zero, one_mul] using fun _ ↦ continuous_const
    | succ j ih =>
      intro x
      have h (A : Matrix κ κ R) : berezin b (gaussianForm A ^ (j + 1) * x) =
          -∑ i, ∑ k, A i k * berezin b (gaussianForm A ^ j *
            (ι R (Pi.single (toLex (i, 1)) 1) * ι R (Pi.single (toLex (k, 0)) 1) * x)) := by
        simp only [gaussianForm, pow_succ, mul_neg, Finset.mul_sum, Algebra.mul_smul_comm,
          neg_mul, Finset.sum_mul, Algebra.smul_mul_assoc, mul_assoc, map_neg, map_sum, map_smul,
          smul_eq_mul]
      simp only [h]
      exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
        (continuous_id.matrix_elem i k).mul (ih _)).neg
  have hexp (A : Matrix κ κ R) : berezin b (IsNilpotent.exp (gaussianForm A) * x) =
      ∑ j ∈ Finset.range N,
        algebraMap ℚ R (j.factorial : ℚ)⁻¹ * berezin b (gaussianForm A ^ j * x) := by
    rw [IsNilpotent.exp_eq_sum (hpow A), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, map_rat_smul, Algebra.smul_def]
  simp only [hexp]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (key j _)

end Continuity

section Star

variable [StarRing R]

omit [Fintype κ] [Algebra ℚ R] in
theorem pairConj_loGenerator (m : κ ×ₗ Fin 2) :
    pairConj (loGenerator m : κ ×ₗ Fin 2 → R) = upGenerator m := by
  obtain ⟨⟨a, ε⟩, rfl⟩ := toLex.surjective m
  simp [loGenerator, upGenerator, pairConj_single]

omit [Fintype κ] [Algebra ℚ R] in
theorem pairConj_upGenerator (m : κ ×ₗ Fin 2) :
    pairConj (upGenerator m : κ ×ₗ Fin 2 → R) = loGenerator m := by
  obtain ⟨⟨a, ε⟩, rfl⟩ := toLex.surjective m
  simp [loGenerator, upGenerator, pairConj_single]

omit [Fintype κ] [Algebra ℚ R] in
theorem mapSemilinear_loMonomial (I : Finset (κ ×ₗ Fin 2)) :
    mapSemilinear pairConj (loMonomial I : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) =
      upMonomial I := by
  simp only [loMonomial, upMonomial, map_list_prod, List.map_map, Function.comp_def,
    mapSemilinear_ι, pairConj_loGenerator]

omit [Fintype κ] [Algebra ℚ R] in
theorem mapSemilinear_upMonomial (I : Finset (κ ×ₗ Fin 2)) :
    mapSemilinear pairConj (upMonomial I : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) =
      loMonomial I := by
  simp only [loMonomial, upMonomial, map_list_prod, List.map_map, Function.comp_def,
    mapSemilinear_ι, pairConj_upGenerator]

omit [Algebra ℚ R] in
/-- **[LP] `eq:slab-matrix-adjoint`** for an element: the reflection
`Θ x = reverse (pairConj x)` conjugate-transposes the slab fermion matrix, `𝔑[Θ x] = 𝔑[x]ᴴ`. -/
theorem slabFermionMatrix_reflection (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    slabFermionMatrix (CliffordAlgebra.reverse (mapSemilinear pairConj x)) =
      (slabFermionMatrix x)ᴴ := by
  ext I I'
  simp only [conjTranspose_apply, slabFermionMatrix_apply]
  rw [← berezin_reverse_mapSemilinear_pairConj]
  congr 1
  simp only [map_mul, CliffordAlgebra.reverse.map_mul, mapSemilinear_reverse,
    CliffordAlgebra.reverse_reverse, mapSemilinear_upMonomial, mapSemilinear_loMonomial]
  rw [← mul_assoc]

/-- The reflection of the Gaussian of a block is the Gaussian of the adjoint block. -/
theorem reverse_mapSemilinear_exp_gaussianForm (A : Matrix κ κ R) :
    CliffordAlgebra.reverse (mapSemilinear pairConj (IsNilpotent.exp (gaussianForm A))) =
      IsNilpotent.exp (gaussianForm Aᴴ) := by
  have hA : IsNilpotent (gaussianForm A) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower A)
  rw [IsNilpotent.map_exp hA, CliffordAlgebra.reverse_exp (hA.map _),
    reverse_mapSemilinear_gaussianForm]

/-- **[LP] `eq:slab-matrix-adjoint`**: the half-slab matrix of the conjugate-transposed block is
the conjugate transpose, `𝔑[Aᴴ] = 𝔑[A]ᴴ`. -/
theorem halfSlabMatrix_conjTranspose (A : Matrix κ κ R) :
    halfSlabMatrix Aᴴ = (halfSlabMatrix A)ᴴ := by
  rw [halfSlabMatrix, halfSlabMatrix, ← reverse_mapSemilinear_exp_gaussianForm,
    slabFermionMatrix_reflection]

/-- **[LP] `eq:slab-matrix-adjoint` with an insertion**: the slab fermion matrix of the Gaussian
of the adjoint block times the reflected insertion is the conjugate transpose,
`𝔑[e^{G(Aᴴ)} Θ x] = 𝔑[e^{G(A)} x]ᴴ` (`Θ(e^{G(A)} x) = Θ(x) e^{G(Aᴴ)}`, and the Gaussian is
central). -/
theorem slabFermionMatrix_exp_gaussianForm_conjTranspose_mul (A : Matrix κ κ R)
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    slabFermionMatrix (IsNilpotent.exp (gaussianForm Aᴴ) *
        CliffordAlgebra.reverse (mapSemilinear pairConj x)) =
      (slabFermionMatrix (IsNilpotent.exp (gaussianForm A) * x))ᴴ := by
  rw [← slabFermionMatrix_reflection, map_mul, CliffordAlgebra.reverse.map_mul,
    reverse_mapSemilinear_exp_gaussianForm]
  have hc := mem_center_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower (R := R) Aᴴ)
  exact congrArg slabFermionMatrix
    (IsNilpotent.commute_exp_left ((Subalgebra.mem_center_iff.1 hc _).symm)).eq

end Star

end ExteriorAlgebra
