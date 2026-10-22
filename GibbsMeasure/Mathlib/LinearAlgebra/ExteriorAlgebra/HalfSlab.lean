/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution

/-!
# Half-slab matrices of a Gaussian Berezin integral

On the Grassmann algebra of `κ ×ₗ Fin 2 → R` (generators `ψ_a = e (a, 0)`, `ψ̄_a = e (a, 1)`), the
**crossing modes** of a cut are the generators themselves: the mode `m = (a, ε)` has the upper
generator `β m = e (a, ε)` and the lower generator `α m = e (a, 1 - ε)`, so that the reflection
`pairConj` (exchange `ψ ↔ ψ̄`) carries `α m` to `β m`. For a matrix `A` of a block, the
**half-slab matrix** is

`𝔑[A]_{I I'} = ∫ β_I exp(-ψ̄ A ψ) ᵗα_{I'}`,

`β_I = ∏_{m ∈ I} ι(β m)` and `ᵗα_{I'}` the reversed product of the `ι(α m)`, the modes in
increasing order (`halfSlabMatrix`). It is the half-slab matrix `N_{c,c'}[e^{-S}]` of
[LP] `eq:slab-fermion-matrix` in the coordinates where the crossing bonds are diagonal.

## Main results

* `halfSlabMatrix_conjTranspose` ([LP] `eq:slab-matrix-adjoint`): `𝔑[Aᴴ] = 𝔑[A]ᴴ`: the reflection
  `ξ ↦ reverse (pairConj ξ)` conjugates the Berezin integral, exchanges the two monomials and
  conjugate-transposes the quadratic form.
* `continuous_halfSlabMatrix` ([LP] `eq:slab-half-matrix-bound`): every entry is a polynomial in
  the block, hence continuous.
* `halfSlabMatrix_eq_zero_of_odd`: `𝔑[A]_{I I'} = 0` when `|I| + |I'|` is odd (the grade involution
  multiplies the integrand by `(-1)^{|I| + |I'|}` and fixes the Berezin integral of the even number
  of generators).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4: `eq:slab-fermion-matrix`, `eq:slab-matrix-adjoint`.
-/

@[expose] public section

open Module Matrix

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ : Type*} [LinearOrder κ]

/-- The upper generator `e (a, ε)` of the crossing mode `(a, ε)`. -/
def upMode (m : κ ×ₗ Fin 2) : κ ×ₗ Fin 2 → R := Pi.single m 1

/-- The lower generator `e (a, 1 - ε)` of the crossing mode `(a, ε)`. -/
def loMode (m : κ ×ₗ Fin 2) : κ ×ₗ Fin 2 → R :=
  Pi.single (toLex ((ofLex m).1, Fin.rev (ofLex m).2)) 1

variable [Fintype κ]

/-- The monomial `β_I = ∏_{m ∈ I} ι(β m)` of the upper generators, in increasing order. -/
noncomputable def upMonomial (I : Finset (κ ×ₗ Fin 2)) : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
  (I.sort.map fun m ↦ ι R (upMode m)).prod

/-- The monomial `∏_{m ∈ I} ι(α m)` of the lower generators, in increasing order. -/
noncomputable def loMonomial (I : Finset (κ ×ₗ Fin 2)) : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
  (I.sort.map fun m ↦ ι R (loMode m)).prod

variable [Algebra ℚ R]

/-- **The half-slab matrix** `𝔑[A]_{I I'} = ∫ β_I exp(-ψ̄ A ψ) ᵗα_{I'}`. -/
noncomputable def halfSlabMatrix (A : Matrix κ κ R) :
    Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R :=
  Matrix.of fun I I' ↦ berezin (Pi.basisFun R (κ ×ₗ Fin 2))
    (upMonomial I * IsNilpotent.exp (gaussianForm A) * CliffordAlgebra.reverse (loMonomial I'))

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
    (I.sort.map (upMode (R := R)))
  rw [List.map_map, List.length_map, Finset.length_sort] at this
  exact this

omit [Fintype κ] [Algebra ℚ R] in
theorem involute_loMonomial (I : Finset (κ ×ₗ Fin 2)) :
    CliffordAlgebra.involute (loMonomial I : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) =
      (-1 : R) ^ I.card • loMonomial I := by
  have := CliffordAlgebra.involute_prod_map_ι (Q := (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    (I.sort.map (loMode (R := R)))
  rw [List.map_map, List.length_map, Finset.length_sort] at this
  exact this

/-- **Parity of the half-slab matrix**: `𝔑[A]_{I I'} = 0` when `|I| + |I'|` is odd. -/
theorem halfSlabMatrix_eq_zero_of_odd (A : Matrix κ κ R) {I I' : Finset (κ ×ₗ Fin 2)}
    (h : Odd (I.card + I'.card)) : halfSlabMatrix A I I' = 0 := by
  have hA : IsNilpotent (gaussianForm A) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower A)
  have hG : CliffordAlgebra.involute (gaussianForm A) = gaussianForm A := by
    simp only [gaussianForm, map_neg, map_sum, map_smul, map_mul, CliffordAlgebra.involute_ι,
      neg_mul_neg]
  have hE : CliffordAlgebra.involute (IsNilpotent.exp (gaussianForm A)) =
      IsNilpotent.exp (gaussianForm A) := by
    rw [IsNilpotent.map_exp hA, hG]
  set x := upMonomial I * IsNilpotent.exp (gaussianForm A) *
    CliffordAlgebra.reverse (loMonomial I' : ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
  have hx : CliffordAlgebra.involute x = (-1 : R) ^ (I.card + I'.card) • x := by
    simp only [x, map_mul, hE, involute_upMonomial, ← CliffordAlgebra.reverse_involute,
      involute_loMonomial, map_smul, pow_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]
  have hc : (-1 : R) ^ Fintype.card (κ ×ₗ Fin 2) = 1 := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]
    exact Even.neg_one_pow ⟨Fintype.card κ, by ring⟩
  have hb := berezin_involute (Pi.basisFun R (κ ×ₗ Fin 2)) x
  rw [hx, map_smul, h.neg_one_pow, hc, neg_one_smul, one_mul, neg_eq_iff_add_eq_zero,
    ← two_mul] at hb
  have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  change berezin (Pi.basisFun R (κ ×ₗ Fin 2)) x = 0
  rw [← one_mul (berezin _ x), ← h2, mul_assoc, hb, mul_zero]

/-! ### Continuity -/

section Continuity

variable [TopologicalSpace R] [IsTopologicalRing R]

omit [LinearOrder κ] in
/-- **The Gaussian Berezin integrals are polynomial in the matrix**: `A ↦ ∫ exp(-ψ̄ A ψ) x` is
continuous for every `x`. -/
theorem continuous_berezin_exp_gaussianForm_mul [LinearOrder κ]
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    Continuous fun A : Matrix κ κ R ↦
      berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm A) * x) := by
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
    rw [halfSlabMatrix, of_apply, ← hcomm.eq, mul_assoc]
  simp only [h]
  exact continuous_berezin_exp_gaussianForm_mul _

end Continuity

section Star

variable [StarRing R]

omit [Fintype κ] [Algebra ℚ R] in
theorem pairConj_loMode (m : κ ×ₗ Fin 2) : pairConj (loMode m : κ ×ₗ Fin 2 → R) = upMode m := by
  obtain ⟨⟨a, ε⟩, rfl⟩ := toLex.surjective m
  simp [loMode, upMode, pairConj_single]

omit [Fintype κ] [Algebra ℚ R] in
theorem pairConj_upMode (m : κ ×ₗ Fin 2) : pairConj (upMode m : κ ×ₗ Fin 2 → R) = loMode m := by
  obtain ⟨⟨a, ε⟩, rfl⟩ := toLex.surjective m
  simp [loMode, upMode, pairConj_single]

omit [Fintype κ] [Algebra ℚ R] in
theorem mapSemilinear_loMonomial (I : Finset (κ ×ₗ Fin 2)) :
    mapSemilinear pairConj (loMonomial I : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) =
      upMonomial I := by
  simp only [loMonomial, upMonomial, map_list_prod, List.map_map, Function.comp_def,
    mapSemilinear_ι, pairConj_loMode]

omit [Fintype κ] [Algebra ℚ R] in
theorem mapSemilinear_upMonomial (I : Finset (κ ×ₗ Fin 2)) :
    mapSemilinear pairConj (upMonomial I : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) =
      loMonomial I := by
  simp only [loMonomial, upMonomial, map_list_prod, List.map_map, Function.comp_def,
    mapSemilinear_ι, pairConj_upMode]

/-- **[LP] `eq:slab-matrix-adjoint`**: the half-slab matrix of the conjugate-transposed block is
the conjugate transpose, `𝔑[Aᴴ] = 𝔑[A]ᴴ`. -/
theorem halfSlabMatrix_conjTranspose (A : Matrix κ κ R) :
    halfSlabMatrix Aᴴ = (halfSlabMatrix A)ᴴ := by
  ext I I'
  have hA : IsNilpotent (gaussianForm A) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower A)
  have hE : CliffordAlgebra.reverse (mapSemilinear pairConj (IsNilpotent.exp (gaussianForm A))) =
      IsNilpotent.exp (gaussianForm Aᴴ) := by
    rw [IsNilpotent.map_exp hA, CliffordAlgebra.reverse_exp (hA.map _),
      reverse_mapSemilinear_gaussianForm]
  simp only [conjTranspose_apply, halfSlabMatrix, of_apply]
  rw [← berezin_reverse_mapSemilinear_pairConj]
  congr 1
  simp only [map_mul, CliffordAlgebra.reverse.map_mul, mapSemilinear_reverse,
    CliffordAlgebra.reverse_reverse, mapSemilinear_upMonomial, mapSemilinear_loMonomial, hE]
  rw [← mul_assoc]

end Star

end ExteriorAlgebra
