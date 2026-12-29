/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BerezinConjugation
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Exponential
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Semilinear
public import Mathlib.Data.Finset.Sum

/-!
# Inserted matrices in a Grassmann algebra

Let the generators of a Grassmann algebra split into a lower and an upper block of the same size,
`b (inl i)` and `b (inr i)` (an ordered basis indexed by the lexicographic sum `I ⊕ₗ I`), and let
an antilinear substitution `f` of the generators exchange the two blocks. Its extension followed
by grade reversal is the **reflection** `Θ` (`reflection`): conjugate linear, product reversing,
and involutive when `f` is. A matrix `T` indexed by the subsets of `I` is **inserted** as
`Ins[T] = ∑_{s,t} T s t Θ(ζ_t) ζ_s` (`ins`), `ζ_s` the ordered product of the upper generators of
`s` ([M] §11.1: the row belongs to the upper side, the column to the lower side).

## Main results

* `prod_sort_ι_basis`, `basis_mul_basis_of_forall_lt`, `reverse_basis`: ordered products of basis
  generators, products of consecutive blocks, and reversal of basis monomials.
* `reflection_mul`, `reflection_smul`, `reflection_reflection`, `reflection_upperMonomial`.
* `reflection_ins`: **`Θ Ins[T] = Ins[Tᴴ]`** ([M] Lemma 11.1).
* `fockWeight`: the diagonal matrix `diag (∏_{i ∈ s} c i)` on the subsets of modes.
* `ins_fockWeight`: **the crossing expansion**, `Ins[diag (∏_{i ∈ s} c i)] = exp (∑ᵢ cᵢ Θ(ζᵢ) ζᵢ)`
  ([M] Proposition 11.6, `G_1 = 1`).
* `insBasis`, `ins_eq_sum_insBasis`, `ins_injective`, `exists_ins_eq`: **the products
  `Θ(ζ_t) ζ_s` form a basis**, so every element is the insertion of a unique matrix
  ([M] Proposition 11.7, the matrix `T_Y`).
* `map_lowerScale_ins`: multiplying the lower generators by scalars multiplies the inserted
  matrix on the right by their Fock weight ([M] Proposition 11.7, the gauge rule
  `α_a⁻ Ins[T] = Ins[T u(a)]`).

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: §11.1,
  Lemma 11.1, Propositions 11.6 and 11.7.
-/

@[expose] public section

open Finset Module
open scoped Matrix

namespace ExteriorAlgebra

section Basis

variable {R M J I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder J]
  [LinearOrder I] (b : Basis J R M)

/-- Scalars factor out of a list product. -/
theorem list_prod_map_smul {A α : Type*} [Semiring A] [Algebra R A] (l : List α) (c : α → R)
    (x : α → A) : (l.map fun a ↦ c a • x a).prod = (l.map c).prod • (l.map x).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- **The ordered product of basis generators along an order embedding** is a basis monomial. -/
theorem prod_sort_ι_basis (e : I ↪o J) (s : Finset I) :
    (s.sort.map fun i ↦ ι R (b (e i))).prod = b.ExteriorAlgebra (s.map e.toEmbedding) := by
  classical
  induction s using Finset.induction_on_min with
  | empty => simp [basis_empty]
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl _ (ha a h)
    rw [Finset.sort_insert (· ≤ ·) (fun x hx ↦ (ha x hx).le) has, List.map_cons, List.prod_cons, ih,
      ι_mul_basis_of_forall_lt b (j := e a) (s := s.map e.toEmbedding) ?_, Finset.map_insert]
    · rfl
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hi
      exact e.lt_iff_lt.2 (ha x hx)

/-- **Products of consecutive blocks**: if every index of `s` lies below every index of `t`, then
`b_s b_t = b_{s ∪ t}`. -/
theorem basis_mul_basis_of_forall_lt {s t : Finset J} (h : ∀ i ∈ s, ∀ j ∈ t, i < j) :
    b.ExteriorAlgebra s * b.ExteriorAlgebra t = b.ExteriorAlgebra (s ∪ t) := by
  classical
  induction s using Finset.induction_on_min with
  | empty => simp [basis_empty]
  | insert a s ha ih =>
    have hst : ∀ i ∈ s, ∀ j ∈ t, i < j := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hlt : ∀ i ∈ s ∪ t, a < i := by
      intro i hi
      rcases Finset.mem_union.1 hi with hi | hi
      · exact ha i hi
      · exact h a (Finset.mem_insert_self _ _) i hi
    rw [← ι_mul_basis_of_forall_lt b ha, mul_assoc, ih hst, ι_mul_basis_of_forall_lt b hlt,
      Finset.insert_union]

/-- Reversal of a basis monomial `b_s` is the sign of the reversal of `#s` generators. -/
theorem reverse_basis (s : Finset J) :
    CliffordAlgebra.reverse (b.ExteriorAlgebra s) =
      (-1 : R) ^ s.card.choose 2 • b.ExteriorAlgebra s := by
  rw [basis_apply_ofCard b rfl, ιMulti_family, reverse_ιMulti]

end Basis

section Reflection

variable {R M : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]
  (f : M →ₛₗ[starRingEnd R] M)

/-- **The reflection** `Θ = reverse ∘ (antilinear substitution f)`: conjugate linear and product
reversing. -/
def reflection (x : ExteriorAlgebra R M) : ExteriorAlgebra R M :=
  CliffordAlgebra.reverse (mapSemilinear f x)

/-- The reflection as an additive map. -/
def reflectionAddHom : ExteriorAlgebra R M →+ ExteriorAlgebra R M :=
  (CliffordAlgebra.reverse (Q := (0 : QuadraticForm R M))).toAddMonoidHom.comp
    (mapSemilinear f).toAddMonoidHom

theorem reflectionAddHom_apply (x : ExteriorAlgebra R M) :
    reflectionAddHom f x = reflection f x :=
  rfl

theorem reflection_mul (x y : ExteriorAlgebra R M) :
    reflection f (x * y) = reflection f y * reflection f x := by
  simp [reflection, CliffordAlgebra.reverse.map_mul]

theorem reflection_smul (r : R) (x : ExteriorAlgebra R M) :
    reflection f (r • x) = star r • reflection f x := by
  simp [reflection, starRingEnd_apply]

theorem reflection_ι (m : M) : reflection f (ι R m) = ι R (f m) := by
  simp [reflection]

/-- **The reflection is involutive** when the substitution is. -/
theorem reflection_reflection (hf : ∀ m, f (f m) = m) (x : ExteriorAlgebra R M) :
    reflection f (reflection f x) = x := by
  have h : ∀ y : ExteriorAlgebra R M, mapSemilinear f (mapSemilinear f y) = y := by
    intro y
    induction y using ExteriorAlgebra.induction with
    | algebraMap r => simp [starRingEnd_apply]
    | ι m => simp [hf]
    | add x y hx hy => simp [hx, hy]
    | mul x y hx hy => simp [hx, hy]
  simp only [reflection, mapSemilinear_reverse, CliffordAlgebra.reverse_reverse, h]

end Reflection

section FockWeight

variable {R I : Type*} [DecidableEq I]

/-- **The Fock weight** of `d : I → R`: the diagonal matrix `s ↦ ∏_{i ∈ s} d i` on the subsets of
`I`. -/
noncomputable def fockWeight [CommMonoidWithZero R] (d : I → R) :
    Matrix (Finset I) (Finset I) R :=
  Matrix.diagonal fun s ↦ ∏ i ∈ s, d i

theorem fockWeight_mul [CommSemiring R] [Fintype I] (c d : I → R) :
    fockWeight c * fockWeight d = fockWeight (c * d) := by
  simp [fockWeight, Matrix.diagonal_mul_diagonal, Finset.prod_mul_distrib]

@[simp]
theorem fockWeight_one [CommMonoidWithZero R] : fockWeight (fun _ : I ↦ (1 : R)) = 1 := by
  simp [fockWeight]

theorem transpose_fockWeight [CommMonoidWithZero R] (d : I → R) : (fockWeight d)ᵀ = fockWeight d :=
  Matrix.diagonal_transpose _

theorem conjTranspose_fockWeight [CommSemiring R] [StarRing R] (d : I → R) :
    (fockWeight d)ᴴ = fockWeight (star d) := by
  simp [fockWeight, Matrix.diagonal_conjTranspose, star_prod, Pi.star_def]

end FockWeight

section Insertion

variable {R M I : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] (b : Basis (I ⊕ₗ I) R M) (f : M →ₛₗ[starRingEnd R] M)

variable (I) in
/-- The lower block of generators. -/
def lowerEmb : I ↪o I ⊕ₗ I :=
  OrderEmbedding.ofStrictMono (fun i ↦ toLex (Sum.inl i)) fun _ _ h ↦ Sum.Lex.inl_lt_inl_iff.2 h

variable (I) in
/-- The upper block of generators. -/
def upperEmb : I ↪o I ⊕ₗ I :=
  OrderEmbedding.ofStrictMono (fun i ↦ toLex (Sum.inr i)) fun _ _ h ↦ Sum.Lex.inr_lt_inr_iff.2 h

omit [StarRing R] in
theorem lowerEmb_apply (i : I) : lowerEmb I i = toLex (Sum.inl i) :=
  rfl

omit [StarRing R] in
theorem upperEmb_apply (i : I) : upperEmb I i = toLex (Sum.inr i) :=
  rfl

/-- The ordered product `ζ_s` of the upper generators of `s`. -/
noncomputable def upperMonomial (s : Finset I) : ExteriorAlgebra R M :=
  b.ExteriorAlgebra (s.map (upperEmb I).toEmbedding)

/-- The ordered product of the lower generators of `t`. -/
noncomputable def lowerMonomial (t : Finset I) : ExteriorAlgebra R M :=
  b.ExteriorAlgebra (t.map (lowerEmb I).toEmbedding)

variable {b f}

/-- The substitution of an upper generator gives the reflected lower generator. -/
theorem mapSemilinear_upperMonomial (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    (s : Finset I) : mapSemilinear f (upperMonomial b s) = lowerMonomial b s := by
  rw [upperMonomial, lowerMonomial, ← prod_sort_ι_basis b (upperEmb I),
    ← prod_sort_ι_basis b (lowerEmb I), map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, mapSemilinear_ι]
  exact congrArg (ι R) (hf i)

/-- **The reflection of an ordered product of upper generators** is the signed ordered product of
the lower ones. -/
theorem reflection_upperMonomial
    (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i))) (s : Finset I) :
    reflection f (upperMonomial b s) = (-1 : R) ^ s.card.choose 2 • lowerMonomial b s := by
  rw [reflection, mapSemilinear_upperMonomial hf, lowerMonomial, reverse_basis, card_map]

omit [StarRing R] in
theorem lowerMonomial_mul_upperMonomial (t s : Finset I) :
    lowerMonomial b t * upperMonomial b s =
      b.ExteriorAlgebra (t.map (lowerEmb I).toEmbedding ∪ s.map (upperEmb I).toEmbedding) := by
  refine basis_mul_basis_of_forall_lt b fun i hi j hj ↦ ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hi
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hj
  exact Sum.Lex.inl_lt_inr x y

variable [Fintype I]

variable (b f) in
/-- **The inserted matrix** `Ins[T] = ∑_{s,t} T s t Θ(ζ_t) ζ_s`. -/
noncomputable def ins (T : Matrix (Finset I) (Finset I) R) : ExteriorAlgebra R M :=
  ∑ s, ∑ t, T s t • (reflection f (upperMonomial b t) * upperMonomial b s)

variable (b f) in
theorem ins_add (T T' : Matrix (Finset I) (Finset I) R) :
    ins b f (T + T') = ins b f T + ins b f T' := by
  simp only [ins, Matrix.add_apply, add_smul, sum_add_distrib]

variable (b f) in
theorem ins_smul (r : R) (T : Matrix (Finset I) (Finset I) R) :
    ins b f (r • T) = r • ins b f T := by
  simp only [ins, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum]

/-- **[M] Lemma 11.1: reflection adjoints the inserted matrix**, `Θ Ins[T] = Ins[Tᴴ]`. -/
theorem reflection_ins (hff : ∀ m, f (f m) = m) (T : Matrix (Finset I) (Finset I) R) :
    reflection f (ins b f T) = ins b f Tᴴ := by
  rw [ins, ← reflectionAddHom_apply, map_sum]
  simp only [map_sum, reflectionAddHom_apply, reflection_smul, reflection_mul,
    reflection_reflection f hff]
  rw [Finset.sum_comm]
  rfl

variable [Algebra ℚ R] [Module ℚ (ExteriorAlgebra R M)]

/-- **The crossing expansion** ([M] Proposition 11.6): the insertion of the Fock weight of `c` is
the exponential of the crossing sum `∑ᵢ cᵢ Θ(ζᵢ) ζᵢ`. -/
theorem ins_fockWeight (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    (c : I → R) :
    ins b f (fockWeight c) =
      IsNilpotent.exp (∑ i, c i •
        (ι R (b (toLex (Sum.inl i))) * ι R (b (toLex (Sum.inr i))))) := by
  rw [exp_sum_smul_ι_mul_ι, Finset.powerset_univ, ins, fockWeight]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single s (fun t _ ht ↦ by rw [Matrix.diagonal_apply_ne _ (Ne.symm ht),
    zero_smul]) (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.diagonal_apply_eq]
  congr 1
  rw [reflection, mapSemilinear_upperMonomial hf, lowerMonomial, upperMonomial,
    ← prod_sort_ι_basis b (lowerEmb I), ← prod_sort_ι_basis b (upperEmb I)]
  rfl

end Insertion

section InsertionBasis

variable {R M I : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]
  [Fintype I] [LinearOrder I] (b : Basis (I ⊕ₗ I) R M)

omit [Fintype I] in
theorem mem_map_lowerEmb_inl (t : Finset I) (y : I) :
    (toLex (Sum.inl y) : I ⊕ₗ I) ∈ t.map (lowerEmb I).toEmbedding ↔ y ∈ t :=
  Finset.mem_map' (lowerEmb I).toEmbedding

omit [Fintype I] in
theorem mem_map_upperEmb_inr (s : Finset I) (y : I) :
    (toLex (Sum.inr y) : I ⊕ₗ I) ∈ s.map (upperEmb I).toEmbedding ↔ y ∈ s :=
  Finset.mem_map' (upperEmb I).toEmbedding

omit [Fintype I] in
theorem not_mem_map_lowerEmb_inr (t : Finset I) (y : I) :
    (toLex (Sum.inr y) : I ⊕ₗ I) ∉ t.map (lowerEmb I).toEmbedding := by
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
  exact Sum.inl_ne_inr (toLex.injective ha)

omit [Fintype I] in
theorem not_mem_map_upperEmb_inl (s : Finset I) (y : I) :
    (toLex (Sum.inl y) : I ⊕ₗ I) ∉ s.map (upperEmb I).toEmbedding := by
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
  exact Sum.inr_ne_inl (toLex.injective ha)

variable (I) in
/-- The subsets of the two blocks: `(s, t)` (upper, lower) gives the union of the lower `t` and the
upper `s`. -/
noncomputable def blockEquiv : Finset I × Finset I ≃ Finset (I ⊕ₗ I) :=
  Equiv.ofBijective (fun p ↦ p.2.map (lowerEmb I).toEmbedding ∪ p.1.map (upperEmb I).toEmbedding)
    (by
      constructor
      · rintro ⟨s, t⟩ ⟨s', t'⟩ h
        simp only at h
        have hs : s = s' := Finset.ext fun y ↦ by
          have := congrArg ((toLex (Sum.inr y) : I ⊕ₗ I) ∈ ·) h
          simp only [Finset.mem_union, mem_map_upperEmb_inr, not_mem_map_lowerEmb_inr,
            false_or] at this
          exact Iff.of_eq this
        have ht : t = t' := Finset.ext fun y ↦ by
          have := congrArg ((toLex (Sum.inl y) : I ⊕ₗ I) ∈ ·) h
          simp only [Finset.mem_union, mem_map_lowerEmb_inl, not_mem_map_upperEmb_inl,
            or_false] at this
          exact Iff.of_eq this
        rw [hs, ht]
      · intro u
        refine ⟨(Finset.univ.filter fun y ↦ (toLex (Sum.inr y) : I ⊕ₗ I) ∈ u,
          Finset.univ.filter fun y ↦ (toLex (Sum.inl y) : I ⊕ₗ I) ∈ u), Finset.ext fun x ↦ ?_⟩
        obtain ⟨y, rfl⟩ := toLex.surjective x
        rcases y with y | y <;>
          simp only [Finset.mem_union, mem_map_lowerEmb_inl, mem_map_upperEmb_inr,
            not_mem_map_lowerEmb_inr, not_mem_map_upperEmb_inl, Finset.mem_filter,
            Finset.mem_univ, true_and, or_false, false_or])

theorem blockEquiv_apply (s t : Finset I) :
    blockEquiv I (s, t) = t.map (lowerEmb I).toEmbedding ∪ s.map (upperEmb I).toEmbedding :=
  rfl

/-- **The insertion basis**: the signed basis monomials `(-1)^(#t choose 2) b_{t ⊔ s}`, equal to
the products `Θ(ζ_t) ζ_s` (`insBasis_apply`). -/
noncomputable def insBasis : Basis (Finset I × Finset I) R (ExteriorAlgebra R M) :=
  (b.ExteriorAlgebra.reindex (blockEquiv I).symm).unitsSMul fun p ↦ (-1 : Rˣ) ^ p.2.card.choose 2

variable {b} {f : M →ₛₗ[starRingEnd R] M}

theorem insBasis_apply (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    (s t : Finset I) :
    insBasis b (s, t) = reflection f (upperMonomial b t) * upperMonomial b s := by
  rw [insBasis, Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_symm,
    reflection_upperMonomial hf, smul_mul_assoc, lowerMonomial_mul_upperMonomial,
    blockEquiv_apply]
  simp [Units.smul_def]

theorem ins_eq_sum_insBasis (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    (T : Matrix (Finset I) (Finset I) R) :
    ins b f T = ∑ p : Finset I × Finset I, T p.1 p.2 • insBasis b p := by
  rw [ins, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [insBasis_apply hf]

/-- **The inserted matrix is determined by its insertion.** -/
theorem ins_injective (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i))) :
    Function.Injective (ins b f) := by
  intro T T' h
  rw [ins_eq_sum_insBasis hf, ins_eq_sum_insBasis hf] at h
  funext s t
  have := congrArg (fun x ↦ (insBasis b).repr x (s, t)) h
  simpa [map_sum, Basis.repr_self, Finsupp.single_apply] using this

/-- **Every element is an insertion** ([M] Proposition 11.7): the products `Θ(ζ_t) ζ_s` span. -/
theorem exists_ins_eq (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    (x : ExteriorAlgebra R M) : ∃ T, ins b f T = x := by
  refine ⟨Matrix.of fun s t ↦ (insBasis b).repr x (s, t), ?_⟩
  rw [ins_eq_sum_insBasis hf]
  simp only [Matrix.of_apply]
  exact (insBasis b).sum_repr x

/-- The scaling of the lower generators by `d`. -/
noncomputable def lowerScale (d : I → R) : M →ₗ[R] M :=
  b.constr R fun j ↦ Sum.elim (fun i ↦ d i • b (toLex (Sum.inl i)))
    (fun i ↦ b (toLex (Sum.inr i))) (ofLex j)

omit [StarRing R] [Fintype I] in
theorem map_lowerScale_lowerMonomial (d : I → R) (t : Finset I) :
    map (lowerScale (b := b) d) (lowerMonomial b t) = (∏ i ∈ t, d i) • lowerMonomial b t := by
  rw [lowerMonomial, ← prod_sort_ι_basis b (lowerEmb I), map_list_prod, List.map_map]
  have h : ∀ i, (map (lowerScale (b := b) d) ∘ fun i ↦ ι R (b ((lowerEmb I) i))) i =
      d i • ι R (b ((lowerEmb I) i)) := fun i ↦ by
    simp [lowerScale, lowerEmb_apply]
  rw [List.map_congr_left fun i _ ↦ h i, list_prod_map_smul]
  congr 1
  conv_rhs => rw [← t.sort_toFinset (· ≤ ·)]
  rw [List.prod_toFinset _ (t.sort_nodup _)]

omit [StarRing R] [Fintype I] in
theorem map_lowerScale_upperMonomial (d : I → R) (s : Finset I) :
    map (lowerScale (b := b) d) (upperMonomial b s) = upperMonomial b s := by
  rw [upperMonomial, ← prod_sort_ι_basis b (upperEmb I), map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp [lowerScale, upperEmb_apply]

/-- **The gauge rule** ([M] Proposition 11.7): scaling the lower generators by `d` multiplies the
inserted matrix on the right by the Fock weight of `d`, `α Ins[T] = Ins[T diag(∏ d)]`. -/
theorem map_lowerScale_ins (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i)))
    (d : I → R) (T : Matrix (Finset I) (Finset I) R) :
    map (lowerScale (b := b) d) (ins b f T) =
      ins b f (T * fockWeight d) := by
  simp only [ins, fockWeight, map_sum, map_smul, map_mul, reflection_upperMonomial hf,
    map_lowerScale_lowerMonomial, map_lowerScale_upperMonomial, Matrix.mul_diagonal, smul_comm _
    (∏ i ∈ _, d i), smul_mul_assoc, mul_smul]

end InsertionBasis

end ExteriorAlgebra
