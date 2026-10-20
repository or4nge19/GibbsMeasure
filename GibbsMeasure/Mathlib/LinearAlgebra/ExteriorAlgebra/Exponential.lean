/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin
public import GibbsMeasure.Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# Exponentials of paired exterior generators

Products of pairs factor into a reversed product of the first generators and a forward
product of the second generators. Reversal absorbs exactly the signs from exchanging odd
generators. Consequently, the exponential of any finite sum of pairs is a subset sum of
these factored products, with no rank, basis or independence assumptions.

The coefficient ring need only be a commutative ring for the product identities; the finite
exponential additionally requires rational scalars. `CliffordAlgebra.reverse` is linear grade
reversal, not complex conjugation.
-/

@[expose] public section

namespace ExteriorAlgebra

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Pair products factor with the first family in reverse order. The pairs are central, so
moving each pair past the preceding reversed product introduces no sign. -/
theorem list_prod_ι_mul_ι (l : List I) (a b : I → M) :
    (l.map fun i ↦ ι R (a i) * ι R (b i)).prod =
      CliffordAlgebra.reverse ((l.map fun i ↦ ι R (a i)).prod) *
        (l.map fun i ↦ ι R (b i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse_ι, ih]
    have hc := (Subalgebra.mem_center_iff.1 (ι_mul_ι_mem_center (a i) (b i)))
      (CliffordAlgebra.reverse ((l.map fun j ↦ ι R (a j)).prod))
    calc
      _ = ((ι R (a i) * ι R (b i)) *
          CliffordAlgebra.reverse ((l.map fun j ↦ ι R (a j)).prod)) *
          (l.map fun j ↦ ι R (b j)).prod := (mul_assoc _ _ _).symm
      _ = _ := by rw [← hc]; simp only [mul_assoc]

/-- Scalar coefficients factor out of a product of pairs. -/
theorem list_prod_smul_ι_mul_ι (l : List I) (c : I → R) (a b : I → M) :
    (l.map fun i ↦ c i • (ι R (a i) * ι R (b i))).prod =
      (l.map c).prod •
        (CliffordAlgebra.reverse ((l.map fun i ↦ ι R (a i)).prod) *
          (l.map fun i ↦ ι R (b i)).prod) := by
  rw [← list_prod_ι_mul_ι]
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- Finite products in the centre can be read as ordered products of paired generators. -/
theorem coe_prod_smul_ι_mul_ι [LinearOrder I] (s : Finset I) (c : I → R) (a b : I → M) :
    ((∏ i ∈ s, c i •
        (⟨ι R (a i) * ι R (b i), ι_mul_ι_mem_center _ _⟩ :
          Subalgebra.center R (ExteriorAlgebra R M)) :
          Subalgebra.center R (ExteriorAlgebra R M)) : ExteriorAlgebra R M) =
      (∏ i ∈ s, c i) •
        (CliffordAlgebra.reverse ((s.sort.map fun i ↦ ι R (a i)).prod) *
          (s.sort.map fun i ↦ ι R (b i)).prod) := by
  rw [← s.sort_toFinset (· ≤ ·), List.prod_toFinset _ (s.sort_nodup _)]
  simp only [s.sort_toFinset, SubmonoidClass.coe_list_prod, List.map_map,
    Subalgebra.coe_smul, Function.comp_def]
  rw [list_prod_smul_ι_mul_ι, ← List.prod_toFinset _ (s.sort_nodup _), s.sort_toFinset]

/-- A finite quadratic sum is nilpotent, without a basis or finite-rank hypothesis. -/
theorem isNilpotent_sum_smul_ι_mul_ι (s : Finset I) (c : I → R) (a b : I → M) :
    IsNilpotent (∑ i ∈ s, c i • (ι R (a i) * ι R (b i))) := by
  apply Commute.isNilpotent_sum
  · intro i _
    exact ⟨2, by simp [pow_two, ι_mul_ι_mul_self]⟩
  · intro i j _ _
    exact (show Commute (ι R (a i) * ι R (b i)) (ι R (a j) * ι R (b j)) from
      ((Subalgebra.mem_center_iff.1 (ι_mul_ι_mem_center (a i) (b i))) _).symm).smul_left
        (c i) |>.smul_right (c j)

/-- **Finite crossing expansion.** Each subset contributes its scalar coefficient product,
the reversed first monomial and the second monomial. No commutation or nilpotence assumptions
are needed: they follow from the exterior-algebra relations. -/
theorem exp_sum_smul_ι_mul_ι [LinearOrder I] [Algebra ℚ R]
    [Module ℚ (ExteriorAlgebra R M)]
    (s : Finset I) (c : I → R) (a b : I → M) :
    IsNilpotent.exp (∑ i ∈ s, c i • (ι R (a i) * ι R (b i))) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, c i) •
        (CliffordAlgebra.reverse ((t.sort.map fun i ↦ ι R (a i)).prod) *
          (t.sort.map fun i ↦ ι R (b i)).prod) := by
  let : Module ℚ (Subalgebra.center R (ExteriorAlgebra R M)) :=
    Module.compHom _ (algebraMap ℚ R)
  let p : I → Subalgebra.center R (ExteriorAlgebra R M) := fun i ↦
    c i • ⟨ι R (a i) * ι R (b i), ι_mul_ι_mem_center _ _⟩
  have hp (i : I) : p i ^ 2 = 0 := by
    apply Subtype.ext
    simp [p, pow_two, ι_mul_ι_mul_self]
  have hn : IsNilpotent (∑ i ∈ s, p i) :=
    isNilpotent_sum fun i _ ↦ ⟨2, hp i⟩
  have he := hn.map_exp (Subalgebra.val (Subalgebra.center R (ExteriorAlgebra R M)))
  have he' := congrArg (Subalgebra.val (Subalgebra.center R (ExteriorAlgebra R M)))
    (IsNilpotent.exp_sum_eq_sum_powerset s p (fun i _ ↦ hp i))
  have h := he.symm.trans he'
  simpa only [map_sum, Subalgebra.val_apply, Subalgebra.coe_smul, p,
    coe_prod_smul_ι_mul_ι] using h

end ExteriorAlgebra
