/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Matrix
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization

/-!
# Semilinear reflection of cut elements

Reflection reverses the cut products. For parity-preserving matrices, the minus sign
on each lower generator and the sign from exchanging the products give exactly the
two diagonal reversal signs. Linear mixing then acts through the native exterior matrix.
-/

@[expose] public section

open scoped Matrix

namespace ExteriorAlgebra

variable {R M I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For matching parities, the lower-mode sign and the cut-exchange sign leave two reversals. -/
theorem neg_one_pow_choose_add_of_even {m n : ℕ} (h : Even (m + n)) :
    (-1 : R) ^ n * (-1 : R) ^ ((m + n).choose 2) =
      (-1 : R) ^ m.choose 2 * (-1 : R) ^ n.choose 2 := by
  have hchoose (m n : ℕ) : (m + n).choose 2 = m.choose 2 + n.choose 2 + m * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_succ, Nat.choose_succ_succ, Nat.choose_succ_succ,
        Nat.choose_one_right, Nat.choose_one_right, ih]
      ring
  have hp : Even (n + m * n) := by
    by_cases hn : Even n
    · exact hn.add (hn.mul_left m)
    · have hm : ¬Even m := fun hm ↦ hn ((Nat.even_add.mp h).mp hm)
      convert (Nat.even_add_one.mpr hm).mul_right n using 1; ring
  calc
    (-1 : R) ^ n * (-1 : R) ^ ((m + n).choose 2) =
        ((-1 : R) ^ m.choose 2 * (-1 : R) ^ n.choose 2) * (-1 : R) ^ (n + m * n) := by
      rw [hchoose]
      simp only [pow_add]
      ring
    _ = _ := by rw [hp.neg_one_pow, mul_one]

variable [StarRing R] [LinearOrder I] [Fintype I] [DecidableEq I]

/-- A semilinear reflection preserving the upper modes and negating the lower modes
conjugates a parity-preserving cut matrix and supplies both reversal signs. -/
theorem reflection_cutElement (f : M →ₛₗ[starRingEnd R] M)
    (lo up lo' up' : I → M) (hlo : ∀ i, f (lo i) = -lo' i)
    (hup : ∀ i, f (up i) = up' i) (T : Matrix (Finset I) (Finset I) R)
    (hT : ∀ s t, T s t ≠ 0 → Even (s.card + t.card)) :
    reflection f (∑ s, ∑ t, T s t •
        (CliffordAlgebra.reverse ((t.sort.map fun i ↦ ι R (lo i)).prod) *
          (s.sort.map fun i ↦ ι R (up i)).prod)) =
      ∑ s, ∑ t, (Matrix.diagonal (fun s : Finset I ↦ (-1 : R) ^ s.card.choose 2) *
          T.map star * Matrix.diagonal (fun s : Finset I ↦ (-1 : R) ^ s.card.choose 2)) s t •
        (CliffordAlgebra.reverse ((t.sort.map fun i ↦ ι R (lo' i)).prod) *
          (s.sort.map fun i ↦ ι R (up' i)).prod) := by
  classical
  simp only [reflection, map_sum, mapSemilinear_smul, starRingEnd_apply, map_smul,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hst : T s t = 0
  · simp [hst]
  have hneg : (t.sort.map fun i ↦ ι R (-lo' i)).prod =
      (-1 : R) ^ t.card • (t.sort.map fun i ↦ ι R (lo' i)).prod := by
    simpa only [neg_one_smul, Finset.prod_const] using
      list_prod_sort_smul (fun _ : I ↦ (-1 : R)) lo' t
  simp only [map_mul, mapSemilinear_reverse, map_list_prod, List.map_map,
    Function.comp_def, mapSemilinear_ι, hlo, hup, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse_reverse]
  rw [hneg, mul_smul_comm, reverse_mul_eq_smul_reverse_mul, smul_smul, smul_smul,
    add_comm t.card]
  congr 1
  calc
    star (T s t) * (-1 : R) ^ t.card * (-1 : R) ^ ((s.card + t.card).choose 2) =
        star (T s t) * ((-1 : R) ^ t.card *
          (-1 : R) ^ ((s.card + t.card).choose 2)) := mul_assoc _ _ _
    _ = _ := by rw [neg_one_pow_choose_add_of_even (hT s t hst)]; ring

variable [LinearOrder J] [Fintype J]

/-- Arbitrary rectangular mode mixing gives the exterior conjugation formula for a
parity-preserving cut. No unitarity or independence of either mode family is needed. -/
theorem reflection_cutElement_sum_smul (f : M →ₛₗ[starRingEnd R] M)
    (lo up : I → M) (lo' up' : J → M) (A : Matrix J I R)
    (hlo : ∀ i, f (lo i) = ∑ j, (-star (A j i)) • lo' j)
    (hup : ∀ i, f (up i) = ∑ j, A j i • up' j)
    (T : Matrix (Finset I) (Finset I) R)
    (hT : ∀ s t, T s t ≠ 0 → Even (s.card + t.card)) :
    let U := LinearMap.toMatrix (Pi.basisFun R I).ExteriorAlgebra
        (Pi.basisFun R J).ExteriorAlgebra (map A.toLin').toLinearMap *
      Matrix.diagonal (fun s : Finset I ↦ (-1 : R) ^ s.card.choose 2)
    reflection f (∑ s, ∑ t, T s t •
        (CliffordAlgebra.reverse ((t.sort.map fun i ↦ ι R (lo i)).prod) *
          (s.sort.map fun i ↦ ι R (up i)).prod)) =
      ∑ s, ∑ t, (U * T.map star * Uᴴ) s t •
        (CliffordAlgebra.reverse ((t.sort.map fun j ↦ ι R (lo' j)).prod) *
          (s.sort.map fun j ↦ ι R (up' j)).prod) := by
  classical
  let D := Matrix.diagonal (fun s : Finset I ↦ (-1 : R) ^ s.card.choose 2)
  let F := LinearMap.toMatrix (Pi.basisFun R I).ExteriorAlgebra
    (Pi.basisFun R J).ExteriorAlgebra (map A.toLin').toLinearMap
  have hD : Dᴴ = D := by
    simp only [D, Matrix.diagonal_conjTranspose]
    congr 1
    ext s
    simp only [Pi.star_apply, star_pow, star_neg, star_one]
  have hstar : LinearMap.toMatrix (Pi.basisFun R I).ExteriorAlgebra
      (Pi.basisFun R J).ExteriorAlgebra (map (A.map star).toLin').toLinearMap =
      F.map star := by
    simpa only [Matrix.toLin_eq_toLin'] using
      toMatrix_map_toLin_star (Pi.basisFun R I) (Pi.basisFun R J) A
  have hmat : F * (D * T.map star * D) * (F.map star)ᵀ =
      (F * D) * T.map star * (F * D)ᴴ := by
    rw [Matrix.conjTranspose_mul, hD]
    simp only [Matrix.mul_assoc, Matrix.conjTranspose, Matrix.transpose_map]
  refine (reflection_cutElement f lo up
    (fun i ↦ ∑ j, star (A j i) • lo' j) (fun i ↦ ∑ j, A j i • up' j)
    (fun i ↦ (hlo i).trans (by simp only [neg_smul, Finset.sum_neg_distrib])) hup T hT).trans ?_
  refine (cutElement_sum_smul (A.map star) A lo' up' (D * T.map star * D)).trans ?_
  rw [hstar, hmat]

end ExteriorAlgebra
