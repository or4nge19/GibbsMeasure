/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.Fintype.Powerset
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Insertion
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Ring

/-!
# Matrices of exterior algebra maps

Exterior algebra maps preserve conjugate transposes of coordinate matrices, also
between different finite free modules over a commutative star ring. Determinant
coordinates in equal degrees and homogeneous vanishing in unequal degrees prove
this directly in the native exterior basis. Unitary coordinate matrices therefore
induce unitary exterior matrices. The native reversal is diagonal and unitary too.
Diagonal intertwining identities lift to product weights on finite subsets.
Independent linear changes of the two families in a cut element act on its matrix
by the corresponding exterior matrices. The families need not be independent.
-/

@[expose] public section

open Module Set.powersetCard
open scoped Matrix

namespace ExteriorAlgebra

variable {R M N I J : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [LinearOrder I] [LinearOrder J]

/-- Coordinates of a homogeneous element agree in the exterior-power and exterior-algebra bases. -/
theorem basis_repr_coe_exteriorPower (b : Basis I R M) {n : ℕ}
    (x : ⋀[R]^n M) (s : Set.powersetCard I n) :
    b.ExteriorAlgebra.repr (x : ExteriorAlgebra R M) s = (b.exteriorPower n).repr x s := by
  rw [Basis.ExteriorAlgebra, Basis.repr_reindex_apply,
    show prodEquiv.symm (s : Finset I) = ⟨n, s⟩ from prodEquiv.symm_apply_eq.mpr rfl]
  exact (DirectSum.Decomposition.isInternal (fun n ↦ ⋀[R]^n M)).collectedBasis_repr_of_mem
    b.exteriorPower x.property

/-- An equal-degree coordinate of an exterior map is the determinant of its base coordinates. -/
theorem basis_repr_map_eq_det (b : Basis I R M) (c : Basis J R N) (f : M →ₗ[R] N)
    {n : ℕ} (s : Set.powersetCard J n) (t : Set.powersetCard I n) :
    c.ExteriorAlgebra.repr (map f (b.ExteriorAlgebra t)) s =
      (Matrix.of fun i j : Fin n ↦ c.repr
        (f (b (ofFinEmbEquiv.symm t i))) (ofFinEmbEquiv.symm s j)).det := by
  rw [basis_eq_coe_basis, ← exteriorPower.coe_map, basis_repr_coe_exteriorPower,
    exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
/-- Applying a scalar homomorphism to a base matrix applies it to every exterior coordinate. -/
theorem toMatrix_map_toLin_map {S M' N' : Type*} [CommRing S]
    [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
    [Fintype I] [Finite J] (b : Basis I R M) (c : Basis J R N)
    (b' : Basis I S M') (c' : Basis J S N') (A : Matrix J I R) (σ : R →+* S) :
    LinearMap.toMatrix b'.ExteriorAlgebra c'.ExteriorAlgebra
        (map (Matrix.toLin b' c' (A.map σ))).toLinearMap =
      (LinearMap.toMatrix b.ExteriorAlgebra c.ExteriorAlgebra
        (map (Matrix.toLin b c A)).toLinearMap).map σ := by
  classical
  ext s t
  simp only [LinearMap.toMatrix_apply, AlgHom.toLinearMap_apply, Matrix.map_apply]
  by_cases hst : s.card = t.card
  · let s' : Set.powersetCard J s.card := ⟨s, rfl⟩
    let t' : Set.powersetCard I s.card := ⟨t, hst.symm⟩
    rw [basis_repr_map_eq_det b' c' _ s' t', basis_repr_map_eq_det b c _ s' t',
      RingHom.map_det]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, ← LinearMap.toMatrix_apply,
      LinearMap.toMatrix_toLin]
    rfl
  · rw [basis_repr_eq_zero_of_mem_exteriorPower c'
        (map_basis_mem_exteriorPower b' _ t) hst,
      basis_repr_eq_zero_of_mem_exteriorPower c (map_basis_mem_exteriorPower b _ t) hst,
      map_zero]

omit [DecidableEq J] in
/-- Entrywise conjugation commutes with the native exterior matrix in arbitrary finite bases. -/
theorem toMatrix_map_toLin_star [Fintype I] [Finite J] [StarRing R]
    (b : Basis I R M) (c : Basis J R N) (A : Matrix J I R) :
    LinearMap.toMatrix b.ExteriorAlgebra c.ExteriorAlgebra
        (map (Matrix.toLin b c (A.map star))).toLinearMap =
      (LinearMap.toMatrix b.ExteriorAlgebra c.ExteriorAlgebra
        (map (Matrix.toLin b c A)).toLinearMap).map star :=
  toMatrix_map_toLin_map b c b c A (starRingEnd R)

/-- Exterior algebra maps preserve adjoint pairs of coordinate matrices in finite bases. -/
theorem toMatrix_map_conjTranspose [Fintype I] [Fintype J] [StarRing R]
    (b : Basis I R M) (c : Basis J R N) (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (h : LinearMap.toMatrix c b g = (LinearMap.toMatrix b c f)ᴴ) :
    LinearMap.toMatrix c.ExteriorAlgebra b.ExteriorAlgebra (map g).toLinearMap =
      (LinearMap.toMatrix b.ExteriorAlgebra c.ExteriorAlgebra (map f).toLinearMap)ᴴ := by
  classical
  ext s t
  simp only [LinearMap.toMatrix_apply, AlgHom.toLinearMap_apply, Matrix.conjTranspose_apply]
  by_cases hst : s.card = t.card
  · let s' : Set.powersetCard I s.card := ⟨s, rfl⟩
    let t' : Set.powersetCard J s.card := ⟨t, hst.symm⟩
    rw [basis_repr_map_eq_det c b g s' t', basis_repr_map_eq_det b c f t' s']
    rw [← Matrix.det_conjTranspose]
    congr 1
    ext i j
    simpa only [LinearMap.toMatrix_apply, Matrix.conjTranspose_apply, Matrix.of_apply] using
      congrArg (fun A ↦ A (ofFinEmbEquiv.symm s' j) (ofFinEmbEquiv.symm t' i)) h
  · rw [basis_repr_eq_zero_of_mem_exteriorPower b (map_basis_mem_exteriorPower c g t) hst,
      basis_repr_eq_zero_of_mem_exteriorPower c (map_basis_mem_exteriorPower b f s) (Ne.symm hst),
      star_zero]

/-- Conjugate transposing a base matrix conjugate transposes its native exterior matrix. -/
theorem toMatrix_map_toLin_conjTranspose [Fintype I] [Fintype J] [StarRing R]
    (b : Basis I R M) (c : Basis J R N) (A : Matrix J I R) :
    LinearMap.toMatrix c.ExteriorAlgebra b.ExteriorAlgebra
        (map (Matrix.toLin c b Aᴴ)).toLinearMap =
      (LinearMap.toMatrix b.ExteriorAlgebra c.ExteriorAlgebra
        (map (Matrix.toLin b c A)).toLinearMap)ᴴ := by
  apply toMatrix_map_conjTranspose
  simp only [LinearMap.toMatrix_toLin]

/-- A map with a unitary coordinate matrix has a unitary matrix on the full exterior algebra. -/
theorem toMatrix_map_mem_unitaryGroup [Fintype I] [StarRing R]
    (b : Basis I R M) (f : M →ₗ[R] M)
    (hf : LinearMap.toMatrix b b f ∈ Matrix.unitaryGroup I R) :
    LinearMap.toMatrix b.ExteriorAlgebra b.ExteriorAlgebra (map f).toLinearMap ∈
      Matrix.unitaryGroup (Finset I) R := by
  classical
  let g := Matrix.toLin b b (LinearMap.toMatrix b b f)ᴴ
  have hg : LinearMap.toMatrix b b g = (LinearMap.toMatrix b b f)ᴴ := by
    exact LinearMap.toMatrix_toLin b b _
  have hfg : f.comp g = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, hg, LinearMap.toMatrix_id]
    exact Matrix.mem_unitaryGroup_iff.mp hf
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    ← toMatrix_map_conjTranspose b b f g hg, ← LinearMap.toMatrix_comp b.ExteriorAlgebra
      b.ExteriorAlgebra b.ExteriorAlgebra]
  have hm : (map f).toLinearMap.comp (map g).toLinearMap =
      (map (f.comp g)).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact AlgHom.congr_fun (map_comp_map g f) x
  rw [hm, hfg, map_id]
  exact LinearMap.toMatrix_id _

/-- The matrix of native reversal records the sign of reversing each ordered basis monomial. -/
theorem toMatrix_reverse [Fintype I] (b : Basis I R M) :
    LinearMap.toMatrix b.ExteriorAlgebra b.ExteriorAlgebra CliffordAlgebra.reverse =
      Matrix.diagonal (fun s : Finset I ↦ (-1 : R) ^ s.card.choose 2) := by
  classical
  ext s t
  by_cases h : s = t
  · subst t
    simp [LinearMap.toMatrix_apply, reverse_basis]
  · simp [LinearMap.toMatrix_apply, reverse_basis, h]

/-- Native reversal has a unitary coordinate matrix over every commutative star ring. -/
theorem toMatrix_reverse_mem_unitaryGroup [Fintype I] [StarRing R] (b : Basis I R M) :
    LinearMap.toMatrix b.ExteriorAlgebra b.ExteriorAlgebra CliffordAlgebra.reverse ∈
      Matrix.unitaryGroup (Finset I) R := by
  classical
  have hstar : (LinearMap.toMatrix b.ExteriorAlgebra b.ExteriorAlgebra
      (CliffordAlgebra.reverse : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M))ᴴ =
      LinearMap.toMatrix b.ExteriorAlgebra b.ExteriorAlgebra CliffordAlgebra.reverse := by
    rw [toMatrix_reverse]
    simp only [Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    simp only [Pi.star_apply, star_pow, star_neg, star_one]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hstar,
    ← LinearMap.toMatrix_comp b.ExteriorAlgebra b.ExteriorAlgebra b.ExteriorAlgebra,
    CliffordAlgebra.reverse_comp_reverse, LinearMap.toMatrix_id]

/-- Reversal supplies its degree sign on the right of the exterior-map matrix. -/
theorem toMatrix_map_comp_reverse [Fintype I] (b : Basis I R M) (f : M →ₗ[R] M) :
    LinearMap.toMatrix b.ExteriorAlgebra b.ExteriorAlgebra
        ((map f).toLinearMap.comp CliffordAlgebra.reverse) =
      LinearMap.toMatrix b.ExteriorAlgebra b.ExteriorAlgebra (map f).toLinearMap *
        Matrix.diagonal (fun s : Finset I ↦ (-1 : R) ^ s.card.choose 2) := by
  rw [LinearMap.toMatrix_comp b.ExteriorAlgebra b.ExteriorAlgebra b.ExteriorAlgebra,
    toMatrix_reverse]

/-- Composing an exterior unitary with native reversal still has a unitary coordinate matrix. -/
theorem toMatrix_map_comp_reverse_mem_unitaryGroup [Fintype I] [StarRing R]
    (b : Basis I R M) (f : M →ₗ[R] M)
    (hf : LinearMap.toMatrix b b f ∈ Matrix.unitaryGroup I R) :
    LinearMap.toMatrix b.ExteriorAlgebra b.ExteriorAlgebra
      ((map f).toLinearMap.comp CliffordAlgebra.reverse) ∈ Matrix.unitaryGroup (Finset I) R := by
  classical
  rw [LinearMap.toMatrix_comp b.ExteriorAlgebra b.ExteriorAlgebra b.ExteriorAlgebra]
  exact mul_mem (toMatrix_map_mem_unitaryGroup b f hf) (toMatrix_reverse_mem_unitaryGroup b)

omit [DecidableEq I] in
/-- An exterior map sends an ordered basis monomial to the ordered product of its images. -/
theorem map_basis_eq_prod_sort
    (b : Basis I R N) (f : N →ₗ[R] M) (t : Finset I) :
    map f (b.ExteriorAlgebra t) = (t.sort.map fun i ↦ ι R (f (b i))).prod := by
  induction t using Finset.induction_on_min with
  | empty => simp [basis_empty]
  | insert a t ha ih =>
    have hat : a ∉ t := fun h ↦ lt_irrefl a (ha a h)
    rw [← ι_mul_basis_of_forall_lt b ha, map_mul, map_apply_ι, ih,
      Finset.sort_insert (· ≤ ·) (fun i hi ↦ (ha i hi).le) hat,
      List.map_cons, List.prod_cons]

omit [DecidableEq J] in
/-- A linear combination of modes expands through the native exterior matrix. -/
theorem list_prod_sort_sum_smul [Fintype I] [Fintype J]
    (B : Matrix J I R) (v : J → M) (t : Finset I) :
    (t.sort.map fun i ↦ ι R (∑ j, B j i • v j)).prod =
      ∑ s, LinearMap.toMatrix (Pi.basisFun R I).ExteriorAlgebra
          (Pi.basisFun R J).ExteriorAlgebra (map B.toLin').toLinearMap s t •
        (s.sort.map fun j ↦ ι R (v j)).prod := by
  let φ := Fintype.linearCombination R v
  have hφ : φ.comp B.toLin' =
      Fintype.linearCombination R (fun i ↦ ∑ j, B j i • v j) := by
    apply (Pi.basisFun R I).ext
    intro i
    simp only [LinearMap.comp_apply, φ, Pi.basisFun_apply, Matrix.toLin'_apply,
      Matrix.mulVec_single_one, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have hprod := map_basis_eq_prod_sort (Pi.basisFun R I)
    (Fintype.linearCombination R (fun i ↦ ∑ j, B j i • v j)) t
  simp only [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul] at hprod
  refine hprod.symm.trans ?_
  refine (congrArg (fun f ↦ map f ((Pi.basisFun R I).ExteriorAlgebra t)) hφ).symm.trans ?_
  refine (AlgHom.congr_fun (map_comp_map B.toLin' φ) _).symm.trans ?_
  have h := congrArg (map φ) ((Pi.basisFun R J).ExteriorAlgebra.sum_repr
    (map B.toLin' ((Pi.basisFun R I).ExteriorAlgebra t)))
  have hJ (s : Finset J) : map φ ((Pi.basisFun R J).ExteriorAlgebra s) =
      (s.sort.map fun j ↦ ι R (v j)).prod := by
    simpa only [φ, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul] using
      map_basis_eq_prod_sort (Pi.basisFun R J) φ s
  simpa only [map_sum, map_smul, hJ, LinearMap.toMatrix_apply,
    AlgHom.toLinearMap_apply, AlgHom.comp_apply] using h.symm

omit [DecidableEq J] in
/-- Independent linear changes of lower and upper modes act on a cut matrix by their
native exterior matrices. Neither mode family is required to be independent. -/
theorem cutElement_sum_smul [Fintype I] [Fintype J] (A B : Matrix J I R) (lo up : J → M)
    (T : Matrix (Finset I) (Finset I) R) :
    let F := LinearMap.toMatrix (Pi.basisFun R I).ExteriorAlgebra
      (Pi.basisFun R J).ExteriorAlgebra (map A.toLin').toLinearMap
    let G := LinearMap.toMatrix (Pi.basisFun R I).ExteriorAlgebra
      (Pi.basisFun R J).ExteriorAlgebra (map B.toLin').toLinearMap
    ∑ s, ∑ t, T s t •
        (CliffordAlgebra.reverse
            ((t.sort.map fun i ↦ ι R (∑ j, A j i • lo j)).prod) *
          (s.sort.map fun i ↦ ι R (∑ j, B j i • up j)).prod) =
      ∑ s, ∑ t, (G * T * Fᵀ) s t •
        (CliffordAlgebra.reverse ((t.sort.map fun j ↦ ι R (lo j)).prod) *
          (s.sort.map fun j ↦ ι R (up j)).prod) := by
  dsimp only
  simp_rw [list_prod_sort_sum_smul]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    smul_mul_smul_comm, smul_smul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_smul, ← Fintype.sum_prod_type']
  let e : (Finset I × Finset I × Finset J × Finset J) ≃
      (Finset J × Finset J × Finset I × Finset I) :=
    { toFun := fun p ↦ (p.2.2.1, p.2.2.2, p.2.1, p.1)
      invFun := fun p ↦ (p.2.2.2, p.2.2.1, p.1, p.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨s, t, a, b⟩
  dsimp only [e, Equiv.coe_fn_mk]
  congr 1
  ring

/-- The exterior matrix of a diagonal map is its product weight on finite subsets. -/
theorem toMatrix_map_toLin_diagonal [Fintype I] (b : Basis I R M) (c : I → R) :
    LinearMap.toMatrix b.ExteriorAlgebra b.ExteriorAlgebra
        (map (Matrix.toLin b b (Matrix.diagonal c))).toLinearMap = fockWeight c := by
  classical
  have hb (i : I) : Matrix.toLin b b (Matrix.diagonal c) (b i) = c i • b i := by
    apply b.repr.injective
    simp [Matrix.diagonal_apply, ite_smul]
  ext s t
  simp only [LinearMap.toMatrix_apply, AlgHom.toLinearMap_apply,
    map_basis_eq_prod_sort, hb, map_smul, list_prod_map_smul]
  have hc : (t.sort.map c).prod = ∏ i ∈ t, c i := by
    rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  rw [hc]
  have hp : (t.sort.map fun i ↦ ι R (b i)).prod = b.ExteriorAlgebra t := by
    simpa using (map_basis_eq_prod_sort b (LinearMap.id : M →ₗ[R] M) t).symm
  by_cases hst : s = t
  · subst t; simp [hp, fockWeight]
  · simp [hp, fockWeight, hst]

/-- Native exterior coordinate matrices preserve composition, also for rectangular maps. -/
theorem toMatrix_map_toLin_mul [Fintype I] [Fintype J] {P K : Type*} [AddCommGroup P] [Module R P]
    [LinearOrder K] [Finite K] (b : Basis I R M) (c : Basis J R N) (d : Basis K R P)
    (A : Matrix K J R) (B : Matrix J I R) :
    LinearMap.toMatrix b.ExteriorAlgebra d.ExteriorAlgebra
        (map (Matrix.toLin b d (A * B))).toLinearMap =
      LinearMap.toMatrix c.ExteriorAlgebra d.ExteriorAlgebra
          (map (Matrix.toLin c d A)).toLinearMap *
        LinearMap.toMatrix b.ExteriorAlgebra c.ExteriorAlgebra
          (map (Matrix.toLin b c B)).toLinearMap := by
  classical
  rw [Matrix.toLin_mul b c d, ← LinearMap.toMatrix_comp
    b.ExteriorAlgebra c.ExteriorAlgebra d.ExteriorAlgebra]
  congr 1
  apply LinearMap.ext
  intro x
  exact (AlgHom.congr_fun (map_comp_map (Matrix.toLin b c B) (Matrix.toLin c d A)) x).symm

/-- An intertwining identity for diagonal weights lifts to the native exterior matrices. -/
theorem toMatrix_map_mul_fockWeight [Fintype I] [Fintype J] (b : Basis I R M) (c : Basis J R N)
    (A : Matrix J I R) (u : I → R) (v : J → R)
    (hA : A * Matrix.diagonal u = Matrix.diagonal v * A) :
    LinearMap.toMatrix b.ExteriorAlgebra c.ExteriorAlgebra
        (map (Matrix.toLin b c A)).toLinearMap * fockWeight u =
      fockWeight v * LinearMap.toMatrix b.ExteriorAlgebra c.ExteriorAlgebra
        (map (Matrix.toLin b c A)).toLinearMap := by
  rw [← toMatrix_map_toLin_diagonal b u, ← toMatrix_map_toLin_diagonal c v,
    ← toMatrix_map_toLin_mul b b c, ← toMatrix_map_toLin_mul b c c, hA]

end ExteriorAlgebra
