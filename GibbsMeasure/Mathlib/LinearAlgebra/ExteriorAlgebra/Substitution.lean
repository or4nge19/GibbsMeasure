/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity
public import Mathlib.Data.Matrix.Block

/-!
# Linear substitutions of the generators of a Grassmann algebra

On the Grassmann algebra of `κ ×ₗ Fin 2 → R` (generators `ψᵢ = e (i, 0)`, `ψ̄ᵢ = e (i, 1)`):

* `pairMap P Q`: the substitution `ψⱼ ↦ ∑ₖ P k j ψₖ`, `ψ̄ᵢ ↦ ∑ₗ Q l i ψ̄ₗ`; it carries the
  quadratic form `-ψ̄ D ψ` to `-ψ̄ (Q D Pᵀ) ψ` (`map_pairMap_gaussianForm`) and multiplies the
  Berezin integral by `det P * det Q` (`berezin_map_pairMap`);
* `pairMap_comp_pairMap`, `pairMap_one_one`: substitutions compose by the matrix products;
* `relabel e`: the relabeling along a bijection `e : κ ≃ κ'`; it reindexes the quadratic form
  (`map_relabel_gaussianForm`) and preserves the Berezin integral for every bijection, the pairs
  `ψₖ ψ̄ₖ` being even (`berezin_map_relabel`);
* the grade involution: `ι m * x = involute x * ι m` (`ι_mul_eq_involute_mul`), its iterate for
  products of generators (`list_prod_map_ι_mul`), and its commutation with linear and semilinear
  substitutions (`map_involute`, `mapSemilinear_involute`).
-/

@[expose] public section

open Module Matrix

namespace ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **A generator commutes with an element up to its grade involution**:
`ι m * x = involute x * ι m`. -/
theorem ι_mul_eq_involute_mul (m : M) (x : ExteriorAlgebra R M) :
    ι R m * x = CliffordAlgebra.involute x * ι R m := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι n => rw [CliffordAlgebra.involute_ι, neg_mul, eq_neg_iff_add_eq_zero, ι_add_mul_swap]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_mul]
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, map_mul, mul_assoc]

/-- A product of `k` generators commutes with an element up to the `k`-th iterate of the grade
involution. -/
theorem list_prod_map_ι_mul (l : List M) (x : ExteriorAlgebra R M) :
    (l.map (ι R)).prod * x =
      (CliffordAlgebra.involute : ExteriorAlgebra R M → ExteriorAlgebra R M)^[l.length] x *
        (l.map (ι R)).prod := by
  induction l generalizing x with
  | nil => simp only [List.map_nil, List.prod_nil, one_mul, mul_one, List.length_nil,
      Function.iterate_zero, id_eq]
  | cons m l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc, ι_mul_eq_involute_mul,
      mul_assoc, List.length_cons, Function.iterate_succ_apply']

/-- Linear substitution commutes with the grade involution. -/
theorem map_involute {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (x : ExteriorAlgebra R M) :
    map f (CliffordAlgebra.involute x) = CliffordAlgebra.involute (map f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes]
  | ι m => simp only [CliffordAlgebra.involute_ι, map_neg, map_apply_ι]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- Semilinear substitution commutes with the grade involution. -/
theorem mapSemilinear_involute {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    {σ : R →+* S} (f : M →ₛₗ[σ] N) (x : ExteriorAlgebra R M) :
    mapSemilinear f (CliffordAlgebra.involute x) =
      CliffordAlgebra.involute (mapSemilinear f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes, mapSemilinear_algebraMap]
  | ι m => simp only [CliffordAlgebra.involute_ι, map_neg, mapSemilinear_ι]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

end General

variable {R : Type*} [CommRing R]

section Gaussian

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-! ### Linear substitutions of the generators -/

section Substitution

variable {κ' : Type*} [Fintype κ'] [LinearOrder κ']

/-- **Linear substitution of the generators**: `ψⱼ ↦ ∑ₖ P k j ψₖ` and `ψ̄ᵢ ↦ ∑ₗ Q l i ψ̄ₗ`. -/
noncomputable def pairMap (P Q : Matrix κ' κ R) : (κ ×ₗ Fin 2 → R) →ₗ[R] (κ' ×ₗ Fin 2 → R) :=
  (reindex toLex toLex (blockDiagonal ![P, Q])).mulVecLin

theorem pairMap_single_zero (P Q : Matrix κ' κ R) (j : κ) :
    pairMap P Q (Pi.single (toLex (j, 0)) 1) = ∑ k, P k j • Pi.single (toLex (k, 0)) 1 := by
  ext q
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
  fin_cases c <;> simp [pairMap, blockDiagonal_apply, Finset.sum_apply, Pi.single_apply]

theorem pairMap_single_one (P Q : Matrix κ' κ R) (i : κ) :
    pairMap P Q (Pi.single (toLex (i, 1)) 1) = ∑ l, Q l i • Pi.single (toLex (l, 1)) 1 := by
  ext q
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
  fin_cases c <;> simp [pairMap, blockDiagonal_apply, Finset.sum_apply, Pi.single_apply]

/-- **Substitution in the quadratic form**: `ψ̄ D ψ ↦ ψ̄ (Q D Pᵀ) ψ`. -/
theorem map_pairMap_gaussianForm (P Q : Matrix κ' κ R) (D : Matrix κ κ R) :
    map (pairMap P Q) (gaussianForm D) = gaussianForm (Q * D * Pᵀ) := by
  have hrow (l : κ') : ∑ i, Q l i • pairMap P Q (∑ j, D i j • Pi.single (toLex (j, 0)) 1) =
      (∑ k, (Q * D * Pᵀ) l k • Pi.single (toLex (k, 0)) 1 : κ' ×ₗ Fin 2 → R) := by
    ext q
    obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
    fin_cases c
    · simp only [Fin.isValue, map_sum, map_smul, pairMap_single_zero, Fin.zero_eta,
        Finset.sum_apply, Pi.smul_apply, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq, and_true, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Matrix.mul_apply, transpose_apply,
        Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    · simp only [Fin.isValue, map_sum, map_smul, pairMap_single_zero, Fin.mk_one,
        Finset.sum_apply, Pi.smul_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
        one_ne_zero, and_false, not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, Matrix.mul_apply, transpose_apply, Finset.sum_mul, mul_assoc]
  rw [map_gaussianForm, gaussianForm_eq_sum]
  conv_lhs => simp only [pairMap_single_one, map_sum (ι R), map_smul (ι R), Finset.sum_mul,
    smul_mul_assoc]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← hrow, map_sum, Finset.mul_sum]
  simp only [map_smul, mul_smul_comm]

/-- **The Berezin integral after a substitution** is multiplied by `det P * det Q`. -/
theorem berezin_map_pairMap (P Q : Matrix κ κ R) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (map (pairMap P Q) x) =
      P.det * Q.det * berezin (Pi.basisFun R (κ ×ₗ Fin 2)) x := by
  rw [berezin_map (Pi.basisFun R (κ ×ₗ Fin 2)), Basis.det_comp, Basis.det_self, mul_one, pairMap,
    ← Matrix.toLin'_apply', LinearMap.det_toLin', det_reindex_self, det_blockDiagonal,
    Fin.prod_univ_two]
  rfl

omit [Fintype κ] [Fintype κ'] in
/-- **Relabeling of the generators** along a bijection `e : κ ≃ κ'`: `ψₖ ↦ ψ_{e k}`,
`ψ̄ₖ ↦ ψ̄_{e k}`. -/
def relabel (e : κ ≃ κ') : (κ ×ₗ Fin 2 → R) ≃ₗ[R] (κ' ×ₗ Fin 2 → R) :=
  LinearEquiv.funCongrLeft R R (ofLex.trans ((e.prodCongr (Equiv.refl (Fin 2))).trans toLex)).symm

omit [Fintype κ] [Fintype κ'] in
theorem relabel_single (e : κ ≃ κ') (q : κ ×ₗ Fin 2) (r : R) :
    relabel e (Pi.single q r) = Pi.single (toLex (e (ofLex q).1, (ofLex q).2)) r := by
  ext p
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective p
  obtain ⟨⟨j, d⟩, rfl⟩ := toLex.surjective q
  simp [relabel, LinearMap.funLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- Relabeling the generators reindexes the matrix of the quadratic form. -/
theorem map_relabel_gaussianForm (e : κ ≃ κ') (D : Matrix κ κ R) :
    map (relabel e).toLinearMap (gaussianForm D) = gaussianForm (reindex e e D) := by
  simp only [gaussianForm, map_neg, map_sum, map_smul, map_mul, map_apply_ι, LinearEquiv.coe_coe,
    relabel_single, ofLex_toLex]
  simp only [← e.sum_comp, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]

/-- **The Berezin integral is invariant under relabeling** along any bijection: the pairs
`ψₖ ψ̄ₖ` are even, so their order does not matter. -/
theorem berezin_map_relabel (e : κ ≃ κ') (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (κ' ×ₗ Fin 2)) (map (relabel e).toLinearMap x) =
      berezin (Pi.basisFun R (κ ×ₗ Fin 2)) x := by
  set o : κ ≃o κ' :=
    (monoEquivOfFin κ rfl).symm.trans (monoEquivOfFin κ' (Fintype.card_congr e).symm)
  set O : κ ×ₗ Fin 2 ≃o κ' ×ₗ Fin 2 := Prod.Lex.prodLexCongr o (OrderIso.refl _)
  set b' := (Pi.basisFun R (κ' ×ₗ Fin 2)).reindex O.symm.toEquiv
  set σ : Equiv.Perm (κ ×ₗ Fin 2) :=
    toLex.permCongr (Equiv.prodCongrLeft fun _ ↦ e.trans o.symm.toEquiv)
  have hσ : (relabel e).toLinearMap ∘ Pi.basisFun R (κ ×ₗ Fin 2) = b' ∘ σ := by
    ext q : 1
    obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
    simp [b', σ, O, relabel_single, Basis.coe_reindex]
  have hsign : Equiv.Perm.sign σ = 1 := by
    simp only [σ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Int.units_sq]
  rw [← berezin_reindex (Pi.basisFun R (κ' ×ₗ Fin 2)) O.symm,
    berezin_map (Pi.basisFun R (κ ×ₗ Fin 2)) b', hσ, AlternatingMap.map_perm, Basis.det_self,
    hsign, one_smul, one_mul]

/-- **Substitutions compose**: `pairMap P Q ∘ pairMap P' Q' = pairMap (P P') (Q Q')`. -/
theorem pairMap_comp_pairMap {κ'' : Type*} [Finite κ''] [LinearOrder κ'']
    (P Q : Matrix κ'' κ' R) (P' Q' : Matrix κ' κ R) :
    pairMap P Q ∘ₗ pairMap P' Q' = pairMap (P * P') (Q * Q') := by
  have := Fintype.ofFinite κ''
  refine Basis.ext (Pi.basisFun R (κ ×ₗ Fin 2)) fun q ↦ ?_
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective q
  rw [Pi.basisFun_apply, LinearMap.comp_apply]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, pairMap_single_zero, map_sum, map_smul,
      Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  · simp only [Fin.mk_one, Fin.isValue, pairMap_single_one, map_sum, map_smul,
      Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]

omit [LinearOrder κ] in
/-- The identity substitution. -/
theorem pairMap_one_one [DecidableEq κ] :
    pairMap (1 : Matrix κ κ R) 1 = LinearMap.id := by
  have h : (![1, 1] : Fin 2 → Matrix κ κ R) = 1 := by
    ext i : 1
    fin_cases i <;> rfl
  rw [pairMap, h, blockDiagonal_one, reindex_apply, submatrix_one_equiv, Matrix.mulVecLin_one]

omit [Fintype κ] [Fintype κ'] [LinearOrder κ] [LinearOrder κ'] in
theorem relabel_symm_apply_relabel (e : κ ≃ κ') (x : κ ×ₗ Fin 2 → R) :
    relabel e.symm (relabel e x) = x := by
  ext q
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
  simp [relabel, LinearMap.funLeft_apply]

end Substitution

end Gaussian

end ExteriorAlgebra
