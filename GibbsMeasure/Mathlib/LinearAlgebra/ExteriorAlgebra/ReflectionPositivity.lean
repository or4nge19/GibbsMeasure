/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BerezinConjugation
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Exponential
public import Mathlib.Algebra.Star.Pi
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Order.Hom.Lex
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Reflection positivity of Gaussian Berezin integrals

Let `R` be a commutative `ℚ`-algebra with an involution `⋆`. The Grassmann algebra on
`κ ×ₗ Fin 2 → R` has the generators `ψᵢ = e (i, 0)` and `ψ̄ᵢ = e (i, 1)`. A matrix `D` gives the
quadratic form `gaussianForm D = -∑ᵢⱼ Dᵢⱼ ψ̄ᵢ ψⱼ` with `∫ exp (gaussianForm D) = det D`
(`berezin_exp_gaussianForm`), and `gaussianMoment A [ζ₁, …, ζₖ] = ∫ exp (gaussianForm A) ζ₁ ⋯ ζₖ`.

The reflection `Θ ξ = reverse (pairConj ξ)` conjugates the coefficients, exchanges `ψᵢ ↔ ψ̄ᵢ` and
reverses products. It conjugates the Berezin integral (`berezin_reverse_mapSemilinear_pairConj`)
and the matrix of a quadratic form (`reverse_mapSemilinear_gaussianForm`).

## Main results

* `det_fromBlocks_eq_sum_star_mul`: for `A B : Matrix K K R`, families `v i, w j : K → R` and
  coefficients `cv i, cw j`, the determinant of
  `fromBlocks Bᴴ (-∑ᵢ cv i • v i (v i)ᴴ) (∑ⱼ cw j • w j (w j)ᴴ) A` is
  `∑ₜ (∏_{m ∈ t} c m) * (gaussianMoment B ζₜ)⋆ * gaussianMoment A ζₜ`, summed over the subsets `t`
  of the modes `ι ⊕ₗ ι'`, where `ζₜ` lists the crossing modes `crossMode v w m`, `m ∈ t`, in
  increasing order. For `A = B` the term of `t` is `c_t * (gaussianMoment A ζₜ)⋆ *
  gaussianMoment A ζₜ`.
* `continuous_gaussianMoment`: Gaussian moments depend continuously on the matrix.
* `gaussianForm_fromBlocks`: the quadratic form of that block matrix is the upper copy of
  `gaussianForm A`, the lower copy of `gaussianForm Bᴴ = Θ (gaussianForm B)` and the crossing
  pairs `c m • ι (inlBlock (pairConj ζₘ)) * ι (inrBlock ζₘ)`.
* `berezin_map_inlBlock_mul_map_inrBlock`: reflected Berezin–Fubini,
  `∫ map inlBlock (Θ ξ') * map inrBlock ξ = (∫ ξ')⋆ * ∫ ξ`.
* `berezin_reindex`: the Berezin integral is invariant under order-isomorphic reindexing.

## Implementation notes

The doubled generators are indexed by `(K ⊕ₗ K) ×ₗ Fin 2`, `inl` the lower and `inr` the upper
copy; `inlBlock` and `inrBlock` extend by zero. The order isomorphism
`(K ⊕ₗ K) ×ₗ Fin 2 ≃o K ×ₗ Fin 2 ⊕ₗ K ×ₗ Fin 2` (`Prod.Lex.sumLexProdLexDistrib`) lists the lower
generators first, so `berezin_map_mul_map_eq_star_mul` applies after `berezin_reindex`. The proof
of the main result splits the exponential over the three central summands of
`gaussianForm_fromBlocks` and expands the crossing pairs with `exp_sum_smul_ι_mul_ι`. In
`berezin_reverse_mapSemilinear_pairConj` the sign `(-1) ^ (2n).choose 2` of reversal cancels the
sign `(-1) ^ n` of the pair exchange, `n = card κ`.

Searched (pin `d13f23b7`): `RingTheory/Nilpotent/Exp.lean` has no `Commute (exp a) b` (only
`Module.End.commute_exp_left_of_commute`, for intertwiners); `LinearAlgebra/CliffordAlgebra/*` and
`LinearAlgebra/ExteriorAlgebra/*` have no `reverse` of powers, of exponentials or of `map`;
`Order/Hom/Lex.lean` supplies `Prod.Lex.sumLexProdLexDistrib`.
-/

@[expose] public section

open Module Matrix

namespace IsNilpotent

/-- The nilpotent exponential of an element commutes with everything the element commutes with. -/
theorem commute_exp_left {A : Type*} [Ring A] [Module ℚ A] {a b : A} (h : Commute a b) :
    Commute (exp a) b := by
  rw [exp]
  exact Commute.sum_left _ _ _ fun i _ ↦ (h.pow_left i).smul_left _

end IsNilpotent

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- Grade reversal commutes with powers. -/
theorem reverse_pow (x : CliffordAlgebra Q) (n : ℕ) : reverse (x ^ n) = reverse x ^ n := by
  induction n with
  | zero => simp only [pow_zero, reverse.map_one]
  | succ n ih => rw [pow_succ, reverse.map_mul, ih, pow_succ']

/-- Grade reversal commutes with the nilpotent exponential. -/
theorem reverse_exp [Module ℚ (CliffordAlgebra Q)] {x : CliffordAlgebra Q} (hx : IsNilpotent x) :
    reverse (IsNilpotent.exp x) = IsNilpotent.exp (reverse x) := by
  obtain ⟨k, hk⟩ := hx
  have hk' : reverse x ^ k = 0 := by rw [← reverse_pow, hk, map_zero]
  simp only [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum hk', map_sum, map_rat_smul,
    reverse_pow]

end CliffordAlgebra

namespace ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Berezin integration is invariant under an order-preserving reindexing of the basis. -/
theorem berezin_reindex {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (b : Basis I R M) (e : I ≃o J) : berezin (b.reindex e.toEquiv) = berezin b := by
  refine b.ExteriorAlgebra.ext fun s ↦ ?_
  by_cases hs : s = Finset.univ
  · subst hs
    have h : b ∘ monoEquivOfFin I rfl = b.reindex e.toEquiv ∘ (monoEquivOfFin I rfl).trans e := by
      ext
      simp only [Function.comp_apply, Basis.coe_reindex, OrderIso.coe_symm_toEquiv,
        OrderIso.coe_trans, OrderIso.symm_apply_apply]
    rw [berezin_basis_univ, basis_univ_eq_ιMulti b (monoEquivOfFin I rfl), h,
      berezin_ιMulti_comp, Basis.det_self]
  · rw [berezin_basis_of_ne b hs]
    refine berezin_eq_zero_of_mem_exteriorPower _ (n := s.card) ?_ ?_
    · rw [basis_apply_ofCard b rfl, ιMulti_family]
      exact ιMulti_range R _ ⟨_, rfl⟩
    · rw [← Fintype.card_congr e.toEquiv]
      exact fun h ↦ hs (Finset.eq_univ_of_card s h)

/-- Elements of degree two are central. -/
theorem mem_center_of_mem_exteriorPower_two {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^2 M) :
    x ∈ Subalgebra.center R (ExteriorAlgebra R M) := by
  have : ⋀[R]^2 M ≤ Subalgebra.toSubmodule (Subalgebra.center R (ExteriorAlgebra R M)) := by
    change LinearMap.range (ι R) ^ 2 ≤ _
    rw [pow_two, Submodule.mul_le]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ι_mul_ι_mem_center a b
  exact this hx

/-- In finite rank, homogeneous elements of positive degree are nilpotent. -/
theorem isNilpotent_of_mem_exteriorPower {I : Type*} [Finite I] [LinearOrder I]
    (b : Basis I R M) {n : ℕ} (hn : n ≠ 0) {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) :
    IsNilpotent x := by
  have := Fintype.ofFinite I
  exact ⟨Fintype.card I + 1, eq_zero_of_mem_exteriorPower b (SetLike.pow_mem_graded _ hx)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)))⟩

/-- Linear substitution commutes with grade reversal. -/
theorem map_reverse {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (x : ExteriorAlgebra R M) :
    map f (CliffordAlgebra.reverse x) = CliffordAlgebra.reverse (map f x) := by
  simpa only [mapSemilinear_eq_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
    mapSemilinear_reverse f x

end General

variable {R : Type*} [CommRing R]

section Gaussian

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- The quadratic form `-ψ̄ D ψ = -∑ᵢⱼ Dᵢⱼ ψ̄ᵢ ψⱼ` in the generators `ψᵢ = e (i, 0)` and
`ψ̄ᵢ = e (i, 1)` of `κ ×ₗ Fin 2 → R`. -/
noncomputable def gaussianForm (D : Matrix κ κ R) : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
  -∑ i, ∑ j, D i j • (ι R (Pi.single (toLex (i, 1)) 1 : κ ×ₗ Fin 2 → R) *
    ι R (Pi.single (toLex (j, 0)) 1 : κ ×ₗ Fin 2 → R))

/-- The Gaussian integral `∫ exp (-ψ̄ D ψ) = det D`. -/
theorem berezin_exp_gaussianForm [Algebra ℚ R] (D : Matrix κ κ R) :
    berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm D)) = D.det := by
  simpa only [gaussianForm, Pi.basisFun_apply] using
    berezin_exp_gaussian_self (Pi.basisFun R (κ ×ₗ Fin 2)) D

/-- `∫ exp (-ψ̄ A ψ) ζ₁ ⋯ ζₖ`. -/
noncomputable def gaussianMoment [Algebra ℚ R] (A : Matrix κ κ R) (l : List (κ ×ₗ Fin 2 → R)) :
    R :=
  berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm A) * (l.map (ι R)).prod)

/-- The quadratic form has degree two. -/
theorem gaussianForm_mem_exteriorPower (D : Matrix κ κ R) :
    gaussianForm D ∈ ⋀[R]^2 (κ ×ₗ Fin 2 → R) :=
  neg_mem <| Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
    Submodule.smul_mem _ _ (ι_mul_ι_mem_exteriorPower _ _)

/-- The quadratic form row by row, after a linear change of generators. -/
theorem map_gaussianForm {N : Type*} [AddCommGroup N] [Module R N]
    (f : (κ ×ₗ Fin 2 → R) →ₗ[R] N) (D : Matrix κ κ R) :
    map f (gaussianForm D) =
      -∑ i, ι R (f (Pi.single (toLex (i, 1)) 1)) *
        ι R (f (∑ j, D i j • Pi.single (toLex (j, 0)) 1)) := by
  simp only [gaussianForm, map_neg, map_sum, map_smul, map_mul, map_apply_ι, Finset.mul_sum,
    Algebra.mul_smul_comm]

/-- The quadratic form row by row. -/
theorem gaussianForm_eq_sum (D : Matrix κ κ R) :
    gaussianForm D =
      -∑ i, ι R (Pi.single (toLex (i, 1)) 1 : κ ×ₗ Fin 2 → R) *
        ι R (∑ j, D i j • Pi.single (toLex (j, 0)) 1 : κ ×ₗ Fin 2 → R) := by
  simp only [gaussianForm, map_sum, map_smul, Finset.mul_sum, Algebra.mul_smul_comm]

/-- Each Gaussian moment is a polynomial in the entries of the matrix, hence continuous. -/
theorem continuous_gaussianMoment [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R]
    (l : List (κ ×ₗ Fin 2 → R)) :
    Continuous fun A : Matrix κ κ R ↦ gaussianMoment A l := by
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
  have hexp (A : Matrix κ κ R) : gaussianMoment A l = ∑ j ∈ Finset.range N,
      algebraMap ℚ R (j.factorial : ℚ)⁻¹ * berezin b (gaussianForm A ^ j * (l.map (ι R)).prod) := by
    rw [gaussianMoment, IsNilpotent.exp_eq_sum (hpow A), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, map_rat_smul, Algebra.smul_def]
  simp only [hexp]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (key j _)

section Star

variable [StarRing R]

omit [Fintype κ] in
/-- Conjugate the coefficients and exchange `ψᵢ ↔ ψ̄ᵢ`. -/
def pairConj : (κ ×ₗ Fin 2 → R) →ₛₗ[starRingEnd R] (κ ×ₗ Fin 2 → R) where
  toFun v q := star (v (toLex ((ofLex q).1, Fin.rev (ofLex q).2)))
  map_add' _ _ := by ext; simp only [Pi.add_apply, star_add]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, star_mul', starRingEnd_apply]

omit [Fintype κ] in
theorem pairConj_single (q : κ ×ₗ Fin 2) (r : R) :
    pairConj (Pi.single q r) = Pi.single (toLex ((ofLex q).1, Fin.rev (ofLex q).2)) (star r) := by
  ext p
  simp only [pairConj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, apply_ite star,
    star_zero]
  obtain ⟨⟨a, i⟩, rfl⟩ := toLex.surjective p
  obtain ⟨⟨b, j⟩, rfl⟩ := toLex.surjective q
  have h : j = i.rev ↔ i = j.rev := eq_comm.trans Fin.rev_eq_iff
  simp only [ofLex_toLex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, eq_comm, h]

/-- The reflection conjugate-transposes the matrix of a quadratic form. -/
theorem reverse_mapSemilinear_gaussianForm (B : Matrix κ κ R) :
    CliffordAlgebra.reverse (mapSemilinear pairConj (gaussianForm B)) = gaussianForm Bᴴ := by
  simp only [gaussianForm, map_neg, map_sum, map_mul, mapSemilinear_smul, mapSemilinear_ι,
    map_smul, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, pairConj_single,
    ofLex_toLex, star_one, starRingEnd_apply, conjTranspose_apply]
  rw [Finset.sum_comm]
  rfl

/-- The reflection `ξ ↦ reverse (pairConj ξ)` conjugates the Berezin integral: the sign of
reversal cancels the sign of the pair exchange `ψᵢ ↔ ψ̄ᵢ`. -/
theorem berezin_reverse_mapSemilinear_pairConj (ξ : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (CliffordAlgebra.reverse (mapSemilinear pairConj ξ)) =
      star (berezin (Pi.basisFun R (κ ×ₗ Fin 2)) ξ) := by
  set σ : Equiv.Perm (κ ×ₗ Fin 2) := toLex.permCongr (Equiv.prodCongrRight fun _ ↦ Fin.revPerm)
  have hσ : pairConj ∘ Pi.basisFun R (κ ×ₗ Fin 2) = Pi.basisFun R (κ ×ₗ Fin 2) ∘ σ := by
    ext q : 1
    obtain ⟨⟨a, i⟩, rfl⟩ := toLex.surjective q
    simp only [Function.comp_apply, Pi.basisFun_apply, pairConj_single, ofLex_toLex, star_one,
      Equiv.permCongr_apply, toLex_symm_eq, Equiv.prodCongrRight_apply, Fin.revPerm_apply, σ]
  have hrev : (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  have hsign : Equiv.Perm.sign σ = (-1) ^ Fintype.card κ := by
    simp only [hrev, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight,
      Equiv.Perm.sign_swap', zero_ne_one, ↓reduceIte, Finset.prod_const, Finset.card_univ, σ]
  have heven (n : ℕ) : Even ((n * 2).choose 2 + n) := by
    induction n with
    | zero => simp only [zero_mul, Nat.choose_zero_succ, add_zero, Even.zero]
    | succ m ih =>
      obtain ⟨r, hr⟩ := ih
      have h : ((m + 1) * 2).choose 2 = (m * 2).choose 2 + m * 2 + (m * 2 + 1) := by
        rw [show (m + 1) * 2 = m * 2 + 1 + 1 by ring, Nat.choose_succ_succ, Nat.choose_one_right,
          Nat.choose_succ_succ, Nat.choose_one_right]
        ring
      exact ⟨r + 2 * m + 1, by omega⟩
  rw [berezin_reverse_mapSemilinear, hσ, AlternatingMap.map_perm, Basis.det_self, hsign,
    starRingEnd_apply, Units.smul_def]
  simp only [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]
  rw [zsmul_eq_mul, mul_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add, (heven _).neg_one_pow, one_mul]

end Star

end Gaussian

section Blocks

variable {α β γ : Type*}

/-- Extension by zero to the `inl` block: `(inl a, c) ↦ x (a, c)` and `(inr b, c) ↦ 0`. -/
def inlBlock : (α ×ₗ γ → R) →ₗ[R] ((α ⊕ₗ β) ×ₗ γ → R) where
  toFun x p := Sum.elim (fun a ↦ x (toLex (a, (ofLex p).2))) 0 (ofLex (ofLex p).1)
  map_add' x y := by
    ext p
    cases h : ofLex (ofLex p).1 <;>
      simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, h, add_zero]
  map_smul' r x := by
    ext p
    cases h : ofLex (ofLex p).1 <;> simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, RingHom.id_apply, h, mul_zero]

/-- Extension by zero to the `inr` block: `(inl a, c) ↦ 0` and `(inr b, c) ↦ x (b, c)`. -/
def inrBlock : (β ×ₗ γ → R) →ₗ[R] ((α ⊕ₗ β) ×ₗ γ → R) where
  toFun x p := Sum.elim 0 (fun b ↦ x (toLex (b, (ofLex p).2))) (ofLex (ofLex p).1)
  map_add' x y := by
    ext p
    cases h : ofLex (ofLex p).1 <;>
      simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, h, add_zero]
  map_smul' r x := by
    ext p
    cases h : ofLex (ofLex p).1 <;> simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, RingHom.id_apply, h, mul_zero]

@[simp]
theorem inlBlock_apply_inl (x : α ×ₗ γ → R) (a : α) (c : γ) :
    inlBlock (β := β) x (toLex (toLex (Sum.inl a), c)) = x (toLex (a, c)) :=
  rfl

@[simp]
theorem inlBlock_apply_inr (x : α ×ₗ γ → R) (b : β) (c : γ) :
    inlBlock x (toLex (toLex (Sum.inr b), c)) = 0 :=
  rfl

@[simp]
theorem inrBlock_apply_inl (x : β ×ₗ γ → R) (a : α) (c : γ) :
    inrBlock x (toLex (toLex (Sum.inl a), c)) = 0 :=
  rfl

@[simp]
theorem inrBlock_apply_inr (x : β ×ₗ γ → R) (b : β) (c : γ) :
    inrBlock (α := α) x (toLex (toLex (Sum.inr b), c)) = x (toLex (b, c)) :=
  rfl

variable [LinearOrder α] [LinearOrder β] [LinearOrder γ]

theorem inlBlock_single (q : α ×ₗ γ) (r : R) :
    inlBlock (β := β) (Pi.single q r) =
      Pi.single (toLex (toLex (Sum.inl (ofLex q).1), (ofLex q).2)) r := by
  obtain ⟨⟨a', c'⟩, rfl⟩ := toLex.surjective q
  ext p
  obtain ⟨⟨s, c⟩, rfl⟩ := toLex.surjective p
  obtain ⟨a | b, rfl⟩ := toLex.surjective s <;> simp only [inlBlock_apply_inl, inlBlock_apply_inr,
    Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ofLex_toLex, Sum.inl.injEq,
    reduceCtorEq, false_and, ↓reduceIte]

theorem inrBlock_single (q : β ×ₗ γ) (r : R) :
    inrBlock (α := α) (Pi.single q r) =
      Pi.single (toLex (toLex (Sum.inr (ofLex q).1), (ofLex q).2)) r := by
  obtain ⟨⟨b', c'⟩, rfl⟩ := toLex.surjective q
  ext p
  obtain ⟨⟨s, c⟩, rfl⟩ := toLex.surjective p
  obtain ⟨a | b, rfl⟩ := toLex.surjective s <;> simp only [inrBlock_apply_inl, inrBlock_apply_inr,
    Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ofLex_toLex, Sum.inr.injEq,
    reduceCtorEq, false_and, ↓reduceIte]

end Blocks

section Reflection

variable [StarRing R] {K : Type*}

/-- Crossing modes: `ζ_{inl i} = ∑ₖ (v i k)⋆ ψₖ`, `ζ_{inr j} = ∑ₖ (w j k) ψ̄ₖ`. -/
def crossMode {ι ι' : Type*} (v : ι → K → R) (w : ι' → K → R) (m : ι ⊕ₗ ι') : K ×ₗ Fin 2 → R :=
  Sum.elim (fun i q ↦ if (ofLex q).2 = 0 then star (v i (ofLex q).1) else 0)
    (fun j q ↦ if (ofLex q).2 = 1 then w j (ofLex q).1 else 0) (ofLex m)

variable [Fintype K] [LinearOrder K]

/-- The quadratic form of the block matrix is the upper copy of `gaussianForm A`, the lower copy
of `gaussianForm Bᴴ` and the crossing pairs `c m • ι (inlBlock (pairConj ζₘ)) * ι (inrBlock ζₘ)`,
`ζₘ = crossMode v w m`. -/
theorem gaussianForm_fromBlocks {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix K K R)
    (v : I → K → R) (cv : I → R) (w : J → K → R) (cw : J → R) :
    gaussianForm (reindex toLex toLex (fromBlocks Bᴴ (-∑ i, cv i • vecMulVec (v i) (star (v i)))
      (∑ j, cw j • vecMulVec (w j) (star (w j))) A)) =
      map inrBlock (gaussianForm A) + map inlBlock (gaussianForm Bᴴ) +
        ∑ m, Sum.elim cv cw (ofLex m) •
          (ι R (inlBlock (pairConj (crossMode v w m))) * ι R (inrBlock (crossMode v w m))) := by
  set D := reindex toLex toLex (fromBlocks Bᴴ (-∑ i, cv i • vecMulVec (v i) (star (v i)))
      (∑ j, cw j • vecMulVec (w j) (star (w j))) A) with hD
  -- `gaussianForm_eq_sum`, restated with the decidable equality of `K ⊕ₗ K` built from `K`
  have hG : gaussianForm D =
      -∑ i, ι R (Pi.single (toLex (i, 1)) 1 : (K ⊕ₗ K) ×ₗ Fin 2 → R) *
        ι R (∑ j, D i j • Pi.single (toLex (j, 0)) 1 : (K ⊕ₗ K) ×ₗ Fin 2 → R) :=
    gaussianForm_eq_sum D
  have hrowL (k : K) : (∑ j, D (toLex (Sum.inl k)) j • Pi.single (toLex (j, 0)) 1 :
      (K ⊕ₗ K) ×ₗ Fin 2 → R) = inlBlock (∑ l, Bᴴ k l • Pi.single (toLex (l, 0)) 1) -
        ∑ i, (cv i * v i k) • inrBlock (crossMode v w (toLex (Sum.inl i))) := by
    ext p
    obtain ⟨⟨s, c⟩, rfl⟩ := toLex.surjective p
    obtain ⟨l | l, rfl⟩ := toLex.surjective s <;> fin_cases c <;>
      simp only [reindex_apply, toLex_symm_eq, submatrix_apply, ofLex_toLex, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true, and_false, one_ne_zero, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, conjTranspose_apply, map_sum, map_smul, crossMode,
        Sum.elim_inl, Pi.sub_apply, inlBlock_apply_inl, inlBlock_apply_inr, inrBlock_apply_inl,
        inrBlock_apply_inr, Finset.sum_const_zero, sub_zero, sub_self, zero_sub, Matrix.neg_apply,
        Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, mul_assoc, D]
  have hrowU (k : K) : (∑ j, D (toLex (Sum.inr k)) j • Pi.single (toLex (j, 0)) 1 :
      (K ⊕ₗ K) ×ₗ Fin 2 → R) = inrBlock (∑ l, A k l • Pi.single (toLex (l, 0)) 1) +
        ∑ j, (cw j * w j k) • inlBlock (pairConj (crossMode v w (toLex (Sum.inr j)))) := by
    ext p
    obtain ⟨⟨s, c⟩, rfl⟩ := toLex.surjective p
    obtain ⟨l | l, rfl⟩ := toLex.surjective s <;> fin_cases c <;>
      simp only [reindex_apply, toLex_symm_eq, submatrix_apply, ofLex_toLex, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true, and_false, one_ne_zero, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.sum_apply, Matrix.smul_apply,
        vecMulVec_apply, Pi.star_apply, map_sum, map_smul, pairConj, crossMode, Sum.elim_inr,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, inrBlock_apply_inl, inrBlock_apply_inr,
        inlBlock_apply_inl, inlBlock_apply_inr, Finset.sum_const_zero, Fin.rev_zero,
        Fin.reduceLast, Fin.reduceRev, zero_ne_one, star_zero, mul_assoc, zero_add, add_zero, D]
  have hcrossL (i : I) : inlBlock (β := K) (pairConj (crossMode v w (toLex (Sum.inl i)))) =
      ∑ k, v i k • Pi.single (toLex (toLex (Sum.inl k), 1)) 1 := by
    ext p
    obtain ⟨⟨s, c⟩, rfl⟩ := toLex.surjective p
    obtain ⟨l | l, rfl⟩ := toLex.surjective s <;> fin_cases c <;>
      simp only [pairConj, crossMode, Fin.isValue, ofLex_toLex, Sum.elim_inl, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.zero_eta, Fin.mk_one, inlBlock_apply_inl, inlBlock_apply_inr,
        Fin.rev_zero, Fin.reduceLast, Fin.reduceRev, one_ne_zero, zero_ne_one, ↓reduceIte,
        star_zero, star_star, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, and_true,
        and_false, and_self, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, Finset.sum_const_zero]
  have hcrossU (j : J) : inrBlock (α := K) (crossMode v w (toLex (Sum.inr j))) =
      ∑ k, w j k • Pi.single (toLex (toLex (Sum.inr k), 1)) 1 := by
    ext p
    obtain ⟨⟨s, c⟩, rfl⟩ := toLex.surjective p
    obtain ⟨l | l, rfl⟩ := toLex.surjective s <;> fin_cases c <;>
      simp only [crossMode, Fin.isValue, ofLex_toLex, Sum.elim_inr, Fin.zero_eta, Fin.mk_one,
        inrBlock_apply_inl, inrBlock_apply_inr, zero_ne_one, ↓reduceIte, Finset.sum_apply,
        Pi.smul_apply, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
        Sum.inr.injEq, reduceCtorEq, and_true, and_false, and_self, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero]
  have key (eL eU xL xU : K → (K ⊕ₗ K) ×ₗ Fin 2 → R) (a : I → (K ⊕ₗ K) ×ₗ Fin 2 → R)
      (b : J → (K ⊕ₗ K) ×ₗ Fin 2 → R) :
      -(∑ k, ι R (eL k) * ι R (xL k - ∑ i, (cv i * v i k) • a i) +
        ∑ k, ι R (eU k) * ι R (xU k + ∑ j, (cw j * w j k) • b j)) =
      -∑ k, ι R (eU k) * ι R (xU k) + -∑ k, ι R (eL k) * ι R (xL k) +
        (∑ i, cv i • (ι R (∑ k, v i k • eL k) * ι R (a i)) +
          ∑ j, cw j • (ι R (b j) * ι R (∑ k, w j k • eU k))) := by
    have h1 : ∑ i, cv i • (ι R (∑ k, v i k • eL k) * ι R (a i)) =
        ∑ k, ι R (eL k) * ι R (∑ i, (cv i * v i k) • a i) := by
      simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    have h2 : ∑ j, cw j • (ι R (b j) * ι R (∑ k, w j k • eU k)) =
        -∑ k, ι R (eU k) * ι R (∑ j, (cw j * w j k) • b j) := by
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul,
        ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eq_neg_of_add_eq_zero_left (ι_add_mul_swap (b j) (eU k)), smul_neg]
    rw [h1, h2]
    simp only [map_sub, map_add, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    abel
  have hsplit (f : K ⊕ₗ K → ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)) :
      ∑ i, f i = ∑ k, f (toLex (Sum.inl k)) + ∑ k, f (toLex (Sum.inr k)) := by
    rw [← toLex.sum_comp, Fintype.sum_sum_type]
  have hsplit' (f : I ⊕ₗ J → ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)) :
      ∑ m, f m = ∑ i, f (toLex (Sum.inl i)) + ∑ j, f (toLex (Sum.inr j)) := by
    rw [← toLex.sum_comp, Fintype.sum_sum_type]
  rw [hG, map_gaussianForm, map_gaussianForm, hsplit, hsplit']
  simp only [hrowL, hrowU, hcrossL, hcrossU, inlBlock_single, inrBlock_single, ofLex_toLex,
    Sum.elim_inl, Sum.elim_inr]
  exact key (fun k ↦ Pi.single (toLex (toLex (Sum.inl k), 1)) 1)
    (fun k ↦ Pi.single (toLex (toLex (Sum.inr k), 1)) 1)
    (fun k ↦ inlBlock (∑ l, Bᴴ k l • Pi.single (toLex (l, 0)) 1))
    (fun k ↦ inrBlock (∑ l, A k l • Pi.single (toLex (l, 0)) 1))
    (fun i ↦ inrBlock (crossMode v w (toLex (Sum.inl i))))
    (fun j ↦ inlBlock (pairConj (crossMode v w (toLex (Sum.inr j)))))

/-- **Reflected Berezin–Fubini.** The reflected lower copy of `ξ'` times the upper copy of `ξ`
integrates to `(∫ ξ')⋆ ∫ ξ`. -/
theorem berezin_map_inlBlock_mul_map_inrBlock (ξ' ξ : ExteriorAlgebra R (K ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R ((K ⊕ₗ K) ×ₗ Fin 2))
        (map inlBlock (CliffordAlgebra.reverse (mapSemilinear pairConj ξ')) * map inrBlock ξ) =
      star (berezin (Pi.basisFun R (K ×ₗ Fin 2)) ξ') * berezin (Pi.basisFun R (K ×ₗ Fin 2)) ξ := by
  rw [← berezin_reindex (Pi.basisFun R ((K ⊕ₗ K) ×ₗ Fin 2))
    (Prod.Lex.sumLexProdLexDistrib K K (Fin 2))]
  refine berezin_map_mul_map_eq_star_mul _ (Pi.basisFun R (K ×ₗ Fin 2))
    (Pi.basisFun R (K ×ₗ Fin 2)) (fun i ↦ ?_) (fun j ↦ ?_)
    berezin_reverse_mapSemilinear_pairConj ξ' ξ
  · obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective i
    simp only [Pi.basisFun_apply, inrBlock_single, ofLex_toLex, Basis.coe_reindex,
      OrderIso.coe_symm_toEquiv, Function.comp_apply]
    rfl
  · obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective j
    simp only [Pi.basisFun_apply, inlBlock_single, ofLex_toLex, Basis.coe_reindex,
      OrderIso.coe_symm_toEquiv, Function.comp_apply]
    rfl

end Reflection

section Main

variable [StarRing R] [Algebra ℚ R]
variable {K ι ι' : Type*} [Fintype K] [LinearOrder K] [Fintype ι] [LinearOrder ι] [Fintype ι']
  [LinearOrder ι']

/-- **Grassmann reflection positivity of block determinants.** The determinant of
`[[Bᴴ, -∑ᵢ cv i • v i (v i)ᴴ], [∑ⱼ cw j • w j (w j)ᴴ, A]]` is the sum over the subsets `t` of the
modes of `∏_{m ∈ t} c m` times `(gaussianMoment B ζₜ)⋆ * gaussianMoment A ζₜ`, where `ζₜ` lists the
crossing modes of `t` in increasing order. -/
theorem det_fromBlocks_eq_sum_star_mul (A B : Matrix K K R) (v : ι → K → R) (cv : ι → R)
    (w : ι' → K → R) (cw : ι' → R) :
    (fromBlocks Bᴴ (-∑ i, cv i • vecMulVec (v i) (star (v i)))
      (∑ j, cw j • vecMulVec (w j) (star (w j))) A).det =
      ∑ t : Finset (ι ⊕ₗ ι'), (∏ m ∈ t, Sum.elim cv cw (ofLex m)) *
        star (gaussianMoment B (t.sort.map (crossMode v w))) *
          gaussianMoment A (t.sort.map (crossMode v w)) := by
  set bH := Pi.basisFun R (K ×ₗ Fin 2)
  set bF := Pi.basisFun R ((K ⊕ₗ K) ×ₗ Fin 2)
  refine (det_reindex_self toLex _).symm.trans ((berezin_exp_gaussianForm _).symm.trans ?_)
  rw [gaussianForm_fromBlocks]
  have h2 (D : Matrix K K R) (f : (K ×ₗ Fin 2 → R) →ₗ[R] ((K ⊕ₗ K) ×ₗ Fin 2 → R)) :
      map f (gaussianForm D) ∈ ⋀[R]^2 ((K ⊕ₗ K) ×ₗ Fin 2 → R) := by
    rw [map_gaussianForm]
    exact neg_mem (Submodule.sum_mem _ fun _ _ ↦ ι_mul_ι_mem_exteriorPower _ _)
  have hC2 : (∑ m, Sum.elim cv cw (ofLex m) •
      (ExteriorAlgebra.ι R (inlBlock (pairConj (crossMode v w m))) *
        ExteriorAlgebra.ι R (inrBlock (crossMode v w m)))) ∈
      ⋀[R]^2 ((K ⊕ₗ K) ×ₗ Fin 2 → R) :=
    Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (ι_mul_ι_mem_exteriorPower _ _)
  have hcen {x : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)}
      (hx : x ∈ ⋀[R]^2 ((K ⊕ₗ K) ×ₗ Fin 2 → R)) (y) : Commute x y :=
    ((Subalgebra.mem_center_iff.1 (mem_center_of_mem_exteriorPower_two hx)) y).symm
  have hnil {x : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)}
      (hx : x ∈ ⋀[R]^2 ((K ⊕ₗ K) ×ₗ Fin 2 → R)) : IsNilpotent x :=
    isNilpotent_of_mem_exteriorPower bF two_ne_zero hx
  have hA : IsNilpotent (gaussianForm A) :=
    isNilpotent_of_mem_exteriorPower bH two_ne_zero (gaussianForm_mem_exteriorPower A)
  have hB : IsNilpotent (gaussianForm B) :=
    isNilpotent_of_mem_exteriorPower bH two_ne_zero (gaussianForm_mem_exteriorPower B)
  rw [IsNilpotent.exp_add_of_commute (hcen (Submodule.add_mem _ (h2 A _) (h2 Bᴴ _)) _)
      (hnil (Submodule.add_mem _ (h2 A _) (h2 Bᴴ _))) (hnil hC2),
    IsNilpotent.exp_add_of_commute (hcen (h2 A _) _) (hnil (h2 A _)) (hnil (h2 Bᴴ _))]
  have hcA (y : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)) :
      Commute (map inrBlock (IsNilpotent.exp (gaussianForm A))) y := by
    rw [IsNilpotent.map_exp hA]
    exact IsNilpotent.commute_exp_left (hcen (h2 A _) y)
  have hEB : IsNilpotent.exp (map (inlBlock (β := K)) (gaussianForm Bᴴ)) = map inlBlock
      (CliffordAlgebra.reverse (mapSemilinear pairConj (IsNilpotent.exp (gaussianForm B)))) := by
    rw [IsNilpotent.map_exp hB, CliffordAlgebra.reverse_exp (hB.map _),
      reverse_mapSemilinear_gaussianForm, IsNilpotent.map_exp
        (isNilpotent_of_mem_exteriorPower bH two_ne_zero (gaussianForm_mem_exteriorPower Bᴴ))]
  have hcB (y : ExteriorAlgebra R ((K ⊕ₗ K) ×ₗ Fin 2 → R)) : Commute (map inlBlock
      (CliffordAlgebra.reverse (mapSemilinear pairConj (IsNilpotent.exp (gaussianForm B))))) y := by
    rw [← hEB]
    exact IsNilpotent.commute_exp_left (hcen (h2 Bᴴ _) y)
  rw [← IsNilpotent.map_exp hA, hEB, exp_sum_smul_ι_mul_ι, Finset.powerset_univ, Finset.mul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set Z := ((t.sort.map (crossMode v w)).map (ExteriorAlgebra.ι R)).prod with hZ
  have hPa : (t.sort.map fun m ↦
      ExteriorAlgebra.ι R (inlBlock (β := K) (pairConj (crossMode v w m)))).prod =
      map inlBlock (mapSemilinear pairConj Z) := by
    simp only [hZ, List.map_map, Function.comp_def, map_list_prod, mapSemilinear_ι, map_apply_ι]
  have hPb : (t.sort.map fun m ↦ ExteriorAlgebra.ι R (inrBlock (α := K) (crossMode v w m))).prod =
      map inrBlock Z := by
    simp only [hZ, List.map_map, Function.comp_def, map_list_prod, map_apply_ι]
  have key : berezin bF (map inrBlock (IsNilpotent.exp (gaussianForm A)) *
      map inlBlock (CliffordAlgebra.reverse
        (mapSemilinear pairConj (IsNilpotent.exp (gaussianForm B)))) *
      (map inlBlock (CliffordAlgebra.reverse (mapSemilinear pairConj Z)) * map inrBlock Z)) =
      star (gaussianMoment B (t.sort.map (crossMode v w))) *
        gaussianMoment A (t.sort.map (crossMode v w)) := by
    rw [mul_assoc, (hcB _).left_comm, (hcA _).left_comm, (hcA _).left_comm, ← mul_assoc]
    have h := berezin_map_inlBlock_mul_map_inrBlock (IsNilpotent.exp (gaussianForm B) * Z)
      (IsNilpotent.exp (gaussianForm A) * Z)
    simp only [map_mul, CliffordAlgebra.reverse.map_mul] at h
    exact h
  rw [hPa, hPb, ← map_reverse, mul_smul_comm, map_smul, smul_eq_mul, key, mul_assoc]

end Main

end ExteriorAlgebra
