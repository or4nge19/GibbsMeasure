/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product

/-!
# The partial Berezin integral

Let `b : Basis I R P` be an ordered finite basis of the module `P` of integration generators and
let `N` be any module of external generators. The Grassmann algebra of `P × N` is the graded
tensor product of those of `P` and `N` (Mathlib's `ExteriorAlgebra.prodEquivTensor`): every
element is a sum of products `map inl a * map inr c`. The **partial Berezin integral**
`berezinPartial b : ExteriorAlgebra R (P × N) →ₗ[R] ExteriorAlgebra R N` integrates out the
generators of `P`: `∫_P (map inl a * map inr c) = (∫ a) • c`
(`berezinPartial_map_inl_mul_map_inr`). The integration generators stand to the left of the
external ones; no basis of `N` is needed, and the result is an element of the Grassmann algebra of
the external generators.

## Main results

* `linearMap_ext_map_inl_mul_map_inr`: linear maps out of `ExteriorAlgebra R (P × N)` are
  determined by their values on the products `map inl a * map inr c`.
* `berezinPartial_map_inl`: on integrands without external generators it is `berezin`;
  `berezin_berezinPartial`: Berezin–Fubini, `∫_N ∫_P x = ∫_{P × N} x` for the basis of `P × N`
  listing the generators of `P` first.
* `berezinPartial_mul_map_inr`: `∫_P (x * c) = (∫_P x) * c` for external `c`;
  `berezinPartial_map_inr_mul`: `∫_P (c * x) = involute^[card I] c * ∫_P x`, so
  `berezinPartial_map_inr_mul_of_even`: external elements factor out on both sides when the number
  of integration generators is even.
* `berezinPartial_map_prodMap`: a linear substitution `f` of the integration generators multiplies
  the partial integral by `det_b (f ∘ b)`.
* `map_berezinPartial`: naturality in the external generators, `f_* ∫_P x = ∫_P (id × f)_* x`.
* `berezinPartial_map_translate`: translating the integration generators by external generators,
  `p ↦ p + e p` with `e : P →ₗ[R] N`, leaves the partial integral unchanged.

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/ExteriorAlgebra/*`, `TensorProduct/Graded/*`;
`ExteriorAlgebra.prodEquivTensor` is the graded tensor decomposition, and Mathlib has no partial
(algebra-valued) Berezin integral.

## References

* FBM1 (*Chamber fermion locality and local integration*) §5.1: `∫ DW` with other Grassmann
  generators present is `berezinPartial`; "translation by external odd fields preserves the top
  coefficient" is `berezinPartial_map_translate`.
-/

@[expose] public section

open Module Finset TensorProduct

namespace ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An element commutes with a product of `k` generators up to the `k`-th iterate of the grade
involution, on the other side: `x * (m₁ ⋯ mₖ) = (m₁ ⋯ mₖ) * involute^[k] x`. -/
theorem mul_list_prod_map_ι (l : List M) (x : ExteriorAlgebra R M) :
    x * (l.map (ι R)).prod =
      (l.map (ι R)).prod * (CliffordAlgebra.involute : ExteriorAlgebra R M → _)^[l.length] x := by
  induction l generalizing x with
  | nil => simp
  | cons m l ih =>
    have h : x * ι R m = ι R m * CliffordAlgebra.involute x := by
      rw [ι_mul_eq_involute_mul, CliffordAlgebra.involute_involute]
    rw [List.map_cons, List.prod_cons, ← mul_assoc, h, mul_assoc, ih, ← mul_assoc,
      List.length_cons, Function.iterate_succ_apply]

/-- Linear substitution commutes with the iterates of the grade involution. -/
theorem map_involute_iterate {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (k : ℕ)
    (x : ExteriorAlgebra R M) :
    map f ((CliffordAlgebra.involute : ExteriorAlgebra R M → _)^[k] x) =
      (CliffordAlgebra.involute : ExteriorAlgebra R N → _)^[k] (map f x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_involute]

variable {I : Type*} [LinearOrder I] (b : Basis I R M)

/-- The image of a basis monomial `b_S` under a linear map is a product of `#S` generators. -/
theorem exists_map_basis_eq_list_prod {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (S : Finset I) :
    ∃ l : List N, l.length = S.card ∧ map f (b.ExteriorAlgebra S) = (l.map (ι R)).prod := by
  refine ⟨List.ofFn fun k ↦ f (b (S.orderEmbOfFin rfl k)), List.length_ofFn, ?_⟩
  rw [basis_apply_ofCard b rfl, ιMulti_family, map_apply_ιMulti, ιMulti_apply, List.map_ofFn]
  rfl

/-- Two linear maps agreeing on the generators of a basis monomial agree on the monomial. -/
theorem map_basis_congr {N : Type*} [AddCommGroup N] [Module R N] {f g : M →ₗ[R] N}
    {S : Finset I} (h : ∀ j ∈ S, f (b j) = g (b j)) :
    map f (b.ExteriorAlgebra S) = map g (b.ExteriorAlgebra S) := by
  rw [basis_apply_ofCard b rfl, ιMulti_family, map_apply_ιMulti, map_apply_ιMulti]
  congr 1
  funext k
  exact h _ (Finset.orderEmbOfFin_mem _ _ _)

/-- A basis monomial containing `i` is, up to sign, `ψᵢ` times the monomial without `i`. -/
theorem basis_eq_smul_ι_mul_basis_erase {i : I} {S : Finset I} (hi : i ∈ S) :
    b.ExteriorAlgebra S =
      (-1 : R) ^ #{k ∈ S.erase i | k < i} • (ι R (b i) * b.ExteriorAlgebra (S.erase i)) := by
  rw [ι_mul_basis, ite_eq_right (Finset.notMem_erase i S), Finset.insert_erase hi, smul_smul,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

end General

variable {R P N : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]

/-- **Linear maps out of the Grassmann algebra of a product** are determined by their values on
the products `map inl a * map inr c`. -/
theorem linearMap_ext_map_inl_mul_map_inr {X : Type*} [AddCommGroup X] [Module R X]
    {F G : ExteriorAlgebra R (P × N) →ₗ[R] X}
    (h : ∀ a c, F (map (LinearMap.inl R P N) a * map (LinearMap.inr R P N) c) =
      G (map (LinearMap.inl R P N) a * map (LinearMap.inr R P N) c)) : F = G := by
  have key : F ∘ₗ (prodEquivTensor R P N).symm.toLinearMap =
      G ∘ₗ (prodEquivTensor R P N).symm.toLinearMap :=
    GradedTensorProduct.hom_ext _ _ (TensorProduct.ext' fun a c ↦ h a c)
  refine LinearMap.ext fun x ↦ ?_
  simpa using LinearMap.congr_fun key (prodEquivTensor R P N x)

variable {I : Type*} [Fintype I] [LinearOrder I] (b : Basis I R P)

/-- The **partial Berezin integral** over the generators of `P` (ordered basis `b`), with values
in the Grassmann algebra of the external generators `N`: through the graded tensor decomposition
`ExteriorAlgebra R (P × N) ≃ ⋀ P ᵍ⊗ ⋀ N`, it is `a ᵍ⊗ c ↦ (∫ a) • c`. -/
noncomputable def berezinPartial : ExteriorAlgebra R (P × N) →ₗ[R] ExteriorAlgebra R N :=
  TensorProduct.lift ((LinearMap.lsmul R (ExteriorAlgebra R N)).comp (berezin b)) ∘ₗ
    (GradedTensorProduct.of R (fun i : ℕ ↦ ⋀[R]^i P) (fun i : ℕ ↦ ⋀[R]^i N)).symm.toLinearMap ∘ₗ
      (prodEquivTensor R P N).toLinearMap

/-- **The partial integral of a product**: `∫_P (map inl a * map inr c) = (∫ a) • c`. -/
@[simp]
theorem berezinPartial_map_inl_mul_map_inr (a : ExteriorAlgebra R P) (c : ExteriorAlgebra R N) :
    berezinPartial b (map (LinearMap.inl R P N) a * map (LinearMap.inr R P N) c) =
      berezin b a • c := by
  rw [← prodEquivTensor_symm_tmul]
  simp [berezinPartial]

/-- On integrands without external generators the partial integral is the Berezin integral. -/
theorem berezinPartial_map_inl (a : ExteriorAlgebra R P) :
    berezinPartial (N := N) b (map (LinearMap.inl R P N) a) =
      algebraMap R (ExteriorAlgebra R N) (berezin b a) := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    berezinPartial_map_inl_mul_map_inr (N := N) b a 1

/-- **Berezin–Fubini**: integrating out the generators of `P` and then those of `N` is the Berezin
integral for the basis of `P × N` listing the generators of `P` first. -/
theorem berezin_berezinPartial {J : Type*} [Fintype J] [LinearOrder J] (b₂ : Basis J R N)
    (x : ExteriorAlgebra R (P × N)) :
    berezin b₂ (berezinPartial b x) = berezin ((b.prod b₂).reindex toLex) x := by
  have h := linearMap_ext_map_inl_mul_map_inr
    (F := berezin b₂ ∘ₗ berezinPartial b) (G := berezin ((b.prod b₂).reindex toLex)) fun a c ↦ by
      rw [LinearMap.comp_apply, berezinPartial_map_inl_mul_map_inr, map_smul, smul_eq_mul,
        berezin_map_mul_map ((b.prod b₂).reindex toLex) b b₂ (fun i ↦ by simp)
          (fun j ↦ by simp)]
  exact LinearMap.congr_fun h x

/-- External elements factor out on the right: `∫_P (x * c) = (∫_P x) * c`. -/
theorem berezinPartial_mul_map_inr (x : ExteriorAlgebra R (P × N)) (c : ExteriorAlgebra R N) :
    berezinPartial b (x * map (LinearMap.inr R P N) c) = berezinPartial b x * c := by
  have h := linearMap_ext_map_inl_mul_map_inr
    (F := berezinPartial b ∘ₗ LinearMap.mulRight R (map (LinearMap.inr R P N) c))
    (G := LinearMap.mulRight R c ∘ₗ berezinPartial b) fun a c' ↦ by
      rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.comp_apply,
        LinearMap.mulRight_apply, mul_assoc, ← map_mul, berezinPartial_map_inl_mul_map_inr,
        berezinPartial_map_inl_mul_map_inr, smul_mul_assoc]
  exact LinearMap.congr_fun h x

/-- External elements factor out on the left up to the grade involution:
`∫_P (c * x) = involute^[card I] c * ∫_P x`. -/
theorem berezinPartial_map_inr_mul (c : ExteriorAlgebra R N) (x : ExteriorAlgebra R (P × N)) :
    berezinPartial b (map (LinearMap.inr R P N) c * x) =
      (CliffordAlgebra.involute : ExteriorAlgebra R N → _)^[Fintype.card I] c *
        berezinPartial b x := by
  have h := linearMap_ext_map_inl_mul_map_inr
    (F := berezinPartial b ∘ₗ LinearMap.mulLeft R (map (LinearMap.inr R P N) c))
    (G := LinearMap.mulLeft R ((CliffordAlgebra.involute : ExteriorAlgebra R N → _)^[
      Fintype.card I] c) ∘ₗ berezinPartial b) fun a c' ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, berezinPartial_map_inl_mul_map_inr]
      have key : ∀ S, berezinPartial b (map (LinearMap.inr R P N) c *
          (map (LinearMap.inl R P N) (b.ExteriorAlgebra S) * map (LinearMap.inr R P N) c')) =
          berezin b (b.ExteriorAlgebra S) •
            ((CliffordAlgebra.involute : ExteriorAlgebra R N → _)^[Fintype.card I] c * c') := by
        intro S
        obtain ⟨l, hl, hS⟩ := exists_map_basis_eq_list_prod b (LinearMap.inl R P N) S
        rw [← mul_assoc, hS, mul_list_prod_map_ι, mul_assoc, ← hS, ← map_involute_iterate,
          ← map_mul, berezinPartial_map_inl_mul_map_inr, hl]
        by_cases hSu : S = Finset.univ
        · rw [hSu, Finset.card_univ]
        · rw [berezin_basis_of_ne b hSu, zero_smul, zero_smul]
      have hlin : (berezinPartial b ∘ₗ LinearMap.mulLeft R (map (LinearMap.inr R P N) c) ∘ₗ
          LinearMap.mulRight R (map (LinearMap.inr R P N) c') ∘ₗ
            (map (LinearMap.inl R P N)).toLinearMap) =
          (LinearMap.lsmul R (ExteriorAlgebra R N)).flip
            ((CliffordAlgebra.involute : ExteriorAlgebra R N → _)^[Fintype.card I] c * c') ∘ₗ
              berezin b :=
        b.ExteriorAlgebra.ext fun S ↦ by simpa using key S
      have := LinearMap.congr_fun hlin a
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply, LinearMap.flip_apply, LinearMap.lsmul_apply] at this
      rw [this, mul_smul_comm]
  exact LinearMap.congr_fun h x

/-- With an even number of integration generators, external elements factor out on the left:
`∫_P (c * x) = c * ∫_P x`. -/
theorem berezinPartial_map_inr_mul_of_even (hI : Even (Fintype.card I))
    (c : ExteriorAlgebra R N) (x : ExteriorAlgebra R (P × N)) :
    berezinPartial b (map (LinearMap.inr R P N) c * x) = c * berezinPartial b x := by
  rw [berezinPartial_map_inr_mul, CliffordAlgebra.involute_involutive.iterate_even hI, id]

/-- **Linear substitution of the integration generators**: `∫_P (x ∘ f) = det_b (f ∘ b) • ∫_P x`. -/
theorem berezinPartial_map_prodMap (f : P →ₗ[R] P) (x : ExteriorAlgebra R (P × N)) :
    berezinPartial b (map (f.prodMap LinearMap.id) x) = b.det (f ∘ b) • berezinPartial b x := by
  have hl : f.prodMap (LinearMap.id : N →ₗ[R] N) ∘ₗ LinearMap.inl R P N =
      LinearMap.inl R P N ∘ₗ f := LinearMap.ext fun _ ↦ by simp
  have hr : f.prodMap (LinearMap.id : N →ₗ[R] N) ∘ₗ LinearMap.inr R P N = LinearMap.inr R P N :=
    LinearMap.ext fun _ ↦ by simp
  have h := linearMap_ext_map_inl_mul_map_inr
    (F := berezinPartial b ∘ₗ (map (f.prodMap (LinearMap.id : N →ₗ[R] N))).toLinearMap)
    (G := b.det (f ∘ b) • berezinPartial b) fun a c ↦ by
      have ea := DFunLike.congr_fun (map_comp_map (LinearMap.inl R P N)
        (f.prodMap (LinearMap.id : N →ₗ[R] N))) a
      have ec := DFunLike.congr_fun (map_comp_map (LinearMap.inr R P N)
        (f.prodMap (LinearMap.id : N →ₗ[R] N))) c
      rw [hl, ← map_comp_map] at ea
      rw [hr] at ec
      simp only [AlgHom.comp_apply] at ea ec
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ea, ec,
        berezinPartial_map_inl_mul_map_inr, LinearMap.smul_apply,
        berezinPartial_map_inl_mul_map_inr, berezin_map b b f, smul_smul]
  exact LinearMap.congr_fun h x

/-- **Naturality in the external generators**: a linear map `f` of the external generators
commutes with the partial integral, `f_* ∫_P x = ∫_P (id × f)_* x`. -/
theorem map_berezinPartial {N' : Type*} [AddCommGroup N'] [Module R N'] (f : N →ₗ[R] N')
    (x : ExteriorAlgebra R (P × N)) :
    map f (berezinPartial b x) =
      berezinPartial b (map ((LinearMap.id : P →ₗ[R] P).prodMap f) x) := by
  have hl : (LinearMap.id : P →ₗ[R] P).prodMap f ∘ₗ LinearMap.inl R P N = LinearMap.inl R P N' :=
    LinearMap.ext fun _ ↦ by simp
  have hr : (LinearMap.id : P →ₗ[R] P).prodMap f ∘ₗ LinearMap.inr R P N =
      LinearMap.inr R P N' ∘ₗ f := LinearMap.ext fun _ ↦ by simp
  have h := linearMap_ext_map_inl_mul_map_inr
    (F := (map f).toLinearMap ∘ₗ berezinPartial b)
    (G := berezinPartial b ∘ₗ (map ((LinearMap.id : P →ₗ[R] P).prodMap f)).toLinearMap)
    fun a c ↦ by
      have ea := DFunLike.congr_fun (map_comp_map (LinearMap.inl R P N)
        ((LinearMap.id : P →ₗ[R] P).prodMap f)) a
      have ec := DFunLike.congr_fun (map_comp_map (LinearMap.inr R P N)
        ((LinearMap.id : P →ₗ[R] P).prodMap f)) c
      rw [hl] at ea
      rw [hr, ← map_comp_map] at ec
      simp only [AlgHom.comp_apply] at ea ec
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, berezinPartial_map_inl_mul_map_inr,
        map_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ea, ec,
        berezinPartial_map_inl_mul_map_inr]
  exact LinearMap.congr_fun h x

/-! ### Translation by external generators -/

section Translate

/-- Translations compose additively. -/
theorem id_add_inr_comp_fst_add (e₁ e₂ : P →ₗ[R] N) :
    LinearMap.id + LinearMap.inr R P N ∘ₗ (e₁ + e₂) ∘ₗ LinearMap.fst R P N =
      (LinearMap.id + LinearMap.inr R P N ∘ₗ e₁ ∘ₗ LinearMap.fst R P N) ∘ₗ
        (LinearMap.id + LinearMap.inr R P N ∘ₗ e₂ ∘ₗ LinearMap.fst R P N) := by
  ext <;> simp [add_comm]

/-- Translation by a rank-one map supported on one generator. -/
theorem berezinPartial_map_translate_of_eq_zero {i : I} {e : P →ₗ[R] N}
    (he : ∀ j, j ≠ i → e (b j) = 0) (x : ExteriorAlgebra R (P × N)) :
    berezinPartial b (map (LinearMap.id + LinearMap.inr R P N ∘ₗ e ∘ₗ LinearMap.fst R P N) x) =
      berezinPartial b x := by
  set T : P × N →ₗ[R] P × N := LinearMap.id + LinearMap.inr R P N ∘ₗ e ∘ₗ LinearMap.fst R P N
  have hTr : T ∘ₗ LinearMap.inr R P N = LinearMap.inr R P N := LinearMap.ext fun _ ↦ by simp [T]
  have hTl (j : I) : (T ∘ₗ LinearMap.inl R P N) (b j) =
      LinearMap.inl R P N (b j) + LinearMap.inr R P N (e (b j)) := by simp [T]
  have hS' : ∀ S : Finset I, i ∉ S → map (T ∘ₗ LinearMap.inl R P N) (b.ExteriorAlgebra S) =
      map (LinearMap.inl R P N) (b.ExteriorAlgebra S) := fun S hiS ↦
    map_basis_congr b fun j hj ↦ by
      rw [hTl, he j (fun h ↦ hiS (h ▸ hj)), map_zero, add_zero]
  have key : ∀ (S : Finset I) (c : ExteriorAlgebra R N),
      berezinPartial b (map (T ∘ₗ LinearMap.inl R P N) (b.ExteriorAlgebra S) *
        map (LinearMap.inr R P N) c) = berezin b (b.ExteriorAlgebra S) • c := by
    intro S c
    by_cases hiS : i ∈ S
    · have hi' : i ∉ S.erase i := Finset.notMem_erase i S
      have hne : S.erase i ≠ Finset.univ := fun h ↦ hi' (h ▸ Finset.mem_univ i)
      set σ : R := (-1 : R) ^ #{k ∈ S.erase i | k < i}
      have hb : map (T ∘ₗ LinearMap.inl R P N) (b.ExteriorAlgebra S) =
          map (LinearMap.inl R P N) (b.ExteriorAlgebra S) +
            σ • (ι R (LinearMap.inr R P N (e (b i))) *
              map (LinearMap.inl R P N) (b.ExteriorAlgebra (S.erase i))) := by
        rw [basis_eq_smul_ι_mul_basis_erase b hiS]
        simp only [map_smul, map_mul, map_apply_ι, hTl, hS' _ hi', map_add, add_mul, smul_add]
        rfl
      rw [hb, add_mul, map_add, berezinPartial_map_inl_mul_map_inr, smul_mul_assoc, map_smul,
        mul_assoc, ← map_apply_ι (LinearMap.inr R P N) (e (b i)), berezinPartial_map_inr_mul,
        berezinPartial_map_inl_mul_map_inr, berezin_basis_of_ne b hne, zero_smul, mul_zero,
        smul_zero, add_zero]
    · rw [hS' S hiS, berezinPartial_map_inl_mul_map_inr]
  have h := linearMap_ext_map_inl_mul_map_inr
    (F := berezinPartial b ∘ₗ (map T).toLinearMap) (G := berezinPartial b) fun a c ↦ by
      have ea := DFunLike.congr_fun (map_comp_map (LinearMap.inl R P N) T) a
      have ec := DFunLike.congr_fun (map_comp_map (LinearMap.inr R P N) T) c
      rw [hTr] at ec
      simp only [AlgHom.comp_apply] at ea ec
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ea, ec,
        berezinPartial_map_inl_mul_map_inr]
      have hlin : (berezinPartial b ∘ₗ LinearMap.mulRight R (map (LinearMap.inr R P N) c) ∘ₗ
          (map (T ∘ₗ LinearMap.inl R P N)).toLinearMap) =
          (LinearMap.lsmul R (ExteriorAlgebra R N)).flip c ∘ₗ berezin b :=
        b.ExteriorAlgebra.ext fun S ↦ by simpa using key S c
      simpa using LinearMap.congr_fun hlin a
  exact LinearMap.congr_fun h x

/-- **Translation by external generators** leaves the partial integral unchanged: the substitution
`p ↦ p + e p`, `e : P →ₗ[R] N`, of the integration generators by linear combinations of external
generators preserves the top coefficient in the integration generators. -/
theorem berezinPartial_map_translate (e : P →ₗ[R] N) (x : ExteriorAlgebra R (P × N)) :
    berezinPartial b (map (LinearMap.id + LinearMap.inr R P N ∘ₗ e ∘ₗ LinearMap.fst R P N) x) =
      berezinPartial b x := by
  have he : e = ∑ i, (b.coord i).smulRight (e (b i)) :=
    b.ext fun j ↦ by simp [Basis.coord_apply, Finsupp.single_apply]
  suffices H : ∀ s : Finset I, ∀ x : ExteriorAlgebra R (P × N),
      berezinPartial b (map (LinearMap.id + LinearMap.inr R P N ∘ₗ
        (∑ i ∈ s, (b.coord i).smulRight (e (b i))) ∘ₗ LinearMap.fst R P N) x) =
        berezinPartial b x by
    rw [he]
    exact H _ x
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x
    have : (LinearMap.id + LinearMap.inr R P N ∘ₗ (0 : P →ₗ[R] N) ∘ₗ LinearMap.fst R P N) =
        LinearMap.id := by ext <;> simp
    rw [Finset.sum_empty, this, map_id, AlgHom.id_apply]
  | insert a s ha ih =>
    intro x
    rw [Finset.sum_insert ha, id_add_inr_comp_fst_add, ← map_comp_map, AlgHom.comp_apply,
      berezinPartial_map_translate_of_eq_zero b (i := a) (fun j hj ↦ by
        simp [Basis.coord_apply, hj]), ih]

end Translate

end ExteriorAlgebra
