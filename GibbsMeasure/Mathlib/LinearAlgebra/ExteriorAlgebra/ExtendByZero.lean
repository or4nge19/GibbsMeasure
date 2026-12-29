/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ContractionNatural
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MonomialSubstitution
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm

/-!
# The Grassmann algebra along an injection of the generators

An injection `g : I → J` of the indices extends coordinate vectors by zero
(`Function.ExtendByZero.linearMap`), and so maps the Grassmann algebra of `I → R` into that of
`J → R`. It maps a basis monomial `e_S` to a multiple of the basis monomial `e_{g S}`
(`map_extendByZero_basis`), and the Gaussian form of a matrix to the Gaussian form of its
extension by zero along the induced injection of `κ ×ₗ Fin 2`
(`map_extendByZero_gaussianForm`). A signed injection `e_i ↦ c_i e_{g i}` is the extension by
zero after multiplication by `c` (`extendByZero_comp_mulLeft_single`). A substitution of the
generators that restricts to the image commutes with it (`pairMap_comp_extendByZero`; for a
substitution of the spin factor, `pairMap_one_kronecker_comp_extendByZero`). It does not increase
the weighted coefficient norm when every image generator weighs at most its source
(`weightedCoeffNorm_map_extendByZero_le`).

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/ExteriorAlgebra/*`,
`Mathlib/LinearAlgebra/CliffordAlgebra/*`; Mathlib has `ExteriorAlgebra.map` and the ordered basis
`Module.Basis.ExteriorAlgebra`, but no behaviour of the basis under maps of the generators.
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R]

section Basis

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] {g : I → J}

/-- **A map sending each coordinate vector to a multiple of a coordinate vector along an
injection maps a basis monomial to a multiple of a basis monomial**: if
`f (e_i) = c_i e_{g i}` with `g` injective, then `map f e_S = u e_{g S}`. -/
theorem map_basis_of_single (hg : Function.Injective g) {f : (I → R) →ₗ[R] (J → R)} {c : I → R}
    (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1) (S : Finset I) :
    ∃ u : R, map f ((Pi.basisFun R I).ExteriorAlgebra S) =
      u • (Pi.basisFun R J).ExteriorAlgebra (S.map ⟨g, hg⟩) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp [basis_empty]⟩
  | insert k S hk ih =>
    obtain ⟨u, hu⟩ := ih
    have hdisj : Disjoint ({k} : Finset I) S := Finset.disjoint_singleton_left.2 hk
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℤˣ, (Pi.basisFun R I).ExteriorAlgebra {k} *
        (Pi.basisFun R I).ExteriorAlgebra S =
          s₁ • (Pi.basisFun R I).ExteriorAlgebra (({k} : Finset I).disjUnion S hdisj) :=
      ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : ({k} : Finset I).card = _))
        (Set.powersetCard.ofCard (rfl : S.card = S.card)) hdisj⟩
    have hdisj' : Disjoint ({g k} : Finset J) (S.map ⟨g, hg⟩) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_map]
      rintro ⟨k', hk', h⟩
      exact hk (hg h ▸ hk')
    obtain ⟨s₂, hs₂⟩ : ∃ s₂ : ℤˣ, (Pi.basisFun R J).ExteriorAlgebra {g k} *
        (Pi.basisFun R J).ExteriorAlgebra (S.map ⟨g, hg⟩) =
          s₂ • (Pi.basisFun R J).ExteriorAlgebra
            (({g k} : Finset J).disjUnion (S.map ⟨g, hg⟩) hdisj') :=
      ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : ({g k} : Finset J).card = _))
        (Set.powersetCard.ofCard (rfl : (S.map ⟨g, hg⟩).card = _)) hdisj'⟩
    rw [Finset.disjUnion_eq_union, Finset.singleton_union] at hs₁ hs₂
    have hins : (insert k S).map ⟨g, hg⟩ = insert (g k) (S.map ⟨g, hg⟩) := by
      simp [Finset.map_insert]
    refine ⟨((s₁ : ℤ) : R) * c k * u * ((s₂ : ℤ) : R), ?_⟩
    have hs₁' : (Pi.basisFun R I).ExteriorAlgebra (insert k S) =
        ((s₁ : ℤ) : R) • ((Pi.basisFun R I).ExteriorAlgebra {k} *
          (Pi.basisFun R I).ExteriorAlgebra S) := by
      rw [hs₁, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
    rw [hs₁', map_smul, map_mul, hu, ← ι_eq_basis_singleton, map_apply_ι, Pi.basisFun_apply,
      hf k, map_smul, ← Pi.basisFun_apply, ι_eq_basis_singleton, smul_mul_assoc, mul_smul_comm,
      hs₂, Units.smul_def, ← Int.cast_smul_eq_zsmul R, hins]
    simp only [smul_smul]
    ring_nf

/-- **An injection of the generators maps a basis monomial to a multiple of a basis
monomial.** -/
theorem map_extendByZero_basis (hg : Function.Injective g) (S : Finset I) :
    ∃ u : R, map (Function.ExtendByZero.linearMap R R g) ((Pi.basisFun R I).ExteriorAlgebra S) =
      u • (Pi.basisFun R J).ExteriorAlgebra (S.map ⟨g, hg⟩) :=
  map_basis_of_single hg (c := 1) (fun i ↦ by rw [extendByZero_single hg, Pi.one_apply, one_smul])
    S

/-- **Coefficients along a signed injection of the generators**: if `map f e_S = u e_{g S}`, the
coefficient of `map f x` at `g S` is `u` times the coefficient of `x` at `S`. -/
theorem repr_map_of_single (hg : Function.Injective g) {f : (I → R) →ₗ[R] (J → R)} {c : I → R}
    (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1) {S : Finset I} {u : R}
    (hu : map f ((Pi.basisFun R I).ExteriorAlgebra S) =
      u • (Pi.basisFun R J).ExteriorAlgebra (S.map ⟨g, hg⟩)) (x : ExteriorAlgebra R (I → R)) :
    (Pi.basisFun R J).ExteriorAlgebra.repr (map f x) (S.map ⟨g, hg⟩) =
      u * (Pi.basisFun R I).ExteriorAlgebra.repr x S := by
  have h : (Finsupp.lapply (S.map ⟨g, hg⟩)).comp
      ((Pi.basisFun R J).ExteriorAlgebra.repr.toLinearMap.comp (map f).toLinearMap) =
      u • (Finsupp.lapply S).comp (Pi.basisFun R I).ExteriorAlgebra.repr.toLinearMap := by
    refine (Pi.basisFun R I).ExteriorAlgebra.ext fun T ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe, LinearMap.smul_apply, Module.Basis.repr_self, Finsupp.lapply_apply]
    by_cases hT : T = S
    · subst hT
      rw [hu, map_smul, Module.Basis.repr_self]
      simp
    · obtain ⟨v, hv⟩ := map_basis_of_single hg hf T
      have hne : T.map ⟨g, hg⟩ ≠ S.map ⟨g, hg⟩ := fun h ↦ hT (Finset.map_inj.1 h)
      rw [hv, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm hT)]
      simp
  exact LinearMap.congr_fun h x

/-- **Restriction to monomials commutes with a signed injection of the generators** when the
selection predicates correspond, `p' (g S) ↔ p S`. -/
theorem map_coeffRestrict_of_single (hg : Function.Injective g) {f : (I → R) →ₗ[R] (J → R)}
    {c : I → R} (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1)
    {p : Finset I → Prop} [DecidablePred p] {p' : Finset J → Prop} [DecidablePred p']
    (hp : ∀ S, p' (S.map ⟨g, hg⟩) ↔ p S) (x : ExteriorAlgebra R (I → R)) :
    map f (coeffRestrict (Pi.basisFun R I) p x) = coeffRestrict (Pi.basisFun R J) p' (map f x) := by
  have h : (map f).toLinearMap.comp (coeffRestrict (Pi.basisFun R I) p) =
      (coeffRestrict (Pi.basisFun R J) p').comp (map f).toLinearMap := by
    refine (Pi.basisFun R I).ExteriorAlgebra.ext fun T ↦ ?_
    obtain ⟨v, hv⟩ := map_basis_of_single hg hf T
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      coeffRestrict_basis, hv, map_smul]
    by_cases hT : p T
    · simp [hT, hp, hv]
    · simp [hT, hp]
  exact LinearMap.congr_fun h x

end Basis

section Signed

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {g : I → J}

/-- **The signed extension by zero** `e_i ↦ c_i e_{g i}` along an injection `g`: the linear map
`Function.ExtendByZero.linearMap R g ∘ₗ LinearMap.mulLeft R c` of the generators, whose algebra
map is the hypothesis `hf` of `map_basis_of_single`. -/
theorem extendByZero_comp_mulLeft_single (hg : Function.Injective g) (c : I → R) (i : I) :
    (Function.ExtendByZero.linearMap R R g ∘ₗ LinearMap.mulLeft R c) (Pi.single i 1) =
      c i • Pi.single (g i) 1 := by
  have h : c * Pi.single i (1 : R) = Pi.single i (c i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, h, extendByZero_single hg]
  funext j
  by_cases hj : j = g i
  · subst hj
    simp
  · simp [hj]

end Signed

section Gaussian

variable {κ κ' : Type*} {g : κ → κ'}

/-- The injection of `κ ×ₗ Fin 2` induced by an injection of `κ`. -/
def lexMap (g : κ → κ') (q : κ ×ₗ Fin 2) : κ' ×ₗ Fin 2 :=
  toLex (g (ofLex q).1, (ofLex q).2)

theorem lexMap_injective (hg : Function.Injective g) : Function.Injective (lexMap g) := by
  intro q q' h
  have h' := congrArg ofLex h
  simp only [lexMap, ofLex_toLex, Prod.mk.injEq] at h'
  exact ofLex.injective (Prod.ext (hg h'.1) h'.2)

variable [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']

/-- **The Gaussian form of the extension by zero of a matrix**: if `D'` agrees with `D` on the
image of `g` and vanishes elsewhere, the Gaussian form of `D` is mapped to that of `D'`. -/
theorem map_extendByZero_gaussianForm (hg : Function.Injective g) (D : Matrix κ κ R)
    (D' : Matrix κ' κ' R) (hD : ∀ a b, D' (g a) (g b) = D a b)
    (hD' : ∀ a' b', D' a' b' ≠ 0 → a' ∈ Set.range g ∧ b' ∈ Set.range g) :
    map (Function.ExtendByZero.linearMap R R (lexMap g)) (gaussianForm D) = gaussianForm D' := by
  rw [gaussianForm, gaussianForm, map_neg, map_sum]
  congr 1
  have hterm (a b : κ) : map (Function.ExtendByZero.linearMap R R (lexMap g))
      (D a b • (ι R (Pi.single (toLex (a, 1)) 1 : κ ×ₗ Fin 2 → R) *
        ι R (Pi.single (toLex (b, 0)) 1 : κ ×ₗ Fin 2 → R))) =
      D' (g a) (g b) • (ι R (Pi.single (toLex (g a, 1)) 1 : κ' ×ₗ Fin 2 → R) *
        ι R (Pi.single (toLex (g b, 0)) 1 : κ' ×ₗ Fin 2 → R)) := by
    rw [map_smul, map_mul, map_apply_ι, map_apply_ι, extendByZero_single (lexMap_injective hg),
      extendByZero_single (lexMap_injective hg), hD]
    rfl
  simp only [map_sum, hterm]
  rw [← Fintype.sum_of_injective g hg _ _ ?_ fun a ↦ rfl]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact Fintype.sum_of_injective g hg _ _ (fun b' hb' ↦ by
      rw [show D' (g a) b' = 0 from by_contra fun h ↦ hb' (hD' _ _ h).2, zero_smul]) fun b ↦ rfl
  · intro a' ha'
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    rw [show D' a' b' = 0 from by_contra fun h ↦ ha' (hD' _ _ h).1, zero_smul]

/-- **A substitution of the generators commutes with the extension by zero** along an injection
`g` when `(P', Q')` agrees with `(P, Q)` on the image of `g` and maps the generators of that
image into it: `ℓ_{P', Q'} ∘ ext_g = ext_g ∘ ℓ_{P, Q}`. -/
theorem pairMap_comp_extendByZero (hg : Function.Injective g) {P Q : Matrix κ κ R}
    {P' Q' : Matrix κ' κ' R} (hP : ∀ a b, P' (g a) (g b) = P a b)
    (hQ : ∀ a b, Q' (g a) (g b) = Q a b) (hP' : ∀ a' b, a' ∉ Set.range g → P' a' (g b) = 0)
    (hQ' : ∀ a' b, a' ∉ Set.range g → Q' a' (g b) = 0) :
    pairMap P' Q' ∘ₗ Function.ExtendByZero.linearMap R R (lexMap g) =
      Function.ExtendByZero.linearMap R R (lexMap g) ∘ₗ pairMap P Q := by
  have key (M : Matrix κ κ R) (M' : Matrix κ' κ' R) (hM : ∀ a b, M' (g a) (g b) = M a b)
      (hM' : ∀ a' b, a' ∉ Set.range g → M' a' (g b) = 0) (b : κ) (a' : κ') :
      M' a' (g b) = ∑ k, M k b * (Pi.single (g k) (1 : R) : κ' → R) a' := by
    by_cases ha : a' ∈ Set.range g
    · obtain ⟨a, rfl⟩ := ha
      rw [Finset.sum_eq_single a (fun k _ hk ↦ by
        rw [Pi.single_eq_of_ne (hg.ne hk).symm, mul_zero]) (by simp), Pi.single_eq_same, mul_one,
        hM]
    · rw [hM' a' b ha, Finset.sum_eq_zero fun k _ ↦ by
        rw [Pi.single_eq_of_ne fun hk ↦ ha ⟨k, hk.symm⟩, mul_zero]]
  refine LinearMap.pi_ext' fun q ↦ LinearMap.ext_ring ?_
  obtain ⟨⟨b, c⟩, rfl⟩ := toLex.surjective q
  simp only [LinearMap.comp_apply, LinearMap.coe_single]
  rw [extendByZero_single (lexMap_injective hg)]
  ext q'
  obtain ⟨⟨a', d⟩, rfl⟩ := toLex.surjective q'
  have h2 (e : Fin 2) : e = 0 ∨ e = 1 := by fin_cases e <;> simp
  rcases h2 c with rfl | rfl
  · rw [show lexMap g (toLex (b, 0)) = toLex (g b, 0) from rfl, pairMap_single_zero,
      pairMap_single_zero, map_sum]
    simp only [map_smul, extendByZero_single (lexMap_injective hg), Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rcases h2 d with rfl | rfl
    · simpa [lexMap, Pi.single_apply] using key P P' hP hP' b a'
    · simp [lexMap]
  · rw [show lexMap g (toLex (b, 1)) = toLex (g b, 1) from rfl, pairMap_single_one,
      pairMap_single_one, map_sum]
    simp only [map_smul, extendByZero_single (lexMap_injective hg), Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rcases h2 d with rfl | rfl
    · simp [lexMap]
    · simpa [lexMap, Pi.single_apply] using key Q Q' hQ hQ' b a'

open scoped Kronecker in
/-- **A substitution of the spin factor commutes with the extension by zero along a map of the
sites** `(y, α) ↦ (f y, α)` injective on the sites `B` of the source: `(1 ⊗ U, 1 ⊗ W)` on the
target restricts to `(1 ⊗ U, 1 ⊗ W)` on the source. -/
theorem pairMap_one_kronecker_comp_extendByZero {Y Z s : Type*} [DecidableEq Y] [DecidableEq Z]
    [Fintype Z] [Fintype s] {B : Set Y} [Fintype {z : Y × s // z.1 ∈ B}]
    [LinearOrder {z : Y × s // z.1 ∈ B}] [LinearOrder (Z × s)] {f : Y → Z}
    (hf : Set.InjOn f B) (U W : Matrix s s R) :
    pairMap ((1 : Matrix Z Z R) ⊗ₖ U) ((1 : Matrix Z Z R) ⊗ₖ W) ∘ₗ
        Function.ExtendByZero.linearMap R R
          (lexMap fun a : {z : Y × s // z.1 ∈ B} ↦ (f a.1.1, a.1.2)) =
      Function.ExtendByZero.linearMap R R
          (lexMap fun a : {z : Y × s // z.1 ∈ B} ↦ (f a.1.1, a.1.2)) ∘ₗ
        pairMap (((1 : Matrix Y Y R) ⊗ₖ U).submatrix Subtype.val Subtype.val)
          (((1 : Matrix Y Y R) ⊗ₖ W).submatrix Subtype.val Subtype.val) := by
  have hg : Function.Injective fun a : {z : Y × s // z.1 ∈ B} ↦ (f a.1.1, a.1.2) :=
    fun a b hab ↦ by
      simp only [Prod.mk.injEq] at hab
      exact Subtype.ext (Prod.ext_iff.2 ⟨hf a.2 b.2 hab.1, hab.2⟩)
  have hM (M : Matrix s s R) (a b : {z : Y × s // z.1 ∈ B}) :
      ((1 : Matrix Z Z R) ⊗ₖ M) (f a.1.1, a.1.2) (f b.1.1, b.1.2) =
        ((1 : Matrix Y Y R) ⊗ₖ M).submatrix Subtype.val Subtype.val a b := by
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      hf.eq_iff a.2 b.2]
  have hM' (M : Matrix s s R) (a' : Z × s) (b : {z : Y × s // z.1 ∈ B})
      (ha : a' ∉ Set.range fun a : {z : Y × s // z.1 ∈ B} ↦ (f a.1.1, a.1.2)) :
      ((1 : Matrix Z Z R) ⊗ₖ M) a' (f b.1.1, b.1.2) = 0 := by
    have hne : a'.1 ≠ f b.1.1 := fun h ↦ ha ⟨⟨(b.1.1, a'.2), b.2⟩, Prod.ext h.symm rfl⟩
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hne, zero_mul]
  exact pairMap_comp_extendByZero hg (hM U) (hM W) (hM' U) (hM' W)

/-- **A finite exponential series of a nilpotent Gaussian form** with coefficients in a ring `S`
carrying the complex constants (`L`) maps, under a homomorphism `σ` to `ℂ` fixing the constants,
to the exponential of the Gaussian form of the image matrix. -/
theorem mapRingHom_sum_smul_pow_gaussianForm {S : Type*} [CommRing S] (L : ℂ →+* S)
    (σ : S →+* ℂ) (hσ : σ.comp L = RingHom.id ℂ) (D : Matrix κ κ S) {K : ℕ}
    (hK : (-gaussianForm D) ^ K = 0) :
    mapRingHom σ (∑ i ∈ Finset.range K, L ((i.factorial : ℂ)⁻¹) • (-gaussianForm D) ^ i) =
      IsNilpotent.exp (-gaussianForm (D.map σ)) := by
  have hY : mapRingHom σ (-gaussianForm D) = -gaussianForm (D.map σ) := by
    rw [map_neg, mapRingHom_gaussianForm]
  have hK' : (-gaussianForm (D.map σ)) ^ K = 0 := by
    have h0 := (congrArg (mapRingHom σ) hK).trans (map_zero _)
    rw [map_pow, hY] at h0
    exact h0
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (IsNilpotent.exp_eq_sum hK').symm
  refine (mapRingHom_smul _ _ _).trans ?_
  refine Eq.trans ?_ (Rat.cast_smul_eq_qsmul ℂ _ _)
  refine congrArg₂ (· • ·) ?_ ((map_pow _ _ _).trans (congrArg (· ^ i) hY))
  rw [← RingHom.comp_apply, hσ, RingHom.id_apply]
  push_cast
  rfl

end Gaussian

section Norm

variable {R : Type*} [SeminormedCommRing R] [NormOneClass R] {I J : Type*} [Fintype I]
  [LinearOrder I] [Fintype J] [LinearOrder J] {g : I → J}

/-- **Extension by zero along an injection does not increase the weighted norm** when every
image generator weighs at most its source, `w' (g i) ≤ w i`. -/
theorem weightedCoeffNorm_map_extendByZero_le (hg : Function.Injective g) {w : I → ℝ}
    {w' : J → ℝ} (hw' : 0 ≤ w') (hww : ∀ i, w' (g i) ≤ w i) (x : ExteriorAlgebra R (I → R)) :
    weightedCoeffNorm (Pi.basisFun R J) w' (map (Function.ExtendByZero.linearMap R R g) x) ≤
      weightedCoeffNorm (Pi.basisFun R I) w x := by
  classical
  refine weightedCoeffNorm_map_le hw' (fun i ↦ ?_) x
  rw [Pi.basisFun_apply, extendByZero_single hg, ← Pi.basisFun_apply, weightedCoeffNorm_ι_basis]
  exact hww i

end Norm

end ExteriorAlgebra
