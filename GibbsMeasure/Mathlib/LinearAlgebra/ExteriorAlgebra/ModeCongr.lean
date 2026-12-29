/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CrossFockRelabel

/-!
# Relabeling crossing modes along a bijection between two mode types: the mode signs

`HalfSlabRelabel` and `CrossFockRelabel` relabel the crossing modes along a self-bijection
`ρ : κ ≃ κ`. A slab whose upper level is presented with another offset reads its upper modes in
another type (the chamber sites of another key), so the relabeling is a bijection `ρ : κ ≃ κ'`
between two linearly ordered types:

* `modeCongr ρ : κ ×ₗ Fin 2 ≃ κ' ×ₗ Fin 2`, `(a, ε) ↦ (ρ a, ε)`; `modeRelabel ρ = modeCongr ρ`
  for `ρ : κ ≃ κ` (`modeRelabel_eq_modeCongr`, by `rfl`).
* `modeCongrSign R ρ I = ±1`: the sign reordering the `ρ`-image of the increasing monomial of
  `I` into the increasing monomial of `ρ(I)`; `relabelSign R ρ I = modeCongrSign R ρ I` for
  `ρ : κ ≃ κ` (`relabelSign_eq_modeCongrSign`, by `rfl`).
* `map_relabel_upMonomial_modeCongr`, `map_relabel_loMonomial_modeCongr`: the relabeled monomials
  (`relabel` is already defined along `κ ≃ κ'`).
* `crossFock_comp_right_modeCongr`: `𝔑_{U, L ∘ Ψ}[x](I, I') = s(I') 𝔑_{U, L}[x](I, Ψ(I'))` for
  `Ψ : M' ≃ M''`; `crossFock_comp_right` is its case `M'' = M'`.

These are the signs `s_v(I)` of [LP] `eq:slab-operator-rules` for a translation that changes the
offset of a level.

## References

* [LP] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2,
  `eq:slab-operator-rules`; archived `QED3/OLD/…/LPM1.tex` (e9825ce) `prop:unequal-slabs`, proof
  L4297–4299.
-/

@[expose] public section

open Module

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ κ' : Type*} [LinearOrder κ] [LinearOrder κ']

/-- **The relabeling of the crossing modes along a bijection `κ ≃ κ'`**: `(a, ε) ↦ (ρ a, ε)`. -/
def modeCongr (ρ : κ ≃ κ') : κ ×ₗ Fin 2 ≃ κ' ×ₗ Fin 2 :=
  ofLex.trans ((ρ.prodCongr (Equiv.refl _)).trans toLex)

omit [LinearOrder κ] [LinearOrder κ'] in
@[simp]
theorem modeCongr_toLex (ρ : κ ≃ κ') (a : κ) (ε : Fin 2) :
    modeCongr ρ (toLex (a, ε)) = toLex (ρ a, ε) :=
  rfl

omit [LinearOrder κ] in
/-- `modeRelabel` is the case `κ' = κ` of `modeCongr`. -/
theorem modeRelabel_eq_modeCongr (ρ : κ ≃ κ) : modeRelabel ρ = modeCongr ρ :=
  rfl

theorem relabel_upGenerator_modeCongr (ρ : κ ≃ κ') (q : κ ×ₗ Fin 2) :
    relabel (R := R) ρ (upGenerator q) = upGenerator (modeCongr ρ q) := by
  rw [upGenerator, relabel_single]
  rfl

theorem relabel_loGenerator_modeCongr (ρ : κ ≃ κ') (q : κ ×ₗ Fin 2) :
    relabel (R := R) ρ (loGenerator q) = loGenerator (modeCongr ρ q) := by
  rw [loGenerator, relabel_single]
  rfl

theorem perm_sort_map_modeCongr (ρ : κ ≃ κ') (I : Finset (κ ×ₗ Fin 2)) :
    ((I.sort (· ≤ ·)).map (modeCongr ρ)).Perm ((I.map (modeCongr ρ).toEmbedding).sort
      (· ≤ ·)) := by
  classical
  refine List.perm_of_nodup_nodup_toFinset_eq ((I.sort_nodup _).map (modeCongr ρ).injective)
    (Finset.sort_nodup _ _) ?_
  ext q
  rw [List.mem_toFinset, List.mem_map, List.mem_toFinset, Finset.mem_sort, Finset.mem_map_equiv]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [Finset.mem_sort] using ha
  · intro h
    exact ⟨(modeCongr ρ).symm q, by simpa [Finset.mem_sort] using h, by simp⟩

variable (R) in
/-- **The mode sign** `s(I) = ±1` of the relabeling `ρ : κ ≃ κ'` on a set `I` of crossing modes:
the sign reordering the relabeled monomial of `I` into the increasing monomial of `ρ(I)`. -/
noncomputable def modeCongrSign (ρ : κ ≃ κ') (I : Finset (κ ×ₗ Fin 2)) : ℤˣ :=
  Classical.choose (List.Perm.exists_sign_prod_map_ι (R := R) (M := κ' ×ₗ Fin 2 → R)
    (perm_sort_map_modeCongr ρ I))

/-- `relabelSign` is the case `κ' = κ` of `modeCongrSign`. -/
theorem relabelSign_eq_modeCongrSign (ρ : κ ≃ κ) (I : Finset (κ ×ₗ Fin 2)) :
    relabelSign R ρ I = modeCongrSign R ρ I :=
  rfl

/-- **The relabeled upper monomial** is the signed upper monomial of the relabeled modes. -/
theorem map_relabel_upMonomial_modeCongr (ρ : κ ≃ κ') (I : Finset (κ ×ₗ Fin 2)) :
    map (relabel (R := R) ρ).toLinearMap (upMonomial I) =
      ((modeCongrSign R ρ I : ℤ) : ℤ) • upMonomial (I.map (modeCongr ρ).toEmbedding) := by
  have h := Classical.choose_spec (List.Perm.exists_sign_prod_map_ι (R := R)
    (M := κ' ×ₗ Fin 2 → R) (perm_sort_map_modeCongr ρ I)) upGenerator
  unfold upMonomial modeCongrSign
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, map_apply_ι, LinearEquiv.coe_coe, relabel_upGenerator_modeCongr]
  simpa only [List.map_map, Function.comp_def] using h

/-- **The relabeled lower monomial** is the signed lower monomial of the relabeled modes. -/
theorem map_relabel_loMonomial_modeCongr (ρ : κ ≃ κ') (I : Finset (κ ×ₗ Fin 2)) :
    map (relabel (R := R) ρ).toLinearMap (loMonomial I) =
      ((modeCongrSign R ρ I : ℤ) : ℤ) • loMonomial (I.map (modeCongr ρ).toEmbedding) := by
  have h := Classical.choose_spec (List.Perm.exists_sign_prod_map_ι (R := R)
    (M := κ' ×ₗ Fin 2 → R) (perm_sort_map_modeCongr ρ I)) loGenerator
  unfold loMonomial modeCongrSign
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, map_apply_ι, LinearEquiv.coe_coe, relabel_loGenerator_modeCongr]
  simpa only [List.map_map, Function.comp_def] using h

/-! ### The mode sign of a pair of modes -/

section Pair

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- **Two distinct generators of an exterior algebra multiply to a nonzero element**: the
contraction with the coordinate of the first returns the second. -/
theorem ι_single_mul_ι_single_ne_zero {η : Type*} [DecidableEq η] {a b : η} (hab : a ≠ b) :
    ι 𝕜 (Pi.single a (1 : 𝕜) : η → 𝕜) * ι 𝕜 (Pi.single b (1 : 𝕜) : η → 𝕜) ≠ 0 := by
  intro h0
  have e := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm 𝕜 (η → 𝕜)))
    (LinearMap.proj a : (η → 𝕜) →ₗ[𝕜] 𝕜)) h0
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm 𝕜 (η → 𝕜))) (LinearMap.proj a)
    (CliffordAlgebra.ι _ (Pi.single a (1 : 𝕜) : η → 𝕜) *
      CliffordAlgebra.ι _ (Pi.single b (1 : 𝕜) : η → 𝕜)) =
        CliffordAlgebra.contractLeft (LinearMap.proj a) 0 at e
  rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, map_zero,
    LinearMap.proj_apply, LinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab,
    map_zero, mul_zero, sub_zero, one_smul] at e
  have e' : ι 𝕜 (Pi.single b (1 : 𝕜) : η → 𝕜) = 0 := e
  rw [ι_eq_zero_iff] at e'
  simpa using congrFun e' b

/-- **The mode sign of a pair of modes whose order the relabeling reverses is `-1`**: the
relabeled monomial `ψ_{ρ q₁} ψ_{ρ q₂}` is minus the increasing monomial `ψ_{ρ q₂} ψ_{ρ q₁}`. -/
theorem modeCongrSign_pair_of_lt (ρ : κ ≃ κ') {q₁ q₂ : κ ×ₗ Fin 2} (h₁₂ : q₁ < q₂)
    (h₂₁ : modeCongr ρ q₂ < modeCongr ρ q₁) : modeCongrSign 𝕜 ρ {q₁, q₂} = -1 := by
  have hsort : ({q₁, q₂} : Finset (κ ×ₗ Fin 2)).sort (· ≤ ·) = [q₁, q₂] := by
    rw [Finset.sort_insert _ (by simpa using h₁₂.le) (by simpa using h₁₂.ne),
      Finset.sort_singleton]
  have hmap : ({q₁, q₂} : Finset (κ ×ₗ Fin 2)).map (modeCongr ρ).toEmbedding =
      {modeCongr ρ q₂, modeCongr ρ q₁} := by
    rw [Finset.map_insert, Finset.map_singleton, Finset.pair_comm]
    rfl
  have hsort' : ({modeCongr ρ q₂, modeCongr ρ q₁} : Finset (κ' ×ₗ Fin 2)).sort (· ≤ ·) =
      [modeCongr ρ q₂, modeCongr ρ q₁] := by
    rw [Finset.sort_insert _ (by simpa using h₂₁.le) (by simpa using h₂₁.ne),
      Finset.sort_singleton]
  have hs := map_relabel_upMonomial_modeCongr (R := 𝕜) ρ {q₁, q₂}
  rw [hmap] at hs
  unfold upMonomial at hs
  rw [hsort, hsort'] at hs
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    map_apply_ι, LinearEquiv.coe_coe, relabel_upGenerator_modeCongr] at hs
  have hY : ι 𝕜 (upGenerator (R := 𝕜) (modeCongr ρ q₁)) *
      ι 𝕜 (upGenerator (R := 𝕜) (modeCongr ρ q₂)) ≠ 0 :=
    ι_single_mul_ι_single_ne_zero (ne_of_gt h₂₁)
  rcases Int.units_eq_one_or (modeCongrSign 𝕜 ρ {q₁, q₂}) with h | h
  · exfalso
    rw [h, Units.val_one, one_smul] at hs
    have h2 : (2 : 𝕜) • (ι 𝕜 (upGenerator (R := 𝕜) (modeCongr ρ q₁)) *
        ι 𝕜 (upGenerator (R := 𝕜) (modeCongr ρ q₂))) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [hs]
      exact ι_add_mul_swap _ _
    exact hY ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  · exact h

end Pair

/-! ### Crossing Fock matrices with the lower modes placed through a bijection -/

section CrossFock

variable {M M' M'' : Type*} [LinearOrder M] [LinearOrder M'] [LinearOrder M''] [Finite M'']

omit [LinearOrder κ'] [LinearOrder M'] [LinearOrder M''] [Finite M''] in
/-- The lower generator placed through a bijection is the lower generator of the relabeled
mode. -/
theorem crossLower_comp_modeCongr (L : M'' → κ) (Ψ : M' ≃ M'') (q : M' ×ₗ Fin 2) :
    crossLower (R := R) (L ∘ Ψ) q = crossLower L (modeCongr Ψ q) :=
  rfl

omit [LinearOrder κ'] in
/-- **The lower monomial placed through a bijection** `Ψ : M' ≃ M''` is the signed lower monomial
of the relabeled modes. -/
theorem crossLoMonomial_comp_modeCongr (L : M'' → κ) (Ψ : M' ≃ M'')
    (I : Finset (M' ×ₗ Fin 2)) :
    crossLoMonomial (R := R) (L ∘ Ψ) I =
      ((modeCongrSign R Ψ I : ℤ) : ℤ) • crossLoMonomial L (I.map (modeCongr Ψ).toEmbedding) := by
  classical
  have := Fintype.ofFinite M''
  let f : (M'' ×ₗ Fin 2 → R) →ₗ[R] (κ ×ₗ Fin 2 → R) :=
    (Pi.basisFun R (M'' ×ₗ Fin 2)).constr R fun q ↦ crossLower L q
  have hf : ∀ q, f (upGenerator q) = crossLower L q := fun q ↦ by
    simp only [f, upGenerator]
    rw [← Pi.basisFun_apply, Basis.constr_basis]
  have hmono : ∀ J : Finset (M'' ×ₗ Fin 2),
      map f (upMonomial J) = crossLoMonomial (R := R) L J := fun J ↦ by
    simp only [upMonomial, crossLoMonomial, map_list_prod, List.map_map, Function.comp_def,
      map_apply_ι, hf]
  have h := congrArg (map f) (map_relabel_upMonomial_modeCongr (R := R) Ψ I)
  rw [map_zsmul, hmono, ← AlgHom.comp_apply, map_comp_map] at h
  rw [← h]
  simp only [upMonomial, crossLoMonomial, map_list_prod, List.map_map, Function.comp_def,
    map_apply_ι, LinearMap.comp_apply, LinearEquiv.coe_coe, relabel_upGenerator_modeCongr, hf]
  rfl

variable [Fintype κ]

omit [LinearOrder κ'] in
/-- **The crossing Fock matrix with the lower modes placed through a bijection** `Ψ : M' ≃ M''`
has the relabeled columns with the mode signs:
`𝔑_{U, L ∘ Ψ}[x](I, I') = s(I') 𝔑_{U, L}[x](I, Ψ(I'))`. -/
theorem crossFock_comp_right_modeCongr (U : M → κ) (L : M'' → κ) (Ψ : M' ≃ M'')
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) (I : Finset (M ×ₗ Fin 2))
    (I' : Finset (M' ×ₗ Fin 2)) :
    crossFock U (L ∘ Ψ) x I I' =
      ((modeCongrSign R Ψ I' : ℤ) : R) * crossFock U L x I (I'.map (modeCongr Ψ).toEmbedding) := by
  rw [crossFock_apply, crossFock_apply, crossLoMonomial_comp_modeCongr, map_zsmul, mul_smul_comm,
    map_zsmul, zsmul_eq_mul]

/-- `crossFock_comp_right` (the self-bijection case) is the case `M'' = M'` of
`crossFock_comp_right_modeCongr`. -/
example [Finite M'] (U : M → κ) (L : M' → κ) (Ψ : M' ≃ M')
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) (I : Finset (M ×ₗ Fin 2))
    (I' : Finset (M' ×ₗ Fin 2)) :
    crossFock U (L ∘ Ψ) x I I' =
      ((relabelSign R Ψ I' : ℤ) : R) * crossFock U L x I (I'.map (modeRelabel Ψ).toEmbedding) :=
  crossFock_comp_right_modeCongr U L Ψ x I I'

end CrossFock

end ExteriorAlgebra
