/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection

/-!
# The charge balance of the chamber fluctuation activities

The charge scaling `ψ ↦ 2ψ`, `ψ̄ ↦ ψ̄/2` of all generators fixes exactly the elements whose
monomials have as many barred as unbarred legs (RN1's balance requirement, [RN1, §2.2],
RNM1.tex:470–528). Every piece of NLM1's localized fluctuation activity `F(Y; 𝒜, 𝒞)` commutes with
it, so `F` and the connected logarithm `E_k^#` are balanced when the incoming activities are.

* `ExteriorAlgebra.map_eq_self_iff_repr_eq_zero_of_card_ne`: the charge scaling fixes `x` iff `x`
  is balanced in the scaled basis;
* `ExteriorAlgebra.exists_apply_eq_mul`, `ExteriorAlgebra.apply_basisFun_of_apply_eq_mul`,
  `ExteriorAlgebra.prodMap_reindex_basis_of_apply_eq_mul`: a diagonal map scales the standard
  basis, and the product of two charge scalings scales the combined basis of the old and
  fluctuation generators;
* `ExteriorAlgebra.pairMap_comp_of_apply_eq_mul`,
  `ExteriorAlgebra.map_gaussianForm_of_apply_eq_mul`,
  `ExteriorAlgebra.map_prodMap_fluctuationShift`, `ExteriorAlgebra.map_prodMap_map_inr`:
  substitutions of the pairs and the fluctuation shift commute with the charge scalings, which
  fix the quadratic forms;
* `map_finiteActivity`: linear maps commute with the localized fluctuation activity;
* `Extraction.map_diagBilin_of_apply_eq_mul`, `map_localInteraction_of_apply_eq_mul`,
  `map_weakenedFirstFamily_of_apply_eq_mul`, `map_chamberFiniteActivity_of_apply_eq_mul`: the
  charge scaling fixes the mass form, the local terms, the first families and `F(Y)`;
* `chamberFiniteActivity_repr_eq_zero_of_card_ne`,
  `chamberFluctuationLogarithm_repr_eq_zero_of_card_ne`: `F(Y)` (in the combined basis) and
  `E_k^#` are balanced when `𝓔` and `y` are (reduction of the balance clause of [NL1,
  prop:rgnl-symmetries]);
* `ExteriorAlgebra.extendByZero_lexMap_comp_of_apply_eq_mul`,
  `ExteriorAlgebra.repr_map_extendByZero_lexMap_eq_zero_of_card_ne`,
  `Extraction.map_remainder_of_apply_eq_mul`, `Extraction.repr_remainderFamily_eq_zero_of_card_ne`,
  `repr_localInteraction_eq_zero_of_card_ne`,
  `repr_map_extendByZero_extendFamily_eq_zero_of_mem_chamberActivitySpace`: witnesses of the
  balance premises at the chamber data (the remainder of the image of `𝓔 ∈ K_k^{x,ℂ}` and the
  local terms).
* `ExteriorAlgebra.repr_map_eq_zero_of_card_ne_of_comp`,
  `ExteriorAlgebra.funLeft_lexMap_comp_of_apply_eq_mul`,
  `ExteriorAlgebra.monomialSubst_refl_comp_of_apply_eq_mul`,
  `Extraction.chamberLegScaling_comp_of_apply_eq_mul`,
  `Extraction.repr_reblockFamily_eq_zero_of_card_ne`: maps commuting with the charge scalings
  (the restriction to the activity legs, `S_L`) keep the balance, and so does the reblocking;
* `chamberFluctuationLogarithm_repr_eq_zero_of_card_ne_chamber`,
  `reblockFamily_chamberFluctuationLogarithm_repr_eq_zero_of_card_ne_chamber`: `E_k^#` and
  `E_k^*` are balanced at the chamber activities (reductions of the balance clauses of [NL1,
  prop:rgnl-symmetries] and of `E_k^* ∈ K_{k+1}^{x,ℂ}`, the polymer families free).

## References

* [NL1] *Nonlinear localization*, `QED3/Submanuscripts/NL1/NLM1.tex`; QED3.tex 31a47c5.
* [RN1] *Renormalization step*, `QED3/Submanuscripts/RN1/RNM1.tex`, §2.2.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace ExteriorAlgebra

section ChargeScaling

/-- **The charge scaling fixes exactly the balanced elements**: if `f b_i = 2 b_i` on the
unbarred and `f b_i = b_i / 2` on the barred labels, then `map f x = x` iff every coefficient of
`x` on a monomial with unequal numbers of unbarred and barred labels vanishes. -/
theorem map_eq_self_iff_repr_eq_zero_of_card_ne {I M : Type*} [LinearOrder I] [AddCommGroup M]
    [Module ℂ M] (b : Module.Basis I ℂ M) (β : I → Fin 2) {f : M →ₗ[ℂ] M}
    (hf : ∀ i, f (b i) = (if β i = 0 then 2 else 2⁻¹ : ℂ) • b i) (x : ExteriorAlgebra ℂ M) :
    map f x = x ↔ ∀ S : Finset I, (S.filter fun i ↦ β i = 0).card ≠
      (S.filter fun i ↦ β i = 1).card → b.ExteriorAlgebra.repr x S = 0 := by
  refine ⟨fun h S hS ↦ ?_, fun h ↦ b.ExteriorAlgebra.repr.injective (Finsupp.ext fun S ↦ ?_)⟩
  · have h' := repr_map_of_apply_eq_smul b hf x S
    rw [h] at h'
    by_contra h0
    exact mt (prod_chargeScale_eq_one_iff β S).1 hS ((mul_eq_right₀ h0).1 h'.symm)
  · rw [repr_map_of_apply_eq_smul b hf]
    by_cases hb : (S.filter fun i ↦ β i = 0).card = (S.filter fun i ↦ β i = 1).card
    · rw [(prod_chargeScale_eq_one_iff β S).2 hb, one_mul]
    · rw [h S hb, mul_zero]

/-- **Diagonal maps exist** (witness of the charge-scaling premises): `v ↦ (c_i v_i)_i`. -/
theorem exists_apply_eq_mul {I : Type*} (c : I → ℂ) :
    ∃ f : (I → ℂ) →ₗ[ℂ] (I → ℂ), ∀ v i, f v i = c i * v i :=
  ⟨LinearMap.pi fun i ↦ c i • LinearMap.proj i, fun _ _ ↦ rfl⟩

/-- **A diagonal map scales the standard basis**: `f v i = c_i v_i` gives `f e_i = c_i e_i`. -/
theorem apply_basisFun_of_apply_eq_mul {I : Type*} [Finite I] {f : (I → ℂ) →ₗ[ℂ] (I → ℂ)}
    {c : I → ℂ} (hf : ∀ v i, f v i = c i * v i) (i : I) :
    f (Pi.basisFun ℂ I i) = c i • Pi.basisFun ℂ I i := by
  classical
  funext j
  rw [hf, Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- **The product of two charge scalings scales the combined basis**: for charge scalings `f`,
`g` of two families of generators with bar labels `βI`, `βJ`, `f × g` multiplies the combined
basis vector of a label by `2` if it is unbarred and by `1/2` if it is barred. -/
theorem prodMap_reindex_basis_of_apply_eq_mul {I J : Type*} [Finite I] [Finite J]
    (βI : I → Fin 2) (βJ : J → Fin 2) {f : (I → ℂ) →ₗ[ℂ] (I → ℂ)} {g : (J → ℂ) →ₗ[ℂ] (J → ℂ)}
    (hf : ∀ v i, f v i = (if βI i = 0 then 2 else 2⁻¹ : ℂ) * v i)
    (hg : ∀ v j, g v j = (if βJ j = 0 then 2 else 2⁻¹ : ℂ) * v j) (q : I ⊕ₗ J) :
    f.prodMap g ((((Pi.basisFun ℂ I).prod (Pi.basisFun ℂ J)).reindex toLex) q) =
      (if Sum.elim βI βJ (ofLex q) = 0 then 2 else 2⁻¹ : ℂ) •
        (((Pi.basisFun ℂ I).prod (Pi.basisFun ℂ J)).reindex toLex) q := by
  obtain ⟨a | j, rfl⟩ := toLex.surjective q
  · have h := apply_basisFun_of_apply_eq_mul hf a
    simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply, ofLex_toLex, Sum.elim_inl,
      Module.Basis.prod_apply, Function.comp_apply, LinearMap.inl_apply, LinearMap.prodMap_apply,
      map_zero, Prod.smul_mk, smul_zero, h]
    rfl
  · have h := apply_basisFun_of_apply_eq_mul hg j
    simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply, ofLex_toLex, Sum.elim_inr,
      Module.Basis.prod_apply, Function.comp_apply, LinearMap.inr_apply, LinearMap.prodMap_apply,
      map_zero, Prod.smul_mk, smul_zero, h]
    rfl

/-- **Substitutions of the pairs commute with the charge scalings**: if `f`, `f'` multiply the
unbarred coordinates by `c` and the barred ones by `c'`, then `pairMap P Q ∘ f = f' ∘ pairMap P Q`.
-/
theorem pairMap_comp_of_apply_eq_mul {κ κ' : Type*} [Fintype κ] (P Q : Matrix κ' κ ℂ)
    {c c' : ℂ} {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    {f' : (κ' ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ)}
    (hf : ∀ v q, f v q = (if (ofLex q).2 = 0 then c else c') * v q)
    (hf' : ∀ v q, f' v q = (if (ofLex q).2 = 0 then c else c') * v q) :
    pairMap P Q ∘ₗ f = f' ∘ₗ pairMap P Q := by
  refine LinearMap.ext fun v ↦ funext fun q ↦ ?_
  obtain ⟨⟨k, d⟩, rfl⟩ := toLex.surjective q
  simp only [LinearMap.comp_apply, hf', pairMap, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  obtain ⟨⟨j, e⟩, rfl⟩ := toLex.surjective r
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, toLex_symm_eq, ofLex_toLex]
  by_cases h : d = e
  · subst h
    rw [mul_left_comm]
    congr
  · simp [Matrix.blockDiagonal_apply_ne _ _ _ h]

/-- **The charge scaling fixes the quadratic forms** `ψ̄ D ψ`. -/
theorem map_gaussianForm_of_apply_eq_mul {κ : Type*} [Fintype κ] [LinearOrder κ]
    {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    (hf : ∀ v q, f v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q) (A : Matrix κ κ ℂ) :
    map f (gaussianForm A) = gaussianForm A := by
  obtain ⟨D, hD, -, hG⟩ := exists_chargeScaling κ
  have h : f = (D : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) := Module.Basis.ext (Pi.basisFun ℂ _) fun q ↦ by
    rw [apply_basisFun_of_apply_eq_mul hf, Pi.basisFun_apply, hD]
  rw [h, hG]

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **The old generators commute with a product of substitutions**:
`map (g × g') ∘ map inr = map inr ∘ map g'`. -/
theorem map_prodMap_map_inr (g : N →ₗ[R] N) (g' : M →ₗ[R] M) (y : ExteriorAlgebra R M) :
    map (g.prodMap g') (map (LinearMap.inr R N M) y) = map (LinearMap.inr R N M) (map g' y) := by
  have h : g.prodMap g' ∘ₗ LinearMap.inr R N M = LinearMap.inr R N M ∘ₗ g' :=
    LinearMap.ext fun x ↦ by simp
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map, h]

/-- **A substitution of the old generators commutes with a product commuting with it**: if
`h ∘ g' = g' ∘ h`, then `map (g × g')` commutes with `map (id × h)`. -/
theorem map_prodMap_map_prodMap_id {g : N →ₗ[R] N} {g' h : M →ₗ[R] M} (hh : h ∘ₗ g' = g' ∘ₗ h)
    (x : ExteriorAlgebra R (N × M)) :
    map (g.prodMap g') (map (LinearMap.id.prodMap h) x) =
      map (LinearMap.id.prodMap h) (map (g.prodMap g') x) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map,
    LinearMap.prodMap_comp, LinearMap.prodMap_comp, LinearMap.id_comp, LinearMap.comp_id, hh]

/-- **The fluctuation shift is intertwined by the products intertwining its fields**: if
`g ∘ f' = f ∘ g'`, then `map (g × g')` carries the shift `(w, ψ) ↦ (w + f' ψ, ψ)` to the shift
`(w, ψ) ↦ (w + f ψ, ψ)` (at `f' = f`: `map (g × g')` commutes with the shift). -/
theorem map_prodMap_fluctuationShift {g : N →ₗ[R] N} {g' : M →ₗ[R] M} {f f' : M →ₗ[R] N}
    (hf : g ∘ₗ f' = f ∘ₗ g') (x : ExteriorAlgebra R (N × M)) :
    map (g.prodMap g') (fluctuationShift f' x) = fluctuationShift f (map (g.prodMap g') x) := by
  have h : g.prodMap g' ∘ₗ (LinearMap.id + LinearMap.inl R N M ∘ₗ f' ∘ₗ LinearMap.snd R N M) =
      (LinearMap.id + LinearMap.inl R N M ∘ₗ f ∘ₗ LinearMap.snd R N M) ∘ₗ g.prodMap g' := by
    refine LinearMap.ext fun v ↦ Prod.ext ?_ (by simp)
    have hv := LinearMap.congr_fun hf v.2
    simp only [LinearMap.comp_apply] at hv
    simp [hv]
  rw [fluctuationShift, fluctuationShift, ← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map,
    map_comp_map, h]

/-- **The extension by zero along `lexMap g` commutes with the charge scalings**: `lexMap g`
keeps the bar label. -/
theorem extendByZero_lexMap_comp_of_apply_eq_mul {κ κ' : Type*} (g : κ → κ') {c c' : ℂ}
    {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    {f' : (κ' ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ)}
    (hf : ∀ v q, f v q = (if (ofLex q).2 = 0 then c else c') * v q)
    (hf' : ∀ v q, f' v q = (if (ofLex q).2 = 0 then c else c') * v q) :
    Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) ∘ₗ f =
      f' ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) := by
  classical
  refine LinearMap.ext fun v ↦ funext fun q ↦ ?_
  simp only [LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply, hf']
  by_cases h : ∃ p, lexMap g p = q
  · rw [Function.extend_def, Function.extend_def, dite_eq_left h, dite_eq_left h, hf]
    have hq : (ofLex (Classical.choose h)).2 = (ofLex q).2 :=
      congrArg (fun x ↦ (ofLex x).2) (Classical.choose_spec h)
    rw [hq]
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    simp

/-- **The extension by zero along `lexMap g` keeps the charge balance.** -/
theorem repr_map_extendByZero_lexMap_eq_zero_of_card_ne {κ κ' : Type*} [LinearOrder κ]
    [Finite (κ ×ₗ Fin 2)] [LinearOrder κ'] [Finite (κ' ×ₗ Fin 2)] (g : κ → κ')
    {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : ∀ S : Finset (κ ×ₗ Fin 2), (S.filter fun i ↦ (ofLex i).2 = 0).card ≠
      (S.filter fun i ↦ (ofLex i).2 = 1).card → (Pi.basisFun ℂ _).ExteriorAlgebra.repr x S = 0)
    (S : Finset (κ' ×ₗ Fin 2))
    (hS : (S.filter fun i ↦ (ofLex i).2 = 0).card ≠ (S.filter fun i ↦ (ofLex i).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap g)) x) S = 0 := by
  obtain ⟨D, hD⟩ := exists_apply_eq_mul fun i : κ ×ₗ Fin 2 ↦
    (if (ofLex i).2 = 0 then 2 else 2⁻¹ : ℂ)
  obtain ⟨D', hD'⟩ := exists_apply_eq_mul fun i : κ' ×ₗ Fin 2 ↦
    (if (ofLex i).2 = 0 then 2 else 2⁻¹ : ℂ)
  have hx' := (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun i ↦ (ofLex i).2)
    (apply_basisFun_of_apply_eq_mul hD) x).2 hx
  refine (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun i ↦ (ofLex i).2)
    (apply_basisFun_of_apply_eq_mul hD') _).1 ?_ S hS
  rw [← AlgHom.comp_apply, map_comp_map, ← extendByZero_lexMap_comp_of_apply_eq_mul g hD hD',
    ← map_comp_map, AlgHom.comp_apply, hx']

/-- **A map commuting with the charge scalings keeps the charge balance**: if `f ∘ D = D' ∘ f`
for the charge scalings `D`, `D'` of the two families of generators, `map f` sends balanced
elements to balanced elements. -/
theorem repr_map_eq_zero_of_card_ne_of_comp {κ κ' : Type*} [LinearOrder κ]
    [Finite (κ ×ₗ Fin 2)] [LinearOrder κ'] [Finite (κ' ×ₗ Fin 2)]
    {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ)}
    {D : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    {D' : (κ' ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ)}
    (hD : ∀ v q, D v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q)
    (hD' : ∀ v q, D' v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q)
    (hf : f ∘ₗ D = D' ∘ₗ f) {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : ∀ S : Finset (κ ×ₗ Fin 2), (S.filter fun i ↦ (ofLex i).2 = 0).card ≠
      (S.filter fun i ↦ (ofLex i).2 = 1).card → (Pi.basisFun ℂ _).ExteriorAlgebra.repr x S = 0)
    (S : Finset (κ' ×ₗ Fin 2))
    (hS : (S.filter fun i ↦ (ofLex i).2 = 0).card ≠ (S.filter fun i ↦ (ofLex i).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr (map f x) S = 0 := by
  have hx' := (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun i ↦ (ofLex i).2)
    (apply_basisFun_of_apply_eq_mul hD) x).2 hx
  refine (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun i ↦ (ofLex i).2)
    (apply_basisFun_of_apply_eq_mul hD') _).1 ?_ S hS
  rw [← AlgHom.comp_apply, map_comp_map, ← hf, ← map_comp_map, AlgHom.comp_apply, hx']

/-- **The restriction along `lexMap g` commutes with the charge scalings**: `lexMap g` keeps the
bar label. -/
theorem funLeft_lexMap_comp_of_apply_eq_mul {κ κ' : Type*} (g : κ → κ') {c c' : ℂ}
    {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    {f' : (κ' ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ)}
    (hf : ∀ v q, f v q = (if (ofLex q).2 = 0 then c else c') * v q)
    (hf' : ∀ v q, f' v q = (if (ofLex q).2 = 0 then c else c') * v q) :
    LinearMap.funLeft ℂ ℂ (lexMap g) ∘ₗ f' = f ∘ₗ LinearMap.funLeft ℂ ℂ (lexMap g) := by
  refine LinearMap.ext fun v ↦ funext fun q ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.funLeft_apply, hf', hf,
    LinearMap.funLeft_apply]
  rfl

/-- **A diagonal substitution commutes with every diagonal map.** -/
theorem monomialSubst_refl_comp_of_apply_eq_mul {I : Type*} (lam : I → ℂ) {c : I → ℂ}
    {f : (I → ℂ) →ₗ[ℂ] (I → ℂ)} (hf : ∀ v i, f v i = c i * v i) :
    monomialSubst (Equiv.refl I) lam ∘ₗ f = f ∘ₗ monomialSubst (Equiv.refl I) lam := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp only [LinearMap.comp_apply, monomialSubst, LinearMap.coe_mk, AddHom.coe_mk, hf,
    Equiv.refl_symm, Equiv.refl_apply]
  ring

end ChargeScaling

end ExteriorAlgebra

namespace AbelianGauge

section Equivariance

open Localization

variable {B ι ι₂ T E E' : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

/-- **Linear maps commute with the localized fluctuation activity**: if `φ` intertwines the
substitutions `sub`, `sub'` and the shifts `shift`, `shift'`, then `φ (F(Y))` is the localized
fluctuation activity of the families `φ ∘ Gᵢ` and the local terms `φ ∘ I`. -/
theorem map_finiteActivity (φ : E →ₗ[ℂ] E') (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (sub' : Finset B → E' →ₗ[ℂ] E') (hsub : ∀ Y x, φ (sub Y x) = sub' Y (φ x))
    (G : T → Finset B → (ι → ℂ) → E) (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂)
    (Y'₂ : Finset B → Finset ι₂ → Finset B) (shift : (ι₂ → ℂ) → E →ₗ[ℂ] E)
    (shift' : (ι₂ → ℂ) → E' →ₗ[ℂ] E') (hshift : ∀ t x, φ (shift t x) = shift' t (φ x))
    (I : Finset B → E) (Y : Finset B) :
    φ (finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y) =
      finiteActivity 𝒳 P₀ Y' sub' (fun i X t ↦ φ (G i X t)) 𝒴 P₀₂ Y'₂ shift'
        (fun X ↦ φ (I X)) Y := by
  rw [finiteActivity, finiteActivity, map_localize φ]
  congr 1
  funext X t
  simp only [secondFamily, map_add, map_sub, hshift, map_firstActivity φ 𝒳 P₀ Y' sub sub' hsub]

/-- **A linear map fixing the families and the local terms fixes the localized fluctuation
activity**, when it commutes with the substitutions and the shifts. -/
theorem map_finiteActivity_eq_self (φ : E →ₗ[ℂ] E) (𝒳 : Finset (Finset B))
    (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B)
    (sub : Finset B → E →ₗ[ℂ] E) (G : T → Finset B → (ι → ℂ) → E) (𝒴 : Finset (Finset B))
    (P₀₂ : Finset B → Finset ι₂) (Y'₂ : Finset B → Finset ι₂ → Finset B)
    (shift : (ι₂ → ℂ) → E →ₗ[ℂ] E) (I : Finset B → E) (Y : Finset B)
    (hsub : ∀ Y x, φ (sub Y x) = sub Y (φ x)) (hshift : ∀ t x, φ (shift t x) = shift t (φ x))
    (hG : ∀ i X t, φ (G i X t) = G i X t) (hI : ∀ X, φ (I X) = I X) :
    φ (finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y) =
      finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y := by
  rw [map_finiteActivity φ 𝒳 P₀ Y' sub sub hsub G 𝒴 P₀₂ Y'₂ shift shift hshift I Y]
  simp only [hG, hI]

end Equivariance

namespace Extraction

/-- **The charge scaling fixes the mass form** `⟨ψ̄, A ψ⟩_X` when `ψ` carries unbarred and `ψ̄`
barred labels. -/
theorem map_diagBilin_of_apply_eq_mul {κ C V s : Type*} [LinearOrder κ] [DecidableEq C]
    [Fintype V] [Fintype s] (cube : V → C) {ψ ψb : V × s → κ ×ₗ Fin 2}
    (hψ : ∀ a, (ofLex (ψ a)).2 = 0) (hψb : ∀ a, (ofLex (ψb a)).2 = 1)
    {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    (hf : ∀ v q, f v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q) (ν : ℝ)
    (A : Matrix s s ℂ) (X : Finset C) :
    map f (diagBilin cube ψ ψb ν A X) = diagBilin cube ψ ψb ν A X := by
  have hs : ∀ p, map f (gen p) = (if (ofLex p).2 = 0 then 2 else 2⁻¹ : ℂ) • gen p := fun p ↦ by
    rw [gen, map_apply_ι, ← map_smul]
    congr 1
    funext j
    rw [hf, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = p
    · subst h
      simp
    · simp [h]
  simp [diagBilin, hs, hψ, hψb]


/-- **The charge scaling fixes the normalized remainder** `R F` when it fixes `F`. -/
theorem map_remainder_of_apply_eq_mul {κ C V s : Type*} [LinearOrder κ] [Finite (κ ×ₗ Fin 2)]
    [DecidableEq C] [Fintype V] [Fintype s] (cube : V → C)
    {ψ ψb : V × s → κ ×ₗ Fin 2} (hψ : ∀ a, (ofLex (ψ a)).2 = 0) (hψb : ∀ a, (ofLex (ψb a)).2 = 1)
    {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    (hf : ∀ v q, f v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q)
    (𝒮 : Finset (Finset C)) (ν : ℝ) (σ : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (X : Finset C)
    {F : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)} (hF : map f F = F) :
    map f (remainder cube ψ ψb 𝒮 ν σ E₀ X F) = remainder cube ψ ψb 𝒮 ν σ E₀ X F := by
  unfold remainder
  split_ifs
  · rw [map_sub, map_sub, map_smul, map_one, hF, map_diagBilin_of_apply_eq_mul cube hψ hψb hf]
  · exact hF

/-- **The normalized remainder of a balanced family is balanced** (RN1's balance requirement
along [RN1, eq:rg-normalized-remainder]). -/
theorem repr_remainderFamily_eq_zero_of_card_ne {κ C V s D : Type*} [Fintype κ] [LinearOrder κ]
    [DecidableEq C] [Fintype V] [Fintype s] (cube : V → C)
    {ψ ψb : V × s → κ ×ₗ Fin 2} (hψ : ∀ a, (ofLex (ψ a)).2 = 0) (hψb : ∀ a, (ofLex (ψb a)).2 = 1)
    (𝒮 : Finset (Finset C)) (ν : ℝ) (σ : Finset C → V → ℂ) (ζ₀ : D)
    {E : Finset C → D → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ (S : Finset (κ ×ₗ Fin 2)), (S.filter fun i ↦ (ofLex i).2 = 0).card ≠
      (S.filter fun i ↦ (ofLex i).2 = 1).card →
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (E X ζ) S = 0)
    (X : Finset C) (ζ : D) (S : Finset (κ ×ₗ Fin 2))
    (hS : (S.filter fun i ↦ (ofLex i).2 = 0).card ≠ (S.filter fun i ↦ (ofLex i).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E X ζ) S = 0 := by
  obtain ⟨f, hf⟩ := exists_apply_eq_mul fun i : κ ×ₗ Fin 2 ↦
    (if (ofLex i).2 = 0 then 2 else 2⁻¹ : ℂ)
  refine (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun i ↦ (ofLex i).2)
    (apply_basisFun_of_apply_eq_mul hf) _).1 ?_ S hS
  exact map_remainder_of_apply_eq_mul cube hψ hψb hf 𝒮 ν σ _ X
    ((map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun i ↦ (ofLex i).2)
      (apply_basisFun_of_apply_eq_mul hf) _).2 (hE X ζ))

end Extraction

open Extraction in
/-- **The charge scaling fixes the local terms** `I(X) = 𝓔(X) - [X = □] m ⟨ψ̄, ψ⟩_□` when it fixes
`𝓔`. -/
theorem map_localInteraction_of_apply_eq_mul {κ C V s : Type*} [LinearOrder κ]
    [DecidableEq C] [Fintype V] [Fintype s] [DecidableEq s] (cube : V → C)
    {ψ ψb : V × s → κ ×ₗ Fin 2} (hψ : ∀ a, (ofLex (ψ a)).2 = 0) (hψb : ∀ a, (ofLex (ψb a)).2 = 1)
    {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    (hf : ∀ v q, f v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q) (ν : ℝ) (m : ℂ)
    {F : Finset C → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)} (hF : ∀ X, map f (F X) = F X)
    (X : Finset C) :
    map f (localInteraction cube ψ ψb ν m F X) = localInteraction cube ψ ψb ν m F X := by
  unfold localInteraction
  split_ifs
  · rw [map_sub, map_smul, hF, map_diagBilin_of_apply_eq_mul cube hψ hψb hf]
  · rw [map_sub, map_zero, hF]


open Extraction in
/-- **The local terms of a balanced family are balanced.** -/
theorem repr_localInteraction_eq_zero_of_card_ne {κ C V s : Type*} [LinearOrder κ]
    [Finite (κ ×ₗ Fin 2)] [DecidableEq C] [Fintype V] [Fintype s] [DecidableEq s] (cube : V → C)
    {ψ ψb : V × s → κ ×ₗ Fin 2} (hψ : ∀ a, (ofLex (ψ a)).2 = 0) (hψb : ∀ a, (ofLex (ψb a)).2 = 1)
    (ν : ℝ) (m : ℂ) {F : Finset C → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hF : ∀ X (S : Finset (κ ×ₗ Fin 2)), (S.filter fun i ↦ (ofLex i).2 = 0).card ≠
      (S.filter fun i ↦ (ofLex i).2 = 1).card →
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (F X) S = 0)
    (X : Finset C) (S : Finset (κ ×ₗ Fin 2))
    (hS : (S.filter fun i ↦ (ofLex i).2 = 0).card ≠ (S.filter fun i ↦ (ofLex i).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr (localInteraction cube ψ ψb ν m F X) S = 0 := by
  obtain ⟨f, hf⟩ := exists_apply_eq_mul fun i : κ ×ₗ Fin 2 ↦
    (if (ofLex i).2 = 0 then 2 else 2⁻¹ : ℂ)
  refine (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun i ↦ (ofLex i).2)
    (apply_basisFun_of_apply_eq_mul hf) _).1 ?_ S hS
  exact map_localInteraction_of_apply_eq_mul cube hψ hψb hf ν m
    (fun X ↦ (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun i ↦ (ofLex i).2)
      (apply_basisFun_of_apply_eq_mul hf) _).2 (hF X)) X

section ChamberChargeBalance

open Matrix LatticeGauge Localization WeightedEven Extraction AffineSignedPerm Polymer
  EuclideanSpace

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The charge scaling fixes the first families** `G₁, G₂, G₃` ([NL1, eq:rgnl-G1–G3]) when it
fixes `𝓔` and `y`: it fixes the quadratic forms and commutes with the shifts
`ψ^# ↦ ψ^# + J^# Ψ`, `ψ̄^# ↦ ψ̄^# + J̄^# Ψ̄` of the pairs. -/
theorem map_weakenedFirstFamily_of_apply_eq_mul
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))]
    {D : (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hD : ∀ v q, D v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q) (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ, map D (E X ζ) = E X ζ) (hy : ∀ X, map D (y X) = y X) (i : Fin 3)
    (X : Finset (Fin 3 → ZMod K))
    (σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ) :
    map D (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y i X
      σ) =
      weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y i X σ := by
  have hP : ∀ (P Q : Matrix (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N')) ℂ) x,
      map D (map (pairMap P Q) x) = map (pairMap P Q) (map D x) := fun P Q x ↦ by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map,
      pairMap_comp_of_apply_eq_mul P Q hD hD]
  fin_cases i
  · exact (map_sub _ _ _).trans (congrArg₂ (· - ·) (map_gaussianForm_of_apply_eq_mul hD _)
      (map_gaussianForm_of_apply_eq_mul hD _))
  · exact (map_sub _ _ _).trans (congrArg₂ (· - ·) ((hP _ _ _).trans (congrArg _ (hE _ _)))
      (hE _ _))
  · exact (map_sub _ _ _).trans (congrArg₂ (· - ·) ((hP _ _ _).trans (congrArg _ (hy _)))
      (hy _))

/-- **The charge scaling fixes the localized fluctuation activity** `F(Y; 𝒜, 𝒞)` ([NL1,
eq:rgnl-finite-activity]) when it fixes `𝓔` and `y`: `ψ ↦ 2ψ`, `ψ̄ ↦ ψ̄/2` on the fluctuation
and the old generators commutes with `sub_{Y,B}` and the shift `ψ^# ↦ ψ^# + W_k^#` (substitutions
of the pairs) and fixes the first families and the local terms. -/
theorem map_chamberFiniteActivity_of_apply_eq_mul
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    {Dκ : (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ)}
    {DG : (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hDκ : ∀ v q, Dκ v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q)
    (hDG : ∀ v q, DG v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q)
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ, map DG (E X ζ) = E X ζ) (hy : ∀ X, map DG (y X) = y X)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    map (Dκ.prodMap DG)
        (chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
          𝒳 Zf ζ Y) =
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
        Zf ζ Y := by
  unfold chamberFiniteActivity
  refine map_finiteActivity_eq_self (map (Dκ.prodMap DG)).toLinearMap _ _ _ _ _ _ _ _ _ _ Y
    (fun Y x ↦ map_prodMap_map_prodMap_id (pairMap_comp_of_apply_eq_mul _ _ hDG hDG) x)
    (fun t x ↦ map_prodMap_fluctuationShift (pairMap_comp_of_apply_eq_mul _ _ hDG hDκ).symm x)
    (fun i X t ↦ (map_prodMap_map_inr Dκ DG _).trans (congrArg _
      (map_weakenedFirstFamily_of_apply_eq_mul γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ hDG V V' Zf ζ.1
        ζ.2 hE hy i X t)))
    (fun X ↦ (map_prodMap_map_inr Dκ DG _).trans (congrArg _
      (map_localInteraction_of_apply_eq_mul _ (fun _ ↦ rfl) (fun _ ↦ rfl) hDG ν' m'
        (fun X ↦ hE X ζ) X)))

/-- **`F(Y)` is balanced** ([NL1, eq:rgnl-finite-activity] with RN1's balance requirement,
RNM1.tex:470–528): if every coefficient of `𝓔(X; ζ)` and of `y(X)` vanishes on the monomials with
unequal numbers of unbarred and barred legs, so does every coefficient of `F(Y; 𝒜, 𝒞)` in the
combined basis of the fluctuation and the old generators
(`map_chamberFiniteActivity_of_apply_eq_mul`,
`ExteriorAlgebra.map_eq_self_iff_repr_eq_zero_of_card_ne`). -/
theorem chamberFiniteActivity_repr_eq_zero_of_card_ne
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    [LinearOrder ((Fin 3 → ZMod N') × s)] (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ)
    (m' : ℂ)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ (S : Finset (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2)),
      (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card →
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (E X ζ) S = 0)
    (hy : ∀ X (S : Finset (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2)),
      (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card →
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (y X) S = 0)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K))
    (S : Finset ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2) ⊕ₗ
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2)))
    (hS : (S.filter fun j ↦ Sum.elim (fun a ↦ (ofLex a).2) (fun g ↦ (ofLex g).2)
        (ofLex j) = 0).card ≠
      (S.filter fun j ↦ Sum.elim (fun a ↦ (ofLex a).2) (fun g ↦ (ofLex g).2)
        (ofLex j) = 1).card) :
    (((Pi.basisFun ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))).reindex
        toLex).ExteriorAlgebra.repr
      (chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
        Zf ζ Y) S = 0 := by
  obtain ⟨Dκ, hDκ⟩ := exists_apply_eq_mul fun g : ((Fin 3 → ZMod N') × s) ×ₗ Fin 2 ↦
    (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  obtain ⟨DG, hDG⟩ := exists_apply_eq_mul fun g : FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ
    Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  refine (map_eq_self_iff_repr_eq_zero_of_card_ne _ _ (prodMap_reindex_basis_of_apply_eq_mul
    (fun a ↦ (ofLex a).2) (fun g ↦ (ofLex g).2) hDκ hDG) _).1 ?_ S hS
  exact map_chamberFiniteActivity_of_apply_eq_mul γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ hDκ hDG c' V V'
    bT μT hT ν' m' (fun X ζ ↦ (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun g ↦ (ofLex g).2)
      (apply_basisFun_of_apply_eq_mul hDG) _).2 (hE X ζ))
    (fun X ↦ (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun g ↦ (ofLex g).2)
      (apply_basisFun_of_apply_eq_mul hDG) _).2 (hy X)) 𝒳 Zf ζ Y

end ChamberChargeBalance

section ChamberLogBalance

open Matrix LatticeGauge LatticeGauge.Abelian Localization WeightedEven Extraction
  AffineSignedPerm Polymer EuclideanSpace

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
    (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **Reduction of the balance clause of [NL1, prop:rgnl-symmetries] for `E_k^#` to the balance of
`𝓔` and `y`** (RN1's balance requirement, RNM1.tex:470–528): if every coefficient of `𝓔(X; ζ)`
and of `y(X)` vanishes on the monomials with unequal numbers of unbarred and barred legs, so does
every coefficient of the connected logarithm `E_k^#(X; 𝒜, 𝒞)`. The charge scaling fixes the
local terms `F(z, Y)` (`map_chamberFiniteActivity_of_apply_eq_mul`), hence their lifts
(`WeightedEven.val_liftContinuous_mem`), and `repr_fluctuationActivity_eq_zero_of_card_ne` carries
the balance through the field Gaussian integral and the connected logarithm. At the chamber data
the premises are discharged by `Extraction.repr_remainderFamily_eq_zero_of_card_ne` with
`repr_map_extendByZero_extendFamily_eq_zero_of_mem_chamberActivitySpace` (`𝓔 ∈ K_k^{x,ℂ}`) and
`repr_localInteraction_eq_zero_of_card_ne` (`y`). Owed (Divergences NLM1-8.1-M′): the transport
to `E_k^*` through the reblocking, the connection scaling and `S_L`, at the source families. -/
theorem chamberFluctuationLogarithm_repr_eq_zero_of_card_ne
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ) (m' : ℂ)
    {E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)}
    (hE : ∀ X ζ (S : Finset (FirstLeg (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2)),
      (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card →
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (E X ζ) S = 0)
    (hy : ∀ X (S : Finset (FirstLeg (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2)),
      (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card →
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (y X) S = 0)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    (S : Finset (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
    (hS : (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m'
        E y 𝒳 b p₀ wW wl 𝒴 Λ X ζ) S = 0 := by
  obtain ⟨Dκ, hDκ⟩ := exists_apply_eq_mul fun g : ((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 ↦
    (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  obtain ⟨DG, hDG⟩ := exists_apply_eq_mul fun g : FirstLeg (L ^ k * (L * (M * K'))) sc s
    (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  have hF := fun Zf ζ Y ↦ map_chamberFiniteActivity_of_apply_eq_mul (N' := L * (M * K'))
    (K' := K') γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ hDκ hDG c' V V' bT μT hT ν' m'
    (fun X ζ ↦ (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun g ↦ (ofLex g).2)
      (apply_basisFun_of_apply_eq_mul hDG) _).2 (hE X ζ))
    (fun X ↦ (map_eq_self_iff_repr_eq_zero_of_card_ne _ (fun g ↦ (ofLex g).2)
      (apply_basisFun_of_apply_eq_mul hDG) _).2 (hy X)) 𝒳 Zf ζ Y
  unfold chamberFluctuationLogarithm
  refine repr_fluctuationActivity_eq_zero_of_card_ne wW _ _ wl _ _
    (fun ζ' t Φ S' hS' ↦ ?_) Λ X ζ S hS
  exact (map_eq_self_iff_repr_eq_zero_of_card_ne _ _ (prodMap_reindex_basis_of_apply_eq_mul
    (fun a ↦ (ofLex a).2) (fun g ↦ (ofLex g).2) hDκ hDG) _).1
    ((AlgHom.mem_equalizer _ _ _).1 (val_liftContinuous_mem
      (S := Subalgebra.toSubmodule (AlgHom.equalizer (map (Dκ.prodMap DG)) (AlgHom.id ℂ _)))
      (fun z ↦ (AlgHom.mem_equalizer _ _ _).2 (hF _ ζ' t.1)) Φ)) S' hS'

end ChamberLogBalance

section ChamberWitness

open Extraction LatticeGauge

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]

omit [NeZero M] [NeZero K] in
/-- **The image of `𝓔 ∈ K_k^{x,ℂ}` along `lexMap g` is balanced** (witness of the balance premises
of `chamberFiniteActivity_repr_eq_zero_of_card_ne` and
`chamberFluctuationLogarithm_repr_eq_zero_of_card_ne` at the incoming activity, with
`repr_remainderFamily_eq_zero_of_card_ne`): the balance clause of `chamberActivitySpace` passes to
the extension by zero off the domain and along `lexMap g`. -/
theorem repr_map_extendByZero_extendFamily_eq_zero_of_mem_chamberActivitySpace
    {e ε α κ R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) {κ' : Type*} [LinearOrder κ']
    [Finite (κ' ×ₗ Fin 2)] (g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) → κ')
    (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ))
    (S : Finset (κ' ×ₗ Fin 2))
    (hS : (S.filter fun i ↦ (ofLex i).2 = 0).card ≠ (S.filter fun i ↦ (ofLex i).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap g)) (extendFamily _ 𝓔 X ζ)) S = 0 := by
  obtain ⟨-, -, -, -, h5⟩ := h𝓔
  refine repr_map_extendByZero_lexMap_eq_zero_of_card_ne g (fun T hT ↦ ?_) S hS
  simp only [extendFamily, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hζ
  · exact h5 X ⟨ζ, hζ⟩ T hT
  · rw [map_zero, Finsupp.zero_apply]

end ChamberWitness

namespace Extraction

section ScaledBalance

variable {T sc T' sc' : ℕ} {s : Type*}

/-- **`S_L` commutes with the charge scalings** ([RN1, eq:rg-leg-scaling]): the block scaling of
the chamber generators is diagonal and keeps the bar label. -/
theorem chamberLegScaling_comp_of_apply_eq_mul (hT : T = T') (hsc : sc ≤ sc') (L α : ℝ)
    {c c' : ℂ} {f : (ActivityLeg T sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (ActivityLeg T sc s ×ₗ Fin 2 → ℂ)}
    {f' : (ActivityLeg T' sc' s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (ActivityLeg T' sc' s ×ₗ Fin 2 → ℂ)}
    (hf : ∀ v q, f v q = (if (ofLex q).2 = 0 then c else c') * v q)
    (hf' : ∀ v q, f' v q = (if (ofLex q).2 = 0 then c else c') * v q) :
    chamberLegScaling hT hsc L α ∘ₗ f = f' ∘ₗ chamberLegScaling hT hsc L α := by
  unfold chamberLegScaling
  rw [LinearMap.comp_assoc, monomialSubst_refl_comp_of_apply_eq_mul _ hf,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ _) (extendByZero_lexMap_comp_of_apply_eq_mul (scaleLeg hT hsc) hf hf')

/-- **The reblocked family of a balanced family is balanced** ([RN1,
eq:rg-reblocking-definition]) when the leg map commutes with the charge scalings. -/
theorem repr_reblockFamily_eq_zero_of_card_ne {C C' D D' κ κ' : Type*} [DecidableEq C']
    [LinearOrder κ] [Finite (κ ×ₗ Fin 2)] [LinearOrder κ'] [Finite (κ' ×ₗ Fin 2)]
    (𝒳 : Finset (Finset C))
    (cls : Finset C → Finset C') {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ)}
    {D₁ : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    {D₂ : (κ' ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ)}
    (hD₁ : ∀ v q, D₁ v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q)
    (hD₂ : ∀ v q, D₂ v q = (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) * v q)
    (hf : f ∘ₗ D₁ = D₂ ∘ₗ f) (scale : D' → D)
    {E : Finset C → D → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ (S : Finset (κ ×ₗ Fin 2)), (S.filter fun i ↦ (ofLex i).2 = 0).card ≠
      (S.filter fun i ↦ (ofLex i).2 = 1).card →
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (E X ζ) S = 0)
    (Y : Finset C') (ζ : D') (S : Finset (κ' ×ₗ Fin 2))
    (hS : (S.filter fun i ↦ (ofLex i).2 = 0).card ≠ (S.filter fun i ↦ (ofLex i).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr (reblockFamily 𝒳 cls f scale E Y ζ) S = 0 := by
  simp only [reblockFamily, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun X _ ↦
    repr_map_eq_zero_of_card_ne_of_comp hD₁ hD₂ hf (hE X _) S hS

end ScaledBalance

end Extraction

section ChamberScaledBalance

open Matrix LatticeGauge LatticeGauge.Abelian Localization WeightedEven Extraction
  AffineSignedPerm Polymer EuclideanSpace

variable {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
  (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
    (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
  [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
    (Fin 3 → ZMod (L * (M * K'))))]
  [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]

/-- **The balance clause of [NL1, prop:rgnl-symmetries] at the chamber activities** (reduction,
NOT the source statement: "Every monomial is balanced", QED3.tex:12276 at 31a47c5, for `E_k^#`
with the families `𝒳`, `𝒴`, `Λ` free, RV2 item 2): at the chamber data of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber` (the
normalized remainder `R` of the image of `𝓔 ∈ K_k^{x,ℂ}` on the activity legs, the local terms
`y = I(0)`, the cubes `cubeIndex (L^k M) (L K')`) at any coarse phases `ψ_c` (the source's
`e^{iqτB(z', z)}` included), for every mass `m'`, every polymer family `𝒮`
and sign `σ` of the extraction and every value of the remaining parameters, every coefficient of
`E_k^#(X; ζ)` on a monomial with unequal numbers of unbarred and barred legs vanishes. The
premises of `chamberFluctuationLogarithm_repr_eq_zero_of_card_ne` are discharged by
`repr_remainderFamily_eq_zero_of_card_ne`,
`repr_map_extendByZero_extendFamily_eq_zero_of_mem_chamberActivitySpace` and
`repr_localInteraction_eq_zero_of_card_ne`. -/
theorem chamberFluctuationLogarithm_repr_eq_zero_of_card_ne_chamber {e ε θ κd R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K'))
      M R₀ θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd R₀)
    (c' : ℝ) (V V' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (𝒮 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (σ : Finset (Fin 3 → ZMod (L * K')) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))) (X : Finset (Fin 3 → ZMod (L * K')))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    (S : Finset (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
    (hS : (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m'
        (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0
          (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X ζ)))
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) ν' m' 0)
        𝒳 b p₀ wW wl 𝒴 Λ X ζ) S = 0 := by
  refine chamberFluctuationLogarithm_repr_eq_zero_of_card_ne γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V
    V' bT μT hT ν' m' ?_ ?_ 𝒳 b p₀ wW wl 𝒴 Λ X ζ S hS
  · intro X ζ S hS
    exact repr_remainderFamily_eq_zero_of_card_ne _ (fun _ ↦ rfl) (fun _ ↦ rfl) 𝒮 ν' σ 0
      (fun X ζ S hS ↦
        repr_map_extendByZero_extendFamily_eq_zero_of_mem_chamberActivitySpace h𝓔 _ X ζ S hS)
      X ζ S hS
  · intro X S hS
    exact repr_localInteraction_eq_zero_of_card_ne _ (fun _ ↦ rfl) (fun _ ↦ rfl) ν' m'
      (fun _ _ _ ↦ by rw [Pi.zero_apply, map_zero, Finsupp.zero_apply]) X S hS

/-- **The balance clause of `E_k^* ∈ K_{k+1}^{x,ℂ}` in [NL1, prop:rgnl-scaled-correction] at the
chamber activities** (reduction, NOT the source statement: the membership of QED3.tex:12530 at
31a47c5, balance requirement of `K_{k+1}^{x,ℂ}` QED3.tex:8611–8612, with the families `𝒳`, `𝒴`,
`Λ`, `𝒳'` free, RV2 item 2). The scaled correction `E_k^*(Y; 𝒜, 𝒞) = ∑_{X̄^L = LY} S_L
E_k^#(X; 𝒜_L, 𝒞_L)` (eq:rgnl-scaled-correction, QED3.tex:12510–12514) is formed as in
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`: the
torus reblocking `X ↦ X.image (torusCoarse L K')`, the connection scaling
`connectionScale L (L^k) (M K')` and `S_L` (`chamberLegScaling`, at any scalars) after the
restriction to the activity legs, applied to `E_k^#` at the chamber data. For every mass `m'`
(in particular `m_k + m₀`) and every pair `ζ` (in particular on the level-`k+1` domain), every
coefficient of `E_k^*(Y; ζ)` on a monomial with unequal numbers of unbarred and barred legs
vanishes: the restriction and `S_L` keep the bar labels and commute with the charge scalings
(`funLeft_lexMap_comp_of_apply_eq_mul`, `chamberLegScaling_comp_of_apply_eq_mul`), so the balance
of `E_k^#` (`chamberFluctuationLogarithm_repr_eq_zero_of_card_ne_chamber`) passes to each term of
the reblock sum (`repr_reblockFamily_eq_zero_of_card_ne`). -/
theorem reblockFamily_chamberFluctuationLogarithm_repr_eq_zero_of_card_ne_chamber
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {e ε θ κd R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K'))
      M R₀ θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd R₀)
    (c' : ℝ) (V V' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (𝒮 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (σ : Finset (Fin 3 → ZMod (L * K')) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (hTL : L ^ k * (L * (M * K')) = L * L ^ k * (M * K')) (hsc : L ^ k * M ≤ L * L ^ k * M)
    (Ls αs : ℝ) (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))
    (S : Finset (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
    (hS : (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling hTL hsc Ls αs ∘ₗ LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))))))
        (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν'
            m' (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0
              (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
                ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                  FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                    (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X ζ)))
            (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) ν' m' 0)
            𝒳 b p₀ wW wl 𝒴 Λ X ζ) Y ζ) S = 0 := by
  obtain ⟨D₁, hD₁⟩ := exists_apply_eq_mul fun g : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
    (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 ↦
      (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  obtain ⟨D₂, hD₂⟩ := exists_apply_eq_mul fun g : ActivityLeg (L ^ k * (L * (M * K')))
    (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  obtain ⟨D₃, hD₃⟩ := exists_apply_eq_mul fun g : ActivityLeg (L * L ^ k * (M * K'))
    (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  refine repr_reblockFamily_eq_zero_of_card_ne _ _ hD₁ hD₃ ?_ _ (fun X ζ' S' hS' ↦
    chamberFluctuationLogarithm_repr_eq_zero_of_card_ne_chamber γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁
      h𝓔 c' V V' bT μT hT ν' m' 𝒮 σ 𝒳 b p₀ wW wl 𝒴 Λ X ζ' S' hS') Y ζ S hS
  rw [LinearMap.comp_assoc, funLeft_lexMap_comp_of_apply_eq_mul _ hD₂ hD₁,
    ← LinearMap.comp_assoc, chamberLegScaling_comp_of_apply_eq_mul hTL hsc Ls αs hD₂ hD₃,
    LinearMap.comp_assoc]

end ChamberScaledBalance

end AbelianGauge


end
