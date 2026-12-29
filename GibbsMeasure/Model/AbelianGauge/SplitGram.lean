/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CrossingInsertion
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectedInsertion
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GeneratorSupport

/-!
# The Grassmann Gram expansion of the chamber fermion at a split mirror

Let `S` be a split of the chamber sites by a mirror (`AffineSignedPerm.ChamberSplit`), with the
upper chamber sites `U` and the reflection `θ`. Its **Grassmann reflection**
`Θ ξ = reverse (Θ₀ ξ)`, `Θ₀` the antilinear substitution `ψ_α(y) ↦ -∑_β ψ̄_β(θ y) J_{βα}`,
`ψ̄_α(y) ↦ -∑_β J_{αβ} ψ_β(θ y)` with `J = γ_{m̂}` the spin matrix of the unit normal
(`grassmannReflection`, [LP1] `eq:reg-grassmann-reflection`), carries the Grassmann algebra of the
upper sites to that of the lower sites. For even elements `ξ, ξ'` of the upper algebra (`upperEmb`)
the twisted chamber action (the bonds crossing the second mirror reversed, `twistedDirac`) gives the
**Gram expansion** ([LP1] `eq:reg-two-crossings`, `eq:reg-half-berezin`)

  `∫ e^{-S_tw(v)} Θ(ξ') ξ = ∑ₜ cₜ(v) (∫ e^{-S₊(θ* v)} ξ' ζₜ)⋆ ∫ e^{-S₊(v)} ξ ζₜ`

(`berezin_exp_twistedDirac_mul_eq_sum`), `S₊` the action of the bonds between upper sites
(`upperMatrix`), `ζₜ` the products of the crossing modes and `cₜ(v)` the products of their phases
(`crossCoeff`). For `ξ = ξ' = 1` it is `det_twistedDirac_eq_sum`.

The proof transports the chamber generators to two copies of the enumerated upper components
(`splitSubst`): the relabeling `blockEquiv` followed by the spin matrix `-J` on the reflected copy
(`blockSpin`). It preserves the Berezin integral (`berezin_map_splitSubst`), carries the twisted
action to the block form of `det_twistedDirac_eq_det_fromBlocks` (`map_splitSubst_gaussianForm`),
the upper algebra to the upper copy (`splitSubst_upperEmb`) and the Grassmann reflection of the
upper algebra to the reflected lower copy (`map_splitSubst_reflect_map_upperEmb`), where the
expansion is `ExteriorAlgebra.berezin_exp_fromBlocks_mul_eq_sum`.

## Main definitions

* `AffineSignedPerm.ChamberSplit.blockEquiv`, `blockSpin`, `splitSubst`: the transport.
* `AffineSignedPerm.ChamberSplit.upperEmb`: the generators of the upper chamber sites, enumerated.
* `CubicalCochain.LatticeReflection.grassmannReflect`: the Grassmann reflection `Θ`.
* `AffineSignedPerm.ChamberSplit.blockMatrix`: the reflected block form of the twisted action.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.1–3.3: `eq:reg-grassmann-reflection`, `eq:reg-two-crossings`, `eq:reg-half-berezin`.
* [M] the QED₃ manuscript, Proposition 4.1, (4.3)–(4.5).
-/

@[expose] public section

noncomputable section

open Matrix ExteriorAlgebra
open scoped Kronecker

namespace ExteriorAlgebra

variable {R κ κ' : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']

omit [LinearOrder κ] [Fintype κ'] [LinearOrder κ'] in
/-- The `ψ` components of a substitution: `(pairMap P Q v)(k, 0) = ∑ⱼ P k j v(j, 0)`. -/
theorem pairMap_apply_toLex_zero (P Q : Matrix κ' κ R) (v : κ ×ₗ Fin 2 → R) (k : κ') :
    pairMap P Q v (toLex (k, 0)) = ∑ j, P k j * v (toLex (j, 0)) := by
  simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
  simp only [blockDiagonal_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp toLex]
  simp [Fintype.sum_prod_type]

omit [LinearOrder κ] [Fintype κ'] [LinearOrder κ'] in
/-- The `ψ̄` components of a substitution: `(pairMap P Q v)(k, 1) = ∑ⱼ Q k j v(j, 1)`. -/
theorem pairMap_apply_toLex_one (P Q : Matrix κ' κ R) (v : κ ×ₗ Fin 2 → R) (k : κ') :
    pairMap P Q v (toLex (k, 1)) = ∑ j, Q k j * v (toLex (j, 1)) := by
  simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
  simp only [blockDiagonal_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp toLex]
  simp [Fintype.sum_prod_type]

omit [Fintype κ] [Fintype κ'] [LinearOrder κ] [LinearOrder κ'] in
/-- The coordinates of a relabeled vector. -/
theorem relabel_apply (e : κ ≃ κ') (v : κ ×ₗ Fin 2 → R) (k : κ') (c : Fin 2) :
    relabel e v (toLex (k, c)) = v (toLex (e.symm k, c)) := by
  simp [relabel, LinearMap.funLeft_apply]

end ExteriorAlgebra

namespace AffineSignedPerm

section Coord

variable {n : ℕ} {X : Type*} [DecidableEq X] [Fintype X] {s : Type*} [Fintype s] [DecidableEq s]
  {θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))}

/-- **The `ψ` components of the reflected generators**: for an involution `θ`,
`(Θ₀ w)(a, 0) = -∑_α (w((θ a, α), 1))⋆ J_{α a}`. -/
theorem grassmannReflection_apply_zero (hθ : Function.Involutive θ) (J : Matrix s s ℂ)
    (w : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    grassmannReflection θ J w (toLex (a, 0)) =
      -∑ α, star (w (toLex ((θ a.1, α), 1))) * J α a.2 := by
  simp only [grassmannReflection, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, reflImage]
  rw [← Equiv.sum_comp toLex]
  simp only [ofLex_toLex, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [fieldPsi, fieldPsiBar, Pi.single_apply, Fin.isValue, RCLike.star_def, ↓reduceIte,
    Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg, one_ne_zero,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true, and_false, mul_ite, mul_one, mul_zero,
    Finset.sum_neg_distrib, neg_inj, zero_ne_one, Finset.sum_const_zero, zero_add,
    neg_zero]
  have key (y : X × SignedPerm (Fin (n + 1))) (x2 : s) :
      (∑ x3, if a = (θ y, x3) then J x2 x3 else 0) = if y = θ a.1 then J x2 a.2 else 0 := by
    by_cases hy : y = θ a.1
    · subst hy
      rw [ite_eq_left rfl, hθ, Finset.sum_eq_single a.2 (fun b _ hb ↦ ite_eq_right fun h ↦ hb
        (congrArg Prod.snd h).symm) (by simp)]
      simp
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun x3 _ ↦ ite_eq_right fun h ↦ hy ?_
      rw [show a.1 = θ y from congrArg Prod.fst h, hθ]
  simp only [key, mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type (f := fun y : X × SignedPerm (Fin (n + 1)) ↦ ∑ x2 : s,
    if y = θ a.1 then (starRingEnd ℂ) (w (toLex ((y, x2), 1))) * J x2 a.2 else 0)]
  rw [Finset.sum_eq_single (θ a.1) (fun y _ hy ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hy)
    (by simp)]
  simp

/-- **The `ψ̄` components of the reflected generators**: for an involution `θ`,
`(Θ₀ w)(a, 1) = -∑_β (w((θ a, β), 0))⋆ J_{a β}`. -/
theorem grassmannReflection_apply_one (hθ : Function.Involutive θ) (J : Matrix s s ℂ)
    (w : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    grassmannReflection θ J w (toLex (a, 1)) =
      -∑ β, star (w (toLex ((θ a.1, β), 0))) * J a.2 β := by
  simp only [grassmannReflection, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, reflImage]
  rw [← Equiv.sum_comp toLex]
  simp only [ofLex_toLex, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [fieldPsi, fieldPsiBar, Pi.single_apply, Fin.isValue, RCLike.star_def, ↓reduceIte,
    Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg, one_ne_zero,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true, and_false, mul_ite, mul_one, mul_zero,
    Finset.sum_neg_distrib, neg_inj, Finset.sum_const_zero, add_zero,
    neg_zero]
  have key (y : X × SignedPerm (Fin (n + 1))) (x2 : s) :
      (∑ x3, if a = (θ y, x3) then J x3 x2 else 0) = if y = θ a.1 then J a.2 x2 else 0 := by
    by_cases hy : y = θ a.1
    · subst hy
      rw [ite_eq_left rfl, hθ, Finset.sum_eq_single a.2 (fun b _ hb ↦ ite_eq_right fun h ↦ hb
        (congrArg Prod.snd h).symm) (by simp)]
      simp
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun x3 _ ↦ ite_eq_right fun h ↦ hy ?_
      rw [show a.1 = θ y from congrArg Prod.fst h, hθ]
  simp only [key, mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type (f := fun y : X × SignedPerm (Fin (n + 1)) ↦ ∑ x2 : s,
    if y = θ a.1 then (starRingEnd ℂ) (w (toLex ((y, x2), 0))) * J a.2 x2 else 0)]
  rw [Finset.sum_eq_single (θ a.1) (fun y _ hy ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hy)
    (by simp)]
  simp

end Coord

end AffineSignedPerm

namespace AffineSignedPerm.ChamberSplit

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {p : (Fin (n + 1) → ℤ) →+ X} (S : ChamberSplit p) {s : Type*} [Fintype s] [DecidableEq s]

/-! ### The transport to two copies of the upper components -/

/-- **The block splitting** of the chamber spinor components: a reflected lower component
`(θ y, α)` goes to the enumeration of `(y, α)` in the lower copy `inl`, an upper component to its
enumeration in the upper copy `inr`. -/
def blockEquiv : (X × SignedPerm (Fin (n + 1))) × s ≃
    Fin (Fintype.card (S.Up × s)) ⊕ₗ Fin (Fintype.card (S.Up × s)) :=
  S.splitEquiv.trans ((Equiv.sumCongr S.compEquiv S.compEquiv).trans toLex)

omit [DecidableEq X] [DecidableEq s] in
theorem blockEquiv_symm_inr (k : Fin (Fintype.card (S.Up × s))) :
    S.blockEquiv.symm (toLex (Sum.inr k)) =
      ((S.compEquiv.symm k).1.1, (S.compEquiv.symm k).2) := by
  simp [blockEquiv]

omit [DecidableEq X] [DecidableEq s] in
theorem blockEquiv_chamberReflect (y : S.Up) (α : s) :
    S.blockEquiv (chamberReflect S.refl y.1, α) = toLex (Sum.inl (S.compEquiv (y, α))) := by
  have h : chamberReflect S.refl y.1 ∉ S.upper :=
    fun h ↦ (S.chamberReflect_mem_upper_iff y.1).1 h y.2
  simp only [blockEquiv, Equiv.trans_apply, splitEquiv, Equiv.coe_fn_mk, h, dite_false,
    Equiv.sumCongr_apply, Sum.map_inl]
  congr
  exact chamberReflect_chamberReflect S.refl y.1

variable (γ : Fin (n + 1) → Matrix s s ℂ)

/-- **The block spin matrix**: `-J` on the reflected copy, `1` on the upper copy. -/
def blockSpin : Matrix (Fin (Fintype.card (S.Up × s)) ⊕ₗ Fin (Fintype.card (S.Up × s)))
    (Fin (Fintype.card (S.Up × s)) ⊕ₗ Fin (Fintype.card (S.Up × s))) ℂ :=
  reindex toLex toLex
    (fromBlocks (-(S.spinReflUp γ).submatrix S.compEquiv.symm S.compEquiv.symm) 0 0 1)

omit [DecidableEq s] in
theorem blockSpin_inl_inl (k k' : Fin (Fintype.card (S.Up × s))) :
    S.blockSpin γ (toLex (Sum.inl k)) (toLex (Sum.inl k')) =
      -S.spinReflUp γ (S.compEquiv.symm k) (S.compEquiv.symm k') := by
  simp [blockSpin]

omit [DecidableEq s] in
theorem blockSpin_inl_inr (k k' : Fin (Fintype.card (S.Up × s))) :
    S.blockSpin γ (toLex (Sum.inl k)) (toLex (Sum.inr k')) = 0 := by
  simp [blockSpin]

omit [DecidableEq s] in
theorem blockSpin_inr_inl (k k' : Fin (Fintype.card (S.Up × s))) :
    S.blockSpin γ (toLex (Sum.inr k)) (toLex (Sum.inl k')) = 0 := by
  simp [blockSpin]

omit [DecidableEq s] in
theorem blockSpin_inr_inr (k k' : Fin (Fintype.card (S.Up × s))) :
    S.blockSpin γ (toLex (Sum.inr k)) (toLex (Sum.inr k')) =
      (1 : Matrix (Fin (Fintype.card (S.Up × s))) (Fin (Fintype.card (S.Up × s))) ℂ) k k' := by
  simp [blockSpin]

variable {γ} in
include S in
theorem det_blockSpin_mul_self
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) :
    (S.blockSpin γ).det * (S.blockSpin γ).det = 1 := by
  rw [blockSpin, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one, ← det_mul,
    neg_mul_neg, submatrix_mul_equiv, S.spinReflUp_mul_self γ hγγ, submatrix_one_equiv, det_one]

/-- **The transport of the chamber generators** to the two copies: the relabeling `blockEquiv`
followed by the spin matrix `-J` on the reflected copy. -/
def splitSubst : (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
    ((Fin (Fintype.card (S.Up × s)) ⊕ₗ Fin (Fintype.card (S.Up × s))) ×ₗ Fin 2 → ℂ) :=
  pairMap (S.blockSpin γ)ᵀ (S.blockSpin γ) ∘ₗ (relabel S.blockEquiv).toLinearMap

/-- **The generators of the upper chamber sites**, in the enumeration of the upper components. -/
def upperEmb : (Fin (Fintype.card (S.Up × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
    (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  (relabel S.blockEquiv).symm.toLinearMap ∘ₗ inrBlock

omit [DecidableEq X] [DecidableEq s] in
open Classical in
theorem upperEmb_apply (x : Fin (Fintype.card (S.Up × s)) ×ₗ Fin 2 → ℂ)
    (a : (X × SignedPerm (Fin (n + 1))) × s) (c : Fin 2) :
    S.upperEmb x (toLex (a, c)) =
      if h : a.1 ∈ S.upper then x (toLex (S.compEquiv (⟨a.1, h⟩, a.2), c)) else 0 := by
  rw [upperEmb, LinearMap.comp_apply, LinearEquiv.coe_coe, relabel_symm_apply, relabel_apply,
    Equiv.symm_symm]
  by_cases h : a.1 ∈ S.upper
  · simp [blockEquiv, splitEquiv, h, inrBlock_apply_inr]
  · simp [blockEquiv, splitEquiv, h, inrBlock_apply_inl]

omit [DecidableEq X] [DecidableEq s] in
theorem blockEquiv_symm_inl (k : Fin (Fintype.card (S.Up × s))) :
    S.blockEquiv.symm (toLex (Sum.inl k)) =
      (chamberReflect S.refl (S.compEquiv.symm k).1.1, (S.compEquiv.symm k).2) := by
  simp [blockEquiv]

omit [DecidableEq s] in
/-- **The upper algebra goes to the upper copy.** -/
theorem splitSubst_upperEmb (x : Fin (Fintype.card (S.Up × s)) ×ₗ Fin 2 → ℂ) :
    S.splitSubst γ (S.upperEmb x) = inrBlock x := by
  have h : S.splitSubst γ ∘ₗ S.upperEmb = inrBlock := by
    refine (Pi.basisFun ℂ _).ext fun q ↦ ?_
    obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
    rw [Pi.basisFun_apply, LinearMap.comp_apply, upperEmb, LinearMap.comp_apply, splitSubst,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, inrBlock_single]
    simp only [ofLex_toLex]
    ext q'
    obtain ⟨⟨l, c'⟩, rfl⟩ := toLex.surjective q'
    fin_cases c <;> fin_cases c' <;> obtain ⟨l | l, rfl⟩ := toLex.surjective l <;>
      simp [pairMap_apply_toLex_zero, pairMap_apply_toLex_one, Pi.single_apply,
        blockSpin_inl_inr, blockSpin_inr_inr, blockSpin_inr_inl, Matrix.one_apply, eq_comm (a := l)]
  exact LinearMap.congr_fun h x

variable {γ} in
/-- **The Grassmann reflection of the upper generators is the reflected lower copy**:
`Ψ (Θ₀ (U x)) = inl (pairConj x)`, since `J² = 1`. -/
theorem splitSubst_grassmannReflection_upperEmb
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (x : Fin (Fintype.card (S.Up × s)) ×ₗ Fin 2 → ℂ) :
    S.splitSubst γ (grassmannReflection (chamberReflect S.refl) (S.spinRefl γ) (S.upperEmb x)) =
      inlBlock (pairConj x) := by
  have hθ : Function.Involutive (chamberReflect S.refl) := chamberReflect_involutive S.refl
  have hJJ : S.spinRefl γ * S.spinRefl γ = 1 :=
    spinMatrix_mul_self_of_dotProduct hγγ S.unitNormal_dotProduct_self
  ext q
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective q
  obtain ⟨k | k, rfl⟩ := toLex.surjective j <;> fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, splitSubst, LinearMap.comp_apply, LinearEquiv.coe_coe,
      pairMap_apply_toLex_zero, transpose_apply, relabel_apply]
    rw [← Equiv.sum_comp toLex, Fintype.sum_sum_type]
    simp only [blockSpin_inl_inl, blockSpin_inr_inl, zero_mul, Finset.sum_const_zero, add_zero,
      blockEquiv_symm_inl, grassmannReflection_apply_zero hθ, hθ _]
    refine (Fintype.sum_equiv S.compEquiv.symm _ (fun z : S.Up × s ↦
      S.spinReflUp γ z (S.compEquiv.symm k) * ∑ α, star (x (toLex (S.compEquiv (z.1, α), 1))) *
        S.spinRefl γ α z.2) (fun z ↦ ?_)).trans ?_
    · rw [neg_mul_neg]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [S.upperEmb_apply, Subtype.coe_prop, dite_true]
    · simp only [spinReflUp, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
        one_mul, zero_mul]
      rw [Finset.sum_eq_single (S.compEquiv.symm k).1 (fun b _ hb ↦ Finset.sum_eq_zero
        fun _ _ ↦ ite_eq_right hb) (by simp)]
      simp only [ite_true, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h (α : s) : ∑ β, S.spinRefl γ β (S.compEquiv.symm k).2 *
          (star (x (toLex (S.compEquiv ((S.compEquiv.symm k).1, α), 1))) * S.spinRefl γ α β) =
          star (x (toLex (S.compEquiv ((S.compEquiv.symm k).1, α), 1))) *
            (S.spinRefl γ * S.spinRefl γ) α (S.compEquiv.symm k).2 := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ by ring
      simp only [h, hJJ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Prod.mk.eta, Equiv.apply_symm_apply, inlBlock_apply_inl]
      simp [pairConj]
  · simp only [Fin.mk_one, Fin.isValue, splitSubst, LinearMap.comp_apply, LinearEquiv.coe_coe,
      pairMap_apply_toLex_one, relabel_apply]
    rw [← Equiv.sum_comp toLex, Fintype.sum_sum_type]
    simp only [blockSpin_inl_inl, blockSpin_inl_inr, zero_mul, Finset.sum_const_zero, add_zero,
      blockEquiv_symm_inl, grassmannReflection_apply_one hθ, hθ _]
    refine (Fintype.sum_equiv S.compEquiv.symm _ (fun z : S.Up × s ↦
      S.spinReflUp γ (S.compEquiv.symm k) z * ∑ β, star (x (toLex (S.compEquiv (z.1, β), 0))) *
        S.spinRefl γ z.2 β) (fun z ↦ ?_)).trans ?_
    · rw [neg_mul_neg]
      congr 1
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [S.upperEmb_apply, Subtype.coe_prop, dite_true]
    · simp only [spinReflUp, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
        one_mul, zero_mul]
      rw [Finset.sum_eq_single (S.compEquiv.symm k).1 (fun b _ hb ↦ Finset.sum_eq_zero
        fun _ _ ↦ ite_eq_right fun h ↦ hb h.symm) (by simp)]
      simp only [ite_true, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h (β : s) : ∑ α, S.spinRefl γ (S.compEquiv.symm k).2 α *
          (star (x (toLex (S.compEquiv ((S.compEquiv.symm k).1, β), 0))) * S.spinRefl γ α β) =
          star (x (toLex (S.compEquiv ((S.compEquiv.symm k).1, β), 0))) *
            (S.spinRefl γ * S.spinRefl γ) (S.compEquiv.symm k).2 β := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by ring
      simp only [h, hJJ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Prod.mk.eta, Equiv.apply_symm_apply, inlBlock_apply_inl]
      simp [pairConj]
  · simp only [Fin.zero_eta, Fin.isValue, splitSubst, LinearMap.comp_apply, LinearEquiv.coe_coe,
      pairMap_apply_toLex_zero, transpose_apply, relabel_apply]
    rw [← Equiv.sum_comp toLex, Fintype.sum_sum_type]
    have hlow : chamberReflect S.refl (S.compEquiv.symm k).1.1 ∉ S.upper :=
      fun h ↦ (S.chamberReflect_mem_upper_iff _).1 h (S.compEquiv.symm k).1.2
    simp [blockSpin_inl_inr, blockSpin_inr_inr, Matrix.one_apply, blockEquiv_symm_inr,
      grassmannReflection_apply_zero hθ, S.upperEmb_apply, hlow, inlBlock_apply_inr]
  · simp only [Fin.mk_one, Fin.isValue, splitSubst, LinearMap.comp_apply, LinearEquiv.coe_coe,
      pairMap_apply_toLex_one, relabel_apply]
    rw [← Equiv.sum_comp toLex, Fintype.sum_sum_type]
    have hlow : chamberReflect S.refl (S.compEquiv.symm k).1.1 ∉ S.upper :=
      fun h ↦ (S.chamberReflect_mem_upper_iff _).1 h (S.compEquiv.symm k).1.2
    simp [blockSpin_inr_inl, blockSpin_inr_inr, Matrix.one_apply, blockEquiv_symm_inr,
      grassmannReflection_apply_one hθ, S.upperEmb_apply, hlow, inlBlock_apply_inr]

/-! ### The Grassmann reflection -/

/-- **The Grassmann reflection** `Θ ξ = reverse (Θ₀ ξ)` of the chamber fields at the mirror of a
lattice reflection `θ` with integer normal `m` ([LP1] `eq:reg-grassmann-reflection`): antilinear,
reversing products, with `Θ₀ ψ_α(y) = -∑_β ψ̄_β(θ y) J_{βα}` and
`Θ₀ ψ̄_α(y) = -∑_β J_{αβ} ψ_β(θ y)`, `J = γ_{m̂}`. It depends on the mirror only through
`(θ, m)`; at a split `S` it is `S.refl.grassmannReflect S.normal γ`. -/
def _root_.CubicalCochain.LatticeReflection.grassmannReflect
    (θ : CubicalCochain.LatticeReflection fun μ ↦ p (Pi.single μ 1)) (m : Fin (n + 1) → ℤ)
    (γ : Fin (n + 1) → Matrix s s ℂ)
    (ξ : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  CliffordAlgebra.reverse
    (mapSemilinear (grassmannReflection (chamberReflect θ) (spinMatrix γ (unitNormal m))) ξ)

variable {γ} in
/-- **The reflection of the upper algebra is the reflected lower copy**:
`Ψ (Θ (U g)) = inl (reverse (pairConj g))`. -/
theorem map_splitSubst_reflect_map_upperEmb
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (g : ExteriorAlgebra ℂ (Fin (Fintype.card (S.Up × s)) ×ₗ Fin 2 → ℂ)) :
    map (S.splitSubst γ) (S.refl.grassmannReflect S.normal γ (map S.upperEmb g)) =
      map inlBlock (CliffordAlgebra.reverse (mapSemilinear pairConj g)) := by
  have h : ((ExteriorAlgebra.map (S.splitSubst γ)).toRingHom.comp
      (mapSemilinear (grassmannReflection (chamberReflect S.refl) (S.spinRefl γ)))).comp
        (ExteriorAlgebra.map S.upperEmb).toRingHom =
      (ExteriorAlgebra.map (inlBlock (β := Fin (Fintype.card (S.Up × s))))).toRingHom.comp
        (mapSemilinear pairConj) := by
    apply ringHom_ext
    · intro r
      simp
    · intro m
      simp [S.splitSubst_grassmannReflection_upperEmb hγγ]
  rw [CubicalCochain.LatticeReflection.grassmannReflect, map_reverse, map_reverse]
  congr 1
  exact RingHom.congr_fun h g

omit [DecidableEq s] in
/-- **The upper algebra goes to the upper copy**, as algebras. -/
theorem map_splitSubst_map_upperEmb
    (g : ExteriorAlgebra ℂ (Fin (Fintype.card (S.Up × s)) ×ₗ Fin 2 → ℂ)) :
    map (S.splitSubst γ) (map S.upperEmb g) =
      map (inrBlock (α := Fin (Fintype.card (S.Up × s)))) g := by
  rw [← AlgHom.comp_apply, map_comp_map]
  congr 2
  exact LinearMap.ext (S.splitSubst_upperEmb γ)

/-! ### The reflected block form of the twisted action -/

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

variable {γ} in
/-- **The transport preserves the Berezin integral**: `det (-J ⊕ 1)² = 1`. -/
theorem berezin_map_splitSubst
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    berezin (Pi.basisFun ℂ _) (map (S.splitSubst γ) x) = berezin (Pi.basisFun ℂ _) x := by
  rw [splitSubst, ← map_comp_map, AlgHom.comp_apply, berezin_map_pairMap, berezin_map_relabel,
    det_transpose]
  convert one_mul _
  convert S.det_blockSpin_mul_self hγγ


variable (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The reflected block form** of the twisted chamber action in the enumeration of the upper
components: `[[A(θ* v)ᴴ, -∑ ū G Gᴴ], [∑ u G Gᴴ, A(v)]]` ([M] (4.2)–(4.3)). -/
def blockMatrix (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    Matrix (Fin (Fintype.card (S.Up × s)) ⊕ₗ Fin (Fintype.card (S.Up × s)))
      (Fin (Fintype.card (S.Up × s)) ⊕ₗ Fin (Fintype.card (S.Up × s))) ℂ :=
  reindex toLex toLex (fromBlocks (S.upperMatrix γ w ρ M (reflectLinkField S.refl v))ᴴ
    (-∑ j, S.coeffPsi v (S.modeEquiv.symm j) •
      vecMulVec (S.siteColumn (S.gramPsi γ w ρ) (S.modeEquiv.symm j) ∘ S.compEquiv.symm)
        (star (S.siteColumn (S.gramPsi γ w ρ) (S.modeEquiv.symm j) ∘ S.compEquiv.symm)))
    (∑ j, S.coeffPsiBar v (S.modeEquiv.symm j) •
      vecMulVec (S.siteColumn (S.gramPsiBar γ w ρ) (S.modeEquiv.symm j) ∘ S.compEquiv.symm)
        (star (S.siteColumn (S.gramPsiBar γ w ρ) (S.modeEquiv.symm j) ∘ S.compEquiv.symm)))
    (S.upperMatrix γ w ρ M v))

theorem reindex_mul_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (A B : Matrix ι ι ℂ) : reindex e e A * reindex e e B = reindex e e (A * B) := by
  simp only [reindex_apply, submatrix_mul_equiv]

variable {γ w ρ} in
/-- **The transport carries the twisted action to its reflected block form**
([M] (4.2)–(4.3), `det_twistedDirac_eq_det_fromBlocks` at the level of quadratic forms). -/
theorem map_splitSubst_gaussianForm
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : |ρ| ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (v : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    map (S.splitSubst γ) (gaussianForm (S.twistedDirac γ w ρ M v)) =
      gaussianForm (S.blockMatrix γ w ρ M v) := by
  set E : (S.Up × s) ⊕ (S.Up × s) ≃
      Fin (Fintype.card (S.Up × s)) ⊕ₗ Fin (Fintype.card (S.Up × s)) :=
    (Equiv.sumCongr S.compEquiv S.compEquiv).trans toLex with hE
  set Λ : Matrix ((S.Up × s) ⊕ (S.Up × s)) ((S.Up × s) ⊕ (S.Up × s)) ℂ :=
    fromBlocks (-S.spinReflUp γ) 0 0 1 with hΛ
  have hΛE : S.blockSpin γ = reindex E E Λ := by
    ext i j
    obtain ⟨i | i, rfl⟩ := toLex.surjective i <;> obtain ⟨j | j, rfl⟩ := toLex.surjective j <;>
      simp [blockSpin, E, Λ, Matrix.one_apply]
  have hT : reindex S.blockEquiv S.blockEquiv (S.twistedDirac γ w ρ M v) =
      reindex E E (reindex S.splitEquiv S.splitEquiv (S.twistedDirac γ w ρ M v)) := by
    ext i j
    simp [reindex_apply, blockEquiv, E]
  have hEE (A : Matrix ((S.Up × s) ⊕ (S.Up × s)) ((S.Up × s) ⊕ (S.Up × s)) ℂ) :
      reindex E E A = reindex toLex toLex
        (reindex (Equiv.sumCongr S.compEquiv S.compEquiv)
          (Equiv.sumCongr S.compEquiv S.compEquiv) A) := by
    ext i j
    simp [reindex_apply, E]
  have key : Λ * reindex S.splitEquiv S.splitEquiv (S.twistedDirac γ w ρ M v) * Λ =
      fromBlocks (S.upperBlock γ w ρ M (reflectLinkField S.refl v))ᴴ
        (-∑ m, S.coeffPsi v m • vecMulVec (S.siteColumn (S.gramPsi γ w ρ) m)
          (star (S.siteColumn (S.gramPsi γ w ρ) m)))
        (∑ m, S.coeffPsiBar v m • vecMulVec (S.siteColumn (S.gramPsiBar γ w ρ) m)
          (star (S.siteColumn (S.gramPsiBar γ w ρ) m)))
        (S.upperBlock γ w ρ M v) := by
    rw [hΛ, S.reindex_twistedDirac, fromBlocks_multiply, fromBlocks_multiply,
      ← S.spinReflUp_mul_of_twistedDirac_lower_mul M hγγ hγ v,
      ← S.spinReflUp_mul_of_twistedDirac_lowerUpper M hγγ hγ hρ hw v,
      ← S.neg_of_twistedDirac_upperLower_mul M hγγ hγ hρ hw v,
      ← S.of_twistedDirac_upper]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hB : reindex E E (fromBlocks (S.upperBlock γ w ρ M (reflectLinkField S.refl v))ᴴ
        (-∑ m, S.coeffPsi v m • vecMulVec (S.siteColumn (S.gramPsi γ w ρ) m)
          (star (S.siteColumn (S.gramPsi γ w ρ) m)))
        (∑ m, S.coeffPsiBar v m • vecMulVec (S.siteColumn (S.gramPsiBar γ w ρ) m)
          (star (S.siteColumn (S.gramPsiBar γ w ρ) m)))
        (S.upperBlock γ w ρ M v)) = S.blockMatrix γ w ρ M v := by
    rw [blockMatrix, hEE]
    congr 1
    ext (i | i) (j | j)
    · simp [upperMatrix, conjTranspose_apply]
    · simp only [reindex_apply, submatrix_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.sum_apply,
        Matrix.smul_apply, vecMulVec_apply, Function.comp_apply, Pi.star_apply]
      rw [← (S.modeEquiv).symm.sum_comp]
    · simp only [reindex_apply, submatrix_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, fromBlocks_apply₂₁, Matrix.sum_apply,
        Matrix.smul_apply, vecMulVec_apply, Function.comp_apply, Pi.star_apply]
      rw [← (S.modeEquiv).symm.sum_comp]
    · simp [upperMatrix]
  rw [splitSubst, ← map_comp_map, AlgHom.comp_apply, map_relabel_gaussianForm,
    map_pairMap_gaussianForm, transpose_transpose, hT, hΛE, reindex_mul_reindex,
    reindex_mul_reindex, key, hB]

/-! ### The Gram expansion -/

variable {γ w ρ} in
/-- **The Grassmann Gram expansion of the twisted chamber fermion at a split mirror** ([LP1]
`eq:reg-two-crossings`, `eq:reg-half-berezin`, [M] Proposition 4.1 with insertions): for even
elements `g', g` of the upper algebra,
`∫ e^{-S_tw(v)} Θ(U g') U g = ∑ₜ cₜ(v) (∫ e^{-S₊(θ* v)} g' ζₜ)⋆ ∫ e^{-S₊(v)} g ζₜ`. -/
theorem berezin_exp_twistedDirac_mul_eq_sum
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : |ρ| ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {g' g : ExteriorAlgebra ℂ (Fin (Fintype.card (S.Up × s)) ×ₗ Fin 2 → ℂ)}
    (hg' : g' ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (Fin (Fintype.card (S.Up × s)) ×ₗ Fin 2 → ℂ)))
    (hg : g ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (Fin (Fintype.card (S.Up × s)) ×ₗ Fin 2 → ℂ))) :
    berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm (S.twistedDirac γ w ρ M v)) *
        (S.refl.grassmannReflect S.normal γ (ExteriorAlgebra.map S.upperEmb g') *
          ExteriorAlgebra.map S.upperEmb g)) =
      ∑ t, (∏ m ∈ t, S.crossCoeff v m) *
        star (insertionMoment (S.upperMatrix γ w ρ M (reflectLinkField S.refl v)) g'
          (S.crossModes γ w ρ t)) *
        insertionMoment (S.upperMatrix γ w ρ M v) g (S.crossModes γ w ρ t) := by
  rw [← S.berezin_map_splitSubst hγγ, map_mul (ExteriorAlgebra.map (S.splitSubst γ)),
    map_mul (ExteriorAlgebra.map (S.splitSubst γ)),
    IsNilpotent.map_exp (isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ _) two_ne_zero
      (gaussianForm_mem_exteriorPower _)),
    S.map_splitSubst_gaussianForm M hγγ hγ hρ hw, S.map_splitSubst_reflect_map_upperEmb hγγ,
    S.map_splitSubst_map_upperEmb]
  simp only [crossCoeff, crossModes]
  exact berezin_exp_fromBlocks_mul_eq_sum _ _ _ _ _ _ hg' hg

end AffineSignedPerm.ChamberSplit
