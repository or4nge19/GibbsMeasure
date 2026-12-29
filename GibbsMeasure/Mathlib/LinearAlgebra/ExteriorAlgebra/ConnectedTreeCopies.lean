/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTree
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WickComparison
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Cycle
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.Gram
public import GibbsMeasure.Mathlib.Order.Partition.Finpartition

/-!
# Copies of the generators: the replica collapse and the tree functionals of one and two elements

The identity Gaussian of a pair substitution `ψ ↦ P ψ`, `ψ̄ ↦ Q ψ̄` sees the substitution only
through its kernel `Pᵀ Q`, even when the two substitutions integrate over different modes
(`diagonalGaussianMoment_one_map_pairMap_eq_of_transpose_mul_eq`; Wick's theorem, no
invertibility). For `n` copies `Ψ^{(i)}` of the generators with the covariance `G` between any two
copies, this gives:

* `replicaExpectation_map_extendByZero_copy`: one copy `F(Ψ^{(i)})` has the Gaussian expectation
  of `F` whenever the weight of the pair `{i, i}` is `1`;
* `replicaExpectation_list_prod_copies` (**the replica collapse**): with all weights `1`, the
  ordered product of the copies `F_i(Ψ^{(i)})` has the Gaussian expectation of `F_1 ⋯ F_n`;
* `replicaTreeSum_singleton`: the block term of one replica is the expectation with weight `1` on
  its own pair only;
* `connectedTree_fin_one`: `T_1(F) = ⟨F⟩_G`;
* `connectedTree_fin_two`: for even `F_1, F_2`, `T_2(F_1, F_2) = ⟨F_1 F_2⟩_G - ⟨F_1⟩_G ⟨F_2⟩_G`,
  the truncated expectation.

Here `⟨·⟩_G` is the replicated expectation with one replica and weight `1`, the normalised
Gaussian of covariance `G`. The extension by zero along an injection of the modes is the pair
substitution by its incidence matrix (`extendByZero_linearMap_lexMap_eq_pairMap`), and a copy
lies in the subalgebra of the modes of its replica (`map_extendByZero_copy_mem_modeSubalgebra`).

## Searches

The comparisons of the Gaussian integrals of two substitutions in this directory
(`berezin_exp_gaussianForm_mul_map_eq_of_gaussianMoment_eq`,
`gaussianMoment_diagonal_pairMap_eq_of_barSwap`; declaration search for the statements on
`gaussianMoment` and `diagonalGaussianMoment`) integrate both over the same modes; the relabelling
`berezin_map_relabel` changes the modes along a bijection only. No declaration compares two
substitutions with the same kernel into different modes (search also for `collapse`,
`diagonalGaussianMoment_one_map`, `_of_transpose_mul`).
-/

@[expose] public section

open Finset MeasureTheory SimpleGraph Module
open scoped ContDiff Matrix

namespace ExteriorAlgebra

open WeightedEven

section Kernel

variable {κ κ' κ'' : Type*} [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']
  [Fintype κ''] [LinearOrder κ'']

/-- **The identity Gaussian of substituted generators is the Pfaffian of the kernel pairings**:
for `ψ ↦ P ψ`, `ψ̄ ↦ Q ψ̄` into the modes `κ`, the identity Gaussian of
`(P × Q)_* (v₁ ∧ ⋯ ∧ vₘ)` is the Pfaffian of
`∑ⱼₖ (Pᵀ Q)ⱼₖ (vᵢ(j, 0) vₗ(k, 1) - vₗ(j, 0) vᵢ(k, 1))` (Wick's theorem, no invertibility). -/
theorem diagonalGaussianMoment_one_map_pairMap_ιMulti (P Q : Matrix κ κ' ℂ) {m : ℕ}
    (v : Fin m → κ' ×ₗ Fin 2 → ℂ) :
    diagonalGaussianMoment (1 : κ → ℂˣ) (map (pairMap P Q) (ιMulti ℂ m v)) =
      Matrix.pfaffian (Matrix.of fun i l ↦ ∑ j, ∑ k, (Pᵀ * Q) j k *
        (v i (toLex (j, 0)) * v l (toLex (k, 1)) - v l (toLex (j, 0)) * v i (toLex (k, 1)))) := by
  have hd : (Matrix.diagonal fun t : κ ↦ (((1 : κ → ℂˣ) t : ℂˣ) : ℂ)) = 1 := by
    simp only [Pi.one_apply, Units.val_one, Matrix.diagonal_one]
  have hp : (∏ t : κ, ((((1 : κ → ℂˣ) t)⁻¹ : ℂˣ) : ℂ)) = 1 := by simp
  have two : ∀ u w : κ' ×ₗ Fin 2 → ℂ,
      gaussianMoment (1 : Matrix κ κ ℂ) [pairMap P Q u, pairMap P Q w] =
        ∑ j, ∑ k, (Pᵀ * Q) j k *
          (u (toLex (j, 0)) * w (toLex (k, 1)) - w (toLex (j, 0)) * u (toLex (k, 1))) := by
    intro u w
    have h := prod_inv_mul_gaussianMoment_diagonal_pairMap_pair (1 : κ → ℂˣ) P Q u w
    rw [hp, one_mul, hd] at h
    simpa only [Pi.one_apply, inv_one, Units.val_one, Matrix.diagonal_one, Matrix.mul_one]
      using h
  rw [map_apply_ιMulti, ιMulti_apply, diagonalGaussianMoment_apply, hp, one_mul, hd,
    ← gaussianMoment_ofFn (1 : Matrix κ κ ℂ) (pairMap P Q ∘ v), gaussianMoment_one_ofFn]
  congr 1
  ext i l
  simp only [Matrix.of_apply, Function.comp_apply, two]

/-- **Identity Gaussians of pair substitutions with the same kernel agree**: if
`Pᵀ Q = P'ᵀ Q'`, the identity Gaussian of the modes `κ` after `ψ ↦ P ψ`, `ψ̄ ↦ Q ψ̄` and the
identity Gaussian of the modes `κ''` after `ψ ↦ P' ψ`, `ψ̄ ↦ Q' ψ̄` agree on every element: on the
products of generators, which span, both are the Pfaffian of the same kernel pairings. -/
theorem diagonalGaussianMoment_one_map_pairMap_eq_of_transpose_mul_eq (P Q : Matrix κ κ' ℂ)
    (P' Q' : Matrix κ'' κ' ℂ) (h : Pᵀ * Q = P'ᵀ * Q')
    (a : ExteriorAlgebra ℂ (κ' ×ₗ Fin 2 → ℂ)) :
    diagonalGaussianMoment (1 : κ → ℂˣ) (map (pairMap P Q) a) =
      diagonalGaussianMoment (1 : κ'' → ℂˣ) (map (pairMap P' Q') a) := by
  have hF := LinearMap.ext_on_range (ιMulti_span (R := ℂ) (M := κ' ×ₗ Fin 2 → ℂ))
    (f := diagonalGaussianMoment (1 : κ → ℂˣ) ∘ₗ (map (pairMap P Q)).toLinearMap)
    (g := diagonalGaussianMoment (1 : κ'' → ℂˣ) ∘ₗ (map (pairMap P' Q')).toLinearMap)
    fun x ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [diagonalGaussianMoment_one_map_pairMap_ιMulti,
        diagonalGaussianMoment_one_map_pairMap_ιMulti, h]
  exact LinearMap.congr_fun hF a

omit [Fintype κ] in
/-- **The extension by zero along an injection is a pair substitution**: along `g`, it sends
`ψₓ ↦ ψ_{g x}` and `ψ̄ₓ ↦ ψ̄_{g x}`, the pair substitution by the incidence matrix
`(a, x) ↦ [a = g x]`. -/
theorem extendByZero_linearMap_lexMap_eq_pairMap [Finite κ] {g : κ' → κ}
    (hg : Function.Injective g) :
    Function.ExtendByZero.linearMap ℂ ℂ (lexMap g) =
      pairMap (Matrix.of fun a x ↦ if a = g x then (1 : ℂ) else 0)
        (Matrix.of fun a x ↦ if a = g x then (1 : ℂ) else 0) := by
  have := Fintype.ofFinite κ
  refine Basis.ext (Pi.basisFun ℂ (κ' ×ₗ Fin 2)) fun q ↦ ?_
  obtain ⟨⟨x, c⟩, rfl⟩ := toLex.surjective q
  rw [Pi.basisFun_apply, extendByZero_single (lexMap_injective hg)]
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · rw [pairMap_single_zero]
    simp [lexMap, ite_smul]
  · rw [pairMap_single_one]
    simp [lexMap, ite_smul]

end Kernel

section Copies

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- **A copy lies in the subalgebra of the modes of its replica**: the extension by zero of `F`
along `x ↦ (i, x)` is generated by the generators of the modes `(i, x)`. -/
theorem map_extendByZero_copy_mem_modeSubalgebra {n : ℕ} (i : Fin n)
    (F : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) :
    map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) F ∈
      modeSubalgebra (modesOf (fun a : Fin n ×ₗ X ↦ (ofLex a).1) {i}) := by
  have hg : Function.Injective fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X) := fun x y h ↦ by
    simpa using congrArg (fun a : Fin n ×ₗ X ↦ (ofLex a).2) h
  induction F using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | ι m =>
    rw [map_apply_ι, ← (Pi.basisFun ℂ (X ×ₗ Fin 2)).sum_repr m, map_sum, map_sum]
    refine Subalgebra.sum_mem _ fun q _ ↦ ?_
    rw [map_smul, map_smul]
    refine Subalgebra.smul_mem _ ?_ _
    obtain ⟨⟨x, c⟩, rfl⟩ := toLex.surjective q
    rw [Pi.basisFun_apply, extendByZero_single (lexMap_injective hg)]
    exact ι_single_mem_modeSubalgebra (mem_modesOf.2 (by simp)) c
  | mul a b ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb

/-- **A copy of the generators under the replicated Gaussian**: if the weight of the pair
`{i, i}` is `1`, the replicated expectation of the copy `F(Ψ^{(i)})` (the extension by zero of
`F` along `x ↦ (i, x)`, with the covariance `G x y` between any two copies) is the expectation of
`F` under the Gaussian of covariance `G`, whatever the other weights. -/
theorem replicaExpectation_map_extendByZero_copy (G : Matrix X X ℂ) {n : ℕ} (i : Fin n)
    (F : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {ζ : Sym2 (Fin n) → ℂ} (hζ : ζ s(i, i) = 1) :
    replicaExpectation (fun a : Fin n ×ₗ X ↦ (ofLex a).1)
        (Matrix.of fun a b : Fin n ×ₗ X ↦ G (ofLex a).2 (ofLex b).2)
        (map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) F) ζ =
      replicaExpectation (fun _ : X ↦ ()) G F 1 := by
  have hg : Function.Injective fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X) := fun x y h ↦ by
    simpa using congrArg (fun a : Fin n ×ₗ X ↦ (ofLex a).2) h
  rw [replicaExpectation, replicaExpectation, replicaCovariance_one,
    extendByZero_linearMap_lexMap_eq_pairMap hg, ← AlgHom.comp_apply, map_comp_map,
    pairMap_comp_pairMap]
  refine diagonalGaussianMoment_one_map_pairMap_eq_of_transpose_mul_eq _ _ _ _ ?_ F
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply, replicaCovariance_apply, hζ]

/-- **The replica collapse**: with the covariance `G x y` between any two copies and all
weights `1`, the replicated expectation of the ordered product of the copies `F_i(Ψ^{(i)})` is the
Gaussian expectation of the ordered product `F_1 ⋯ F_n`. -/
theorem replicaExpectation_list_prod_copies (G : Matrix X X ℂ) {n : ℕ}
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) :
    replicaExpectation (fun a : Fin n ×ₗ X ↦ (ofLex a).1)
        (Matrix.of fun a b : Fin n ×ₗ X ↦ G (ofLex a).2 (ofLex b).2)
        (List.ofFn fun i ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i)).prod 1 =
      replicaExpectation (fun _ : X ↦ ()) G (List.ofFn F).prod 1 := by
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (Fin n ×ₗ X) X ℂ,
      J = Matrix.of fun a x ↦ if (ofLex a).2 = x then 1 else 0 := ⟨_, rfl⟩
  have hcopy : ∀ i, map (pairMap Jᵀ Jᵀ) (map (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i)) = F i := by
    intro i
    have hg : Function.Injective fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X) := fun x y h ↦ by
      simpa using congrArg (fun a : Fin n ×ₗ X ↦ (ofLex a).2) h
    have hid : pairMap Jᵀ Jᵀ ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)) = LinearMap.id := by
      refine Basis.ext (Pi.basisFun ℂ (X ×ₗ Fin 2)) fun q ↦ ?_
      obtain ⟨⟨x, c⟩, rfl⟩ := toLex.surjective q
      rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.id_apply,
        extendByZero_single (lexMap_injective hg)]
      obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      · simp only [hJ, lexMap, ofLex_toLex, pairMap_single_zero, Matrix.transpose_apply,
          Matrix.of_apply]
        rw [Finset.sum_eq_single x (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
        simp
      · simp only [hJ, lexMap, ofLex_toLex, pairMap_single_one, Matrix.transpose_apply,
          Matrix.of_apply]
        rw [Finset.sum_eq_single x (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
        simp
    rw [← AlgHom.comp_apply, map_comp_map, hid, map_id, AlgHom.id_apply]
  have hcol : ∀ y, replicaExpectation (fun a : Fin n ×ₗ X ↦ (ofLex a).1)
      (Matrix.of fun a b : Fin n ×ₗ X ↦ G (ofLex a).2 (ofLex b).2) y 1 =
      replicaExpectation (fun _ : X ↦ ()) G (map (pairMap Jᵀ Jᵀ) y) 1 := by
    intro y
    rw [replicaExpectation, replicaExpectation, replicaCovariance_one, replicaCovariance_one,
      ← AlgHom.comp_apply, map_comp_map, pairMap_comp_pairMap]
    refine diagonalGaussianMoment_one_map_pairMap_eq_of_transpose_mul_eq _ _ _ _ ?_ y
    ext a b
    simp [hJ, Matrix.mul_apply, Matrix.one_apply]
  rw [hcol, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, hcopy]

end Copies

section Block

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [DecidableEq V]

/-- **The block term of one replica** is the replicated expectation with the weight `1` on the
pair `{v, v}` and `0` on every other pair: the only spanning tree of `{v}` is empty. -/
theorem replicaTreeSum_singleton (r : κ → V) (G : Matrix κ κ ℂ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) (v : V) :
    replicaTreeSum r G x e {v} =
      replicaExpectation r G x fun p ↦ if p ∈ ({v} : Finset V).sym2 then 1 else 0 := by
  have hpairs : pairsIn ({v} : Finset V) = ∅ := by simp [pairsIn, Finset.sym2_singleton]
  have htrees : treesOn ({v} : Finset V) = {∅} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_treesOn.2 ⟨mem_forestsOn.2
      ⟨Finset.empty_subset _, by simp [ofEdges]⟩, fun a ha b hb ↦ ?_⟩, fun T hT ↦ ?_⟩
    · obtain rfl := Finset.mem_singleton.1 ha
      obtain rfl := Finset.mem_singleton.1 hb
      exact SimpleGraph.Reachable.refl _
    · exact Finset.subset_empty.1 (hpairs ▸ (mem_forestsOn.1 (mem_treesOn.1 hT).1).1)
  unfold replicaTreeSum
  rw [htrees, Finset.sum_singleton]
  have hc := cubeIntegral_eq_setIntegral (∅ : Finset (Sym2 V)) 1
    (fun y ↦ iteratedFDeriv ℝ #(∅ : Finset (Sym2 V)) (fun s : Sym2 V → ℝ ↦
        replicaExpectation r G x fun p ↦ if p ∈ ({v} : Finset V).sym2 then (s p : ℂ) else 0)
      (forestInterpolation ∅ y 0) (fun l ↦ Pi.single (e ∅ l : Sym2 V) 1)) 0
  rw [cubeIntegral_empty] at hc
  refine hc.symm.trans ((iteratedFDeriv_zero_apply _).trans ?_)
  congr 1
  funext p
  by_cases hp : p ∈ ({v} : Finset V).sym2
  · simp only [hp, ↓reduceIte]
    rw [Finset.sym2_singleton, Finset.mem_singleton] at hp
    rw [hp]
    exact_mod_cast forestInterpolation_diag ∅ 0 0 v
  · simp only [hp, ↓reduceIte]

end Block

section Small

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- **The connected tree functional of one element is its Gaussian expectation**:
`T_1(F) = ⟨F⟩_G`, the replicated expectation with one replica and weight `1`. -/
theorem connectedTree_fin_one (G : Matrix X X ℂ) (e : ∀ σ : Finset (Sym2 (Fin 1)), Fin #σ ≃ σ)
    (F : Fin 1 → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) :
    connectedTree G e F = replicaExpectation (fun _ : X ↦ ()) G (F 0) 1 := by
  rw [connectedTree, Finset.univ_unique, replicaTreeSum_singleton, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  exact replicaExpectation_map_extendByZero_copy G (0 : Fin 1) (F 0)
    (by simp [Sym2.diag, Subsingleton.elim (default : Fin 1) 0])

/-- **The connected tree functional of two even elements is their truncated expectation**:
`T_2(F_1, F_2) = ⟨F_1 F_2⟩_G - ⟨F_1⟩_G ⟨F_2⟩_G`, where `⟨·⟩_G` is the replicated expectation
with one replica and weight `1`. -/
theorem connectedTree_fin_two (G : Matrix X X ℂ) (e : ∀ σ : Finset (Sym2 (Fin 2)), Fin #σ ≃ σ)
    (F : Fin 2 → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ))
    (hF : ∀ i, F i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (X ×ₗ Fin 2 → ℂ))) :
    connectedTree G e F = replicaExpectation (fun _ : X ↦ ()) G (F 0 * F 1) 1 -
      replicaExpectation (fun _ : X ↦ ()) G (F 0) 1 *
        replicaExpectation (fun _ : X ↦ ()) G (F 1) 1 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((Fin 2 ×ₗ X) ×ₗ Fin 2 → ℂ)),
      ∀ i, (a i : ExteriorAlgebra ℂ ((Fin 2 ×ₗ X) ×ₗ Fin 2 → ℂ)) =
        map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun x : X ↦ (toLex (i, x) : Fin 2 ×ₗ X))) (F i) :=
    ⟨fun i ↦ ⟨map (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap fun x : X ↦ (toLex (i, x) : Fin 2 ×ₗ X))) (F i), map_mem_even _ (hF i)⟩,
      fun _ ↦ rfl⟩
  have hloc : ∀ i, (a i : ExteriorAlgebra ℂ ((Fin 2 ×ₗ X) ×ₗ Fin 2 → ℂ)) ∈
      modeSubalgebra (modesOf (fun b : Fin 2 ×ₗ X ↦ (ofLex b).1) {i}) := fun i ↦ by
    rw [ha i]
    exact map_extendByZero_copy_mem_modeSubalgebra i (F i)
  have hexp := replicaExpectation_eq_sum_finpartition_prod_replicaTreeSum
    (fun b : Fin 2 ×ₗ X ↦ (ofLex b).1)
    (Matrix.of fun b b' : Fin 2 ×ₗ X ↦ G (ofLex b).2 (ofLex b').2) a hloc e
  have hs : #(univ : Finset (Fin 2)) = 2 := by simp
  have hne : (⊤ : Finpartition (univ : Finset (Fin 2))) ≠ ⊥ := by
    intro h
    have := congrArg (fun P : Finpartition (univ : Finset (Fin 2)) ↦ #P.parts) h
    simp only [Finpartition.parts_top univ_nonempty, card_singleton, Finpartition.card_bot,
      hs] at this
    omega
  have huniv : (univ : Finset (Finpartition (univ : Finset (Fin 2)))) = {⊤, ⊥} := by
    ext P
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact Finpartition.eq_top_or_eq_bot_of_card_eq_two hs
  have hall : (↑(∏ v, a v) : ExteriorAlgebra ℂ ((Fin 2 ×ₗ X) ×ₗ Fin 2 → ℂ)) =
      (List.ofFn fun i ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun x : X ↦ (toLex (i, x) : Fin 2 ×ₗ X))) (F i)).prod := by
    rw [Fin.prod_univ_two, Subalgebra.coe_mul, ha 0, ha 1]
    simp [List.ofFn_succ]
  have hsing : ∀ i : Fin 2, replicaTreeSum (fun b : Fin 2 ×ₗ X ↦ (ofLex b).1)
      (Matrix.of fun b b' : Fin 2 ×ₗ X ↦ G (ofLex b).2 (ofLex b').2) ↑(∏ v ∈ {i}, a v) e {i} =
      replicaExpectation (fun _ : X ↦ ()) G (F i) 1 := fun i ↦ by
    rw [prod_singleton, ha i, replicaTreeSum_singleton]
    exact replicaExpectation_map_extendByZero_copy G i (F i) (by simp [Sym2.diag])
  have hF01 : (List.ofFn F).prod = F 0 * F 1 := by simp [List.ofFn_succ]
  rw [huniv, sum_pair hne, Finpartition.parts_top univ_nonempty, prod_singleton] at hexp
  rw [hall] at hexp
  rw [Finpartition.parts_bot, prod_map, Fin.prod_univ_two] at hexp
  simp only [Function.Embedding.coeFn_mk] at hexp
  rw [hsing 0, hsing 1, replicaExpectation_list_prod_copies G F, hF01] at hexp
  exact eq_sub_of_add_eq hexp.symm

end Small

end ExteriorAlgebra
