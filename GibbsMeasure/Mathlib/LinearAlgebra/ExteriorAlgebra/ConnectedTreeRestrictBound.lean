/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeContraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeCumulant
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeCopies
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReplicaGaussianGramCoeff
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffSupersetSumMul
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZeroSupport

/-!
# The residual bound of a tree term at the restricted interpolation point, and copies

The block term of a block `B` of replicas evaluates the replicated expectation of
`Δ_{v 0} ⋯ Δ_{v (k-1)} x` at the forest interpolation point restricted to the pairs inside `B`
(`replicaTreeSum_eq_sum_setIntegral`); the Gram bound of the residual monomials is stated at the
unrestricted point (`norm_replicaExpectation_list_prod_pairContraction_forestInterpolation_le`).

* `replicaExpectation_list_prod_pairContraction_restrict_eq`: for `x` in the subalgebra of the
  modes of `B` and pairs `v l` inside `B`, the two points give the same expectation: both are the
  same iterated derivative in the weights (`iteratedFDeriv_replicaExpectation_restrict_single`,
  `iteratedFDeriv_replicaExpectation_single`) of functions that agree
  (`replicaExpectation_congr_of_mem_modeSubalgebra`);
* `norm_replicaExpectation_list_prod_pairContraction_restrict_forestInterpolation_le`: hence the
  residual bound holds at the restricted point;
* `sum_filter_superset_list_prod_copies_le`: the copy `F(Ψ^{(i)})` of an element has its
  coefficients on the generators of replica `i`
  (`exists_map_eq_of_basis_repr_map_extendByZero_ne_zero`), so the restricted coefficient sums
  of an ordered product of copies are at most the product of the restricted sums of the copies
  over the generators of each replica (`sum_filter_superset_list_prod_ofFn_le`).

## Searches

Declaration search for a contraction keeping `modeSubalgebra` (`contractLeft` or
`pairContraction` with `mem` or `modeSubalgebra`): only `contractLeft_listProd_mem_span` and
`contractLeft_listProd_mem_closure`, which the route above does not need; for a bound at the
restricted point (`_restrict` with `forestInterpolation` and `norm`): no hit.
-/

@[expose] public section

open Finset SimpleGraph

namespace ExteriorAlgebra

open WeightedEven

section Restrict

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- **The restricted and the unrestricted point agree on local elements**: for `x` in the
subalgebra of the modes of the replicas `B` and pairs `v l` inside `B`, the replicated expectation
of `Δ_{v 0} ⋯ Δ_{v (k-1)} x` at the weights `y` restricted to the pairs inside `B` equals the one
at the weights `y`. -/
theorem replicaExpectation_list_prod_pairContraction_restrict_eq [Finite V] (r : κ → V)
    (G : Matrix κ κ ℂ) {B : Finset V} {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ modeSubalgebra (modesOf r B)) {k : ℕ} (v : Fin k → Sym2 V)
    (hv : ∀ l, v l ∈ B.sym2) (y : Sym2 V → ℝ) :
    replicaExpectation r G ((List.ofFn fun l ↦ pairContraction
        (Matrix.of fun a b ↦ if s(r a, r b) = v l then G a b else 0)).prod x)
        (fun p ↦ if p ∈ B.sym2 then (y p : ℂ) else 0) =
      replicaExpectation r G ((List.ofFn fun l ↦ pairContraction
        (Matrix.of fun a b ↦ if s(r a, r b) = v l then G a b else 0)).prod x)
        (fun p ↦ (y p : ℂ)) := by
  have := Fintype.ofFinite V
  have hfun : (fun s : Sym2 V → ℝ ↦ replicaExpectation r G x
      fun p ↦ if p ∈ B.sym2 then (s p : ℂ) else 0) =
      fun s : Sym2 V → ℝ ↦ replicaExpectation r G x fun q ↦ (s q : ℂ) :=
    funext fun s ↦ replicaExpectation_congr_of_mem_modeSubalgebra r G hx
      (ζ := fun p ↦ if p ∈ B.sym2 then (s p : ℂ) else 0) (ζ' := fun q ↦ (s q : ℂ))
      fun p hp ↦ by simp [hp]
  rw [← iteratedFDeriv_replicaExpectation_restrict_single r G x B v hv y,
    ← iteratedFDeriv_replicaExpectation_single r G v x y, hfun]

open scoped Matrix.Norms.L2Operator in
/-- **The residual bound at the restricted forest interpolation point**: for a covariance
`G a b = G₀ (π a) (π b)` with `‖G₀‖ ≤ γ²` in the `L²` operator norm, `γ ≥ 0`, an element `x` of
the subalgebra of the modes of the replicas `B`, pairs `v l` inside `B` and a forest
interpolation point restricted to the pairs inside `B`,
`‖⟨Δ_{v 0} ⋯ Δ_{v (k-1)} x⟩‖` is at most the sum over `a b : Fin k → κ` of
`∏_l ‖[s(r (a l), r (b l)) = v l] G (a l) (b l)‖` times, for injective `a` and `b`,
`∑_{U ⊇ Q} γ^{#(U \ Q)} ‖x_U‖`, `Q` the `2k` generators `(a l, 0)`, `(b l, 1)`. -/
theorem norm_replicaExpectation_list_prod_pairContraction_restrict_forestInterpolation_le
    {X : Type*} [Fintype X] [DecidableEq X] (r : κ → V) (G : Matrix κ κ ℂ) (G₀ : Matrix X X ℂ)
    (π : κ → X) (hG : ∀ a b, G a b = G₀ (π a) (π b)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hG₀ : ‖G₀‖ ≤ γ ^ 2) {B : Finset V} {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ modeSubalgebra (modesOf r B)) {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic)
    {y : Sym2 V → ℝ} (hy : ∀ m ∈ K, y m ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (v : Fin k → Sym2 V)
    (hv : ∀ l, v l ∈ B.sym2) :
    ‖replicaExpectation r G ((List.ofFn fun l ↦ pairContraction
        (Matrix.of fun a b ↦ if s(r a, r b) = v l then G a b else 0)).prod x)
        (fun p ↦ if p ∈ B.sym2 then (forestInterpolation K y 0 p : ℂ) else 0)‖ ≤
      ∑ a : Fin k → κ, ∑ b : Fin k → κ,
        (∏ l, ‖if s(r (a l), r (b l)) = v l then G (a l) (b l) else 0‖) *
        (if Function.Injective a ∧ Function.Injective b then
          ∑ U ∈ univ.filter (univ.image (fun l ↦ toLex (a l, (0 : Fin 2))) ∪
              univ.image (fun l ↦ toLex (b l, (1 : Fin 2))) ⊆ ·),
            γ ^ #(U \ (univ.image (fun l ↦ toLex (a l, (0 : Fin 2))) ∪
              univ.image (fun l ↦ toLex (b l, (1 : Fin 2))))) *
              ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr x U‖ else 0) := by
  rw [replicaExpectation_list_prod_pairContraction_restrict_eq r G hx v hv
    (forestInterpolation K y 0)]
  obtain rfl : G = Matrix.of fun a b ↦ G₀ (π a) (π b) := Matrix.ext hG
  refine (norm_replicaExpectation_list_prod_pairContraction_forestInterpolation_le r G₀ π hγ hG₀
    hK hy (fun l ↦ Matrix.of fun a b ↦
      if s(r a, r b) = v l then (Matrix.of fun a b ↦ G₀ (π a) (π b)) a b else 0) x).trans
    (le_of_eq ?_)
  simp only [Matrix.of_apply]

end Restrict

section Copies

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- **The restricted coefficient sums of an ordered product of copies factorize**: for elements
`F i` and their copies `F_i(Ψ^{(i)})` (the extension by zero along `x ↦ (i, x)`), finite sets `P`,
`Q` of generators and `γ ≥ 0`, the sum `∑_{U ⊇ P} γ ^ #(U \ Q) ‖(F_0(Ψ^{(0)}) ⋯)_U‖` is at most
the product over `i` of `∑_{S ⊇ P ∩ A_i} γ ^ #(S \ Q) ‖(F_i(Ψ^{(i)}))_S‖`, where `A_i` is the set
of the generators of replica `i`. -/
theorem sum_filter_superset_list_prod_copies_le {n : ℕ}
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ : ℝ} (hγ : 0 ≤ γ)
    (P Q : Finset ((Fin n ×ₗ X) ×ₗ Fin 2)) :
    ∑ U ∈ univ.filter (P ⊆ ·), γ ^ #(U \ Q) *
        ‖(Pi.basisFun ℂ ((Fin n ×ₗ X) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (List.ofFn fun i ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i)).prod U‖ ≤
      ∏ i, ∑ S ∈ univ.filter (P ∩ univ.filter (fun q ↦ (ofLex (ofLex q).1).1 = i) ⊆ ·),
        γ ^ #(S \ Q) * ‖(Pi.basisFun ℂ ((Fin n ×ₗ X) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (map (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i)) S‖ := by
  refine sum_filter_superset_list_prod_ofFn_le (Pi.basisFun ℂ _) hγ _
    (fun i ↦ univ.filter fun q : (Fin n ×ₗ X) ×ₗ Fin 2 ↦ (ofLex (ofLex q).1).1 = i)
    (fun i j hij ↦ Finset.disjoint_filter.2 fun q _ hi hj ↦ hij (hi.symm.trans hj))
    (fun i S hS ↦ ?_) P Q
  have hg : Function.Injective fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X) := fun x y h ↦ by
    simpa using congrArg (fun a : Fin n ×ₗ X ↦ (ofLex a).2) h
  obtain ⟨S', rfl⟩ := exists_map_eq_of_basis_repr_map_extendByZero_ne_zero
    (lexMap_injective hg) (F i) hS
  intro q hq
  obtain ⟨q', -, rfl⟩ := Finset.mem_map.1 hq
  simp [lexMap]

end Copies

end ExteriorAlgebra
