/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMultilinear
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeContraction
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The connected tree functional is continuous in the covariance

The connected tree functional `T_n(F_1, …, F_n)` at a covariance `G`
(`ExteriorAlgebra.connectedTree`) is a continuous function of the pair `(G, (F_i)_S)` of the
covariance entries and the coefficients of its arguments in the monomial basis.
`ExteriorAlgebra.connectedTreeCoeffMap` gives the continuity in the coefficients at a fixed `G`;
the dependence on `G` is through the replicated Gaussian expectation, a polynomial in the entries,
integrated over the forest interpolation cube
(`replicaTreeSum_eq_sum_setIntegral`).

* `ExteriorAlgebra.linearMap_mem_coeffContDiff`,
  `ExteriorAlgebra.pairContraction_mem_coeffContDiff`,
  `ExteriorAlgebra.ofFn_prod_pairContraction_mem_coeffContDiff`,
  `ExteriorAlgebra.ofFn_prod_mem_coeffContDiff`: closure of the maps with `C^n` coefficients
  under a fixed linear endomorphism, the second-order contraction of a `C^n` covariance, products of
  such contractions and finite products.
* `ExteriorAlgebra.contDiff_replicaExpectation_of_mem_coeffContDiff`: the replicated expectation is
  `C^n` jointly in the covariance, the element and the replica weights (the covariance fixed and the
  element constant is `contDiff_replicaExpectation`).
* `ExteriorAlgebra.continuous_replicaTreeSum`: the block term is continuous in the covariance and
  the element.
* `ExteriorAlgebra.continuous_connectedTree`: `(G, v) ↦ T_n(∑_S v_1(S) e_S, …)` is continuous.

## References

* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, arXiv:hep-th/9409094 (1994).

## Searches

No declaration states the continuity of `connectedTree`, `replicaTreeSum` or `replicaExpectation`
in the covariance (declaration search for `connectedTree`, `replicaTreeSum`, `replicaExpectation`,
`pairContraction` with `continuous`, `Continuous`, `contDiff`, `measurable`, `coeffContDiff`, in
the carrier worktrees; Mathlib has no connected tree functional).
-/

@[expose] public section

open Finset Matrix MeasureTheory SimpleGraph
open scoped ContDiff

namespace ExteriorAlgebra

section CoeffContDiff

variable {𝕂 M I D : Type*} [NontriviallyNormedField 𝕂] [AddCommGroup M] [Module 𝕂 M] [Fintype I]
  [LinearOrder I] [NormedAddCommGroup D] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAlgebra 𝕜 𝕂] [NormedSpace 𝕜 D] {b : Module.Basis I 𝕂 M} {n : WithTop ℕ∞}

/-- **A fixed linear endomorphism keeps the maps with `C^n` coefficients.** -/
theorem linearMap_mem_coeffContDiff (L : ExteriorAlgebra 𝕂 M →ₗ[𝕂] ExteriorAlgebra 𝕂 M)
    {x : D → ExteriorAlgebra 𝕂 M} (hx : x ∈ coeffContDiff 𝕜 b n) :
    (fun ζ ↦ L (x ζ)) ∈ coeffContDiff 𝕜 b n := fun S ↦
  contDiff_apply_of_mem_coeffContDiff
    ((Finsupp.lapply S) ∘ₗ b.ExteriorAlgebra.repr.toLinearMap ∘ₗ L) hx

/-- **Finite products of maps with `C^n` coefficients.** -/
theorem ofFn_prod_mem_coeffContDiff {m : ℕ} {g : Fin m → D → ExteriorAlgebra 𝕂 M}
    (hg : ∀ i, g i ∈ coeffContDiff 𝕜 b n) :
    (fun ζ ↦ (List.ofFn fun i ↦ g i ζ).prod) ∈ coeffContDiff 𝕜 b n := by
  induction m with
  | zero =>
    have h : (fun ζ ↦ (List.ofFn fun i : Fin 0 ↦ g i ζ).prod) = 1 := by
      funext ζ
      simp
    rw [h]
    exact one_mem _
  | succ m ih =>
    have h : (fun ζ ↦ (List.ofFn fun i : Fin (m + 1) ↦ g i ζ).prod) =
        g 0 * fun ζ ↦ (List.ofFn fun i : Fin m ↦ g i.succ ζ).prod := by
      funext ζ
      rw [List.ofFn_succ, List.prod_cons, Pi.mul_apply]
    rw [h]
    exact mul_mem (hg 0) (ih fun i ↦ hg i.succ)

end CoeffContDiff

section Contraction

variable {κ D : Type*} [Fintype κ] [LinearOrder κ] [NormedAddCommGroup D] {𝕜 : Type*}
  [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 D] {n : WithTop ℕ∞}

/-- **The second-order contraction of a `C^n` covariance keeps the maps with `C^n`
coefficients**: `Δ_C = ∑_{a b} C a b ∂_{ψ̄_b} ∂_{ψ_a}` is linear in `C` with fixed
derivations. -/
theorem pairContraction_mem_coeffContDiff {C : D → Matrix κ κ ℂ}
    (hC : ∀ a c, ContDiff 𝕜 n fun ζ ↦ C ζ a c) {x : D → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ coeffContDiff 𝕜 (Pi.basisFun ℂ (κ ×ₗ Fin 2)) n) :
    (fun ζ ↦ pairContraction (C ζ) (x ζ)) ∈ coeffContDiff 𝕜 (Pi.basisFun ℂ (κ ×ₗ Fin 2)) n := by
  obtain ⟨Lab, hL⟩ : ∃ Lab : κ → κ → Module.End ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)),
      ∀ C : Matrix κ κ ℂ, pairContraction C = ∑ a, ∑ c, C a c • Lab a c := ⟨_, fun C ↦ rfl⟩
  have h : (fun ζ ↦ pairContraction (C ζ) (x ζ)) =
      ∑ a, ∑ c, fun ζ ↦ C ζ a c • Lab a c (x ζ) := by
    funext ζ
    rw [hL]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply]
  rw [h]
  exact Subalgebra.sum_mem _ fun a _ ↦ Subalgebra.sum_mem _ fun c _ ↦
    smul_mem_coeffContDiff (hC a c) (linearMap_mem_coeffContDiff (Lab a c) hx)

/-- **Products of contractions of `C^n` covariances keep the maps with `C^n` coefficients.** -/
theorem ofFn_prod_pairContraction_mem_coeffContDiff {m : ℕ} {C : Fin m → D → Matrix κ κ ℂ}
    (hC : ∀ l a c, ContDiff 𝕜 n fun ζ ↦ C l ζ a c) {x : D → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ coeffContDiff 𝕜 (Pi.basisFun ℂ (κ ×ₗ Fin 2)) n) :
    (fun ζ ↦ (List.ofFn fun l ↦ pairContraction (C l ζ)).prod (x ζ)) ∈
      coeffContDiff 𝕜 (Pi.basisFun ℂ (κ ×ₗ Fin 2)) n := by
  induction m with
  | zero =>
    have h : (fun ζ ↦ (List.ofFn fun l : Fin 0 ↦ pairContraction (C l ζ)).prod (x ζ)) = x := by
      funext ζ
      simp
    rw [h]
    exact hx
  | succ m ih =>
    have h : (fun ζ ↦ (List.ofFn fun l : Fin (m + 1) ↦ pairContraction (C l ζ)).prod (x ζ)) =
        fun ζ ↦ pairContraction (C 0 ζ)
          ((List.ofFn fun l : Fin m ↦ pairContraction (C l.succ ζ)).prod (x ζ)) := by
      funext ζ
      rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
    rw [h]
    exact pairContraction_mem_coeffContDiff (hC 0) (ih fun l ↦ hC l.succ)

end Contraction

section Replica

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V]

/-- **The replicated expectation is `C^n` jointly in the covariance, the element and the
weights**: for `C^n` covariance entries `G y a c`, replica weights `ζ y` and an element `x y` with
`C^n` coefficients, `y ↦ ⟨x y⟩_{C(ζ y)}` at the covariance `G y` is `C^n`
(`contDiff_replicaExpectation` is the case of constant `G` and `x`). -/
theorem contDiff_replicaExpectation_of_mem_coeffContDiff (r : κ → V) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {G : E → Matrix κ κ ℂ}
    (hG : ∀ a c, ContDiff ℝ n fun y ↦ G y a c) {ζ : E → Sym2 V → ℂ} (hζ : ContDiff ℝ n ζ)
    {x : E → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ coeffContDiff ℝ (Pi.basisFun ℂ (κ ×ₗ Fin 2)) n) :
    ContDiff ℝ n fun y ↦ replicaExpectation r (G y) (x y) (ζ y) := by
  have hζp : ∀ p, ContDiff ℝ n fun y ↦ ζ y p := fun p ↦ contDiff_pi.1 hζ p
  refine contDiff_apply_of_mem_coeffContDiff (b := Pi.basisFun ℂ (κ ×ₗ Fin 2))
    (diagonalGaussianMoment 1)
    (x := fun y ↦ map (pairMap (replicaCovariance r (G y) (ζ y))ᵀ 1) (x y)) ?_
  refine map_mem_coeffContDiff (b := Pi.basisFun ℂ (κ ×ₗ Fin 2))
    (b' := Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun i j ↦ ?_) hx
  obtain ⟨⟨t, c⟩, rfl⟩ := toLex.surjective i
  simp only [Pi.basisFun_apply, Pi.basisFun_repr]
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · simp only [pairMap_single_zero, transpose_apply, replicaCovariance_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact ContDiff.sum fun k _ ↦ ((hζp _).mul (hG _ _)).mul contDiff_const
  · simp only [pairMap_single_one]
    exact contDiff_const

end Replica

section Block

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [DecidableEq V]

/-- **The block term is continuous in the covariance and the element**: on a locally compact real
normed parameter space, if the covariance entries `G p a c` are continuous and the element `x p`
has continuous coefficients, `p ↦ replicaTreeSum r (G p) (x p) e B` is continuous (the integral
over the forest interpolation cube of a jointly continuous integrand,
`replicaTreeSum_eq_sum_setIntegral`). -/
theorem continuous_replicaTreeSum (r : κ → V) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [LocallyCompactSpace P] {G : P → Matrix κ κ ℂ}
    (hG : ∀ a c, Continuous fun p ↦ G p a c) {x : P → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ coeffContDiff ℝ (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 0)
    (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) (B : Finset V) :
    Continuous fun p ↦ replicaTreeSum r (G p) (x p) e B := by
  simp only [replicaTreeSum_eq_sum_setIntegral]
  refine continuous_finsetSum _ fun T _ ↦ ?_
  refine continuous_parametric_integral_of_continuous (s := Set.Icc (0 : T → ℝ) 1)
    (f := fun p h ↦ replicaExpectation r (G p) ((List.ofFn fun l ↦ pairContraction
      (Matrix.of fun a b ↦ if s(r a, r b) = (e T l : Sym2 V) then G p a b else 0)).prod (x p))
      fun q ↦ if q ∈ B.sym2 then
        (forestInterpolation T (Function.updateFinset 0 T h) 0 q : ℂ) else 0) ?_ isCompact_Icc
  have hx' : (fun y : P × (T → ℝ) ↦ x y.1) ∈ coeffContDiff ℝ (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 0 :=
    fun S ↦ (hx S).comp contDiff_fst
  have hC : ∀ (l : Fin #T) (a c : κ), ContDiff ℝ 0 fun y : P × (T → ℝ) ↦
      (Matrix.of fun a b ↦ if s(r a, r b) = (e T l : Sym2 V) then G y.1 a b else 0) a c :=
    fun l a c ↦ by
      simp only [Matrix.of_apply]
      split_ifs
      · exact contDiff_zero.2 ((hG a c).comp continuous_fst)
      · exact contDiff_const
  have hxc := ofFn_prod_pairContraction_mem_coeffContDiff hC hx'
  have hGc : ∀ a c : κ, ContDiff ℝ 0 fun y : P × (T → ℝ) ↦ G y.1 a c :=
    fun a c ↦ contDiff_zero.2 ((hG a c).comp continuous_fst)
  have hζ : ContDiff ℝ 0 fun y : P × (T → ℝ) ↦ fun q : Sym2 V ↦ if q ∈ B.sym2 then
      (forestInterpolation T (Function.updateFinset 0 T y.2) 0 q : ℂ) else 0 := by
    refine contDiff_zero.2 (continuous_pi fun q ↦ ?_)
    split_ifs
    · exact Complex.continuous_ofReal.comp ((continuous_apply q).comp
        ((continuous_forestInterpolation T 0).comp
          ((continuous_updateFinset T 0).comp continuous_snd)))
    · exact continuous_const
  exact (contDiff_replicaExpectation_of_mem_coeffContDiff r hGc hζ hxc).continuous

end Block

section Copies

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- **The connected tree functional is continuous in the covariance and the coefficients**: for
every `n` and every enumeration `e` of the edge sets, `(G, v) ↦ T_n(F_1, …, F_n)` with
`F_i = ∑_S v_i(S) e_S` is continuous on `(X → X → ℂ) × (Fin n → Finset (X ×ₗ Fin 2) → ℂ)`. -/
theorem continuous_connectedTree {m : ℕ} (e : ∀ σ : Finset (Sym2 (Fin m)), Fin #σ ≃ σ) :
    Continuous fun p : (X → X → ℂ) × (Fin m → Finset (X ×ₗ Fin 2) → ℂ) ↦
      connectedTree (Matrix.of p.1) e fun i ↦
        (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun.symm (p.2 i) := by
  have hF : ∀ i : Fin m, (fun p : (X → X → ℂ) × (Fin m → Finset (X ×ₗ Fin 2) → ℂ) ↦
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun.symm (p.2 i)) ∈
      coeffContDiff ℝ (Pi.basisFun ℂ (X ×ₗ Fin 2)) 0 := fun i S ↦ by
    have h : (fun p : (X → X → ℂ) × (Fin m → Finset (X ×ₗ Fin 2) → ℂ) ↦
        (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
          ((Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun.symm (p.2 i)) S) =
        fun p ↦ p.2 i S := by
      funext p
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [h]
    exact contDiff_zero.2 (by fun_prop)
  have hcopy : ∀ i : Fin m, (fun p : (X → X → ℂ) × (Fin m → Finset (X ×ₗ Fin 2) → ℂ) ↦
      map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun x : X ↦ (toLex (i, x) : Fin m ×ₗ X)))
        ((Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun.symm (p.2 i))) ∈
      coeffContDiff ℝ (Pi.basisFun ℂ ((Fin m ×ₗ X) ×ₗ Fin 2)) 0 := fun i ↦
    map_mem_coeffContDiff (fun _ _ ↦ contDiff_const) (hF i)
  have hG : ∀ a c : Fin m ×ₗ X, Continuous fun p : (X → X → ℂ) ×
      (Fin m → Finset (X ×ₗ Fin 2) → ℂ) ↦
      (Matrix.of fun a b : Fin m ×ₗ X ↦ Matrix.of p.1 (ofLex a).2 (ofLex b).2) a c :=
    fun a c ↦ by
      simp only [Matrix.of_apply]
      fun_prop
  exact continuous_replicaTreeSum (fun a : Fin m ×ₗ X ↦ (ofLex a).1) hG
    (ofFn_prod_mem_coeffContDiff hcopy) e univ

end Copies

end ExteriorAlgebra

/-- info:
'ExteriorAlgebra.linearMap_mem_coeffContDiff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.linearMap_mem_coeffContDiff

/-- info:
'ExteriorAlgebra.ofFn_prod_mem_coeffContDiff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.ofFn_prod_mem_coeffContDiff

/-- info:
'ExteriorAlgebra.pairContraction_mem_coeffContDiff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.pairContraction_mem_coeffContDiff

/-- info:
'ExteriorAlgebra.ofFn_prod_pairContraction_mem_coeffContDiff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.ofFn_prod_pairContraction_mem_coeffContDiff

/-- info:
'ExteriorAlgebra.contDiff_replicaExpectation_of_mem_coeffContDiff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.contDiff_replicaExpectation_of_mem_coeffContDiff

/-- info:
'ExteriorAlgebra.continuous_replicaTreeSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.continuous_replicaTreeSum

/-- info:
'ExteriorAlgebra.continuous_connectedTree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.continuous_connectedTree
