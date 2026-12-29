/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MapDeriv

/-!
# The derivative of the derivative of a substitution

Over a nontrivially normed field and coefficientwise in the ordered-monomial bases:

* `hasDerivAt_repr_linearMap_apply`: a linear map between exterior algebras carries the
  coefficientwise derivative of `s ↦ x s` at `t` to that of `s ↦ φ (x s)`.
* `hasDerivAt_repr_mapDeriv_apply`: for families `f s`, `g s` of linear maps and `x s` of elements
  with the derivatives `f'`, `g'`, `x'` at `t`, the coefficients of
  `mapDeriv (f s) (g s) (x s)` have at `t` the derivatives of those of
  `mapDeriv (f t) g' (x t) + mapDeriv (f t) (g t) x' +
    ∑ᵢ ι (g t (b i)) * mapDeriv (f t) f' (contractLeft (b.coord i) (x t))`: the direction
  differentiated, the element differentiated, and the substitution differentiated at a second
  generator. It is `hasDerivAt_repr_map_apply` applied to each term of `mapDeriv_eq_sum`; no
  second-order object is defined and `mapDualNumber` is not iterated.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

variable {𝕜 M N I J : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup M] [Module 𝕜 M]
  [AddCommGroup N] [Module 𝕜 N] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

omit [Fintype I] [Fintype J] in
/-- **A linear map carries coefficientwise derivatives.** If the coefficients of `x s` have at `t`
the derivatives of those of `x'`, then for every linear map `φ` between the exterior algebras the
coefficients of `φ (x s)` have at `t` the derivatives of those of `φ x'` (the coefficients of
`φ y` are linear in those of `y`). -/
theorem hasDerivAt_repr_linearMap_apply [Finite I] (b : Basis I 𝕜 M) (b' : Basis J 𝕜 N)
    (φ : ExteriorAlgebra 𝕜 M →ₗ[𝕜] ExteriorAlgebra 𝕜 N) {x : 𝕜 → ExteriorAlgebra 𝕜 M}
    {x' : ExteriorAlgebra 𝕜 M} {t : 𝕜}
    (hx : ∀ T, HasDerivAt (fun s ↦ b.ExteriorAlgebra.repr (x s) T)
      (b.ExteriorAlgebra.repr x' T) t)
    (S : Finset J) :
    HasDerivAt (fun s ↦ b'.ExteriorAlgebra.repr (φ (x s)) S)
      (b'.ExteriorAlgebra.repr (φ x') S) t := by
  have := Fintype.ofFinite I
  have e : ∀ y : ExteriorAlgebra 𝕜 M, b'.ExteriorAlgebra.repr (φ y) S =
      ∑ T, b.ExteriorAlgebra.repr y T * b'.ExteriorAlgebra.repr (φ (b.ExteriorAlgebra T)) S := by
    intro y
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr y]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hfun : (fun s ↦ b'.ExteriorAlgebra.repr (φ (x s)) S) = fun s ↦
      ∑ T, b.ExteriorAlgebra.repr (x s) T *
        b'.ExteriorAlgebra.repr (φ (b.ExteriorAlgebra T)) S :=
    funext fun s ↦ e (x s)
  rw [hfun, e x']
  exact HasDerivAt.fun_sum fun T _ ↦ (hx T).mul_const _

omit [Fintype J] in
/-- **The derivative of `s ↦ mapDeriv (f s) (g s) (x s)`, coefficientwise.** If the coordinates
of `f s (b i)` and `g s (b i)` have at `t` the derivatives of those of `f' (b i)` and `g' (b i)`,
and the coefficients of `x s` those of `x'`, then the coefficients of `mapDeriv (f s) (g s) (x s)`
have at `t` the derivatives of those of
`mapDeriv (f t) g' (x t) + mapDeriv (f t) (g t) x' +
  ∑ᵢ ι (g t (b i)) * mapDeriv (f t) f' (contractLeft (b.coord i) (x t))`: the direction
differentiated, the element differentiated, and the substitution differentiated at a second
generator (`mapDeriv_eq_sum`, `hasDerivAt_repr_mul`, `hasDerivAt_repr_map_apply`). -/
theorem hasDerivAt_repr_mapDeriv_apply [Finite J] (b : Basis I 𝕜 M) (b' : Basis J 𝕜 N)
    {f g : 𝕜 → M →ₗ[𝕜] N} {f' g' : M →ₗ[𝕜] N} {x : 𝕜 → ExteriorAlgebra 𝕜 M}
    {x' : ExteriorAlgebra 𝕜 M} {t : 𝕜}
    (hf : ∀ i j, HasDerivAt (fun s ↦ b'.repr (f s (b i)) j) (b'.repr (f' (b i)) j) t)
    (hg : ∀ i j, HasDerivAt (fun s ↦ b'.repr (g s (b i)) j) (b'.repr (g' (b i)) j) t)
    (hx : ∀ T, HasDerivAt (fun s ↦ b.ExteriorAlgebra.repr (x s) T)
      (b.ExteriorAlgebra.repr x' T) t)
    (S : Finset J) :
    HasDerivAt (fun s ↦ b'.ExteriorAlgebra.repr (mapDeriv (f s) (g s) (x s)) S)
      (b'.ExteriorAlgebra.repr (mapDeriv (f t) g' (x t) + mapDeriv (f t) (g t) x' +
        ∑ i, ι 𝕜 (g t (b i)) * mapDeriv (f t) f'
          (CliffordAlgebra.contractLeft (b.coord i) (x t))) S) t := by
  have hι : ∀ i T, HasDerivAt (fun s ↦ b'.ExteriorAlgebra.repr (ι 𝕜 (g s (b i))) T)
      (b'.ExteriorAlgebra.repr (ι 𝕜 (g' (b i))) T) t := by
    intro i T
    have h := hasDerivAt_repr_map b b' hg (ι 𝕜 (b i)) T
    simpa only [map_apply_ι, mapDeriv_ι] using h
  have hm : ∀ i T, HasDerivAt (fun s ↦ b'.ExteriorAlgebra.repr
      (map (f s) (CliffordAlgebra.contractLeft (b.coord i) (x s))) T)
      (b'.ExteriorAlgebra.repr (map (f t) (CliffordAlgebra.contractLeft (b.coord i) x') +
        mapDeriv (f t) f' (CliffordAlgebra.contractLeft (b.coord i) (x t))) T) t := fun i T ↦
    hasDerivAt_repr_map_apply b b' hf
      (hasDerivAt_repr_linearMap_apply b b (CliffordAlgebra.contractLeft (b.coord i)) hx) T
  have hfun : (fun s ↦ b'.ExteriorAlgebra.repr (mapDeriv (f s) (g s) (x s)) S) = fun s ↦
      ∑ i, b'.ExteriorAlgebra.repr (ι 𝕜 (g s (b i)) *
        map (f s) (CliffordAlgebra.contractLeft (b.coord i) (x s))) S := by
    funext s
    rw [mapDeriv_eq_sum b, map_sum, Finsupp.finsetSum_apply]
  have heq : b'.ExteriorAlgebra.repr (mapDeriv (f t) g' (x t) + mapDeriv (f t) (g t) x' +
      ∑ i, ι 𝕜 (g t (b i)) * mapDeriv (f t) f'
        (CliffordAlgebra.contractLeft (b.coord i) (x t))) S =
      ∑ i, b'.ExteriorAlgebra.repr (ι 𝕜 (g' (b i)) *
        map (f t) (CliffordAlgebra.contractLeft (b.coord i) (x t)) +
        ι 𝕜 (g t (b i)) * (map (f t) (CliffordAlgebra.contractLeft (b.coord i) x') +
          mapDeriv (f t) f' (CliffordAlgebra.contractLeft (b.coord i) (x t)))) S := by
    rw [mapDeriv_eq_sum b (f t) g' (x t), mapDeriv_eq_sum b (f t) (g t) x', ← sum_add_distrib,
      ← sum_add_distrib, map_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, add_assoc]
  rw [hfun, heq]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_repr_mul b' (hι i) (hm i) S

end ExteriorAlgebra
