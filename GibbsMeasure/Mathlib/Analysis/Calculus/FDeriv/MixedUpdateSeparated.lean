/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Topology.Instances.Matrix

/-!
# Mixed partial derivatives of functions that do not depend on both coordinates

For `f : (ι → 𝕜) → F` and two coordinates `c`, `c'`, the iterated partial derivative
`∂_{c'} ∂_c f (t)` vanishes when `f` depends only on a set of coordinates (`DependsOn`) that
misses `c` or `c'`: along the line `w ↦ t[c' ↦ w]` the `t_c`-partial derivative is then zero or
constant.

* `eq_zero_of_hasDerivAt_update_of_dependsOn`: a partial derivative in a coordinate that the
  function does not depend on is zero.
* `hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn`: the vanishing mixed partial derivative.
* `Matrix.hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn`: the same for a matrix-valued function
  whose every entry misses `c` or `c'`.
* `Matrix.mul_eq_zero_of_hasDerivAt_update_of_dependsOn`: for matrix-valued functions, the product
  of a `t_c`-partial derivative and a `t_{c'}`-partial derivative is zero when in each product
  term one factor does not depend on the coordinate of its derivative.

## Searches

Mathlib `d13f23b7` has `DependsOn` (`Mathlib/Logic/Function/DependsOn.lean`) without derivatives;
this library has the mixed second derivative from coordinate partials
(`iteratedFDeriv_two_single_eq_of_hasDerivAt_update`) and no vanishing statement.
-/

@[expose] public section

open Filter Function Topology

variable {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜] [DecidableEq ι] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

/-- **A partial derivative in a coordinate that the function does not depend on is zero**: if
`f` depends only on the coordinates in `s` and `c ∉ s`, every derivative of `z ↦ f (u[c ↦ z])`
is `0`. -/
theorem eq_zero_of_hasDerivAt_update_of_dependsOn {f : (ι → 𝕜) → F} {s : Set ι} {u : ι → 𝕜}
    {c : ι} {f' : F} {x : 𝕜} (hf : DependsOn f s) (hc : c ∉ s)
    (h : HasDerivAt (fun z ↦ f (update u c z)) f' x) : f' = 0 :=
  h.unique ((hasDerivAt_const x (f u)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    hf fun i hi ↦ update_of_ne (fun h : i = c ↦ hc (h ▸ hi)) z u))

/-- **A mixed partial derivative of a function not depending on both coordinates is zero**: if
`f` depends only on the coordinates in `s`, `c ∉ s` or `c' ∉ s`, and `g w` is a `t_c`-partial
derivative of `f` at `t[c' ↦ w]` for `w` near `t_{c'}`, then `g` has the derivative `0` at
`t_{c'}`. -/
theorem hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn {f : (ι → 𝕜) → F} {s : Set ι}
    {t : ι → 𝕜} {c c' : ι} (hf : DependsOn f s) (hs : c ∉ s ∨ c' ∉ s) {g : 𝕜 → F}
    (hg : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ f (update (update t c' w) c z)) (g w) (t c)) :
    HasDerivAt g 0 (t c') := by
  rcases hs with hc | hc'
  · exact (hasDerivAt_const (t c') (0 : F)).congr_of_eventuallyEq
      (hg.mono fun w hw ↦ eq_zero_of_hasDerivAt_update_of_dependsOn hf hc hw)
  · have h0 := hg.self_of_nhds
    refine (hasDerivAt_const (t c') (g (t c'))).congr_of_eventuallyEq (hg.mono fun w hw ↦ ?_)
    have hw' : HasDerivAt (fun z ↦ f (update (update t c' (t c')) c z)) (g w) (t c) :=
      hw.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ hf fun i hi ↦ by
        have hi' : i ≠ c' := fun h ↦ hc' (h ▸ hi)
        simp [update_apply, hi'])
    exact hw'.unique h0

/-- **A mixed partial derivative of a matrix-valued function is zero entrywise**: if every entry
of `P` does not depend on `t_c` or does not depend on `t_{c'}`, and `P₁ w` is a `t_c`-partial
derivative of `P` at `t[c' ↦ w]` for `w` near `t_{c'}`, then `P₁` has the derivative `0` at
`t_{c'}`. -/
theorem Matrix.hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn {m n : Type*} [Finite n]
    {P : (ι → 𝕜) → Matrix m n 𝕜} {P₁ : 𝕜 → Matrix m n 𝕜} {t : ι → 𝕜} {c c' : ι}
    (hP : ∀ i j, DependsOn (fun u ↦ P u i j) {c}ᶜ ∨ DependsOn (fun u ↦ P u i j) {c'}ᶜ)
    (hP₁ : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ P (update (update t c' w) c z)) (P₁ w) (t c)) :
    HasDerivAt P₁ 0 (t c') := by
  have := Fintype.ofFinite n
  refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
  have hg := hP₁.mono fun w hw ↦ hasDerivAt_pi.1 (hasDerivAt_pi.1 hw i) j
  rcases hP i j with h | h
  · exact _root_.hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn h
      (Or.inl (Set.notMem_compl_iff.2 (Set.mem_singleton c))) hg
  · exact _root_.hasDerivAt_zero_of_hasDerivAt_update_of_dependsOn h
      (Or.inr (Set.notMem_compl_iff.2 (Set.mem_singleton c'))) hg

/-- **A product of two partial derivatives in separated coordinates is zero**: for
matrix-valued `P`, `Q` with the `t_c`-partial derivative `P₁` of `P` and the `t_{c'}`-partial
derivative `Q₂` of `Q` at `t`, if in every product term `P i k * Q k j` the entry of `P` does not
depend on `t_c` or the entry of `Q` does not depend on `t_{c'}`, then `P₁ * Q₂ = 0`. -/
theorem Matrix.mul_eq_zero_of_hasDerivAt_update_of_dependsOn {l m n : Type*} [Fintype m]
    [Finite n] {P : (ι → 𝕜) → Matrix l m 𝕜} {Q : (ι → 𝕜) → Matrix m n 𝕜} {P₁ : Matrix l m 𝕜}
    {Q₂ : Matrix m n 𝕜} {t : ι → 𝕜} {c c' : ι}
    (hP : HasDerivAt (fun z ↦ P (update t c z)) P₁ (t c))
    (hQ : HasDerivAt (fun w ↦ Q (update t c' w)) Q₂ (t c'))
    (hsep : ∀ i k j, DependsOn (fun u ↦ P u i k) {c}ᶜ ∨ DependsOn (fun u ↦ Q u k j) {c'}ᶜ) :
    P₁ * Q₂ = 0 := by
  have := Fintype.ofFinite n
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases hsep i k j with h | h
  · rw [eq_zero_of_hasDerivAt_update_of_dependsOn h
      (Set.notMem_compl_iff.2 (Set.mem_singleton c)) (hasDerivAt_pi.1 (hasDerivAt_pi.1 hP i) k),
      zero_mul]
  · rw [eq_zero_of_hasDerivAt_update_of_dependsOn h
      (Set.notMem_compl_iff.2 (Set.mem_singleton c')) (hasDerivAt_pi.1 (hasDerivAt_pi.1 hQ k) j),
      mul_zero]
