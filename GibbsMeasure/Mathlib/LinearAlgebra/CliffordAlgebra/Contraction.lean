/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Linear maps out of a Clifford algebra fixed by a contraction recursion

A linear map `F` out of `CliffordAlgebra Q`, into any module, is determined by its value at `1`
once it turns left multiplication by a generator into a left contraction,
`F (ι Q m * x) = F (contractLeft (φ m) x)` for a fixed family `φ : M → Module.Dual R M`
(`CliffordAlgebra.linearMap_ext_of_map_ι_mul`). No basis, no finiteness, no grading, and no
hypothesis on `Q` or on `φ` (which need not be linear).

The proof runs `CliffordAlgebra.left_induction` on the statement that `F` and `G` agree on every
iterated left contraction of `x`.

## Searches

Pinned Mathlib has `CliffordAlgebra.hom_ext` and `ExteriorAlgebra.hom_ext` for algebra maps and
`ExteriorAlgebra.lhom_ext` for linear maps out of an exterior algebra (through `ιMulti`).
Declaration search for a linear map determined by a recursion through `contractLeft`, in pinned
Mathlib and in this library: no hit.
-/

@[expose] public section

namespace CliffordAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {Q : QuadraticForm R M}

/-- **A linear map out of a Clifford algebra is fixed by a contraction recursion.** For any
family `φ : M → Module.Dual R M`, two linear maps `F G : CliffordAlgebra Q →ₗ[R] N` that agree at
`1` and both satisfy `F (ι Q m * x) = F (contractLeft (φ m) x)` for all `m` and `x` are equal. -/
theorem linearMap_ext_of_map_ι_mul (φ : M → Module.Dual R M) {F G : CliffordAlgebra Q →ₗ[R] N}
    (h1 : F 1 = G 1) (hF : ∀ m x, F (ι Q m * x) = F (contractLeft (φ m) x))
    (hG : ∀ m x, G (ι Q m * x) = G (contractLeft (φ m) x)) : F = G := by
  have hact : ∀ (es : List (Module.Dual R M)) (d : Module.Dual R M) (x : CliffordAlgebra Q),
      ((es ++ [d]).map ⇑(contractLeft (Q := Q))).prod x =
        (es.map ⇑(contractLeft (Q := Q))).prod (contractLeft d x) := fun es d x ↦ by
    simp only [List.map_append, List.prod_append, Module.End.mul_apply, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hzero : ∀ (r : R) (ds : List (Module.Dual R M)) (d : Module.Dual R M),
      ((d :: ds).map ⇑(contractLeft (Q := Q))).prod (algebraMap R (CliffordAlgebra Q) r) = 0 := by
    intro r ds
    induction ds with
    | nil =>
      intro d
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        contractLeft_algebraMap]
    | cons d' ds ih =>
      intro d
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih d', map_zero]
  have hstep : ∀ (m : M) (ds : List (Module.Dual R M)) (w : CliffordAlgebra Q),
      (∀ es : List (Module.Dual R M), F ((es.map ⇑(contractLeft (Q := Q))).prod w) =
        G ((es.map ⇑(contractLeft (Q := Q))).prod w)) →
      F ((ds.reverse.map ⇑(contractLeft (Q := Q))).prod (ι Q m * w)) =
        G ((ds.reverse.map ⇑(contractLeft (Q := Q))).prod (ι Q m * w)) := by
    intro m ds
    induction ds with
    | nil =>
      intro w hw
      have h := hw [φ m]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
      simp only [List.reverse_nil, List.map_nil, List.prod_nil, Module.End.one_apply]
      rw [hF, hG, h]
    | cons d ds ih =>
      intro w hw
      have hw' : ∀ es : List (Module.Dual R M),
          F ((es.map ⇑(contractLeft (Q := Q))).prod (contractLeft d w)) =
            G ((es.map ⇑(contractLeft (Q := Q))).prod (contractLeft d w)) := fun es ↦ by
        rw [← hact]
        exact hw (es ++ [d])
      rw [List.reverse_cons, hact, contractLeft_ι_mul]
      simp only [map_sub, map_smul]
      rw [hw ds.reverse, ih (contractLeft d w) hw']
  suffices H : ∀ (x : CliffordAlgebra Q) (ds : List (Module.Dual R M)),
      F ((ds.map ⇑(contractLeft (Q := Q))).prod x) =
        G ((ds.map ⇑(contractLeft (Q := Q))).prod x) by
    refine LinearMap.ext fun x ↦ ?_
    simpa only [List.map_nil, List.prod_nil, Module.End.one_apply] using H x []
  intro x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    intro ds
    cases ds with
    | nil =>
      simp only [List.map_nil, List.prod_nil, Module.End.one_apply]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
    | cons d ds => rw [hzero, map_zero, map_zero]
  | add x y hx hy =>
    intro ds
    simp only [map_add, hx ds, hy ds]
  | ι_mul x m hx =>
    intro ds
    simpa only [List.reverse_reverse] using hstep m ds.reverse x hx

end CliffordAlgebra
