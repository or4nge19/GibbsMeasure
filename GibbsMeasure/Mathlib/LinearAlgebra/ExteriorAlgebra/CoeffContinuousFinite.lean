/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffContinuous

/-!
# Continuity of substituted coefficients for a finite target index

The `[Finite V]` forms of `ExteriorAlgebra.continuous_repr_map_pairMap_sum` and
`ExteriorAlgebra.continuousOn_repr_map_pairMap` (whose `[Fintype V]` is not used in their
statements): the target index of the substitution only has to be finite. The basis
`Pi.basisFun ℂ (V ×ₗ Fin 2)` needs `Finite (V ×ₗ Fin 2)`, which is not synthesized from
`[Finite V]` through the lexicographic synonym, so it is supplied in the statements.

* `ExteriorAlgebra.continuous_repr_map_pairMap_sum_of_finite`
* `ExteriorAlgebra.continuousOn_repr_map_pairMap_of_finite`
-/

@[expose] public section

namespace ExteriorAlgebra

/-- **The coefficients of a substitution are continuous in its data**, for a finite target index
(`continuous_repr_map_pairMap_sum` at `Fintype.ofFinite V`). -/
theorem continuous_repr_map_pairMap_sum_of_finite {κ V : Type*} [Fintype κ] [LinearOrder κ]
    [Finite V] [LinearOrder V] (S : Finset (V ×ₗ Fin 2)) :
    haveI : Finite (V ×ₗ Fin 2) := inferInstanceAs (Finite (V × Fin 2))
    Continuous fun p : (V → κ → ℂ) × (V → κ → ℂ) × (Finset (κ ×ₗ Fin 2) → ℂ) ↦
      (Pi.basisFun ℂ (V ×ₗ Fin 2)).ExteriorAlgebra.repr (map (pairMap (Matrix.of p.1)
        (Matrix.of p.2.1)) (∑ T, p.2.2 T • (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra T)) S :=
  @continuous_repr_map_pairMap_sum κ V _ _ (Fintype.ofFinite V) _ S

/-- **The coefficients of a substitution are continuous where its data are**, for a finite target
index (`continuousOn_repr_map_pairMap` at `Fintype.ofFinite V`). No compiled joint instance (the
consumers have `[Fintype V]` and use the merged lemma). -/
theorem continuousOn_repr_map_pairMap_of_finite {κ V : Type*} [Fintype κ] [LinearOrder κ]
    [Finite V] [LinearOrder V] {D : Type*} [TopologicalSpace D] {t : Set D}
    {P Q : D → Matrix V κ ℂ} {x : D → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hP : ∀ i j, ContinuousOn (fun e ↦ P e i j) t) (hQ : ∀ i j, ContinuousOn (fun e ↦ Q e i j) t)
    (hx : ∀ T, ContinuousOn
      (fun e ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (x e) T) t)
    (S : Finset (V ×ₗ Fin 2)) :
    haveI : Finite (V ×ₗ Fin 2) := inferInstanceAs (Finite (V × Fin 2))
    ContinuousOn (fun e ↦ (Pi.basisFun ℂ (V ×ₗ Fin 2)).ExteriorAlgebra.repr
      (map (pairMap (P e) (Q e)) (x e)) S) t :=
  @continuousOn_repr_map_pairMap κ V _ _ (Fintype.ofFinite V) _ D _ t P Q x hP hQ hx S

end ExteriorAlgebra
