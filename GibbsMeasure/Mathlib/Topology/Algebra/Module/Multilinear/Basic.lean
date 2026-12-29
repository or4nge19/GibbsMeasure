/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Bilinearity of a continuous multilinear map in two variables

`ContinuousMultilinearMap.apply_vec2_add_smul_left`, `apply_vec2_add_smul_right`: a continuous
multilinear map of two variables, evaluated at `![x, y]`, is linear in `x` and in `y`.
-/

@[expose] public section

namespace ContinuousMultilinearMap

variable {𝕜 E G : Type*} [CommSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G]

theorem apply_vec2_add_smul_left (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ E) G)
    (a b : 𝕜) (x y w : E) : f ![a • x + b • y, w] = a • f ![x, w] + b • f ![y, w] := by
  change f (Fin.cons _ ![w]) = a • f (Fin.cons x ![w]) + b • f (Fin.cons y ![w])
  rw [f.cons_add, f.cons_smul, f.cons_smul]

theorem apply_vec2_add_smul_right (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 ↦ E) G)
    (a b : 𝕜) (x y w : E) : f ![w, a • x + b • y] = a • f ![w, x] + b • f ![w, y] := by
  have hv : ∀ u : E, (![w, u] : Fin 2 → E) = Fin.snoc (α := fun _ ↦ E) ![w] u := fun u ↦ by
    funext i
    fin_cases i <;> rfl
  rw [hv, hv, hv]
  have h₁ := f.toMultilinearMap.snoc_add ![w] (a • x) (b • y)
  have h₂ := f.toMultilinearMap.snoc_smul ![w] a x
  have h₃ := f.toMultilinearMap.snoc_smul ![w] b y
  simp only [ContinuousMultilinearMap.coe_coe] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, RingHom.id_apply, RingHom.id_apply]

end ContinuousMultilinearMap
