/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchattenClass

/-!
# Approximation numbers and Schatten norms under mutual contractions

If `T' = A T B` and `T = A' T' B'` with contractions `A, B, A', B'` (operator norms `≤ 1`), then
`T` and `T'` have the same approximation numbers, hence the same Schatten norms for every
exponent. Two cases occur for the slab operators of a chain of slabs: composition with unitaries
on both sides, and transport by isometries between two Hilbert spaces (`J T J'⋆` with
`J⋆ J = 1`, `J'⋆ J' = 1`).

* `ContinuousLinearMap.approximationNumber_comp_comp_le`: `aₙ(A T B) ≤ aₙ(T)` for contractions.
* `ContinuousLinearMap.approximationNumber_eq_of_eq_comp_comp`,
  `ContinuousLinearMap.eSchattenNorm_eq_of_eq_comp_comp`,
  `ContinuousLinearMap.schattenNorm_eq_of_eq_comp_comp`: equality under mutual contractions.
* `ContinuousLinearMap.approximationNumber_comp_comp_of_mem_unitary`,
  `ContinuousLinearMap.schattenNorm_comp_comp_of_mem_unitary`,
  `ContinuousLinearMap.schattenNorm_comp_of_mem_unitary`: `‖U T V‖_p = ‖T‖_p`, `‖U T‖_p = ‖T‖_p`
  for unitaries `U`, `V`.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F E' F' : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

/-- **Contractions do not increase approximation numbers**: `aₙ(A T B) ≤ aₙ(T)` for
`‖A‖ ≤ 1`, `‖B‖ ≤ 1` (`approximationNumber_comp_le_norm_mul`,
`approximationNumber_comp_le_mul_norm`). -/
theorem approximationNumber_comp_comp_le {A : F →L[𝕜] F'} {B : E' →L[𝕜] E} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (T : E →L[𝕜] F) (n : ℕ) :
    (A ∘L T ∘L B).approximationNumber n ≤ T.approximationNumber n := by
  have h1 := approximationNumber_comp_le_norm_mul A (T ∘L B) n
  have h2 := approximationNumber_comp_le_mul_norm T B n
  have h0 := approximationNumber_nonneg T n
  have h0' := approximationNumber_nonneg (T ∘L B) n
  calc (A ∘L T ∘L B).approximationNumber n ≤ ‖A‖ * (T ∘L B).approximationNumber n := h1
    _ ≤ 1 * (T.approximationNumber n * 1) :=
        mul_le_mul hA (h2.trans (mul_le_mul_of_nonneg_left hB h0)) h0' zero_le_one
    _ = T.approximationNumber n := by rw [one_mul, mul_one]

/-- **Mutual contractions preserve approximation numbers**: if `T' = A T B` and `T = A' T' B'`
with contractions `A, B, A', B'`, then `aₙ(T') = aₙ(T)`. -/
theorem approximationNumber_eq_of_eq_comp_comp {T : E →L[𝕜] F} {T' : E' →L[𝕜] F'}
    {A : F →L[𝕜] F'} {B : E' →L[𝕜] E} {A' : F' →L[𝕜] F} {B' : E →L[𝕜] E'} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (hA' : ‖A'‖ ≤ 1) (hB' : ‖B'‖ ≤ 1) (h : T' = A ∘L T ∘L B)
    (h' : T = A' ∘L T' ∘L B') (n : ℕ) :
    T'.approximationNumber n = T.approximationNumber n := by
  refine le_antisymm ?_ ?_
  · rw [h]
    exact approximationNumber_comp_comp_le hA hB T n
  · conv_lhs => rw [h']
    exact approximationNumber_comp_comp_le hA' hB' T' n

/-- **Mutual contractions preserve the Schatten norms** (in `ℝ≥0∞`, every exponent):
`approximationNumber_eq_of_eq_comp_comp`. -/
theorem eSchattenNorm_eq_of_eq_comp_comp {T : E →L[𝕜] F} {T' : E' →L[𝕜] F'}
    {A : F →L[𝕜] F'} {B : E' →L[𝕜] E} {A' : F' →L[𝕜] F} {B' : E →L[𝕜] E'} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (hA' : ‖A'‖ ≤ 1) (hB' : ‖B'‖ ≤ 1) (h : T' = A ∘L T ∘L B)
    (h' : T = A' ∘L T' ∘L B') (p : ℝ) :
    T'.eSchattenNorm p = T.eSchattenNorm p := by
  simp only [eSchattenNorm, approximationNumber_eq_of_eq_comp_comp hA hB hA' hB' h h']

/-- **Mutual contractions preserve the Schatten norms** (real form,
`eSchattenNorm_eq_of_eq_comp_comp`). -/
theorem schattenNorm_eq_of_eq_comp_comp {T : E →L[𝕜] F} {T' : E' →L[𝕜] F'}
    {A : F →L[𝕜] F'} {B : E' →L[𝕜] E} {A' : F' →L[𝕜] F} {B' : E →L[𝕜] E'} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (hA' : ‖A'‖ ≤ 1) (hB' : ‖B'‖ ≤ 1) (h : T' = A ∘L T ∘L B)
    (h' : T = A' ∘L T' ∘L B') (p : ℝ) :
    T'.schattenNorm p = T.schattenNorm p :=
  congrArg ENNReal.toReal (eSchattenNorm_eq_of_eq_comp_comp hA hB hA' hB' h h' p)

variable [CompleteSpace E] [CompleteSpace F]

/-- **Unitaries on both sides preserve the approximation numbers**: `aₙ(U T V) = aₙ(T)`
(`approximationNumber_eq_of_eq_comp_comp` with `U⋆`, `V⋆`; a unitary is a contraction,
`norm_map_of_mem_unitary`). -/
theorem approximationNumber_comp_comp_of_mem_unitary {U : F →L[𝕜] F}
    (hU : U ∈ unitary (F →L[𝕜] F)) {V : E →L[𝕜] E} (hV : V ∈ unitary (E →L[𝕜] E))
    (T : E →L[𝕜] F) (n : ℕ) :
    (U ∘L T ∘L V).approximationNumber n = T.approximationNumber n := by
  have hF : ∀ {W : F →L[𝕜] F}, W ∈ unitary (F →L[𝕜] F) → ‖W‖ ≤ 1 := fun hW ↦
    opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact (norm_map_of_mem_unitary hW x).le
  have hE : ∀ {W : E →L[𝕜] E}, W ∈ unitary (E →L[𝕜] E) → ‖W‖ ≤ 1 := fun hW ↦
    opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact (norm_map_of_mem_unitary hW x).le
  have hU' : ∀ y, star U (U y) = y := fun y ↦ by
    have e := congrArg (fun W : F →L[𝕜] F ↦ W y) (Unitary.star_mul_self_of_mem hU)
    exact e
  have hV' : ∀ y, V (star V y) = y := fun y ↦ by
    have e := congrArg (fun W : E →L[𝕜] E ↦ W y) (Unitary.mul_star_self_of_mem hV)
    exact e
  refine approximationNumber_eq_of_eq_comp_comp (A' := star U) (B' := star V) (hF hU) (hE hV)
    (hF (Unitary.star_mem hU)) (hE (Unitary.star_mem hV)) rfl ?_ n
  ext x
  simp only [comp_apply, hV', hU']

/-- **Unitaries on both sides preserve the Schatten norms**: `‖U T V‖_p = ‖T‖_p`, every `p`
(`approximationNumber_comp_comp_of_mem_unitary`). -/
theorem schattenNorm_comp_comp_of_mem_unitary {U : F →L[𝕜] F}
    (hU : U ∈ unitary (F →L[𝕜] F)) {V : E →L[𝕜] E} (hV : V ∈ unitary (E →L[𝕜] E))
    (T : E →L[𝕜] F) (p : ℝ) :
    (U ∘L T ∘L V).schattenNorm p = T.schattenNorm p := by
  simp only [schattenNorm, eSchattenNorm, approximationNumber_comp_comp_of_mem_unitary hU hV]

/-- **A unitary on the left preserves the Schatten norms**: `‖U T‖_p = ‖T‖_p`
(`schattenNorm_comp_comp_of_mem_unitary` with `V = 1`). -/
theorem schattenNorm_comp_of_mem_unitary {U : F →L[𝕜] F} (hU : U ∈ unitary (F →L[𝕜] F))
    (T : E →L[𝕜] F) (p : ℝ) : (U ∘L T).schattenNorm p = T.schattenNorm p := by
  have h := schattenNorm_comp_comp_of_mem_unitary hU (one_mem (unitary (E →L[𝕜] E))) T p
  have e : T ∘L (1 : E →L[𝕜] E) = T := ContinuousLinearMap.ext fun _ ↦ rfl
  rwa [e] at h

end ContinuousLinearMap
