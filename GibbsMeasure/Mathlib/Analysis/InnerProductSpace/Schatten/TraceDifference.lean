/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Products

/-!
# The fourth-power trace difference in `S₄`

For bounded operators `X, Z` in the Schatten class `S₄` of a Hilbert space, in every Hilbert
basis,

  `|tr X⁴ - tr Z⁴| ≤ 4 max(‖X‖₄, ‖Z‖₄)³ ‖X - Z‖₄`

(`ContinuousLinearMap.enorm_tsum_inner_pow_four_sub_le`). The difference `X⁴ - Z⁴` telescopes
into the four products `Z^k (X - Z) X^{3-k}`; each is of trace class with
`|tr| ≤ ∏ ‖·‖₄` (`ContinuousLinearMap.enorm_tsum_inner_mul_mul_mul_le`, the trace Hölder
inequality `ContinuousLinearMap.enorm_tsum_inner_prod_ofFn_le` with four exponents `4`).

## References

* QED3 `31a47c5`, proof of `prop:response-fourth`, (eq:response-fourth-trace-difference),
  L16066–16069 (telescoping and Hölder).
-/

@[expose] public section

open ENNReal
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- **Hölder for four factors**: `‖A B C D‖₁ ≤ ‖A‖₄ ‖B‖₄ ‖C‖₄ ‖D‖₄`. -/
theorem eSchattenNorm_one_mul_mul_mul_le (A B C D : E →L[𝕜] E) :
    (A * B * C * D).eSchattenNorm 1 ≤
      A.eSchattenNorm 4 * B.eSchattenNorm 4 * C.eSchattenNorm 4 * D.eSchattenNorm 4 := by
  have h := eSchattenNorm_prod_ofFn_le (k := 3) ![A, B, C, D] (p := fun _ ↦ 4)
    (fun _ ↦ by norm_num) (r := 1) (by norm_num)
  simpa [List.ofFn_succ, Fin.prod_univ_succ, mul_assoc] using h

/-- **Trace Hölder for four factors**: `|tr (A B C D)| ≤ ‖A‖₄ ‖B‖₄ ‖C‖₄ ‖D‖₄`, in every Hilbert
basis. -/
theorem enorm_tsum_inner_mul_mul_mul_le {ι : Type*} (b : HilbertBasis ι 𝕜 E)
    (A B C D : E →L[𝕜] E) :
    ‖∑' i, ⟪b i, (A * B * C * D) (b i)⟫_𝕜‖ₑ ≤
      A.eSchattenNorm 4 * B.eSchattenNorm 4 * C.eSchattenNorm 4 * D.eSchattenNorm 4 :=
  enorm_tsum_le_tsum_enorm.trans ((tsum_enorm_inner_apply_le_eSchattenNorm_one b _).trans
    (eSchattenNorm_one_mul_mul_mul_le A B C D))

/-- **The fourth-power trace difference** (QED3 `31a47c5`,
(eq:response-fourth-trace-difference)): for `X, Z ∈ S₄`,
`|tr X⁴ - tr Z⁴| ≤ 4 max(‖X‖₄, ‖Z‖₄)³ ‖X - Z‖₄`, in every Hilbert basis. -/
theorem enorm_tsum_inner_pow_four_sub_le {ι : Type*} (b : HilbertBasis ι 𝕜 E)
    {X Z : E →L[𝕜] E} (hX : X.IsSchatten 4) (hZ : Z.IsSchatten 4) :
    ‖∑' i, ⟪b i, (X ^ 4) (b i)⟫_𝕜 - ∑' i, ⟪b i, (Z ^ 4) (b i)⟫_𝕜‖ₑ ≤
      4 * max (X.eSchattenNorm 4) (Z.eSchattenNorm 4) ^ 3 * (X - Z).eSchattenNorm 4 := by
  have hXZ : (X - Z).IsSchatten 4 := by
    have hn : ((-1 : E →L[𝕜] E) * Z).IsSchatten 4 := hZ.comp_left (by norm_num) (-1)
    rw [neg_one_mul] at hn
    rw [sub_eq_add_neg]
    exact hX.add (by norm_num) hn
  have hsum : ∀ A B C D : E →L[𝕜] E, A.IsSchatten 4 → B.IsSchatten 4 → C.IsSchatten 4 →
      D.IsSchatten 4 → Summable fun i ↦ ⟪b i, (A * B * C * D) (b i)⟫_𝕜 :=
    fun A B C D hA hB hC hD ↦ summable_inner_apply_of_isSchatten_one b (ne_top_of_le_ne_top
      (mul_ne_top (mul_ne_top (mul_ne_top hA hB) hC) hD) (eSchattenNorm_one_mul_mul_mul_le A B C D))
  have s0 := hsum _ _ _ _ hXZ hX hX hX
  have s1 := hsum _ _ _ _ hZ hXZ hX hX
  have s2 := hsum _ _ _ _ hZ hZ hXZ hX
  have s3 := hsum _ _ _ _ hZ hZ hZ hXZ
  have h4 : ∀ T : E →L[𝕜] E, T ^ 4 = T * T * T * T := fun T ↦ by
    rw [pow_succ, pow_succ, pow_succ, pow_one]
  have htel : X * X * X * X - Z * Z * Z * Z = (X - Z) * X * X * X + Z * (X - Z) * X * X +
      Z * Z * (X - Z) * X + Z * Z * Z * (X - Z) := by noncomm_ring
  have key : ∑' i, ⟪b i, (X ^ 4) (b i)⟫_𝕜 - ∑' i, ⟪b i, (Z ^ 4) (b i)⟫_𝕜 =
      ∑' i, ⟪b i, ((X - Z) * X * X * X) (b i)⟫_𝕜 + ∑' i, ⟪b i, (Z * (X - Z) * X * X) (b i)⟫_𝕜 +
        ∑' i, ⟪b i, (Z * Z * (X - Z) * X) (b i)⟫_𝕜 +
          ∑' i, ⟪b i, (Z * Z * Z * (X - Z)) (b i)⟫_𝕜 := by
    rw [h4 X, h4 Z, ← (hsum _ _ _ _ hX hX hX hX).tsum_sub (hsum _ _ _ _ hZ hZ hZ hZ),
      ← s0.tsum_add s1, ← (s0.add s1).tsum_add s2, ← ((s0.add s1).add s2).tsum_add s3]
    refine tsum_congr fun i ↦ ?_
    rw [← inner_sub_right, ← sub_apply, htel]
    simp only [add_apply, inner_add_right]
  have hXM : X.eSchattenNorm 4 ≤ max (X.eSchattenNorm 4) (Z.eSchattenNorm 4) := le_max_left _ _
  have hZM : Z.eSchattenNorm 4 ≤ max (X.eSchattenNorm 4) (Z.eSchattenNorm 4) := le_max_right _ _
  rw [key]
  refine ((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
    (add_le_add (enorm_add_le _ _) le_rfl)) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (add_le_add (enorm_tsum_inner_mul_mul_mul_le b _ _ _ _)
    (enorm_tsum_inner_mul_mul_mul_le b _ _ _ _)) (enorm_tsum_inner_mul_mul_mul_le b _ _ _ _))
      (enorm_tsum_inner_mul_mul_mul_le b _ _ _ _)).trans ?_
  generalize max (X.eSchattenNorm 4) (Z.eSchattenNorm 4) = M at hXM hZM ⊢
  calc _ ≤ (X - Z).eSchattenNorm 4 * M * M * M + M * (X - Z).eSchattenNorm 4 * M * M +
        M * M * (X - Z).eSchattenNorm 4 * M + M * M * M * (X - Z).eSchattenNorm 4 := by gcongr
    _ = 4 * M ^ 3 * (X - Z).eSchattenNorm 4 := by ring

end ContinuousLinearMap
