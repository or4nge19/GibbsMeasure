/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.HilbertSchmidt

/-!
# Regrouping the trace of an alternating product

For Hilbert–Schmidt maps `Xᵢ : E → F` and bounded `Uᵢ` on `F`, the trace on `E` of the cyclic
word `∏ᵢ X_{i-1}⋆ Uᵢ Xᵢ` (indices modulo `n + 1`) is the trace on `F` of `∏ᵢ Uᵢ Xᵢ Xᵢ⋆`: the
word is `X_n⋆ (U₀ X₀ X₀⋆ U₁ ⋯ X_{n-1}⋆ U_n X_n)`, and the first factor moves to the end by the
cyclicity of the trace of Hilbert–Schmidt maps (`ContinuousLinearMap.tsum_inner_comp_apply_comm`).
This is the passage from the site-plane trace `Tr (∏ X_{j+1}⋆ U_j X_j)` to the link-plane trace
`Tr (∏ U_j X_j X_j⋆)` of [LP] `eq:slab-external-trace` and `thm:slab-gaussian`.

## Main results

* `ContinuousLinearMap.list_ofFn_prod_comp_shift`: `∏ᵢ (Pᵢ Qᵢ) = P₀ (∏_{i<n} Qᵢ P_{i+1}) Q_n`.
* `ContinuousLinearMap.tsum_inner_list_prod_adjoint_comp_rotate`.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1–5.2: `eq:slab-external-trace`, the proof of `thm:slab-gaussian`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

theorem finRotate_symm_zero (n : ℕ) : (finRotate (n + 1)).symm 0 = Fin.last n := by
  rw [Equiv.symm_apply_eq, finRotate_last]

theorem finRotate_symm_succ {n : ℕ} (i : Fin n) :
    (finRotate (n + 1)).symm i.succ = i.castSucc := by
  rw [Equiv.symm_apply_eq]
  ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
  simp

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Shifting an alternating product**: `∏ᵢ (Pᵢ Qᵢ) = P₀ (∏_{i<n} Qᵢ P_{i+1}) Q_n`. -/
theorem list_ofFn_prod_comp_shift :
    ∀ {n : ℕ} (P : Fin (n + 1) → E →L[𝕜] F) (Q : Fin (n + 1) → F →L[𝕜] E),
      (List.ofFn fun i ↦ P i ∘L Q i).prod =
        P 0 ∘L (List.ofFn fun i : Fin n ↦ Q i.castSucc ∘L P i.succ).prod ∘L Q (Fin.last n)
  | 0, P, Q => by
    simp
    rfl
  | n + 1, P, Q => by
    rw [List.ofFn_succ, List.prod_cons,
      list_ofFn_prod_comp_shift (fun i ↦ P i.succ) (fun i ↦ Q i.succ),
      List.ofFn_succ (n := n), List.prod_cons]
    simp only [Fin.succ_castSucc, Fin.succ_last, mul_def, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    rfl

variable [CompleteSpace E] [CompleteSpace F] {ι κ : Type*}

/-- **The site-plane trace of a cyclic word is a link-plane trace**: for Hilbert–Schmidt
`Xᵢ : E → F` and bounded `Uᵢ` on `F`,
`tr_E ∏ᵢ (X_{i-1}⋆ Uᵢ Xᵢ) = tr_F ∏ᵢ (Uᵢ Xᵢ Xᵢ⋆)`, indices modulo `n + 1`, in any Hilbert bases. -/
theorem tsum_inner_list_prod_adjoint_comp_rotate (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) {n : ℕ} (U : Fin (n + 1) → F →L[𝕜] F)
    (X : Fin (n + 1) → E →L[𝕜] F) (hX : ∀ i, ∑' j, ‖X i (b j)‖ₑ ^ 2 ≠ ∞) :
    ∑' j, ⟪b j, (List.ofFn fun i ↦ adjoint (X ((finRotate (n + 1)).symm i)) ∘L
        (U i ∘L X i)).prod (b j)⟫_𝕜 =
      ∑' k, ⟪c k, (List.ofFn fun i ↦ U i * (X i ∘L adjoint (X i))).prod (c k)⟫_𝕜 := by
  set M := (List.ofFn fun i : Fin n ↦ adjoint (X i.castSucc) ∘L (U i.succ ∘L X i.succ)).prod
  have hL : (List.ofFn fun i ↦ adjoint (X ((finRotate (n + 1)).symm i)) ∘L
      (U i ∘L X i)).prod = adjoint (X (Fin.last n)) ∘L ((U 0 ∘L X 0) ∘L M) := by
    rw [List.ofFn_succ, List.prod_cons, finRotate_symm_zero]
    simp only [finRotate_symm_succ, mul_def, comp_assoc]
    rfl
  have hR : (List.ofFn fun i ↦ U i * (X i ∘L adjoint (X i))).prod =
      ((U 0 ∘L X 0) ∘L M) ∘L adjoint (X (Fin.last n)) := by
    have := list_ofFn_prod_comp_shift (fun i ↦ U i ∘L X i) (fun i ↦ adjoint (X i))
    simp only [comp_assoc] at this ⊢
    rw [← this]
    rfl
  rw [hL, hR, tsum_inner_comp_apply_comm b c]
  · rw [← tsum_enorm_apply_sq_eq_adjoint _ b c]
    exact hX _
  · rw [comp_assoc]
    refine ne_top_of_le_ne_top ?_ (tsum_enorm_comp_apply_sq_le (U 0) (X 0 ∘L M) b)
    refine ENNReal.mul_ne_top (by simp) ?_
    refine ne_top_of_le_ne_top ?_ (tsum_enorm_apply_comp_sq_le (X 0) M b b)
    exact ENNReal.mul_ne_top (by simp) (hX 0)

end ContinuousLinearMap
