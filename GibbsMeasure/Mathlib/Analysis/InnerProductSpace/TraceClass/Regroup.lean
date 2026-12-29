/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.HilbertSchmidt

/-!
# Regrouping the trace of an alternating product

For bounded families `Pᵢ : E → F` and `Qᵢ : F → E`, the trace of the alternating cycle
`∏ᵢ Q_{i-1} Pᵢ` on `E` is the trace of `∏ᵢ Pᵢ Qᵢ` on `F`, with indices modulo the length.
The cut can use Hilbert–Schmidt `P₀` and final `Q`, or, for at least two factors,
Hilbert–Schmidt first and last `P`. In the latter form every `Q` is merely bounded.
Every other map may vary independently.

The adjoint-family form `Pᵢ = Uᵢ Xᵢ`, `Qᵢ = Xᵢ⋆` is a corollary with its original
statement. It supplies the operator regrouping used for site-plane and link-plane traces.

## Main results

* `ContinuousLinearMap.list_ofFn_prod_comp_shift`: `∏ᵢ (Pᵢ Qᵢ) = P₀ (∏_{i<n} Qᵢ P_{i+1}) Q_n`.
* `ContinuousLinearMap.tsum_inner_comp_comp_apply_comm`: a bounded map moves past two
  Hilbert–Schmidt maps through three Hilbert spaces.
* `ContinuousLinearMap.tsum_inner_list_prod_comp_rotate`.
* `ContinuousLinearMap.tsum_inner_list_prod_comp_rotate_of_two`.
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

/-- A bounded map moves cyclically past two Hilbert–Schmidt maps through three
Hilbert spaces. No Hilbert–Schmidt premise is needed on the map crossing the cut. -/
theorem tsum_inner_comp_comp_apply_comm {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G] {ν : Type*}
    (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) (d : HilbertBasis ν 𝕜 G)
    (A : F →L[𝕜] E) (X : G →L[𝕜] F) (Y : E →L[𝕜] G)
    (hX : ∑' j, ‖X (d j)‖ₑ ^ 2 ≠ ∞) (hY : ∑' j, ‖Y (b j)‖ₑ ^ 2 ≠ ∞) :
    ∑' j, ⟪b j, (A ∘L X ∘L Y) (b j)⟫_𝕜 =
      ∑' j, ⟪c j, (X ∘L Y ∘L A) (c j)⟫_𝕜 := by
  have hAX : ∑' j, ‖(A ∘L X) (d j)‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hX)
      (tsum_enorm_comp_apply_sq_le A X d)
  have hYA : ∑' j, ‖(Y ∘L A) (c j)‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hY)
      (tsum_enorm_apply_comp_sq_le Y A c b)
  exact (tsum_inner_comp_apply_comm b d hAX hY).trans
    (by simpa only [comp_assoc] using tsum_inner_comp_apply_comm d c hYA hX)

/-- The trace of an alternating cyclic word is independent of its Hilbert-space cut.
Only the two maps crossing the new cut need be Hilbert–Schmidt. The remaining maps
may vary at every step and are only required to be bounded. -/
theorem tsum_inner_list_prod_comp_rotate (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) {n : ℕ}
    (P : Fin (n + 1) → E →L[𝕜] F) (Q : Fin (n + 1) → F →L[𝕜] E)
    (hP : ∑' j, ‖P 0 (b j)‖ₑ ^ 2 ≠ ∞)
    (hQ : ∑' j, ‖Q (Fin.last n) (c j)‖ₑ ^ 2 ≠ ∞) :
    ∑' j, ⟪b j, (List.ofFn fun i ↦ Q ((finRotate (n + 1)).symm i) ∘L P i).prod
      (b j)⟫_𝕜 =
      ∑' j, ⟪c j, (List.ofFn fun i ↦ P i ∘L Q i).prod (c j)⟫_𝕜 := by
  let M := (List.ofFn fun i : Fin n ↦ Q i.castSucc ∘L P i.succ).prod
  have hL : (List.ofFn fun i ↦ Q ((finRotate (n + 1)).symm i) ∘L P i).prod =
      Q (Fin.last n) ∘L (P 0 ∘L M) := by
    rw [List.ofFn_succ, List.prod_cons, finRotate_symm_zero]
    simp only [finRotate_symm_succ, mul_def, comp_assoc]
    rfl
  have hR : (List.ofFn fun i ↦ P i ∘L Q i).prod =
      (P 0 ∘L M) ∘L Q (Fin.last n) := by
    have h := list_ofFn_prod_comp_shift P Q
    simp only [comp_assoc] at h ⊢
    exact h
  rw [hL, hR]
  apply tsum_inner_comp_apply_comm b c hQ
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hP)
    (tsum_enorm_apply_comp_sq_le (P 0) M b b)

/-- The trace cut of a cycle with at least two factors can use its first and last
Hilbert–Schmidt `P` maps. Every `Q` map is only required to be bounded. -/
theorem tsum_inner_list_prod_comp_rotate_of_two (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) {n : ℕ}
    (P : Fin (n + 2) → E →L[𝕜] F) (Q : Fin (n + 2) → F →L[𝕜] E)
    (hP : ∑' j, ‖P 0 (b j)‖ₑ ^ 2 ≠ ∞)
    (hP' : ∑' j, ‖P (Fin.last (n + 1)) (b j)‖ₑ ^ 2 ≠ ∞) :
    ∑' j, ⟪b j, (List.ofFn fun i ↦ Q ((finRotate (n + 2)).symm i) ∘L P i).prod
      (b j)⟫_𝕜 =
      ∑' j, ⟪c j, (List.ofFn fun i ↦ P i ∘L Q i).prod (c j)⟫_𝕜 := by
  let M := (List.ofFn fun i : Fin (n + 1) ↦ Q i.castSucc ∘L P i.succ).prod
  let V := (List.ofFn fun i : Fin n ↦
    Q i.castSucc.castSucc ∘L P i.castSucc.succ).prod ∘L Q (Fin.last n).castSucc
  have hM : M = V ∘L P (Fin.last (n + 1)) := by
    dsimp only [M, V]
    rw [List.ofFn_succ', List.prod_concat]
    simp only [Fin.succ_last, mul_def, comp_assoc]
  have hMS : ∑' j, ‖M (b j)‖ₑ ^ 2 ≠ ∞ := by
    rw [hM]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hP')
      (tsum_enorm_comp_apply_sq_le V (P (Fin.last (n + 1))) b)
  have hL : (List.ofFn fun i ↦ Q ((finRotate (n + 2)).symm i) ∘L P i).prod =
      Q (Fin.last (n + 1)) ∘L P 0 ∘L M := by
    rw [List.ofFn_succ, List.prod_cons, finRotate_symm_zero]
    simp only [finRotate_symm_succ, mul_def, comp_assoc]
    rfl
  have hR : (List.ofFn fun i ↦ P i ∘L Q i).prod =
      P 0 ∘L M ∘L Q (Fin.last (n + 1)) := by
    have h := list_ofFn_prod_comp_shift P Q
    exact h
  rw [hL, hR]
  exact tsum_inner_comp_comp_apply_comm b c b (Q (Fin.last (n + 1))) (P 0) M hP hMS

/-- **The site-plane trace of a cyclic word is a link-plane trace**: for Hilbert–Schmidt
`Xᵢ : E → F` and bounded `Uᵢ` on `F`,
`tr_E ∏ᵢ (X_{i-1}⋆ Uᵢ Xᵢ) = tr_F ∏ᵢ (Uᵢ Xᵢ Xᵢ⋆)`, indices modulo `n + 1`, in any Hilbert bases. -/
theorem tsum_inner_list_prod_adjoint_comp_rotate (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) {n : ℕ} (U : Fin (n + 1) → F →L[𝕜] F)
    (X : Fin (n + 1) → E →L[𝕜] F) (hX : ∀ i, ∑' j, ‖X i (b j)‖ₑ ^ 2 ≠ ∞) :
    ∑' j, ⟪b j, (List.ofFn fun i ↦ adjoint (X ((finRotate (n + 1)).symm i)) ∘L
        (U i ∘L X i)).prod (b j)⟫_𝕜 =
      ∑' k, ⟪c k, (List.ofFn fun i ↦ U i * (X i ∘L adjoint (X i))).prod (c k)⟫_𝕜 := by
  have hP : ∑' j, ‖(U 0 ∘L X 0) (b j)‖ₑ ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (hX 0))
      (tsum_enorm_comp_apply_sq_le (U 0) (X 0) b)
  have hQ : ∑' j, ‖adjoint (X (Fin.last n)) (c j)‖ₑ ^ 2 ≠ ∞ := by
    rw [← tsum_enorm_apply_sq_eq_adjoint _ b c]
    exact hX _
  simpa only [mul_def, comp_assoc] using tsum_inner_list_prod_comp_rotate b c
    (fun i ↦ U i ∘L X i) (fun i ↦ adjoint (X i)) hP hQ

end ContinuousLinearMap
