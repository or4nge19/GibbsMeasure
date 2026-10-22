/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchattenClass

/-!
# Hölder's inequality for products of operators and their traces

For bounded operators `A₀, …, A_k` on a Hilbert space and exponents `pⱼ > 0`:

* `‖A₀ ⋯ A_k‖_r ≤ ∏ⱼ ‖Aⱼ‖_{pⱼ}` for `r⁻¹ = ∑ⱼ pⱼ⁻¹`
  (`ContinuousLinearMap.eSchattenNorm_prod_ofFn_le`), by induction from the two-factor
  inequality `ContinuousLinearMap.eSchattenNorm_comp_le`;
* `|tr (A₀ ⋯ A_k)| ≤ ∏ⱼ ‖Aⱼ‖_{pⱼ}` for `∑ⱼ pⱼ⁻¹ = 1`, in every Hilbert basis
  (`ContinuousLinearMap.enorm_tsum_inner_prod_ofFn_le`): the trace Hölder inequality with
  arbitrary exponents. With all `pⱼ = k + 1`, the equal-exponent inequality of
  `Specification/ReflectionPositivity/TraceHolder.lean` in root form.
-/

@[expose] public section

open ENNReal
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- **Hölder's inequality for products**: `‖A₀ ⋯ A_k‖_r ≤ ∏ⱼ ‖Aⱼ‖_{pⱼ}` for
`r⁻¹ = ∑ⱼ pⱼ⁻¹`. -/
theorem eSchattenNorm_prod_ofFn_le {k : ℕ} (A : Fin (k + 1) → E →L[𝕜] E) {p : Fin (k + 1) → ℝ}
    (hp : ∀ j, 0 < p j) {r : ℝ} (hr : r⁻¹ = ∑ j, (p j)⁻¹) :
    (List.ofFn A).prod.eSchattenNorm r ≤ ∏ j, (A j).eSchattenNorm (p j) := by
  induction k generalizing r with
  | zero =>
    rw [Fin.sum_univ_one, inv_inj] at hr
    simp [hr]
  | succ k ih =>
    set r' := (∑ j : Fin (k + 1), (p j.succ)⁻¹)⁻¹
    have hr' : 0 < r' :=
      inv_pos.2 (Finset.sum_pos (fun j _ ↦ inv_pos.2 (hp _)) Finset.univ_nonempty)
    have htriple : (p 0).HolderTriple r' r :=
      ⟨by rw [hr, Fin.sum_univ_succ, inv_inv], hp 0, hr'⟩
    rw [List.ofFn_succ, List.prod_cons, mul_def, Fin.prod_univ_succ]
    exact (eSchattenNorm_comp_le htriple _ _).trans (mul_le_mul_right
      (ih (fun j ↦ A j.succ) (fun j ↦ hp j.succ) (inv_inv _)) _)

/-- **Hölder's inequality for the trace of a product**: `|tr (A₀ ⋯ A_k)| ≤ ∏ⱼ ‖Aⱼ‖_{pⱼ}` for
`∑ⱼ pⱼ⁻¹ = 1`, in every Hilbert basis. -/
theorem enorm_tsum_inner_prod_ofFn_le {ι : Type*} (b : HilbertBasis ι 𝕜 E) {k : ℕ}
    (A : Fin (k + 1) → E →L[𝕜] E) {p : Fin (k + 1) → ℝ} (hp : ∀ j, 0 < p j)
    (h : ∑ j, (p j)⁻¹ = 1) :
    ‖∑' i, ⟪b i, (List.ofFn A).prod (b i)⟫_𝕜‖ₑ ≤ ∏ j, (A j).eSchattenNorm (p j) :=
  enorm_tsum_le_tsum_enorm.trans ((tsum_enorm_inner_apply_le_eSchattenNorm_one b _).trans
    (eSchattenNorm_prod_ofFn_le A hp (by rw [h, inv_one])))

end ContinuousLinearMap
