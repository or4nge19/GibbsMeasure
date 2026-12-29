/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.LpDiagonal
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Strong convergence of fibrewise multipliers on `ℓ²`

Uniformly bounded fibrewise multipliers `diag D_t` on `ℓ²(I; E)` (`lp.diagonal`) whose fibres
converge strongly, `D_t i v → D i v` for every `i` and `v`, converge strongly:

* `lp.tendsto_diagonal_apply`: `diag D_t a → diag D a` for every `a ∈ ℓ²(I; E)`, by dominated
  convergence of `∑ᵢ ‖(D_t i - D i)(a i)‖²` (Tannery's theorem,
  `tendsto_tsum_of_dominated_convergence`), the bound `(C + C₀)² ‖a i‖²` being summable;
* `lp.tendsto_adjoint_diagonal_apply`: the same for the adjoints `diag D_t† = diag (D_t i)†`
  (`lp.adjoint_diagonal`) when the adjoint fibres converge strongly.

In [QED3], proof of `prop:response-fourth`, this is the step "the shifts have multipliers
`e^{±iηP_ν} P_η` and converge strongly with their adjoints to the identity".

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L16023–16025.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace lp

variable {I E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup G]
  [InnerProductSpace ℂ G]

/-- **Strong convergence of fibrewise multipliers**: if `‖D_t i‖ ≤ C`, `‖D i‖ ≤ C₀` and
`D_t i v → D i v` for every `i` and `v`, then `diag D_t a → diag D a` for every `a ∈ ℓ²`. -/
theorem tendsto_diagonal_apply {α : Type*} {l : Filter α} {D : α → I → E →L[ℂ] G}
    {D₀ : I → E →L[ℂ] G} {C C₀ : ℝ} (hD : ∀ t i, ‖D t i‖ ≤ C) (hD₀ : ∀ i, ‖D₀ i‖ ≤ C₀)
    (h : ∀ i v, Tendsto (fun t ↦ D t i v) l (𝓝 (D₀ i v))) (a : lp (fun _ : I ↦ E) 2) :
    Tendsto (fun t ↦ diagonal (D t) (hD t) a) l (𝓝 (diagonal D₀ hD₀ a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ t, ‖diagonal (D t) (hD t) a - diagonal D₀ hD₀ a‖ ^ 2 =
      ∑' i, ‖D t i (a i) - D₀ i (a i)‖ ^ 2 := fun t ↦ by
    rw [norm_sq_eq_tsum]
    simp only [lp.coeFn_sub, Pi.sub_apply, diagonal_apply]
  have hlim : Tendsto (fun t ↦ ∑' i, ‖D t i (a i) - D₀ i (a i)‖ ^ 2) l
      (𝓝 (∑' _ : I, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun i ↦ (C + C₀) ^ 2 * ‖a i‖ ^ 2)
      ((summable_norm_sq a).mul_left _) (fun i ↦ ?_) (Eventually.of_forall fun t i ↦ ?_)
    · simpa using (((h i (a i)).sub_const (D₀ i (a i))).norm.pow 2)
    · rw [Real.norm_of_nonneg (by positivity)]
      calc ‖D t i (a i) - D₀ i (a i)‖ ^ 2 ≤ ((C + C₀) * ‖a i‖) ^ 2 := by
            gcongr
            calc ‖D t i (a i) - D₀ i (a i)‖ ≤ ‖D t i (a i)‖ + ‖D₀ i (a i)‖ := norm_sub_le _ _
              _ ≤ C * ‖a i‖ + C₀ * ‖a i‖ := add_le_add
                  (((D t i).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (hD t i) (norm_nonneg _)))
                  (((D₀ i).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (hD₀ i) (norm_nonneg _)))
              _ = (C + C₀) * ‖a i‖ := by ring
        _ = (C + C₀) ^ 2 * ‖a i‖ ^ 2 := by ring
  rw [tsum_zero] at hlim
  have hs := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun t ↦ ?_
  rw [Function.comp_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Adjoint-strong convergence of fibrewise multipliers**: if `‖D_t i‖ ≤ C`, `‖D i‖ ≤ C₀` and
`(D_t i)† v → (D i)† v` for every `i` and `v`, then `(diag D_t)† a → (diag D)† a` for every
`a ∈ ℓ²`. -/
theorem tendsto_adjoint_diagonal_apply [CompleteSpace E] [CompleteSpace G] {α : Type*}
    {l : Filter α} {D : α → I → E →L[ℂ] G} {D₀ : I → E →L[ℂ] G} {C C₀ : ℝ}
    (hD : ∀ t i, ‖D t i‖ ≤ C) (hD₀ : ∀ i, ‖D₀ i‖ ≤ C₀)
    (h : ∀ i v, Tendsto (fun t ↦ ContinuousLinearMap.adjoint (D t i) v) l
      (𝓝 (ContinuousLinearMap.adjoint (D₀ i) v))) (a : lp (fun _ : I ↦ G) 2) :
    Tendsto (fun t ↦ ContinuousLinearMap.adjoint (diagonal (D t) (hD t)) a) l
      (𝓝 (ContinuousLinearMap.adjoint (diagonal D₀ hD₀) a)) := by
  simp only [adjoint_diagonal]
  exact tendsto_diagonal_apply
    (fun t i ↦ (LinearIsometryEquiv.norm_map _ _).le.trans (hD t i))
    (fun i ↦ (LinearIsometryEquiv.norm_map _ _).le.trans (hD₀ i)) h a

end lp
