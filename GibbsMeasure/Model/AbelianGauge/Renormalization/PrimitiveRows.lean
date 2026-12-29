/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderRowBounds
public import GibbsMeasure.Mathlib.Analysis.Matrix.RowSum
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFormRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ContourRadii
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ShiftDifference

/-!
# The primitive row bounds of the fluctuation localization

NLM1 §5.3 (`subsec:rgnl-finite-bounds`) derives row bounds at the complex total connection
`B = A + 𝒞` (eq:rgnl-M-bound through eq:rgnl-W-bound) from the primitive estimates of the photon
and fermion families. This file proves the arithmetic of that derivation for matrix families that
satisfy the primitive estimates, which are hypotheses here:

* `sum_norm_sharp_sub_le_contourRadius₁` (`|J_k^#| ≤ 16 C_w e^{3/4 - 9ε/2}`): a holomorphic
  family on the disc `|t| < r₁ = ½ e^{-3/4 + 9ε/2}` (`contourRadius₁`) with rows at most `4 C_w`
  changes between `t = 0` and `t = 1` by rows at most `16 C_w e^{3/4 - 9ε/2}`
  (`Matrix.sum_norm_sub_apply_one_zero_le`);
* `sum_norm_mul_le_of_rows` (eq:rgnl-W-bound): rows `4 C_w` of `H`, `H̄` and `C_w c_γ` of `Γ`,
  `C_w c_γ ≥ 1` and `w_W ≤ 7` give `w_W |H Γ|_{1,∞}, w_W |H̄|_{1,∞} ≤ C_W = 28 C_w² c_γ`;
* `weightedCoeffNorm_gaussianForm_le_exp` (eq:rgnl-M-bound): `4 M³ |X|_M` rows,
  `|X|_M ≤ c_X e^{d_M(X)}` and rows `c_γ C_w e^{-κ_w d_M(X)}` give
  `‖⟨Ψ̄, M_k(X, B) Ψ⟩‖_{w₃} ≤ 4 c_X c_γ C_w M³ w₃² e^{-(κ_w - 1) d_M(X)}`
  (`ExteriorAlgebra.weightedCoeffNorm_gaussianForm_le_of_rows`);
* `weightedCoeffNorm_gaussianForm_sub_le_exp`,
  `weightedCoeffNorm_gaussianForm_sub_le_contourRadius₁` (the bound on `G₁`): the contour
  difference over `|t| = r₁` of `⟨Ψ̄, M_k(X, B + t Z) Ψ⟩` is at most
  `4 c_X c_γ C_w M³ w₃² e^{-(κ_w - 1) d_M(X)} (r₁ - 1)⁻¹ ≤ e^{1/4 - 5ε} e^{-κ d_M(X)}`;
* `weightedCoeffNorm_map_shift_pairMap_le_of_rows`: adding `W_k^#` with columns at most `C_W`
  maps the `w` norm to the `(w_t; w_W)` norm when `w_t + R C_W ≤ w` (`|t| ≤ R`), and the difference
  `y(ψ + W^#) - y(ψ)` gains `2/R` (the bounds on `G_{≤3}^W`, `G₄ + G₅`), and
  `weightedCoeffNorm_secondFamily_le` adds them: `‖G_{≤3}^W + G₄ + G₅‖ ≤ ‖E_{≤3}‖ + 2 ‖I‖ / R`;
* `contourRadius₂_mul_le_half`, `contourRadius₄_mul_le`: NLM1's two uses, the substitution
  condition `r₂ |J_k^#| w₃ ≤ ½ h_{k,2}` at `w₃ = C_T h_{k,1}` under `32 C_w C_T e^{3ε/2} ≤ 1`,
  and `r₄ C_W ≤ ¾ h_{k,2}`, `C_W ≤ ¼ h_{k,2}` under `112 C_w² c_γ e^{2ε} ≤ 3`.

The bound `|H_k^#|_{1,∞} ≤ 4 C_w` from the ordinary and short Hölder rows is the generic
`Matrix.sum_norm_holderQuotient_mul_rows_le_four_mul`. The primitive estimates themselves (FBM1
Propositions 4.1 and 4.3 at complex connections, assumed by NLM1 Theorem 1.1 (i)) are
hypotheses of these lemmas; an instantiation at the field maps of the step must discharge them
from the blocked operators, not pass them through.

## References

* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*,
  §5.3, eq:rgnl-M-bound through eq:rgnl-W-bound, and the proof of Proposition 5.4.
-/

@[expose] public section

noncomputable section

open Finset Matrix Metric ExteriorAlgebra

namespace AbelianGauge

/-! ### The difference `J_k^#` -/

section Difference

variable {m n : Type*} [Fintype n]

/-- **NLM1 (`|J_k^#| ≤ 16 C_w e^{3/4 - 9ε/2}`)**: on the disc of radius
`r₁ = ½ e^{-3/4 + 9ε/2}` (`contourRadius₁`), `1 < r₁`, a holomorphic family with rows at most
`4 C_w` changes between `t = 0` and `t = 1` by rows at most `16 C_w e^{3/4 - 9ε/2}`. -/
theorem sum_norm_sharp_sub_le_contourRadius₁ {O : ℂ → Matrix m n ℂ} {e ε Cw : ℝ} (he : 0 < e)
    (hr : 1 < contourRadius₁ e ε)
    (hd : ∀ i j, DifferentiableOn ℂ (fun t ↦ O t i j) (ball 0 (contourRadius₁ e ε)))
    (hS : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ i, ∑ j, ‖O t i j‖ ≤ 4 * Cw) (i : m) :
    ∑ j, ‖(O 1 - O 0) i j‖ ≤ 16 * Cw * e ^ (3 / 4 - 9 * ε / 2) := by
  refine (Matrix.sum_norm_sub_apply_one_zero_le hr hd hS i).trans_eq ?_
  have hinv : (e ^ (-3 / 4 + 9 * ε / 2))⁻¹ = e ^ (3 / 4 - 9 * ε / 2) := by
    rw [← Real.rpow_neg he.le]
    ring_nf
  rw [contourRadius₁, ← hinv]
  field_simp
  ring

/-- **The substitution condition of the second contour** (NLM1, proof of Proposition 5.4):
with `|J_k^#| ≤ 16 C_w e^{3/4 - 9ε/2}`, the weight `w₃ = C_T h_{k,1}`, `h_{k,1} = e^{-1/4}`,
and `32 C_w C_T e^{3ε/2} ≤ 1`, the radius `r₂ = e^{-3/4 + 7ε}` gives
`r₂ |J_k^#| w₃ ≤ ½ h_{k,2}`, `h_{k,2} = e^{-1/4 + ε}`. -/
theorem contourRadius₂_mul_le_half {e ε Cw CT J : ℝ} (he : 0 < e) (hCT : 0 ≤ CT)
    (hJ : J ≤ 16 * Cw * e ^ (3 / 4 - 9 * ε / 2))
    (hsmall : 32 * Cw * CT * e ^ (3 * ε / 2) ≤ 1) :
    contourRadius₂ e ε * J * (CT * e ^ (-1 / 4 : ℝ)) ≤ 1 / 2 * e ^ (-1 / 4 + ε) := by
  have hr₂ : 0 ≤ contourRadius₂ e ε := (Real.rpow_pos_of_pos he _).le
  have hw : 0 ≤ CT * e ^ (-1 / 4 : ℝ) := mul_nonneg hCT (Real.rpow_pos_of_pos he _).le
  have hexp : contourRadius₂ e ε * e ^ (3 / 4 - 9 * ε / 2) * e ^ (-1 / 4 : ℝ) =
      e ^ (3 * ε / 2) * e ^ (-1 / 4 + ε) := by
    rw [contourRadius₂, ← Real.rpow_add he, ← Real.rpow_add he, ← Real.rpow_add he]
    ring_nf
  calc contourRadius₂ e ε * J * (CT * e ^ (-1 / 4 : ℝ))
      ≤ contourRadius₂ e ε * (16 * Cw * e ^ (3 / 4 - 9 * ε / 2)) * (CT * e ^ (-1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hr₂) hw
    _ = 1 / 2 * (32 * Cw * CT * e ^ (3 * ε / 2)) * e ^ (-1 / 4 + ε) := by
        rw [show contourRadius₂ e ε * (16 * Cw * e ^ (3 / 4 - 9 * ε / 2)) *
          (CT * e ^ (-1 / 4 : ℝ)) = 16 * Cw * CT *
            (contourRadius₂ e ε * e ^ (3 / 4 - 9 * ε / 2) * e ^ (-1 / 4 : ℝ)) by ring, hexp]
        ring
    _ ≤ 1 / 2 * 1 * e ^ (-1 / 4 + ε) := by gcongr
    _ = 1 / 2 * e ^ (-1 / 4 + ε) := by ring

end Difference

/-! ### The field `W_k^#` -/

section Field

variable {m K K' n : Type*} [Fintype K] [Fintype K'] [Fintype n]

/-- **The rows of `H_k^# Γ̃_k`** (NLM1 eq:rgnl-W-bound): if the rows of `H` are at most `4 C_w`,
the rows of `Γ` at most `C_w c_γ` and those of `H̄` at most `4 C_w`, with `C_w c_γ ≥ 1` and
`w_W ≤ 7`, then `w_W (H Γ)` and `w_W H̄` have rows at most `C_W = 28 C_w² c_γ`.
(`Γ̃ (W, W̄) = (Γ W, W̄)` acts on the unbarred rows by `Γ` and on the barred rows by `1`.) -/
theorem sum_norm_mul_le_of_rows (H : Matrix m K ℂ) (Γ : Matrix K K' ℂ) (Hb : Matrix m n ℂ)
    {Cw cγ wW : ℝ} (hwW7 : wW ≤ 7) (hone : 1 ≤ Cw * cγ)
    (hH : ∀ a, ∑ j, ‖H a j‖ ≤ 4 * Cw) (hΓ : ∀ k, ∑ j, ‖Γ k j‖ ≤ Cw * cγ)
    (hHb : ∀ a, ∑ j, ‖Hb a j‖ ≤ 4 * Cw) (a : m) :
    wW * ∑ j, ‖(H * Γ) a j‖ ≤ 28 * Cw ^ 2 * cγ ∧ wW * ∑ j, ‖Hb a j‖ ≤ 28 * Cw ^ 2 * cγ := by
  have hCw : 0 ≤ Cw := by
    have := (sum_nonneg fun j _ ↦ norm_nonneg (Hb a j)).trans (hHb a)
    linarith
  have hHΓ : ∑ j, ‖(H * Γ) a j‖ ≤ 4 * Cw * (Cw * cγ) :=
    (sum_norm_mul_apply_le_of_row_sum_le H Γ hΓ a).trans
      (mul_le_mul_of_nonneg_right (hH a) (zero_le_one.trans hone))
  have h4 : 0 ≤ 4 * Cw * (Cw * cγ) := mul_nonneg (by linarith) (zero_le_one.trans hone)
  constructor
  · calc wW * ∑ j, ‖(H * Γ) a j‖ ≤ 7 * (4 * Cw * (Cw * cγ)) :=
          mul_le_mul hwW7 hHΓ (sum_nonneg fun j _ ↦ norm_nonneg _) (by norm_num)
      _ = 28 * Cw ^ 2 * cγ := by ring
  · calc wW * ∑ j, ‖Hb a j‖ ≤ 7 * (4 * Cw * (Cw * cγ)) :=
          mul_le_mul hwW7 ((hHb a).trans (le_mul_of_one_le_right (by linarith) hone))
            (sum_nonneg fun j _ ↦ norm_nonneg _) (by norm_num)
      _ = 28 * Cw ^ 2 * cγ := by ring

/-- **The second-localization radius** (NLM1, proof of Proposition 5.4): `112 C_w² c_γ e^{2ε} ≤ 3`
gives `r₄ C_W ≤ ¾ h_{k,2}` for `C_W = 28 C_w² c_γ`, `r₄ = e^{-1/4 + 3ε}`, `h_{k,2} = e^{-1/4 + ε}`,
and, with `r₄ ≥ 3`, `C_W ≤ ¼ h_{k,2}`. -/
theorem contourRadius₄_mul_le {e ε Cw cγ : ℝ} (he : 0 < e) (hCW : 0 ≤ 28 * Cw ^ 2 * cγ)
    (hsmall : 112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3) (hr₄ : 3 ≤ contourRadius₄ e ε) :
    contourRadius₄ e ε * (28 * Cw ^ 2 * cγ) ≤ 3 / 4 * e ^ (-1 / 4 + ε) ∧
      28 * Cw ^ 2 * cγ ≤ 1 / 4 * e ^ (-1 / 4 + ε) := by
  have hexp : contourRadius₄ e ε = e ^ (2 * ε) * e ^ (-1 / 4 + ε) := by
    rw [contourRadius₄, ← Real.rpow_add he]
    ring_nf
  have hpos : 0 < e ^ (-1 / 4 + ε) := Real.rpow_pos_of_pos he _
  have h1 : contourRadius₄ e ε * (28 * Cw ^ 2 * cγ) ≤ 3 / 4 * e ^ (-1 / 4 + ε) := by
    rw [hexp]
    have : 28 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 / 4 := by linarith
    calc e ^ (2 * ε) * e ^ (-1 / 4 + ε) * (28 * Cw ^ 2 * cγ)
        = 28 * Cw ^ 2 * cγ * e ^ (2 * ε) * e ^ (-1 / 4 + ε) := by ring
      _ ≤ 3 / 4 * e ^ (-1 / 4 + ε) := mul_le_mul_of_nonneg_right this hpos.le
  refine ⟨h1, ?_⟩
  have h3 : 3 * (28 * Cw ^ 2 * cγ) ≤ contourRadius₄ e ε * (28 * Cw ^ 2 * cγ) :=
    mul_le_mul_of_nonneg_right hr₄ hCW
  linarith

end Field

/-! ### The substitution of `W_k^#` in the second localization -/

section Shift

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [LinearOrder V]

/-- **Adding `W_k^#` maps one norm to a smaller one** (NLM1, proof of Proposition 5.4: "addition
of `W_k^#` maps the `h/4` norm to the `h/2` norm at `t = 1` and to the `h` norm on the contour
`|t| = r₄`"): with the fluctuation weight `w_W`, the target weights `w_t` of the old generators
and columns `w_W ∑_k |W_{k i}|, w_W ∑_k |W̄_{k i}| ≤ C_W`, if `w_t + R C_W ≤ w` then for `|t| ≤ R`,
`‖y(ψ + t W^# ψ)‖_{(w_t; w_W)} ≤ ‖y‖_w`, and for `R > 1`,
`‖y(ψ + W^# ψ) - y(ψ)‖_{(w_t; w_W)} ≤ 2 ‖y‖_w / R` (the bounds on `G_{≤3}^W` and `G₄ + G₅`). -/
theorem weightedCoeffNorm_map_shift_pairMap_le_of_rows (W Wb : Matrix V κ ℂ) {wW CW R : ℝ}
    (hwW : 0 ≤ wW) {wt w : κ ×ₗ Fin 2 → ℝ} (hwt : 0 ≤ wt)
    (hW : ∀ i, wW * ∑ k, ‖W k i‖ ≤ CW) (hWb : ∀ i, wW * ∑ k, ‖Wb k i‖ ≤ CW)
    (hcol : ∀ q, wt q + R * CW ≤ w q) (hR0 : 0 ≤ R) (y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    (∀ t : ℂ, ‖t‖ ≤ R →
      weightedCoeffNorm (((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) wt (ofLex q))
        (ExteriorAlgebra.map (LinearMap.inr ℂ _ _ + t • (LinearMap.inl ℂ _ _ ∘ₗ
          ExteriorAlgebra.pairMap W Wb)) y) ≤
        weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w y) ∧
    (1 < R → weightedCoeffNorm (((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) wt (ofLex q))
      (ExteriorAlgebra.map (LinearMap.inr ℂ _ _ + LinearMap.inl ℂ _ _ ∘ₗ
          ExteriorAlgebra.pairMap W Wb) y -
        ExteriorAlgebra.map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) y) ≤
      2 * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w y / R) := by
  have hw' : (0 : (V ×ₗ Fin 2) ⊕ₗ (κ ×ₗ Fin 2) → ℝ) ≤
      fun q ↦ Sum.elim (fun _ ↦ wW) wt (ofLex q) := fun q ↦ by
    rcases h : ofLex q with a | a
    · simpa [h] using hwW
    · simpa [h] using hwt a
  have hcol' : ∀ R' : ℝ, 0 ≤ R' → R' ≤ R → ∀ q : κ ×ₗ Fin 2,
      Sum.elim (fun _ : V ×ₗ Fin 2 ↦ wW) wt
          (ofLex (toLex (Sum.inr q : (V ×ₗ Fin 2) ⊕ (κ ×ₗ Fin 2)))) +
        R' * ∑ k, ‖(if (ofLex q).2 = 0 then W else Wb) k (ofLex q).1‖ *
          Sum.elim (fun _ : V ×ₗ Fin 2 ↦ wW) wt (ofLex (toLex
            (Sum.inl (toLex (k, (ofLex q).2)) : (V ×ₗ Fin 2) ⊕ (κ ×ₗ Fin 2)))) ≤ w q := by
    intro R' hR' hR'R q
    simp only [ofLex_toLex, Sum.elim_inr, Sum.elim_inl]
    have hc : ∑ k, ‖(if (ofLex q).2 = 0 then W else Wb) k (ofLex q).1‖ * wW ≤ CW := by
      rw [← sum_mul, mul_comm]
      split_ifs
      · exact hW _
      · exact hWb _
    have hCW : 0 ≤ CW := (mul_nonneg hwW (sum_nonneg fun k _ ↦ norm_nonneg (W k (ofLex q).1))).trans
      (hW _)
    nlinarith [hcol q, mul_le_mul_of_nonneg_left hc hR', mul_le_mul_of_nonneg_right hR'R hCW]
  refine ⟨fun t ht ↦ ?_, fun hR ↦ ?_⟩
  · refine weightedCoeffNorm_map_inr_add_smul_inl_le _ _ hw' _ t (fun q ↦ ?_) y
    refine le_trans ?_ (hcol' ‖t‖ (norm_nonneg _) ht q)
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (weightedCoeffNorm_ι_inl_pairMap_le hw' W Wb q) (norm_nonneg t)) _
  · exact (weightedCoeffNorm_map_shift_pairMap_le hw' W Wb hR (hcol' R hR0 le_rfl) y).2

/-- **The second-localization family is bounded by its inputs** (NLM1, proof of Proposition 5.4:
"the three input bounds"): with the fluctuation generators first, the second family
`G_{≤3}^W + G₄ + G₅ = y₃(ψ + W^#) + (y_I(ψ + W^#) - y_I(ψ))` of an old-generator expression `y₃`
(`E_{≤3}`) and of the local terms `y_I` (`I(X)`) has
`‖G_{≤3}^W + G₄ + G₅‖_{(w_t; w_W)} ≤ ‖y₃‖_{w₁} + 2 ‖y_I‖_{w₂} / R` when the columns of `W^#` are
at most `C_W`, `w_t + C_W ≤ w₁` (at `t = 1`) and `w_t + R C_W ≤ w₂`, `R > 1` (on the contour). -/
theorem weightedCoeffNorm_secondFamily_le (W Wb : Matrix V κ ℂ) {wW CW R : ℝ}
    (hwW : 0 ≤ wW) {wt w₁ w₂ : κ ×ₗ Fin 2 → ℝ} (hwt : 0 ≤ wt)
    (hW : ∀ i, wW * ∑ k, ‖W k i‖ ≤ CW) (hWb : ∀ i, wW * ∑ k, ‖Wb k i‖ ≤ CW)
    (h₁ : ∀ q, wt q + 1 * CW ≤ w₁ q) (h₂ : ∀ q, wt q + R * CW ≤ w₂ q) (hR : 1 < R)
    (y₃ yI : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    weightedCoeffNorm (((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) wt (ofLex q))
      (ExteriorAlgebra.map (LinearMap.inr ℂ _ _ + LinearMap.inl ℂ _ _ ∘ₗ
          ExteriorAlgebra.pairMap W Wb) y₃ +
        (ExteriorAlgebra.map (LinearMap.inr ℂ _ _ + LinearMap.inl ℂ _ _ ∘ₗ
          ExteriorAlgebra.pairMap W Wb) yI -
          ExteriorAlgebra.map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) yI)) ≤
      weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w₁ y₃ +
        2 * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w₂ yI / R := by
  have hw' : (0 : (V ×ₗ Fin 2) ⊕ₗ (κ ×ₗ Fin 2) → ℝ) ≤
      fun q ↦ Sum.elim (fun _ ↦ wW) wt (ofLex q) := fun q ↦ by
    rcases h : ofLex q with a | a
    · simpa [h] using hwW
    · simpa [h] using hwt a
  have hb₁ := (weightedCoeffNorm_map_shift_pairMap_le_of_rows W Wb hwW hwt hW hWb h₁ zero_le_one
    y₃).1 1 (by simp)
  have hb₂ := (weightedCoeffNorm_map_shift_pairMap_le_of_rows W Wb hwW hwt hW hWb h₂
    (by linarith) yI).2 hR
  rw [one_smul] at hb₁
  exact (weightedCoeffNorm_add_le hw' _ _).trans (add_le_add hb₁ hb₂)

end Shift

/-! ### The quadratic primitive `M_k(X, B)` -/

section Quadratic

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **NLM1 (eq:rgnl-M-bound)**: with at most `4 M³ |X|_M` rows, `|X|_M ≤ c_X e^{d_M(X)}` and rows
at most `c_γ C_w e^{-κ_w d_M(X)}`, the bilinear form of the quadratic primitive has weighted norm
at most `4 c_X c_γ C_w M³ w₃² e^{-(κ_w - 1) d_M(X)}`. -/
theorem weightedCoeffNorm_gaussianForm_le_exp (M : Matrix κ κ ℂ) {wt : κ ×ₗ Fin 2 → ℝ}
    (hwt : 0 ≤ wt) {w₃ cX cγ Cw Mc κw dM sizeX : ℝ} (hw : ∀ q, wt q ≤ w₃) (R : Finset κ)
    (hR : ∀ i ∉ R, ∀ j, M i j = 0)
    (hrow : ∀ i ∈ R, ∑ j, ‖M i j‖ ≤ cγ * Cw * Real.exp (-(κw * dM)))
    (hcard : (#R : ℝ) ≤ 4 * Mc ^ 3 * sizeX) (hsize : sizeX ≤ cX * Real.exp dM) (hMc : 0 ≤ Mc)
    (hρ : 0 ≤ cγ * Cw) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) wt (gaussianForm M) ≤
      4 * cX * cγ * Cw * Mc ^ 3 * w₃ ^ 2 * Real.exp (-((κw - 1) * dM)) := by
  refine (ExteriorAlgebra.weightedCoeffNorm_gaussianForm_le_of_rows M hwt hw R hR hrow).trans ?_
  have hexp : Real.exp dM * Real.exp (-(κw * dM)) = Real.exp (-((κw - 1) * dM)) := by
    rw [← Real.exp_add]
    ring_nf
  have hρ' : 0 ≤ cγ * Cw * Real.exp (-(κw * dM)) := mul_nonneg hρ (Real.exp_pos _).le
  calc w₃ ^ 2 * (#R * (cγ * Cw * Real.exp (-(κw * dM))))
      ≤ w₃ ^ 2 * (4 * Mc ^ 3 * (cX * Real.exp dM) * (cγ * Cw * Real.exp (-(κw * dM)))) := by
        gcongr
        exact hcard.trans (mul_le_mul_of_nonneg_left hsize (by positivity))
    _ = 4 * cX * cγ * Cw * Mc ^ 3 * w₃ ^ 2 * (Real.exp dM * Real.exp (-(κw * dM))) := by ring
    _ = _ := by rw [hexp]



/-- **The contour difference of the Dirac primitive form** (NLM1 Proposition 5.4, from
eq:rgnl-M-bound and `‖C_r f‖ ≤ (r - 1)⁻¹ sup ‖f‖`): for a family `M t` (`M_k(X, B + t Z)`) with
entries holomorphic on the disc of radius `r > 1`, rows supported on `R` and row sums at most
`c_γ C_w e^{-κ_w d_M(X)}` there,
`‖⟨Ψ̄, M(1) Ψ⟩ - ⟨Ψ̄, M(0) Ψ⟩‖_{w₃} ≤ 4 c_X c_γ C_w M³ w₃² e^{-(κ_w - 1) d_M(X)} (r - 1)⁻¹`. -/
theorem weightedCoeffNorm_gaussianForm_sub_le_exp (M : ℂ → Matrix κ κ ℂ)
    {wt : κ ×ₗ Fin 2 → ℝ} (hwt : 0 ≤ wt) {w₃ cX cγ Cw Mc κw dM sizeX r : ℝ}
    (hw : ∀ q, wt q ≤ w₃) (hr : 1 < r) (hd : ∀ i j, DifferentiableOn ℂ (fun t ↦ M t i j) (ball 0 r))
    (R : Finset κ) (hR : ∀ t ∈ ball (0 : ℂ) r, ∀ i ∉ R, ∀ j, M t i j = 0)
    (hrow : ∀ t ∈ ball (0 : ℂ) r, ∀ i ∈ R,
      ∑ j, ‖M t i j‖ ≤ cγ * Cw * Real.exp (-(κw * dM)))
    (hcard : (#R : ℝ) ≤ 4 * Mc ^ 3 * sizeX) (hsize : sizeX ≤ cX * Real.exp dM) (hMc : 0 ≤ Mc)
    (hρ : 0 ≤ cγ * Cw) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) wt (gaussianForm (M 1) - gaussianForm (M 0)) ≤
      4 * cX * cγ * Cw * Mc ^ 3 * w₃ ^ 2 * Real.exp (-((κw - 1) * dM)) * (r - 1)⁻¹ := by
  have h := weightedCoeffNorm_sub_le_mul_inv_sub_one (Pi.basisFun ℂ (κ ×ₗ Fin 2)) hwt
    (F := fun t ↦ gaussianForm (M t)) hr (differentiableOn_repr_gaussianForm hd)
    fun t ht ↦ weightedCoeffNorm_gaussianForm_le_exp (M t) hwt hw R (hR t ht) (hrow t ht) hcard
      hsize hMc hρ
  exact h

/-- **The bound on `G₁`** (NLM1 Proposition 5.4,
`‖G₁(s, X)‖ ≤ 16 c_X c_γ C_w C_T² M³ e^{1/4 - 9ε/2} e^{-(κ_w - 1) d_M(X)}`, which is at most
`e^{1/4 - 5ε} e^{-κ d_M(X)}`):
the contour difference over `|t| = r₁` of the Dirac primitive form, with `Ψ` of weight
`w₃ = C_T h_{k,1}`, `h_{k,1} = e^{-1/4}`, and `κ_w = κ + κ₀ + 3`, under
`16 c_X c_γ C_w C_T² M³ e^{ε/2} ≤ 1` and the small-charge condition. -/
theorem weightedCoeffNorm_gaussianForm_sub_le_contourRadius₁ (Mt : ℂ → Matrix κ κ ℂ)
    {wt : κ ×ₗ Fin 2 → ℝ} (hwt : 0 ≤ wt) {e ε M CT cX cγ Cw κ' κ₀ dM sizeX : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : 1 ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hw : ∀ q, wt q ≤ CT * e ^ (-1 / 4 : ℝ))
    (hd : ∀ i j, DifferentiableOn ℂ (fun t ↦ Mt t i j) (ball 0 (contourRadius₁ e ε)))
    (R : Finset κ) (hR : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ i ∉ R, ∀ j, Mt t i j = 0)
    (hrow : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ i ∈ R,
      ∑ j, ‖Mt t i j‖ ≤ cγ * Cw * Real.exp (-((κ' + κ₀ + 3) * dM)))
    (hcard : (#R : ℝ) ≤ 4 * M ^ 3 * sizeX) (hsize : sizeX ≤ cX * Real.exp dM)
    (hcX : 0 ≤ cX) (hρ : 0 ≤ cγ * Cw) (hκ₀ : 0 ≤ κ₀) (hdM : 0 ≤ dM)
    (hG₁ : 16 * (cX * cγ * Cw) * CT ^ 2 * M ^ 3 * e ^ (ε / 2) ≤ 1) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) wt
        (gaussianForm (Mt 1) - gaussianForm (Mt 0)) ≤
      e ^ (1 / 4 - 5 * ε) * Real.exp (-(κ' * dM)) := by
  obtain ⟨h88, -, h41, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  have hr : 1 < contourRadius₁ e ε := by linarith
  have h := weightedCoeffNorm_gaussianForm_sub_le_exp Mt hwt hw hr hd R hR hrow hcard hsize
    (by linarith) hρ
  have hc := firstDirac_const_le he he1 hε hε' hM hsmall (c := cX * cγ * Cw) (CT := CT)
    (mul_nonneg hcX hρ |>.trans_eq (by ring)) hG₁
  have hexp : Real.exp (-((κ' + κ₀ + 3 - 1) * dM)) ≤ Real.exp (-(κ' * dM)) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ 4 * cX * cγ * Cw * M ^ 3 * (CT * e ^ (-1 / 4 : ℝ)) ^ 2 *
        Real.exp (-((κ' + κ₀ + 3 - 1) * dM)) * (contourRadius₁ e ε - 1)⁻¹ := h
    _ = (4 * (cX * cγ * Cw) * M ^ 3 * (CT * e ^ (-1 / 4 : ℝ)) ^ 2 *
        (contourRadius₁ e ε - 1)⁻¹) * Real.exp (-((κ' + κ₀ + 3 - 1) * dM)) := by ring
    _ ≤ e ^ (1 / 4 - 5 * ε) * Real.exp (-(κ' * dM)) :=
        mul_le_mul hc hexp (Real.exp_pos _).le (Real.rpow_pos_of_pos he _).le

end Quadratic

end AbelianGauge
