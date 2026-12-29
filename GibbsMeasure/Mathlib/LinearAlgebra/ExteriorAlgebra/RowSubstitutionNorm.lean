/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.RowSubstitution
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCovarianceNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ShiftDifference

/-!
# The coefficient norm of a row substitution

`ExteriorAlgebra.weightedCoeffNorm_map_pairMap_substRows_le`: the substitution of the generators
`ψ_j`, `j ∈ U`, by the rows `∑_k T j k ψ_k` (and of `ψ̄_j` by `∑_k T̄ j k ψ̄_k`), the other
generators fixed, does not increase the weighted coefficient norm from the weights `w` to `w'` if
the rows are small, `∑_k ‖T j k‖ w'_k ≤ w_j` for `j ∈ U`, and `w' ≤ w` off `U`.

This is "the reconstruction substitution costs no norm" of NLM1 Proposition 5.4: the unit
generators `Ψ` of weight `w₃ = C_T h_{k,1}` are replaced by the rows of `T_k` over the old
generators of weights `h/2`, with `C_T (h_{k,1} + h_{k,2}) / 2 ≤ w₃`.

`ExteriorAlgebra.weightedCoeffNorm_map_pairMap_shiftRows_le` and
`weightedCoeffNorm_map_pairMap_shiftRows_sub_le` are the same for the shift
`ψ_j ↦ ψ_j + t ∑_k T j k ψ_k` (`shiftRows`) and for its contour difference over `|t| = R`,
`‖y(1; ψ + T ψ) - y(0; ψ)‖_{w'} ≤ 2 K / R`: the bounds on `G₂`, `G₃` of NLM1 Proposition 5.4
(the shift `ψ^# ↦ ψ^# + t J_k^# Ψ` with `w'_j + r₂ |J_k^#| w₃ ≤ w_j`).
`differentiableOn_repr_map_pairMap_shiftRows`: the coefficients of a holomorphically moving shift
of a holomorphically moving element are holomorphic.

## References

* NLM1 (*The nonlinear renormalization step*), eq:rg-step-local-substitution and the proof of
  Proposition 5.4 `prop:rgnl-finite-bounds`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ExteriorAlgebra

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **A row substitution with small rows does not increase the coefficient norm.** -/
theorem weightedCoeffNorm_map_pairMap_substRows_le (U : Finset κ) (T Tb : Matrix κ κ ℂ)
    {w w' : κ ×ₗ Fin 2 → ℝ} (hw' : 0 ≤ w')
    (hT : ∀ j ∈ U, ∑ k, ‖T j k‖ * w' (toLex (k, 0)) ≤ w (toLex (j, 0)))
    (hTb : ∀ j ∈ U, ∑ k, ‖Tb j k‖ * w' (toLex (k, 1)) ≤ w (toLex (j, 1)))
    (hU : ∀ j ∉ U, ∀ c, w' (toLex (j, c)) ≤ w (toLex (j, c)))
    (F : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w'
        (map (pairMap (substRows U T) (substRows U Tb)) F) ≤
      weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w F := by
  have hrow : ∀ (S : Matrix κ κ ℂ) (c : Fin 2),
      (∀ j ∈ U, ∑ k, ‖S j k‖ * w' (toLex (k, c)) ≤ w (toLex (j, c))) →
      ∀ j, ∑ k, ‖substRows U S k j‖ * w' (toLex (k, c)) ≤ w (toLex (j, c)) := by
    intro S c hS j
    by_cases hj : j ∈ U
    · simpa [substRows, hj] using hS j hj
    · simp only [substRows, Matrix.of_apply, hj, ite_false, Matrix.one_apply]
      have e : ∀ k, ‖(if k = j then (1 : ℂ) else 0)‖ * w' (toLex (k, c)) =
          if k = j then w' (toLex (j, c)) else 0 := fun k ↦ by
        split_ifs with h
        · rw [h, norm_one, one_mul]
        · rw [norm_zero, zero_mul]
      simp only [e, sum_ite_eq', mem_univ, ite_true]
      exact hU j hj c
  exact weightedCoeffNorm_map_pairMap_le _ _ hw' (hrow T 0 hT) (hrow Tb 1 hTb) F


omit [Fintype κ] in
/-- The shift by no rows is the identity. -/
theorem shiftRows_zero (U : Finset κ) : shiftRows U (0 : Matrix κ κ ℂ) = 1 := by
  ext k j
  simp [shiftRows]

/-- **The columns of a shift**: `∑_k ‖(shiftRows U S) k j‖ v_k ≤ v_j + [j ∈ U] ∑_k ‖S j k‖ v_k`. -/
theorem sum_norm_shiftRows_le (U : Finset κ) (S : Matrix κ κ ℂ) {v : κ → ℝ} (hv : 0 ≤ v)
    (j : κ) : ∑ k, ‖shiftRows U S k j‖ * v k ≤
      v j + if j ∈ U then ∑ k, ‖S j k‖ * v k else 0 := by
  have h1 : ∑ k, ‖(1 : Matrix κ κ ℂ) k j‖ * v k = v j := by
    simp only [Matrix.one_apply, apply_ite norm, norm_one, norm_zero, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
  calc ∑ k, ‖shiftRows U S k j‖ * v k
      ≤ ∑ k, (‖(1 : Matrix κ κ ℂ) k j‖ + ‖if j ∈ U then S j k else 0‖) * v k :=
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (norm_add_le _ _) (hv k)
    _ = v j + if j ∈ U then ∑ k, ‖S j k‖ * v k else 0 := by
        simp only [add_mul, sum_add_distrib, h1]
        split_ifs <;> simp

/-- **A shift by small rows does not increase the coefficient norm**: the shift
`ψ_j ↦ ψ_j + t ∑_k T j k ψ_k` of the generators `j ∈ U` (and of `ψ̄_j` by the rows `T̄`) maps the
weights `w` to `w'` if `w'_j + |t| ∑_k ‖T j k‖ w'_k ≤ w_j` on `U` and `w' ≤ w` off `U`. -/
theorem weightedCoeffNorm_map_pairMap_shiftRows_le (U : Finset κ) (T Tb : Matrix κ κ ℂ)
    {w w' : κ ×ₗ Fin 2 → ℝ} (hw' : 0 ≤ w') (t : ℂ)
    (hT : ∀ j ∈ U, w' (toLex (j, 0)) + ‖t‖ * ∑ k, ‖T j k‖ * w' (toLex (k, 0)) ≤ w (toLex (j, 0)))
    (hTb : ∀ j ∈ U,
      w' (toLex (j, 1)) + ‖t‖ * ∑ k, ‖Tb j k‖ * w' (toLex (k, 1)) ≤ w (toLex (j, 1)))
    (hU : ∀ j ∉ U, ∀ c, w' (toLex (j, c)) ≤ w (toLex (j, c)))
    (F : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w'
        (map (pairMap (shiftRows U (t • T)) (shiftRows U (t • Tb))) F) ≤
      weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w F := by
  have hcol : ∀ (S : Matrix κ κ ℂ) (c : Fin 2),
      (∀ j ∈ U, w' (toLex (j, c)) + ‖t‖ * ∑ k, ‖S j k‖ * w' (toLex (k, c)) ≤ w (toLex (j, c))) →
      ∀ j, ∑ k, ‖shiftRows U (t • S) k j‖ * w' (toLex (k, c)) ≤ w (toLex (j, c)) := by
    intro S c hS j
    refine (sum_norm_shiftRows_le U (t • S) (fun k ↦ hw' (toLex (k, c))) j).trans ?_
    split_ifs with hj
    · simpa only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_assoc, ← mul_sum] using hS j hj
    · simpa using hU j hj c
  exact weightedCoeffNorm_map_pairMap_le _ _ hw' (hcol T 0 hT) (hcol Tb 1 hTb) F

/-- **The contour difference of a shift** (NLM1 eq:rgnl-G2, eq:rgnl-G3: `C_r` of
`t ↦ y(t; ψ^# + t J^# Ψ)`): for `y t` with coefficients holomorphic on the disc of radius `R > 1`
and `‖y t‖_w ≤ K` there, and rows with `w'_j + R ∑_k ‖T j k‖ w'_k ≤ w_j` on `U`, `w' ≤ w` off `U`,
`‖y(1; shift) - y(0)‖_{w'} ≤ 2 K / R`. -/
theorem weightedCoeffNorm_map_pairMap_shiftRows_sub_le (U : Finset κ) (T Tb : Matrix κ κ ℂ)
    {w w' : κ ×ₗ Fin 2 → ℝ} (hw' : 0 ≤ w') {R K : ℝ} (hR : 1 < R)
    (hT : ∀ j ∈ U, w' (toLex (j, 0)) + R * ∑ k, ‖T j k‖ * w' (toLex (k, 0)) ≤ w (toLex (j, 0)))
    (hTb : ∀ j ∈ U,
      w' (toLex (j, 1)) + R * ∑ k, ‖Tb j k‖ * w' (toLex (k, 1)) ≤ w (toLex (j, 1)))
    (hU : ∀ j ∉ U, ∀ c, w' (toLex (j, c)) ≤ w (toLex (j, c)))
    {y : ℂ → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hy : ∀ S, DifferentiableOn ℂ
      (fun t ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (y t) S) (Metric.ball 0 R))
    (hK : ∀ t ∈ Metric.ball (0 : ℂ) R,
      weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w (y t) ≤ K) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w'
        (map (pairMap (shiftRows U T) (shiftRows U Tb)) (y 1) - y 0) ≤ 2 * K / R := by
  set F : ℂ → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ) :=
    fun t ↦ map (pairMap (shiftRows U (t • T)) (shiftRows U (t • Tb))) (y t) with hF
  have hK' : ∀ t ∈ Metric.ball (0 : ℂ) R,
      weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w' (F t) ≤ K := by
    intro t ht
    have htR : ‖t‖ ≤ R := (mem_ball_zero_iff.1 ht).le
    refine (weightedCoeffNorm_map_pairMap_shiftRows_le U T Tb hw' t (fun j hj ↦ ?_)
      (fun j hj ↦ ?_) hU (y t)).trans (hK t ht)
    · have hs : 0 ≤ ∑ k, ‖T j k‖ * w' (toLex (k, 0)) :=
        sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (hw' _)
      nlinarith [hT j hj, mul_le_mul_of_nonneg_right htR hs]
    · have hs : 0 ≤ ∑ k, ‖Tb j k‖ * w' (toLex (k, 1)) :=
        sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (hw' _)
      nlinarith [hTb j hj, mul_le_mul_of_nonneg_right htR hs]
  have hent : ∀ (S : Matrix κ κ ℂ) k i,
      DifferentiableOn ℂ (fun t : ℂ ↦ shiftRows U (t • S) k i) (Metric.ball 0 R) := by
    intro S k i
    simp only [shiftRows, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · exact (differentiableOn_const _).add (differentiableOn_id.mul_const _)
    · exact differentiableOn_const _
  have hFd : ∀ S, DifferentiableOn ℂ
      (fun t ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (F t) S) (Metric.ball 0 R) :=
    differentiableOn_repr_map_of_differentiableOn _ _ _
      (fun m j ↦ by
        simpa only [Pi.basisFun_repr] using
          differentiableOn_pairMap_apply (hent T) (hent Tb) m j) hy
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR
  have h := weightedCoeffNorm_sub_le_of_differentiableOn (Pi.basisFun ℂ (κ ×ₗ Fin 2)) hw'
    (F := F) (c := 0) (z := 1) hFd hK' h1
  have e1 : F 1 = map (pairMap (shiftRows U T) (shiftRows U Tb)) (y 1) := by simp [hF]
  have e0 : F 0 = y 0 := by simp [hF, shiftRows_zero, pairMap_one_one]
  rw [e1, e0, dist_zero_right, norm_one, mul_one] at h
  exact h

/-- **The coefficients of a holomorphically moving shift of a holomorphically moving element are
holomorphic** (NLM1 prop:rgnl-finite-locality, the shifts by `J_k^#(s'', B, Z(s'))`): if the
entries of `T s`, `T̄ s` and the coefficients of `y s` are differentiable on `D`, so are the
coefficients of `map (pairMap (shiftRows W (T s)) (shiftRows W (T̄ s))) (y s)`. -/
theorem differentiableOn_repr_map_pairMap_shiftRows {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {D : Set E} (W : Finset κ) {T Tb : E → Matrix κ κ ℂ}
    (hT : ∀ k l, DifferentiableOn ℂ (fun s ↦ T s k l) D)
    (hTb : ∀ k l, DifferentiableOn ℂ (fun s ↦ Tb s k l) D)
    {y : E → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hy : ∀ S, DifferentiableOn ℂ
      (fun s ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (y s) S) D)
    (S : Finset (κ ×ₗ Fin 2)) :
    DifferentiableOn ℂ (fun s ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr
      (map (pairMap (shiftRows W (T s)) (shiftRows W (Tb s))) (y s)) S) D := by
  have hsh : ∀ {T : E → Matrix κ κ ℂ}, (∀ k l, DifferentiableOn ℂ (fun s ↦ T s k l) D) →
      ∀ k l, DifferentiableOn ℂ (fun s ↦ shiftRows W (T s) k l) D := by
    intro T hT k l
    simp only [shiftRows, Matrix.of_apply]
    refine (differentiableOn_const _).fun_add ?_
    by_cases h : l ∈ W
    · simp only [h, ↓reduceIte]
      exact hT l k
    · simp only [h, ↓reduceIte]
      exact differentiableOn_const _
  refine differentiableOn_repr_map_of_differentiableOn (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) _
    (fun m g ↦ ?_) hy S
  simpa only [Pi.basisFun_repr] using differentiableOn_pairMap_apply (hsh hT) (hsh hTb) m g

end ExteriorAlgebra
