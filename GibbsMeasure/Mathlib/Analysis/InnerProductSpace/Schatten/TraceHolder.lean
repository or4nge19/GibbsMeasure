/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Diagonal
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Products
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.TraceClass

/-!
# Trace Hölder with bounded factors and diagonal operators at every integer exponent

* `ContinuousLinearMap.eSchattenNorm_comp_comp_adjoint_eq`: `‖J T J*‖_p = ‖T‖_p` for an isometric
  embedding `J` (`J* J = 1`);
* `ContinuousLinearMap.enorm_trace_mul_le_eSchattenNorm_one_mul_norm`,
  `enorm_trace_mul_mul_le_eSchattenNorm_two_sq`,
  `enorm_trace_mul_mul_mul_le_eSchattenNorm_three_pow`:
  for bounded `A, B, C`, `|tr (R A)| ≤ ‖R‖₁ ‖A‖`, `|tr (R A R B)| ≤ ‖R‖₂² ‖A‖ ‖B‖` and
  `|tr (R A R B R C)| ≤ ‖R‖₃³ ‖A‖ ‖B‖ ‖C‖` (Schatten Hölder);
* `lp.eSchattenNorm_diagonal_pow_le`: `‖diag D‖_N^N ≤ dim F · ∑ᵢ ‖D i‖^N` for EVERY `N ≥ 1`,
  odd exponents included. `diag D = L K L` with `L = diag(√‖D i‖)` and `‖K‖ ≤ 1`, so Hölder gives
  `‖diag D‖_N ≤ ‖L‖_{2N}²`, and the even exponent `2N` is `lp.eSchattenNorm_diagonal_rpow_le`.
-/

@[expose] public section

open Module ENNReal

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Schatten norms are invariant under an isometric embedding**: `‖J T J*‖_p = ‖T‖_p` when
`J* J = 1`. -/
theorem eSchattenNorm_comp_comp_adjoint_eq {J : E →L[ℂ] F} (hJ : adjoint J ∘L J = .id ℂ E)
    {p : ℝ} (hp : 0 < p) (T : E →L[ℂ] E) :
    (J ∘L T ∘L adjoint J).eSchattenNorm p = T.eSchattenNorm p := by
  have hJ1 : ‖J‖ ≤ 1 := by
    have h := (norm_map_iff_adjoint_comp_self J).2 hJ
    exact opNorm_le_bound _ zero_le_one fun x ↦ by rw [h, one_mul]
  have hJ1' : ‖adjoint J‖ ≤ 1 := (adjoint.norm_map J).trans_le hJ1
  have hJ0 : ENNReal.ofReal ‖J‖ ≤ 1 := ENNReal.ofReal_le_one.2 hJ1
  have hJ0' : ENNReal.ofReal ‖adjoint J‖ ≤ 1 := ENNReal.ofReal_le_one.2 hJ1'
  refine le_antisymm ?_ ?_
  · calc (J ∘L T ∘L adjoint J).eSchattenNorm p
        ≤ ENNReal.ofReal ‖J‖ * (T ∘L adjoint J).eSchattenNorm p :=
          eSchattenNorm_comp_le_norm_mul hp _ _
      _ ≤ 1 * (T.eSchattenNorm p * ENNReal.ofReal ‖adjoint J‖) :=
          mul_le_mul' hJ0 (eSchattenNorm_comp_le_mul_norm hp _ _)
      _ ≤ 1 * (T.eSchattenNorm p * 1) := by gcongr
      _ = T.eSchattenNorm p := by rw [one_mul, mul_one]
  · have hT : T = adjoint J ∘L (J ∘L T ∘L adjoint J) ∘L J := by
      rw [← comp_assoc, ← comp_assoc, hJ, id_comp, comp_assoc, hJ, comp_id]
    calc T.eSchattenNorm p = (adjoint J ∘L (J ∘L T ∘L adjoint J) ∘L J).eSchattenNorm p :=
          congrArg (fun X ↦ X.eSchattenNorm p) hT
      _ ≤ ENNReal.ofReal ‖adjoint J‖ * ((J ∘L T ∘L adjoint J) ∘L J).eSchattenNorm p :=
          eSchattenNorm_comp_le_norm_mul hp _ _
      _ ≤ 1 * ((J ∘L T ∘L adjoint J).eSchattenNorm p * ENNReal.ofReal ‖J‖) :=
          mul_le_mul' hJ0' (eSchattenNorm_comp_le_mul_norm hp _ _)
      _ ≤ 1 * ((J ∘L T ∘L adjoint J).eSchattenNorm p * 1) := by gcongr
      _ = (J ∘L T ∘L adjoint J).eSchattenNorm p := by rw [one_mul, mul_one]

/-- **Trace Hölder, one factor**: `|tr (R A)| ≤ ‖R‖₁ ‖A‖`. -/
theorem enorm_trace_mul_le_eSchattenNorm_one_mul_norm (R A : E →L[ℂ] E) :
    ‖(R * A).trace‖ₑ ≤ R.eSchattenNorm 1 * ENNReal.ofReal ‖A‖ :=
  (enorm_trace_le_eSchattenNorm_one _).trans (eSchattenNorm_comp_le_mul_norm one_pos R A)

/-- **Trace Hölder, two factors**: `|tr (R A R B)| ≤ ‖R‖₂² ‖A‖ ‖B‖`. -/
theorem enorm_trace_mul_mul_le_eSchattenNorm_two_sq (R A B : E →L[ℂ] E) :
    ‖(R * A * (R * B)).trace‖ₑ ≤
      R.eSchattenNorm 2 ^ 2 * ENNReal.ofReal ‖A‖ * ENNReal.ofReal ‖B‖ := by
  have hH : (2 : ℝ).HolderTriple 2 1 := ⟨by norm_num, two_pos, two_pos⟩
  calc ‖(R * A * (R * B)).trace‖ₑ ≤ (R * A * (R * B)).eSchattenNorm 1 :=
        enorm_trace_le_eSchattenNorm_one _
    _ ≤ (R * A).eSchattenNorm 2 * (R * B).eSchattenNorm 2 := eSchattenNorm_comp_le hH _ _
    _ ≤ (R.eSchattenNorm 2 * ENNReal.ofReal ‖A‖) * (R.eSchattenNorm 2 * ENNReal.ofReal ‖B‖) :=
        mul_le_mul' (eSchattenNorm_comp_le_mul_norm two_pos R A)
          (eSchattenNorm_comp_le_mul_norm two_pos R B)
    _ = _ := by ring

/-- **Trace Hölder, three factors**: `|tr (R A R B R C)| ≤ ‖R‖₃³ ‖A‖ ‖B‖ ‖C‖`. -/
theorem enorm_trace_mul_mul_mul_le_eSchattenNorm_three_pow (R A B C : E →L[ℂ] E) :
    ‖(R * A * (R * B) * (R * C)).trace‖ₑ ≤
      R.eSchattenNorm 3 ^ 3 * ENNReal.ofReal ‖A‖ * ENNReal.ofReal ‖B‖ * ENNReal.ofReal ‖C‖ := by
  have h := eSchattenNorm_prod_ofFn_le (k := 2) ![R * A, R * B, R * C] (p := fun _ ↦ 3)
    (fun _ ↦ by norm_num) (r := 1) (by norm_num)
  simp only [List.ofFn_succ, Fin.prod_univ_succ, List.prod_cons, List.ofFn_zero,
    List.prod_nil, mul_one, Fin.prod_univ_zero] at h
  simp only [Matrix.cons_val_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val_one, Matrix.cons_val_two] at h
  calc ‖(R * A * (R * B) * (R * C)).trace‖ₑ ≤ (R * A * (R * B) * (R * C)).eSchattenNorm 1 :=
        enorm_trace_le_eSchattenNorm_one _
    _ = (R * A * ((R * B) * (R * C))).eSchattenNorm 1 := by rw [mul_assoc (R * A)]
    _ ≤ (R * A).eSchattenNorm 3 * ((R * B).eSchattenNorm 3 * (R * C).eSchattenNorm 3) := h
    _ ≤ (R.eSchattenNorm 3 * ENNReal.ofReal ‖A‖) * ((R.eSchattenNorm 3 * ENNReal.ofReal ‖B‖) *
          (R.eSchattenNorm 3 * ENNReal.ofReal ‖C‖)) := by
        gcongr <;> exact eSchattenNorm_comp_le_mul_norm (by norm_num) _ _
    _ = _ := by ring

end ContinuousLinearMap

namespace lp

variable {I F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **`‖diag D‖_N^N ≤ dim F · ∑ᵢ ‖D i‖^N` at every exponent `N ≥ 1`**: with `L = diag(√‖D i‖)`
and `K = diag(‖D i‖⁻¹ D i)`, `diag D = L K L`, `‖K‖ ≤ 1` and Hölder give
`‖diag D‖_N ≤ ‖L‖_{2N}²`, and `‖L‖_{2N}^{2N} ≤ dim F · ∑ᵢ ‖D i‖^N`
(`eSchattenNorm_diagonal_rpow_le`). -/
theorem eSchattenNorm_diagonal_pow_le (D : I → F →L[ℂ] F) {C : ℝ} (hD : ∀ i, ‖D i‖ ≤ C)
    {N : ℕ} (hN : N ≠ 0) :
    (diagonal D hD).eSchattenNorm N ^ N ≤
      finrank ℂ F * ∑' i, ENNReal.ofReal ‖D i‖ ^ N := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have hL : ∀ i, ‖((√‖D i‖ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ F‖ ≤ √‖D i‖ := fun i ↦ by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ContinuousLinearMap.norm_id_le
  have hL' : ∀ i, ‖((√‖D i‖ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ F‖ ≤ √(max C 0) := fun i ↦
    (hL i).trans (Real.sqrt_le_sqrt ((hD i).trans (le_max_left _ _)))
  have hK : ∀ i, ‖((‖D i‖⁻¹ : ℝ) : ℂ) • D i‖ ≤ 1 := fun i ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    rcases eq_or_ne ‖D i‖ 0 with h0 | h0
    · simp [h0]
    · exact (inv_mul_cancel₀ h0).le
  have hfac : diagonal D hD = diagonal _ hL' ∘L (diagonal _ hK ∘L diagonal _ hL') := by
    rw [diagonal_comp_diagonal, diagonal_comp_diagonal]
    refine diagonal_congr _ _ fun i ↦ ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul]
    rcases eq_or_ne ‖D i‖ 0 with h0 | h0
    · have hD0 : D i = 0 := norm_eq_zero.1 h0
      simp [hD0]
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm (√‖D i‖), mul_assoc,
        Real.mul_self_sqrt (norm_nonneg _), inv_mul_cancel₀ h0, Complex.ofReal_one, one_smul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hH : (2 * (N : ℝ)).HolderTriple (2 * N) N :=
    ⟨by field_simp; ring, by positivity, by positivity⟩
  have hNpos : (0 : ℝ) < 2 * N := by positivity
  set L := diagonal _ hL'
  have h1 : (diagonal D hD).eSchattenNorm N ≤
      L.eSchattenNorm (2 * N) * L.eSchattenNorm (2 * N) := by
    rw [hfac]
    refine (ContinuousLinearMap.eSchattenNorm_comp_le hH _ _).trans (mul_le_mul' le_rfl ?_)
    calc (diagonal _ hK ∘L L).eSchattenNorm (2 * N)
        ≤ ENNReal.ofReal ‖diagonal _ hK‖ * L.eSchattenNorm (2 * N) :=
          ContinuousLinearMap.eSchattenNorm_comp_le_norm_mul hNpos _ _
      _ ≤ 1 * L.eSchattenNorm (2 * N) := by
          gcongr
          exact ENNReal.ofReal_le_one.2 (norm_diagonal_le _ hK zero_le_one)
      _ = L.eSchattenNorm (2 * N) := one_mul _
  have h2 := eSchattenNorm_diagonal_rpow_le _ hL' hN
  rw [ENNReal.rpow_natCast] at h2
  calc (diagonal D hD).eSchattenNorm N ^ N
      ≤ (L.eSchattenNorm (2 * N) * L.eSchattenNorm (2 * N)) ^ N := pow_le_pow_left' h1 N
    _ = L.eSchattenNorm (2 * N) ^ (2 * N) := by rw [← sq, ← pow_mul]
    _ ≤ finrank ℂ F * ∑' i, ENNReal.ofReal
          ‖((√‖D i‖ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ F‖ ^ ((2 * N : ℕ) : ℝ) := h2
    _ ≤ finrank ℂ F * ∑' i, ENNReal.ofReal ‖D i‖ ^ N := by
        gcongr with i
        rw [ENNReal.rpow_natCast]
        calc ENNReal.ofReal ‖((√‖D i‖ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ F‖ ^ (2 * N)
            ≤ ENNReal.ofReal (√‖D i‖) ^ (2 * N) := by gcongr; exact hL i
          _ = ENNReal.ofReal ‖D i‖ ^ N := by
              rw [pow_mul, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
                Real.sq_sqrt (norm_nonneg _)]

end lp
