/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusPosition

/-!
# The Schatten-four ideal bound on the antiperiodic torus

For a diagonal multiplier `D = diag(d_P)` on `ℓ²(ℤ³; F)` (the antiperiodic momentum
representation of the torus `ℝ³/Rℤ³`) and the torus vertex `V^R(A) = ι A ι†` of a bounded
continuous operator field `A` (the multiplication by `A` on the antiperiodic `L²` of the torus;
only the values of `A` on the box `B = c + [0, R)³` enter),

  `‖D V^R(A)‖₄⁴ ≤ R⁻³ (∫_B ‖A A†‖²) ∑_P ‖d_P† d_P‖₂²`
  (`MeasureTheory.Lp.eSchattenNorm_four_rpow_diagonal_mul_diracTorusVertex_le`),

and `‖d_P† d_P‖₂² = ‖d_P‖₄⁴`, `‖A A†‖ ≤ ‖A‖²`. With `D` the torus Dirac resolvent `S^R` this is
the host estimate behind [QED3], proof of `prop:response-fourth`, L16112 ("Multiplication by
`v = iγ·a` preserves these estimates"): `S^R V^R(v) ∈ 𝔖₄` with the displayed bound. The proof:
`‖X‖₄⁴ ≤ ‖X†X‖₂²` (`ContinuousLinearMap.eSchattenNorm_rpow_two_mul_le`), `X†X = V(A†) K V(A)`
with `K = D†D`, `‖X†X‖₂² = tr ((X†X)²) = tr ((KW)²)` by cyclicity, with
`W = V(A) V(A†) = V(A A†)` (`MeasureTheory.Lp.diracTorusVertex_mul_diracTorusVertex`), then
`|tr ((KW)²)| ≤ ‖KW‖₂² = ‖WK‖₂²`, and `‖W (δ_P u)‖² ≤ R⁻³ (∫ ‖A A†‖²) ‖u‖²`
(`MeasureTheory.Lp.enorm_diracTorusVertex_single_sq_le`).

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L16108–16113.
-/

@[expose] public section

open MeasureTheory Real Module Filter Set
open scoped InnerProductSpace InnerProduct SchwartzMap BoundedContinuousFunction ENNReal

noncomputable section

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F]

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The adjoint of a torus vertex is the vertex of the adjoint field. -/
theorem adjoint_diracTorusVertex_eq {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (A : V3 →ᵇ (F →L[ℂ] F)) :
    (diracTorusVertex hR c A)† = diracTorusVertex hR c (star A) := by
  unfold diracTorusVertex
  simp only [adjoint_comp, adjoint_adjoint, adjoint_mulL, comp_assoc]

/-- **Products of torus vertices**: `V^R(A) V^R(B) = V^R(A B)`, since `ι†` vanishes off the box
(`EuclideanSpace.adjoint_boxFourier_ae_eq_zero`) and `ι† ι` is the identity there. -/
theorem diracTorusVertex_mul_diracTorusVertex {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (A B : V3 →ᵇ (F →L[ℂ] F)) :
    diracTorusVertex hR c A * diracTorusVertex hR c B = diracTorusVertex hR c (A * B) := by
  ext1 x
  unfold diracTorusVertex
  simp only [mul_def, comp_apply]
  set g := mulL 2 volume B (((boxFourier (F := F) hR halfShift c)†) x)
  have hg : g =ᵐ[volume.restrict (boxIco c R)ᶜ] 0 := by
    filter_upwards [ae_restrict_of_ae (coeFn_mulL B (((boxFourier (F := F) hR halfShift c)†) x)),
      adjoint_boxFourier_ae_eq_zero (F := F) hR halfShift c x] with y h1 h2
    rw [h1, h2, Pi.zero_apply, map_zero]
  rw [adjoint_boxFourier_boxFourier_of_ae_eq_zero hR halfShift c hg, mulL_mul, comp_apply]

/-- **The vertex on a plane wave**: `‖V^R(C) (δ_P u)‖² ≤ R⁻³ (∫_B ‖C‖²) ‖u‖²`. -/
theorem enorm_diracTorusVertex_single_sq_le {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (C : V3 →ᵇ (F →L[ℂ] F)) (P : Fin 3 → ℤ) (u : F) :
    ‖diracTorusVertex hR c C (lp.single 2 P u)‖ₑ ^ 2 ≤
      ENNReal.ofReal (R ^ 3)⁻¹ * (∫⁻ x in boxIco c R, ‖C x‖ₑ ^ 2) * ‖u‖ₑ ^ 2 := by
  classical
  unfold diracTorusVertex
  rw [comp_apply, comp_apply, adjoint_boxFourier_single]
  set g := mulL 2 volume C (boxWave R halfShift c P u)
  have h1 : ‖boxFourier (F := F) hR halfShift c g‖ₑ ≤ ‖g‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_boxFourier_le hR halfShift c)))
  have h2 : ‖g‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
    rw [Lp.enorm_def]
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := (volume : Measure V3)) two_ne_zero
      (Lp.aestronglyMeasurable g)
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
    exact h
  have h3 : ∫⁻ x, ‖g x‖ₑ ^ 2 ≤
      ∫⁻ x in boxIco c R, ENNReal.ofReal (boxScale (Fin 3) R ^ 2) * ‖C x‖ₑ ^ 2 * ‖u‖ₑ ^ 2 := by
    rw [← lintegral_indicator (measurableSet_boxIco c R)]
    refine lintegral_mono_ae ?_
    filter_upwards [coeFn_mulL C (boxWave R halfShift c P u),
      (memLp_boxWaveFun R halfShift c P u).coeFn_toLp] with x hx hw
    rw [hx, boxWave, hw, boxWaveFun]
    by_cases hxB : x ∈ boxIco c R
    · rw [indicator_of_mem hxB, indicator_of_mem hxB, map_smul, enorm_smul, mul_pow]
      have hs : ‖((boxScale (Fin 3) R : ℂ) * ((Real.fourierChar ⟪x, shiftedFreq R halfShift P⟫_ℝ :
          Circle) : ℂ))‖ₑ ^ 2 = ENNReal.ofReal (boxScale (Fin 3) R ^ 2) := by
        rw [enorm_mul, Circle.enorm_coe, mul_one, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (boxScale_nonneg R), ENNReal.ofReal_pow (boxScale_nonneg R)]
      rw [hs, mul_assoc]
      gcongr
      rw [← mul_pow]
      refine pow_le_pow_left' ?_ 2
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (le_opNorm _ _)
    · rw [indicator_of_notMem hxB, indicator_of_notMem hxB, map_zero, enorm_zero]
      simp
  calc ‖boxFourier (F := F) hR halfShift c g‖ₑ ^ 2 ≤ ‖g‖ₑ ^ 2 := pow_le_pow_left' h1 2
    _ = ∫⁻ x, ‖g x‖ₑ ^ 2 := h2
    _ ≤ _ := h3
    _ = ENNReal.ofReal (R ^ 3)⁻¹ * (∫⁻ x in boxIco c R, ‖C x‖ₑ ^ 2) * ‖u‖ₑ ^ 2 := by
        rw [lintegral_mul_const' _ _ (by finiteness),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, boxScale_sq_eq hR]

/-- **The Schatten-four norm through a factorization of `X† X`**: if `X† X = V† K V` with `K`
Hilbert–Schmidt and self-adjoint and `W = V V†` (self-adjoint), then `‖X‖₄⁴ ≤ ‖W K‖₂²`: by
`‖X‖₄⁴ ≤ ‖X†X‖₂² = tr ((X†X)²) = tr ((KW)²) ≤ ‖KW‖₂² = ‖WK‖₂²`. -/
theorem _root_.ContinuousLinearMap.eSchattenNorm_four_rpow_le_of_adjoint_mul_self_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X V K W : E →L[ℂ] E} (hK : K.IsSchatten 2) (hKs : K† = K) (hW : V * V† = W)
    (hX : X† * X = V† * K * V) :
    X.eSchattenNorm 4 ^ (4 : ℝ) ≤ (W * K).eSchattenNorm 2 ^ (2 : ℝ) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ E
  have hWs : W† = W := by rw [← hW, mul_def, adjoint_comp, adjoint_adjoint, ← mul_def]
  set Y := X† ∘L X
  have hY : Y = V† * K * V := hX
  have hY2 : Y.IsSchatten 2 := by
    rw [hY, mul_def, mul_def]
    exact (hK.comp_left two_pos _).comp_right two_pos _
  have hKW : (K * W).IsSchatten 2 := by rw [mul_def]; exact hK.comp_right two_pos _
  have hYs : Y† = Y := by simp only [Y, adjoint_comp, adjoint_adjoint]
  have hYY : (Y * Y).IsSchatten 1 := by
    rw [mul_def]; exact hY2.comp Real.HolderConjugate.two_two hY2
  have hnorm : Y.eSchattenNorm 2 ^ (2 : ℝ) = ‖(Y * Y).trace‖ₑ := by
    rw [← tsum_enorm_apply_sq_eq_eSchattenNorm_two_sq b,
      trace_eq_traceOfBasis_of_isSchatten_one hYY b, traceOfBasis]
    have h := enorm_tsum_inner_adjoint_comp_apply b ((isSchatten_two_iff b).1 hY2)
    rw [hYs] at h
    rw [← h]
    rfl
  have hT : (K * W * K * V).IsSchatten 1 := by
    have h1 : (K * W * K).IsSchatten 1 := by
      rw [mul_def]; exact hKW.comp Real.HolderConjugate.two_two hK
    rw [mul_def]
    exact h1.comp_right one_pos _
  have e1 : Y * Y = V† * (K * W * K * V) := by
    rw [hY, ← hW]
    simp only [mul_assoc]
  have e2 : K * W * K * V * V† = (K * W) * (K * W) := by
    rw [← hW]
    simp only [mul_assoc]
  have hcyc : (Y * Y).trace = ((K * W) * (K * W)).trace := by
    rw [e1, trace_mul_comm_of_isSchatten_one hT, e2]
  have hKWadj : (K * W)† = W * K := by
    rw [mul_def, adjoint_comp, hKs, hWs, ← mul_def]
  have hX4 := eSchattenNorm_rpow_two_mul_le two_pos X
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at hX4
  calc X.eSchattenNorm 4 ^ (4 : ℝ) ≤ Y.eSchattenNorm 2 ^ (2 : ℝ) := hX4
    _ = ‖((K * W) * (K * W)).trace‖ₑ := by rw [hnorm, hcyc]
    _ ≤ (K * W).eSchattenNorm 2 * (K * W).eSchattenNorm 2 := enorm_trace_mul_le _ _ hKW hKW
    _ = (W * K).eSchattenNorm 2 ^ (2 : ℝ) := by
        rw [← eSchattenNorm_adjoint (K * W), hKWadj, ENNReal.rpow_two, sq]

/-- **The Schatten-four ideal bound on the torus**: for a diagonal multiplier `D = diag(d_P)` on
`ℓ²(ℤ³; F)` with `∑_P ‖d_P† d_P‖₂² < ∞` and any bounded continuous field `A`,
`‖D V^R(A)‖₄⁴ ≤ R⁻³ (∫_B ‖A A†‖²) ∑_P ‖d_P† d_P‖₂²`; the host estimate behind [QED3], proof of
`prop:response-fourth`, L16112 ("multiplication by `v = iγ·a` preserves these estimates"). -/
theorem eSchattenNorm_four_rpow_diagonal_mul_diracTorusVertex_le {R : ℝ} (hR : 0 < R)
    (c : Fin 3 → ℝ) (d : (Fin 3 → ℤ) → F →L[ℂ] F) {Cd : ℝ} (hd : ∀ P, ‖d P‖ ≤ Cd)
    (A : V3 →ᵇ (F →L[ℂ] F))
    (hS : ∑' P, ∑ j, ‖((d P)† * d P) (stdOrthonormalBasis ℂ F j)‖ₑ ^ 2 ≠ ⊤) :
    (lp.diagonal d hd * diracTorusVertex hR c A).eSchattenNorm 4 ^ (4 : ℝ) ≤
      ENNReal.ofReal (R ^ 3)⁻¹ * (∫⁻ x in boxIco c R, ‖A x * star (A x)‖ₑ ^ 2) *
        ∑' P, ∑ j, ‖((d P)† * d P) (stdOrthonormalBasis ℂ F j)‖ₑ ^ 2 := by
  classical
  set e := stdOrthonormalBasis ℂ F
  set b := lp.singleHilbertBasis (I := Fin 3 → ℤ) e
  set k : (Fin 3 → ℤ) → F →L[ℂ] F := fun P ↦ (d P)† * d P
  have hk : ∀ P, ‖k P‖ ≤ Cd * Cd := fun P ↦
    (norm_mul_le _ _).trans (mul_le_mul ((LinearIsometryEquiv.norm_map _ _).le.trans (hd P))
      (hd P) (norm_nonneg _) ((norm_nonneg _).trans (hd P)))
  set K := lp.diagonal k hk
  have hDD : (lp.diagonal d hd)† * lp.diagonal d hd = K := by
    rw [lp.adjoint_diagonal, lp.diagonal_mul_diagonal]
  have hKb : ∀ P j, K (b (P, j)) = lp.single 2 P (k P (e j)) := fun P j ↦ by
    rw [lp.singleHilbertBasis_apply, lp.diagonal_single]
  have hsing : ∀ P (u : F), ‖(lp.single 2 P u : lp (fun _ : Fin 3 → ℤ ↦ F) 2)‖ₑ = ‖u‖ₑ :=
    fun P u ↦ by rw [← ofReal_norm, ← ofReal_norm, lp.norm_single (by norm_num)]
  have hK2 : K.IsSchatten 2 := by
    rw [isSchatten_two_iff b, ENNReal.tsum_prod']
    simp only [hKb, hsing, tsum_fintype]
    exact hS
  have hKs : K† = K := by
    rw [lp.adjoint_diagonal]
    exact lp.diagonal_congr _ _ fun P ↦ by simp [k, mul_def, adjoint_comp]
  have hW : diracTorusVertex hR c A *
      (diracTorusVertex hR c A)† =
        diracTorusVertex hR c (A * star A) := by
    rw [adjoint_diracTorusVertex_eq, diracTorusVertex_mul_diracTorusVertex hR c]
  have hX : (lp.diagonal d hd * diracTorusVertex hR c A)† *
      (lp.diagonal d hd * diracTorusVertex hR c A) =
        (diracTorusVertex hR c A)† * K *
          diracTorusVertex hR c A := by
    rw [← hDD, ← star_eq_adjoint, star_mul, star_eq_adjoint, star_eq_adjoint]
    simp only [mul_assoc]
  refine (eSchattenNorm_four_rpow_le_of_adjoint_mul_self_eq hK2 hKs hW hX).trans ?_
  rw [← tsum_enorm_apply_sq_eq_eSchattenNorm_two_sq b, ENNReal.tsum_prod']
  simp only [tsum_fintype, ← ENNReal.tsum_mul_left, Finset.mul_sum]
  refine ENNReal.tsum_le_tsum fun P ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [_root_.mul_apply_eq_comp, hKb]
  refine (enorm_diracTorusVertex_single_sq_le hR c _ P _).trans_eq ?_
  rfl

end MeasureTheory.Lp
