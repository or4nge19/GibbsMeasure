/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusVertex
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracQuarticResponse
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel

/-!
# The quartic response on the antiperiodic torus converges exponentially fast

For a Clifford family `γ`, `M > 0` and a Schwartz operator field `A` vanishing off the cube
`[q, q + D]`, the **torus quartic response**

  `q₄^R(A) = -¼ tr (S^R V^R)⁴` on `ℓ²(ℤ³; F)` (`MeasureTheory.Lp.quarticTorusResponse`)

(`S^R` the Dirac symbol on the antiperiodic momenta `(n + ½)/R`, `V^R` the vertex of a box
`c + [0, R)³` leaving a margin `⅛` around the cube) differs from the infinite-volume response
`q₄(A) = -¼ tr (S_M A)⁴` (`ContinuousLinearMap.quarticResponse`) by `O(e^{-M(R - D)})` for
`R ≥ D + 1`, uniformly in the positions of the cube and the box
(`MeasureTheory.Lp.enorm_quarticTorusResponse_sub_le`,
`MeasureTheory.Lp.exists_norm_quarticTorusResponse_sub_le`). The constant
(`MeasureTheory.Lp.quarticTorusConst`) depends on `A` only through `‖A‖` and `‖S_M A S_M‖₂`, and
is unchanged by every real translate of `A` (`MeasureTheory.Lp.quarticTorusConst_compSubConst`):
`S_M A(· - v) S_M τ_v = τ_v S_M A S_M` for the unitary translation `τ_v`
(`MeasureTheory.Lp.diracResolvent_sandwich_compSubConst_comp_translate`). The torus response does
not depend on the box holding `A` (`MeasureTheory.Lp.quarticTorusResponse_eq_of_vanishing`).

The proof localizes both traces to `L²(ℝ³; F)` with a smooth cutoff `χ = 1` on the cube:
`tr (S^R V^R)⁴ = tr (T_R A)⁴` with `T_R = χ ι† S^R ι χ`, by the cyclicity of the trace through
`ℓ²` and `L²` (`MeasureTheory.Lp.trace_diracTorus_pow_four_eq`, using that `S^R V^R S^R` is
Hilbert–Schmidt), and `tr (S_M A)⁴ = tr (T A)⁴` with `T = χ S_M χ`. Then `T_R - T` is the
Hilbert–Schmidt integral operator of the image kernel
(`MeasureTheory.Lp.cutoff_diracTorusCompression_sub_eq_kernelOperator`), `(T A)²` is
Hilbert–Schmidt because `S_M A S_M` is, and
`X⁴ - Z⁴ = X E Z' + …` gives `|tr X⁴ - tr Z⁴| ≤ C ‖T_R - T‖₂`.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), Theorem B (`prop:response-fourth`), the second line of
  eq:response-fourth-errors, `|b_R(f) - b(f)| ≤ C₂ e^{-m̄(R - D_β)}`, proved in §4; here
  `b = 24 q₄`.
-/

@[expose] public section

open MeasureTheory Real Module Filter Set
open scoped FourierTransform InnerProductSpace ComplexInnerProductSpace SchwartzMap
  Topology BoundedContinuousFunction ENNReal ContDiff

noncomputable section

namespace ContinuousLinearMap

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- **Cyclicity of the trace with a trace-class factor**: `tr (C T) = tr (T C)`. -/
theorem trace_mul_comm_of_isSchatten_one {T : E →L[ℂ] E} (hT : T.IsSchatten 1)
    (C : E →L[ℂ] E) : (C * T).trace = (T * C).trace := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  rw [mul_def, mul_def, trace_eq_traceOfBasis_of_isSchatten_one (hT.comp_left one_pos C) b,
    trace_eq_traceOfBasis_of_isSchatten_one (hT.comp_right one_pos C) b]
  exact tsum_inner_comp_apply_comm_of_isSchatten_one hT C b b

/-- **Cyclicity of the trace through two spaces** for Hilbert–Schmidt factors:
`tr_E (X Y) = tr_G (Y X)`. -/
theorem trace_comp_comm_of_isSchatten_two {X : G →L[ℂ] E} {Y : E →L[ℂ] G}
    (hX : X.IsSchatten 2) (hY : Y.IsSchatten 2) : (X ∘L Y).trace = (Y ∘L X).trace := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  obtain ⟨w', c, -⟩ := exists_hilbertBasis ℂ G
  rw [trace_eq_traceOfBasis_of_isSchatten_one (hX.comp Real.HolderConjugate.two_two hY) b,
    trace_eq_traceOfBasis_of_isSchatten_one (hY.comp Real.HolderConjugate.two_two hX) c]
  exact tsum_inner_comp_apply_comm_of_isSchatten b c hX hY

/-- **Localizing a quartic trace through a second space**: for `ι : E → G`, `D : G → G`,
`A, C : E → E` with `C A = A = A C`, if `D (ι A ι†) D` and `(C ι† D ι C A)²` are
Hilbert–Schmidt, then `tr_G (D ι A ι†)⁴ = tr_E (C ι† D ι C A)⁴`. -/
theorem trace_pow_four_comp_adjoint_eq (ι : E →L[ℂ] G) (D : G →L[ℂ] G) {A C : E →L[ℂ] E}
    (hCA : C ∘L A = A) (hAC : A ∘L C = A)
    (hS : (D ∘L (ι ∘L A ∘L adjoint ι) ∘L D).IsSchatten 2)
    (hX : ((C * (adjoint ι ∘L D ∘L ι) * C * A) ^ 2).IsSchatten 2) :
    ((D * (ι ∘L A ∘L adjoint ι)) ^ 4).trace = ((C * (adjoint ι ∘L D ∘L ι) * C * A) ^ 4).trace := by
  have h1 : ∀ f, C (A f) = A f := fun f ↦ by rw [← comp_apply, hCA]
  have h2 : ∀ f, A (C f) = A f := fun f ↦ by rw [← comp_apply, hAC]
  have hP := hS.comp_right two_pos (ι ∘L A)
  have hQ := hX.comp_right two_pos (C ∘L adjoint ι)
  have hPQ : ((D ∘L (ι ∘L A ∘L adjoint ι) ∘L D) ∘L (ι ∘L A)) ∘L
      (((C * (adjoint ι ∘L D ∘L ι) * C * A) ^ 2) ∘L (C ∘L adjoint ι)) =
        (D * (ι ∘L A ∘L adjoint ι)) ^ 4 := by
    ext1 x
    simp only [pow_succ, pow_zero, one_mul, _root_.mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply, h1, h2]
  have hQP : (((C * (adjoint ι ∘L D ∘L ι) * C * A) ^ 2) ∘L (C ∘L adjoint ι)) ∘L
      ((D ∘L (ι ∘L A ∘L adjoint ι) ∘L D) ∘L (ι ∘L A)) =
        (C * (adjoint ι ∘L D ∘L ι) * C * A) ^ 4 := by
    ext1 x
    simp only [pow_succ, pow_zero, one_mul, _root_.mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply, h1, h2]
  rw [← hPQ, ← hQP]
  exact trace_comp_comm_of_isSchatten_two hP hQ

theorem trace_add_of_isSchatten_one {T U : E →L[ℂ] E} (hT : T.IsSchatten 1)
    (hU : U.IsSchatten 1) : (T + U).trace = T.trace + U.trace := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  rw [trace_eq_traceOfBasis_of_isSchatten_one (hT.add le_rfl hU) b,
    trace_eq_traceOfBasis_of_isSchatten_one hT b, trace_eq_traceOfBasis_of_isSchatten_one hU b]
  simp only [traceOfBasis, add_apply, inner_add_right]
  exact (summable_inner_apply_of_isSchatten_one b hT).tsum_add
    (summable_inner_apply_of_isSchatten_one b hU)

theorem trace_sub_of_isSchatten_one {T U : E →L[ℂ] E} (hT : T.IsSchatten 1)
    (hU : U.IsSchatten 1) : (T - U).trace = T.trace - U.trace := by
  have hn : ((-1 : E →L[ℂ] E) * U).IsSchatten 1 := hU.comp_left one_pos (-1)
  rw [neg_one_mul] at hn
  have hTU : (T - U).IsSchatten 1 := by
    rw [sub_eq_add_neg]
    exact hT.add le_rfl hn
  have h := trace_add_of_isSchatten_one hTU hU
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- `|tr (P Q)| ≤ ‖P‖₂ ‖Q‖₂`. -/
theorem enorm_trace_mul_le (P Q : E →L[ℂ] E) (hP : P.IsSchatten 2) (hQ : Q.IsSchatten 2) :
    ‖(P * Q).trace‖ₑ ≤ P.eSchattenNorm 2 * Q.eSchattenNorm 2 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  rw [mul_def, trace_eq_traceOfBasis_of_isSchatten_one (hP.comp Real.HolderConjugate.two_two hQ) b]
  exact enorm_tsum_inner_comp_apply_le b Real.HolderConjugate.two_two P Q

/-- **The fourth-power trace difference**: for `X = Z + E B` with `Z²` and `E` Hilbert–Schmidt,
`|tr X⁴ - tr Z⁴| ≤ ‖E‖₂ ‖B‖ (‖X‖ + ‖Z‖) (‖X²‖₂ + ‖Z²‖₂)`, and
`‖X²‖₂ ≤ ‖Z²‖₂ + ‖E‖₂ ‖B‖ (‖X‖ + ‖Z‖)`. -/
theorem enorm_trace_pow_four_sub_le {X Z Er B : E →L[ℂ] E} (hXZ : X = Z + Er * B)
    (hZ : (Z ^ 2).IsSchatten 2) (hE : Er.IsSchatten 2) :
    (X ^ 2).IsSchatten 2 ∧
      (X ^ 2).eSchattenNorm 2 ≤ (Z ^ 2).eSchattenNorm 2 +
        Er.eSchattenNorm 2 * ENNReal.ofReal ‖B‖ * (ENNReal.ofReal ‖X‖ + ENNReal.ofReal ‖Z‖) ∧
      ‖(X ^ 4).trace - (Z ^ 4).trace‖ₑ ≤
        Er.eSchattenNorm 2 * ENNReal.ofReal ‖B‖ * (ENNReal.ofReal ‖X‖ + ENNReal.ofReal ‖Z‖) *
          ((X ^ 2).eSchattenNorm 2 + (Z ^ 2).eSchattenNorm 2) := by
  set e := Er.eSchattenNorm 2
  set β := ENNReal.ofReal ‖B‖
  set x := ENNReal.ofReal ‖X‖
  set z := ENNReal.ofReal ‖Z‖
  -- the Hilbert–Schmidt pieces
  have hEB : (Er * B).IsSchatten 2 := hE.comp_right two_pos B
  have nEB : (Er * B).eSchattenNorm 2 ≤ e * β := eSchattenNorm_comp_le_mul_norm two_pos Er B
  have hXEB : (X * (Er * B)).IsSchatten 2 := hEB.comp_left two_pos X
  have nXEB : (X * (Er * B)).eSchattenNorm 2 ≤ x * (e * β) :=
    (eSchattenNorm_comp_le_norm_mul two_pos X _).trans (by gcongr)
  have hEBZ : (Er * B * Z).IsSchatten 2 := hEB.comp_right two_pos Z
  have nEBZ : (Er * B * Z).eSchattenNorm 2 ≤ e * β * z :=
    (eSchattenNorm_comp_le_mul_norm two_pos _ Z).trans (by gcongr)
  have hXsq : X ^ 2 = Z ^ 2 + (X * (Er * B) + Er * B * Z) := by
    subst hXZ
    noncomm_ring
  have hX2 : (X ^ 2).IsSchatten 2 := by
    rw [hXsq]
    exact hZ.add one_le_two (hXEB.add one_le_two hEBZ)
  have nX2 : (X ^ 2).eSchattenNorm 2 ≤ (Z ^ 2).eSchattenNorm 2 + e * β * (x + z) := by
    rw [hXsq]
    refine (eSchattenNorm_add_le one_le_two _ _).trans (add_le_add le_rfl ?_)
    refine (eSchattenNorm_add_le one_le_two _ _).trans ?_
    calc (X * (Er * B)).eSchattenNorm 2 + (Er * B * Z).eSchattenNorm 2
        ≤ x * (e * β) + e * β * z := add_le_add nXEB nEBZ
      _ = e * β * (x + z) := by ring
  refine ⟨hX2, nX2, ?_⟩
  -- the four terms
  have hX4 : (X ^ 4).IsSchatten 1 := by
    rw [show X ^ 4 = X ^ 2 * X ^ 2 by rw [← pow_add]]
    exact hX2.comp Real.HolderConjugate.two_two hX2
  have hZ4 : (Z ^ 4).IsSchatten 1 := by
    rw [show Z ^ 4 = Z ^ 2 * Z ^ 2 by rw [← pow_add]]
    exact hZ.comp Real.HolderConjugate.two_two hZ
  have hsplit : X ^ 4 - Z ^ 4 = (X * (Er * B)) * X ^ 2 + (Er * B) * (Z * X ^ 2) +
      (Z ^ 2 * (X * (Er * B)) + Z ^ 2 * (Er * B * Z)) := by
    subst hXZ
    noncomm_ring
  have h1 : (X * (Er * B) * X ^ 2).IsSchatten 1 := hXEB.comp Real.HolderConjugate.two_two hX2
  have h2 : (Er * B * (Z * X ^ 2)).IsSchatten 1 :=
    hEB.comp Real.HolderConjugate.two_two (hX2.comp_left two_pos Z)
  have h3 : (Z ^ 2 * (X * (Er * B))).IsSchatten 1 := hZ.comp Real.HolderConjugate.two_two hXEB
  have h4 : (Z ^ 2 * (Er * B * Z)).IsSchatten 1 := hZ.comp Real.HolderConjugate.two_two hEBZ
  rw [← trace_sub_of_isSchatten_one hX4 hZ4, hsplit,
    trace_add_of_isSchatten_one (h1.add le_rfl h2) (h3.add le_rfl h4),
    trace_add_of_isSchatten_one h1 h2, trace_add_of_isSchatten_one h3 h4]
  have t1 := enorm_trace_mul_le _ _ hXEB hX2
  have hZX2 : (Z * X ^ 2).IsSchatten 2 := hX2.comp_left two_pos Z
  have t2 := enorm_trace_mul_le _ _ hEB hZX2
  have t3 := enorm_trace_mul_le _ _ hZ hXEB
  have t4 := enorm_trace_mul_le _ _ hZ hEBZ
  have nZX2 : (Z * X ^ 2).eSchattenNorm 2 ≤ z * (X ^ 2).eSchattenNorm 2 :=
    eSchattenNorm_comp_le_norm_mul two_pos Z _
  set y := (X ^ 2).eSchattenNorm 2
  set w := (Z ^ 2).eSchattenNorm 2
  calc ‖(X * (Er * B) * X ^ 2).trace + (Er * B * (Z * X ^ 2)).trace +
        ((Z ^ 2 * (X * (Er * B))).trace + (Z ^ 2 * (Er * B * Z)).trace)‖ₑ
      ≤ ‖(X * (Er * B) * X ^ 2).trace‖ₑ + ‖(Er * B * (Z * X ^ 2)).trace‖ₑ +
        (‖(Z ^ 2 * (X * (Er * B))).trace‖ₑ + ‖(Z ^ 2 * (Er * B * Z)).trace‖ₑ) :=
        (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) (enorm_add_le _ _))
    _ ≤ x * (e * β) * y + e * β * (z * y) + (w * (x * (e * β)) + w * (e * β * z)) := by
        gcongr
        · exact t1.trans (by gcongr)
        · exact t2.trans (mul_le_mul' nEB nZX2)
        · exact t3.trans (by gcongr)
        · exact t4.trans (by gcongr)
    _ = e * β * (x + z) * (y + w) := by ring

/-- **The fourth-power trace difference, with bounds**: for `X = Z + E B` with `Z²` and `E`
Hilbert–Schmidt, `‖E‖₂ ≤ e`, `‖B‖ ≤ β`, `‖X‖ ≤ x`, `‖Z‖ ≤ z` and `‖Z²‖₂ ≤ w`,
`|tr X⁴ - tr Z⁴| ≤ e β (x + z) (2 w + e β (x + z))`. -/
theorem enorm_trace_pow_four_sub_le_of_le {X Z Er B : E →L[ℂ] E} (hXZ : X = Z + Er * B)
    (hZ : (Z ^ 2).IsSchatten 2) (hE : Er.IsSchatten 2) {e β x z w : ℝ≥0∞}
    (he : Er.eSchattenNorm 2 ≤ e) (hβ : ENNReal.ofReal ‖B‖ ≤ β) (hx : ENNReal.ofReal ‖X‖ ≤ x)
    (hz : ENNReal.ofReal ‖Z‖ ≤ z) (hw : (Z ^ 2).eSchattenNorm 2 ≤ w) :
    ‖(X ^ 4).trace - (Z ^ 4).trace‖ₑ ≤ e * β * (x + z) * (2 * w + e * β * (x + z)) := by
  obtain ⟨-, h2, h4⟩ := enorm_trace_pow_four_sub_le hXZ hZ hE
  have hb : Er.eSchattenNorm 2 * ENNReal.ofReal ‖B‖ * (ENNReal.ofReal ‖X‖ + ENNReal.ofReal ‖Z‖) ≤
      e * β * (x + z) := by gcongr
  refine h4.trans ?_
  calc _ ≤ e * β * (x + z) * ((w + e * β * (x + z)) + w) :=
        mul_le_mul' hb (add_le_add (h2.trans (add_le_add hw hb)) hw)
    _ = _ := by ring

end ContinuousLinearMap

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-! ### The cutoff absorbs into the vertex -/

omit [FiniteDimensional ℂ F] in
theorem cutoffField_mul_eq {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (A : V3 →ᵇ (F →L[ℂ] F)) (hχA : ∀ x, A x ≠ 0 → χ x = 1) :
    cutoffField χ hχc hχ1 * A = A := by
  ext1 x
  by_cases h : A x = 0
  · simp [h]
  · simp [cutoffField, hχA x h]

omit [FiniteDimensional ℂ F] in
theorem mul_cutoffField_eq {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (A : V3 →ᵇ (F →L[ℂ] F)) (hχA : ∀ x, A x ≠ 0 → χ x = 1) :
    A * cutoffField χ hχc hχ1 = A := by
  ext1 x
  by_cases h : A x = 0
  · simp [h]
  · simp [cutoffField, hχA x h]

omit [FiniteDimensional ℂ F] in
theorem mulL_cutoffField_comp_mulL {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (A : V3 →ᵇ (F →L[ℂ] F)) (hχA : ∀ x, A x ≠ 0 → χ x = 1) :
    mulL 2 volume (cutoffField χ hχc hχ1) ∘L mulL 2 volume A = mulL 2 volume A := by
  rw [← mulL_mul, cutoffField_mul_eq hχc hχ1 A hχA]

omit [FiniteDimensional ℂ F] in
theorem mulL_comp_mulL_cutoffField {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (A : V3 →ᵇ (F →L[ℂ] F)) (hχA : ∀ x, A x ≠ 0 → χ x = 1) :
    mulL 2 volume A ∘L mulL 2 volume (cutoffField χ hχc hχ1) = mulL 2 volume A := by
  rw [← mulL_mul, mul_cutoffField_eq hχc hχ1 A hχA]

/-! ### Localizing the traces -/

omit [FiniteDimensional ℂ F] in
/-- `(χ Y)⁴ = χ Y⁴` when `Y χ = Y`. -/
theorem mul_pow_four_eq_of_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X Y : E →L[ℂ] E} (h : Y * X = Y) : (X * Y) ^ 4 = X * Y ^ 4 := by
  have h' : ∀ Z, Z * Y * X = Z * Y := fun Z ↦ by rw [mul_assoc, h]
  simp only [pow_succ, pow_zero, one_mul, ← mul_assoc, h']

/-- **The infinite trace localizes**: `tr (S_M A)⁴ = tr (χ S_M χ A)⁴` when `χ = 1` on the
support of `A`. -/
theorem trace_diracResolvent_pow_four_eq_cutoff (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (A : 𝓢(V3, F →L[ℂ] F)) {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (hχA : ∀ x, A x ≠ 0 → χ x = 1) :
    ((diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction) ^ 4).trace =
      ((mulL 2 volume (cutoffField χ hχc hχ1) * diracResolvent hγ hM *
        mulL 2 volume (cutoffField χ hχc hχ1) * mulL 2 volume A.toBoundedContinuousFunction) ^
          4).trace := by
  have hA : ∀ x, A.toBoundedContinuousFunction x ≠ 0 → χ x = 1 := hχA
  have hχA' := mulL_cutoffField_comp_mulL hχc hχ1 _ hA
  have hAχ' := mulL_comp_mulL_cutoffField hχc hχ1 _ hA
  rw [← ContinuousLinearMap.mul_def] at hχA' hAχ'
  set C := mulL 2 volume (cutoffField (F := F) χ hχc hχ1)
  set Y := diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction
  have hY : Y * C = Y := by simp only [Y, mul_assoc, hAχ']
  have h1 : C * diracResolvent hγ hM * C * mulL 2 volume A.toBoundedContinuousFunction =
      C * Y := by simp only [Y, mul_assoc, hχA']
  rw [h1, mul_pow_four_eq_of_mul_eq hY,
    trace_mul_comm_of_isSchatten_one (isSchatten_one_diracResolvent_mul_mulL_pow_four hγ hM A)]
  congr 1
  rw [pow_succ, mul_assoc, hY]

/-! ### Operator norms -/

omit [FiniteDimensional ℂ F] in
theorem norm_cutoffField_le {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1) :
    ‖cutoffField (F := F) χ hχc hχ1‖ ≤ 1 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _

omit [FiniteDimensional ℂ F] in
theorem norm_mulL_cutoffField_le {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1) :
    ‖mulL 2 volume (cutoffField (F := F) χ hχc hχ1)‖ ≤ 1 :=
  (norm_mulL_le _).trans (norm_cutoffField_le hχc hχ1)

omit [FiniteDimensional ℂ F] in
theorem norm_diracResolvent_le (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) :
    ‖diracResolvent hγ hM‖ ≤ M⁻¹ :=
  (norm_fourierMultiplier_le _).trans
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (inv_nonneg.2 hM.le) _)

theorem norm_diracTorusCompression_le (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R : ℝ}
    (hR : 0 < R) (c : Fin 3 → ℝ) : ‖diracTorusCompression (F := F) hγ hM hR c‖ ≤ M⁻¹ := by
  unfold diracTorusCompression
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  have h1 := norm_boxFourier_le (F := F) hR halfShift c
  have h2 := norm_diracTorusResolvent_le (F := F) hγ hM R
  refine (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)).trans ?_
  calc ‖boxFourier (F := F) hR halfShift c‖ * (‖diracTorusResolvent hγ hM R‖ *
        ‖boxFourier (F := F) hR halfShift c‖) ≤ 1 * (M⁻¹ * 1) := by gcongr
    _ = M⁻¹ := by ring

/-! ### The torus quartic response -/

/-- **The torus quartic response** `q₄^R(A) = -¼ tr (S^R V^R)⁴` on `ℓ²(ℤ³; F)`, `V^R` the vertex of
`A` in the antiperiodic box `c + [0, R)³`. -/
def quarticTorusResponse (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R : ℝ} (hR : 0 < R)
    (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F)) : ℂ :=
  -(1 / 4 : ℂ) *
    ((diracTorusResolvent hγ hM R * diracTorusVertex hR c A.toBoundedContinuousFunction) ^ 4).trace

/-- **The torus quartic response does not depend on the box** holding `A`. -/
theorem quarticTorusResponse_eq_of_vanishing (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    {R : ℝ} (hR : 0 < R) {c c' : Fin 3 → ℝ} (A : 𝓢(V3, F →L[ℂ] F))
    (hA : ∀ x ∉ boxIco c R, A x = 0) (hA' : ∀ x ∉ boxIco c' R, A x = 0) :
    quarticTorusResponse hγ hM hR c A = quarticTorusResponse hγ hM hR c' A := by
  unfold quarticTorusResponse
  rw [diracTorusVertex_eq_of_vanishing hR A hA hA']

theorem trace_diracTorus_pow_four_eq (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R : ℝ}
    (hR : 0 < R) (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F)) (hA : ∀ x ∉ boxIco c R, A x = 0)
    {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (hχA : ∀ x, A x ≠ 0 → χ x = 1)
    (hX2 : ((mulL 2 volume (cutoffField χ hχc hχ1) * diracTorusCompression hγ hM hR c *
      mulL 2 volume (cutoffField χ hχc hχ1) * mulL 2 volume A.toBoundedContinuousFunction) ^
        2).IsSchatten 2) :
    ((diracTorusResolvent hγ hM R * diracTorusVertex hR c A.toBoundedContinuousFunction) ^
        4).trace =
      ((mulL 2 volume (cutoffField χ hχc hχ1) * diracTorusCompression hγ hM hR c *
        mulL 2 volume (cutoffField χ hχc hχ1) * mulL 2 volume A.toBoundedContinuousFunction) ^
          4).trace := by
  have hA' : ∀ x, A.toBoundedContinuousFunction x ≠ 0 → χ x = 1 := hχA
  have hS := isSchatten_two_diracTorusSandwich hγ hM hR c A hA
  have h1 := mulL_cutoffField_comp_mulL hχc hχ1 _ hA'
  have h2 := mulL_comp_mulL_cutoffField hχc hχ1 _ hA'
  have key := trace_pow_four_comp_adjoint_eq (boxFourier hR halfShift c)
    (diracTorusResolvent hγ hM R) h1 h2
  have key' := key hS
  unfold diracTorusCompression at hX2
  have key'' := key' hX2
  unfold diracTorusVertex diracTorusCompression
  exact key''

/-! ### The localized estimate -/

/-- The Hilbert–Schmidt bound `‖χ (T̃ - S_M) χ‖₂ ≤ √(dim F) B vol K`. -/
theorem isSchatten_two_and_eSchattenNorm_cutoff_sub_le (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {R : ℝ} (hR1 : 1 ≤ R) (c : Fin 3 → ℝ) {χ : V3 → ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hχk : HasCompactSupport χ) (hχ1 : ∀ x, |χ x| ≤ 1) {K : Set V3} (hKm : MeasurableSet K)
    (hKv : volume K ≠ ⊤) (hχK : ∀ x, χ x ≠ 0 → x ∈ K) (hKbox : K ⊆ boxIco c R) {L : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L) (hRL : L + 1 / 2 ≤ R) :
    (mulL 2 volume (cutoffField (F := F) χ hχs.continuous hχ1) ∘L
        (diracTorusCompression hγ hM (by linarith : (0 : ℝ) < R) c - diracResolvent hγ hM) ∘L
        mulL 2 volume (cutoffField χ hχs.continuous hχ1)).IsSchatten 2 ∧
      (mulL 2 volume (cutoffField (F := F) χ hχs.continuous hχ1) ∘L
        (diracTorusCompression hγ hM (by linarith : (0 : ℝ) < R) c - diracResolvent hγ hM) ∘L
        mulL 2 volume (cutoffField χ hχs.continuous hχ1)).eSchattenNorm 2 ≤
          ENNReal.ofReal (√(finrank ℂ F) * cutoffKernelBound M R L) * volume K := by
  have h := eSchattenNorm_two_sq_cutoff_diracTorusCompression_sub_le hγ hM hR1 c hχs hχk hχ1
    hKm hKv hχK hKbox hK hRL
  have hB : 0 ≤ cutoffKernelBound M R L := by
    unfold cutoffKernelBound imageKernelConst
    have := pi_pos
    positivity
  have hrhs : (finrank ℂ F : ℝ≥0∞) * (ENNReal.ofReal (cutoffKernelBound M R L) ^ 2 *
      volume K ^ 2) = (ENNReal.ofReal (√(finrank ℂ F) * cutoffKernelBound M R L) *
        volume K) ^ 2 := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow, mul_pow,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    ring
  rw [hrhs, ENNReal.rpow_two] at h
  have hle := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h
  refine ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKv) hle, hle⟩

/-- `(χ S_M χ A)² = χ (S_M A S_M) A` is Hilbert–Schmidt with `‖·‖₂ ≤ ‖S_M A S_M‖₂ ‖A‖`. -/
theorem isSchatten_two_and_eSchattenNorm_cutoff_sq_le (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) (A : 𝓢(V3, F →L[ℂ] F)) {χ : V3 → ℝ} (hχc : Continuous χ)
    (hχ1 : ∀ x, |χ x| ≤ 1) (hχA : ∀ x, A x ≠ 0 → χ x = 1) :
    ((mulL 2 volume (cutoffField χ hχc hχ1) * diracResolvent hγ hM *
        mulL 2 volume (cutoffField χ hχc hχ1) * mulL 2 volume A.toBoundedContinuousFunction) ^
          2).IsSchatten 2 ∧
      ((mulL 2 volume (cutoffField χ hχc hχ1) * diracResolvent hγ hM *
        mulL 2 volume (cutoffField χ hχc hχ1) * mulL 2 volume A.toBoundedContinuousFunction) ^
          2).eSchattenNorm 2 ≤
        (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
          diracResolvent hγ hM).eSchattenNorm 2 *
            ENNReal.ofReal ‖A.toBoundedContinuousFunction‖ := by
  have hA' : ∀ x, A.toBoundedContinuousFunction x ≠ 0 → χ x = 1 := hχA
  have hCA := mulL_cutoffField_comp_mulL hχc hχ1 _ hA'
  have hAC := mulL_comp_mulL_cutoffField hχc hχ1 _ hA'
  rw [← ContinuousLinearMap.mul_def] at hCA hAC
  have hY := isSchatten_two_diracResolvent_mul_mulL_mul hγ hM A
  have hZ : ∀ (C S Â : Lp F 2 (volume : Measure V3) →L[ℂ] Lp F 2 (volume : Measure V3)),
      C * Â = Â → Â * C = Â → (C * S * C * Â) ^ 2 = C * (S * Â * S) * Â := by
    intro C S Â h1 h2
    calc (C * S * C * Â) ^ 2 = C * S * (C * Â) * (C * S * (C * Â)) := by noncomm_ring
      _ = C * S * (Â * C) * S * Â := by rw [h1]; noncomm_ring
      _ = C * (S * Â * S) * Â := by rw [h2]; noncomm_ring
  rw [hZ _ _ _ hCA hAC]
  refine ⟨(hY.comp_left two_pos _).comp_right two_pos _, ?_⟩
  refine (eSchattenNorm_comp_le_mul_norm two_pos _ _).trans ?_
  refine mul_le_mul' ((eSchattenNorm_comp_le_norm_mul two_pos _ _).trans ?_)
    (ENNReal.ofReal_le_ofReal (norm_mulL_le _))
  calc ENNReal.ofReal ‖mulL 2 volume (cutoffField (F := F) χ hχc hχ1)‖ *
        (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
          diracResolvent hγ hM).eSchattenNorm 2
      ≤ 1 * (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
          diracResolvent hγ hM).eSchattenNorm 2 := by
        gcongr
        exact ENNReal.ofReal_le_one.2 (norm_mulL_cutoffField_le hχc hχ1)
    _ = _ := one_mul _

omit [FiniteDimensional ℂ F] in
/-- `‖χ T χ A‖ ≤ M⁻¹ ‖A‖` for `‖T‖ ≤ M⁻¹`. -/
theorem norm_cutoff_mul_le {χ : V3 → ℝ} (hχc : Continuous χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    {T : Lp F 2 (volume : Measure V3) →L[ℂ] Lp F 2 (volume : Measure V3)} {M : ℝ}
    (hT : ‖T‖ ≤ M⁻¹) (A : V3 →ᵇ (F →L[ℂ] F)) :
    ‖mulL 2 volume (cutoffField χ hχc hχ1) * T * mulL 2 volume (cutoffField χ hχc hχ1) *
      mulL 2 volume A‖ ≤ M⁻¹ * ‖A‖ := by
  have hC := norm_mulL_cutoffField_le (F := F) hχc hχ1
  have hA := norm_mulL_le (p := 2) (μ := (volume : Measure V3)) A
  have hM : 0 ≤ M⁻¹ := (norm_nonneg _).trans hT
  calc ‖mulL 2 volume (cutoffField χ hχc hχ1) * T * mulL 2 volume (cutoffField χ hχc hχ1) *
        mulL 2 volume A‖
      ≤ ‖mulL 2 volume (cutoffField (F := F) χ hχc hχ1)‖ * ‖T‖ *
          ‖mulL 2 volume (cutoffField (F := F) χ hχc hχ1)‖ * ‖mulL 2 volume A‖ := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact norm_mul_le _ _
    _ ≤ 1 * M⁻¹ * 1 * ‖A‖ := by gcongr
    _ = M⁻¹ * ‖A‖ := by ring

/-- **The torus response minus the infinite response, localized**: under the cutoff hypotheses
of `MeasureTheory.Lp.eSchattenNorm_two_sq_cutoff_diracTorusCompression_sub_le` and `χ = 1` on the
support of `A`,
`|q₄^R(A) - q₄(A)| ≤ ¼ e β (x + z) (2 w + e β (x + z))` with `e = √(dim F) B vol K`,
`B = C_M e^{-M(R - L)}`, `β = ‖A‖`, `x = z = M⁻¹ ‖A‖` and `w = ‖S_M A S_M‖₂ ‖A‖`. -/
theorem enorm_quarticTorusResponse_sub_le_of_cutoff (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {R : ℝ} (hR1 : 1 ≤ R) (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F))
    (hAbox : ∀ x ∉ boxIco c R, A x = 0) {χ : V3 → ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hχk : HasCompactSupport χ) (hχ1 : ∀ x, |χ x| ≤ 1) (hχA : ∀ x, A x ≠ 0 → χ x = 1)
    {K : Set V3} (hKm : MeasurableSet K) (hKv : volume K ≠ ⊤) (hχK : ∀ x, χ x ≠ 0 → x ∈ K)
    (hKbox : K ⊆ boxIco c R) {L : ℝ} (hK : ∀ x ∈ K, ∀ y ∈ K, ∀ μ, |x μ - y μ| ≤ L)
    (hRL : L + 1 / 2 ≤ R) :
    ‖quarticTorusResponse hγ hM (by linarith : (0 : ℝ) < R) c A - quarticResponse hγ hM A‖ₑ ≤
      ENNReal.ofReal (1 / 4) *
        (ENNReal.ofReal (√(finrank ℂ F) * cutoffKernelBound M R L) * volume K *
          ENNReal.ofReal ‖A.toBoundedContinuousFunction‖ *
            (ENNReal.ofReal (M⁻¹ * ‖A.toBoundedContinuousFunction‖) +
              ENNReal.ofReal (M⁻¹ * ‖A.toBoundedContinuousFunction‖)) *
            (2 * ((diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
              diracResolvent hγ hM).eSchattenNorm 2 *
                ENNReal.ofReal ‖A.toBoundedContinuousFunction‖) +
              ENNReal.ofReal (√(finrank ℂ F) * cutoffKernelBound M R L) * volume K *
                ENNReal.ofReal ‖A.toBoundedContinuousFunction‖ *
                (ENNReal.ofReal (M⁻¹ * ‖A.toBoundedContinuousFunction‖) +
                  ENNReal.ofReal (M⁻¹ * ‖A.toBoundedContinuousFunction‖)))) := by
  have hR : (0 : ℝ) < R := by linarith
  obtain ⟨hEr, nEr⟩ := isSchatten_two_and_eSchattenNorm_cutoff_sub_le hγ hM hR1 c hχs hχk hχ1
    hKm hKv hχK hKbox hK hRL
  obtain ⟨hZ2, nZ2⟩ := isSchatten_two_and_eSchattenNorm_cutoff_sq_le hγ hM A hχs.continuous hχ1
    hχA
  have hdec : ∀ (C T S Â : Lp F 2 (volume : Measure V3) →L[ℂ] Lp F 2 (volume : Measure V3)),
      C * T * C * Â = C * S * C * Â + (C ∘L (T - S) ∘L C) * Â := fun C T S Â ↦ by
    simp only [← ContinuousLinearMap.mul_def]
    rw [sub_mul, mul_sub, sub_mul]
    simp only [mul_assoc]
    abel
  have hX : mulL 2 volume (cutoffField (F := F) χ hχs.continuous hχ1) *
      diracTorusCompression hγ hM hR c * mulL 2 volume (cutoffField χ hχs.continuous hχ1) *
        mulL 2 volume A.toBoundedContinuousFunction =
      mulL 2 volume (cutoffField χ hχs.continuous hχ1) * diracResolvent hγ hM *
        mulL 2 volume (cutoffField χ hχs.continuous hχ1) *
          mulL 2 volume A.toBoundedContinuousFunction +
      (mulL 2 volume (cutoffField χ hχs.continuous hχ1) ∘L
        (diracTorusCompression hγ hM hR c - diracResolvent hγ hM) ∘L
        mulL 2 volume (cutoffField χ hχs.continuous hχ1)) *
          mulL 2 volume A.toBoundedContinuousFunction := by
    exact hdec _ _ _ _
  have hX2 := (enorm_trace_pow_four_sub_le (E := Lp F 2 (volume : Measure V3)) hX hZ2 hEr).1
  have t1 := trace_diracTorus_pow_four_eq hγ hM hR c A hAbox hχs.continuous hχ1 hχA hX2
  have t2 := trace_diracResolvent_pow_four_eq_cutoff hγ hM A hχs.continuous hχ1 hχA
  unfold quarticTorusResponse quarticResponse
  simp only [t1, t2]
  have e1 : ∀ a b : ℂ, ‖-(1 / 4 : ℂ) * a - -(1 / 4 : ℂ) * b‖ₑ =
      ENNReal.ofReal (1 / 4) * ‖a - b‖ₑ := by
    intro a b
    rw [← mul_sub, enorm_mul, ← ofReal_norm, _root_.norm_neg, norm_div, norm_one,
      Complex.norm_ofNat]
  refine (e1 _ _).trans_le (mul_le_mul' le_rfl ?_)
  have hxA := norm_cutoff_mul_le hχs.continuous hχ1 (norm_diracTorusCompression_le (F := F) hγ hM
    hR c) A.toBoundedContinuousFunction
  have hzA := norm_cutoff_mul_le hχs.continuous hχ1 (norm_diracResolvent_le (F := F) hγ hM)
    A.toBoundedContinuousFunction
  have hβ := norm_mulL_le (p := 2) (μ := (volume : Measure V3)) A.toBoundedContinuousFunction
  exact enorm_trace_pow_four_sub_le_of_le hX hZ2 hEr nEr (ENNReal.ofReal_le_ofReal hβ)
    (ENNReal.ofReal_le_ofReal hxA) (ENNReal.ofReal_le_ofReal hzA) nZ2

/-! ### The exponential rate -/

/-- The constant of the exponential rate:
`¼ e₀ ‖A‖ (2 x) (2 ‖S_M A S_M‖₂ ‖A‖ + e₀ ‖A‖ (2 x))` with `x = M⁻¹ ‖A‖` and
`e₀ = √(dim F) C_M e^{M/8} (D + ⅛)³`. It depends on `A` only through `‖A‖` and
`‖S_M A S_M‖₂`. -/
def quarticTorusConst (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) (A : 𝓢(V3, F →L[ℂ] F))
    (D : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 4) *
    (ENNReal.ofReal (√(finrank ℂ F) * imageKernelConst M * rexp (M / 8) * (D + 1 / 8) ^ 3) *
      ENNReal.ofReal ‖A.toBoundedContinuousFunction‖ *
        (ENNReal.ofReal (M⁻¹ * ‖A.toBoundedContinuousFunction‖) +
          ENNReal.ofReal (M⁻¹ * ‖A.toBoundedContinuousFunction‖)) *
        (2 * ((diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
          diracResolvent hγ hM).eSchattenNorm 2 * ENNReal.ofReal ‖A.toBoundedContinuousFunction‖) +
          ENNReal.ofReal (√(finrank ℂ F) * imageKernelConst M * rexp (M / 8) * (D + 1 / 8) ^ 3) *
            ENNReal.ofReal ‖A.toBoundedContinuousFunction‖ *
            (ENNReal.ofReal (M⁻¹ * ‖A.toBoundedContinuousFunction‖) +
              ENNReal.ofReal (M⁻¹ * ‖A.toBoundedContinuousFunction‖))))

theorem quarticTorusConst_ne_top (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (A : 𝓢(V3, F →L[ℂ] F)) (D : ℝ) : quarticTorusConst hγ hM A D ≠ ⊤ := by
  have hW : (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
      diracResolvent hγ hM).eSchattenNorm 2 ≠ ⊤ :=
    isSchatten_two_diracResolvent_mul_mulL_mul hγ hM A
  unfold quarticTorusConst
  finiteness

/-! ### Translation invariance of the constant -/

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem translate_comp_translate_neg (v : V3) :
    translate F v ∘L translate F (-v) = ContinuousLinearMap.id ℂ _ := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_translate v (translate F (-v) f), coeFn_translate (-v) f,
    (measurePreserving_sub_right volume v).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translate (-v) f)] with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h1]
  exact h3.trans (by simp only [Function.comp_apply, sub_neg_eq_add, sub_add_cancel])

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem norm_translate_le (v : V3) : ‖translate F v‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

omit [FiniteDimensional ℂ F] in
/-- The multiplication by a translate intertwines the translation: `A_v τ_v = τ_v A`. -/
theorem mulL_compSubConst_comp_translate (A : 𝓢(V3, F →L[ℂ] F)) (v : V3) :
    mulL 2 volume (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction ∘L
        translate F v =
      translate F v ∘L mulL 2 volume A.toBoundedContinuousFunction := by
  have e : (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction.compContinuous
      (ContinuousMap.addRight v) = A.toBoundedContinuousFunction := by
    ext1 x
    simp [SchwartzMap.compSubConstCLM_apply]
  ext1 f
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mulL_translate, e]

omit [FiniteDimensional ℂ F] in
/-- `S_M A_v S_M τ_v = τ_v S_M A S_M`. -/
theorem diracResolvent_sandwich_compSubConst_comp_translate (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) (A : 𝓢(V3, F →L[ℂ] F)) (v : V3) :
    (diracResolvent hγ hM * mulL 2 volume
        (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction *
          diracResolvent hγ hM) ∘L translate F v =
      translate F v ∘L (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
        diracResolvent hγ hM) := by
  have hc := mulL_compSubConst_comp_translate A v
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def]
  rw [diracResolvent, ← translate_fourierMultiplier, ← ContinuousLinearMap.comp_apply
    (mulL 2 volume _), hc, ContinuousLinearMap.comp_apply, translate_fourierMultiplier]

omit [FiniteDimensional ℂ F] in
theorem eSchattenNorm_two_diracResolvent_sandwich_compSubConst_le (hγ : IsCliffordFamily γ)
    {M : ℝ} (hM : 0 < M) (A : 𝓢(V3, F →L[ℂ] F)) (v : V3) :
    (diracResolvent hγ hM * mulL 2 volume
        (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction *
          diracResolvent hγ hM).eSchattenNorm 2 ≤
      (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
        diracResolvent hγ hM).eSchattenNorm 2 := by
  set X := diracResolvent hγ hM * mulL 2 volume
    (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction * diracResolvent hγ hM
  set Y := diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
    diracResolvent hγ hM
  have hXY : X = translate F v ∘L Y ∘L translate F (-v) := by
    calc X = X ∘L (translate F v ∘L translate F (-v)) := by
          rw [translate_comp_translate_neg, ContinuousLinearMap.comp_id]
      _ = (X ∘L translate F v) ∘L translate F (-v) := rfl
      _ = translate F v ∘L Y ∘L translate F (-v) := by
          rw [diracResolvent_sandwich_compSubConst_comp_translate]; rfl
  rw [hXY]
  calc (translate F v ∘L Y ∘L translate F (-v)).eSchattenNorm 2
      ≤ ENNReal.ofReal ‖translate F v‖ * ((Y ∘L translate F (-v)).eSchattenNorm 2) :=
        eSchattenNorm_comp_le_norm_mul two_pos _ _
    _ ≤ 1 * (Y.eSchattenNorm 2 * ENNReal.ofReal ‖translate F (-v)‖) := by
        gcongr
        · exact ENNReal.ofReal_le_one.2 (norm_translate_le v)
        · exact eSchattenNorm_comp_le_mul_norm two_pos _ _
    _ ≤ 1 * (Y.eSchattenNorm 2 * 1) := by
        gcongr
        exact ENNReal.ofReal_le_one.2 (norm_translate_le (-v))
    _ = Y.eSchattenNorm 2 := by rw [one_mul, mul_one]

omit [FiniteDimensional ℂ F] in
/-- **`‖S_M A S_M‖₂` is translation invariant**: `‖S_M A(· - v) S_M‖₂ = ‖S_M A S_M‖₂`. -/
theorem eSchattenNorm_two_diracResolvent_sandwich_compSubConst (hγ : IsCliffordFamily γ)
    {M : ℝ} (hM : 0 < M) (A : 𝓢(V3, F →L[ℂ] F)) (v : V3) :
    (diracResolvent hγ hM * mulL 2 volume
        (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction *
          diracResolvent hγ hM).eSchattenNorm 2 =
      (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction *
        diracResolvent hγ hM).eSchattenNorm 2 := by
  refine le_antisymm (eSchattenNorm_two_diracResolvent_sandwich_compSubConst_le hγ hM A v) ?_
  have h := eSchattenNorm_two_diracResolvent_sandwich_compSubConst_le hγ hM
    (SchwartzMap.compSubConstCLM ℂ v A) (-v)
  rwa [SchwartzMap.compSubConstCLM_comp, add_neg_cancel, SchwartzMap.compSubConstCLM_zero,
    ContinuousLinearMap.id_apply] at h

omit [FiniteDimensional ℂ F] in
theorem norm_toBoundedContinuousFunction_compSubConst (A : 𝓢(V3, F →L[ℂ] F)) (v : V3) :
    ‖(SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction‖ =
      ‖A.toBoundedContinuousFunction‖ := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_)
  · simpa using A.toBoundedContinuousFunction.norm_coe_le_norm (x - v)
  · simpa using (SchwartzMap.compSubConstCLM ℂ v A).toBoundedContinuousFunction.norm_coe_le_norm
      (x + v)

omit [FiniteDimensional ℂ F] in
/-- **The constant is unchanged by every real translate of `A`** ([PR1] Theorem B). -/
theorem quarticTorusConst_compSubConst (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (A : 𝓢(V3, F →L[ℂ] F)) (D : ℝ) (v : V3) :
    quarticTorusConst hγ hM (SchwartzMap.compSubConstCLM ℂ v A) D =
      quarticTorusConst hγ hM A D := by
  unfold quarticTorusConst
  rw [norm_toBoundedContinuousFunction_compSubConst,
    eSchattenNorm_two_diracResolvent_sandwich_compSubConst]

/-- **The torus quartic response converges at the full exponential rate** ([PR1] Theorem B,
the second line of eq:response-fourth-errors): for `A` vanishing off the cube `[q, q + D]`,
`D ≥ 0`, and a box `c + [0, R)³` leaving a margin `⅛` around the cube, with `R ≥ D + 1`,
`|q₄^R(A) - q₄(A)| ≤ K e^{-M(R - D)}`, `K = quarticTorusConst hγ hM A D`. -/
theorem enorm_quarticTorusResponse_sub_le (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (A : 𝓢(V3, F →L[ℂ] F)) {q c : Fin 3 → ℝ} {D R : ℝ} (hD : 0 ≤ D) (hDR : D + 1 ≤ R)
    (hA : ∀ x, A x ≠ 0 → ∀ μ, q μ ≤ x μ ∧ x μ ≤ q μ + D)
    (hc : ∀ μ, c μ + 1 / 8 ≤ q μ ∧ q μ + D + 1 / 8 ≤ c μ + R) :
    ‖quarticTorusResponse hγ hM (by linarith : (0 : ℝ) < R) c A - quarticResponse hγ hM A‖ₑ ≤
      quarticTorusConst hγ hM A D * ENNReal.ofReal (rexp (-(M * (R - D)))) := by
  have aux : ∀ {a e e₀ ε β s W : ℝ≥0∞}, e = e₀ * ε → ε ≤ 1 →
      a * (e * β * s * (2 * (W * β) + e * β * s)) ≤
        a * (e₀ * β * s * (2 * (W * β) + e₀ * β * s)) * ε := by
    intro a e e₀ ε β s W he hε
    subst he
    have he₀ : e₀ * ε ≤ e₀ := mul_le_of_le_one_right' hε
    calc a * (e₀ * ε * β * s * (2 * (W * β) + e₀ * ε * β * s))
        ≤ a * (e₀ * ε * β * s * (2 * (W * β) + e₀ * β * s)) := by gcongr
      _ = _ := by ring
  have hR1 : 1 ≤ R := by linarith
  -- the cutoff: `χ = 1` on the cube, supported in its open `1/16`-neighbourhood
  set U : Set V3 := WithLp.ofLp ⁻¹' Set.univ.pi fun μ ↦ Ioo (q μ - 1 / 16) (q μ + D + 1 / 16)
    with hU
  set Q : Set V3 := WithLp.ofLp ⁻¹' Set.univ.pi fun μ ↦ Icc (q μ) (q μ + D) with hQ
  have hUo : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun μ _ ↦ isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
  have hQc : IsClosed Q :=
    (isClosed_set_pi fun μ _ ↦ isClosed_Icc).preimage (PiLp.continuous_ofLp 2 _)
  have hQU : Q ⊆ U := by
    intro x hx
    simp only [hQ, hU, Set.mem_preimage, Set.mem_univ_pi, mem_Icc, mem_Ioo] at hx ⊢
    exact fun μ ↦ ⟨by linarith [(hx μ).1], by linarith [(hx μ).2]⟩
  obtain ⟨χ, hχs, hχr, hχU, hχQ⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hUo hQc hQU
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x ↦ by
    obtain ⟨h0, h1⟩ := hχr ⟨x, rfl⟩
    exact abs_le.2 ⟨by linarith, h1⟩
  have hχU' : ∀ x, χ x ≠ 0 → ∀ μ, q μ - 1 / 16 < x μ ∧ x μ < q μ + D + 1 / 16 := by
    intro x hx
    have : x ∈ U := hχU ▸ hx
    simpa [hU] using this
  have hχk : HasCompactSupport χ := by
    refine HasCompactSupport.intro ((PiLp.homeomorph 2 fun _ : Fin 3 ↦ ℝ).isCompact_preimage.2
      (isCompact_univ_pi fun μ ↦ isCompact_Icc (a := q μ - 1 / 16) (b := q μ + D + 1 / 16))) ?_
    intro x hx
    by_contra h
    refine hx fun μ _ ↦ ?_
    exact ⟨(hχU' x h μ).1.le, (hχU' x h μ).2.le⟩
  have hχA : ∀ x, A x ≠ 0 → χ x = 1 := fun x hx ↦ by
    refine (hχQ x).1 ?_
    simp only [hQ, Set.mem_preimage, Set.mem_univ_pi, mem_Icc]
    exact hA x hx
  -- the box `K` of side `D + 1/8` holding the support of `χ`
  have hAbox : ∀ x ∉ boxIco c R, A x = 0 := by
    intro x hx
    by_contra h
    exact hx fun μ ↦ ⟨by linarith [(hA x h μ).1, (hc μ).1], by linarith [(hA x h μ).2, (hc μ).2]⟩
  have hχK : ∀ x, χ x ≠ 0 → x ∈ boxIco (fun μ ↦ q μ - 1 / 16) (D + 1 / 8) := fun x hx μ ↦
    ⟨(hχU' x hx μ).1.le, by linarith [(hχU' x hx μ).2]⟩
  have hKbox : boxIco (fun μ ↦ q μ - 1 / 16) (D + 1 / 8) ⊆ boxIco c R := fun x hx μ ↦
    ⟨by linarith [(hx μ).1, (hc μ).1], by linarith [(hx μ).2, (hc μ).2]⟩
  have hK : ∀ x ∈ boxIco (fun μ ↦ q μ - 1 / 16) (D + 1 / 8),
      ∀ y ∈ boxIco (fun μ ↦ q μ - 1 / 16) (D + 1 / 8), ∀ μ, |x μ - y μ| ≤ D + 1 / 8 :=
    fun x hx y hy μ ↦ abs_le.2 ⟨by linarith [(hx μ).1, (hy μ).2], by linarith [(hx μ).2, (hy μ).1]⟩
  have key := enorm_quarticTorusResponse_sub_le_of_cutoff hγ hM hR1 c A hAbox hχs hχk hχ1 hχA
    (measurableSet_boxIco _ _) (volume_boxIco_lt_top _ _).ne hχK hKbox hK (by linarith)
  refine key.trans (aux ?_ (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)))
  · have h0 : 0 ≤ √(finrank ℂ F) * cutoffKernelBound M R (D + 1 / 8) := by
      unfold cutoffKernelBound imageKernelConst
      have := pi_pos
      positivity
    rw [volume_boxIco, Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by unfold imageKernelConst; positivity)]
    congr 1
    unfold cutoffKernelBound
    rw [show -(M * (R - (D + 1 / 8))) = M / 8 + -(M * (R - D)) by ring, Real.exp_add]
    ring
  · have : 0 ≤ M * (R - D) := mul_nonneg hM.le (by linarith)
    linarith

/-- **The full exponential rate, real form** ([PR1] Theorem B, eq:response-fourth-errors):
for `A` vanishing off a cube of side `D ≥ 0` there is `C`, unchanged by every real translate
`A(· - v)` of `A` and uniform in the positions of the cube and of the box, with
`|q₄^R(A(· - v)) - q₄(A(· - v))| ≤ C e^{-M(R - D)}` for `R ≥ D + 1`. -/
theorem exists_norm_quarticTorusResponse_sub_le (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (A : 𝓢(V3, F →L[ℂ] F)) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C, ∀ (v : V3) (q c : Fin 3 → ℝ) (R : ℝ) (hR : 0 < R), D + 1 ≤ R →
      (∀ x, SchwartzMap.compSubConstCLM ℂ v A x ≠ 0 → ∀ μ, q μ ≤ x μ ∧ x μ ≤ q μ + D) →
      (∀ μ, c μ + 1 / 8 ≤ q μ ∧ q μ + D + 1 / 8 ≤ c μ + R) →
        ‖quarticTorusResponse hγ hM hR c (SchwartzMap.compSubConstCLM ℂ v A) -
            quarticResponse hγ hM (SchwartzMap.compSubConstCLM ℂ v A)‖ ≤
          C * rexp (-(M * (R - D))) := by
  refine ⟨(quarticTorusConst hγ hM A D).toReal, fun v q c R hR hDR hA hc ↦ ?_⟩
  have h := enorm_quarticTorusResponse_sub_le hγ hM _ hD hDR hA hc
  rw [quarticTorusConst_compSubConst, ← ENNReal.ofReal_toReal (quarticTorusConst_ne_top hγ hM A D),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

end MeasureTheory.Lp
