/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityLegs
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PrimitiveRows
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.RowSubstitutionNorm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ContourDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FiniteActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DiracPrimitiveContour

/-!
# The shifted families `G₂`, `G₃` of the first localization

NLM1 Proposition 5.4: the families
`G₂(s, X) = C_{r₂} 𝓔^r(X; A + t Z, 𝒞, ψ^# + t J_k^# Ψ)` and
`G₃(s, □) = C_{r₂} (-m') ⟨ψ̄ + t J̄ Ψ̄, ψ + t J Ψ⟩_□` are contour differences of an element `y(t)`
shifted by `ψ_j ↦ ψ_j + t ∑_k J_k^#(j, k) Ψ_k` on the activity legs `j` (`shiftRows`). On the
generators `FirstLeg ×ₗ Fin 2` of `ActivityLegs`, with the weights `h/2` on the activity legs and
`w₃ = C_T h_{k,1}` on the unit labels in the target and `h` in the source:

* `legWeight_shiftRows_condition`: the row condition `w'_j + R ∑_k |J^#(j, k)| w'_k ≤ w_j` of the
  shift on the activity legs, from `R |J^#|_{1,∞} w₃ ≤ ½ h_{k,2}` (`h_{k,2} ≤ h_{k,1}`).
* `weightedCoeffNorm_shift_sub_le_contourRadius₂'` (`G₂`): an integrand of norm at most
  `12 e^{1/4 - 7ε} a` on the disc of the repaired radius `r₂' = ½ e^{-3/4 + 7ε}`
  (`ContourRadii`, NLM1's `r₂ ≤ r₁` needs a charge condition) gives `48 e^{1 - 14ε} a`.
* `weightedCoeffNorm_shift_const_sub_le_contourRadius₂` (`G₃`): a `t`-independent element of norm
  at most `32 M³ e^{1/4 - 8ε}` (the mass form) gives `64 M³ e^{1 - 15ε}` at `r₂`.
* `weightedCoeffNorm_secondFirst_le`, `weightedCoeffNorm_thirdFirst_le`: the same on the
  generators of `ActivityLegs`, from the row bound `|J_k^#|_{1,∞} ≤ 16 C_w e^{3/4 - 9ε/2}` and
  `32 C_w C_T e^{3ε/2} ≤ 1` (NLM1's substitution condition, `contourRadius₂_mul_le_half`).

The row bound of `J_k^#` (the Hölder rows of the weakened mean field at complex connections) is the
input of these statements.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §5.2 (eq:rgnl-G2, eq:rgnl-G3) and §5.4
  (Proposition 5.4).
-/

@[expose] public section

noncomputable section

open Finset Matrix Metric ExteriorAlgebra

namespace AbelianGauge

variable {M : ℕ}

section Shift

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The contour bound of `G₂` at the repaired radius** (NLM1 Proposition 5.4): a holomorphic
integrand of norm at most `12 e^{1/4 - 7ε} a` on the disc `|t| < r₂'`, shifted on `U` by rows
satisfying the substitution condition at `r₂'`, gives the contour difference
`‖y(1; ψ + T Ψ) - y(0)‖ ≤ 48 e^{1 - 14ε} a`. -/
theorem weightedCoeffNorm_shift_sub_le_contourRadius₂' (U : Finset κ) (T Tb : Matrix κ κ ℂ)
    {w w' : κ ×ₗ Fin 2 → ℝ} (hw' : 0 ≤ w') {e ε a : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : (1 : ℝ) ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hT : ∀ j ∈ U, w' (toLex (j, 0)) + contourRadius₂' e ε * ∑ k, ‖T j k‖ * w' (toLex (k, 0)) ≤
      w (toLex (j, 0)))
    (hTb : ∀ j ∈ U, w' (toLex (j, 1)) + contourRadius₂' e ε * ∑ k, ‖Tb j k‖ * w' (toLex (k, 1)) ≤
      w (toLex (j, 1)))
    (hU : ∀ j ∉ U, ∀ c, w' (toLex (j, c)) ≤ w (toLex (j, c)))
    {y : ℂ → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hy : ∀ S, DifferentiableOn ℂ
      (fun t ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (y t) S)
        (ball 0 (contourRadius₂' e ε)))
    (hK : ∀ t ∈ ball (0 : ℂ) (contourRadius₂' e ε),
      weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w (y t) ≤ 12 * e ^ (1 / 4 - 7 * ε) * a) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w'
        (map (pairMap (shiftRows U T) (shiftRows U Tb)) (y 1) - y 0) ≤
      48 * e ^ (1 - 14 * ε) * a := by
  obtain ⟨h44, -, -, -⟩ := contourRadius₂'_le he he1 hε hε' hM hsmall
  refine (weightedCoeffNorm_map_pairMap_shiftRows_sub_le U T Tb hw' (by linarith) hT hTb hU hy
    hK).trans (le_of_eq ?_)
  unfold contourRadius₂'
  have e1 : e ^ (1 - 14 * ε) = (e ^ (-3 / 4 + 7 * ε))⁻¹ * e ^ (1 / 4 - 7 * ε) := by
    rw [← Real.rpow_neg he.le, ← Real.rpow_add he]; ring_nf
  rw [e1]
  have hq : 0 < e ^ (-3 / 4 + 7 * ε) := Real.rpow_pos_of_pos he _
  field_simp
  ring

/-- **The contour bound of `G₃`** (NLM1 Proposition 5.4): a `t`-independent element (the mass
form) of norm at most `32 M³ e^{1/4 - 8ε}`, shifted on `U` by rows satisfying the substitution
condition at `r₂`, gives `‖y(ψ + T Ψ) - y‖ ≤ 64 M³ e^{1 - 15ε}`. -/
theorem weightedCoeffNorm_shift_const_sub_le_contourRadius₂ (U : Finset κ) (T Tb : Matrix κ κ ℂ)
    {w w' : κ ×ₗ Fin 2 → ℝ} (hw' : 0 ≤ w') {e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : (1 : ℝ) ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hT : ∀ j ∈ U, w' (toLex (j, 0)) + contourRadius₂ e ε * ∑ k, ‖T j k‖ * w' (toLex (k, 0)) ≤
      w (toLex (j, 0)))
    (hTb : ∀ j ∈ U, w' (toLex (j, 1)) + contourRadius₂ e ε * ∑ k, ‖Tb j k‖ * w' (toLex (k, 1)) ≤
      w (toLex (j, 1)))
    (hU : ∀ j ∉ U, ∀ c, w' (toLex (j, c)) ≤ w (toLex (j, c)))
    (y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    (hK : weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w y ≤ 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w'
        (map (pairMap (shiftRows U T) (shiftRows U Tb)) y - y) ≤
      64 * M ^ 3 * e ^ (1 - 15 * ε) := by
  obtain ⟨h88, h42, -, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  have hr : 1 < contourRadius₂ e ε := by linarith
  refine (weightedCoeffNorm_map_pairMap_shiftRows_sub_le U T Tb hw' hr hT hTb hU
    (y := fun _ ↦ y) (fun S ↦ differentiableOn_const _) (fun _ _ ↦ hK)).trans (le_of_eq ?_)
  unfold contourRadius₂
  have e1 : e ^ (1 - 15 * ε) = (e ^ (-3 / 4 + 7 * ε))⁻¹ * e ^ (1 / 4 - 8 * ε) := by
    rw [← Real.rpow_neg he.le, ← Real.rpow_add he]; ring_nf
  rw [e1]
  have hq : 0 < e ^ (-3 / 4 + 7 * ε) := Real.rpow_pos_of_pos he _
  field_simp
  ring

end Shift

section Legs

open Extraction

variable {N sc : ℕ} [NeZero N] {s B₁ : Type*} [Fintype s] [Fintype B₁]

/-- **The activity legs** among the first-localization legs: the right summand. -/
def activityLegSet : Finset (FirstLeg N sc s B₁) := univ.filter fun j ↦ j.isRight

omit [NeZero N] [Fintype s] [Fintype B₁] in
theorem legWeight_toLex (w₃ h₁ h₂ : ℝ) (j : FirstLeg N sc s B₁) (c : Fin 2) :
    legWeight w₃ h₁ h₂ (toLex (j, c)) =
      Sum.elim (fun _ ↦ w₃) (Sum.elim (fun _ ↦ h₁) fun _ ↦ h₂) j :=
  rfl

/-- **The substitution condition on the activity legs** (NLM1, proof of Proposition 5.4): if the
shift has columns only at unit labels, rows at most `J`, and `R J w₃ ≤ ½ h_{k,2}` with
`h_{k,2} ≤ h_{k,1}`, then on every activity leg `j`, `h_j / 2 + R ∑_k |T(j, k)| w'_k ≤ h_j` for
the weights `w' = (w₃; h/2)` and `w = (w₃; h)`, and off the activity legs `w' ≤ w`. -/
theorem legWeight_shiftRows_condition (T : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ)
    {w₃ h₁ h₂ R J : ℝ} (hR : 0 ≤ R) (hw₃ : 0 ≤ w₃) (h₂₁ : h₂ ≤ h₁)
    (hcol : ∀ j k, T j k ≠ 0 → k.isLeft) (hJ : ∀ j, ∑ k, ‖T j k‖ ≤ J)
    (hRJ : R * J * w₃ ≤ 1 / 2 * h₂) (c : Fin 2) :
    (∀ j ∈ (activityLegSet : Finset (FirstLeg N sc s B₁)),
      legWeight w₃ (h₁ / 2) (h₂ / 2) (toLex (j, c)) +
      R * ∑ k, ‖T j k‖ * legWeight w₃ (h₁ / 2) (h₂ / 2) (toLex (k, c)) ≤
        legWeight w₃ h₁ h₂ (toLex (j, c))) ∧
    ∀ j : FirstLeg N sc s B₁, j ∉ activityLegSet → legWeight w₃ (h₁ / 2) (h₂ / 2) (toLex (j, c)) ≤
      legWeight w₃ h₁ h₂ (toLex (j, c)) := by
  have hsum : ∀ j, ∑ k, ‖T j k‖ * legWeight w₃ (h₁ / 2) (h₂ / 2) (toLex (k, c)) =
      w₃ * ∑ k, ‖T j k‖ := fun j ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases h0 : T j k = 0
    · simp [h0]
    · obtain ⟨b, rfl⟩ := Sum.isLeft_iff.1 (hcol j k h0)
      rw [legWeight_toLex]
      simp only [Sum.elim_inl]
      ring
  have hRw : R * (w₃ * J) ≤ 1 / 2 * h₂ := by linarith [hRJ]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hj' : j.isRight := (mem_filter.1 hj).2
    rw [hsum j]
    have hb : R * (w₃ * ∑ k, ‖T j k‖) ≤ 1 / 2 * h₂ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJ j) hw₃) hR).trans hRw
    obtain ⟨ℓ, rfl⟩ := Sum.isRight_iff.1 hj'
    rcases ℓ with ξ | ζ
    · simp only [legWeight_toLex, Sum.elim_inr, Sum.elim_inl]
      linarith
    · simp only [legWeight_toLex, Sum.elim_inr]
      linarith
  · have hl : j.isLeft := by
      by_contra h
      exact hj (mem_filter.2 ⟨mem_univ _, by simpa using h⟩)
    obtain ⟨b, rfl⟩ := Sum.isLeft_iff.1 hl
    simp [legWeight_toLex]

end Legs

section Concrete

open Extraction

variable {N sc : ℕ} [NeZero N] {s B₁ : Type*} [Fintype s] [Fintype B₁]
  [LinearOrder (FirstLeg N sc s B₁)]

/-- **NLM1's bound on `G₂`** (Proposition 5.4, at the repaired radius `r₂'`): on the generators of
the first localization, with `Ψ` of weight `w₃ = C_T h_{k,1}` and the activity legs of weight
`h/2` in the target and `h` in the source (`h_{k,1} = e^{-1/4}`, `h_{k,2} = e^{-1/4 + ε}`), a shift
`ψ_j ↦ ψ_j + J^#(j, ·) Ψ` with columns at unit labels and rows at most
`16 C_w e^{3/4 - 9ε/2}` under `32 C_w C_T e^{3ε/2} ≤ 1`, and an integrand of norm at most
`12 e^{1/4 - 7ε} a` on `|t| < r₂'`, the contour difference is at most `48 e^{1 - 14ε} a`. -/
theorem weightedCoeffNorm_secondFirst_le (T Tb : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ)
    {e ε Cw CT a : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hM : (1 : ℝ) ≤ M) (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) (hCw : 0 ≤ Cw) (hCT : 0 ≤ CT)
    (hcol : ∀ j k, T j k ≠ 0 → k.isLeft) (hcolb : ∀ j k, Tb j k ≠ 0 → k.isLeft)
    (hJ : ∀ j, ∑ k, ‖T j k‖ ≤ 16 * Cw * e ^ (3 / 4 - 9 * ε / 2))
    (hJb : ∀ j, ∑ k, ‖Tb j k‖ ≤ 16 * Cw * e ^ (3 / 4 - 9 * ε / 2))
    (hsJ : 32 * Cw * CT * e ^ (3 * ε / 2) ≤ 1)
    {y : ℂ → ExteriorAlgebra ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hy : ∀ S, DifferentiableOn ℂ
      (fun t ↦ (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr (y t) S)
        (ball 0 (contourRadius₂' e ε)))
    (hK : ∀ t ∈ ball (0 : ℂ) (contourRadius₂' e ε),
      weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y t) ≤
        12 * e ^ (1 / 4 - 7 * ε) * a) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
        (map (pairMap (shiftRows activityLegSet T) (shiftRows activityLegSet Tb)) (y 1) - y 0) ≤
      48 * e ^ (1 - 14 * ε) * a := by
  obtain ⟨-, -, hr₂, -⟩ := contourRadius₂'_le he he1 hε hε' hM hsmall
  have hw₃ : 0 ≤ CT * e ^ (-1 / 4 : ℝ) := mul_nonneg hCT (Real.rpow_pos_of_pos he _).le
  have hJ0 : 0 ≤ 16 * Cw * e ^ (3 / 4 - 9 * ε / 2) := by
    have := (Real.rpow_pos_of_pos he (3 / 4 - 9 * ε / 2)).le
    positivity
  have hr0 : 0 ≤ contourRadius₂' e ε := by unfold contourRadius₂'; positivity
  have hRJ : contourRadius₂' e ε * (16 * Cw * e ^ (3 / 4 - 9 * ε / 2)) *
      (CT * e ^ (-1 / 4 : ℝ)) ≤ 1 / 2 * e ^ (-1 / 4 + ε) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr₂ hJ0) hw₃).trans
      (contourRadius₂_mul_le_half he hCT le_rfl hsJ)
  have h₂₁ : e ^ (-1 / 4 + ε) ≤ e ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)
  have hc0 := legWeight_shiftRows_condition T hr0 hw₃ h₂₁ hcol hJ hRJ 0
  have hc1 := legWeight_shiftRows_condition Tb hr0 hw₃ h₂₁ hcolb hJb hRJ 1
  refine weightedCoeffNorm_shift_sub_le_contourRadius₂' activityLegSet T Tb
    (legWeight_nonneg hw₃ (by positivity) (by positivity)) he he1 hε hε' hM hsmall hc0.1 hc1.1
    (fun j hj c ↦ ?_) hy hK
  fin_cases c
  · exact hc0.2 j hj
  · exact hc1.2 j hj

/-- **NLM1's bound on `G₃`** (Proposition 5.4, at `r₂`): on the generators of the first
localization, a `t`-independent element (the mass form `-m' ⟨ψ̄, ψ⟩_□`) of norm at most
`32 M³ e^{1/4 - 8ε}`, shifted as in `weightedCoeffNorm_secondFirst_le`, has contour difference at
most `64 M³ e^{1 - 15ε}`. -/
theorem weightedCoeffNorm_thirdFirst_le (T Tb : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ)
    {e ε Cw CT : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hM : (1 : ℝ) ≤ M) (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) (hCT : 0 ≤ CT)
    (hcol : ∀ j k, T j k ≠ 0 → k.isLeft) (hcolb : ∀ j k, Tb j k ≠ 0 → k.isLeft)
    (hJ : ∀ j, ∑ k, ‖T j k‖ ≤ 16 * Cw * e ^ (3 / 4 - 9 * ε / 2))
    (hJb : ∀ j, ∑ k, ‖Tb j k‖ ≤ 16 * Cw * e ^ (3 / 4 - 9 * ε / 2))
    (hsJ : 32 * Cw * CT * e ^ (3 * ε / 2) ≤ 1)
    (y : ExteriorAlgebra ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ))
    (hK : weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) y ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
        (map (pairMap (shiftRows activityLegSet T) (shiftRows activityLegSet Tb)) y - y) ≤
      64 * M ^ 3 * e ^ (1 - 15 * ε) := by
  have hw₃ : 0 ≤ CT * e ^ (-1 / 4 : ℝ) := mul_nonneg hCT (Real.rpow_pos_of_pos he _).le
  have hr0 : 0 ≤ contourRadius₂ e ε := (Real.rpow_pos_of_pos he _).le
  have hRJ := contourRadius₂_mul_le_half he hCT (le_refl (16 * Cw * e ^ (3 / 4 - 9 * ε / 2))) hsJ
  have h₂₁ : e ^ (-1 / 4 + ε) ≤ e ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)
  have hc0 := legWeight_shiftRows_condition T hr0 hw₃ h₂₁ hcol hJ hRJ 0
  have hc1 := legWeight_shiftRows_condition Tb hr0 hw₃ h₂₁ hcolb hJb hRJ 1
  refine weightedCoeffNorm_shift_const_sub_le_contourRadius₂ activityLegSet T Tb
    (legWeight_nonneg hw₃ (by positivity) (by positivity)) he he1 hε hε' hM hsmall hc0.1 hc1.1
    (fun j hj c ↦ ?_) y hK
  fin_cases c
  · exact hc0.2 j hj
  · exact hc1.2 j hj

end Concrete

section Contour

open Extraction LatticeGauge LatticeGauge.Abelian

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] {s B₁ : Type*} [Fintype s] [Fintype B₁]
  [LinearOrder (FirstLeg (n * Nc) sc s B₁)]

/-- **NLM1's `G₂` on the activity along the contour** (Proposition 5.4 with Proposition 5.1): for
`A ∈ R̃_k^-`, `𝒞 ∈ 𝔛_k` and the weakened photon field `Z` (`|Z|_* ≤ ½ e^{-ε/2}`), an activity
family `E` analytic on an open `U` containing the connection domain, of activity norm at most
`12 e^{1/4 - 7ε}` in the weights `(w₃; h)` (NLM1's `‖𝓔^r‖ ≤ 2 ‖𝓔‖ ≤ 12 e^{1/4 - 7ε}`), and a
shift by `J^#` as in `weightedCoeffNorm_secondFirst_le`, the contour difference
`G₂(X) = E(X; A + Z, 𝒞; ψ^# + J^# Ψ) - E(X; A, 𝒞)` has norm at most
`48 e^{1 - 14ε} e^{-κ d(X)}` in the weights `(w₃; h/2)`. The connections `A + t Z`, `|t| < r₂'`,
lie in the domain by `contourDomain_mem` (`r₂' ≤ r₁`). -/
theorem weightedCoeffNorm_secondFirst_activity_le
    (T Tb : Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ)
    {e ε Cw CT κ R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hM : (1 : ℝ) ≤ M) (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) (hCw : 0 ≤ Cw) (hCT : 0 ≤ CT)
    (hcol : ∀ j k, T j k ≠ 0 → k.isLeft) (hcolb : ∀ j k, Tb j k ≠ 0 → k.isLeft)
    (hJ : ∀ j, ∑ k, ‖T j k‖ ≤ 16 * Cw * e ^ (3 / 4 - 9 * ε / 2))
    (hJb : ∀ j, ∑ k, ‖Tb j k‖ ≤ 16 * Cw * e ^ (3 / 4 - 9 * ε / 2))
    (hsJ : 32 * Cw * CT * e ^ (3 * ε / 2) ≤ 1) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    {A C Z : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hC : C ∈ differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hZ : IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
      Z)
    {U : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E) {d : Finset (Fin 3 → ZMod K) → ℝ}
    (hnorm : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κ d (connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)))
    (X : Finset (Fin 3 → ZMod K)) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
        (map (pairMap (shiftRows activityLegSet T) (shiftRows activityLegSet Tb))
          (E X (A + (1 : ℂ) • Z, C)) - E X (A + (0 : ℂ) • Z, C)) ≤
      48 * e ^ (1 - 14 * ε) * Real.exp (-κ * d X) := by
  obtain ⟨-, hr₂₁, -, -⟩ := contourRadius₂'_le he he1 hε hε' hM hsmall
  have hmem : Set.MapsTo (fun t : ℂ ↦ (A + t • Z, C)) (ball (0 : ℂ) (contourRadius₂' e ε))
      (connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) := fun t ht ↦
    (contourDomain_mem he he1 hε hcharge hA hC hZ
      (((mem_ball_zero_iff.1 ht).le).trans hr₂₁)).1
  have hζ : DifferentiableOn ℂ (fun t : ℂ ↦ (A + t • Z, C)) (ball 0 (contourRadius₂' e ε)) :=
    (((differentiable_const A).add (differentiable_id.smul_const Z)).prodMk
      (differentiable_const C)).differentiableOn
  exact weightedCoeffNorm_secondFirst_le T Tb he he1 hε hε' hM hsmall hCw hCT hcol hcolb hJ hJb
    hsJ (y := fun t ↦ E X (A + t • Z, C))
    (fun S ↦ hE.differentiableOn_repr_comp hζ (hmem.mono_right hdomU) X S)
    (fun t ht ↦ weightedCoeffNorm_comp_le_of_activityNorm_le (by positivity) hnorm hmem X ht)

end Contour

section MassForm

open Extraction LatticeGauge

variable {sc K : ℕ} {s B₁ : Type*} [Fintype s] [DecidableEq s] [Fintype B₁]

/-- **The ordinary generators** `ψ(x, β)` (`c = 0`) and `ψ̄(x, β)` (`c = 1`) among the generators
of the first localization. -/
def ordinaryGen (N sc : ℕ) (s B₁ : Type*) (c : Fin 2) (a : ChamberSite N × s) :
    FirstLeg N sc s B₁ ×ₗ Fin 2 :=
  toLex (Sum.inr (Sum.inl a), c)

/-- **The mass form on one cube** (NLM1, proof of Proposition 5.4: `‖⟨ψ̄, ψ⟩_□‖_h = 4 M³ h_{k,1}²`):
on the fine torus `(ℤ/s_c K)³` with cubes of side `s_c` and site measure `ν`, the mass form
`m ⟨ψ̄, ψ⟩_□` has weighted norm at most `|m| ν 48 s_c³ h_{k,1}² |s|` (`48 s_c³` chamber sites over
the cube; with `ν = η³/48`, `s_c = M/η` this is `|m| M³ h² |s|`). -/
theorem weightedCoeffNorm_massForm_le [LinearOrder (FirstLeg (sc * K) sc s B₁)]
    [NeZero (sc * K)] {w₃ h₁ h₂ : ℝ} (hw₃ : 0 ≤ w₃) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) {ν : ℝ}
    (hν : 0 ≤ ν) (m : ℂ) (c : Fin 3 → ZMod K) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (sc * K) sc s B₁ ×ₗ Fin 2)) (legWeight w₃ h₁ h₂)
        (m • diagBilin (fun x : ChamberSite (sc * K) ↦ cubeIndex sc K x.1)
          (ordinaryGen (sc * K) sc s B₁ 0) (ordinaryGen (sc * K) sc s B₁ 1) ν 1 {c}) ≤
      ‖m‖ * (ν * (48 * sc ^ 3) * h₁ ^ 2 * Fintype.card s) := by
  have h := weightedCoeffNorm_localInteraction_le (C := Fin 3 → ZMod K)
    (cube := fun x : ChamberSite (sc * K) ↦ cubeIndex sc K x.1)
    (ψ := ordinaryGen (sc * K) sc s B₁ 0) (ψb := ordinaryGen (sc * K) sc s B₁ 1)
    (legWeight_nonneg hw₃ hh₁ hh₂) (h := h₁) (fun _ ↦ rfl) (fun _ ↦ rfl) hν m 0 {c}
  simp only [localInteraction, Pi.zero_apply, card_singleton, ↓reduceIte, zero_sub,
    weightedCoeffNorm_neg, weightedCoeffNorm_zero, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have e : sitesOver (fun x : ChamberSite (sc * K) ↦ cubeIndex sc K x.1) {c} =
      (univ.filter fun y : Fin 3 → ZMod (sc * K) ↦ cubeIndex sc K y = c) ×ˢ
        (univ : Finset (SignedPerm (Fin 3))) := by
    ext ⟨y, g⟩
    simp [sitesOver]
  have h1 := card_filter_cubeIndex_eq_le (ι := Fin 3) (Mc := sc) (K := K) c
  rw [Fintype.card_fin] at h1
  have h2 : Fintype.card (SignedPerm (Fin 3)) = 48 := by
    rw [← Nat.card_eq_fintype_card, SignedPerm.card, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have hv : polymerVolume (fun x : ChamberSite (sc * K) ↦ cubeIndex sc K x.1) ν {c} ≤
      ν * (48 * sc ^ 3) := by
    rw [polymerVolume, e, card_product, card_univ, h2]
    refine mul_le_mul_of_nonneg_left ?_ hν
    have h1' : ((#(univ.filter fun y : Fin 3 → ZMod (sc * K) ↦ cubeIndex sc K y = c) : ℕ) : ℝ) ≤
        (sc : ℝ) ^ 3 := by exact_mod_cast h1
    push_cast
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
    (Nat.cast_nonneg _)

end MassForm

section Inputs

open Extraction LatticeGauge

/-- **NLM1's mass input of `G₃`** (proof of Proposition 5.4: `|m'| ≤ 8 e^{3/4 - 8ε}` and
`‖⟨ψ̄, ψ⟩_□‖_h = 4 M³ h_{k,1}²`): with `ν · 48 s_c³ = M³` (`ν = η³/48`, `s_c = M/η`) and at most
four spins, `‖m' ⟨ψ̄, ψ⟩_□‖ ≤ 32 M³ e^{1/4 - 8ε}` in the weights of the first localization. -/
theorem weightedCoeffNorm_massForm_le_thirdInput {sc K : ℕ} {s B₁ : Type*} [Fintype s]
    [DecidableEq s] [Fintype B₁] [LinearOrder (FirstLeg (sc * K) sc s B₁)] [NeZero (sc * K)]
    {e ε CT ν : ℝ} (he : 0 < e) (hCT : 0 ≤ CT) (hν : 0 ≤ ν) (hvol : ν * (48 * sc ^ 3) = M ^ 3)
    (hs4 : Fintype.card s ≤ 4) {m : ℂ} (hm : ‖m‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    (c : Fin 3 → ZMod K) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (sc * K) sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
        (m • diagBilin (fun x : ChamberSite (sc * K) ↦ cubeIndex sc K x.1)
          (ordinaryGen (sc * K) sc s B₁ 0) (ordinaryGen (sc * K) sc s B₁ 1) ν 1 {c}) ≤
      32 * M ^ 3 * e ^ (1 / 4 - 8 * ε) := by
  have h := weightedCoeffNorm_massForm_le (sc := sc) (K := K) (s := s) (B₁ := B₁)
    (w₃ := CT * e ^ (-1 / 4 : ℝ)) (h₁ := e ^ (-1 / 4 : ℝ)) (h₂ := e ^ (-1 / 4 + ε))
    (mul_nonneg hCT (Real.rpow_pos_of_pos he _).le) (Real.rpow_pos_of_pos he _).le
    (Real.rpow_pos_of_pos he _).le hν m c
  rw [hvol] at h
  refine h.trans ?_
  have hsq : (e ^ (-1 / 4 : ℝ)) ^ 2 = e ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
  have hexp : e ^ (3 / 4 - 8 * ε) * e ^ (-1 / 2 : ℝ) = e ^ (1 / 4 - 8 * ε) := by
    rw [← Real.rpow_add he]; ring_nf
  have hM3 : (0 : ℝ) ≤ M ^ 3 := by rw [← hvol]; positivity
  have hs : (Fintype.card s : ℝ) ≤ 4 := by exact_mod_cast hs4
  have hp : 0 ≤ e ^ (-1 / 2 : ℝ) := (Real.rpow_pos_of_pos he _).le
  rw [hsq]
  calc ‖m‖ * (M ^ 3 * e ^ (-1 / 2 : ℝ) * Fintype.card s)
      ≤ 8 * e ^ (3 / 4 - 8 * ε) * (M ^ 3 * e ^ (-1 / 2 : ℝ) * 4) :=
        mul_le_mul hm (mul_le_mul_of_nonneg_left hs (mul_nonneg hM3 hp)) (by positivity)
          (by have := (Real.rpow_pos_of_pos he (3 / 4 - 8 * ε)).le; positivity)
    _ = 32 * M ^ 3 * (e ^ (3 / 4 - 8 * ε) * e ^ (-1 / 2 : ℝ)) := by ring
    _ = 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε) := by rw [hexp]

theorem ordinaryGen_injective {N sc : ℕ} {s B₁ : Type*} (c : Fin 2) :
    Function.Injective (ordinaryGen N sc s B₁ c) := fun a b h ↦ by
  simpa [ordinaryGen] using h

theorem ordinaryGen_one_ne_zero {N sc : ℕ} {s B₁ : Type*} (a b : ChamberSite N × s) :
    ordinaryGen N sc s B₁ 1 a ≠ ordinaryGen N sc s B₁ 0 b := fun h ↦ by
  simp [ordinaryGen] at h

/-- **NLM1's activity input of `G₂`** (proof of Proposition 5.4,
`‖𝓔^r(X)‖_h ≤ 2 ‖𝓔‖_k^x e^{-κ d(X)} ≤ 12 e^{1/4 - 7ε} e^{-κ d(X)}`): on the generators of the
first localization, the normalized remainder of an activity of norm at most `6 e^{1/4 - 7ε}` has
norm at most `12 e^{1/4 - 7ε}` (`activityNorm_remainderFamily_le`, the zero connection in the
domain). -/
theorem activityNorm_remainderFamily_le_secondInput {N sc : ℕ} [NeZero N] {s B₁ C D : Type*}
    [Fintype s] [Fintype B₁] [DecidableEq C] [LinearOrder (FirstLeg N sc s B₁)]
    (cube : ChamberSite N → C) {w₃ h₁ h₂ : ℝ} (hw₃ : 0 ≤ w₃) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    {𝒮 : Finset (Finset C)} {ν : ℝ} (hν : 0 < ν) (σ : Finset C → ChamberSite N → ℂ)
    (hσ : ∀ X v, ‖σ X v‖ = 1) (hne : ∀ X ∈ 𝒮, (sitesOver cube X).Nonempty) {κ : ℝ}
    (d : Finset C → ℝ) {dom : Set D} {ζ₀ : D} (hζ₀ : ζ₀ ∈ dom)
    (E : Finset C → D → ExteriorAlgebra ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ)) {e ε : ℝ}
    (hE : activityNorm (legWeight w₃ h₁ h₂) κ d dom E ≤ ENNReal.ofReal (6 * e ^ (1 / 4 - 7 * ε))) :
    activityNorm (legWeight w₃ h₁ h₂) κ d dom
        (remainderFamily cube (ordinaryGen N sc s B₁ 0) (ordinaryGen N sc s B₁ 1) 𝒮 ν σ ζ₀ E) ≤
      ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) := by
  refine (activityNorm_remainderFamily_le (ordinaryGen_injective 0) (ordinaryGen_injective 1)
    ordinaryGen_one_ne_zero (legWeight_nonneg hw₃ hh₁ hh₂) (h := h₁) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hν σ hσ hne d hζ₀ E).trans ?_
  calc 2 * activityNorm (legWeight w₃ h₁ h₂) κ d dom E
      ≤ 2 * ENNReal.ofReal (6 * e ^ (1 / 4 - 7 * ε)) := by gcongr
    _ = ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) := by
        rw [show (12 : ℝ) * e ^ (1 / 4 - 7 * ε) = 2 * (6 * e ^ (1 / 4 - 7 * ε)) by ring,
          ENNReal.ofReal_mul (by norm_num)]
        simp

end Inputs

end AbelianGauge
