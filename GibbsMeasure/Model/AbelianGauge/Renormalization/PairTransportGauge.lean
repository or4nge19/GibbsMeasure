/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PairTransport
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The transport of a short pair near a pure gauge

[RN1, §3.2]: if the complex connection `B` is within `κ` of the gradient `∇ν` of a real potential
on the links of the six coordinate-order paths from `c` to `c'` (of `ℓ¹` length `ℓ`), the gauged
transport `U_B(c, c') e^{i q ν(c)} e^{-i q ν(c')} = U_{B - ∇ν}(c, c')` is within `2 |q| ℓ κ` of
one. This is the phase hypothesis of the Hölder bounds of FBM1 Proposition 4.1 for the Hölder
rows of NLM1's `H_k^#` (`U = U_B`, `g_k = e^{i q ν_k}`).

* `LatticeGauge.Abelian.norm_complexExtend_contourSumₗ_le`: the complex contour average of a
  field bounded by `κ` on the links of its paths is at most `ℓ κ`.
* `norm_pairTransport_mul_circleExp_sub_one_le`: the gauged transport is within `2 |q| ℓ κ` of
  one when `|q| ℓ κ ≤ 1`.
* `cast_sum_natAbs_torusOffset`: the paths of a pair have length `d(c, c')`.
* `pairTransport_neg`: the transport of `-B` is the transport of `B` at the opposite charge (the
  phases `U_{-B}` of NLM1's barred Hölder rows `δ_{α,-B}`).
* `norm_pairTransport_le_three`: a pair at sup distance at most `s_c` has `|U_B| ≤ 3` when
  `|Im B| ≤ θ₁` and `|q| |ι| s_c θ₁ ≤ 1` (the long pairs of NLM1's `H_k^#`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.1 (`U_B`) and §3.2 (the transport bound and the gauge telescoping).
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace LatticeGauge.Abelian

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] [DecidableEq ι]

/-- **The complex contour average on the links of its paths**: if `‖D‖ ≤ κ` on the links of the
coordinate-order paths with offset `m`, then `‖τ_ℂ D‖ ≤ ℓ κ`, `ℓ = ∑ |m_ν|` the common length. -/
theorem norm_complexExtend_contourSumₗ_le (e : ι → X) (x : X) (m : ι → ℤ)
    {D : LatticeLink X ι → ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hD : ∀ w ∈ contourFamily m, ∀ l ∈ pathLinks e x w, ‖D l‖ ≤ κ) :
    ‖(contourSumₗ e x m).complexExtend D‖ ≤ (∑ ν, (m ν).natAbs : ℕ) * κ := by
  classical
  set P : LatticeLink X ι → Prop := fun l ↦ ∃ w ∈ contourFamily m, l ∈ pathLinks e x w with hP
  refine LinearMap.norm_complexExtend_le_of_abs_le _
    (fun j : {l // P l} ↦ LinearMap.proj (R := ℝ) (φ := fun _ : LatticeLink X ι ↦ ℝ) j.1)
    (fun B hB ↦ ?_) D (fun j ↦ ?_)
  · have hcongr : contourSumₗ e x m B = contourSumₗ e x m (fun l ↦ if P l then B l else 0) :=
      contourSumₗ_congr e x m fun w hw l hl ↦ by rw [ite_eq_left ⟨w, hw, hl⟩]
    rw [hcongr, ← Real.norm_eq_abs]
    refine norm_contourSumₗ_le e x m fun l ↦ ?_
    by_cases h : P l
    · rw [ite_eq_left h, Real.norm_eq_abs]
      exact hB ⟨l, h⟩
    · rw [ite_eq_right h, norm_zero]
      exact hκ
  · obtain ⟨w, hw, hl⟩ := j.2
    rw [LinearMap.complexExtend_apply, LinearMap.proj_apply, LinearMap.proj_apply,
      mul_comm Complex.I, Complex.re_add_im]
    exact hD w hw j.1 hl

end LatticeGauge.Abelian

namespace AbelianGauge.Extraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **The transport near a pure gauge** ([RN1, §3.2]): if `B` is within `κ` of the gradient
`∇ν` on the links of the six paths from `c` to `c'`, of `ℓ¹` length at most `ℓ`, and
`|q| ℓ κ ≤ 1`, then `|U_B(c, c') e^{i q ν(c)} e^{-i q ν(c')} - 1| ≤ 2 |q| ℓ κ`. -/
theorem norm_pairTransport_mul_circleExp_sub_one_le (q : ℝ) {B : LatticeLink (ι → ZMod m) ι → ℂ}
    (ν : (ι → ZMod m) → ℝ) {c c' : ι → ZMod m} {κ ℓ : ℝ} (hκ : 0 ≤ κ)
    (hB : ∀ w ∈ contourFamily (torusOffset c c'), ∀ l ∈ pathLinks (Pi.single · 1) c w,
      ‖B l - (gradient (Pi.single · (1 : ZMod m)) ν l : ℂ)‖ ≤ κ)
    (hℓ : (∑ μ, (torusOffset c c' μ).natAbs : ℕ) ≤ ℓ) (hsmall : |q| * ℓ * κ ≤ 1) :
    ‖pairTransport q B c c' * (Circle.exp (q * ν c) : ℂ) *
        starRingEnd ℂ (Circle.exp (q * ν c')) - 1‖ ≤ 2 * (|q| * ℓ * κ) := by
  have hgauge := pairTransport_of_eq_sub_gradient q ν (B := B)
    (B₁ := fun l ↦ B l - (gradient (Pi.single · (1 : ZMod m)) ν l : ℂ)) (c := c) (c' := c')
    fun _ _ _ _ ↦ rfl
  have hconj : starRingEnd ℂ (Complex.exp (↑(q * ν c') * Complex.I)) =
      Complex.exp (-(↑(q * ν c') * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hexp : pairTransport q B c c' * (Circle.exp (q * ν c) : ℂ) *
      starRingEnd ℂ (Circle.exp (q * ν c')) =
      pairTransport q (fun l ↦ B l - (gradient (Pi.single · (1 : ZMod m)) ν l : ℂ)) c c' := by
    rw [hgauge, Circle.coe_exp, Circle.coe_exp, hconj, mul_assoc, ← Complex.exp_add, mul_comm]
    congr 2
    push_cast
    ring
  rw [hexp, pairTransport]
  have hz : ‖Complex.I * q * (contourSumₗ (Pi.single · (1 : ZMod m)) c
      (torusOffset c c')).complexExtend
        (fun l ↦ B l - (gradient (Pi.single · (1 : ZMod m)) ν l : ℂ))‖ ≤ |q| * ℓ * κ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
    exact (norm_complexExtend_contourSumₗ_le _ c _ hκ hB).trans
      (mul_le_mul_of_nonneg_right hℓ hκ)
  exact (Complex.norm_exp_sub_one_le (hz.trans hsmall)).trans (by linarith)

omit [DecidableEq ι] in
/-- **The paths of a pair have length `d(c, c')`**: the `ℓ¹` length of the shortest offset is
the torus distance. -/
theorem cast_sum_natAbs_torusOffset (c c' : ι → ZMod m) :
    ((∑ μ, (torusOffset c c' μ).natAbs : ℕ) : ℝ) = torusDist c c' := by
  rw [← length_axialWord_toList, length_axialWord_torusOffset, torusDist_comm]

/-- **The transport of a long pair** (NLM1 §5.3, the long pairs of `H_k^#`): for a pair at sup
distance at most `s_c`, `|Im B| ≤ θ₁` and `|q| |ι| s_c θ₁ ≤ 1` give `|U_B(c, c')| ≤ e < 3`. -/
theorem norm_pairTransport_le_three {q : ℝ} {B : LatticeLink (ι → ZMod m) ι → ℂ} {θ₁ : ℝ}
    {sc : ℕ} (hθ₁ : 0 ≤ θ₁) (hB : ∀ l, |(B l).im| ≤ θ₁) {c c' : ι → ZMod m}
    (hcc' : ZMod.torusSupDist c c' ≤ sc) (hq : |q| * (Fintype.card ι * sc * θ₁) ≤ 1) :
    ‖pairTransport q B c c'‖ ≤ 3 := by
  have hnat : ∑ μ, (torusOffset c c' μ).natAbs ≤ Fintype.card ι * sc := by
    calc ∑ μ, (torusOffset c c' μ).natAbs ≤ ∑ _μ : ι, sc := Finset.sum_le_sum fun μ _ ↦ by
          rw [torusOffset, ← neg_sub, ZMod.natAbs_valMinAbs_neg]
          exact ZMod.torusSupDist_le_iff.1 hcc' μ
      _ = Fintype.card ι * sc := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine (norm_pairTransport_le (ℓ := Fintype.card ι * sc) hθ₁ hB (by exact_mod_cast hnat)).trans ?_
  exact (Real.exp_le_exp.2 (le_of_eq_of_le (by ring) hq)).trans Real.exp_one_lt_three.le

/-- **The transport of `-B`** is the transport at the opposite charge, `U_{-B} = U_B^{(-q)}`. -/
theorem pairTransport_neg (q : ℝ) (B : LatticeLink (ι → ZMod m) ι → ℂ) (c c' : ι → ZMod m) :
    pairTransport q (-B) c c' = pairTransport (-q) B c c' := by
  simp only [pairTransport, map_neg]
  push_cast
  ring_nf

end AbelianGauge.Extraction
