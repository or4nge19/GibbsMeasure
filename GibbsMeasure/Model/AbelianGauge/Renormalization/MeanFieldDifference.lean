/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionDisc
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensityAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PrimitiveRows

/-!
# The difference of the exact field maps along a complex disc

NLM1's `J_k = H_k(B + Z) - H_k(B)` at the exact operators (parameters `s'' = 1`): along the
complex disc of `Renormalization/ReconstructionDisc`, the link field `z_l e^{t c_l}` and the
averaging phases `ψ e^{t d}`, the field map `H_k = meanFieldC` is holomorphic in `t`
(`analyticOnNhd_meanFieldC_apply`) and its rows are at most `3 b (η 𝒮)`
(`isUnit_det_and_sum_norm_meanFieldC_le_of_closedBall`). The Cauchy step of
`Renormalization/PrimitiveRows` then bounds the rows of `H_k(t = 1) - H_k(t = 0)` by
`6 b (η 𝒮) / R` (`sum_norm_meanFieldC_sub_le_of_closedBall`), for a disc of radius `R > 1`.

## References

* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*,
  §5.3 (the bound of `J_k^#`).
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
  {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ)

/-- **The field map is analytic** in the connection data wherever the fine block operator
`blockedOperatorC` is invertible. -/
theorem analyticOnNhd_meanFieldC_apply {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ}
    {ψ : E → X → ℂˣ} (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) S)
    (hz0 : ∀ x ∈ S, ∀ l, z x l ≠ 0) (hψ : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) S)
    (hF : ∀ x ∈ S, (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x)).det ≠ 0)
    (a : (X × SignedPerm (Fin (n + 1))) × s) (c : B × s) :
    AnalyticOnNhd ℂ (fun x ↦ meanFieldC p γ w ρ β η b μ (z x) (ψ x) a c) S := by
  obtain ⟨-, hQ'⟩ := analyticOnNhd_blockAverageUnits_blockLiftUnits (s := s) (n := n) β hψ
  obtain ⟨hQ, -⟩ := analyticOnNhd_blockAverageUnits_blockLiftUnits (s := s) (n := n) β hψ
  have hR := analyticOnNhd_chamberDiracC_sum_apply p γ w ρ η μ hz hz0
  have hFe : ∀ i j, AnalyticOnNhd ℂ (fun x ↦ blockedOperatorC p γ w ρ β η b μ (z x) (ψ x) i j) S :=
    fun i j ↦ by
      simp only [blockedOperatorC, ChamberDirac.terminalFineMaps, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact (hR i j).add (analyticOnNhd_const.mul (analyticOnNhd_mul_apply hQ' hQ i j))
  have hFi : ∀ i j, AnalyticOnNhd ℂ (fun x ↦
      Ring.inverse (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x)) i j) S := fun i j ↦
    analyticOnNhd_ringInverse_apply hFe (fun x hx ↦
      (isUnit_iff_isUnit_det _).2 (Ne.isUnit (hF x hx))) i j
  simp only [meanFieldC, ChamberDirac.terminalFieldMaps, ChamberDirac.terminalPropagatorMaps,
    Matrix.smul_apply, smul_eq_mul, nonsing_inv_eq_ringInverse]
  exact analyticOnNhd_const.mul (analyticOnNhd_mul_apply hFi hQ' a c)

end Analytic

section Disc

variable
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ : ℝ) {B : Type*}
    [DecidableEq B] [Fintype B] (β : X → B) {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B → B → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hw : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {η R ε h b : ℝ}
    (hη : 0 < η)
    (hbal : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hR : 0 ≤ R)
    (hε : 0 ≤ ε) (hh : 0 ≤ h)
    (hhopExp : Real.exp (R * (η * ε)) * h ≤ 8) (hphase : R * ε ≤ 1 / 4)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ η * ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X → ℂˣ) {U : ℂ → X → ℂˣ}
    (hz0 : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1))‖ = 1)
    (hψ0 : ∀ v, ‖(ψ v : ℂ)‖ = 1)
    (d : X → ℂ) (hU : ∀ r v, (U r v : ℂ) = Complex.exp (r * d v))
    (hd : ∀ v, ‖d v‖ ≤ 3 / 2 * ε)
    {𝒮 : ℝ≥0} (hF : IsUnit (terminalFineMaps (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)) (η * b)).det)
    (hS : blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)) (η * b)) ≤ 𝒮)
    (hsmall : 146 * (R * ε) * (η * 𝒮) ≤ 1 / 2)

include hnbr hnbr6 hnbr6' hw1 hwd hw hwn hη hbal hR hε hh hhopExp hphase hb0 hb1
  hcε hhop hz0 hψ0 hU hd hF hS hsmall

/-- **The difference of the exact field maps along the disc** (NLM1's `J_k` at `s'' = 1`): on a
disc of radius `R > 1` with the hypotheses of `isUnit_det_and_sum_norm_meanFieldC_le_of_closedBall`
and a nowhere vanishing link field, the rows of `H_k(z e^{c}, ψ U 1) - H_k(z, ψ)` are at most
`6 b (η 𝒮) / R`. -/
theorem sum_norm_meanFieldC_sub_le_of_closedBall (hR1 : 1 < R) (hzl : ∀ l, z l ≠ 0)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ j, ‖(meanFieldC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (c l)) (ψ * U 1) -
      meanFieldC p γ w ρ β η b μ z ψ) a j‖ ≤ 2 * (3 * b * (η * 𝒮)) / R := by
  have hdisc (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :=
    isUnit_det_and_sum_norm_meanFieldC_le_of_closedBall p γ w ρ μ β hnbr hnbr6 hnbr6' hw1 hwd
      hw hwn hη hbal hR hε hh hhopExp hphase hb0 hb1 hcε hhop ψ hz0 hψ0 d hU hd hF hS hsmall
      (ball_subset_closedBall ht)
  have hU0 : U 0 = 1 := by
    funext x
    apply Units.ext
    simp [hU]
  have hzt : ∀ l, AnalyticOnNhd ℂ (fun t : ℂ ↦ z l * Complex.exp (t * c l)) (ball 0 R) :=
    fun l ↦ analyticOnNhd_const.mul (analyticOnNhd_id.mul analyticOnNhd_const).cexp
  have hψt : ∀ v, AnalyticOnNhd ℂ (fun t : ℂ ↦ (((ψ * U t) v : ℂˣ) : ℂ)) (ball 0 R) := fun v ↦ by
    simp only [Pi.mul_apply, Units.val_mul, hU]
    exact analyticOnNhd_const.mul (analyticOnNhd_id.mul analyticOnNhd_const).cexp
  have hd' := fun i j ↦ (analyticOnNhd_meanFieldC_apply p γ w ρ β η b μ hzt
    (fun t _ l ↦ mul_ne_zero (hzl l) (Complex.exp_ne_zero _)) hψt
    (fun t ht ↦ (hdisc t ht).1.ne_zero) i j).differentiableOn
  have h := Matrix.sum_norm_sub_apply_one_zero_le hR1 hd' (fun t ht ↦ (hdisc t ht).2) a
  simpa only [one_mul, zero_mul, Complex.exp_zero, mul_one, hU0, Units.val_one] using h

end Disc

end AffineSignedPerm
