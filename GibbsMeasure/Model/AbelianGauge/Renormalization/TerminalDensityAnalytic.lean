/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity
public import GibbsMeasure.Model.AbelianGauge.TerminalLogarithm
public import GibbsMeasure.Mathlib.Analysis.Matrix.AnalyticEntries
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianAnalyticOn
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCovarianceNorm

/-!
# Analyticity of the terminal density and its logarithm

RRM1 Propositions 6.1 and 7.1 on the terminal density `Y_*` of `Model/AbelianGauge/Renormalization/
TerminalDensity` (`AffineSignedPerm.terminalDensity`): for connection data `z(x)`, `ψ(x)`, an
external scalar `𝔓(x)` and an even interaction `V(x)` analytic in the probe parameters `x` on a
ball of a complex normed space (a polydisc of `ℂ^{𝒞_*}` in the sup norm),

* `AffineSignedPerm.analyticOnNhd_coarseOperatorC_apply`: the entries of the coarse block
  operator `D_k(B) = b - b² Q F_∞⁻¹ Q♯` are analytic wherever the fine block operator is
  invertible (`Matrix.analyticOnNhd_ringInverse_apply`);
* `AffineSignedPerm.analyticOnNhd_terminalDensity`: `Y_*` is analytic
  (`ExteriorAlgebra.analyticOnNhd_berezinDensity`; FBM1/RRM1: "Berezin integration is coefficient
  extraction [...] Thus `Z_in` is analytic");
* `AffineSignedPerm.exists_log_terminalDensity_ratio` (RRM1 Proposition 6.1, last assertions): the
  normalized terminal ratio `R(x) = Y_*(x) / Y_*(x₀)` is analytic and nonvanishing on the ball,
  `R(x₀) = 1`, and it has a unique continuous logarithm vanishing at `x₀`, which is analytic.
  The factor `f = Z / det D_k(B)` of the Berezin integral `Z = ∫ e^{-⟨Ψ̄, D_k(B) Ψ⟩} e^V` obeys
  `|f - 1| ≤ e^{‖V‖_w} - 1` (`WeightedEven.norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le`
  with the reference `D_k(B)` itself), below `1` when `‖V‖_w < log 2`: RRM1's crude Gaussian
  bound (interacting-crude-Gaussian), with the covariance row sums of `D_k(B)⁻¹` bounded by the
  unbarred weights; then `AbelianGauge.TerminalLog.exists_log_terminalRatio` applies with
  `𝔓 = ext - ext(x₀)` and `δ = det D_k(B)`;
* `AffineSignedPerm.norm_log_terminalDensity_ratio_sub_le` (RRM1 Proposition 7.1, the one-cell
  error): for the logarithm `G` of the ratio and a continuous logarithm `g^θ` of the determinant
  ratio `det D_k(B(x)) / det D_k(B(x₀))` vanishing at `x₀`, if `e^{‖V‖_w} - 1 ≤ ε ≤ 1/2` then
  `|G - (𝔓 + g⁰)| ≤ |g^θ - g⁰| + 3 ε` for every `g⁰`
  (`AbelianGauge.TerminalLog.norm_log_terminalRatio_sub_le`).

The analyticity of the interaction `V` in the probe parameters (the activities of the flow and
the substitutions `H_*^♯(A + C)`) and of the connection data are hypotheses on the data; RRM1
derives them from CV1 and the two-field domain.

## References

* RRM1: *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §6,
  Propositions 6.1 (`prop:interacting-factor`) and 7.1 (`prop:interacting-one-cell`).
* [TP1] *Terminal measure and pressure*, §3.2 (`eq:term-Y-density`).
-/

@[expose] public section

noncomputable section

open Matrix Finset ExteriorAlgebra Metric Set

namespace AffineSignedPerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}

/-! ### The coarse operator -/

section Coarse

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ)

omit [DecidableEq X] [Fintype X] [Fintype s] in
/-- The complex bond phase is analytic in nonvanishing analytic link phases. -/
theorem analyticOnNhd_bondPhaseC {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) S) (hz0 : ∀ x ∈ S, ∀ l, z x l ≠ 0)
    (v : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    AnalyticOnNhd ℂ (fun x ↦ bondPhaseC p (z x) v i) S := by
  unfold bondPhaseC
  split_ifs
  · exact hz _
  · exact (hz _).inv fun x hx ↦ hz0 x hx _
  · exact analyticOnNhd_const

omit [Fintype X] [Fintype s] in
/-- The entries of the chamber Dirac operator `η⁻¹ ∑ᵢ Δᵢ(z) + μ` are analytic in nonvanishing
analytic link phases. -/
theorem analyticOnNhd_chamberDiracC_sum_apply {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) S) (hz0 : ∀ x ∈ S, ∀ l, z x l ≠ 0)
    (a c : (X × SignedPerm (Fin (n + 1))) × s) :
    AnalyticOnNhd ℂ (fun x ↦
      ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (z x) i + (μ : ℂ) • 1) a c) S := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine (analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun i _ ↦ ?_)).add
    analyticOnNhd_const
  simp only [bondDifferenceC, Matrix.sub_apply, Matrix.hoppingMatrix_apply]
  refine analyticOnNhd_const.sub ?_
  split_ifs
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact (analyticOnNhd_bondPhaseC p hz hz0 a.1 i).mul analyticOnNhd_const
  · exact analyticOnNhd_const

omit [AddCommGroup X] [DecidableEq X] [Fintype s] [Fintype B] in
/-- The entries of the block average and its reverse are analytic in analytic block phases. -/
theorem analyticOnNhd_blockAverageUnits_blockLiftUnits {ψ : E → X → ℂˣ}
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) S) :
    (∀ a c, AnalyticOnNhd ℂ (fun x ↦ blockAverageUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ x v.1) a c) S) ∧
      ∀ a c, AnalyticOnNhd ℂ (fun x ↦ blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ x v.1) a c) S := by
  refine ⟨fun a c ↦ ?_, fun a c ↦ ?_⟩
  · simp only [blockAverageUnits, Matrix.of_apply]
    split_ifs
    · exact (hψ c.1.1).mul analyticOnNhd_const
    · exact analyticOnNhd_const
  · simp only [blockLiftUnits, Matrix.of_apply]
    split_ifs
    · simp only [Units.val_inv_eq_inv_val]
      exact (hψ a.1.1).inv fun x _ ↦ (ψ x a.1.1).ne_zero
    · exact analyticOnNhd_const

/-- **The coarse block operator is analytic** in the connection data wherever the fine block
operator `blockedOperatorC` is invertible. -/
theorem analyticOnNhd_coarseOperatorC_apply {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ}
    {ψ : E → X → ℂˣ} (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) S)
    (hz0 : ∀ x ∈ S, ∀ l, z x l ≠ 0) (hψ : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) S)
    (hF : ∀ x ∈ S, (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x)).det ≠ 0) (a c : B × s) :
    AnalyticOnNhd ℂ (fun x ↦ coarseOperatorC p γ w ρ β η b μ (z x) (ψ x) a c) S := by
  obtain ⟨hQ, hQ'⟩ := analyticOnNhd_blockAverageUnits_blockLiftUnits (s := s) (n := n) β hψ
  have hR := analyticOnNhd_chamberDiracC_sum_apply p γ w ρ η μ hz hz0
  have hFe : ∀ i j, AnalyticOnNhd ℂ (fun x ↦ blockedOperatorC p γ w ρ β η b μ (z x) (ψ x) i j) S :=
    fun i j ↦ by
      simp only [blockedOperatorC, ChamberDirac.terminalFineMaps, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact (hR i j).add (analyticOnNhd_const.mul (analyticOnNhd_mul_apply hQ' hQ i j))
  have hFi : ∀ i j, AnalyticOnNhd ℂ (fun x ↦
      (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x))⁻¹ i j) S := fun i j ↦ by
    simp only [nonsing_inv_eq_ringInverse]
    exact analyticOnNhd_ringInverse_apply hFe (fun x hx ↦
      (isUnit_iff_isUnit_det _).2 (Ne.isUnit (hF x hx))) i j
  simp only [coarseOperatorC, ChamberDirac.terminalCoarseMaps_eq, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact analyticOnNhd_const.sub (analyticOnNhd_const.mul
    (analyticOnNhd_mul_apply (analyticOnNhd_mul_apply hQ hFi) hQ' a c))

variable [LinearOrder (B × s)]

/-- **The terminal density is analytic** in the connection data, the external scalar and the
interaction, wherever the fine block operator is invertible. -/
theorem analyticOnNhd_terminalDensity (εv : ℝ) (ℓ : ℕ) {ext : E → ℂ}
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    {V : E → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hext : AnalyticOnNhd ℂ ext S) (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) S)
    (hz0 : ∀ x ∈ S, ∀ l, z x l ≠ 0) (hψ : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) S)
    (hF : ∀ x ∈ S, (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x)).det ≠ 0)
    (hV : AnalyticOnNhd ℂ V S) :
    AnalyticOnNhd ℂ (fun x ↦ terminalDensity p γ w ρ β η b μ εv ℓ (ext x) (z x) (ψ x) (V x))
      S :=
  analyticOnNhd_berezinDensity _
    (analyticOnNhd_coarseOperatorC_apply p γ w ρ β η b μ hz hz0 hψ hF)
    (analyticOnNhd_const.add hext) hV

/-! ### The terminal ratio and its logarithm -/

variable {x₀ : E} {r : ℝ} {wt : (B × s) ×ₗ Fin 2 → ℝ} [Fact (∀ q, 0 < wt q)]

/-- **RRM1's crude Gaussian bound** (interacting-crude-Gaussian) for the terminal integral: with
the covariance row sums of `D_k(B)⁻¹` at most the unbarred weights and the barred weights at least
one, `|∫ e^{-⟨Ψ̄, D_k(B) Ψ⟩} e^V / det D_k(B) - 1| ≤ e^{‖V‖_w} - 1`. -/
theorem norm_berezin_coarseOperatorC_div_det_sub_one_le (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ : X → ℂˣ) (hD : IsUnit (coarseOperatorC p γ w ρ β η b μ z ψ).det)
    (hrow : ∀ j, ∑ k, ‖(coarseOperatorC p γ w ρ β η b μ z ψ)⁻¹ j k‖ ≤ wt (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ wt (toLex (j, 1)))
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    ‖berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ)) *
          WeightedEven.val _ 1 (NormedSpace.exp V)) /
        (coarseOperatorC p γ w ρ β η b μ z ψ).det - 1‖ ≤
      Real.exp ‖WeightedEven.reweight _ 1 wt V‖ - 1 := by
  set D := coarseOperatorC p γ w ρ β η b μ z ψ with hDdef
  have h := WeightedEven.norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le (w := wt)
    D D (by convert hD) (by convert hrow) hbar (WeightedEven.reweight _ 1 wt V)
  rw [WeightedEven.val_exp_reweight] at h
  simp only [sub_self, Matrix.zero_apply, norm_zero, zero_mul, Finset.sum_const_zero,
    zero_add] at h
  convert h using 4
  congr!

/-- The terminal density is the Berezin integral times `(det D_k(0))⁻¹ e^{-ε^v ℓ³ + 𝔓}`. -/
theorem terminalDensity_eq_mul_berezin (εv : ℝ) (ℓ : ℕ) (ext : ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    terminalDensity p γ w ρ β η b μ εv ℓ ext z ψ V =
      ((coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det)⁻¹ *
        Complex.exp (((-(εv * (ℓ : ℝ) ^ 3) : ℝ) : ℂ) + ext) *
        berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ)) *
            WeightedEven.val _ 1 (NormedSpace.exp V)) :=
  rfl

/-- **RRM1 Proposition 6.1 on the terminal density**: on a ball of probe parameters, for analytic
connection data with invertible fine block operators, an analytic external scalar and an analytic
even interaction with `‖V‖_w < log 2` (in a weight for which the covariance row sums of
`D_k(B)⁻¹` are at most the unbarred weights and the barred weights are at least one), and
`det D_k(0) ≠ 0`, the normalized terminal ratio `R(x) = Y_*(x) / Y_*(x₀)` is analytic and
nonvanishing on the ball with `R(x₀) = 1`, and it has a continuous logarithm vanishing at `x₀`,
analytic, and unique among continuous logarithms vanishing at `x₀`. -/
theorem exists_log_terminalDensity_ratio (hr : 0 < r) (εv : ℝ) (ℓ : ℕ) {ext : E → ℂ}
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    {V : E → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hext : AnalyticOnNhd ℂ ext (ball x₀ r))
    (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) (ball x₀ r))
    (hz0 : ∀ x ∈ ball x₀ r, ∀ l, z x l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) (ball x₀ r))
    (hF : ∀ x ∈ ball x₀ r, (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x)).det ≠ 0)
    (hV : AnalyticOnNhd ℂ V (ball x₀ r))
    (hD : ∀ x ∈ ball x₀ r, IsUnit (coarseOperatorC p γ w ρ β η b μ (z x) (ψ x)).det)
    (hrow : ∀ x ∈ ball x₀ r, ∀ j,
      ∑ k, ‖(coarseOperatorC p γ w ρ β η b μ (z x) (ψ x))⁻¹ j k‖ ≤ wt (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ wt (toLex (j, 1)))
    (hVs : ∀ x ∈ ball x₀ r, ‖WeightedEven.reweight _ 1 wt (V x)‖ < Real.log 2)
    (h₀ : (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det ≠ 0) :
    let R := fun x ↦ terminalDensity p γ w ρ β η b μ εv ℓ (ext x) (z x) (ψ x) (V x) /
      terminalDensity p γ w ρ β η b μ εv ℓ (ext x₀) (z x₀) (ψ x₀) (V x₀)
    AnalyticOnNhd ℂ R (ball x₀ r) ∧ (∀ x ∈ ball x₀ r, R x ≠ 0) ∧ R x₀ = 1 ∧
      ∃ G : E → ℂ, ContinuousOn G (ball x₀ r) ∧ AnalyticOnNhd ℂ G (ball x₀ r) ∧
        EqOn (Complex.exp ∘ G) R (ball x₀ r) ∧ G x₀ = 0 ∧
        ∀ G' : E → ℂ, ContinuousOn G' (ball x₀ r) →
          EqOn (Complex.exp ∘ G') R (ball x₀ r) → G' x₀ = 0 → EqOn G' G (ball x₀ r) := by
  intro R
  have hx₀ : x₀ ∈ ball x₀ r := mem_ball_self hr
  set Z : E → ℂ := fun x ↦ berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2))
    (IsNilpotent.exp (gaussianForm (coarseOperatorC p γ w ρ β η b μ (z x) (ψ x))) *
      WeightedEven.val _ 1 (NormedSpace.exp (V x))) with hZdef
  set δ : E → ℂ := fun x ↦ (coarseOperatorC p γ w ρ β η b μ (z x) (ψ x)).det with hδdef
  have hZ : AnalyticOnNhd ℂ Z (ball x₀ r) :=
    analyticOnNhd_berezin_exp_gaussianForm_mul_val
      (analyticOnNhd_coarseOperatorC_apply p γ w ρ β η b μ hz hz0 hψ hF)
      (fun x hx ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) (V x)).comp (hV x hx))
  have hf : ∀ x ∈ ball x₀ r, ‖Z x / δ x - 1‖ < 1 := fun x hx ↦ by
    refine (norm_berezin_coarseOperatorC_div_det_sub_one_le p γ w ρ β η b μ (z x) (ψ x) (hD x hx)
      (hrow x hx) hbar (V x)).trans_lt ?_
    have h2 : Real.exp ‖WeightedEven.reweight _ 1 wt (V x)‖ < 2 := by
      calc _ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (hVs x hx)
        _ = 2 := Real.exp_log two_pos
    linarith
  have hZ0 : Z x₀ ≠ 0 := fun h0 ↦ by
    have := hf x₀ hx₀
    rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this
    exact lt_irrefl _ this
  set 𝔓 : E → ℂ := fun x ↦ ext x - ext x₀ with h𝔓def
  have h𝔓 : AnalyticOnNhd ℂ 𝔓 (ball x₀ r) := hext.sub analyticOnNhd_const
  obtain ⟨hR, hR0, hR1, G, hGc, hGa, hGe, hG0, hGu⟩ :=
    AbelianGauge.TerminalLog.exists_log_terminalRatio hr hZ h𝔓 hf (sub_self (ext x₀))
  set R' : E → ℂ := fun x ↦ Complex.exp (𝔓 x) * (Z x / Z x₀) with hR'def
  have heq : EqOn R R' (ball x₀ r) := fun x _ ↦ by
    simp only [R, hR'def, h𝔓def, hZdef, terminalDensity_eq_mul_berezin, Complex.exp_add,
      Complex.exp_sub]
    have h1 := Complex.exp_ne_zero (((-(εv * (ℓ : ℝ) ^ 3) : ℝ) : ℂ))
    have h2 := Complex.exp_ne_zero (ext x₀)
    have h3 := inv_ne_zero h₀
    rw [hZdef] at hZ0
    field_simp
  refine ⟨hR.congr isOpen_ball heq.symm, fun x hx ↦ by rw [heq hx]; exact hR0 x hx,
    by rw [heq hx₀]; exact hR1, G, hGc, hGa, fun x hx ↦ by rw [heq hx]; exact hGe hx, hG0,
    fun G' hG'c hG'e hG'0 ↦ hGu G' hG'c (fun x hx ↦ (hG'e hx).trans (heq hx)) hG'0⟩

/-- **RRM1 Proposition 7.1 on the terminal density, the one-cell error**: under the hypotheses
of `exists_log_terminalDensity_ratio`, let `G` be the continuous logarithm of the terminal ratio
vanishing at `x₀` and `g^θ` a continuous logarithm of the determinant ratio
`det D_k(B(x)) / det D_k(B(x₀))` vanishing at `x₀`. If `e^{‖V‖_w} - 1 ≤ ε ≤ 1/2` on the ball, then
for every `g⁰`, `|G - (𝔓 - 𝔓(x₀) + g⁰)| ≤ |g^θ - g⁰| + 3 ε`. -/
theorem norm_log_terminalDensity_ratio_sub_le (hr : 0 < r) (εv : ℝ) (ℓ : ℕ) {ext : E → ℂ}
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    {V : E → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hext : AnalyticOnNhd ℂ ext (ball x₀ r))
    (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) (ball x₀ r))
    (hz0 : ∀ x ∈ ball x₀ r, ∀ l, z x l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) (ball x₀ r))
    (hF : ∀ x ∈ ball x₀ r, (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x)).det ≠ 0)
    (hV : AnalyticOnNhd ℂ V (ball x₀ r))
    (hD : ∀ x ∈ ball x₀ r, IsUnit (coarseOperatorC p γ w ρ β η b μ (z x) (ψ x)).det)
    (hrow : ∀ x ∈ ball x₀ r, ∀ j,
      ∑ k, ‖(coarseOperatorC p γ w ρ β η b μ (z x) (ψ x))⁻¹ j k‖ ≤ wt (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ wt (toLex (j, 1))) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hVε : ∀ x ∈ ball x₀ r, Real.exp ‖WeightedEven.reweight _ 1 wt (V x)‖ - 1 ≤ ε)
    (h₀ : (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det ≠ 0) {G gθ g₀ : E → ℂ}
    (hG : ContinuousOn G (ball x₀ r))
    (hGe : ∀ x ∈ ball x₀ r, Complex.exp (G x) =
      terminalDensity p γ w ρ β η b μ εv ℓ (ext x) (z x) (ψ x) (V x) /
        terminalDensity p γ w ρ β η b μ εv ℓ (ext x₀) (z x₀) (ψ x₀) (V x₀))
    (hG0 : G x₀ = 0) (hgθ : ContinuousOn gθ (ball x₀ r))
    (hgθe : ∀ x ∈ ball x₀ r, Complex.exp (gθ x) =
      (coarseOperatorC p γ w ρ β η b μ (z x) (ψ x)).det /
        (coarseOperatorC p γ w ρ β η b μ (z x₀) (ψ x₀)).det)
    (hgθ0 : gθ x₀ = 0) {x : E} (hx : x ∈ ball x₀ r) :
    ‖G x - ((ext x - ext x₀) + g₀ x)‖ ≤ ‖gθ x - g₀ x‖ + 3 * ε := by
  have hx₀ : x₀ ∈ ball x₀ r := mem_ball_self hr
  set Z : E → ℂ := fun x ↦ berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2))
    (IsNilpotent.exp (gaussianForm (coarseOperatorC p γ w ρ β η b μ (z x) (ψ x))) *
      WeightedEven.val _ 1 (NormedSpace.exp (V x))) with hZdef
  set δ : E → ℂ := fun x ↦ (coarseOperatorC p γ w ρ β η b μ (z x) (ψ x)).det with hδdef
  have hZ : AnalyticOnNhd ℂ Z (ball x₀ r) :=
    analyticOnNhd_berezin_exp_gaussianForm_mul_val
      (analyticOnNhd_coarseOperatorC_apply p γ w ρ β η b μ hz hz0 hψ hF)
      (fun x hx ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) (V x)).comp (hV x hx))
  have hδ : AnalyticOnNhd ℂ δ (ball x₀ r) :=
    analyticOnNhd_det (analyticOnNhd_coarseOperatorC_apply p γ w ρ β η b μ hz hz0 hψ hF)
  have hδ0 : ∀ x ∈ ball x₀ r, δ x ≠ 0 := fun x hx ↦ (hD x hx).ne_zero
  have hf : ∀ x ∈ ball x₀ r, ‖Z x / δ x - 1‖ ≤ ε := fun x hx ↦
    (norm_berezin_coarseOperatorC_div_det_sub_one_le p γ w ρ β η b μ (z x) (ψ x) (hD x hx)
      (hrow x hx) hbar (V x)).trans (hVε x hx)
  have hfc : ContinuousOn (fun x ↦ Z x / δ x) (ball x₀ r) :=
    hZ.continuousOn.div hδ.continuousOn hδ0
  have hexp : ∀ x ∈ ball x₀ r, Complex.exp (G x) = Complex.exp (ext x - ext x₀) *
      ((Z x / δ x) / (Z x₀ / δ x₀)) * Complex.exp (gθ x) := fun x hx ↦ by
    rw [hGe x hx, hgθe x hx, terminalDensity_eq_mul_berezin, terminalDensity_eq_mul_berezin,
      Complex.exp_add, Complex.exp_add, Complex.exp_sub]
    have h1 := Complex.exp_ne_zero (((-(εv * (ℓ : ℝ) ^ 3) : ℝ) : ℂ))
    have h2 := Complex.exp_ne_zero (ext x₀)
    have h3 := inv_ne_zero h₀
    have h4 := hδ0 x hx
    have h5 := hδ0 x₀ hx₀
    have hZ0 : Z x₀ ≠ 0 := fun h0 ↦ by
      have := (hf x₀ hx₀).trans hε
      rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this
      norm_num at this
    simp only [hZdef, hδdef] at h4 h5 hZ0 ⊢
    field_simp
  exact AbelianGauge.TerminalLog.norm_log_terminalRatio_sub_le hr hG
    (hext.continuousOn.sub continuousOn_const) hgθ hfc hε hf hG0 (sub_self _) hgθ0 hexp hx

end Coarse

end AffineSignedPerm
