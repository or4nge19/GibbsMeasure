/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistError
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellJetSingleton
public import GibbsMeasure.Model.ChamberDirac.TerminalDisc
public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJetExpComp

/-!
# The one-cell error as a function of the mark

WEAKER THAN THE PRINT, first. The disc of marks is the one on which the compiled insertion
conditions hold at every mark (`R' |q(ĉ)| ≤ ε / L^k` for the bond charges of the direction `ĉ`,
`R' |d| ≤ 3ε/2` on the blocks of `P`), not the print's `|t| < t_x^+` (QED3.tex 31a47c5
l.17919–17923); the constants are those of `AffineSignedPerm.exists_norm_oneCellError_le_of_strip`
(`e + 3/2` for the print's `3`, two of the four conditions of l.18190–18193 replaced, existential
`C^F`, `γ^F`) and of `AbelianGauge.weightedCoeffNorm_singletonJet_le_of_oneCellError`
(`(2e + 3) e_*^{1/4-9ε}` for `κ̄_1 = 6 e_*^{1/4-9ε}`, l.19071). The interacting logarithm `G`,
the polymer sum `𝔓` and the factor `f` (the print's `𝒢`, `∑_X 𝔓_*`, `f_int`) are functions of
the mark with HYPOTHESES: `G` continuous, `𝔓` and `f` holomorphic, `G(0) = 𝔓(0) = 0`, the
normalized logarithm identity (l.18396–18407) and the factor bound (l.18089–18091).

* `AffineSignedPerm.markInsertion_conditions_of_norm_le`: at a mark `|t| ≤ R'` the insertion
  `t ĉ` and the gauge exponent `t d` meet the conditions of the twist suppression.
* `AffineSignedPerm.analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_mark_of_strip`: the coarse
  logarithm `g_D^θ(t)` of the insertion `t ĉ` is holomorphic in the mark on `|t| < R'`, at a twist
  of the closed carrier strip, with the terminal input at the real twists as a hypothesis.
* `AffineSignedPerm.exists_weightedCoeffNorm_singletonJet_le_of_strip`: the one-cell error
  `w = G - (𝔓 + g_D^{θ'})` is bounded by `(e + 3/2) e_*^{1/4-9ε}` on the disc, vanishes at `0`
  and is holomorphic there, and the single-cell term of the jet expansion is bounded by
  `(2e + 3) e_*^{1/4-9ε}` with no premise on a circle of marks.
* `AffineSignedPerm.exists_weightedCoeffNorm_singletonExpJet_le_of_strip`: the same bound for the
  jet of `e^w - 1` itself (the single-cell term `k_{c} = e^{w_c} - 1` of the jet ring, l.19280).

## References

* QED3.tex 31a47c5: l.17919–17923, l.18089–18091, l.18168–18172, l.18184–18216,
  l.18220–18229, l.18396–18407, l.19071, l.19280–19305.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

/-- **The insertion conditions at a mark of the disc**: if the bond charges of the direction `ĉ`
vanish off the blocks of `P`, `R' |q(ĉ)| ≤ ε / L^k` and `R' |d| ≤ 3ε/2` on the blocks of `P`, then
at every mark `|t| ≤ R'` the insertion `t ĉ` and the gauge exponent `t d` satisfy the support
condition, `|q(t ĉ)| ≤ ε / L^k` and `|t d| ≤ 3ε/2` on the blocks of `P` (the bond charge is linear,
`AffineSignedPerm.bondChargeC_smul`). -/
theorem markInsertion_conditions_of_norm_le {L k J : ℕ}
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J)))
    {ĉ : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ} {P : Finset (Fin 3 → ZMod J)}
    (hcP : ∀ x, bondChargeC p ĉ x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ P ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P)
    {R' ε : ℝ} (hcε : ∀ x, R' * ‖bondChargeC p ĉ x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hd : ∀ x, R' * ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0))
    {t : ℂ} (ht : ‖t‖ ≤ R') :
    (∀ x, bondChargeC p (fun l ↦ t * ĉ l) x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ P ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P) ∧
      (∀ x, ‖bondChargeC p (fun l ↦ t * ĉ l) x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε) ∧
      ∀ x, ‖t * d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0) := by
  have hch : ∀ x, bondChargeC p (fun l ↦ t * ĉ l) x (Fin.last 3) =
      t * bondChargeC p ĉ x (Fin.last 3) := fun x ↦ bondChargeC_smul p t ĉ x (Fin.last 3)
  refine ⟨fun x hx ↦ hcP x ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hch x] at hx
    exact right_ne_zero_of_mul hx
  · rw [hch x, norm_mul]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (hcε x)
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (hd x)

section MarkDisc

variable {L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))) (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ b μ : ℝ)

open scoped Matrix.Norms.L2Operator in
/-- REDUCTION on the terminal input at the real twists, said first: the fine block operator at
every real twist invertible with `‖F⁻¹‖_ω ≤ 𝒮` is a HYPOTHESIS (`hF₀`, `hS₀`), as in
`analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_of_strip`; the disc of marks is the one of the
compiled insertion conditions at every mark (`R' |q(ĉ)| ≤ ε / L^k`, `R' |d| ≤ 3ε/2` on the blocks
of `P`), not the print's `|t| < t_x^+` (l.17919–17923). **The coarse logarithm of the insertion is
holomorphic in the mark** (QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18168–18172, the
insertion `t ĉ_c`; the analyticity in the proof of prop:interacting-one-cell, l.18220–18229): at a
twist `θ` of the closed carrier strip `|Im θ_μ| ≤ c J`, the series
`t ↦ ∑_i (-1)^{i+1} tr (X(t)^i) / i`,
`X(t) = D(c_θ)⁻¹ (D(c_θ e^{T t ĉ}, ψ_θ U_t(T)) - D(c_θ))`, `U_t(r) = e^{r t d}`, is analytic on
the open disc `|t| < R'`: at every mark the four conditions of
`isUnit_det_and_norm_twistCurveInsertion_le_of_strip` hold for the insertion `t ĉ`
(`markInsertion_conditions_of_norm_le`), the entries are analytic in `t`
(`analyticOnNhd_coarseOperatorC_apply`) and `‖X(t)‖ ≤ 2 g_1 C_K' x ≤ 1/2`
(`Matrix.analyticOnNhd_tsum_trace_log_comp`). -/
theorem analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_mark_of_strip
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hb : 0 < b) (hb1 : b ≤ 1) (hμ : 0 < μ)
    (hL : Odd L) {nbr : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3),
      torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 =
          torusBlockIndex (L ^ k) J x.1 ∨
        nbr (torusBlockIndex (L ^ k) J x.1)
          (torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1) (hs : Fintype.card s ≤ 4) {h h' : ℝ}
    (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : s), ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h)
    (hhop' : ∀ (r : SignedPerm (Fin 3)) (α : s),
      ∑ α', ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last 3) α α'‖ ≤ h')
    {cs ε 𝒮 : ℝ} (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) (hcsμ : cs * (2 * √(h * h') + 6) ≤ μ / 2)
    (hε : 0 ≤ ε) (h4 : cs + ε ≤ 1 / 4) (hθh : Real.exp (cs + ε) * h ≤ 8) (h𝒮 : 1 ≤ 𝒮)
    (hsmall : 146 * (cs + ε) * 𝒮 ≤ 1 / 2)
    (hF₀ : ∀ θ : Fin 3 → ℝ, IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J)
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
      (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det)
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm ω
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    (θ : Fin 3 → ℂ) (hθ : ∀ μ, |(θ μ).im| ≤ cs * J) {g₁ : ℝ} (hg₁ : b⁻¹ + 4 / μ ≤ g₁)
    {ĉ : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ} {P : Finset (Fin 3 → ZMod J)}
    (hcP : ∀ x, bondChargeC p ĉ x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ P ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P)
    {R' : ℝ} (hcε : ∀ x, R' * ‖bondChargeC p ĉ x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    {U : ℂ → ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hU : ∀ t r x, (U t r x : ℂ) = Complex.exp (r * (t * d x)))
    (hd : ∀ x, R' * ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0))
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hεx : ε ≤ x)
    (hcond : 2 * g₁ * (1328 * 𝒮 ^ 2) * x ≤ 1 / 2) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦ ∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (T * (t * ĉ l))) (twistBlockPhase L k J θ * U t T) -
          twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i)
      (Metric.ball 0 R') := by
  have hg0 : 0 ≤ g₁ := (add_pos (inv_pos.2 hb) (div_pos four_pos hμ)).le.trans hg₁
  have hC : 0 ≤ 2 * g₁ * (1328 * 𝒮 ^ 2) :=
    mul_nonneg (mul_nonneg zero_le_two hg0) (by positivity)
  have key := fun (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) R') ↦
    isUnit_det_and_norm_twistCurveInsertion_le_of_strip p γ w ρ b μ hγ hρ hw0 hw hb hb1 hμ hL
      hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh h𝒮 hsmall
      hF₀ hS₀ θ hθ hg₁
      (markInsertion_conditions_of_norm_le p hcP hcε d hd (mem_ball_zero_iff.1 ht).le).1
      (markInsertion_conditions_of_norm_le p hcP hcε d hd (mem_ball_zero_iff.1 ht).le).2.1
      (fun y ↦ t * d y) (hU t)
      (markInsertion_conditions_of_norm_le p hcP hcε d hd (mem_ball_zero_iff.1 ht).le).2.2 hT
  have hD1 : ∀ a a', AnalyticOnNhd ℂ (fun t : ℂ ↦ coarseOperatorC p γ w ρ
      (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
      (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
        Complex.exp (T * (t * ĉ l))) (twistBlockPhase L k J θ * U t T) a a')
      (Metric.ball 0 R') := fun a a' ↦
    analyticOnNhd_coarseOperatorC_apply p γ w ρ (torusBlockIndex (L ^ k) J)
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (fun l t _ ↦ Differentiable.analyticAt (by fun_prop) t)
      (fun _ _ l ↦ mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (fun v ↦ by
        simp only [Pi.mul_apply, Units.val_mul, hU]
        exact analyticOnNhd_const.mul fun t _ ↦ Differentiable.analyticAt (by fun_prop) t)
      (fun t ht ↦ (key t ht).2.1) a a'
  have hXe : ∀ a a', AnalyticOnNhd ℂ (fun t : ℂ ↦
      ((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (T * (t * ĉ l))) (twistBlockPhase L k J θ * U t T) -
          twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) a a')
      (Metric.ball 0 R') := fun a a' ↦
    Matrix.analyticOnNhd_mul_apply
      (A := fun _ ↦ (twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹)
      (fun _ _ ↦ analyticOnNhd_const) (fun i j ↦ by
        simp only [Matrix.sub_apply]
        exact (hD1 i j).sub analyticOnNhd_const) a a'
  refine Matrix.analyticOnNhd_tsum_trace_log_comp Metric.isOpen_ball hXe fun t ht ↦ ?_
  exact ((key t ht).2.2.2.trans (mul_le_mul_of_nonneg_left hεx hC)).trans_lt
    (hcond.trans_lt (by norm_num))

end MarkDisc

open scoped Matrix.Norms.L2Operator in
/-- WEAKER THAN THE PRINT, first. PREMISES that remain, named first: the interacting logarithm
`G` (the print's `𝒢(t e_c; θ, A)`), the polymer sum `𝔓` (`∑_X 𝔓_*(X, t ĉ_c)`) and the factor `f`
(`f_int`) are functions of the mark on the disc `|t| < R'`, with `G` continuous, `𝔓` and `f`
HOLOMORPHIC, `G(0) = 𝔓(0) = 0`, the normalized logarithm identity (l.18396–18407) and the factor
bound `|f - 1| ≤ e_*^{1/4-9ε}/2` (l.18089–18091) as hypotheses. The constants are those of
`exists_norm_oneCellError_le_of_strip` (of the four conditions of l.18190–18193 the third is
replaced by `c ℓ_* ≥ 1` and the fourth by `50 B_1 e^{-(c+ε)ℓ_*} ≤ e_*^{1/4-9ε}`; `e + 3/2` for the
print's `3`; existential `C^F`, `γ^F`) and of
`AbelianGauge.weightedCoeffNorm_singletonJet_le_of_oneCellError` (`(2e + 3) e_*^{1/4-9ε}` for
`κ̄_1 = 6 e_*^{1/4-9ε}`, l.19071); the disc of marks is the one of the compiled insertion
conditions at every mark (`R' |q(ĉ)| ≤ ε / L^k`, `R' |d| ≤ 3ε/2` on the blocks of `P`), not
`|t| < t_x^+`. **The one-cell error as a function of the mark and the single-cell term with no
premise on a circle** (prop:interacting-one-cell, eq:interacting-one-cell-error l.18213–18215;
eq:interacting-error-jets l.19299–19305 at one variable, with the one-cell estimate on a larger
radius, l.19296–19298): with `g θ t` the coarse logarithm of the insertion `t ĉ` at the real
twist `θ` and `w = G - (𝔓 + g θ')`: `|w(t)| ≤ (e + 3/2) e_*^{1/4-9ε}` on the disc (the twist
suppression `norm_tsum_trace_log_twistCoarseOperatorC_sub_le_of_strip` at every mark); `w(0) = 0`;
`w` is holomorphic there (`g θ` by
`analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_mark_of_strip`, `G` as a continuous logarithm
of a holomorphic function, `Complex.differentiableOn_of_exp_comp_eqOn`); and for `0 < R < R'`,
`0 ≤ r`, `2r ≤ R` the exponential polynomial of the jet of `w` in the variable `t_c` has weighted
coefficient norm at most `(2e + 3) e_*^{1/4-9ε}` and involves only `t_c` (the singleton hypotheses
of `MvPolynomial.norm_tensorFunctional_prod_mul_prod_one_add_le`). That polynomial is the jet of
`e^w - 1` (the print's `k_{c}`, l.19280) only through the identity at `w(0) = 0`, which is not
composed in this statement. -/
theorem exists_weightedCoeffNorm_singletonJet_le_of_strip {σ : Type*} (c₀ : σ) {s : Type*}
    [DecidableEq s] [Fintype s] {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hs : Fintype.card s ≤ 4) {bl : ℝ} (hbl : 0 < bl) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) → Odd L →
      ∀ {b μ h h' cs ε : ℝ}, bl ≤ b → b ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ h → 0 ≤ h' →
      (∀ (r : SignedPerm (Fin 3)) (α : s),
        ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h) →
      (∀ (r : SignedPerm (Fin 3)) (α : s),
        ∑ α', ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last 3) α α'‖ ≤ h') →
      0 < cs → cs ≤ 1 / 8 → cs * (2 * √(h * h') + 6) ≤ μ / 2 → 0 ≤ ε → cs + ε ≤ 1 / 4 →
      Real.exp (cs + ε) * h ≤ 8 → 146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2 →
      ∀ {g₁ : ℝ}, b⁻¹ + 4 / μ ≤ g₁ →
      ∀ {ĉ : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ}
        {P : Finset (Fin 3 → ZMod J)},
      (∀ x, bondChargeC p ĉ x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) J x.1 ∈ P ∧
          torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P) →
      ∀ {R' : ℝ}, 0 < R' →
      (∀ x, R' * ‖bondChargeC p ĉ x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε) →
      ∀ {U : ℂ → ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ),
      (∀ t r x, (U t r x : ℂ) = Complex.exp (r * (t * d x))) →
      (∀ x, R' * ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0)) →
      ∀ {T : ℝ}, T ∈ Set.Icc (0 : ℝ) 1 → ∀ {p₀ x : ℝ}, (#P : ℝ) ≤ p₀ → ε ≤ x →
      2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 → 1 ≤ cs * J →
      ∀ {e ε' C₀ cκ cfl : ℝ}, 0 < e → e ≤ 1 → 0 ≤ ε' → 0 ≤ C₀ → 0 ≤ cκ → 0 ≤ cfl →
      4 * (2 * C₀ + cκ + 5 * cfl + 6) * (J : ℝ) ^ 3 ≤ e ^ (-ε') → x ≤ e ^ (2 * ε') →
      e ^ (1 / 4 - 9 * ε') ≤ 1 / 8 →
      50 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
          Real.exp (-((cs + ε) * J)) ≤ e ^ (1 / 4 - 9 * ε') →
      ∀ {g : (Fin 3 → ℝ) → ℂ → ℂ}, (∀ (θ : Fin 3 → ℝ) (t : ℂ), g θ t =
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))⁻¹ *
            (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * (t * ĉ l)))
              (twistBlockPhase L k J (fun i ↦ (θ i : ℂ)) * U t T) -
              twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))) ^
                i).trace / i) →
      ∀ θ θ' : Fin 3 → ℝ, ∀ {G 𝔓 f : ℂ → ℂ},
      ContinuousOn G (Metric.ball 0 R') → DifferentiableOn ℂ 𝔓 (Metric.ball 0 R') →
      DifferentiableOn ℂ f (Metric.ball 0 R') →
      (∀ t ∈ Metric.ball (0 : ℂ) R', ‖f t - 1‖ ≤ e ^ (1 / 4 - 9 * ε') / 2) →
      G 0 = 0 → 𝔓 0 = 0 →
      (∀ t ∈ Metric.ball (0 : ℂ) R',
        Complex.exp (G t) = Complex.exp (𝔓 t) * (f t / f 0) * Complex.exp (g θ t)) →
      (∀ t ∈ Metric.ball (0 : ℂ) R',
        ‖G t - (𝔓 t + g θ' t)‖ ≤ (Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε')) ∧
      G 0 - (𝔓 0 + g θ' 0) = 0 ∧
      DifferentiableOn ℂ (fun t ↦ G t - (𝔓 t + g θ' t)) (Metric.ball 0 R') ∧
      ∀ {R r : ℝ}, 0 < R → R < R' → 0 ≤ r → 2 * r ≤ R → ∀ m m' : ℕ,
        MvPolynomial.weightedCoeffNorm r
            (∑ n ∈ Finset.range m', MvPolynomial.C (((n + 1).factorial : ℂ)⁻¹) *
              (∑ j ∈ Finset.range m, MvPolynomial.monomial (Finsupp.single c₀ (j + 1))
                (iteratedDeriv (j + 1) (fun t ↦ G t - (𝔓 t + g θ' t)) 0 /
                  ((j + 1).factorial : ℂ))) ^ (n + 1)) ≤
            (2 * Real.exp 1 + 3) * e ^ (1 / 4 - 9 * ε') ∧
          (∑ n ∈ Finset.range m', MvPolynomial.C (((n + 1).factorial : ℂ)⁻¹) *
              (∑ j ∈ Finset.range m, MvPolynomial.monomial (Finsupp.single c₀ (j + 1))
                (iteratedDeriv (j + 1) (fun t ↦ G t - (𝔓 t + g θ' t)) 0 /
                  ((j + 1).factorial : ℂ))) ^ (n + 1)).vars ⊆ {c₀} := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le hγ hγγ hw hρ hw0
      (bl := bl) (bu := 1) hbl
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L k J _ _ p hp hL b μ h h' cs ε hb hb1 hμ hμ1 hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
    hsmall g₁ hg₁ ĉ P hcP R' hR' hcε U d hU hd T hT' p₀ x hP hεx hcond hτ e ε' C₀ cκ cfl he0 he1
    hε' hC₀ hcκ hcfl hs₂ hxe hs₃ h4th g hg θ θ' G 𝔓 f hGc h𝔓 hfd hf hG0 h𝔓0 hexp
  have hw1 : ∀ y y' : Fin 3 → ZMod J,
      1 ≤ expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
    fun y y' ↦ one_le_expWeight (by positivity) (Nat.cast_nonneg _)
  have hwd : ∀ y : Fin 3 → ZMod J,
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, ZMod.torusSupDist_self]
    simp
  have hwm : ∀ i j l : Fin 3 → ZMod J,
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) i l ≤
        expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) i j *
          expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) j l :=
    expWeight_le_mul (by positivity) fun x y z ↦ by
      exact_mod_cast ZMod.torusSupDist_triangle x y z
  have hwn : ∀ z z' : Fin 3 → ZMod J, (∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1) →
      (expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) z z' : ℝ) ≤
        Real.exp 1 := fun z z' hz ↦ by
    rw [coe_expWeight]
    refine Real.exp_le_exp.2 ?_
    have h1 : (ZMod.torusSupDist z z' : ℝ) ≤ 1 := by
      exact_mod_cast torusSupDist_le_one_of_faceNeighbour hz
    have h0 : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
    nlinarith
  have hF₀ := fun θ'' ↦ (hT L k J p hp μ b hμ.le hμ1 hb hb1 θ'').1
  have hS₀ := fun θ'' ↦ (hT L k J p hp μ b hμ.le hμ1 hb hb1 θ'').2
  have hgan : ∀ θ₁ : Fin 3 → ℝ, AnalyticOnNhd ℂ (g θ₁) (Metric.ball 0 R') := fun θ₁ ↦
    AnalyticOnNhd.congr Metric.isOpen_ball
      (analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_mark_of_strip p γ w ρ b μ hγ hρ.le
        (fun i ↦ (hw0 i).le) hw (hbl.trans_le hb) hb1 hμ hL
        (nbr := fun z z' ↦ ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1)
        (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
        card_filter_faceNeighbour_le' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4
        hθh h𝒮 hsmall hF₀ hS₀ (fun ν ↦ (θ₁ ν : ℂ))
        (fun ν ↦ by
          simp only [Complex.ofReal_im, abs_zero]
          exact mul_nonneg hcs.le (Nat.cast_nonneg J))
        hg₁ hcP hcε d hU hd hT' hεx hcond)
      fun t _ ↦ (hg θ₁ t).symm
  have hεJ : ε * J ≤ 1 :=
    AbelianGauge.termStop_insertion_mul_le_one he0 he1 hε' hC₀ hcκ hcfl (Nat.cast_nonneg J)
      hs₂ hε (hεx.trans hxe)
  have hg0 : ∀ θ₁ : Fin 3 → ℝ, g θ₁ 0 = 0 := fun θ₁ ↦ by
    have hU0 : U 0 T = 1 := funext fun y ↦ Units.ext (by rw [hU]; simp)
    rw [hg θ₁ 0, hU0]
    simp only [zero_mul, mul_zero, Complex.exp_zero, mul_one, twistCoarseOperatorC, sub_self]
    refine (tsum_congr fun i ↦ ?_).trans tsum_zero
    rcases i with _ | i <;> simp
  have hη2 : e ^ (1 / 4 - 9 * ε') / 2 ≤ 1 / 2 := by linarith
  have hbound : ∀ t ∈ Metric.ball (0 : ℂ) R',
      ‖G t - (𝔓 t + g θ' t)‖ ≤ (Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε') := by
    intro t ht
    obtain ⟨hcP', hcε', hd'⟩ :=
      markInsertion_conditions_of_norm_le p hcP hcε d hd (mem_ball_zero_iff.1 ht).le
    have hone : ‖G t - (𝔓 t + g θ' t)‖ ≤ ‖g θ t - g θ' t‖ + 3 * (e ^ (1 / 4 - 9 * ε') / 2) :=
      AbelianGauge.TerminalLog.norm_log_terminalRatio_sub_le hR' hGc h𝔓.continuousOn
        (hgan θ).continuousOn hfd.continuousOn hη2 hf hG0 h𝔓0 (hg0 θ) hexp ht
    have hsupp := (norm_tsum_trace_log_twistCoarseOperatorC_sub_le_of_strip p γ w ρ b μ hγ hρ.le
      (fun i ↦ (hw0 i).le) hw (hbl.trans_le hb) hb1 hμ hL hp
      (nbr := fun z z' ↦ ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1)
      (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
      card_filter_faceNeighbour_le' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
      h𝒮 hsmall hF₀ hS₀ hg₁ hcP' hcε' (fun y ↦ t * d y) (hU t) hd' hT' hP hεx hcond hτ
      θ θ').2 hεJ
    have hgt : ‖g θ t - g θ' t‖ ≤ Real.exp 1 * e ^ (1 / 4 - 9 * ε') := by
      rw [hg θ t, hg θ' t]
      refine hsupp.trans ?_
      calc 50 * Real.exp 1 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
            Real.exp (-((cs + ε) * J))
          = Real.exp 1 * (50 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
            Real.exp (-((cs + ε) * J))) := by ring
        _ ≤ Real.exp 1 * e ^ (1 / 4 - 9 * ε') :=
            mul_le_mul_of_nonneg_left h4th (Real.exp_pos 1).le
    calc ‖G t - (𝔓 t + g θ' t)‖ ≤ ‖g θ t - g θ' t‖ + 3 * (e ^ (1 / 4 - 9 * ε') / 2) := hone
      _ ≤ Real.exp 1 * e ^ (1 / 4 - 9 * ε') + 3 * (e ^ (1 / 4 - 9 * ε') / 2) :=
          add_le_add hgt le_rfl
      _ = (Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε') := by ring
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 R') :=
    Complex.differentiableOn_of_exp_comp_eqOn Metric.isOpen_ball
      (f := fun t ↦ Complex.exp (𝔓 t) * (f t / f 0) * Complex.exp (g θ t))
      ((h𝔓.cexp.mul (hfd.div_const (f 0))).mul (hgan θ).differentiableOn.cexp) hGc
      fun t ht ↦ hexp t ht
  have hwdiff : DifferentiableOn ℂ (fun t ↦ G t - (𝔓 t + g θ' t)) (Metric.ball 0 R') :=
    hGd.sub (h𝔓.add (hgan θ').differentiableOn)
  refine ⟨hbound, by rw [hG0, h𝔓0, hg0 θ']; simp, hwdiff,
    fun {R r} hR hRR' hr hrR m m' ↦ ?_⟩
  have hcl : DiffContOnCl ℂ (fun t ↦ G t - (𝔓 t + g θ' t)) (Metric.ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) hR.ne']
    exact hwdiff.mono (Metric.closedBall_subset_ball hRR')
  exact AbelianGauge.weightedCoeffNorm_singletonJet_le_of_oneCellError c₀ hR hcl hs₃
    (fun z hz ↦ hbound z
      ((Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hRR')) hz))
    hr hrR m m'

open scoped Matrix.Norms.L2Operator in
/-- WEAKER THAN THE PRINT, first: the constant is `(2e + 3) e_*^{1/4-9ε}` where the print has
`κ̄_1 = 6 e_*^{1/4-9ε}` (l.19071), and every hypothesis, premise and replaced condition is that of
`exists_weightedCoeffNorm_singletonJet_le_of_strip` (`G` continuous, `𝔓` and `f` holomorphic, the
logarithm identity and the factor bound as hypotheses; the third and fourth conditions of
l.18190–18193 replaced; existential `C^F`, `γ^F`; the disc of the compiled insertion conditions).
**The single-cell term `e^{w_c} - 1` of the jet ring at the compiled constant** (the set `S = {c}`
of l.19279–19281, "`k_S = e^{w_c} - 1` in this ring", with the jets through order `m`; the
print's ring `ℂ[t_c]/(t_c^5)` is the order `m = 4`; eq:interacting-error-jets l.19299–19305 at one
variable): for `w = G - (𝔓 + g θ')`, `0 < R < R'`, `0 ≤ r`, `2r ≤ R`, the jet
`∑_{j<m} (e^w - 1)^{(j+1)}(0)/(j+1)! t_c^{j+1}` has weighted coefficient norm at most
`(2e + 3) e_*^{1/4-9ε}` and involves only `t_c`. It composes `w(0) = 0` and the bound on the
circle `|t| = R` from `exists_weightedCoeffNorm_singletonJet_le_of_strip` with
`MvPolynomial.weightedCoeffNorm_sum_jet_exp_sub_one_le`. -/
theorem exists_weightedCoeffNorm_singletonExpJet_le_of_strip {σ : Type*} (c₀ : σ) {s : Type*}
    [DecidableEq s] [Fintype s] {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hs : Fintype.card s ≤ 4) {bl : ℝ} (hbl : 0 < bl) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) → Odd L →
      ∀ {b μ h h' cs ε : ℝ}, bl ≤ b → b ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ h → 0 ≤ h' →
      (∀ (r : SignedPerm (Fin 3)) (α : s),
        ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h) →
      (∀ (r : SignedPerm (Fin 3)) (α : s),
        ∑ α', ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last 3) α α'‖ ≤ h') →
      0 < cs → cs ≤ 1 / 8 → cs * (2 * √(h * h') + 6) ≤ μ / 2 → 0 ≤ ε → cs + ε ≤ 1 / 4 →
      Real.exp (cs + ε) * h ≤ 8 → 146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2 →
      ∀ {g₁ : ℝ}, b⁻¹ + 4 / μ ≤ g₁ →
      ∀ {ĉ : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ}
        {P : Finset (Fin 3 → ZMod J)},
      (∀ x, bondChargeC p ĉ x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) J x.1 ∈ P ∧
          torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P) →
      ∀ {R' : ℝ}, 0 < R' →
      (∀ x, R' * ‖bondChargeC p ĉ x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε) →
      ∀ {U : ℂ → ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ),
      (∀ t r x, (U t r x : ℂ) = Complex.exp (r * (t * d x))) →
      (∀ x, R' * ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0)) →
      ∀ {T : ℝ}, T ∈ Set.Icc (0 : ℝ) 1 → ∀ {p₀ x : ℝ}, (#P : ℝ) ≤ p₀ → ε ≤ x →
      2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 → 1 ≤ cs * J →
      ∀ {e ε' C₀ cκ cfl : ℝ}, 0 < e → e ≤ 1 → 0 ≤ ε' → 0 ≤ C₀ → 0 ≤ cκ → 0 ≤ cfl →
      4 * (2 * C₀ + cκ + 5 * cfl + 6) * (J : ℝ) ^ 3 ≤ e ^ (-ε') → x ≤ e ^ (2 * ε') →
      e ^ (1 / 4 - 9 * ε') ≤ 1 / 8 →
      50 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
          Real.exp (-((cs + ε) * J)) ≤ e ^ (1 / 4 - 9 * ε') →
      ∀ {g : (Fin 3 → ℝ) → ℂ → ℂ}, (∀ (θ : Fin 3 → ℝ) (t : ℂ), g θ t =
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))⁻¹ *
            (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * (t * ĉ l)))
              (twistBlockPhase L k J (fun i ↦ (θ i : ℂ)) * U t T) -
              twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))) ^
                i).trace / i) →
      ∀ θ θ' : Fin 3 → ℝ, ∀ {G 𝔓 f : ℂ → ℂ},
      ContinuousOn G (Metric.ball 0 R') → DifferentiableOn ℂ 𝔓 (Metric.ball 0 R') →
      DifferentiableOn ℂ f (Metric.ball 0 R') →
      (∀ t ∈ Metric.ball (0 : ℂ) R', ‖f t - 1‖ ≤ e ^ (1 / 4 - 9 * ε') / 2) →
      G 0 = 0 → 𝔓 0 = 0 →
      (∀ t ∈ Metric.ball (0 : ℂ) R',
        Complex.exp (G t) = Complex.exp (𝔓 t) * (f t / f 0) * Complex.exp (g θ t)) →
      ∀ {R r : ℝ}, 0 < R → R < R' → 0 ≤ r → 2 * r ≤ R → ∀ m : ℕ,
        MvPolynomial.weightedCoeffNorm r
            (∑ j ∈ Finset.range m, MvPolynomial.monomial (Finsupp.single c₀ (j + 1))
              (iteratedDeriv (j + 1) (fun t ↦ Complex.exp (G t - (𝔓 t + g θ' t)) - 1) 0 /
                ((j + 1).factorial : ℂ))) ≤
            (2 * Real.exp 1 + 3) * e ^ (1 / 4 - 9 * ε') ∧
          (∑ j ∈ Finset.range m, MvPolynomial.monomial (Finsupp.single c₀ (j + 1))
              (iteratedDeriv (j + 1) (fun t ↦ Complex.exp (G t - (𝔓 t + g θ' t)) - 1) 0 /
                ((j + 1).factorial : ℂ))).vars ⊆ {c₀} := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, H⟩ :=
    exists_weightedCoeffNorm_singletonJet_le_of_strip c₀ hγ hγγ hw hρ hw0 hs hbl
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L k J _ _ p hp hL b μ h h' cs ε hb hb1 hμ hμ1 hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
    hsmall g₁ hg₁ ĉ P hcP R' hR' hcε U d hU hd T hT' p₀ x hP hεx hcond hτ e ε' C₀ cκ cfl he0 he1
    hε' hC₀ hcκ hcfl hs₂ hxe hs₃ h4th g hg θ θ' G 𝔓 f hGc h𝔓 hfd hf hG0 h𝔓0 hexp
  obtain ⟨hbound, hw00, hwdiff, -⟩ := H p hp hL hb hb1 hμ hμ1 hh hh' hhop hhop' hcs hcs8 hcsμ hε
    h4 hθh hsmall hg₁ hcP hR' hcε d hU hd hT' hP hεx hcond hτ he0 he1 hε' hC₀ hcκ hcfl hs₂ hxe
    hs₃ h4th hg θ θ' hGc h𝔓 hfd hf hG0 h𝔓0 hexp
  intro R r hR hRR' hr hrR m
  refine ⟨?_, MvPolynomial.vars_sum_monomial_single_subset c₀
    (fun j ↦ iteratedDeriv (j + 1) (fun t ↦ Complex.exp (G t - (𝔓 t + g θ' t)) - 1) 0 /
      ((j + 1).factorial : ℂ)) m⟩
  have hcl : DiffContOnCl ℂ (fun t ↦ G t - (𝔓 t + g θ' t)) (Metric.ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) hR.ne']
    exact hwdiff.mono (Metric.closedBall_subset_ball hRR')
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hM1 : (Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε') ≤ 1 := by
    have h0 : 0 ≤ Real.exp 1 + 3 / 2 := by positivity
    calc (Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε') ≤ (Real.exp 1 + 3 / 2) * (1 / 8) :=
          mul_le_mul_of_nonneg_left hs₃ h0
      _ ≤ 1 := by linarith
  calc _ ≤ 2 * ((Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε')) :=
        MvPolynomial.weightedCoeffNorm_sum_jet_exp_sub_one_le c₀ hR hcl hw00
          (fun z hz ↦ hbound z
            ((Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hRR')) hz))
          hM1 hr hrR m
    _ = (2 * Real.exp 1 + 3) * e ^ (1 / 4 - 9 * ε') := by ring

end AffineSignedPerm
