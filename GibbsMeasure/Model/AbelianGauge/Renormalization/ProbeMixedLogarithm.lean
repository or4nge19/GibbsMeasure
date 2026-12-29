/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeJetMixedTerms
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeTreeLogMixed

/-!
# The mixed logarithm: the components with two or more cells

QED3.tex 31a47c5, prop:interacting-mixed-logarithm (l.18969–18989) and its proof (l.18991–19028),
a REDUCTION at one `(θ, A)` on the closed polydisc `|t|_∞ ≤ t_x/2`. PREMISES, named first: the tree
representation of the normalized logarithm and eq:interacting-tree-mixed (conclusions of
prop:interacting-tree-log, l.18792–18811, with the determinant identity), the determinant
contribution (l.18997–19007), the second and third lines of eq:interacting-differentiated-norms
(l.18537–18543) and the placement estimate eq:interacting-probe-separation (l.17280–17281). The
Grassmann norms are real numbers, as in `AbelianGauge.norm_iteratedFDeriv_two_le_of_treeMixed`.
Letters: `G = 𝒢`, `D` the determinant part `∑_X 𝔓_*(X, 𝒞(t))`, `CV = C_V^ins`, `h_G = h_G`,
`pβ = p_β`, `qx = q_x`, `tx = t_x`, `Cd = C_d`, `Kpol = K_pol`, `rs = r_*`, `N = N_*`,
`CW = C_W^mix`, `ϖ = ϖ_sep`, `ϖp = ϖ_sep^+`, `d c c' = d(P_c, P_{c'})`, `dsep = d_sep`.

* `AbelianGauge.norm_variableSetComponent_le_of_treeLog`: eq:interacting-mixed-logarithm,
  `sup_{|t|_∞ ≤ t_x/2} |𝒢_S| ≤ ϖ_sep ≤ ϖ_sep^+` for `|S| ≥ 2`, with the printed constants of
  eq:interacting-separation-errors (l.18979–18988).
* `AbelianGauge.weightedCoeffNorm_mixedJet_le_of_treeLog`: the terms with two or more cells of
  eq:interacting-error-jets (l.19299–19303, second clause) under those premises
  (`weightedCoeffNorm_mixedJet_le_of_mixedLogarithm` with `hmix` and `hϖ` discharged).
-/

@[expose] public section

open Finset

namespace AbelianGauge

/-- **prop:interacting-mixed-logarithm** (QED3.tex 31a47c5 l.18969–18989, proof l.18991–19028), a
REDUCTION. WEAKER THAN THE PRINT, said first: the Grassmann norms are real numbers bounded by the
premises, and the analyticity of `W` and `V₀` on `𝔻(t_x)` is a hypothesis. PREMISES, named first,
at one `(θ, A)` and every mark `t` with `|t|_∞ ≤ t_x/2`:
(1) the tree representation `𝒢(t) = D(t) + W(t) - W(0)` of the normalized logarithm `𝒢 = G`, with
`D(t) = ∑_X 𝔓_*(X, 𝒞(t))` the determinant part (l.18992–18995: prop:interacting-tree-log with the
determinant identity and the uniqueness of the normalized logarithm); (2) the determinant
contribution `|D_S(t)| ≤ 2^{|S|} 2 e⁴ C_d M³ K_pol p_β e^{-ϑ₀ d_sep}` for `|S| ≥ 2`
(l.18997–19007); (3) eq:interacting-tree-mixed at `P = P_c`, `P' = P_{c'}` (l.18803–18809);
(4) the second and third lines of eq:interacting-differentiated-norms (l.18537–18543); (5) the
placement estimate `d_sep ≥ M r_*/(8L) - 1` (eq:interacting-probe-separation, l.17280–17281;
`rs = r_*`). Then: `W` and `V₀` analytic on `𝔻(t_x)` (l.17928, l.18800, l.18508); `q_x = 2/t_x`
(l.18492); `d(P_c, P_{c'}) ≥ d_sep` for `c ≠ c'` (l.17280); the Grassmann norms, `α_G`, `ϑ₀`,
`C_V^ins`, `p_β`, `C_d`, `M` and `K_pol` nonnegative; `|σ| ≤ N_*` (`N = N_*`, the number of cells,
l.17911); `CW = C_W^mix`, `ϖ = ϖ_sep` and `ϖp = ϖ_sep^+` the printed expressions of
eq:interacting-separation-errors (l.18979–18988), by equations. Conclusion:
eq:interacting-mixed-logarithm (l.18974–18978), `sup_{|t|_∞ ≤ t_x/2} |𝒢_S(t)| ≤ ϖ_sep ≤ ϖ_sep^+`
for `|S| ≥ 2`; the first inequality is in the form of the premise `hmix` of
`weightedCoeffNorm_mixedJet_le_of_mixedLogarithm`. The proposition's own hypotheses
(eq:interacting-factor-conditions–eq:interacting-small-complex-mass, eq:interacting-tree-smallness
and `d_sep ≥ 6M + 8`) are those of the premises and are not stated here; the reading at a zero
lattice probe (l.19025–19027) is not stated. -/
theorem norm_variableSetComponent_le_of_treeLog {σ : Type*} [Fintype σ] [DecidableEq σ]
    {G D W V₀ : (σ → ℂ) → ℂ} {NG₁ ρG₁ : σ → (σ → ℂ) → ℝ} {NG₂ : σ → σ → (σ → ℂ) → ℝ}
    {d : σ → σ → ℝ} {αG ϑ₀ dsep qx CV h_G pβ M tx Cd Kpol rs L CW ϖ ϖp : ℝ} {N : ℕ}
    (hrep : ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t = D t + W t - W 0)
    (hdet : ∀ S : Finset σ, 2 ≤ S.card → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖Function.variableSetComponent D S t‖ ≤
        2 ^ S.card * (2 * Real.exp 4 * Cd * M ^ 3 * Kpol * pβ * Real.exp (-ϑ₀ * dsep)))
    (hmixed : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖iteratedFDeriv ℂ 2 (W - V₀) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        2 * NG₂ c c' t + 2 * αG * NG₁ c t * ρG₁ c' t * Real.exp (-ϑ₀ * d c c'))
    (hN₁ : ∀ c, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      NG₁ c t ≤ qx * CV * h_G ^ 2 * pβ ∧ ρG₁ c t ≤ qx * CV * h_G ^ 2)
    (hN₂ : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      NG₂ c c' t + ‖iteratedFDeriv ℂ 2 V₀ t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        qx ^ 2 * CV * h_G ^ 2 * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)))
    (hplace : M * rs / (8 * L) - 1 ≤ dsep)
    (hW : AnalyticOnNhd ℂ W (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hV₀ : AnalyticOnNhd ℂ V₀ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (htx : 0 < tx) (hq : qx = 2 / tx) (hsep : ∀ c c', c ≠ c' → dsep ≤ d c c')
    (hNG₁ : ∀ c t, 0 ≤ NG₁ c t) (hρG₁ : ∀ c t, 0 ≤ ρG₁ c t) (hαG : 0 ≤ αG) (hϑ₀ : 0 ≤ ϑ₀)
    (hCV : 0 ≤ CV) (hpβ : 0 ≤ pβ) (hCd : 0 ≤ Cd) (hM : 0 ≤ M) (hKpol : 0 ≤ Kpol)
    (hN : Fintype.card σ ≤ N)
    (hCW : CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol)
    (hϖ : ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)))
    (hϖp : ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7))) :
    (∀ S : Finset σ, 2 ≤ S.card → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖Function.variableSetComponent G S t‖ ≤ ϖ) ∧ ϖ ≤ ϖp := by
  have hq' : qx * (tx / 2) = 1 := by
    rw [hq, div_mul_div_comm, mul_comm (2 : ℝ) tx, div_self (mul_pos htx two_pos).ne']
  have hCW0 : 0 ≤ CW := by
    rw [hCW]
    have h1 : 0 ≤ 3 * CV * h_G ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hCV) (sq_nonneg _)
    have h2 : 0 ≤ 2 * αG * CV ^ 2 * h_G ^ 4 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hαG) (sq_nonneg _)) (by positivity)
    have h3 : 0 ≤ 4 * Real.exp 6 * Cd * M ^ 3 * Kpol :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 6).le) hCd)
        (pow_nonneg hM 3)) hKpol
    linarith
  refine ⟨fun S hS t ht ↦ ?_, ?_⟩
  · have hS0 : S.Nonempty := Finset.card_pos.1 (by omega)
    have hpt : ∀ T : Finset σ, ∀ b, ‖Function.restrictCoordinates T t b‖ ≤ tx / 2 := by
      intro T b
      rw [Function.restrictCoordinates_apply]
      split_ifs
      · exact ht b
      · simpa using (half_pos htx).le
    have hdecomp : Function.variableSetComponent G S t =
        Function.variableSetComponent D S t + Function.variableSetComponent W S t := by
      have hcongr : Function.variableSetComponent G S t =
          Function.variableSetComponent (D + W - fun _ : σ → ℂ ↦ W 0) S t :=
        Function.variableSetComponent_congr fun T _ ↦ hrep _ (hpt T)
      rw [hcongr, Function.variableSetComponent_sub, Function.variableSetComponent_add,
        Function.variableSetComponent_const _ hS0, sub_zero]
    have hD := hdet S hS t ht
    have hWS := norm_variableSetComponent_le_of_treeMixed hmixed hN₁ hN₂ hW hV₀ htx hq' hNG₁
      hρG₁ hαG hϑ₀ hsep hS ht
    have hcard : S.card ≤ N := (Finset.card_le_univ S).trans hN
    have h2S : (2 : ℝ) ^ S.card ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hcard
    have h2S' : (2 : ℝ) ^ (S.card - 2) ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    have hE : Real.exp (-ϑ₀ * dsep) ≤ Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) := by
      rw [Real.exp_le_exp]
      linarith [mul_nonneg hϑ₀ hM]
    have he : Real.exp 4 ≤ Real.exp 6 := Real.exp_le_exp.2 (by norm_num)
    have hX : 0 ≤ Cd * M ^ 3 * Kpol * pβ :=
      mul_nonneg (mul_nonneg (mul_nonneg hCd (pow_nonneg hM 3)) hKpol) hpβ
    have hY : 0 ≤ CV * h_G ^ 2 * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCV (sq_nonneg _)) hpβ) (Real.exp_pos _).le
    have hZ : 0 ≤ αG * CV ^ 2 * h_G ^ 4 * pβ :=
      mul_nonneg (mul_nonneg (mul_nonneg hαG (sq_nonneg _)) (by positivity)) hpβ
    have F1 : (2 : ℝ) ^ S.card * (2 * Real.exp 4 * Real.exp (-ϑ₀ * dsep)) ≤
        2 ^ N * (4 * Real.exp 6 * Real.exp (-ϑ₀ * (dsep - 4 * M - 6))) :=
      mul_le_mul h2S (mul_le_mul (mul_le_mul (by norm_num) he (Real.exp_pos 4).le (by norm_num))
        hE (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)
    have F2 : (2 : ℝ) ^ (S.card - 2) * 2 ≤ 2 ^ N * 3 :=
      mul_le_mul h2S' (by norm_num) (by norm_num) (by positivity)
    have F3 : (2 : ℝ) ^ (S.card - 2) * Real.exp (-ϑ₀ * dsep) ≤
        2 ^ N * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) :=
      mul_le_mul h2S' hE (Real.exp_pos _).le (by positivity)
    have F1' := mul_le_mul_of_nonneg_right F1 hX
    have F2' := mul_le_mul_of_nonneg_right F2 hY
    have F3' := mul_le_mul_of_nonneg_right F3 hZ
    rw [hdecomp, hϖ, hCW]
    refine (norm_add_le _ _).trans ?_
    linarith [add_le_add hD hWS, F1', F2', F3']
  · rw [hϖ, hϖp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg (mul_nonneg (by positivity) hCW0) hpβ)
    linarith [mul_le_mul_of_nonneg_left hplace hϑ₀]

/-- **The terms with two or more cells of the jet expansion under the premises of
prop:interacting-mixed-logarithm** (QED3.tex 31a47c5 l.19299–19305 with l.18969–18989), a
REDUCTION: `weightedCoeffNorm_mixedJet_le_of_mixedLogarithm` with its premises `hmix` and `hϖ`
replaced by the premises of `norm_variableSetComponent_le_of_treeLog`, named first in the same
order, and its other hypotheses kept. WEAKER THAN THE PRINT as those two statements, said first:
the polynomial is the exponential polynomial of the Taylor polynomial of `𝒢_S`, whose image in the
jet ring is not identified with `e^{𝒢_S} - 1`; the holomorphy of `𝒢` on the open polydisc
`|t|_∞ < t_x/2`, its continuity on the closure and `0 ≤ κ ≤ 1` are hypotheses. Conclusion: for
`|S| ≥ 2`, `‖k_S‖_r ≤ 2ϖ_sep^+ ≤ κ̄_1^{N_*}` and `k_S` involves only the variables of `S`
(eq:interacting-error-jets, l.19299–19303, second clause). -/
theorem weightedCoeffNorm_mixedJet_le_of_treeLog {σ : Type*} [Fintype σ] [DecidableEq σ]
    {G D W V₀ : (σ → ℂ) → ℂ} {NG₁ ρG₁ : σ → (σ → ℂ) → ℝ} {NG₂ : σ → σ → (σ → ℂ) → ℝ}
    {d : σ → σ → ℝ} {αG ϑ₀ dsep qx CV h_G pβ M tx Cd Kpol rs L CW ϖ ϖp κ r : ℝ} {N : ℕ}
    (hrep : ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t = D t + W t - W 0)
    (hdet : ∀ S : Finset σ, 2 ≤ S.card → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖Function.variableSetComponent D S t‖ ≤
        2 ^ S.card * (2 * Real.exp 4 * Cd * M ^ 3 * Kpol * pβ * Real.exp (-ϑ₀ * dsep)))
    (hmixed : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖iteratedFDeriv ℂ 2 (W - V₀) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        2 * NG₂ c c' t + 2 * αG * NG₁ c t * ρG₁ c' t * Real.exp (-ϑ₀ * d c c'))
    (hN₁ : ∀ c, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      NG₁ c t ≤ qx * CV * h_G ^ 2 * pβ ∧ ρG₁ c t ≤ qx * CV * h_G ^ 2)
    (hN₂ : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      NG₂ c c' t + ‖iteratedFDeriv ℂ 2 V₀ t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        qx ^ 2 * CV * h_G ^ 2 * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)))
    (hplace : M * rs / (8 * L) - 1 ≤ dsep)
    (hW : AnalyticOnNhd ℂ W (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hV₀ : AnalyticOnNhd ℂ V₀ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (htx : 0 < tx) (hq : qx = 2 / tx) (hsep : ∀ c c', c ≠ c' → dsep ≤ d c c')
    (hNG₁ : ∀ c t, 0 ≤ NG₁ c t) (hρG₁ : ∀ c t, 0 ≤ ρG₁ c t) (hαG : 0 ≤ αG) (hϑ₀ : 0 ≤ ϑ₀)
    (hCV : 0 ≤ CV) (hpβ : 0 ≤ pβ) (hCd : 0 ≤ Cd) (hM : 0 ≤ M) (hKpol : 0 ≤ Kpol)
    (hN : Fintype.card σ ≤ N)
    (hCW : CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol)
    (hϖ : ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)))
    (hϖp : ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)))
    (hG : DifferentiableOn ℂ G (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGc : ContinuousOn G (Set.univ.pi fun _ : σ ↦ Metric.closedBall (0 : ℂ) (tx / 2)))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hjet : 2 * ϖp ≤ κ ^ Fintype.card σ)
    (hr : 0 ≤ r) (hrx : 2 * r ≤ tx / 2) (m m' : ℕ) (S : Finset σ) (hS : 2 ≤ S.card) :
    MvPolynomial.weightedCoeffNorm r
        (∑ k ∈ Finset.range m', MvPolynomial.C (((k + 1).factorial : ℂ)⁻¹) *
          (∑ n ∈ Finset.range (m + 1), ∑ v : Fin n → σ,
            MvPolynomial.C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
              (Function.variableSetComponent G S) 0 (fun l ↦ Pi.single (v l) 1)) *
                ∏ l, MvPolynomial.X (v l)) ^ (k + 1)) ≤ 2 * ϖp ∧
      MvPolynomial.weightedCoeffNorm r
        (∑ k ∈ Finset.range m', MvPolynomial.C (((k + 1).factorial : ℂ)⁻¹) *
          (∑ n ∈ Finset.range (m + 1), ∑ v : Fin n → σ,
            MvPolynomial.C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
              (Function.variableSetComponent G S) 0 (fun l ↦ Pi.single (v l) 1)) *
                ∏ l, MvPolynomial.X (v l)) ^ (k + 1)) ≤ κ ^ Fintype.card σ ∧
      (∑ k ∈ Finset.range m', MvPolynomial.C (((k + 1).factorial : ℂ)⁻¹) *
          (∑ n ∈ Finset.range (m + 1), ∑ v : Fin n → σ,
            MvPolynomial.C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
              (Function.variableSetComponent G S) 0 (fun l ↦ Pi.single (v l) 1)) *
                ∏ l, MvPolynomial.X (v l)) ^ (k + 1)).vars ⊆ S := by
  have h := norm_variableSetComponent_le_of_treeLog hrep hdet hmixed hN₁ hN₂ hplace hW hV₀ htx
    hq hsep hNG₁ hρG₁ hαG hϑ₀ hCV hpβ hCd hM hKpol hN hCW hϖ hϖp
  exact weightedCoeffNorm_mixedJet_le_of_mixedLogarithm h.1 h.2 htx hG hGc hκ0 hκ1 hjet hr hrx m m'
    S hS

end AbelianGauge
