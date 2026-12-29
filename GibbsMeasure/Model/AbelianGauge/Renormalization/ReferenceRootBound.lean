/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceThetaFinal
public import GibbsMeasure.Model.AbelianGauge.ReferenceCellResponse

/-!
# The terminal input at the reference roots

QED3.tex 31a47c5 eq:transfer-terminal-input (l.19808–19816): `Θ_4^{(0)} ≤ C_ref e^𝔢` and
`(1 + |c_2|) Θ_2^{(0)} ≤ C_ref e^𝔢` for the reference roots of the volume transfer, from
thm:interacting-reference-error, eq:interacting-final-terminal-error (l.19346–19354). The final
terminal error bounds `|∏_c (∂_{t_c}^m - c_m) ψ(0)|^{1/N_*}` for a function `ψ` of the marks of
the cells; the reference root `referenceRoot` is that quantity at the `(2L)³` reference cells and
the compensated generating function `ψ` of the zero-flux probe observables
(`referenceProduct_eq_centeredMixedDeriv`, the Wick product as a centred mixed derivative).

* `referenceRoot_le_of_smallFieldRepresentation`: the two bounds on `referenceRoot`, in the form
  of the premises `hΘ₄`, `hΘ₂` of `referenceWickBound_le_transferCU`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset MvPolynomial

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: as
`rpow_abs_centeredMixedDeriv_le_mul_rpow_of_smallFieldRepresentation` (the premises of
`norm_tensorFunctional_taylor_le_of_smallFieldRepresentation`, the abstract `G`, `Φ`, `L_c`,
`ℓ_0`, `c_2, c_4` real, `𝔢 ≥ 0`, the print's `r` and `κ̄_1` as hypotheses on `r` and `κ`), at the
cells `σ` of the reference torus, the list of all cells and the compensated generating function
`ψ` of the zero-flux probe observables, with `ψ = Φ` on the real box `|x_c| < t_x/2` a premise;
one constant `C_ref = 3·10⁵ C_b⁴ h^{1/8}` for both displays (the chain gives `3·10⁴` for
`m = 2`). **eq:transfer-terminal-input at the reference roots** (QED3.tex 31a47c5
l.19808–19816, from thm:interacting-reference-error, eq:interacting-final-terminal-error
l.19346–19354, proof l.19409–19420), a REDUCTION. PREMISES, named first: those of
`rpow_abs_centeredMixedDeriv_le_mul_rpow_of_smallFieldRepresentation` at
`σ = (Fin 3 → Fin (2L))`, `cs` the list of all cells and
`ψ(t) = e^{-v_η ∑_c (t_c/e)²/2} E⁽⁰⁾ e^{∑_c (t_c/e) X_c}`, `X_c = ⟨d â_c, F⟩` the probe
observables of the reference cells under the zero-flux law `E⁽⁰⁾ = cubicZeroFluxFieldLaw`;
NO premise of its own beyond the closed conditions of `referenceProduct_eq_centeredMixedDeriv`
(`2 ≤ n`, `w_i ≠ 0`, `w_0, w_3 ≥ 0`, `|ρ| < 1`, `q > 0`, `η > 0`, `β` of bounded support) and
`L ≥ 1`. CONCLUSION: `Θ_4 ≤ C_ref e^𝔢` and `(1 + |c_2|) Θ_2 ≤ C_ref e^𝔢`,
`Θ_m = referenceRoot n p L w ρ μ q η e c_m v β m`, `𝔢 = s(1/4 - 9ε) - 12ε`: at `q = e √η` the
premises `hΘ₄`, `hΘ₂` of `referenceWickBound_le_transferCU`. Proof: the reference product is the
centred mixed derivative of `ψ` (`referenceProduct_eq_centeredMixedDeriv`, [VT]
eq:external-Wick-product), and `N_* = (2L)³` is the number of cells. -/
theorem referenceRoot_le_of_smallFieldRepresentation (n p L : ℕ) [NeZero n] (hn : 2 ≤ n)
    (hL : 0 < L) {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0)
    (hw3 : 0 ≤ w (Fin.last 3)) {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {q : ℝ} (hq : 0 < q) {η : ℝ}
    (hη : 0 < η) (v : ProbeSpace) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    {r₀ : ℝ} (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {G : ((Fin 3 → Fin (2 * L)) → ℂ) → Ω → ℂ} {Φ Rsf Lc : ((Fin 3 → Fin (2 * L)) → ℂ) → ℂ}
    {ℓ₀ : ℂ → ℂ} {wc : (Fin 3 → Fin (2 * L)) → ℂ → Ω → ℂ}
    {tx ρc Bg r R M₁ κ s ϖ ϖp ν : ℝ}
    (hμ1 : P.real Set.univ ≤ 1)
    (hsf : ∀ t ∈ Set.univ.pi fun _ : Fin 3 → Fin (2 * L) ↦ Metric.ball (0 : ℂ) (tx / 2),
      Rsf t = ∫ x, Complex.exp (G t x) ∂P)
    (hΦ : ∀ t ∈ Set.univ.pi fun _ : Fin 3 → Fin (2 * L) ↦ Metric.ball (0 : ℂ) (tx / 2),
      Φ t = Rsf t + Lc t)
    (hLa : DifferentiableOn ℂ Lc
      (Set.univ.pi fun _ : Fin 3 → Fin (2 * L) ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hL4 : weightedCoeffNorm r
      (∑ b ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 → Fin (2 * L) ↦ 4),
        monomial b ((∑ j ∈ range (4 * Fintype.card (Fin 3 → Fin (2 * L)) + 1),
          ∑ u : Fin j → (Fin 3 → Fin (2 * L)),
          C (((j.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ j Lc 0 (fun l ↦ Pi.single (u l) 1)) *
            ∏ l, X (u l)).coeff b)) ≤ ν ^ Fintype.card (Fin 3 → Fin (2 * L)))
    (hmix : ∀ x (S : Finset (Fin 3 → Fin (2 * L))), 2 ≤ S.card →
      ∀ t : (Fin 3 → Fin (2 * L)) → ℂ, (∀ c, ‖t c‖ ≤ tx / 2) →
      ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ) (hϖ : ϖ ≤ ϖp)
    (hw1 : ∀ x c, DiffContOnCl ℂ (fun s ↦ wc c s x) (Metric.ball 0 R))
    (hw1M : ∀ x c, ∀ y ∈ Metric.sphere (0 : ℂ) R, ‖wc c y x‖ ≤ M₁)
    {e : ℝ}
    (hψ : ∀ x : (Fin 3 → Fin (2 * L)) → ℝ, (∀ i, |x i| < tx / 2) →
      ((Real.exp (-latticeVariance η β * (∑ a, (e⁻¹ * x a) ^ 2) / 2) *
        (∫ F, Real.exp (∑ a, e⁻¹ * x a *
          RandomField.pairing (referenceCellSample n p η v β fun i ↦ a i) F)
            ∂cubicZeroFluxFieldLaw n w ρ μ q) : ℝ) : ℂ) = Φ fun i ↦ (x i : ℂ))
    {c₂ c₄ : ℝ} (hc₂ : (c₂ : ℂ) = iteratedDeriv 2 (fun s ↦ Complex.exp (ℓ₀ s)) 0)
    (hc₄ : (c₄ : ℂ) = iteratedDeriv 4 (fun s ↦ Complex.exp (ℓ₀ s)) 0)
    (htx : 0 < tx)
    (hΦa : DifferentiableOn ℂ Φ
      (Set.univ.pi fun _ : Fin 3 → Fin (2 * L) ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGa : ∀ x, DifferentiableOn ℂ (fun t ↦ G t x)
      (Set.univ.pi fun _ : Fin 3 → Fin (2 * L) ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGc : ∀ x, ContinuousOn (fun t ↦ G t x)
      (Set.univ.pi fun _ : Fin 3 → Fin (2 * L) ↦ Metric.closedBall (0 : ℂ) (tx / 2)))
    (hGm : ∀ t, Measurable fun x ↦ G t x) (hρc : 0 < ρc) (hρx : ρc < tx / 2)
    (hGb : ∀ x (t : (Fin 3 → Fin (2 * L)) → ℂ), (∀ c, ‖t c‖ = ρc) →
      ‖Complex.exp (G t x)‖ ≤ Bg)
    (hG0 : ∀ x, G 0 x = 0) (hℓ₀0 : ℓ₀ 0 = 0)
    (hwc : ∀ c s x, wc c s x = G (Pi.single c s) x - ℓ₀ s)
    (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2)))
    (hN : DiffContOnCl ℂ (fun s ↦ Complex.exp (ℓ₀ s)) (Metric.ball 0 (4 * r)))
    (hN1 : ∀ y ∈ Metric.sphere (0 : ℂ) (4 * r), ‖Complex.exp (ℓ₀ y) - 1‖ ≤ 1 / 2)
    (hr : 0 < r) (hrR : 2 * r ≤ R) (hrx : 2 * r ≤ tx / 2) (hκ0 : 0 ≤ κ) (hM₁ : 2 * M₁ ≤ κ)
    (hκ1 : κ ≤ 1) (hs0 : 0 ≤ s) (hjet : 2 * ϖp ≤ κ ^ Fintype.card (Fin 3 → Fin (2 * L)))
    (hNκ : (Fintype.card (Fin 3 → Fin (2 * L)) : ℝ) * κ ^ (1 - s) ≤ 1 / 2) (hν : 0 ≤ ν)
    (hνκ : ν ≤ κ ^ s)
    {es Cb ε h : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hCb : 1 ≤ Cb)
    (hrdef : r = es ^ (3 * ε) / (4 * Cb)) (hκdef : κ = 6 * es ^ (1 / 4 - 9 * ε))
    (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hE : 0 ≤ s * (1 / 4 - 9 * ε) - 12 * ε) (hh : 1 ≤ h)
    (he : 0 < e) (hesh : es ≤ e * √h) :
    referenceRoot n p L w ρ μ q η e c₄ v β 4 ≤
        3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) ∧
      (1 + |c₂|) * referenceRoot n p L w ρ μ q η e c₂ v β 2 ≤
        3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
  have hcard : Fintype.card (Fin 3 → Fin (2 * L)) = (2 * L) ^ 3 := by simp
  have hN2 : 2 ≤ Fintype.card (Fin 3 → Fin (2 * L)) := by
    rw [hcard]
    exact (show 2 ≤ 2 * L by omega).trans (Nat.le_self_pow (by norm_num) _)
  have key := rpow_abs_centeredMixedDeriv_le_mul_rpow_of_smallFieldRepresentation hμ1 hsf hΦ
    hLa hL4 hmix hϖ hw1 hw1M hψ hc₂ hc₄ (Finset.nodup_toList Finset.univ)
    (fun i ↦ Finset.mem_toList.2 (Finset.mem_univ i)) htx hΦa hGa hGc hGm hρc hρx hGb hG0
    hℓ₀0 hwc hℓ₀ hN hN1 hr hrR hrx hκ0 hM₁ hκ1 hs0 hjet hNκ hN2 hν hνκ hes0 hes1 hCb hrdef
    hκdef hs1 hε hE hh he hesh
  have hexp : (1 : ℝ) / (Fintype.card (Fin 3 → Fin (2 * L)) : ℝ) =
      1 / ((2 * L : ℕ) : ℝ) ^ 3 := by
    rw [hcard, Nat.cast_pow]
  rw [hexp] at key
  obtain ⟨h4, h4', h2, h2'⟩ := key
  have hc : 0 ≤ Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg he.le _)
  refine ⟨?_, ?_⟩
  · rw [referenceRoot, referenceProduct_eq_centeredMixedDeriv n p L hn hw hw0 hw3 hρ μ hq hη e
      c₄ v hβ 4]
    exact h4.trans h4'
  · rw [referenceRoot, referenceProduct_eq_centeredMixedDeriv n p L hn hw hw0 hw3 hρ μ hq hη e
      c₂ v hβ 2]
    refine (h2.trans h2').trans ?_
    linarith

end AbelianGauge
