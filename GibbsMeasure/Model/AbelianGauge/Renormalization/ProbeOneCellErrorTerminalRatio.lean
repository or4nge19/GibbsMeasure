/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRatioMark
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellErrorFreeLogSeam
public import GibbsMeasure.Model.AbelianGauge.TerminalLogarithm
public import GibbsMeasure.Mathlib.Analysis.Matrix.AnalyticEntries

/-!
# The one-cell interacting error with the terminal logarithm and the interacting factor formed

QED3.tex 31a47c5 prop:interacting-factor (l.18078–18101) and prop:interacting-one-cell
(l.18210–18216, proof l.18353–18408), at the chamber step density `y_k^x(A; C)`:

* `AbelianGauge.exists_log_chamberTerminalDensity_div_of_factor`: from the factor form at every
  `t` of a disc and the determinant form of `g`, the interacting factor `f` is analytic with
  `|f - 1| ≤ δ/2`, and the terminal ratio `y(t)/y(0)` has a logarithm `𝒢`, analytic, vanishing
  at `0` and unique, with `e^𝒢 = e^{∑_X 𝔓(X, t c)} f(t)/f(0) e^g` (REDUCTION).
* `AbelianGauge.exists_log_terminalRatio_sub_oneCellFreeLog_of_seam`: with
  `exists_oneCellError_sub_oneCellFreeLog_of_seam`, the one-cell error `𝒢 - ℓ₀` at the
  antiperiodic seam is analytic on the disc, vanishes at `0` and is at most `3 e_*^{1/4-9ε}`,
  with `𝒢` the logarithm of the terminal ratio at the twisted field (REDUCTION).

## References

* QED3.tex 31a47c5: l.17409–17414, l.18056–18059, l.18078–18101, l.18168–18172,
  l.18186–18216, l.18353–18408.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction

namespace AbelianGauge

/-- **The logarithm of the terminal ratio at a complex mark from the factor form: a REDUCTION**
(QED3.tex 31a47c5 prop:interacting-factor l.18078–18101 and the normalized logarithm identity of
the proof of prop:interacting-one-cell l.18396–18407). PREMISES, named first: the factor form at
every `t` of the disc, `y(t) = e^{-ε^v N³ + ∑_X 𝔓(X, t c)} (d(t) / det D_k(A_χ)) (1 + r_t)` with
`‖r_t‖ ≤ δ/2` and `d(t) = det D_k(t c + C₀)` (the form of the conclusion of
`exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark` at that reference); the determinant
form `e^{g(t)} = d(t) / det D_k(C₀)` of `g` (the form of eq:interacting-free-coarse-log
l.18168–18172 when `g = g_D^θ` and `C₀ = c_θ + A_χ`); an even family `V(t)` with value
`I_k^x[m, 𝓔](H_k^ph A, t c)` analytic on the disc (the activity kernels analytic in `(A, C)`,
l.18056–18059). Hypotheses: `δ ≤ 1`; `t ↦ ∑_X 𝔓(X, t c)` analytic on the disc and zero at
`t = 0`; the fine block operator invertible at `B(t) = H_k^ph A + t c + A_χ` and at `t c + C₀`.
Discharged: `det D_k(A_χ) ≠ 0`, `d ≠ 0` on the disc (from the determinant form), the analyticity
of `y` and of `d`. Conclusion, with `y(t) = y_k^x(A; t c)` and the interacting factor
`f(t) = y(t) / (e^{-ε^v N³ + ∑_X 𝔓(X, t c)} d(t) / det D_k(A_χ))`: `f` is analytic (l.18088) with
`|f - 1| ≤ δ/2` on the disc (the form of eq:interacting-factor-bound l.18089–18092 at
`δ = e_*^{1/4-9ε}`); the ratio `R_tm(t) = y(t)/y(0)` (eq:interacting-terminal-ratio
l.18095–18101) has a logarithm `𝒢` analytic on the disc with `𝒢(0) = 0`, unique among the
continuous logarithms vanishing at `0`; and `e^{𝒢(t)} = e^{∑_X 𝔓(X, t c)} f(t)/f(0) e^{g(t)}`
(l.18396–18401). -/
theorem exists_log_chamberTerminalDensity_div_of_factor {ρ : ℝ} (hρ : 0 ≤ ρ) (μk : ℝ)
    (hμ : 0 < μk) (L : ℕ) [NeZero L] (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (c C₀ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {r δ : ℝ} (hr : 0 < r) (hδ : δ ≤ 1)
    (V : ℂ → ExteriorAlgebra.WeightedEven
      (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hVal : ∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μk L k N
      sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT A) (fun l ↦ t * c l))
    (hV : AnalyticOnNhd ℂ V (Metric.ball 0 r))
    (h𝔓 : AnalyticOnNhd ℂ (fun t : ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ t * c l)) (Metric.ball 0 r))
    (h𝔓0 : ∑ X ∈ Pol, 𝔓 X (fun l ↦ (0 : ℂ) * c l) = 0)
    (hF : ∀ t ∈ Metric.ball (0 : ℂ) r, (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (chamberPhotonField L k N hT A + (fun l ↦ t * c l) + chamberSeamField T αχ))
      (chamberSitePhase L k q
        (chamberPhotonField L k N hT A + (fun l ↦ t * c l) + chamberSeamField T αχ))).det ≠ 0)
    (hFr : ∀ t ∈ Metric.ball (0 : ℂ) r, (blockedOperatorC (n := 2) (ZMod.torusCast T)
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q ((fun l ↦ t * c l) + C₀))
      (chamberSitePhase L k q ((fun l ↦ t * c l) + C₀))).det ≠ 0)
    (g : ℂ → ℂ) :
    let y : ℂ → ℂ := fun t ↦
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A (fun l ↦ t * c l)
    let d : ℂ → ℂ := fun t ↦ (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q ((fun l ↦ t * c l) + C₀))
      (chamberSitePhase L k q ((fun l ↦ t * c l) + C₀))).det
    let d₀ : ℂ := (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q C₀)
      (chamberSitePhase L k q C₀)).det
    let a : ℂ := (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
      (chamberSitePhase L k q (chamberSeamField T αχ))).det
    let f : ℂ → ℂ := fun t ↦
      y t / (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (fun l ↦ t * c l)) * (d t / a))
    (∀ t ∈ Metric.ball (0 : ℂ) r, ∃ r₁ : ℂ,
      y t = Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (fun l ↦ t * c l)) * (d t / a) *
        (1 + r₁) ∧ ‖r₁‖ ≤ δ / 2) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (g t) = d t / d₀) →
    AnalyticOnNhd ℂ f (Metric.ball 0 r) ∧ (∀ t ∈ Metric.ball (0 : ℂ) r, ‖f t - 1‖ ≤ δ / 2) ∧
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 r) ∧ G 0 = 0 ∧
        Set.EqOn (Complex.exp ∘ G) (fun t ↦ y t / y 0) (Metric.ball 0 r) ∧
        (∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 r) →
          Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 r) → G' 0 = 0 →
            Set.EqOn G' G (Metric.ball 0 r)) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (G t) =
          Complex.exp (∑ X ∈ Pol, 𝔓 X (fun l ↦ t * c l)) * (f t / f 0) * Complex.exp (g t) := by
  intro y d d₀ a f hfac hg
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have ha : a ≠ 0 := (isUnit_det_coarseOperatorC_chamberSeamField isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL k hk hT hμ q
    αχ).ne_zero
  have hd : ∀ t ∈ Metric.ball (0 : ℂ) r, d t ≠ 0 := fun t ht h ↦ by
    have h1 := hg t ht
    rw [h, zero_div] at h1
    exact Complex.exp_ne_zero _ h1
  have hc0 : (fun l ↦ (0 : ℂ) * c l) + C₀ = C₀ := by
    funext l
    simp
  have hd00 : d 0 = d₀ := by
    simp only [d, d₀, hc0]
  have hf1 : ∀ t ∈ Metric.ball (0 : ℂ) r, ‖f t - 1‖ ≤ δ / 2 := by
    intro t ht
    obtain ⟨r₁, hy, hr₁⟩ := hfac t ht
    have hft : f t = 1 + r₁ := by
      change y t / (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (fun l ↦ t * c l)) *
        (d t / a)) = 1 + r₁
      rw [hy]
      exact mul_div_cancel_left₀ _
        (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (hd t ht) ha))
    rw [hft]
    simpa using hr₁
  have hya : AnalyticOnNhd ℂ y (Metric.ball 0 r) :=
    analyticOnNhd_chamberTerminalDensity_mul_mark hρ μk hμ L hL k hk N sc hT cube q α αχ εv m Pol
      𝔓 𝓔 h𝓔 A c V hVal hV h𝔓 hF
  have hza : ∀ e, AnalyticOnNhd ℂ (fun t : ℂ ↦ linkPhaseC q ((fun l ↦ t * c l) + C₀) e)
      (Metric.ball 0 r) := by
    intro b t _
    simp only [linkPhaseC, Pi.add_apply]
    apply Differentiable.analyticAt
    fun_prop
  have hψa : ∀ v, AnalyticOnNhd ℂ
      (fun t : ℂ ↦ ((chamberSitePhase L k q ((fun l ↦ t * c l) + C₀) v : ℂˣ) : ℂ))
      (Metric.ball 0 r) := by
    intro v t _
    simp only [chamberSitePhase_add, Pi.mul_apply, Units.val_mul]
    simp only [chamberSitePhase, coe_expPhaseC, nestedPhaseMap_mul_apply]
    apply Differentiable.analyticAt
    fun_prop
  have hda : AnalyticOnNhd ℂ d (Metric.ball 0 r) := by
    refine Matrix.analyticOnNhd_det fun i j ↦ ?_
    exact analyticOnNhd_coarseOperatorC_apply (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk hza (fun _ _ _ ↦ Complex.exp_ne_zero _) hψa
      hFr i j
  have hfa : AnalyticOnNhd ℂ f (Metric.ball 0 r) := fun t ht ↦
    (hya t ht).div (((analyticOnNhd_const.add h𝔓).cexp t ht).mul
      ((hda t ht).div analyticAt_const ha))
      (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (hd t ht) ha))
  obtain ⟨-, -, -, G, -, hGa, hGe, hG0, hGu⟩ :=
    AbelianGauge.TerminalLog.exists_log_terminalRatio (x₀ := (0 : ℂ)) (Z := y)
      (δ := fun t ↦ Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (fun l ↦ t * c l)) *
        (d t / a)) (𝔓 := fun _ ↦ 0) hr hya analyticOnNhd_const
      (fun t ht ↦ (hf1 t ht).trans_lt (by linarith)) rfl
  have hGe' : Set.EqOn (Complex.exp ∘ G) (fun t ↦ y t / y 0) (Metric.ball 0 r) :=
    fun t ht ↦ by simpa using hGe ht
  have hGu' : ∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 r) →
      Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 r) → G' 0 = 0 →
        Set.EqOn G' G (Metric.ball 0 r) := fun G' hc he h0' ↦
    hGu G' hc (fun t ht ↦ by simpa using he ht) h0'
  have hexp : ∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (G t) =
      Complex.exp (∑ X ∈ Pol, 𝔓 X (fun l ↦ t * c l)) * (f t / f 0) * Complex.exp (g t) := by
    intro t ht
    have h1 : Complex.exp (G t) = y t / y 0 := hGe' ht
    have hgt : Complex.exp (g t) = d t / d 0 := by
      rw [hd00]
      exact hg t ht
    have h2 : Complex.exp (∑ X ∈ Pol, 𝔓 X (fun l ↦ t * c l)) * (f t / f 0) *
        Complex.exp (g t) = y t / y 0 :=
      exp_sum_mul_div_mul_exp_eq_chamberTerminalDensity_div hρ μk hμ L hL k hk N sc hT cube q α
        αχ εv m Pol 𝔓 𝓔 h𝓔 A (fun u l ↦ u * c l)
        (fun u ↦ linkPhaseC q ((fun l ↦ u * c l) + C₀))
        (fun u ↦ chamberSitePhase L k q ((fun l ↦ u * c l) + C₀)) h𝔓0 (hd 0 h0) t hgt
    exact h1.trans h2.symm
  exact ⟨hfa, hf1, G, hGa, hG0, hGe', hGu', hexp⟩

section

open SimpleGraph EuclideanSpace

/-- **eq:interacting-one-cell-error with `𝒢` formed: a REDUCTION** (QED3.tex 31a47c5
prop:interacting-one-cell l.18210–18216, proof l.18353–18408, with prop:interacting-factor
l.18078–18101). PREMISES, named first: the factor form of `y(t) = y_k^x(A + c_θ; t ĉ)` at every
`t` of the disc against the reference `D_k(t ĉ + c_θ + A_χ)`,
`y(t) = e^{-ε^v ℓ_*³ + ∑_X 𝔓_*(X, t ĉ)} (det D_k(t ĉ + c_θ + A_χ) / det D_k(A_χ)) (1 + r_t)` with
`‖r_t‖ ≤ ½ e_*^{1/4-9ε}` (the form of the conclusion of
`exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark` at that reference); the
determinant form `e^{g_D^θ(t)} = det D_k(t ĉ + c_θ + A_χ) / det D_k(c_θ + A_χ)` on the disc
(eq:interacting-free-coarse-log l.18168–18172); an even family `V(t)` with value
`I_k^x[m, 𝓔](H_k^ph(A + c_θ), t ĉ)` analytic on the disc (the activity kernels analytic in
`(A, C)`, l.18056–18059). Hypotheses: the fine block operator invertible at
`H_k^ph(A + c_θ) + t ĉ + A_χ` and at `t ĉ + c_θ + A_χ` on the disc (the inverse construction,
l.17414); `e_*^{1/4-9ε} ≤ 1/8` (l.18083) and `52 B_1 e^{-c ℓ_*} ≤ e_*^{1/4-9ε}` (l.18193 at the
carrier's width), `e_* = q_k`. FORMED: `𝒢` is the logarithm of the terminal ratio
`R_tm(t) = y(t)/y(0)` (eq:interacting-terminal-ratio l.18095–18101), analytic on the disc,
vanishing at `0` and unique among the continuous logarithms vanishing at `0`
(`exists_log_chamberTerminalDensity_div_of_factor`). WEAKER than the print, said first: the
premises above; every item said first in `exists_oneCellError_sub_oneCellFreeLog_of_seam` (the
open carrier strip narrower than `τ_s`, the existential `C^F`, `γ^F`, `a'`, `ē₀`, one real twist
`θ`, the antiperiodic character `α_χ = π/q_k`). The twist is `c_θ = θ_μ/(q_k ℓ_*)` on the coarse
torus `(ℤ/ℓ_*)³`, `ℓ_* = L N`, and `θ_μ/(q_k L^k ℓ_*)` on the fine one. Conclusion:
`w_c = 𝒢 - ℓ₀` is analytic on the disc, vanishes at `0`, and `|w_c(t)| ≤ 3 e_*^{1/4-9ε}`
(eq:interacting-one-cell-error l.18213–18216). -/
theorem exists_log_terminalRatio_sub_oneCellFreeLog_of_seam {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧ ∃ a' : ℝ, 0 ≤ a' ∧
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) → 1 ≤ k →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 < q j ∧ q j ≤ ē₀ ∧ q j ≤ q k ∧
        ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
      0 < q k → q k ≤ 1 → αχ k = (fun _ ↦ Real.pi / q k) →
      0 < m₀ → (∀ j ≤ k, (L : ℝ) ^ j * m₀ ≤ 1) →
      ∀ {h h' cs εi g₁ p₀ x : ℝ}, 0 ≤ h → 0 ≤ h' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ h) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ h') →
      0 < cs → cs ≤ 1 / 8 → cs * (2 * √(h * h') + 6) ≤ (L : ℝ) ^ k * m₀ / 2 → 0 ≤ εi →
      cs + εi ≤ 1 / 4 → Real.exp (cs + εi) * h ≤ 8 →
      146 * (cs + εi) * responseScaleConst CF γF ≤ 1 / 2 →
      (blockPenaltyCoeff L k)⁻¹ + 4 / ((L : ℝ) ^ k * m₀) ≤ g₁ →
      ∀ {P : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))},
      (#P : ℝ) ≤ p₀ → εi ≤ x → 2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 →
      1 ≤ cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) {r M : ℝ}, 0 < r → (∀ l, |ĉ l| ≤ M) →
      (∀ (y : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (ν : Fin 3),
        ĉ ⟨y, ν⟩ ≠ 0 →
        torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) y ∈ P ∧
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (y + Pi.single ν 1) ∈ P) →
      r * (((L ^ k : ℕ) : ℝ) * M) ≤ q k ^ (-1 + ε) →
      (L : ℝ) ^ k * |q k| * r * M ≤ εi →
    let mj : ℕ → ℝ := fun _ ↦ m₀
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * m₀
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) → ℂ := fun X ζ ↦
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    let gD : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ) → ℂ → ℂ := fun C₀ t ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc C₀)
            (chamberSitePhase L k qc C₀))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀)))
            -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc C₀)
              (chamberSitePhase L k qc C₀)))) ^ i).trace / i
    ∀ (θ : Fin 3 → ℝ) (sc : ℕ)
      [LinearOrder ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc
        (Fin 2 ⊕ Fin 2))]
      (cube : ChamberSite (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) →
        Fin 3 → ZMod (L * chamberFlowSide L m T K k))
      (α : ℝ) (εv mc : ℂ)
      (𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
      (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
      (A : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)
      (V : ℂ → ExteriorAlgebra.WeightedEven (Pi.basisFun ℂ
        (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)) 1),
    let Aθ : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ :=
      fun l ↦ A l + θ l.dir / (q k * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    let C₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ :=
      (fun l : LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) ↦
        ((θ l.dir / (q k * ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ)) :
          ℝ) : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
          fun _ ↦ Real.pi / q k
    let y : ℂ → ℂ := fun t ↦
      chamberTerminalDensity ρ μ L k (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α
        αc εv mc (connectedPolymers (L * chamberFlowSide L m T K k)) 𝔓X 𝓔 h𝓔 Aθ
        (fun l ↦ t * (ĉ l : ℂ))
    let d : ℂ → ℂ := fun t ↦ (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))).det
    let d₀ : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC qc C₀)
      (chamberSitePhase L k qc C₀)).det
    let a : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc
        (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))).det
    (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μ L k
      (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α αc mc
      (connectedPolymers (L * chamberFlowSide L m T K k)) 𝓔
      (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ)
      (fun l ↦ t * (ĉ l : ℂ))) →
    AnalyticOnNhd ℂ V (Metric.ball 0 r) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, (blockedOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ +
        (fun l ↦ t * (ĉ l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ +
          (fun l ↦ t * (ĉ l : ℂ)) +
          chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))).det ≠ 0) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, (blockedOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))).det ≠ 0) →
    q k ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
    52 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
        Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))) ≤
      q k ^ (1 / 4 - 9 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, ∃ r₁ : ℂ,
      y t = Complex.exp (-(εv * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℂ) ^ 3) +
        𝔓 ĉ t) * (d t / a) * (1 + r₁) ∧ ‖r₁‖ ≤ 1 / 2 * q k ^ (1 / 4 - 9 * ε)) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (gD C₀ t) = d t / d₀) →
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 r) ∧ G 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ G) (fun t ↦ y t / y 0) (Metric.ball 0 r) ∧
      (∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 r) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 r) → G' 0 = 0 →
          Set.EqOn G' G (Metric.ball 0 r)) ∧
      AnalyticOnNhd ℂ (fun t ↦ G t - ℓ₀ ĉ t) (Metric.ball (0 : ℂ) r) ∧ G 0 - ℓ₀ ĉ 0 = 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r, ‖G t - ℓ₀ ĉ t‖ ≤ 3 * q k ^ (1 / 4 - 9 * ε) := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, H⟩ :=
    exists_oneCellError_analyticOnNhd_and_norm_le_of_seam_probe hρ (bl := 1 / 2) (by norm_num)
  obtain ⟨a', ha', ē₀, hē₀, D⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul hρ hρ1 L hL hL5 hε
      (αh := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, a', ha', ē₀, hē₀, ?_⟩
  intro m T K k hLM hodd h4 hthr hlev hk q m₀ αχ hq0 hqk0 hqk1 hαk hm₀ hm1 h h' cs εi g₁ p₀ x
    hh hh' hhop hhop' hcs hcs8 hcsμ hεi h4' hθh hsmall hg₁ P hP hεx hcond hτ ĉ r M hr hM hĉP
    hrad hrM mj ej μ qc αc 𝔓X 𝔓 ℓ₀ gD θ sc _ _ cube α εv mc 𝓔 h𝓔 A V Aθ C₀ y d d₀ a hVal hV hF
    hFr hs₃ hcδ hfac hgD
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hb : (1 / 2 : ℝ) ≤ blockPenaltyCoeff (L : ℝ) k := by
    refine le_trans ?_ (sub_le_blockPenaltyCoeff hL1 hk)
    have h2 : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
    have h3 : (L : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
    linarith
  have hP𝔓 : AnalyticOnNhd ℂ (𝔓 ĉ) (Metric.ball (0 : ℂ) r) :=
    D m T K k hLM hodd h4 hthr hlev mj ej αχ
      (fun j hj ↦ ⟨hm₀.le, by
        change m₀ ≤ 1 / ((L ^ j : ℕ) : ℝ)
        rw [Nat.cast_pow, le_div_iff₀ (pow_pos hL0 j)]
        linarith [hm1 j hj.le], (hq0 j hj).1, (hq0 j hj).2.1, (hq0 j hj).2.2.2⟩)
      (fun _ ↦ q k ^ (-1 + ε))
      (fun j hj ↦ ⟨Real.rpow_le_rpow_of_nonpos (hq0 j hj).1 (hq0 j hj).2.2.1 (by linarith),
        le_rfl⟩)
      (Real.rpow_pos_of_pos hqk0 _) ĉ r
      (fun l ↦ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM l)
        (Nat.cast_nonneg _)) hr.le).trans hrad)
  have h𝔓0 : 𝔓 ĉ 0 = 0 := by
    have h0 : (fun l ↦ (0 : ℂ) * (ĉ l : ℂ)) = 0 := by
      funext l
      simp
    simp only [𝔓]
    rw [h0]
    exact Finset.sum_eq_zero fun X _ ↦ accumulatedDeterminant_flow_apply_zero L m T K _ k X
  have hℓ : ∀ t, ℓ₀ ĉ t = 𝔓 ĉ t +
      gD (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
        fun _ ↦ Real.pi / q k) t := by
    intro t
    rw [← hαk]
  have hδ1 : q k ^ (1 / 4 - 9 * ε) ≤ 1 := hs₃.trans (by norm_num)
  obtain ⟨hfc, hf, G, hGa, hG0, hGe, hGu, hexp⟩ :=
    exists_log_chamberTerminalDensity_div_of_factor hρ.le μ (mul_pos (pow_pos hL0 k) hm₀) L
      (by omega) k hk (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α αc εv mc
      (connectedPolymers (L * chamberFlowSide L m T K k)) 𝔓X 𝓔 h𝓔 Aθ (fun l ↦ (ĉ l : ℂ)) C₀ hr
      hδ1 V hVal hV hP𝔓 h𝔓0 hF hFr (gD C₀)
      (fun t ht ↦ by
        obtain ⟨r₁, hy, hr₁⟩ := hfac t ht
        exact ⟨r₁, hy, hr₁.trans_eq (by ring)⟩) hgD
  obtain ⟨h1, h2, h3⟩ := H (L := L) (k := k) (N := L ^ m * chamberFlowSide L m T K k) hL hb
    (blockPenaltyCoeff_le_one hL1 hk) (mul_pos (pow_pos hL0 k) hm₀) (hm1 k le_rfl) hh hh' hhop
    hhop' hcs hcs8 hcsμ hεi h4' hθh hsmall hg₁ hP hεx hcond hτ hqk0.ne' ĉ hr hM hĉP hrM θ hδ1
    hcδ hGa hP𝔓 hfc.continuousOn hf hG0 h𝔓0 hexp
  refine ⟨G, hGa, hG0, hGe, hGu, ?_, ?_, fun t ht ↦ ?_⟩
  · have e : (fun t ↦ G t - ℓ₀ ĉ t) = fun t ↦ G t - (𝔓 ĉ t +
        gD (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
          fun _ ↦ Real.pi / q k) t) := funext fun t ↦ by rw [hℓ]
    rw [e]
    exact h1
  · rw [hℓ]
    exact h2
  · rw [hℓ]
    exact h3 t ht

end

end AbelianGauge
