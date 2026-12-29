/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRatioMark
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellErrorTerminalRatio
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood

/-!
# The terminal ratio at several independent complex marks

QED3.tex 31a47c5 prop:interacting-factor (l.18078–18107: the normalized terminal ratio "has a
unique continuous logarithm `𝒢(t; θ, A)` that vanishes at zero"), on the polydisc of independent
complex marks (l.17926–17935), at the marked insertion `𝒞(t) = ∑_c t_c ĉ_c` read by
prop:interacting-complement (l.19067–19084, l.19190–19195): the logarithm exists on the whole
polydisc, for every real twist and every field of a given set at once, and on the axis of a cell
it is a continuous logarithm of the one-cell terminal ratio.

* `AffineSignedPerm.nestedPhaseMap_sum_mul_apply`: the nested phases of a finite complex linear
  combination.
* `AbelianGauge.analyticOnNhd_chamberTerminalDensity_sum_mark`: `t ↦ y_k^x(A; ∑_i t_i c_i)` is
  analytic where the fine block operator is invertible (REDUCTION on the analyticity of the
  interaction in the marks).
* `AbelianGauge.exists_log_chamberTerminalDensity_sum_mark_of_factor`: at one real field, the
  logarithm of the terminal ratio on the polydisc, from the factor form (REDUCTION).
* `AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_factor`: one function
  `𝒢(t; θ, A)` for every real twist `θ` and every field `A` of a set (REDUCTION).

WEAKER than the print, first: every statement is a REDUCTION. The factor form
`y(𝒞) = e^{-ε^v N³ + ∑_X 𝔓(X, 𝒞)} (det D_k(z₀, ψ₀) / det D_k(A_χ)) (1 + r)`, `‖r‖ ≤ δ/2`, at every
mark (the form of the conclusion of `exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark`,
whose hypotheses — the activity and mass bounds, the field rows, the terminal input and the
coarse inverse at the reference, the bounds along the curve, the factor and stop conditions —
stay premises through it), the analyticity of the interaction in the marks (l.18056–18059), the
invertibility of the fine block operator and of the reference, and the analyticity of
`t ↦ ∑_X 𝔓(X, 𝒞(t))` are premises. The density is the chamber step density
`chamberTerminalDensity` at the field `A + θ/(q N)`; its identification with a stop density at
an external connection is not made here.

## References

* QED3.tex 31a47c5: l.17926–17935, l.18056–18063, l.18078–18107, l.18124–18135,
  l.19067–19084, l.19190–19195.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AffineSignedPerm

/-- **The nested phases of a finite complex linear combination**:
`τ_k(∑_i x_i A_i) = ∑_i x_i τ_k(A_i)` (the complex linearity of the phase map). -/
theorem nestedPhaseMap_sum_mul_apply {n : ℕ} {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (L k : ℕ) (lift : X → (Fin (n + 1) → ℤ)) {σ : Type*}
    [Fintype σ] (x : σ → ℂ) (A : σ → CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (v : X × SignedPerm (Fin (n + 1))) :
    nestedPhaseMap p L k lift (fun z ↦ ∑ i, x i * A i z) v =
      ∑ i, x i * nestedPhaseMap p L k lift (A i) v := by
  have h : (fun z ↦ ∑ i, x i * A i z) = ∑ i, x i • A i := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]

end AffineSignedPerm

namespace AbelianGauge

/-- **The step density is analytic in several independent complex marks** (QED3.tex 31a47c5
l.18056–18063 and l.18074–18076, on the polydisc of independent marks l.17926–17935; the density
form l.18124–18130): REDUCTION, NOT the source statement. PREMISE, named first: a family `V(t)`
with value `I_k^x[m, 𝓔](H_k^ph A, ∑_i t_i c_i)` is analytic in `t ∈ ℂ^σ` on `S` (the print's
analyticity of the activity kernels in `(A, C)`, l.18052–18059). Hypotheses: the fine block
operator at `B(t) = H_k^ph A + ∑_i t_i c_i + A_χ` is invertible on `S`, and
`t ↦ ∑_X 𝔓(X, ∑_i t_i c_i)` is analytic on `S`. Discharged: the link and block phases of `B(t)`
are analytic in `t` (`nestedPhaseMap_sum_mul_apply`, and Osgood's lemma
`Differentiable.analyticAt_of_finiteDimensional`) and nonzero, the analyticity of the Berezin
integral in the operator entries (`analyticOnNhd_terminalDensity`) and the normalisation at
`D_k(A_χ)`. Conclusion: `t ↦ y_k^x(A; ∑_i t_i c_i)` is analytic on `S`, for complex `ε^v`; one
mark is `analyticOnNhd_chamberTerminalDensity_mul_mark`. -/
theorem analyticOnNhd_chamberTerminalDensity_sum_mark {ρ : ℝ} (hρ : 0 ≤ ρ) (μk : ℝ)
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
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {σ : Type*} [Fintype σ]
    (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {S : Set (σ → ℂ)}
    (V : (σ → ℂ) → ExteriorAlgebra.WeightedEven
      (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hVal : ∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μk L k N
      sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT A) (fun l ↦ ∑ i, t i * c i l))
    (hV : AnalyticOnNhd ℂ V S)
    (h𝔓 : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l)) S)
    (hF : ∀ t ∈ S, (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (chamberPhotonField L k N hT A + (fun l ↦ ∑ i, t i * c i l) +
        chamberSeamField T αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N hT A + (fun l ↦ ∑ i, t i * c i l) +
        chamberSeamField T αχ))).det ≠ 0) :
    AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m
      Pol 𝔓 𝓔 h𝓔 A (fun l ↦ ∑ i, t i * c i l)) S := by
  have h0 := chamberTerminalDensity_eq_div_mul_terminalDensity hρ μk hμ L hL k hk N sc hT cube q
    α αχ 0 m Pol 0 𝓔 h𝓔 A
  simp only [Pi.zero_apply, Finset.sum_const_zero, Complex.ofReal_zero] at h0
  simp only [chamberTerminalDensity_eq_exp_mul ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓, h0]
  refine (analyticOnNhd_const.add h𝔓).cexp.mul (analyticOnNhd_const.mul ?_)
  refine analyticOnNhd_terminalDensity (n := 2) (ZMod.torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk 0 N analyticOnNhd_const ?_ ?_ ?_ hF ?_
  · intro b t _
    simp only [linkPhaseC, Pi.add_apply]
    apply Differentiable.analyticAt_of_finiteDimensional
    fun_prop
  · intro t _ b
    exact Complex.exp_ne_zero _
  · intro v t _
    simp only [chamberSitePhase_add, Pi.mul_apply, Units.val_mul]
    simp only [chamberSitePhase, coe_expPhaseC, nestedPhaseMap_sum_mul_apply]
    apply Differentiable.analyticAt_of_finiteDimensional
    fun_prop
  · refine hV.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    apply ExteriorAlgebra.WeightedEven.val_injective
    exact hVal t

/-- **The logarithm of the terminal ratio on the polydisc of independent complex marks, from the
factor form: a REDUCTION** (QED3.tex 31a47c5 prop:interacting-factor l.18078–18107 at the marked
insertion `𝒞(t) = ∑_i t_i c_i`, l.19067–19084). PREMISES, named first: the factor form at every
mark of the polydisc `‖t‖_∞ < r`,
`y(t) = e^{-ε^v N³ + ∑_X 𝔓(X, 𝒞(t))} (det D_k(z₀(t), ψ₀(t)) / det D_k(A_χ)) (1 + r_t)` with
`‖r_t‖ ≤ δ/2` (the form of the conclusion of
`exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark` at the reference
`(z₀(t), ψ₀(t))`); a family `V(t)` with value `I_k^x[m, 𝓔](H_k^ph A, 𝒞(t))` analytic on the
polydisc (l.18056–18059). Hypotheses: `δ ≤ 1`; `t ↦ ∑_X 𝔓(X, 𝒞(t))` analytic on the polydisc;
the fine block operator invertible at `H_k^ph A + 𝒞(t) + A_χ` and the reference determinant
nonzero there. Discharged: `det D_k(A_χ) ≠ 0`, the analyticity of `y`
(`analyticOnNhd_chamberTerminalDensity_sum_mark`) and the interacting factor within `δ/2 < 1`
of one. Conclusion, with `y(t) = y_k^x(A; 𝒞(t))`: `y(0) ≠ 0`; the terminal ratio
`R_tm(t) = y(t)/y(0)` (eq:interacting-terminal-ratio l.18095–18101) has a logarithm `𝒢`
analytic on the polydisc with `𝒢(0) = 0` and `y(t) = y(0) e^{𝒢(t)}`, unique among the
continuous logarithms vanishing at `0` (`TerminalLog.exists_log_terminalRatio`); on the axis of
a cell `i`, `u ↦ 𝒢(u e_i)` is continuous on `|u| < r` with
`e^{𝒢(u e_i)} = y_k^x(A; u c_i) / y_k^x(A; 0 c_i)`, the one-cell terminal ratio. -/
theorem exists_log_chamberTerminalDensity_sum_mark_of_factor {ρ : ℝ} (hρ : 0 ≤ ρ) (μk : ℝ)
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
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {r δ : ℝ} (hr : 0 < r) (hδ : δ ≤ 1)
    (V : (σ → ℂ) → ExteriorAlgebra.WeightedEven
      (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hVal : ∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μk L k N
      sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT A) (fun l ↦ ∑ i, t i * c i l))
    (hV : AnalyticOnNhd ℂ V (Metric.ball 0 r))
    (h𝔓 : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l))
      (Metric.ball 0 r))
    (hF : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, (blockedOperatorC (n := 2) (ZMod.torusCast T)
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (chamberPhotonField L k N hT A + (fun l ↦ ∑ i, t i * c i l) +
        chamberSeamField T αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N hT A + (fun l ↦ ∑ i, t i * c i l) +
        chamberSeamField T αχ))).det ≠ 0)
    (z₀ : (σ → ℂ) → CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ)
    (ψ₀ : (σ → ℂ) → (Fin 3 → ZMod T) → ℂˣ)
    (hd : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, (coarseOperatorC (n := 2) (ZMod.torusCast T)
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (z₀ t) (ψ₀ t)).det ≠ 0)
    (hfac : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∃ r₁ : ℂ,
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A
          (fun l ↦ ∑ i, t i * c i l) =
        Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l)) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (z₀ t) (ψ₀ t)).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))).det) * (1 + r₁) ∧
        ‖r₁‖ ≤ δ / 2) :
    let y : (σ → ℂ) → ℂ := fun t ↦
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A
        (fun l ↦ ∑ i, t i * c i l)
    y 0 ≠ 0 ∧ ∃ G : (σ → ℂ) → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 r) ∧ G 0 = 0 ∧
      (∀ t ∈ Metric.ball (0 : σ → ℂ) r, y t = y 0 * Complex.exp (G t)) ∧
      (∀ G' : (σ → ℂ) → ℂ, ContinuousOn G' (Metric.ball 0 r) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 r) → G' 0 = 0 →
          Set.EqOn G' G (Metric.ball 0 r)) ∧
      ∀ i : σ, ContinuousOn (fun u : ℂ ↦ G (Pi.single i u)) (Metric.ball 0 r) ∧
        ∀ u ∈ Metric.ball (0 : ℂ) r, Complex.exp (G (Pi.single i u)) =
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A
              (fun l ↦ u * c i l) /
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A
              (fun l ↦ 0 * c i l) := by
  intro y
  have h0 : (0 : σ → ℂ) ∈ Metric.ball (0 : σ → ℂ) r := Metric.mem_ball_self hr
  have ha : (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
      (chamberSitePhase L k q (chamberSeamField T αχ))).det ≠ 0 :=
    (isUnit_det_coarseOperatorC_chamberSeamField isHermitian_chamberGamma
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL k hk hT hμ q
      αχ).ne_zero
  have hya : AnalyticOnNhd ℂ y (Metric.ball 0 r) :=
    analyticOnNhd_chamberTerminalDensity_sum_mark hρ μk hμ L hL k hk N sc hT cube q α αχ εv m
      Pol 𝔓 𝓔 h𝓔 A c V hVal hV h𝔓 hF
  have hf1 : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ‖y t /
      (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l)) *
        ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μk (z₀ t) (ψ₀ t)).det /
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberSeamField T αχ))).det)) - 1‖ < 1 := by
    intro t ht
    obtain ⟨r₁, hy, hr₁⟩ := hfac t ht
    have e : y t = _ := hy
    rw [e, mul_div_cancel_left₀ _
      (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (hd t ht) ha)), add_sub_cancel_left]
    linarith
  have hy0 : y 0 ≠ 0 := by
    obtain ⟨r₁, hy, hr₁⟩ := hfac 0 h0
    have e : y 0 = _ := hy
    rw [e]
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (hd 0 h0) ha)) ?_
    intro h1
    have h2 : r₁ = -1 := by linear_combination h1
    rw [h2, norm_neg, norm_one] at hr₁
    linarith
  obtain ⟨-, -, -, G, -, hGa, hGe, hG0, hGu⟩ :=
    AbelianGauge.TerminalLog.exists_log_terminalRatio (x₀ := (0 : σ → ℂ)) (Z := y)
      (δ := fun t ↦
        Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l)) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (z₀ t) (ψ₀ t)).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))).det))
      (𝔓 := fun _ ↦ 0) hr hya analyticOnNhd_const hf1 rfl
  have hGe' : Set.EqOn (Complex.exp ∘ G) (fun t ↦ y t / y 0) (Metric.ball 0 r) :=
    fun t ht ↦ by simpa using hGe ht
  have hGu' : ∀ G' : (σ → ℂ) → ℂ, ContinuousOn G' (Metric.ball 0 r) →
      Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 r) → G' 0 = 0 →
        Set.EqOn G' G (Metric.ball 0 r) := fun G' hc he h0' ↦
    hGu G' hc (fun t ht ↦ by simpa using he ht) h0'
  have hyG : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, y t = y 0 * Complex.exp (G t) := by
    intro t ht
    have h1 : Complex.exp (G t) = y t / y 0 := hGe' ht
    rw [h1, mul_div_cancel₀ _ hy0]
  have hmaps : ∀ i : σ, Set.MapsTo (fun u : ℂ ↦ (Pi.single i u : σ → ℂ)) (Metric.ball 0 r)
      (Metric.ball 0 r) := by
    intro i u hu
    simp only [Metric.mem_ball, dist_zero_right, Pi.norm_single] at hu ⊢
    exact hu
  have hsum : ∀ (i : σ) (w : ℂ), (fun l ↦ ∑ j, (Pi.single i w : σ → ℂ) j * c j l) =
      fun l ↦ w * c i l := by
    intro i w
    funext l
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  have hy1 : ∀ (i : σ) (w : ℂ), y (Pi.single i w) =
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A
        (fun l ↦ w * c i l) := by
    intro i w
    simp only [y]
    rw [hsum i w]
  refine ⟨hy0, G, hGa, hG0, hyG, hGu', fun i ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
  · have hc : Continuous (fun u : ℂ ↦ (Pi.single i u : σ → ℂ)) := by
      refine continuous_pi fun j ↦ ?_
      by_cases h : j = i
      · subst h
        simp only [Pi.single_eq_same]
        exact continuous_id'
      · simp only [Pi.single_eq_of_ne h]
        exact continuous_const
    exact hGa.continuousOn.comp hc.continuousOn (hmaps i)
  · have h1 : Complex.exp (G (Pi.single i u)) = y (Pi.single i u) / y 0 := hGe' (hmaps i hu)
    rw [h1, hy1 i u, show (0 : σ → ℂ) = Pi.single i 0 from (Pi.single_zero i).symm, hy1 i 0]

/-- **prop:interacting-factor at several marks, for every real twist and every field of a set:
one logarithm `𝒢(t; θ, A)`, a REDUCTION** (QED3.tex 31a47c5 l.18094–18107 on `𝔻(r) × ℝ³ × S`;
the form of `𝒢` read by prop:interacting-complement l.19081–19084 and by its proof
l.19190–19195). PREMISES, named first, at every real twist `θ` and every `A ∈ S`, at the field
`A_θ = A + θ/(q N)` (the twist `c_θ` on the coarse torus `(ℤ/N)³`): those of
`exists_log_chamberTerminalDensity_sum_mark_of_factor` (the factor form at every mark of the
polydisc against a reference `(z₀, ψ₀)` depending on `(θ, A)`, the interaction family `V(θ, A)`
analytic in the marks, the invertibility of the fine block operator and of the reference); the
analyticity of `t ↦ ∑_X 𝔓(X, 𝒞(t))`. WEAKER than the print, said first: the premises above; the
logarithm is chosen field by field, so the joint continuity in `(t, θ, A)` of l.18102–18104 is
not stated; the density is `chamberTerminalDensity` at `A_θ`, not identified here with a stop
density at an external connection. Conclusion: one `𝒢 : ℂ^σ → ℝ³ × V → ℂ` with
`𝒢(0; θ, A) = 0` for all `(θ, A)` and, for `A ∈ S`: `𝒢(·; θ, A)` analytic on the polydisc,
`y(A_θ; 𝒞(t)) = y(A_θ; 𝒞(0)) e^{𝒢(t; θ, A)}` for `|t_i| < r`, and on each cell axis the
continuity and the one-cell terminal ratio of
`exists_log_chamberTerminalDensity_sum_mark_of_factor`. -/
theorem exists_log_chamberTerminalDensity_twist_sum_mark_of_factor {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μk : ℝ) (hμ : 0 < μk) (L : ℕ) [NeZero L] (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {r δ : ℝ} (hr : 0 < r) (hδ : δ ≤ 1) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (h𝔓 : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l))
      (Metric.ball 0 r))
    (V : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
      ExteriorAlgebra.WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (z₀ : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
      CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ)
    (ψ₀ : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
      (Fin 3 → ZMod T) → ℂˣ)
    (hP : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
      (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V θ A t) = chamberStepInteraction ρ μk L k N
        sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT
          (fun l ↦ A l + θ l.dir / (q * N))) (fun l ↦ ∑ i, t i * c i l)) ∧
      AnalyticOnNhd ℂ (V θ A) (Metric.ball 0 r) ∧
      (∀ t ∈ Metric.ball (0 : σ → ℂ) r, (blockedOperatorC (n := 2) (ZMod.torusCast T)
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) +
          (fun l ↦ ∑ i, t i * c i l) + chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) +
          (fun l ↦ ∑ i, t i * c i l) + chamberSeamField T αχ))).det ≠ 0) ∧
      (∀ t ∈ Metric.ball (0 : σ → ℂ) r, (coarseOperatorC (n := 2) (ZMod.torusCast T)
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (z₀ θ A t) (ψ₀ θ A t)).det ≠ 0) ∧
      ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∃ r₁ : ℂ,
        chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
            (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) =
          Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l)) *
            ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (z₀ θ A t) (ψ₀ θ A t)).det /
              (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
                (linkPhaseC q (chamberSeamField T αχ))
                (chamberSitePhase L k q (chamberSeamField T αχ))).det) * (1 + r₁) ∧
          ‖r₁‖ ≤ δ / 2) :
    ∃ G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, G 0 (θ, A) = 0) ∧ ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
        AnalyticOnNhd ℂ (fun t ↦ G t (θ, A)) (Metric.ball 0 r) ∧
        (∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) →
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) *
              Complex.exp (G t (θ, A))) ∧
        ∀ i : σ, ContinuousOn (fun u : ℂ ↦ G (Pi.single i u) (θ, A)) (Metric.ball 0 r) ∧
          ∀ u ∈ Metric.ball (0 : ℂ) r, Complex.exp (G (Pi.single i u) (θ, A)) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ u * c i l) /
              chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ 0 * c i l) := by
  have key : ∀ x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
      ∃ g : (σ → ℂ) → ℂ, g 0 = 0 ∧ (x.2 ∈ S →
        AnalyticOnNhd ℂ g (Metric.ball 0 r) ∧
        (∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) →
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ x.2 l + x.1 l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ x.2 l + x.1 l.dir / (q * N)) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) *
              Complex.exp (g t)) ∧
        ∀ i : σ, ContinuousOn (fun u : ℂ ↦ g (Pi.single i u)) (Metric.ball 0 r) ∧
          ∀ u ∈ Metric.ball (0 : ℂ) r, Complex.exp (g (Pi.single i u)) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
                (fun l ↦ x.2 l + x.1 l.dir / (q * N)) (fun l ↦ u * c i l) /
              chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
                (fun l ↦ x.2 l + x.1 l.dir / (q * N)) (fun l ↦ 0 * c i l)) := by
    rintro ⟨θ, A⟩
    by_cases hA : A ∈ S
    · obtain ⟨hVal, hV, hF, hd, hfac⟩ := hP θ A hA
      obtain ⟨-, g, hga, hg0, hgy, -, hax⟩ :=
        exists_log_chamberTerminalDensity_sum_mark_of_factor hρ μk hμ L hL k hk N sc hT cube q α
          αχ εv m Pol 𝔓 𝓔 h𝓔 (fun l ↦ A l + θ l.dir / (q * N)) c hr hδ (V θ A) hVal hV h𝔓 hF
          (z₀ θ A) (ψ₀ θ A) hd hfac
      exact ⟨g, hg0, fun _ ↦ ⟨hga, fun t ht ↦ hgy t (mem_ball_zero_iff.2
        ((pi_norm_lt_iff hr).2 ht)), hax⟩⟩
    · exact ⟨0, rfl, fun h ↦ absurd h hA⟩
  choose g hg using key
  exact ⟨fun t x ↦ g x t, fun θ A ↦ (hg (θ, A)).1, fun θ A hA ↦ (hg (θ, A)).2 hA⟩

end AbelianGauge
