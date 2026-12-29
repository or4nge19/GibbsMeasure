/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPerturbationCalibration

/-!
# prop:interacting-factor at a complex mark, against the complex reference

QED3.tex 31a47c5 prop:interacting-factor (l.18078–18092, proof l.18110–18120) through
lem:terminal-common-perturbation (l.14899–14918) at a mark `C ∈ 𝔛_k`: the Gaussian reference is
the complex coarse operator `D_k(c_θ + C)` (l.14907), its inverse `K_C` has `‖K_C‖_op ≤ g_1`
(eq:interacting-complex-covariance l.17807–17823), and the first factor condition
`4 C₀ ℓ³ g_1 ≤ e^{-1/4+ε}` (l.18081) gives rows of `K_C` at most `a_2` and `a_2 ≥ 1` (l.18113).
The field rows and the terminal input enter at the complex points of the segment
`s 𝒜⁰ + c_θ + C` (l.14878–14882), where the print takes them from the table on `𝒲 ⊂ G̃_*`
(eq:interacting-terminal-input l.17409–17414, eq:interacting-global-field-rows l.17416–17427).

* `AffineSignedPerm.exists_terminalDensity_eq_mul_one_add_of_complexCovariance`: a coarse datum
  against any invertible reference with `‖D⁻¹‖_op ≤ g_1` (REDUCTION on the interaction bound).
* `AbelianGauge.exists_chamberTerminalDensity_eq_mul_one_add_of_complexCovariance`: the chamber
  step density at any mark `C` against such a reference (REDUCTION on the interaction bound).
* `weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_reference`:
  lem:terminal-common-perturbation at the step data against a complex reference (REDUCTION).
* `AbelianGauge.exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark`: the composition,
  the factor bound of prop:interacting-factor at a complex mark (REDUCTION).

WEAKER than the print, first: every statement is a REDUCTION. The activity and mass bounds, the
field rows at `B = 𝒜 + C + A_χ`, the terminal input and the inverse bound `g_1` at the reference
are premises (the print derives them on `𝒲` from the flow and the inverse construction); the
reference is any `(z₀, ψ₀)` joined to `B` by the curve of the step lemma, not yet `D_k(c_θ + C)`
at the real split `𝒜 = 𝒜⁰ + c_θ` (l.14871–14874); no analyticity clause.

## References

* QED3.tex 31a47c5: l.14871–14953, l.17405–17427, l.17784, l.17807–17823, l.18064–18130.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
  ExteriorAlgebra
open AbelianGauge.Extraction
open scoped NNReal Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)] {wt : (B × s) ×ₗ Fin 2 → ℝ} [Fact (∀ q, 0 < wt q)]

/-- **The terminal density against a complex reference, from the interaction bound** (QED3.tex
31a47c5 lem:terminal-common-perturbation l.14912–14918 and the proof of prop:interacting-factor
l.18110–18120): REDUCTION, NOT the source statement. PREMISE, named first: `hV`, the first line
of eq:term-terminal-interaction-bound (l.14948–14950) against the reference `D(z₀, ψ₀)`, at the
weight `a₂ = C₀⁻¹ e^{-1/4+ε}` (`hwt`, l.14917). Weaker than the print, first: the premise; a
coarse datum in the place of `Z_tm`; `D(z₀, ψ₀)` invertible with `‖D(z₀, ψ₀)⁻¹‖_op ≤ g₁` is a
hypothesis (eq:interacting-complex-covariance l.17819–17823), as are `g₁ ≥ 1` (the print's
`g_1 = b_-⁻¹ + 4/μ_-`, l.17784, has it), the first factor condition `4 C₀ ℓ³ g₁ ≤ e^{-1/4+ε}`
(l.18081), `|B × s| ≤ 4 ℓ³` (l.18072–18073) and the second and third stop conditions
(l.14834–14837). Discharged: the rows of `K = D(z₀, ψ₀)⁻¹` at most `a₂` and `a₂ ≥ 1`
(l.18113), the crude Gaussian bound eq:interacting-crude-Gaussian (l.14914–14916) and
`e^x - 1 ≤ 2x` (l.18120). Conclusion: `Y = e^{-ε^v ℓ³} (det D(z₀, ψ₀) / det D(1, 1)) (1 + r)`
with `‖r‖ ≤ ½ e^{1/4-9ε}`; at `D(z₀, ψ₀) = D_*(c_θ + C)` the factor `1 + r` is the print's
`f_int = Z_tm / det D_*(c_θ + C)` (l.18068–18070). -/
theorem exists_terminalDensity_eq_mul_one_add_of_complexCovariance
    (z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ₀ : X → ℂˣ)
    (hD₀ : IsUnit (coarseOperatorC p γ w ρ β η b μ z₀ ψ₀).det) {g₁ : ℝ}
    (hK : ‖(coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)⁻¹‖ ≤ g₁) (hg₁ : 1 ≤ g₁)
    {e ε C₀ cκ cfl : ℝ} {ℓ : ℕ} (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀)
    (hℓ : 1 ≤ ℓ) (hcard : (Fintype.card (B × s) : ℝ) ≤ 4 * (ℓ : ℝ) ^ 3) (hcκ : 0 ≤ cκ)
    (hcfl : 0 ≤ cfl) (hwt : ∀ q, wt q = C₀⁻¹ * e ^ (-(1 / 4) + ε))
    (hg : 4 * C₀ * (ℓ : ℝ) ^ 3 * g₁ ≤ e ^ (-(1 / 4) + ε))
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (ℓ : ℝ) ^ 3 ≤ e ^ (-ε))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8) (εv : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ : X → ℂˣ) (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1)
    (hV : weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) wt
        (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ -
          coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)) +
        ‖WeightedEven.reweight _ 1 wt V‖ ≤
      (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (ℓ : ℝ) ^ 3) :
    ∃ r : ℂ, terminalDensity p γ w ρ β η b μ εv ℓ 0 z ψ V =
        Real.exp (-(εv * (ℓ : ℝ) ^ 3)) *
          ((coarseOperatorC p γ w ρ β η b μ z₀ ψ₀).det /
            (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det) * (1 + r) ∧
      ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  have hC0 : 0 < C₀ := by linarith
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hl3 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 3 := one_le_pow₀ hℓ'
  have ha : 4 * (ℓ : ℝ) ^ 3 * g₁ ≤ C₀⁻¹ * e ^ (-(1 / 4) + ε) := by
    have h := mul_le_mul_of_nonneg_left hg (inv_nonneg.2 hC0.le)
    rwa [show C₀⁻¹ * (4 * C₀ * (ℓ : ℝ) ^ 3 * g₁) = C₀⁻¹ * C₀ * (4 * (ℓ : ℝ) ^ 3 * g₁) by ring,
      inv_mul_cancel₀ hC0.ne', one_mul] at h
  have h1 : (1 : ℝ) ≤ 4 * (ℓ : ℝ) ^ 3 * g₁ := by
    have := one_le_mul_of_one_le_of_one_le hl3 hg₁
    linarith
  have hrow : ∀ j, ∑ k, ‖(coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)⁻¹ j k‖ ≤ wt (toLex (j, 0)) :=
    fun j ↦ by
      rw [hwt]
      calc _ ≤ ∑ _k : B × s, g₁ :=
            sum_le_sum fun k _ ↦ (norm_apply_le_l2_opNorm _ j k).trans hK
        _ = Fintype.card (B × s) * g₁ := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ 4 * (ℓ : ℝ) ^ 3 * g₁ := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ ≤ _ := ha
  have hbar : ∀ j : B × s, 1 ≤ wt (toLex (j, 1)) := fun j ↦ by
    rw [hwt]
    exact h1.trans ha
  have hexp := (AbelianGauge.termStop_interaction_le (CK := 0) (Kpol := cκ) he0 he1 hε0 hC₀
    (Nat.cast_nonneg ℓ) le_rfl (by positivity) hcκ le_rfl hcfl hs₂ hs₃).2.2.2.2.2
  have hcr := WeightedEven.norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le_exp_norm
    (w := wt) (coarseOperatorC p γ w ρ β η b μ z ψ) (coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)
    (by convert hD₀) (by convert hrow) hbar (WeightedEven.reweight _ 1 wt V)
  rw [WeightedEven.val_exp_reweight] at hcr
  have hfin : ‖berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ)) *
        WeightedEven.val _ 1 (NormedSpace.exp V)) /
      (coarseOperatorC p γ w ρ β η b μ z₀ ψ₀).det - 1‖ ≤
      Real.exp (weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) wt
        (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ -
          coarseOperatorC p γ w ρ β η b μ z₀ ψ₀)) +
        ‖WeightedEven.reweight _ 1 wt V‖) - 1 := by
    convert hcr using 4
    congr!
  have hx0 : 0 ≤ (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (ℓ : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_pos_of_pos he0 _).le)
      (pow_nonneg (Nat.cast_nonneg ℓ) 3)
  have hr := hfin.trans ((sub_le_sub_right (Real.exp_le_exp.2 hV) 1).trans (hexp _ hx0 le_rfl))
  have hdet : (coarseOperatorC p γ w ρ β η b μ z₀ ψ₀).det ≠ 0 := hD₀.ne_zero
  have key : ∀ a d E Y : ℂ, d ≠ 0 → a⁻¹ * E * Y = E * (d / a) * (1 + (Y / d - 1)) :=
    fun a d E Y hd ↦ by
      rw [add_sub_cancel, div_eq_mul_inv, div_eq_mul_inv]
      linear_combination (-(a⁻¹ * E * Y)) * mul_inv_cancel₀ hd
  refine ⟨_, ?_, hr⟩
  rw [terminalDensity_eq_mul_berezin, add_zero, Complex.ofReal_exp]
  exact key _ _ _ _ hdet

end AffineSignedPerm

namespace AbelianGauge

/-- **The step density at a mark against a complex reference, from the interaction bound**
(QED3.tex 31a47c5 prop:interacting-factor l.18088–18091 with its proof l.18110–18120 and the
density form l.18124–18130): REDUCTION, NOT the source statement. PREMISE, named first: `hV`,
the first line of eq:term-terminal-interaction-bound (l.14948–14950) at the step data against the
reference `D_k(z₀, ψ₀)`. Weaker than the print, first: the premise; `D_k(z₀, ψ₀)` invertible
with `‖D_k(z₀, ψ₀)⁻¹‖_op ≤ g₁` and `g₁ ≥ 1` are hypotheses (eq:interacting-complex-covariance
l.17819–17823, `g_1` of l.17784), as are the first factor condition `4 C₀ N³ g₁ ≤ e^{-1/4+ε}`
(l.18081) and the second and third stop conditions (l.14834–14837); `k ≥ 1`. Discharged: the
chamber data and `det D_k(1, 1) ≠ 0`. Conclusion, for complex `ε^v` and any mark `C`:
`y_k^x(A; C) = e^{-ε^v N³ + ∑_X 𝔓(X, C)} (det D_k(z₀, ψ₀) / det D_k(A_χ)) (1 + r)` with
`‖r‖ ≤ ½ e^{1/4-9ε}`. -/
theorem exists_chamberTerminalDensity_eq_mul_one_add_of_complexCovariance {ρ : ℝ} (hρ : 0 ≤ ρ)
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
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (z₀ : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ) (ψ₀ : (Fin 3 → ZMod T) → ℂˣ)
    (hD₀ : IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk z₀ ψ₀).det) {g₁ : ℝ}
    (hK : ‖(coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk z₀ ψ₀)⁻¹‖ ≤ g₁) (hg₁ : 1 ≤ g₁)
    {e ε C₀ cκ cfl : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀)
    (hcκ : 0 ≤ cκ) (hcfl : 0 ≤ cfl) (hg : 4 * C₀ * (N : ℝ) ^ 3 * g₁ ≤ e ^ (-(1 / 4) + ε))
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (hwt : ∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε))
    (hV : weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) wt
        (gaussianForm (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ)) -
        coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk z₀ ψ₀)) +
        ‖WeightedEven.reweight (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 wt
          ⟨chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔
            (chamberPhotonField L k N hT A) C,
          chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α αχ m Pol h𝓔 _ C⟩‖ ≤
      (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (N : ℝ) ^ 3) :
    ∃ r : ℂ, chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
        Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk z₀ ψ₀).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))).det) * (1 + r) ∧
      ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hcard : (Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) : ℝ) ≤ 4 * (N : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_sum,
      Fintype.card_fin]
    push_cast
    linarith
  obtain ⟨r, hr, hr'⟩ :=
    AffineSignedPerm.exists_terminalDensity_eq_mul_one_add_of_complexCovariance (n := 2)
      (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μk z₀ ψ₀ hD₀ hK hg₁ he0 he1 hε0 hC₀ hN1 hcard hcκ hcfl hwt hg hs₂
      hs₃ 0 _ _ _ hV
  have h0 := chamberTerminalDensity_eq_div_mul_terminalDensity hρ μk hμ L hL k hk N sc hT cube q
    α αχ 0 m Pol 0 𝓔 h𝓔 A C
  simp only [Pi.zero_apply, Finset.sum_const_zero, Complex.ofReal_zero] at h0
  have hD1 := det_coarseOperatorC_one_ne_zero hρ L hL k hk N hT hμ
  have key : ∀ E dχ d₁ dt R : ℂ, d₁ ≠ 0 → E * (d₁ / dχ * (dt / d₁ * R)) = E * (dt / dχ) * R :=
    fun E dχ d₁ dt R h ↦ by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      linear_combination (E * dt * dχ⁻¹ * R) * mul_inv_cancel₀ h
  refine ⟨r, ?_, hr'⟩
  rw [chamberTerminalDensity_eq_exp_mul, h0, hr]
  simp only [zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  exact key _ _ _ _ _ hD1

/-- **lem:terminal-common-perturbation at the step data against a complex reference** (QED3.tex
31a47c5, the first line of eq:term-terminal-interaction-bound l.14947–14953 from the table
l.14929–14946, at a complex mark `C ∈ 𝔛_k`, l.14903–14910; `C₀² ≥ C_K = 226 𝒮²` l.14900,
l.17442): REDUCTION, NOT the source statement. PREMISES, named first: the activity bound
`‖𝓔‖ ≤ e^{1/4-7ε}` with `(𝒜, C)` in its domain and `|m| ≤ e^{3/4-8ε}` (l.14901–14902); the field
rows of both substitutions at the complex point `B = 𝒜 + C + A_χ`
(eq:interacting-global-field-rows l.17424–17427, on `𝒲`); the terminal input at the reference,
`F(z₀, ψ₀)` invertible with `‖F(z₀, ψ₀)⁻¹‖ ≤ 𝒮` (eq:interacting-terminal-input l.17409–17414, on
`𝒲`). Weaker than the print, first: the premises; the reference is any complex `(z₀, ψ₀)` joined
to `B` by the curve `s ↦ (z₀ e^{s c}, ψ₀ e^{s d})` whose local data (charges `|c| ≤ η ε_B` and
phase direction `|d| ≤ (3/2) ε_B` on the blocks of `P`, `θ h ≤ 8`, the phase bounds `e^{3𝔦/2}`,
`146 ε_B 𝒮 ≤ 1/2`) are hypotheses, where the print has `D_k(c_θ + C)` and the segment
`s 𝒜⁰ + c_θ + C ⊂ 𝒲` (l.14878–14882); the photon bound `ε_B ≤ e^{1-ε}/2`, `h ≥ e^{-1/4+ε}` on
every leg, the third stop condition, the cube count and `|cubes| ≤ N³` are hypotheses; `k ≥ 1`.
The constant is the print's `226 𝒮² ≤ C₀²`. Conclusion, at `a_2 = C₀⁻¹ e^{-1/4+ε}` (l.14918) and
for every even `V` whose value is `I_k^x[m, 𝓔](𝒜, C)`: the coefficient norm of
`⟨Ψ̄, (D_k(B) - D_k(z₀, ψ₀)) Ψ⟩` plus `‖V‖_{a_2}` is at most `(2C₀ + c_κ + 4) e^{1/4-8ε} N³`. -/
theorem weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_reference
    (ρ μk : ℝ) (L : ℕ) [NeZero L] (hL1 : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {e ε C₀ cκ : ℝ}
    {h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ} {κ : ℝ} {d : Finset Cb → ℝ}
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hE : activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε))) (hζ : (𝒜, C) ∈ dom)
    (hm : ‖m‖ ≤ e ^ (3 / 4 - 8 * ε))
    (hH : ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
      (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α (𝒜 + C + chamberSeamField T αχ)) i j‖ ≤ C₀)
    (hHb : ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
      (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α (-(𝒜 + C + chamberSeamField T αχ))) i j‖ ≤ C₀)
    (z₀ : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ) (ψ₀ : (Fin 3 → ZMod T) → ℂˣ)
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk z₀ ψ₀).det)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk z₀ ψ₀)⁻¹ : ℝ) ≤ 𝒮)
    {c : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ} {U : ℂ → (Fin 3 → ZMod T) → ℂˣ}
    (dph : (Fin 3 → ZMod T) → ℂ)
    (hzB : linkPhaseC q (𝒜 + C + chamberSeamField T αχ) = fun l ↦ z₀ l * Complex.exp (c l))
    (hψB : chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ) = ψ₀ * U 1)
    {P : Finset (Fin 3 → ZMod N)} {εB θ hop 𝔦 : ℝ} (hεB0 : 0 ≤ εB) (hθ : 0 ≤ θ)
    (hop0 : 0 ≤ hop) (hθh : θ * hop ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcP : ∀ x, bondChargeC (ZMod.torusCast T) c x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ P ∧
        torusBlockIndex (L ^ k) N
          (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈ P)
    (hcε : ∀ x, ‖bondChargeC (ZMod.torusCast T) c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB)
    (hhop : ∀ (r : SignedPerm (Fin 3)) (σ : Fin 2 ⊕ Fin 2),
      ∑ σ', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) σ σ'‖ ≤ hop)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * dph x))
    (hd : ∀ x, ‖dph x‖ ≤
      3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈ P then 1 else 0))
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC (ZMod.torusCast T) c x (Fin.last 3) ≠ 0 →
      ‖bondPhaseC (ZMod.torusCast T) (fun l ↦ z₀ l * Complex.exp (t * c l)) x
        (Fin.last 3)‖ ≤ θ)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((ψ₀ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((ψ₀ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hsmall : 146 * εB * 𝒮 ≤ 1 / 2)
    (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀) (hCK : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2)
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hεB : εB ≤ e ^ (1 - ε) / 2) (hh : ∀ g, e ^ (-(1 / 4) + ε) ≤ h g)
    (hne : ∀ Z ∈ Pol, Z.Nonempty) (hcκ0 : 0 ≤ cκ)
    (hcκ : ∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ)
    (hCb : (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (hwt : ∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε))
    (V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hVal : WeightedEven.val _ 1 V =
      chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 𝒜 C) :
    weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) wt
        (gaussianForm (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
          (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)) -
        coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk z₀ ψ₀)) +
        ‖WeightedEven.reweight _ 1 wt V‖ ≤
      (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (N : ℝ) ^ 3 := by
  subst hT
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (by exact_mod_cast pow_pos (NeZero.pos L) k)
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb0 : (0 : ℝ) ≤ blockPenaltyCoeff (L : ℝ) k := by
    have hbm' := sub_le_blockPenaltyCoeff hL1' hk
    have h1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1'
    linarith
  have hC0 : 0 < C₀ := by linarith
  have ha : 0 ≤ C₀⁻¹ * e ^ (-(1 / 4) + ε) :=
    mul_nonneg (inv_nonneg.2 hC0.le) (Real.rpow_pos_of_pos he0 _).le
  have hR1 := weightedCoeffNorm_gaussianForm_coarseOperatorC_sub_le_of_terminalInput
    (ZMod.torusCast (L ^ k * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
    sum_smul_bondDirection_standard hη hb0 hb1
    (nbr := fun z z' : Fin 3 → ZMod N ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le card_filter_faceNeighbour_le' (ω := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by rw [NNReal.coe_one]; exact Real.one_le_exp zero_le_one) (by simp)
    (c := c) (P := P) hεB0 hθ hop0 hθh h𝔦 hcP hcε hhop ψ₀ (U := U) dph hU hd
    (z := z₀) hz hψ hψ' h𝒮 hF hS hsmall ha (T := 1)
    (Set.right_mem_Icc.2 zero_le_one)
  have hR23 := weightedCoeffNorm_chamberStepInteraction_le ρ μk L k N sc rfl cube q α αχ m Pol
    𝓔 𝒜 C hE hζ hm (Real.rpow_pos_of_pos he0 _).le ha hC0.le hH hHb
    (fun g ↦ (mul_inv_cancel_left₀ hC0.ne' _).trans_le (hh g)) hne hcκ
  have e1 : (fun l ↦ z₀ l * Complex.exp (((1 : ℝ) : ℂ) * c l)) =
      linkPhaseC q (𝒜 + C + chamberSeamField (L ^ k * N) αχ) := by
    rw [hzB]
    simp only [Complex.ofReal_one, one_mul]
  have e2 : ψ₀ * U ((1 : ℝ) : ℂ) =
      chamberSitePhase L k q (𝒜 + C + chamberSeamField (L ^ k * N) αχ) := by
    rw [hψB, Complex.ofReal_one]
  rw [← e1, ← e2, WeightedEven.norm_def, WeightedEven.val_reweight, hVal,
    show wt = fun _ ↦ C₀⁻¹ * e ^ (-(1 / 4) + ε) from funext hwt]
  refine (add_le_add hR1 hR23).trans ?_
  have hP : (#P : ℝ) ≤ (N : ℝ) ^ 3 := by
    have hcard := Finset.card_le_univ P
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    exact_mod_cast hcard
  exact termPerturbation_rows_le' he0 he1 hε0 hC₀ (by positivity) (by linarith) hs₃ hcκ0 hεB
    (Nat.cast_nonneg _) hP hCb

/-- **prop:interacting-factor at a complex mark, the factor bound: a REDUCTION** (QED3.tex
31a47c5 eq:interacting-factor-bound l.18088–18091, proof l.18110–18120, density form
l.18124–18130, through lem:terminal-common-perturbation l.14899–14953 at `C ∈ 𝔛_k`). PREMISES,
named first: the activity and mass bounds at `(H_k^ph A, C)` (l.14901–14902,
eq:interacting-activity-input l.18035–18039); the field rows at the complex point
`B = H_k^ph A + C + A_χ` (eq:interacting-global-field-rows l.17424–17427); the terminal input at
the reference `(z₀, ψ₀)` (eq:interacting-terminal-input l.17409–17414) and its coarse inverse
`‖D_k(z₀, ψ₀)⁻¹‖_op ≤ g₁` (eq:interacting-complex-covariance l.17819–17823). Weaker than the
print, first: the premises; the reference is any complex `(z₀, ψ₀)` joined to `B` by the curve of
`weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_reference`
with its local data as hypotheses (the print's reference is `D_k(c_θ + C)` at the real split
`𝒜 = 𝒜⁰ + c_θ`, l.14871–14874, l.14907); `g₁ ≥ 1`, the first factor condition
`4 C₀ N³ g₁ ≤ e^{-1/4+ε}` (l.18081), the second and third stop conditions, `226 𝒮² ≤ C₀²`,
`h ≥ e^{-1/4+ε}`, the cube count and `|cubes| ≤ N³` are hypotheses; `k ≥ 1`; the second
inequality `≤ 1/16` and the analyticity of `f_int` (l.18088) are not stated. Conclusion:
`y_k^x(A; C) = e^{-ε^v N³ + ∑_X 𝔓(X, C)} (det D_k(z₀, ψ₀) / det D_k(A_χ)) (1 + r)` with
`‖r‖ ≤ ½ e^{1/4-9ε}`: at `D_k(z₀, ψ₀) = D_*(c_θ + C)` the factor `1 + r` is `f_int`
(l.18068–18070) and the bound is eq:interacting-factor-bound. -/
theorem exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark
    (ρ μk : ℝ) (L : ℕ) [NeZero L] (hL1 : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    (hρ : 0 ≤ ρ) (hμ : 0 < μk)
    {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (εv : ℂ) (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (h𝒜 : 𝒜 = chamberPhotonField L k N hT A) {e ε C₀ cκ cfl : ℝ}
    {h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ} {κ : ℝ} {d : Finset Cb → ℝ}
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hE : activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε))) (hζ : (𝒜, C) ∈ dom)
    (hm : ‖m‖ ≤ e ^ (3 / 4 - 8 * ε))
    (hH : ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
      (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α (𝒜 + C + chamberSeamField T αχ)) i j‖ ≤ C₀)
    (hHb : ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
      (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α (-(𝒜 + C + chamberSeamField T αχ))) i j‖ ≤ C₀)
    (z₀ : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ) (ψ₀ : (Fin 3 → ZMod T) → ℂˣ)
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk z₀ ψ₀).det)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk z₀ ψ₀)⁻¹ : ℝ) ≤ 𝒮)
    (hD₀ : IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk z₀ ψ₀).det)
    {g₁ : ℝ} (hK : ‖(coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk z₀ ψ₀)⁻¹‖ ≤ g₁)
    (hg₁ : 1 ≤ g₁)
    {c : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ} {U : ℂ → (Fin 3 → ZMod T) → ℂˣ}
    (dph : (Fin 3 → ZMod T) → ℂ)
    (hzB : linkPhaseC q (𝒜 + C + chamberSeamField T αχ) = fun l ↦ z₀ l * Complex.exp (c l))
    (hψB : chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ) = ψ₀ * U 1)
    {P : Finset (Fin 3 → ZMod N)} {εB θ hop 𝔦 : ℝ} (hεB0 : 0 ≤ εB) (hθ : 0 ≤ θ)
    (hop0 : 0 ≤ hop) (hθh : θ * hop ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcP : ∀ x, bondChargeC (ZMod.torusCast T) c x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ P ∧
        torusBlockIndex (L ^ k) N
          (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈ P)
    (hcε : ∀ x, ‖bondChargeC (ZMod.torusCast T) c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB)
    (hhop : ∀ (r : SignedPerm (Fin 3)) (σ : Fin 2 ⊕ Fin 2),
      ∑ σ', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) σ σ'‖ ≤ hop)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * dph x))
    (hd : ∀ x, ‖dph x‖ ≤
      3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈ P then 1 else 0))
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC (ZMod.torusCast T) c x (Fin.last 3) ≠ 0 →
      ‖bondPhaseC (ZMod.torusCast T) (fun l ↦ z₀ l * Complex.exp (t * c l)) x
        (Fin.last 3)‖ ≤ θ)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((ψ₀ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((ψ₀ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hsmall : 146 * εB * 𝒮 ≤ 1 / 2)
    (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀) (hCK : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2)
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hcfl : 0 ≤ cfl) (hg : 4 * C₀ * (N : ℝ) ^ 3 * g₁ ≤ e ^ (-(1 / 4) + ε))
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε))
    (hεB : εB ≤ e ^ (1 - ε) / 2) (hh : ∀ g, e ^ (-(1 / 4) + ε) ≤ h g)
    (hne : ∀ Z ∈ Pol, Z.Nonempty) (hcκ0 : 0 ≤ cκ)
    (hcκ : ∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ)
    (hCb : (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (hwt : ∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε)) :
    ∃ r : ℂ, chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
        Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk z₀ ψ₀).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))).det) * (1 + r) ∧
      ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  subst h𝒜
  have hV :=
    weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_reference
    ρ μk L hL1 k hk N sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT A) C hE hζ hm
    hH hHb z₀ ψ₀ h𝒮 hF hS dph hzB hψB hεB0 hθ hop0 hθh h𝔦 hcP hcε hhop hU hd hz hψ hψ'
    hsmall he0 he1 hε0 hC₀ hCK hs₃ hεB hh hne hcκ0 hcκ hCb hwt
    ⟨chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔
      (chamberPhotonField L k N hT A) C,
      chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α αχ m Pol h𝓔 _ C⟩ rfl
  exact exists_chamberTerminalDensity_eq_mul_one_add_of_complexCovariance hρ μk hμ L hL1 k
    hk N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C z₀ ψ₀ hD₀ hK hg₁ he0 he1 hε0 hC₀ hcκ0 hcfl
    hg hs₂ hs₃ hwt hV

end AbelianGauge
