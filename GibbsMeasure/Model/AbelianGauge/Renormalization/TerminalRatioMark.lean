/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderComplexMark
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamLogAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellParity

/-!
# The normalized terminal ratio at a complex mark: the exponential identity and analyticity

QED3.tex 31a47c5 prop:interacting-factor (l.18078–18107) and the last step of the proof of
prop:interacting-one-cell (l.18396–18407), at the chamber step density `y_k^x(A; C)`:

* `AbelianGauge.exp_sum_mul_div_mul_exp_eq_chamberTerminalDensity_div`: against a reference
  family `(z_t, ψ_t)`, with the interacting factor
  `f(t) = y(A; C(t)) / (e^{-ε^v N³ + ∑_X 𝔓(X, C(t))} det D_k(z_t, ψ_t) / det D_k(A_χ))`,
  `∑_X 𝔓(X, C(0)) = 0` and `e^{g(t)} = det D_k(z_t, ψ_t) / det D_k(z_0, ψ_0)`, the product
  `e^{∑_X 𝔓(X, C(t))} f(t)/f(0) e^{g(t)}` is the terminal ratio `y(A; C(t)) / y(A; C(0))`
  (eq:interacting-terminal-ratio l.18095–18101; "the normalized logarithm identity" l.18396).
* `AbelianGauge.analyticOnNhd_chamberTerminalDensity_mul_mark`: `t ↦ y(A; t c)` is analytic where
  the fine block operator is invertible, the interaction is analytic in `t` and `∑_X 𝔓(X, t c)` is
  analytic (REDUCTION on the analyticity of the interaction, l.18056–18063).

## References

* QED3.tex 31a47c5: l.10301–10302, l.18052–18076, l.18095–18107, l.18124–18135, l.18396–18407.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
  ExteriorAlgebra
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The normalized logarithm identity at a complex mark** (QED3.tex 31a47c5
eq:interacting-terminal-ratio l.18095–18101 with the density form l.18124–18135, used in the
proof of prop:interacting-one-cell l.18396–18401): for the chamber step density
`y(u) = y_k^x(A; C(u))`, a reference family `(z_u, ψ_u)` and the interacting factor
`f(u) = y(u) / (e^{-ε^v N³ + ∑_X 𝔓(X, C(u))} det D_k(z_u, ψ_u) / det D_k(A_χ))`
(eq:interacting-factor-definition l.18068–18070, in the normalisation of `y`): if
`∑_X 𝔓(X, C(0)) = 0`, `det D_k(z_0, ψ_0) ≠ 0` and `e^g = det D_k(z_t, ψ_t) / det D_k(z_0, ψ_0)`
(the determinant part `g_D^θ` of eq:interacting-free-coarse-log l.18168–18172 exponentiates so),
then `e^{∑_X 𝔓(X, C(t))} f(t)/f(0) e^g = y(t)/y(0)`, the terminal ratio `R_tm(t)`. Discharged:
`det D_k(A_χ) ≠ 0` (prop:rg-step-real-inverses l.10301–10302). No hypothesis `y(0) ≠ 0` is
needed: with `x / 0 = 0` both sides vanish there. -/
theorem exp_sum_mul_div_mul_exp_eq_chamberTerminalDensity_div {ρ : ℝ} (hρ : 0 ≤ ρ) (μk : ℝ)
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
    (C : ℂ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (z : ℂ → CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ) (ψ : ℂ → (Fin 3 → ZMod T) → ℂˣ)
    (h𝔓0 : ∑ X ∈ Pol, 𝔓 X (C 0) = 0)
    (hd0 : (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μk (z 0) (ψ 0)).det ≠ 0)
    (t : ℂ) {g : ℂ}
    (hg : Complex.exp g =
      (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk (z t) (ψ t)).det /
      (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk (z 0) (ψ 0)).det) :
    let y : ℂ → ℂ := fun u ↦
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A (C u)
    let f : ℂ → ℂ := fun u ↦ y u /
      (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (C u)) *
        ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μk (z u) (ψ u)).det /
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberSeamField T αχ))).det))
    Complex.exp (∑ X ∈ Pol, 𝔓 X (C t)) * (f t / f 0) * Complex.exp g = y t / y 0 := by
  intro y f
  have hχ := (isUnit_det_coarseOperatorC_chamberSeamField isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL k hk hT hμ q
    αχ).ne_zero
  have key : ∀ Yt Y0 St S0 dt d0 a ε g : ℂ, S0 = 0 → d0 ≠ 0 → a ≠ 0 →
      Complex.exp g = dt / d0 →
      Complex.exp St * (Yt / (Complex.exp (ε + St) * (dt / a)) /
        (Y0 / (Complex.exp (ε + S0) * (d0 / a)))) * Complex.exp g = Yt / Y0 := by
    intro Yt Y0 St S0 dt d0 a ε g hS0 hd0 ha hg
    have hdt : dt ≠ 0 := fun h ↦ Complex.exp_ne_zero g (by rw [hg, h, zero_div])
    rw [hg, hS0, add_zero, Complex.exp_add]
    rcases eq_or_ne Y0 0 with hY | hY
    · simp [hY]
    · field_simp
  exact key _ _ _ _ _ _ _ _ _ h𝔓0 hd0 hχ hg

/-- **The step density is analytic in the mark** (QED3.tex 31a47c5 l.18056–18063 and
l.18074–18076: "the activity kernels are analytic in `(A, C)` … `Z_in` is analytic on the
two-field domain"; the density form l.18124–18130): REDUCTION, NOT the source statement.
PREMISE, named first: an even family `V(t)` with value `I_k^x[m, 𝓔](H_k^ph A, t c)` is analytic
in `t` on `S` (the print's analyticity of the activity kernels and of the substitution maps on `𝒲`,
l.18052–18059). Hypotheses: the fine block operator `F_k` at `B(t) = H_k^ph A + t c + A_χ` is
invertible on `S`, and `t ↦ ∑_X 𝔓(X, t c)` is analytic on `S`. Discharged: the link and block
phases of `B(t)` are analytic in `t` (the nested phase map is complex linear) and nonzero, the
analyticity of the Berezin integral in the operator entries (`analyticOnNhd_terminalDensity`)
and the normalisation at `D_k(A_χ)`. Conclusion: `t ↦ y_k^x(A; t c)` is analytic on `S`, for
complex `ε^v`. -/
theorem analyticOnNhd_chamberTerminalDensity_mul_mark {ρ : ℝ} (hρ : 0 ≤ ρ) (μk : ℝ)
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
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (c : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {S : Set ℂ}
    (V : ℂ → WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hVal : ∀ t, WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μk L k N sc hT cube q α αχ
      m Pol 𝓔 (chamberPhotonField L k N hT A) (fun l ↦ t * c l))
    (hV : AnalyticOnNhd ℂ V S)
    (h𝔓 : AnalyticOnNhd ℂ (fun t : ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ t * c l)) S)
    (hF : ∀ t ∈ S, (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (chamberPhotonField L k N hT A + (fun l ↦ t * c l) + chamberSeamField T αχ))
      (chamberSitePhase L k q
        (chamberPhotonField L k N hT A + (fun l ↦ t * c l) + chamberSeamField T αχ))).det ≠ 0) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A (fun l ↦ t * c l))
      S := by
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
    apply Differentiable.analyticAt
    fun_prop
  · intro t _ b
    exact Complex.exp_ne_zero _
  · intro v t _
    simp only [chamberSitePhase_add, Pi.mul_apply, Units.val_mul]
    simp only [chamberSitePhase, coe_expPhaseC, nestedPhaseMap_mul_apply]
    apply Differentiable.analyticAt
    fun_prop
  · refine hV.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    apply WeightedEven.val_injective
    exact hVal t

end AbelianGauge
