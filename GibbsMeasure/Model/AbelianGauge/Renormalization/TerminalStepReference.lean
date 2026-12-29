/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderCoarse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses

/-!
# The reference of the step density: the antiperiodic normalisation bridge

The step density `y_k^x(A; C)` (QED3.tex 31a47c5 l.12715, eq:rg-step-input-density
l.10650–10658) and the terminal function `Y_*` (eq:term-Y-density l.14061–14079) are normalised by
`det D_k(0)` on the antiperiodic spinor space `𝒱_k = 𝒮(1, ℓ)` (l.10248–10251), which the carrier
represents as the periodic coarse operator at the seam connection `A_χ`; the carrier's
`terminalDensity` is normalised at the periodic phases `(1, 1)`. This file bridges the two.

* `AffineSignedPerm.terminalDensityAt_eq_div_mul_terminalDensity`: at any reference `(z₀, ψ₀)`,
  `terminalDensityAt = (det D(1, 1) / det D(z₀, ψ₀)) · terminalDensity` when `det D(1, 1) ≠ 0`.
* `AbelianGauge.det_coarseOperatorC_one_ne_zero`: at the level-`k` chamber data, `det D(1, 1) ≠ 0`.
* `AbelianGauge.chamberTerminalDensity_eq_div_mul_terminalDensity`: `y_k^x(A; C) =
  (det D(1, 1) / det D(A_χ)) · terminalDensity` at `B = H_k^ph A + C + A_χ`, real `ε^v`.
* `AbelianGauge.exists_chamberTerminalDensity_eq_mul_one_add_of_termStop`: with the remainder at a
  coarse datum, `y_k^x(A; C) = e^{-ε^v N³ + ∑ 𝔓} (det D(u, ψ_t) / det D(A_χ)) (1 + r)`,
  `‖r‖ ≤ ½ e^{1/4-9ε}`, the twist ratio against the antiperiodic reference
  (`R_θ^tw = det D_k(c_θ) / det D_k(0)`, l.14734; eq:term-density-remainder l.14965–14969).
  REDUCTION on the first line of eq:term-terminal-interaction-bound at the step data.

## References

* QED3.tex 31a47c5: l.10248–10251, l.10650–10658, l.12715, l.14061–14079, l.14731–14734,
  l.14961–14995.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
  ExteriorAlgebra
open AbelianGauge.Extraction

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)]

/-- Label RV130-v. CARRIER IDENTITY, no printed sentence: the terminal function normalised at a
reference (z₀, ψ₀) is the carrier's terminalDensity (normalised at the periodic phases (1, 1)) times
det D(1,1)/det D(z₀,ψ₀); real ε^v; det D(1,1) ≠ 0 a hypothesis.

**The terminal function at any reference is the carrier's `terminalDensity` times the ratio of
the two normalising determinants** (QED3.tex 31a47c5 eq:term-Y-density l.14061–14072 with its
`det D_k(0)⁻¹` read at the reference `(z₀, ψ₀)`): for real `ε^v` and `det D(1, 1) ≠ 0`,
`terminalDensityAt (z₀, ψ₀) = (det D(1, 1) / det D(z₀, ψ₀)) · terminalDensity`. -/
theorem terminalDensityAt_eq_div_mul_terminalDensity
    (hD : (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det ≠ 0) (εv : ℝ) (ℓ : ℕ) (ext : ℂ)
    (z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ₀ : X → ℂˣ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    terminalDensityAt p γ w ρ β η b μ εv ℓ ext z₀ ψ₀ z ψ V =
      (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det /
          (coarseOperatorC p γ w ρ β η b μ z₀ ψ₀).det *
        terminalDensity p γ w ρ β η b μ εv ℓ ext z ψ V := by
  have key : ∀ d₀ d₁ E Y : ℂ, d₁ ≠ 0 → d₀⁻¹ * E * Y = d₁ / d₀ * (d₁⁻¹ * E * Y) :=
    fun d₀ d₁ E Y h ↦ by
      rw [div_eq_mul_inv]
      linear_combination (-(d₀⁻¹ * E * Y)) * mul_inv_cancel₀ h
  rw [← terminalDensityAt_one]
  simp only [terminalDensityAt, berezinDensity]
  exact key _ _ _ _ hD

end AffineSignedPerm

namespace AbelianGauge

/-- Label RV130-w. CARRIER LEMMA: the periodic twin of QED3.tex 31a47c5 l.10300 ("det D_k(0) …
nonzero"), at the trivial character, for ρ ≥ 0, L > 1, k ≥ 1, μ_k > 0. The print's D_k(0) is on the
antiperiodic space 𝒱_k and is the carrier's operator at the seam A_χ (the reading of ruling 48 item
2).

**The periodic reference determinant of the level-`k` chamber data is nonzero**
(QED3.tex 31a47c5 prop:rg-step-real-inverses l.10297–10302 at the trivial character): for
`ρ ≥ 0`, `L > 1`, `k ≥ 1`, `μ_k > 0` and `T = L^k N`, `det D_k(1, 1) ≠ 0`. -/
theorem det_coarseOperatorC_one_ne_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) [NeZero L] (hL : 1 < L)
    (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N) {μk : ℝ}
    (hμ : 0 < μk) :
    (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μk (fun _ ↦ 1) 1).det ≠ 0 := by
  have h := isUnit_det_coarseOperatorC_chamberSeamField isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL k hk hT hμ 0 0
  rw [linkPhaseC_chamberSeamField_zero, chamberSitePhase_chamberSeamField_zero] at h
  exact h.ne_zero

/-- Label RV130-x. BRIDGE OF TWO NORMALISATIONS, not a printed identity. The printed y_k^x(A; C) =
∫dΨ 𝓕_k^x (l.12715, l.10650–10656), which is Y_*^x of l.14061–14072, is chamberTerminalDensity,
normalised by the determinant at the seam connection A_χ — READING (ruling 48 item 2): that
determinant is the printed det D_k(0) on 𝒱_k (l.10248–10249). The statement: y_k^x = (det
D_k(1,1)/det D_k(A_χ)) · terminalDensity, the carrier's function normalised at the periodic phases,
at B = H_k^ph A + C + A_χ in link variables; real ε^v, ρ ≥ 0, L > 1, k ≥ 1, μ_k > 0; any α_χ (the
antiperiodic character is one).

**The step density against the carrier's terminal density** (QED3.tex 31a47c5 l.12715 and
eq:rg-step-input-density l.10650–10658, whose `det D_k(0)` is the determinant on the antiperiodic
space `𝒱_k` of l.10248–10251, represented by the seam connection `A_χ`): at the level-`k` chamber
data with `ρ ≥ 0`, `L > 1`, `k ≥ 1`, `μ_k > 0` and real `ε^v`, `y_k^x(A; C) = (det D_k(1, 1) /
det D_k(A_χ)) · terminalDensity` at the phases of `B = H_k^ph A + C + A_χ` and the interaction
`I_k^x[m, 𝓔](H_k^ph A, C)`. -/
theorem chamberTerminalDensity_eq_div_mul_terminalDensity {ρ : ℝ} (hρ : 0 ≤ ρ) (μk : ℝ)
    (hμ : 0 < μk) (L : ℕ) [NeZero L] (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv : ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
      (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (fun _ ↦ 1) 1).det /
        (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ))).det *
      terminalDensity (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk εv N (∑ X ∈ Pol, 𝔓 X C)
        (linkPhaseC q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))
        ⟨chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔
          (chamberPhotonField L k N hT A) C,
          chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α αχ m Pol h𝓔 _ C⟩ := by
  rw [chamberTerminalDensity_eq_terminalDensityAt]
  exact terminalDensityAt_eq_div_mul_terminalDensity _ _ _ _ _ _ _ _
    (det_coarseOperatorC_one_ne_zero hρ L hL k hk N hT hμ) _ _ _ _ _ _ _ _

/-- Label RV130-y. REDUCTION, not prop:term-remainder. PREMISES: hV, the first line of
eq:term-terminal-interaction-bound (l.14948–14950) at the step data, at the weight a₂ =
C₀⁻¹e^{−1/4+ε} (l.14917); hF, the invertibility of the blocked operator at the twist (a theorem at a
real twist, discharged in TerminalPhotonCurve). Hypotheses: the first three stop conditions
(l.14833–14837) at the operator's b_k and μ_k (the printed first condition at b₋ implies the one
here); 0 < e ≤ 1, 0 ≤ ε ≤ 1/6, C₀ ≥ 1, c_κ, c_fl ≥ 0. WEAKER than l.14961–14971: the twist is any
U(1) link field with unimodular block phases (the print: c_θ, at C = 0); no continuity clause;
"controlled real pair" and "‖dA‖_∞ ≤ p_*" enter only through hV. Conclusion, complex ε^v and any C:
y_k^x(A;C) = exp(−ε^vN³ + Σ_X 𝔓(X,C)) · (det D_k(u,ψ_t)/det D_k(A_χ)) · (1 + r), ‖r‖ ≤ ½e^{1/4−9ε} =
ε₁ (l.14856); the ratio is R_θ^tw (l.14734) at the phases of c_θ + A_χ, by the reading of label
RV130-x.

**prop:term-remainder at the step data, against the antiperiodic reference, from the
interaction bound** (QED3.tex 31a47c5 eq:term-density-remainder l.14965–14969 with
eq:term-terminal-Gaussian l.14988–14990, `R_θ^tw = det D_k(c_θ) / det D_k(0)` l.14734 and
`det D_k(0)` on `𝒱_k` l.10248–10251): REDUCTION, NOT the source statement. PREMISES, named first:
`hV`, the first line of eq:term-terminal-interaction-bound (l.14948–14953) at the step data —
the coefficient norm of `D_k(B) - D_k(u, ψ_t)` at `B = H_k^ph A + C + A_χ` plus the norm of the
interaction `I_k^x[m, 𝓔](H_k^ph A, C)` at the weight `a₂ = C₀⁻¹ e^{-1/4+ε}` (l.14918); `hF`, the
invertibility of the blocked operator `F_k` at the twist `(u, ψ_t)` (discharged at a real
twist by prop:rg-step-real-inverses l.10297–10302). Weaker than the print, first: the
premises; the twist is any `U(1)` link field `u` with unimodular phases `ψ_t`
(the print: `c_θ`); the first three stop conditions (l.14833–14837) at the operator's `b_k`, `μ_k`
are hypotheses; no continuity clause. Discharged: the chamber data of
`AffineSignedPerm.exists_terminalDensity_eq_mul_one_add_of_termStop` (Hermitian spin matrices,
balanced weights, `b_k ∈ (0, 1]`, `L^{3k}` sites per block, `|B × s| = 4 N³`) and
`det D_k(1, 1) ≠ 0`. Conclusion, for complex `ε^v`: `y_k^x(A; C) = e^{-ε^v N³ + ∑_X 𝔓(X, C)}
(det D_k(u, ψ_t) / det D_k(A_χ)) (1 + r)` with `‖r‖ ≤ ½ e^{1/4-9ε} = ε₁` (l.14855–14858). -/
theorem exists_chamberTerminalDensity_eq_mul_one_add_of_termStop {ρ : ℝ} (hρ : 0 ≤ ρ)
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
    (u : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → Circle) (ψt : (Fin 3 → ZMod T) → ℂˣ)
    (hψt : ∀ x, ‖(ψt x : ℂ)‖ = 1)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (fun l ↦ (u l : ℂ)) ψt).det)
    {e ε C₀ cκ cfl : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6)
    (hC₀ : 1 ≤ C₀) (hcκ : 0 ≤ cκ) (hcfl : 0 ≤ cfl)
    (hs₁ : 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2))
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
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (fun l ↦ (u l : ℂ)) ψt)) +
        ‖WeightedEven.reweight (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 wt
          ⟨chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔
            (chamberPhotonField L k N hT A) C,
          chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α αχ m Pol h𝓔 _ C⟩‖ ≤
      (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (N : ℝ) ^ 3) :
    ∃ r : ℂ, chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
        Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (fun l ↦ (u l : ℂ)) ψt).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))).det) * (1 + r) ∧
      ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (by exact_mod_cast pow_pos (NeZero.pos L) k)
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hcard : (Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) : ℝ) ≤ 4 * (N : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_sum,
      Fintype.card_fin]
    push_cast
    linarith
  obtain ⟨r, hr, hr'⟩ := exists_terminalDensity_eq_mul_one_add_of_termStop (n := 2)
    (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk isHermitian_chamberGamma hρ (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hη hb hb1 hμ (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (card_filter_torusBlockIndex_siteCast (L ^ k) hT) u ψt hψt hF he0 he1 hε0 hε hC₀ hN1 hcard
    hcκ hcfl hwt hs₁ hs₂ hs₃ 0 _ _ _ hV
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

end AbelianGauge
