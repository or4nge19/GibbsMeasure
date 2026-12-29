/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPerturbationQuadratic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPerturbationInteraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCompletion

/-!
# lem:terminal-common-perturbation at the step data, in the form of the remainder's premise

The sum of the table of the proof of lem:terminal-common-perturbation (QED3.tex 31a47c5
l.14947–14953, the first line of eq:term-terminal-interaction-bound) at the carrier's step data,
in the exact form of the premise `hV` of
`AffineSignedPerm.exists_terminalDensity_eq_mul_one_add_of_termStop`:

* `AbelianGauge.termPerturbation_rows_le`: the arithmetic of the three rows, the coarse quadratic
  row `4 a_2² C_K' ε_B |P|`, the mass row `4 |m| ℓ³ (C₀ a_2)²` and the activity row
  `e^{1/4-7ε} c_κ |cubes|` sum to at most `(2C₀ + c_κ + 4) e^{1/4-8ε} ℓ³` under
  `ε_B ≤ e^{1-ε}/2`, `C_K' ≤ C₀²`, `|P|, |cubes| ≤ ℓ³`.
* `AbelianGauge.weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le`:
  at `a_2 = C₀⁻¹ e^{-1/4+ε}`, the coarse quadratic change from the twist `(u, ψ_t)` to the total
  connection `B = 𝒜 + C + A_χ` plus the evaluated interaction `I_k^x[m, 𝓔](𝒜, C)`.

WEAKER than the print, first: REDUCTIONS on the activity bound and the mass bound of the
trajectory (`‖𝓔‖ ≤ e^{1/4-7ε}`, `|m| ≤ e^{3/4-8ε}`, l.14901–14902), on the field rows of both
substitutions at `B` (eq:interacting-global-field-rows l.17424–17427, `C^F ≤ C₀`) and on the
terminal input at the twist (eq:interacting-terminal-input l.17409–17413, unweighted); `C_K' =
1328 𝒮²` for the proof's `C_K = 226 𝒮²` with `C_K' ≤ C₀²` a hypothesis: `1328 𝒮² ≤ C₀²` is
`C_K' ≤ C₀²`; the print has `C₀² ≥ C_K = 226 𝒮²` (l.14900, l.17442, l.21036) and does not give
this; the curve from the twist
to `B` (its direction, the photon bound `ε_B ≤ e^{1-ε}/2` of l.14876–14877, l.14926, the phase
bounds) is hypotheses; the cube count `c_κ` and `|cubes| ≤ N³` are hypotheses.

## References

* QED3.tex 31a47c5: l.14871–14882, l.14899–14953, l.17409–17427, l.17861–17872.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
  ExteriorAlgebra
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The three rows of lem:terminal-common-perturbation sum to the first line of
eq:term-terminal-interaction-bound** (QED3.tex 31a47c5 l.14935–14953; the arithmetic only).
With `a_2 = C₀⁻¹ e^{-1/4+ε}` (l.14918), `0 < e ≤ 1`, `ε ≥ 0`, `C₀ ≥ 1`, `0 ≤ C_K ≤ C₀²`,
`c_κ ≥ 0`, `0 ≤ ε_B ≤ e^{1-ε}/2` (l.14876–14877, l.14926), `0 ≤ |P| ≤ ℓ³` and `|cubes| ≤ ℓ³`:
the coarse quadratic row `4 a_2² C_K ε_B |P|`, the mass row `4 e^{3/4-8ε} ℓ³ (C₀ a_2)²` and the
activity row `e^{1/4-7ε} c_κ |cubes|` sum to at most `(2C₀ + c_κ + 4) e^{1/4-8ε} ℓ³`. -/
theorem termPerturbation_rows_le {e ε C₀ CK cκ εB Pc Kc ℓ3 : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀) (hCK0 : 0 ≤ CK) (hCK : CK ≤ C₀ ^ 2) (hcκ0 : 0 ≤ cκ)
    (hεB : εB ≤ e ^ (1 - ε) / 2) (hP0 : 0 ≤ Pc) (hP : Pc ≤ ℓ3) (hK : Kc ≤ ℓ3) :
    4 * (C₀⁻¹ * e ^ (-(1 / 4) + ε)) ^ 2 * (CK * εB * Pc) +
        (4 * e ^ (3 / 4 - 8 * ε) * ℓ3 * (C₀ * (C₀⁻¹ * e ^ (-(1 / 4) + ε))) ^ 2 +
          e ^ (1 / 4 - 7 * ε) * (cκ * Kc)) ≤
      (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * ℓ3 := by
  have hC0 : 0 < C₀ := by linarith
  have hl : 0 ≤ ℓ3 := hP0.trans hP
  have hpos : ∀ x : ℝ, 0 < e ^ x := fun x ↦ Real.rpow_pos_of_pos he0 x
  have hmono : ∀ x y : ℝ, y ≤ x → e ^ x ≤ e ^ y := fun x y h ↦
    Real.rpow_le_rpow_of_exponent_ge he0 he1 h
  rw [mul_inv_cancel_left₀ hC0.ne']
  have he : (e ^ (-(1 / 4) + ε)) ^ 2 * e ^ (1 - ε) = e ^ (1 / 2 + ε) := by
    rw [sq, ← Real.rpow_add he0, ← Real.rpow_add he0]
    congr 1
    ring
  have hm : e ^ (3 / 4 - 8 * ε) * (e ^ (-(1 / 4) + ε)) ^ 2 = e ^ (1 / 4 - 6 * ε) := by
    rw [sq, ← Real.rpow_add he0, ← Real.rpow_add he0]
    congr 1
    ring
  have hq1 : CK * (C₀ ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hCK
  have h1 : 4 * (C₀⁻¹ * e ^ (-(1 / 4) + ε)) ^ 2 * (CK * εB * Pc) ≤
      2 * C₀ * e ^ (1 / 4 - 8 * ε) * ℓ3 := by
    calc 4 * (C₀⁻¹ * e ^ (-(1 / 4) + ε)) ^ 2 * (CK * εB * Pc)
        ≤ 4 * (C₀⁻¹ * e ^ (-(1 / 4) + ε)) ^ 2 * (CK * (e ^ (1 - ε) / 2) * ℓ3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hεB hCK0) hP hP0
            (mul_nonneg hCK0 (div_nonneg (hpos _).le zero_le_two))) (by positivity)
      _ = 2 * (CK * (C₀ ^ 2)⁻¹) * ((e ^ (-(1 / 4) + ε)) ^ 2 * e ^ (1 - ε)) * ℓ3 := by ring
      _ = 2 * (CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε)) * ℓ3 := by rw [he]; ring
      _ ≤ 2 * (C₀ * e ^ (1 / 4 - 8 * ε)) * ℓ3 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hl
          calc CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) ≤ 1 * e ^ (1 / 4 - 8 * ε) :=
                mul_le_mul hq1 (hmono (1 / 2 + ε) (1 / 4 - 8 * ε) (by linarith)) (hpos _).le
                  zero_le_one
            _ ≤ C₀ * e ^ (1 / 4 - 8 * ε) := mul_le_mul_of_nonneg_right hC₀ (hpos _).le
      _ = 2 * C₀ * e ^ (1 / 4 - 8 * ε) * ℓ3 := by ring
  have h2 : 4 * e ^ (3 / 4 - 8 * ε) * ℓ3 * (e ^ (-(1 / 4) + ε)) ^ 2 ≤
      4 * e ^ (1 / 4 - 8 * ε) * ℓ3 := by
    calc 4 * e ^ (3 / 4 - 8 * ε) * ℓ3 * (e ^ (-(1 / 4) + ε)) ^ 2
        = 4 * (e ^ (3 / 4 - 8 * ε) * (e ^ (-(1 / 4) + ε)) ^ 2) * ℓ3 := by ring
      _ = 4 * e ^ (1 / 4 - 6 * ε) * ℓ3 := by rw [hm]
      _ ≤ 4 * e ^ (1 / 4 - 8 * ε) * ℓ3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hmono (1 / 4 - 6 * ε) (1 / 4 - 8 * ε) (by linarith)) (by norm_num)) hl
  have h3 : e ^ (1 / 4 - 7 * ε) * (cκ * Kc) ≤ cκ * e ^ (1 / 4 - 8 * ε) * ℓ3 := by
    calc e ^ (1 / 4 - 7 * ε) * (cκ * Kc) ≤ e ^ (1 / 4 - 7 * ε) * (cκ * ℓ3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hcκ0) (hpos _).le
      _ ≤ e ^ (1 / 4 - 8 * ε) * (cκ * ℓ3) :=
          mul_le_mul_of_nonneg_right (hmono (1 / 4 - 7 * ε) (1 / 4 - 8 * ε) (by linarith))
            (mul_nonneg hcκ0 hl)
      _ = cκ * e ^ (1 / 4 - 8 * ε) * ℓ3 := by ring
  calc _ ≤ 2 * C₀ * e ^ (1 / 4 - 8 * ε) * ℓ3 +
        (4 * e ^ (1 / 4 - 8 * ε) * ℓ3 + cκ * e ^ (1 / 4 - 8 * ε) * ℓ3) :=
        add_le_add h1 (add_le_add h2 h3)
    _ = (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * ℓ3 := by ring

/-- **lem:terminal-common-perturbation at the step data, in the form of the premise of the
terminal remainder** (QED3.tex 31a47c5, the first line of eq:term-terminal-interaction-bound
l.14947–14953 from the table l.14929–14946). REDUCTION, NOT the source statement. PREMISES, named
first: the activity bound `‖𝓔‖ ≤ e^{1/4-7ε}` (`activityNorm` at the weight `h`) with `(𝒜, C)` in
its domain and the mass bound `|m| ≤ e^{3/4-8ε}` (l.14901–14902; of the controlled trajectory,
prop:rgfl-continuation); the field rows of both substitutions at `B = 𝒜 + C + A_χ`
(eq:interacting-global-field-rows l.17424–17427, `C^F ≤ C₀`); the terminal input at the twist
`(u, ψ_t)`, unweighted (eq:interacting-terminal-input l.17409–17413). Weaker than the print,
first: the premises; `1328 𝒮² ≤ C₀²` is `C_K' ≤ C₀²`; the print has `C₀² ≥ C_K = 226 𝒮²`
(l.14900, l.17442, l.21036) and does not give this; the curve
`s ↦ (u e^{s c}, ψ_t e^{s d})` from the twist to `B` and its local data (charges `|c| ≤ η ε_B`
and phase direction `|d| ≤ (3/2) ε_B` on the blocks of `P`, `θ h ≤ 8`, the phase bounds,
`146 ε_B 𝒮 ≤ 1/2`), the photon bound `ε_B ≤ e^{1-ε}/2` (l.14876–14877, l.14926),
`h ≥ C₀ a_2 = e^{-1/4+ε}` on every leg (l.17861–17863), the cube count and `|cubes| ≤ N³` are
hypotheses; `k ≥ 1`. Conclusion, at the weight `a_2 = C₀⁻¹ e^{-1/4+ε}` (l.14918) and for every
even `V` whose value is `I_k^x[m, 𝓔](𝒜, C)`: the coefficient norm of
`⟨Ψ̄, (D_k(B) - D_k(u, ψ_t)) Ψ⟩` plus `‖V‖_{a_2}` is at most `(2C₀ + c_κ + 4) e^{1/4-8ε} N³`, the
premise `hV` of
`AffineSignedPerm.exists_terminalDensity_eq_mul_one_add_of_termStop` at `ℓ = N`. -/
theorem weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le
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
    (u : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → Circle) (ψt : (Fin 3 → ZMod T) → ℂˣ)
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (fun l ↦ (u l : ℂ)) ψt).det)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (fun l ↦ (u l : ℂ)) ψt)⁻¹ : ℝ) ≤ 𝒮)
    {c : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ} {U : ℂ → (Fin 3 → ZMod T) → ℂˣ}
    (dph : (Fin 3 → ZMod T) → ℂ)
    (hzB : linkPhaseC q (𝒜 + C + chamberSeamField T αχ) = fun l ↦ (u l : ℂ) * Complex.exp (c l))
    (hψB : chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ) = ψt * U 1)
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
      ‖bondPhaseC (ZMod.torusCast T) (fun l ↦ (u l : ℂ) * Complex.exp (t * c l)) x
        (Fin.last 3)‖ ≤ θ)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((ψt * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((ψt * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hsmall : 146 * εB * 𝒮 ≤ 1 / 2)
    (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀) (hCK : 1328 * 𝒮 ^ 2 ≤ C₀ ^ 2)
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
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (fun l ↦ (u l : ℂ)) ψt)) +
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
    (c := c) (P := P) hεB0 hθ hop0 hθh h𝔦 hcP hcε hhop ψt (U := U) dph hU hd
    (z := fun l ↦ (u l : ℂ)) hz hψ hψ' h𝒮 hF hS hsmall ha (T := 1)
    (Set.right_mem_Icc.2 zero_le_one)
  have hR23 := weightedCoeffNorm_chamberStepInteraction_le ρ μk L k N sc rfl cube q α αχ m Pol
    𝓔 𝒜 C hE hζ hm (Real.rpow_pos_of_pos he0 _).le ha hC0.le hH hHb
    (fun g ↦ (mul_inv_cancel_left₀ hC0.ne' _).trans_le (hh g)) hne hcκ
  have e1 : (fun l ↦ (u l : ℂ) * Complex.exp (((1 : ℝ) : ℂ) * c l)) =
      linkPhaseC q (𝒜 + C + chamberSeamField (L ^ k * N) αχ) := by
    rw [hzB]
    simp only [Complex.ofReal_one, one_mul]
  have e2 : ψt * U ((1 : ℝ) : ℂ) =
      chamberSitePhase L k q (𝒜 + C + chamberSeamField (L ^ k * N) αχ) := by
    rw [hψB, Complex.ofReal_one]
  rw [← e1, ← e2, WeightedEven.norm_def, WeightedEven.val_reweight, hVal,
    show wt = fun _ ↦ C₀⁻¹ * e ^ (-(1 / 4) + ε) from funext hwt]
  refine (add_le_add hR1 hR23).trans ?_
  have hP : (#P : ℝ) ≤ (N : ℝ) ^ 3 := by
    have hcard := Finset.card_le_univ P
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    exact_mod_cast hcard
  exact termPerturbation_rows_le he0 he1 hε0 hC₀ (by positivity) hCK hcκ0 hεB
    (Nat.cast_nonneg _) hP hCb

end AbelianGauge

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)] {wt : (B × s) ×ₗ Fin 2 → ℝ} [Fact (∀ q, 0 < wt q)]

/-- **The premise of `exists_terminalDensity_eq_mul_one_add_of_termStop` at the twist with a
non-zero constant interaction** (a WITNESS; QED3.tex 31a47c5 eq:term-terminal-interaction-bound
l.14948–14953 at `B = c_θ`): the quadratic change vanishes and the interaction `V = r` has norm
`|r|`, so `hV` holds whenever `|r|` is at most the right side. It does NOT show the premise at
the step data of the trajectory (that is
`AbelianGauge.weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le`, a
reduction). -/
theorem weightedCoeffNorm_gaussianForm_sub_self_add_norm_reweight_algebraMap_le
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) (r : ℂ) {x : ℝ} (hx : ‖r‖ ≤ x) :
    weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) wt
        (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ -
          coarseOperatorC p γ w ρ β η b μ z ψ)) +
        ‖WeightedEven.reweight _ 1 wt
          (algebraMap ℂ (WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) r)‖ ≤ x := by
  have h := weightedCoeffNorm_gaussianForm_le
    (coarseOperatorC p γ w ρ β η b μ z ψ - coarseOperatorC p γ w ρ β η b μ z ψ)
    (w := wt) (fun q ↦ (Fact.out (p := ∀ q, 0 < wt q) q).le)
  rw [sub_self] at h ⊢
  simp only [Matrix.zero_apply, _root_.norm_zero, zero_mul, Finset.sum_const_zero] at h
  rw [AlgEquiv.commutes, norm_algebraMap']
  linarith

end AffineSignedPerm
