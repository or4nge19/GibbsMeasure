/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderStep

/-!
# lem:terminal-common-perturbation and prop:term-remainder at the printed `C₀² ≥ C_K`

The step-data reductions of lem:terminal-common-perturbation (QED3.tex 31a47c5 l.14899–14953)
and their composition into prop:term-remainder (l.14961–14995) under the print's hypothesis
`C₀² ≥ C_K` with `C_K = 226 𝒮²` (l.14900, l.17442), which the printed calibration supplies
(eq:constants-terminal-calibration l.21030–21036), and the third stop condition
`e^{1/4-9ε} ≤ 1/8` (eq:term-stop-conditions l.14837). The carrier's insertion constant along the
segment is `C_K' = 1328 𝒮²` (l.17678). It enters at two places, the first row of the table
(l.14935–14936) and the smallness `146 ε_B 𝒮 ≤ 1/2` of the segment, and both close at `226`:

* `AbelianGauge.termPerturbation_rows_le'`: with `226 C_K' ≤ 1328 C₀²` the first row is
  `2 (C_K'/C₀²) e^{1/2+ε} ℓ³ ≤ 2 (1328/226) e^{1/4+9ε} e^{1/4-8ε} ℓ³ ≤ 2 C₀ e^{1/4-8ε} ℓ³`, since
  `e^{1/4+9ε} ≤ e^{1/4-9ε} ≤ 1/8` and `1328/1808 ≤ 1 ≤ C₀`.
* `AbelianGauge.mul_mul_le_half_of_photonBound'`: `15 𝒮 ≤ C₀`, `8 C₀ ≤ e^{-ε}` and
  `e^{1-2ε} ≤ e^{1/4-9ε} ≤ 1/8` give `146 ε_B 𝒮 ≤ 73/960`.
* The two step-data reductions, the step density at one datum and the composition, each the
  primed form of the statement at `1328 𝒮² ≤ C₀²` with `226 𝒮² ≤ C₀²` and the third stop
  condition in its place; the forms at `1328 𝒮² ≤ C₀²` are unchanged.

## References

* QED3.tex 31a47c5: l.14830–14838, l.14899–14953, l.14961–14995, l.17442, l.17678,
  l.21030–21036.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
  ExteriorAlgebra
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- Label RV133-ae. THE TWO COMPUTATIONS AT THE PRINT'S C₀² ≥ C_K = 226𝒮². QED3.tex 31a47c5 l.14900,
l.17442, l.21036 with the stop conditions l.14835–14837: (rows) the first row of
eq:term-terminal-interaction-bound (l.14950) from 226·C_K′ ≤ 1328·C₀² and e^{1/4−9ε} ≤ 1/8;
(smallness) 146ε_B𝒮 ≤ 1/2 from 226𝒮² ≤ C₀², the second stop condition and e^{1/4−9ε} ≤ 1/8. The
third stop condition is a hypothesis of both and is used in both; it is a printed condition
(l.14837). In the remainder statement, where C₀ ≥ 1 and ε ≤ 1/6, the second stop condition alone
gives e^ε ≤ 1/8 and both conclusions; that route is not the compiled one. The statements at 1328𝒮² ≤
C₀² stand unchanged alongside.

**The three rows of lem:terminal-common-perturbation at the printed `C₀² ≥ C_K`** (QED3.tex
31a47c5 l.14935–14953 with l.14900, l.17442 and the third stop condition l.14837; the arithmetic
only). With `a_2 = C₀⁻¹ e^{-1/4+ε}` (l.14918), `0 < e ≤ 1`, `ε ≥ 0`, `C₀ ≥ 1`, `C_K ≥ 0` with `226
C_K ≤ 1328 C₀²` (at the carrier's `C_K' = 1328 𝒮²`, l.17678, this is `226 𝒮² ≤ C₀²`), `e^{1/4-9ε} ≤
1/8`, `c_κ ≥ 0`, `ε_B ≤ e^{1-ε}/2` (l.14876–14877, l.14926), `0 ≤ |P| ≤ ℓ³` and `|cubes| ≤ ℓ³`: the
coarse quadratic row `4 a_2² C_K ε_B |P|`, the mass row `4 e^{3/4-8ε} ℓ³ (C₀ a_2)²` and the activity
row `e^{1/4-7ε} c_κ |cubes|` sum to at most `(2C₀ + c_κ + 4) e^{1/4-8ε} ℓ³`. The first row:
`e^{1/2+ε} = e^{1/4+9ε} e^{1/4-8ε}` and `e^{1/4+9ε} ≤ e^{1/4-9ε} ≤ 1/8`, so `(C_K/C₀²) e^{1/2+ε} ≤
(1328/1808) e^{1/4-8ε}`. -/
theorem termPerturbation_rows_le' {e ε C₀ CK cκ εB Pc Kc ℓ3 : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀) (hCK0 : 0 ≤ CK) (hCK : 226 * CK ≤ 1328 * C₀ ^ 2)
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8) (hcκ0 : 0 ≤ cκ) (hεB : εB ≤ e ^ (1 - ε) / 2)
    (hP0 : 0 ≤ Pc) (hP : Pc ≤ ℓ3) (hK : Kc ≤ ℓ3) :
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
  have he : (e ^ (-(1 / 4) + ε)) ^ 2 * e ^ (1 - ε) =
      e ^ (1 / 4 + 9 * ε) * e ^ (1 / 4 - 8 * ε) := by
    rw [sq, ← Real.rpow_add he0, ← Real.rpow_add he0, ← Real.rpow_add he0]
    congr 1
    ring
  have hm : e ^ (3 / 4 - 8 * ε) * (e ^ (-(1 / 4) + ε)) ^ 2 = e ^ (1 / 4 - 6 * ε) := by
    rw [sq, ← Real.rpow_add he0, ← Real.rpow_add he0]
    congr 1
    ring
  have h9 : e ^ (1 / 4 + 9 * ε) ≤ 1 / 8 :=
    (hmono (1 / 4 + 9 * ε) (1 / 4 - 9 * ε) (by linarith)).trans hs₃
  have hq : CK * (C₀ ^ 2)⁻¹ ≤ 1328 / 226 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have h1 : 4 * (C₀⁻¹ * e ^ (-(1 / 4) + ε)) ^ 2 * (CK * εB * Pc) ≤
      2 * C₀ * e ^ (1 / 4 - 8 * ε) * ℓ3 := by
    calc 4 * (C₀⁻¹ * e ^ (-(1 / 4) + ε)) ^ 2 * (CK * εB * Pc)
        ≤ 4 * (C₀⁻¹ * e ^ (-(1 / 4) + ε)) ^ 2 * (CK * (e ^ (1 - ε) / 2) * ℓ3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hεB hCK0) hP hP0
            (mul_nonneg hCK0 (div_nonneg (hpos _).le zero_le_two))) (by positivity)
      _ = 2 * (CK * (C₀ ^ 2)⁻¹) * ((e ^ (-(1 / 4) + ε)) ^ 2 * e ^ (1 - ε)) * ℓ3 := by ring
      _ = 2 * (CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 4 + 9 * ε)) * e ^ (1 / 4 - 8 * ε) * ℓ3 := by
          rw [he]; ring
      _ ≤ 2 * C₀ * e ^ (1 / 4 - 8 * ε) * ℓ3 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ zero_le_two) (hpos _).le) hl
          calc CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 4 + 9 * ε) ≤ 1328 / 226 * (1 / 8) :=
                mul_le_mul hq h9 (hpos _).le (by norm_num)
            _ ≤ C₀ := by linarith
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

/-- Label RV133-ae. THE TWO COMPUTATIONS AT THE PRINT'S C₀² ≥ C_K = 226𝒮². QED3.tex 31a47c5 l.14900,
l.17442, l.21036 with the stop conditions l.14835–14837: (rows) the first row of
eq:term-terminal-interaction-bound (l.14950) from 226·C_K′ ≤ 1328·C₀² and e^{1/4−9ε} ≤ 1/8;
(smallness) 146ε_B𝒮 ≤ 1/2 from 226𝒮² ≤ C₀², the second stop condition and e^{1/4−9ε} ≤ 1/8. The
third stop condition is a hypothesis of both and is used in both; it is a printed condition
(l.14837). In the remainder statement, where C₀ ≥ 1 and ε ≤ 1/6, the second stop condition alone
gives e^ε ≤ 1/8 and both conclusions; that route is not the compiled one. The statements at 1328𝒮² ≤
C₀² stand unchanged alongside.

**The smallness of the segment at the printed `C₀² ≥ C_K`** (QED3.tex 31a47c5 l.14926 with
l.14900, l.17442 and the second and third stop conditions l.14835–14837): if `0 < e ≤ 1`, `ε ≥ 0`,
`4 (2C₀ + c_κ + 5 c_fl + 6) ℓ³ ≤ e^{-ε}` with `c_κ, c_fl ≥ 0`, `ℓ³ ≥ 1`, `e^{1/4-9ε} ≤ 1/8`, `226 𝒮²
≤ C₀²` with `C₀, 𝒮 ≥ 0`, and `ε_B ≤ e^{1-ε}/2`, then `146 ε_B 𝒮 ≤ 1/2`; in fact `146 ε_B 𝒮 ≤
73/960`, from `15 𝒮 ≤ C₀`, `8 C₀ ≤ e^{-ε}` and `e^{1-2ε} ≤ e^{1/4-9ε}`. Without the third stop
condition this route gives only `(73/120) e^{1-2ε}`. -/
theorem mul_mul_le_half_of_photonBound' {e ε C₀ cκ cfl ℓ3 εB 𝒮 : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hε0 : 0 ≤ ε) (hcκ : 0 ≤ cκ) (hcfl : 0 ≤ cfl) (hℓ : 1 ≤ ℓ3)
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * ℓ3 ≤ e ^ (-ε)) (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hC₀ : 0 ≤ C₀) (h𝒮 : 0 ≤ 𝒮) (hCK : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2) (hεB : εB ≤ e ^ (1 - ε) / 2) :
    146 * εB * 𝒮 ≤ 1 / 2 := by
  have h8 : 8 * C₀ ≤ e ^ (-ε) := by
    have h2 : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * 1 ≤ 4 * (2 * C₀ + cκ + 5 * cfl + 6) * ℓ3 :=
      mul_le_mul_of_nonneg_left hℓ (by linarith)
    linarith
  have h15 : 15 * 𝒮 ≤ C₀ := by
    by_contra hcon'
    have hcon := not_le.1 hcon'
    have h1 : 0 < C₀ + 15 * 𝒮 := by linarith
    nlinarith [mul_pos (sub_pos.2 hcon) h1, sq_nonneg 𝒮]
  have hp1 : 0 ≤ e ^ (1 - ε) := (Real.rpow_pos_of_pos he0 _).le
  have hexp : e ^ (1 - ε) * e ^ (-ε) ≤ 1 / 8 := by
    rw [← Real.rpow_add he0]
    exact (Real.rpow_le_rpow_of_exponent_ge he0 he1 (by linarith)).trans hs₃
  calc 146 * εB * 𝒮 ≤ 146 * (e ^ (1 - ε) / 2) * (C₀ / 15) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hεB (by norm_num)) (by linarith) h𝒮
          (mul_nonneg (by norm_num) (div_nonneg hp1 (by norm_num)))
    _ = 73 / 120 * (e ^ (1 - ε) * (8 * C₀)) := by ring
    _ ≤ 73 / 120 * (e ^ (1 - ε) * e ^ (-ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hp1) (by norm_num)
    _ ≤ 73 / 120 * (1 / 8) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ ≤ 1 / 2 := by norm_num

/-- **lem:terminal-common-perturbation at the step data at the printed `C₀² ≥ C_K`** (QED3.tex
31a47c5, the first line of eq:term-terminal-interaction-bound l.14947–14953 from the table
l.14929–14946; `C₀² ≥ C_K` l.14900, `C_K = 226 𝒮²` l.17442): REDUCTION, NOT the source statement.
PREMISES, named first: the activity bound `‖𝓔‖ ≤ e^{1/4-7ε}` (`activityNorm` at the weight `h`) with
`(𝒜, C)` in its domain and the mass bound `|m| ≤ e^{3/4-8ε}` (l.14901–14902; of the controlled
trajectory, prop:rgfl-continuation); the field rows of both substitutions at `B = 𝒜 + C + A_χ`
(eq:interacting-global-field-rows l.17424–17427, `C^F ≤ C₀`); the terminal input at the twist `(u,
ψ_t)`, unweighted (eq:interacting-terminal-input l.17409–17413). Weaker than the print, first: the
premises; the third stop condition `e^{1/4-9ε} ≤ 1/8` (l.14837, imposed at the stop by
l.14830–14831) is a hypothesis; the curve `s ↦ (u e^{s c}, ψ_t e^{s d})` from the twist to `B` and
its local data (charges `|c| ≤ η ε_B` and phase direction `|d| ≤ (3/2) ε_B` on the blocks of `P`, `θ
h ≤ 8`, the phase bounds, `146 ε_B 𝒮 ≤ 1/2`), the photon bound `ε_B ≤ e^{1-ε}/2` (l.14876–14877,
l.14926), `h ≥ C₀ a_2 = e^{-1/4+ε}` on every leg (l.17861–17863), the cube count and `|cubes| ≤ N³`
are hypotheses; `k ≥ 1`. The hypothesis on `C₀` is the print's `226 𝒮² ≤ C₀²` (`C₀² ≥ C_K`, l.14900,
`C_K = 226 𝒮²`, l.17442; supplied by the calibration l.21030–21036). The carrier's insertion
constant `C_K' = 1328 𝒮²` (l.17678) enters the first row only, which closes with the third stop
condition (`termPerturbation_rows_le'`). Conclusion, at the weight `a_2 = C₀⁻¹ e^{-1/4+ε}` (l.14918)
and for every even `V` whose value is `I_k^x[m, 𝓔](𝒜, C)`: the coefficient norm of `⟨Ψ̄, (D_k(B) -
D_k(u, ψ_t)) Ψ⟩` plus `‖V‖_{a_2}` is at most `(2C₀ + c_κ + 4) e^{1/4-8ε} N³`, the premise `hV` of
`AffineSignedPerm.exists_terminalDensity_eq_mul_one_add_of_termStop` at `ℓ = N`. The form at `1328
𝒮² ≤ C₀²` is `weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le`. -/
theorem weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le'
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
  exact termPerturbation_rows_le' he0 he1 hε0 hC₀ (by positivity) (by linarith) hs₃ hcκ0 hεB
    (Nat.cast_nonneg _) hP hCb

/-- **lem:terminal-common-perturbation at the step data from the photon bound, at the printed `C₀² ≥
C_K`** (QED3.tex 31a47c5, the first line of eq:term-terminal-interaction-bound l.14947–14953 from
the table l.14929–14946, along the segment of l.14871–14882; `C₀² ≥ C_K` l.14900, `C_K = 226 𝒮²`
l.17442): REDUCTION, NOT the source statement, at a REAL total connection only (`𝒜 + C + A_χ = 𝒜⁰ +
B_t` with `𝒜⁰`, `B_t` real; the print's lemma has `C ∈ 𝔛_k` complex, l.14903, and is used at `C =
𝒞(t)`, l.18110–18117; this form serves prop:term-remainder, `C = 0`). PREMISES, named first: the
activity bound `‖𝓔‖ ≤ e^{1/4-7ε}` with `(𝒜, C)` in its domain and the mass bound `|m| ≤ e^{3/4-8ε}`
(l.14901–14902); the field rows of both substitutions at `B = 𝒜 + C + A_χ`
(eq:interacting-global-field-rows l.17424–17427, `C^F ≤ C₀`); the bound of the terminal input at the
twist, unweighted (eq:interacting-terminal-input l.17409–17413). Weaker than the print, first: the
premises; the real total connection; the photon bound `|q 𝒜⁰| ≤ η_k ε_B` with `ε_B ≤ e^{1-ε}/2`
(l.14876–14877, l.14926) is a hypothesis; the second and third stop conditions (l.14835–14837) are
hypotheses (the smallness of the segment and the first row); `0 ≤ ρ ≤ 1` (the print: `0 < ρ < 1`,
l.10244); `h ≥ C₀ a_2 = e^{-1/4+ε}` on every leg (l.17861–17863), the cube count and `|cubes| ≤ N³`
are hypotheses; `k ≥ 1`. The hypothesis on `C₀` is the print's `226 𝒮² ≤ C₀²` (`C₀² ≥ C_K`, l.14900,
`C_K = 226 𝒮²`, l.17442; supplied by the calibration l.21030–21036). `ε ≤ 1/2` is not a hypothesis
(the third stop condition with `0 < e ≤ 1` forces `ε < 1/36`). Discharged: the curve from the twist
`B_t` to `B = 𝒜⁰ + B_t`, its end-point identities, charges and phase direction, its unimodular
phases (`θ = 1`, `𝔦 = 0`), the hopping row sum `3(ρ + 1)`, `146 ε_B 𝒮 ≤ 1/2`
(`mul_mul_le_half_of_photonBound'`) and the invertibility of the twist's blocked operator (`B_t`
real, prop:rg-step-real-inverses l.10297–10302). Conclusion, at the weight `a_2 = C₀⁻¹ e^{-1/4+ε}`
(l.14918) and for every even `V` whose value is `I_k^x[m, 𝓔](𝒜, C)`: the coefficient norm of `⟨Ψ̄,
(D_k(B) - D_k(B_t)) Ψ⟩` plus `‖V‖_{a_2}` is at most `(2C₀ + c_κ + 4) e^{1/4-8ε} N³`. The form at
`1328 𝒮² ≤ C₀²` and `ε ≤ 1/2` is
`weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon`. -/
theorem weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon'
    (ρ μk : ℝ) (L : ℕ) [NeZero L] (hL1 : 1 < L) (hLo : Odd L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (A0 Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (hB : 𝒜 + C + chamberSeamField T αχ = (fun l ↦ (A0 l : ℂ)) + fun l ↦ (Rt l : ℂ))
    {e ε C₀ cκ cfl : ℝ} {h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ} {κ : ℝ}
    {d : Finset Cb → ℝ}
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
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt l : ℂ))
        (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hμ : 0 < μk) {εB : ℝ}
    (hA0 : ∀ l, |q * A0 l| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB) (hεB : εB ≤ e ^ (1 - ε) / 2)
    (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀)
    (hCK : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2) (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8) (hcfl : 0 ≤ cfl)
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε))
    (hh : ∀ g, e ^ (-(1 / 4) + ε) ≤ h g) (hne : ∀ Z ∈ Pol, Z.Nonempty) (hcκ0 : 0 ≤ cκ)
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
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt l : ℂ))
          (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))) +
        ‖WeightedEven.reweight _ 1 wt V‖ ≤
      (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (N : ℝ) ^ 3 := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (by exact_mod_cast pow_pos (NeZero.pos L) k)
  have hεB0 : 0 ≤ εB := (mul_nonneg_iff_of_pos_left hLk).1 ((abs_nonneg _).trans (hA0 ⟨0, 0⟩))
  have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hF := (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL1 k hk hT hμ q
    (fun l ↦ (Rt l : ℂ)) (fun l ↦ Complex.ofReal_im _)).1
  have hz := linkPhaseC_ofReal_eq_circle q Rt
  rw [hz] at hF hS ⊢
  exact weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le' ρ μk L hL1
    k hk N sc hT cube q α αχ m Pol 𝓔 𝒜 C hE hζ hm hH hHb
    (fun b ↦ Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm b)))
    (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)) h𝒮 hF hS
    (c := fun b : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 ↦
      Complex.I * q * (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ))
    (U := fun (r : ℂ) (x : Fin 3 → ZMod T) ↦ Units.mk0 (Complex.exp (r * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
        (fun b ↦ (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
      (Complex.exp_ne_zero _))
    (fun x : Fin 3 → ZMod T ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k
      ZMod.torusLift (fun b ↦ (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))
    (by rw [hB]; exact linkPhaseC_ofReal_add_eq_circle_mul_exp q A0 Rt)
    (by rw [hB]; exact chamberSitePhase_ofReal_add L k q A0 _)
    (P := Finset.univ) (θ := 1) (hop := 3 * (ρ + 1)) (𝔦 := 0) hεB0 zero_le_one
    (by linarith) (by linarith) (by norm_num) (fun x _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun x ↦ norm_bondChargeC_I_mul_ofReal_le q A0 hA0 x)
    (fun r α ↦ sum_norm_bondHopping_chamberGamma_standard_last_le hρ r α) (fun r x ↦ rfl)
    (fun x ↦ by
      simp only [Finset.mem_univ, ↓reduceIte, mul_one]
      exact norm_I_mul_nestedPhaseMap_ofReal_le hLo k q A0 hεB0 hA0 x)
    (fun t _ x _ ↦ norm_bondPhaseC_circle_mul_exp_le_one
      (fun b ↦ Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm b)))
      (fun b ↦ A0 (LatticeLink.equivCubicalCell.symm b)) q t x)
    (fun t _ x ↦ by
      simp only [Pi.mul_apply, Units.val_mul, Units.val_mk0]
      exact (norm_chamberSitePhase_mul_exp_nestedPhaseMap_eq_one L k q Rt A0 t x).le.trans
        (by norm_num))
    (fun t _ x ↦ by
      simp only [Pi.mul_apply, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0, norm_inv]
      rw [norm_chamberSitePhase_mul_exp_nestedPhaseMap_eq_one L k q Rt A0 t x]
      norm_num)
    (mul_mul_le_half_of_photonBound' he0 he1 hε0 hcκ0 hcfl hN3 hs₂ hs₃ (by linarith)
      (by linarith) hCK hεB)
    he0 he1 hε0 hC₀ hCK hs₃ hεB hh hne hcκ0 hcκ hCb hwt V hVal

/-- **The step density at one coarse datum against the twist, from the photon bound, at the printed
`C₀² ≥ C_K`** (QED3.tex 31a47c5 eq:term-density-remainder l.14965–14969 at one coarse datum, through
the first line of eq:term-terminal-interaction-bound l.14947–14953 and eq:term-terminal-Gaussian
l.14988–14990; `C₀² ≥ C_K` l.14900, `C_K = 226 𝒮²` l.17442): REDUCTION, NOT the source statement.
PREMISES, named first: the activity bound `‖𝓔‖ ≤ e^{1/4-7ε}` with `(H_k^ph A, 0)` in its domain and
`|m| ≤ e^{3/4-8ε}` (l.14901–14902); the field rows of both substitutions at `B = H_k^ph A + A_χ`
(eq:interacting-global-field-rows l.17424–17427, `C^F ≤ C₀`); the terminal input at the twist `R_t`
(eq:interacting-terminal-input l.17409–17413, unweighted); the photon bound `|q 𝒜⁰| ≤ η_k ε_B`, `ε_B
≤ e^{1-ε}/2` (l.14876–14877), for the real split `H_k^ph A + A_χ = 𝒜⁰ + R_t`. Weaker than the print,
first: the premises; `0 ≤ ρ ≤ 1`; the first three stop conditions (l.14833–14837) at the operator's
`b_k`, `μ_k`; `ε ≤ 1/6`; `h ≥ e^{-1/4+ε}` on every leg, the cube count and `|cubes| ≤ N³`; `C = 0`.
The hypothesis on `C₀` is the print's `226 𝒮² ≤ C₀²` (`C₀² ≥ C_K`, l.14900, `C_K = 226 𝒮²`, l.17442;
supplied by the calibration l.21030–21036). Conclusion: `y_k^x(A; 0) = e^{-ε^v N³ + ∑ 𝔓(0)} (det
D_k(R_t) / det D_k(A_χ)) (1 + r)` with `‖r‖ ≤ ½ e^{1/4-9ε}`. The form at `1328 𝒮² ≤ C₀²` is
`exists_chamberTerminalDensity_eq_mul_one_add_of_photon`. -/
theorem exists_chamberTerminalDensity_eq_mul_one_add_of_photon' (ρ μk : ℝ) (L : ℕ)
    [NeZero L] (hL1 : 1 < L) (hLo : Odd L)
    (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T]
    (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (A0 Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hBB : B = chamberPhotonField L k N hT A + 0 + chamberSeamField T αχ)
    (hB : B = (fun l ↦ (A0 l : ℂ)) + fun l ↦ (Rt l : ℂ))
    {e ε C₀ cκ cfl : ℝ} {h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ} {κ : ℝ}
    {d : Finset Cb → ℝ}
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hE : activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)))
    (hζ : (chamberPhotonField L k N hT A, 0) ∈ dom) (hm : ‖m‖ ≤ e ^ (3 / 4 - 8 * ε))
    (hH : ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q B) (chamberSitePhase L k q B))
      (chamberPairQuotient L k sc q α B) i j‖ ≤ C₀)
    (hHb : ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q B) (chamberSitePhase L k q B))
      (chamberPairQuotient L k sc q α (-B)) i j‖ ≤ C₀)
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt l : ℂ))
        (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hμ : 0 < μk) {εB : ℝ}
    (hA0 : ∀ l, |q * A0 l| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB) (hεB : εB ≤ e ^ (1 - ε) / 2)
    (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6) (hC₀ : 1 ≤ C₀)
    (hCK : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2) (hcκ0 : 0 ≤ cκ) (hcfl : 0 ≤ cfl)
    (hs₁ : 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2))
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hh : ∀ g, e ^ (-(1 / 4) + ε) ≤ h g) (hne : ∀ Z ∈ Pol, Z.Nonempty)
    (hcκ : ∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ)
    (hCb : (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (hwt : ∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε)) :
    ∃ r : ℂ, chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A 0 =
        Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt l : ℂ))
              (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))).det) * (1 + r) ∧
      ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  subst hBB
  have hF := (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL1 k hk hT hμ q
    (fun l ↦ (Rt l : ℂ)) (fun l ↦ Complex.ofReal_im _)).1
  have hV :=
    weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon'
      ρ μk L hL1 hLo k hk N sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT A) 0 A0 Rt hB
      hE hζ hm hH hHb h𝒮 hS hρ hρ1 hμ hA0 hεB he0 he1 hε0 hC₀ hCK hs₃ hcfl hs₂ hh hne
      hcκ0 hcκ hCb hwt
      ⟨chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔
        (chamberPhotonField L k N hT A) 0,
        chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α αχ m Pol h𝓔 _ 0⟩ rfl
  rw [linkPhaseC_ofReal_eq_circle q Rt] at hV hF
  obtain ⟨r, hr, hr'⟩ := exists_chamberTerminalDensity_eq_mul_one_add_of_termStop hρ μk hμ L hL1
    k hk N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A 0
    (fun b ↦ Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm b)))
    (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))
    (norm_chamberSitePhase_of_im_eq_zero L k q (fun l ↦ Complex.ofReal_im _)) hF he0 he1 hε0 hε
    hC₀ hcκ0 hcfl hs₁ hs₂ hs₃ hwt hV
  refine ⟨r, ?_, hr'⟩
  rw [hr, linkPhaseC_ofReal_eq_circle q Rt]

/-- Label RV133-ad. REDUCTION, NOT prop:term-remainder. QED3.tex 31a47c5 l.14961–14971. PREMISES:
(M1) Y(θ, A) = Λ(θ)·y_k^x(A^g + c_θ; 0) (l.14140–14148, the gauge clause l.14151–14152); (VAC)
Λ(θ)e^{−ε^vN³+Σ𝔓(0)}·det D_k(R_θ)/det D_k(A_χ) = c(θ), the print's e^{−ε_k^vℓ_*³}R_θ^tw (l.14734,
l.14988–14990); (M2) ‖𝓔‖ ≤ e^{1/4−7ε} with (H_k^ph(A^g + c_θ), 0) in its domain, and |m| ≤
e^{3/4−8ε} (l.14901–14902); (ROWS) the field rows of both substitutions at B(θ, A) with C^F ≤ C₀
(l.17424–17427); (PHOTON) |q H_k^ph A^g| ≤ η_k ε_B with ε_B ≤ e^{1−ε}/2 (l.14864–14877). Conclusion:
for every θ and every mean-zero A within the curl scale p, Y(θ, A) = c(θ)(1 + r), ‖r‖ ≤ ½e^{1/4−9ε}
= ε₁ (l.14856, l.14965–14969). NOT STATED: 'For a controlled real pair on R ∈ {R^*, LR^*}' (one
stop; abstract Y, Λ, c); 'The remainder is continuous in (θ, A)' (l.14971). RESTRICTION: the Wilson
parameter is ρ = 1/2 (the value of the continuum theorem, l.949–950; the RG sections have 0 < ρ < 1,
l.10244). HYPOTHESES: the first three stop conditions (l.14833–14837) at the operator's b_k and μ_k;
ε ≤ 1/6; C₀ ≥ 1; in the form with 1328, 1328𝒮² ≤ C₀², which is C_K′ ≤ C₀² and not the print's; in
the form with 226, 226𝒮² ≤ C₀², the print's C₀² ≥ C_K (l.14900, l.17442, l.21036); h ≥ e^{−1/4+ε} on
every leg; non-empty polymers, the cube count c_κ, |cubes| ≤ N³; the carrier's window with sc ≥
M₀L^k. BINDER ORDER: ∃ 𝒮 ≥ 1, ∃ M₀, before L and every other datum; then the data, the premises, the
hypotheses, θ, A. Discharged: the terminal input at the twist R_θ = η_k c_θ + A_χ, the invertibility
there, the curve to B, the bridge from A_χ to the twist; in the form with 226 also the smallness of
the segment and the first row.

**prop:term-remainder at the stop from the step data, at the printed `C₀² ≥ C_K`** (QED3.tex
31a47c5 l.14961–14995; `C₀² ≥ C_K` l.14900, `C_K = 226 𝒮²` l.17442): REDUCTION, NOT the source
statement. PREMISES, named first, with their owners: (M1, lanes C9 and C9-B) the identification
`Y(θ, A) = Λ(θ) y_k^x(A^g + c_θ; 0)` of the density with the integrated step density at the gauge
representative `A^g` (eq:term-iterated-density l.14140–14148 along the trajectory, and the gauge
clause l.14151–14152); (VAC, lane C9 for the terminal vacuum and the normaliser `Λ`, this lane for
the twist ratio `det D_k(R_θ) / det D_k(A_χ)` against the antiperiodic coarse ratio `R(θ)`): `Λ(θ)
e^{-ε^v N³ + ∑ 𝔓(0)} det D_k(R_θ) / det D_k(A_χ) = c(θ)` (the print's `e^{-ε_k^v ℓ³} R_θ^tw`,
`R_θ^tw = det D_k(c_θ)/det D_k(0)`, l.14734, l.14988–14990); (M2, lane C9) the activity and mass
bounds of the trajectory at the stop, `‖𝓔‖ ≤ e^{1/4-7ε}` with `(H_k^ph(A^g + c_θ), 0)` in its domain
and `|m| ≤ e^{3/4-8ε}` (l.14901–14902, by prop:rgfl-continuation l.13602); (ROWS, this lane) the
field rows of both substitutions at `B(θ, A) = H_k^ph(A^g + c_θ) + A_χ`
(eq:interacting-global-field-rows l.17424–17427, `C^F ≤ C₀`); (PHOTON, this lane) the photon bound
`|q H_k^ph A^g| ≤ η_k ε_B` with `ε_B ≤ e^{1-ε}/2` (l.14864–14877). WEAKER than the print, first: the
premises; one stop and an abstract density `Y` and normaliser `c` (at `Y(θ, A) = towerFineDensity …
(A + θ/(q N))` and `c(θ) = c_ap e^{-V} R(θ)` the conclusion is the premise `hrem` of
`exists_matterDefect_matterPartition_le_of_remainder_perStop`); no continuity clause; `𝒮`
existential, chosen before `L`; the first three stop conditions (l.14833–14837) at the operator's
`b_k`, `μ_k`, the second and third also for the segment; `ε ≤ 1/6`; `h ≥ e^{-1/4+ε}` on every leg,
the cube count, `|cubes| ≤ N³`; the carrier's window for the terminal input with `sc ≥ M₀ L^k`. The
hypothesis on `C₀` is the print's `226 𝒮² ≤ C₀²` (`C₀² ≥ C_K`, l.14900, `C_K = 226 𝒮²`, l.17442;
supplied by the calibration l.21030–21036). Discharged: the terminal input at the twist `R_θ = η_k
c_θ + A_χ` (the print's `c_θ`, l.14871–14875, here with the seam), the invertibility of `F_k` there,
the curve from the twist to `B`, the smallness of the segment and the first row at `226`, and the
bridge from the reference `A_χ` to the twist. SENTENCE TABLE against l.14961–14971: as for
`exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity` (the form at `1328 𝒮² ≤ C₀²`): the
controlled pair NOT stated; the identity with `|r| ≤ ε_1 = ½ e^{1/4-9ε}` the conclusion; the
continuity NOT stated. -/
theorem exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity' :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ (μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc K' : ℕ)
        [NeZero K'] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
        (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
        (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
        (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Ag : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
        (Rt : (Fin 3 → ℝ) → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
        (Bf : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
          LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
        (Y : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ)
        (Λ : (Fin 3 → ℝ) → ℂ) (cR : (Fin 3 → ℝ) → ℝ) (e ε C₀ cκ cfl p εB κ : ℝ)
        (h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d : Finset Cb → ℝ)
        (dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
        (wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 →
        Y θ A = Λ θ * chamberTerminalDensity (1 / 2) μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
          (Ag A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6]
              (1 / 2) (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt θ l : ℂ))
              (chamberSitePhase L k q fun l ↦ (Rt θ l : ℂ))).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6]
              (1 / 2) (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))).det)) = ((cR θ : ℝ) : ℂ)) →
      activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 →
        (chamberPhotonField L k N hT
          (Ag A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)), 0) ∈ dom) →
      ‖m‖ ≤ e ^ (3 / 4 - 8 * ε) →
      (∀ θ A, Bf θ A = chamberPhotonField L k N hT
          (Ag A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) + 0 +
        chamberSeamField T αχ) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 → ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T)
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC q (Bf θ A)) (chamberSitePhase L k q (Bf θ A)))
          (chamberPairQuotient L k sc q α (Bf θ A)) i j‖ ≤ C₀) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 → ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T)
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC q (Bf θ A)) (chamberSitePhase L k q (Bf θ A)))
          (chamberPairQuotient L k sc q α (-Bf θ A)) i j‖ ≤ C₀) →
      (∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p), dirMean A = 0 →
        ∀ l, |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k (Ag A))
          l| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB) →
      εB ≤ e ^ (1 - ε) / 2 →
      (∀ θ l, Rt θ l = ((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) +
        CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l)) →
      1 < L → Odd L → 1 ≤ k → 0 < μk → μk ≤ 1 →
      sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) → 3 * sc + L ^ k ≤ L ^ k * N →
      4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 6 → 1 ≤ C₀ → 226 * 𝒮 ^ 2 ≤ C₀ ^ 2 → 0 ≤ cκ → 0 ≤ cfl →
      8 * C₀ ^ 2 * (N : ℝ) ^ 6 * ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2) →
      4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε) →
      e ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e ^ (-(1 / 4) + ε) ≤ h g) → (∀ Z ∈ Pol, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ) →
      (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3 →
      (∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε)) →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 → ∃ r : ℂ, Y θ A = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
          ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  obtain ⟨_ϑ, _hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, H1⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le (ρ := 1 / 2) (by norm_num)
  refine ⟨𝒮, h𝒮, M₀, ?_⟩
  intro μk L _ k N _ T _ sc K' _ _ _ Cb _ _ hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 Ag Rt Bf Y Λ cR e ε C₀
    cκ cfl p εB κ h d dom wt _ hM1 hvac hE hζ hm hBf hH hHb hph hεB hRt hL1 hLo hk hμ hμ1 hNK hdvd
    hodd hN3 h4 hM he0 he1 hε0 hε hC₀ hCK hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt θ A hA hmean
  have hS := (H1 L hLo hL1 k hk N hT μk hμ.le hμ1 sc K' hNK hdvd hodd hN3 h4 hM q
    (fun ν ↦ ((L : ℝ) ^ k)⁻¹ * (θ ν / (q * N))) αχ 0 (Rt θ)
    (fun l ↦ by rw [hRt θ l]; simp only [Pi.zero_apply, add_zero])
    (fun _ _ ↦ 0) 0 le_rfl (by rw [zero_mul]; exact hcδ.le) (fun j x ν _ ↦ by simp)).2.2
  have hB : Bf θ A = (fun l ↦ ((linkTransport ((towerSize_eq k).trans hT.symm)
      (lineLandauMinimizer L N k (Ag A)) l : ℝ) : ℂ)) + fun l ↦ (Rt θ l : ℂ) := by
    rw [hBf θ A, chamberPhotonField_add_dirConst L k N hT (Ag A) (fun ν ↦ θ ν / (q * N))]
    funext l
    simp only [Pi.add_apply, add_zero, chamberPhotonField, chamberSeamField, hRt θ l]
    push_cast
    ring
  obtain ⟨r, hr, hr'⟩ := exists_chamberTerminalDensity_eq_mul_one_add_of_photon' (1 / 2) μk L hL1
    hLo k hk N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
    (Ag A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N))
    (linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k (Ag A))) (Rt θ)
    (Bf θ A) (hBf θ A) hB hE (hζ θ A hA hmean) hm (hH θ A hA hmean) (hHb θ A hA hmean) h𝒮 hS
    (by norm_num) (by norm_num) hμ (hph A hA hmean) hεB he0 he1 hε0 hε hC₀ hCK hcκ0 hcfl hs₁ hs₂
    hs₃ hh hne hcκ hCb hwt
  refine ⟨r, ?_, hr'⟩
  rw [hM1 θ A hA hmean, hr, ← hvac θ]
  ring

end AbelianGauge
