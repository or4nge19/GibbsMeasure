/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopCalibration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelColumns
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelQuadratic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelMixed

/-!
# One pair of constants for the terminal input and the coarse kernel of the stop

QED3.tex 31a47c5 l.17382–17384 ("Use the calibrated constants `a' ≥ 1`, `0 < γ^F ≤ 1`"),
eq:interacting-terminal-input l.17409–17413, eq:interacting-coarse-first and
eq:interacting-coarse-mixed l.17471–17488: the print fixes ONE pair `(C^F, γ^F)` and reads every
estimate of the coarse kernel of the stop at it. The carrier proves the seam terminal input and the
estimates of the coarse kernel with SEPARATE existential pairs. Each of these statements is weaker
at a larger `C^F` and a smaller `γ^F > 0` (the scale `𝒮 = C^F (24/γ^F)³` and the decays
`e^{-(γ^F/2) d}` grow, the weights `e^{(γ^F/2) d}` shrink), so all of them hold at every pair with
`C^F` large and `γ^F` small: one statement, eventually as `C^F → ∞` and then `γ^F → 0⁺`.

* `AbelianGauge.eventually_seamTerminalInput_stopCoarseKernel_treeConstants`: the merged statement.
* `AbelianGauge.eventually_seamTerminalInput_stopCoarseKernel_treeConstants_witness`: one common
  pair at nonzero probe data.

## References

* QED3.tex 31a47c5: l.17382–17384, l.17409–17413, l.17438–17442, l.17471–17488,
  l.18626–18628.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Topology

universe u

namespace AbelianGauge
/-- WEAKER THAN THE PRINT, said first: as
`exists_seamTerminalInput_and_treeConstants_conditions`,
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le`,
`exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le` and
`exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le` (the base is the
antiperiodic seam; the constants are not the calibrated `C^F ≥ 608 e max(1, b) a'` of
l.17382–17384; the decay `e^{-(γ^F/2) d}` with `3𝒮` in place of `e^{-γ^F d}` with `C^F`;
`C_K' = 1328 𝒮²`; `ε_c = L^k |q| M_c`; the sets `P_c` hypotheses on the copies; disjoint `P_c`,
`P_{c'}` in place of the print's separation).
**One pair `(C^F, γ^F)` for the seam terminal input and the coarse kernel of the stop** (QED3.tex
31a47c5 l.17382–17384, l.17409–17413, l.17438–17442, l.17471–17488, l.18626–18628): for
`0 < ρ ≤ 1`, for every large enough `C^F` and then every small enough `γ^F > 0`: `1 ≤ C^F`,
`0 < γ^F ≤ 1`, `1 ≤ 𝒮 = C^F (24/γ^F)³` and, at this one pair, (i) the seam terminal input of
`exists_seamTerminalInput_and_treeConstants_conditions`, (ii) the conclusion of
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le` (`hK`, `hrow₁`,
`hcol₁`), (iii) that of `exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le` (`hQ`),
(iv) that of `exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le` (`hdA₁`,
`hrow₂`), and (v) at the frame's reading `(C^F, γ^F) := (3𝒮, γ^F/2)`: `1328 𝒮² ≤ C_K` and the
conditions of `treeConstants_conditions`. Each of the four existential statements is a
projection of this one after `Filter.Eventually.exists`. PROOF: the four pairs merge at the
largest `C^F` and the smallest `γ^F`: a larger `C^F` and a smaller `γ^F` enlarge `𝒮`, every
bound and every decay `e^{-(γ^F/2) d}`, shrink the weight `e^{(γ^F/2) d}` of (i) and strengthen
the smallness premise in `𝒮` and the premise `ϑ ≤ γ^F/2`.
HOW THE FRAME READS THE PAIR (`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`
at the rate `γ_F := γ^F/2`): `B_hK`, `B_hrow₁`, `B_hcol₁` from (ii) at `C₁ = 226 (3𝒮)²`; `B_hQ`
from (iii) with `1328 𝒮² ≤ C_K` of (v); `B_hdA₁`, `B_hrow₂` from (iv) at
`C_H = 203 M (3𝒮)² = legDerivConst M (3𝒮)`; `B_hγ`, `B_hγ1` from `0 < γ^F ≤ 1`; the fourteen
closed conditions `hαG`, `hϑ₀`, `hCV`, `hϑL`, `B_hhL`, `B_hhG`, `B_hKpol`, `B_hϑγ`, `B_hϑM`,
`B_hCK0`, `B_hCK`, `B_hCH`, `B_hC₁`, `B_hCK₁` from (v). -/
theorem eventually_seamTerminalInput_stopCoarseKernel_treeConstants {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∀ᶠ CF in (Filter.atTop : Filter ℝ), ∀ᶠ γF in 𝓝[>] (0 : ℝ),
      1 ≤ CF ∧ 0 < γF ∧ γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      (∀ (L : ℕ) [NeZero L], 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (J : ℕ) [NeZero J] (μ : ℝ), 0 ≤ μ →
        μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
        IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * J)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q))).det ∧
        (blockMajorantNorm (expWeight (γF / 2) fun y y' : Fin 3 → ZMod J ↦
            (ZMod.torusSupDist y y' : ℝ))
          (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * J)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q)))⁻¹ :
            ℝ) ≤ responseScaleConst CF γF) ∧
      (∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N']
        [NeZero (L ^ k * N')] (μ μm : ℝ), 0 < μm → μm ≤ μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ (σ : Type u) [Fintype σ] [DecidableEq σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
        (e es h Cβ ε : ℝ), 0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      ∀ (c : σ) (Mc : ℝ), (∀ l, |ĉ c l| ≤ Mc) → ∀ P : Finset (Fin 3 → ZMod N'),
      (∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
        torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P) →
      ∀ D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
      ∃ K₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
              (chamberSitePhase L k q (∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)) - D₀)
              (ofLex j).1 (ofLex j').1 else 0)
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0)
          (t c)) ∧
        (∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * responseScaleConst CF γF) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
              Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ)))) ∧
        ∀ (j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y : Fin 3 → ZMod N'),
          ∑ j ∈ univ.filter
              (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * responseScaleConst CF γF) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(γF / 2 * (ZMod.torusSupDist y z : ℝ))) *
              Real.exp (-(γF / 2 * (ZMod.torusSupDist z (ofLex j').1.1 : ℝ)))) ∧
      (∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N']
        [NeZero (L ^ k * N')] (μ μm : ℝ), 0 < μm → μm ≤ μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ (σ : Type u) [Fintype σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
        (e es h Cβ ε : ℝ), 0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      ∀ (Ng : Type u) [AddCommGroup Ng] [Module ℂ Ng]
        [LinearOrder (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)]
        (b' : Module.Basis (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ℂ Ng) (hG ϑ : ℝ),
        0 ≤ hG → 0 ≤ ϑ → ϑ ≤ γF / 2 →
      ExteriorAlgebra.treeRootNorm b' hG (ExteriorAlgebra.diamWeight ϑ
          fun j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
            ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1)
        (∑ j, ∑ j', (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
            (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)) -
          coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
            (ofLex j).1 (ofLex j').1 else 0) •
          (ExteriorAlgebra.ι ℂ (b' j) * ExteriorAlgebra.ι ℂ (b' j'))) ≤
      4 * hG ^ 2 * (1328 * responseScaleConst CF γF ^ 2) * es ^ (3 * ε)) ∧
      (∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N']
        [NeZero (L ^ k * N')] (μ μm : ℝ), 0 < μm → μm ≤ μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ (σ : Type u) [Fintype σ] [DecidableEq σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
        (e es h Cβ ε : ℝ), 0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      ∀ (c c' : σ), c ≠ c' → ∀ (Mc Mc' : ℝ), (∀ l, |ĉ c l| ≤ Mc) → (∀ l, |ĉ c' l| ≤ Mc') →
      ∀ P P' : Finset (Fin 3 → ZMod N'), Disjoint P P' →
      (∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
        torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P) →
      (∀ l, ĉ c' l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P' ∧
        torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P') →
      ∀ M : ℝ, 1 ≤ M →
      ∀ D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
      ∃ K₂ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          deriv (fun z ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (∑ c'', Function.update (Function.update t c' w) c z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
              (chamberSitePhase L k q (∑ c'', Function.update (Function.update t c' w) c z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)) -
              D₀) (ofLex j).1 (ofLex j').1 else 0) (t c))
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0)
          (t c')) ∧
        ∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          (203 * M * (3 * responseScaleConst CF γF) ^ 2) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) *
            ((L : ℝ) ^ k * |q| * Mc') * ∑ z ∈ P, ∑ z' ∈ P',
            (Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z z' : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z' y' : ℝ))) +
              Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z' : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z' z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ))))) ∧
      ∀ {L : ℕ}, 1 < L → ∀ {m : ℕ}, 1 ≤ m →
        let CF' : ℝ := 3 * responseScaleConst CF γF
        let γF' : ℝ := γF / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let sF : ℝ := (24 / γF') ^ 3
        let hLc : ℝ := 6 * responseScaleConst CF' γF'
        let CH : ℝ := legDerivConst M CF'
        let CK : ℝ := 226 * responseScaleConst CF' γF' ^ 2
        let C₁ : ℝ := 226 * CF' ^ 2
        let bm : ℝ := 1 - (L : ℝ)⁻¹
        let μm : ℝ := (L : ℝ)⁻¹ ^ 3
        let hG : ℝ := 1 + √(bm⁻¹ + μm⁻¹)
        let θCT : ℝ := μm / (12 * Real.exp 1)
        let ϑ₀ : ℝ := min (θCT / 2) (min (γF' / 8) (1 / M))
        let αG : ℝ := 2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / θCT) ^ 3
        1328 * responseScaleConst CF γF ^ 2 ≤ CK ∧ 0 ≤ αG ∧ 0 < ϑ₀ ∧ 0 ≤ insertionConst CH γF' ∧
          ϑ₀ * M ≤ 2 ∧ 1 ≤ hLc ∧ 1 ≤ hG ∧ 1 ≤ Polymer.count₀ ∧ ϑ₀ ≤ γF' / 8 ∧ ϑ₀ * M ≤ 1 ∧
          0 ≤ CK ∧ CK ≤ CH * sF ^ 2 ∧ 2 ≤ CH ∧ 0 ≤ C₁ ∧ C₁ * sF ^ 2 ≤ CK := by
  obtain ⟨F₀, hF₀, γ₀, hpos₀, -, h𝒮₀, HT, -⟩ :=
    exists_seamTerminalInput_and_treeConstants_conditions hρ
  obtain ⟨F₁, hF₁, γ₁, hpos₁, -, h𝒮₁, HC⟩ :=
    exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le.{u} hρ hρ1
  obtain ⟨F₂, hF₂, γ₂, hpos₂, -, h𝒮₂, HQ⟩ :=
    exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le.{u} hρ hρ1
  obtain ⟨F₃, hF₃, γ₃, hpos₃, -, h𝒮₃, HM⟩ :=
    exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le.{u} hρ hρ1
  have hmin : 0 < min (min γ₀ γ₁) (min (min γ₂ γ₃) 1) :=
    lt_min (lt_min hpos₀ hpos₁) (lt_min (lt_min hpos₂ hpos₃) one_pos)
  filter_upwards [Filter.eventually_ge_atTop (max (max F₀ F₁) (max F₂ F₃))] with CF hCF
  filter_upwards [Ioc_mem_nhdsGT hmin] with γF hγF
  obtain ⟨hγ0, hγm⟩ := hγF
  simp only [le_min_iff] at hγm
  obtain ⟨⟨hγγ₀, hγγ₁⟩, ⟨hγγ₂, hγγ₃⟩, hγ1⟩ := hγm
  simp only [max_le_iff] at hCF
  obtain ⟨⟨hFF₀, hFF₁⟩, hFF₂, hFF₃⟩ := hCF
  have hS : ∀ {C g : ℝ}, 1 ≤ C → C ≤ CF → γF ≤ g →
      responseScaleConst C g ≤ responseScaleConst CF γF := by
    intro C g hC hCC hg
    have hgpos : 0 < g := hγ0.trans_le hg
    unfold responseScaleConst
    exact mul_le_mul hCC (pow_le_pow_left₀ (div_nonneg (by norm_num) hgpos.le)
      (div_le_div_of_nonneg_left (by norm_num) hγ0 hg) 3)
      (pow_nonneg (div_nonneg (by norm_num) hgpos.le) 3) (by linarith)
  have h𝒮 : 1 ≤ responseScaleConst CF γF := le_trans h𝒮₀ (hS hF₀ hFF₀ hγγ₀)
  have hE : ∀ {g : ℝ}, γF ≤ g → ∀ d : ℕ,
      Real.exp (-(g / 2 * (d : ℝ))) ≤ Real.exp (-(γF / 2 * (d : ℝ))) := fun hg d ↦
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)))
  have hsmall : ∀ {L : ℕ} {μm es ε S₀ : ℝ}, 1 < L → 0 < μm → 0 < es → 1 ≤ S₀ →
      S₀ ≤ responseScaleConst CF γF →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * S₀ ^ 2) * es ^ (2 * ε) ≤ 1 / 2 := by
    intro L μm es ε S₀ hL hμm hes hS₀ hS₀S h
    refine le_trans ?_ h
    have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    have hb : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
    have hA : 0 ≤ 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) :=
      mul_nonneg (by norm_num) (add_nonneg (inv_pos.2 hb).le (div_pos (by norm_num) hμm).le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hS₀S 2) (by norm_num)) hA) (Real.rpow_nonneg hes.le _)
  have hrow : ∀ {S₀ g X : ℝ} {ι : Type} (P : Finset ι) (d₁ d₂ : ι → ℕ), 1 ≤ S₀ →
      S₀ ≤ responseScaleConst CF γF → γF ≤ g → 0 ≤ X →
      226 * (3 * S₀) ^ 2 * X * ∑ z ∈ P, Real.exp (-(g / 2 * (d₁ z : ℝ))) *
          Real.exp (-(g / 2 * (d₂ z : ℝ))) ≤
        226 * (3 * responseScaleConst CF γF) ^ 2 * X * ∑ z ∈ P,
          Real.exp (-(γF / 2 * (d₁ z : ℝ))) * Real.exp (-(γF / 2 * (d₂ z : ℝ))) := by
    intro S₀ g X ι P d₁ d₂ hS₀ hS₀S hg hX
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by norm_num)) hX)
      (sum_le_sum fun z _ ↦ mul_le_mul (hE hg _) (hE hg _) (Real.exp_pos _).le
        (Real.exp_pos _).le)
      (sum_nonneg fun z _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
      (mul_nonneg (by positivity) hX)
  have hmix : ∀ {S₀ g M X Y : ℝ} {ι : Type} (P P' : Finset ι) (a b c a' b' c' : ι → ι → ℕ),
      1 ≤ S₀ → S₀ ≤ responseScaleConst CF γF → γF ≤ g → 0 ≤ M → 0 ≤ X → 0 ≤ Y →
      (203 * M * (3 * S₀) ^ 2) ^ 2 * X * Y * ∑ z ∈ P, ∑ z' ∈ P',
          (Real.exp (-(g / 2 * (a z z' : ℝ))) * Real.exp (-(g / 2 * (b z z' : ℝ))) *
              Real.exp (-(g / 2 * (c z z' : ℝ))) +
            Real.exp (-(g / 2 * (a' z z' : ℝ))) * Real.exp (-(g / 2 * (b' z z' : ℝ))) *
              Real.exp (-(g / 2 * (c' z z' : ℝ)))) ≤
        (203 * M * (3 * responseScaleConst CF γF) ^ 2) ^ 2 * X * Y * ∑ z ∈ P, ∑ z' ∈ P',
          (Real.exp (-(γF / 2 * (a z z' : ℝ))) * Real.exp (-(γF / 2 * (b z z' : ℝ))) *
              Real.exp (-(γF / 2 * (c z z' : ℝ))) +
            Real.exp (-(γF / 2 * (a' z z' : ℝ))) * Real.exp (-(γF / 2 * (b' z z' : ℝ))) *
              Real.exp (-(γF / 2 * (c' z z' : ℝ)))) := by
    intro S₀ g M X Y ι P P' a b c a' b' c' hS₀ hS₀S hg hM hX hY
    have hc : 0 ≤ 203 * M * (3 * S₀) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hM) (sq_nonneg _)
    have hC : (203 * M * (3 * S₀) ^ 2) ^ 2 ≤ (203 * M * (3 * responseScaleConst CF γF) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hc (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) (mul_nonneg (by norm_num) hM)) 2
    have h3 : ∀ x y w : ℕ, Real.exp (-(g / 2 * (x : ℝ))) * Real.exp (-(g / 2 * (y : ℝ))) *
        Real.exp (-(g / 2 * (w : ℝ))) ≤ Real.exp (-(γF / 2 * (x : ℝ))) *
          Real.exp (-(γF / 2 * (y : ℝ))) * Real.exp (-(γF / 2 * (w : ℝ))) := fun x y w ↦
      mul_le_mul (mul_le_mul (hE hg x) (hE hg y) (Real.exp_pos _).le (Real.exp_pos _).le)
        (hE hg w) (Real.exp_pos _).le (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hX) hY)
      (sum_le_sum fun z _ ↦ sum_le_sum fun z' _ ↦ add_le_add (h3 _ _ _) (h3 _ _ _))
      (sum_nonneg fun z _ ↦ sum_nonneg fun z' _ ↦ by positivity)
      (mul_nonneg (mul_nonneg (by positivity) hX) hY)
  refine ⟨le_trans hF₀ hFF₀, hγ0, hγ1, h𝒮, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ hL k hk J _ μ hμ hμ1 q hq
    obtain ⟨hU, hB⟩ := HT L hL k hk J μ hμ hμ1 q hq
    refine ⟨hU, le_trans (NNReal.coe_le_coe.2 ?_) (hB.trans (hS hF₀ hFF₀ hγγ₀))⟩
    have hw : ∀ y y' : Fin 3 → ZMod J,
        expWeight (γF / 2) (fun y y' : Fin 3 → ZMod J ↦ (ZMod.torusSupDist y y' : ℝ)) y y' ≤
          expWeight (γ₀ / 2) (fun y y' : Fin 3 → ZMod J ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
      fun y y' ↦ by
        rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    unfold blockMajorantNorm weightedSchurNorm
    exact max_le_max (weightedRowNorm_mono hw fun _ _ ↦ le_rfl)
      (weightedColNorm_mono hw fun _ _ ↦ le_rfl)
  · intro L _ hLo hL k hk N' _ _ μ μm hμm0 hμm hμ1 q hq σ _ _ ĉ e es h Cβ ε hes0 hes1 hh hCβ
      hesh hε hqe hĉ hcond t ht c Mc hMc P hP D₀
    have hX : 0 ≤ (L : ℝ) ^ k * |q| * Mc :=
      mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) k) (abs_nonneg q))
        ((abs_nonneg _).trans (hMc ⟨0, 0⟩))
    exact (HC L hLo hL k hk N' μ μm hμm0 hμm hμ1 q hq σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε
      hqe hĉ (hsmall hL hμm0 hes0 h𝒮₁ (hS hF₁ hFF₁ hγγ₁) hcond) t ht c Mc hMc P hP D₀).imp
      fun K₁ hK ↦ ⟨hK.1, fun j y' ↦ (hK.2.1 j y').trans
        (hrow P (ZMod.torusSupDist (ofLex j).1.1) (fun z ↦ ZMod.torusSupDist z y') h𝒮₁
          (hS hF₁ hFF₁ hγγ₁) hγγ₁ hX),
        fun j' y ↦ (hK.2.2 j' y).trans
          (hrow P (ZMod.torusSupDist y) (fun z ↦ ZMod.torusSupDist z (ofLex j').1.1) h𝒮₁
            (hS hF₁ hFF₁ hγγ₁) hγγ₁ hX)⟩
  · intro L _ hLo hL k hk N' _ _ μ μm hμm0 hμm hμ1 q hq σ _ ĉ e es h Cβ ε hes0 hes1 hh hCβ
      hesh hε hqe hĉ hcond t ht Ng _ _ _ b' hG ϑ hhG hϑ hϑγ
    refine (HQ L hLo hL k hk N' μ μm hμm0 hμm hμ1 q hq σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε
      hqe hĉ (hsmall hL hμm0 hes0 h𝒮₂ (hS hF₂ hFF₂ hγγ₂) hcond) t ht Ng b' hG ϑ hhG hϑ
      (hϑγ.trans (by linarith))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (hS hF₂ hFF₂ hγγ₂) 2) (by norm_num)) (by positivity))
      (Real.rpow_nonneg hes0.le _)
  · intro L _ hLo hL k hk N' _ _ μ μm hμm0 hμm hμ1 q hq σ _ _ ĉ e es h Cβ ε hes0 hes1 hh hCβ
      hesh hε hqe hĉ hcond t ht c c' hcc' Mc Mc' hMc hMc' P P' hPP' hP hP' M hM D₀
    have hX : 0 ≤ (L : ℝ) ^ k * |q| * Mc :=
      mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) k) (abs_nonneg q))
        ((abs_nonneg _).trans (hMc ⟨0, 0⟩))
    have hY : 0 ≤ (L : ℝ) ^ k * |q| * Mc' :=
      mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) k) (abs_nonneg q))
        ((abs_nonneg _).trans (hMc' ⟨0, 0⟩))
    exact (HM L hLo hL k hk N' μ μm hμm0 hμm hμ1 q hq σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε
      hqe hĉ (hsmall hL hμm0 hes0 h𝒮₃ (hS hF₃ hFF₃ hγγ₃) hcond) t ht c c' hcc' Mc Mc' hMc hMc'
      P P' hPP' hP hP' M hM D₀).imp fun K₂ hK ↦ ⟨hK.1, fun j y' ↦ (hK.2 j y').trans
        (hmix P P' (fun z _ ↦ ZMod.torusSupDist (ofLex j).1.1 z)
          (fun z z' ↦ ZMod.torusSupDist z z') (fun _ z' ↦ ZMod.torusSupDist z' y')
          (fun _ z' ↦ ZMod.torusSupDist (ofLex j).1.1 z') (fun z z' ↦ ZMod.torusSupDist z' z)
          (fun z _ ↦ ZMod.torusSupDist z y') h𝒮₃ (hS hF₃ hFF₃ hγγ₃) hγγ₃ (by linarith) hX hY)⟩
  · intro L hL m hm
    have ht : 1 ≤ (24 / (γF / 2)) ^ 3 :=
      one_le_pow₀ ((one_le_div (half_pos hγ0)).2 (by linarith))
    have hCK : 1328 * responseScaleConst CF γF ^ 2 ≤
        226 * responseScaleConst (3 * responseScaleConst CF γF) (γF / 2) ^ 2 :=
      calc 1328 * responseScaleConst CF γF ^ 2
          ≤ 226 * 9 * (responseScaleConst CF γF ^ 2 * ((24 / (γF / 2)) ^ 3) ^ 2) := by
            nlinarith [le_mul_of_one_le_right (sq_nonneg (responseScaleConst CF γF))
              (one_le_pow₀ ht (n := 2)), sq_nonneg (responseScaleConst CF γF)]
        _ = 226 * responseScaleConst (3 * responseScaleConst CF γF) (γF / 2) ^ 2 := by
            unfold responseScaleConst
            ring
    exact ⟨hCK, treeConstants_conditions hL hm (CF := 3 * responseScaleConst CF γF)
      (γF := γF / 2) (by linarith) (half_pos hγ0) (by linarith)⟩
/-- **Witness at a nonzero probe field for one common pair** for
`eventually_seamTerminalInput_stopCoarseKernel_treeConstants`: at `ρ = 1` there is ONE pair
`C^F ≥ 1`, `0 < γ^F ≤ 1` at which, at the data of
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_cols_witness` and
`exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_witness` (`L = 3`, `k = 1`, every side
`N'`, one mark with the copy `ĉ = 1`, `P_c` all the unit blocks, `D₀ = 0`, `ε = 1/2`, `q = e_*`,
`h_G = 1`, `ϑ = 0`, the standard basis of the coarse generators), every hypothesis of (ii) and of
(iii) holds: at every `t` of a polydisc of positive radius the kernel has its derivative along the
mark with the row and the column chains, and the rooted tree norm of the quadratic term is at most
`4 · 1328 𝒮² e_*^{3/2}`, both at the same `𝒮 = C^F (24/γ^F)³` and the same rate `γ^F/2`. -/
theorem eventually_seamTerminalInput_stopCoarseKernel_treeConstants_witness (N' : ℕ)
    [NeZero N'] [NeZero (3 ^ 1 * N')] :
    ∃ CF ≥ (1 : ℝ), ∃ γF > (0 : ℝ), γF ≤ 1 ∧ ∃ q : ℝ, q ≠ 0 ∧ ∃ r > (0 : ℝ),
      Nonempty (LinearOrder (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) ∧
      ∀ [LinearOrder (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)] (t : Fin 1 → ℂ), ‖t‖ < r →
      (∃ K₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N' (siteCast rfl x))
              ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
              (linkPhaseC q (∑ c', Function.update t 0 w c' •
                  (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
                chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q))
              (chamberSitePhase 3 1 q (∑ c', Function.update t 0 w c' •
                  (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
                chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q)) - 0)
              (ofLex j).1 (ofLex j').1 else 0)
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0)
          (t 0)) ∧
        (∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * responseScaleConst CF γF) ^ 2 * ((3 : ℝ) ^ 1 * |q| * 1) *
            ∑ z ∈ (univ : Finset (Fin 3 → ZMod N')),
              Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ)))) ∧
        ∀ (j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y : Fin 3 → ZMod N'),
          ∑ j ∈ univ.filter
              (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * responseScaleConst CF γF) ^ 2 * ((3 : ℝ) ^ 1 * |q| * 1) *
            ∑ z ∈ (univ : Finset (Fin 3 → ZMod N')),
              Real.exp (-(γF / 2 * (ZMod.torusSupDist y z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z (ofLex j').1.1 : ℝ)))) ∧
      ExteriorAlgebra.treeRootNorm
        (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1
        (ExteriorAlgebra.diamWeight 0
          fun j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
            ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1)
        (∑ j, ∑ j', (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          (coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N' (siteCast rfl x))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (∑ c, t c •
                (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q))
            (chamberSitePhase 3 1 q (∑ c, t c •
                (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q)) -
          coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N' (siteCast rfl x))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q))
            (chamberSitePhase 3 1 q (chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q)))
            (ofLex j).1 (ofLex j').1 else 0) •
          (ExteriorAlgebra.ι ℂ
              (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
            ExteriorAlgebra.ι ℂ
              (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
      4 * 1 ^ 2 * (1328 * responseScaleConst CF γF ^ 2) * q ^ (3 * (1 / 2 : ℝ)) := by
  obtain ⟨CF, hCF⟩ := Filter.Eventually.exists
    (eventually_seamTerminalInput_stopCoarseKernel_treeConstants.{0} (ρ := 1) one_pos le_rfl)
  obtain ⟨γF, hCF1, hγF, hγF1, h𝒮, -, HC, HQ, -, -⟩ := Filter.Eventually.exists hCF
  obtain ⟨es, hes0, hes1, hesh, hqe, hcond, -, hĉ⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 N' (by norm_num) (μm := 1) one_pos h𝒮
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  refine ⟨CF, hCF1, γF, hγF, hγF1, es, hes0.ne',
    es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)), by positivity,
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩, fun t ht ↦ ?_⟩
  have htm : t ∈ Set.univ.pi fun _ : Fin 1 ↦
      Metric.ball (0 : ℂ) (es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ))) :=
    Set.mem_univ_pi.2 fun c ↦ mem_ball_zero_iff.2 ((norm_le_pi_norm t c).trans_lt ht)
  exact ⟨HC 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl N' 1 1 one_pos le_rfl le_rfl es
    hes0.ne' (Fin 1) (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh
    (by norm_num) hqe hĉ hcond t htm 0 1 (fun _ ↦ by norm_num) univ
    (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) 0,
    HQ 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl N' 1 1 one_pos le_rfl le_rfl es hes0.ne'
    (Fin 1) (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh
    (by norm_num) hqe hĉ hcond t htm _ (Pi.basisFun ℂ _) 1 0 zero_le_one le_rfl
    (half_pos hγF).le⟩
end AbelianGauge

/-- info:
'AbelianGauge.eventually_seamTerminalInput_stopCoarseKernel_treeConstants'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_seamTerminalInput_stopCoarseKernel_treeConstants

/-- info:
'AbelianGauge.eventually_seamTerminalInput_stopCoarseKernel_treeConstants_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_seamTerminalInput_stopCoarseKernel_treeConstants_witness
