/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMarksAnalytic
public import GibbsMeasure.Mathlib.Analysis.Complex.ParametricLog

/-!
# The logarithm of the terminal ratio at the marks of the stop is jointly continuous

QED3.tex 31a47c5 prop:interacting-factor (l.18101–18106): the normalized terminal ratio
`R_tm(t; θ, A) = Y_*^x(A + c_θ; 𝒞(t)) / Y_*^x(A + c_θ; 0)` "has a unique continuous logarithm
`𝒢(t; θ, A)` that vanishes at zero". Here, at the stop of the tuned trajectory and the stop image
`𝒞(t)` of the fine field of the marks (l.17154–17159), where the ratio is continuous on the
print's set: if it has no zero there, it has a logarithm continuous in `(t, θ, A)` jointly that
vanishes at `t = 0`.

In `AbelianGauge`:

* `exists_constants_continuousOn_log_chamberTerminalDensity_add_twist_div_marks` (REDUCTION).

## References

* QED3.tex 31a47c5: l.17154–17159, l.18088–18106, l.18136–18150.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- REDUCTION. PREMISES, named first: the terminal ratio at the marks has no zero on the set (the
print's "is nonzero", l.18102, which rests on eq:interacting-factor-bound l.18088–18093); the
numerical premises and the data and probe hypotheses of
`exists_constants_continuousOn_chamberTerminalDensity_add_twist_div_marks`, all standing.
WEAKER THAN THE PRINT, said first: the items said first in that statement (`ρ = 1/2`;
`{χ_*(A) = 1}` read as `A ∈ terminalSmall P` with `dirMean A = 0`; the marks on a finite set `F`
of cells, the polydisc a condition on the marks of `F` only); the uniqueness of the logarithm and
its analyticity in `t` are not restated (for each `(θ, A)` they follow from
`Complex.eqOn_of_exp_comp_eqOn` and `Complex.analyticOnNhd_of_exp_comp_eqOn`).

**The jointly continuous logarithm of the terminal ratio at the marks of the stop** (QED3.tex
31a47c5 prop:interacting-factor l.18101–18106, proof l.18141–18150): with `𝒮`, `M₀`, `c_δ` bound
before `L`, at the stop level `j + 1 = k_*`, write `Y(A; C)` for the terminal density of the
tuned trajectory, `A_θ = A + θ/(q N)`, `𝒞(t)` for the stop image of the fine field of the marks
and `R(t, θ, A) = Y(A_θ; 𝒞(t)) / Y(A_θ; 0)`. If `R` has no zero on `𝔻(t_x^+) × ℝ³ × {A}`, there
is `G`, continuous on that set in `(t, θ, A)` jointly, with `G(0, θ, A) = 0` for all `(θ, A)` and
`e^{G} = R` on the set. Proof: `R` is continuous there
(`exists_constants_continuousOn_chamberTerminalDensity_add_twist_div_marks`); the polydisc is
star convex about `0`; the homotopy lifting along rays
(`Complex.exists_continuousOn_exp_eq_div_of_starConvex_prod`) gives `G` with
`e^{G} = R / R(0, ·)`, and `R(0, θ, A) = 1` because `𝒞(0) = 0` and the zero-mark density is not
zero. -/
theorem exists_constants_continuousOn_log_chamberTerminalDensity_add_twist_div_marks {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * (L : ℝ) ^ (j + 1) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ (K' : ℕ) [NeZero K'] (cκ cfl : ℝ)
        (wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      (L ^ (j + 1) * L ^ m) * K' = L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m →
      Odd (L ^ (j + 1) * L ^ m / L ^ (j + 1)) →
      3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤ L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T K (j + 1)) Z) ≤ cκ) →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-(1 / 4) + ε)) →
    let Y : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) →
          ℝ) →
        (LatticeLink (Fin 3 → ZMod
            (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) → ℂ) → ℂ :=
        fun Ab Cm ↦
      chamberTerminalDensity (1 / 2) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm (1 / 2) L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity (1 / 2) L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep (1 / 2) L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) Ab Cm
    let Aθ : (Fin 3 → ℝ) ×
          (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) →
            ℝ) →
        LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ :=
        fun p ↦
      p.2 +
        fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
            (Fin 3) ↦ p.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
              ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))
    let Cmk : ((Fin 3 → ℕ) → ℂ) → LatticeLink (Fin 3 → ZMod
          (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) → ℂ :=
        fun t ↦
          ((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)
    let R : ((Fin 3 → ℕ) → ℂ) × (Fin 3 → ℝ) ×
          (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) →
            ℝ) → ℂ :=
        fun s ↦ Y (Aθ s.2) (Cmk s.1) / Y (Aθ s.2) 0
    (∀ x ∈ ({t : (Fin 3 → ℕ) → ℂ | ∀ u ∈ F,
          ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
            Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)} ×ˢ
        {p : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) |
          p.2 ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P ∧
            dirMean p.2 = 0}), R x ≠ 0) →
    ∃ G : ((Fin 3 → ℕ) → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) →
          ℝ) → ℂ,
      ContinuousOn G
        ({t : (Fin 3 → ℕ) → ℂ | ∀ u ∈ F,
          ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
            Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)} ×ˢ
        {p : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) |
          p.2 ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P ∧
            dirMean p.2 = 0}) ∧
      (∀ p, G (0, p) = 0) ∧
      ∀ x ∈ ({t : (Fin 3 → ℕ) → ℂ | ∀ u ∈ F,
          ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
            Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)} ×ˢ
        {p : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) |
          p.2 ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P ∧
            dirMean p.2 = 0}),
        Complex.exp (G x) = R x := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_constants_continuousOn_chamberTerminalDensity_add_twist_div_marks hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m hm p ↦ ?_
  obtain ⟨ē, hē, H1⟩ := hm p
  refine ⟨ē, hē, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop j hj pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh P hP0
    hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol hwt
    Y Aθ Cmk R hne
  have hcont := H1 hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop j hj pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh P hP0
    hPle K' cκ cfl wt hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol hwt
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hh0 : 0 < h := (mul_pos hη (pow_pos hL0 _)).trans_le hah
  have hC0 : (0 : ℝ) ≤ √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) := by positivity
  have hU : StarConvex ℝ (0 : (Fin 3 → ℕ) → ℂ)
      {t : (Fin 3 → ℕ) → ℂ | ∀ u ∈ F,
          ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
            Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)} := by
    intro t ht a b ha hb hab u hu
    have hb1 : b ≤ 1 := by linarith
    have hnorm : ‖(a • (0 : (Fin 3 → ℕ) → ℂ) + b • t) u‖ ≤ ‖t u‖ := by
      rw [smul_zero, zero_add, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1
    exact (mul_le_mul_of_nonneg_right hnorm hC0).trans_lt (ht u hu)
  have hU0 : (0 : (Fin 3 → ℕ) → ℂ) ∈
      {t : (Fin 3 → ℕ) → ℂ | ∀ u ∈ F,
          ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
            Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)} := by
    intro u _
    rw [Pi.zero_apply, norm_zero, zero_mul]
    exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hcont' : ContinuousOn R
      ({t : (Fin 3 → ℕ) → ℂ | ∀ u ∈ F,
          ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
            Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)} ×ˢ
        {p : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) |
          p.2 ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P ∧
            dirMean p.2 = 0}) :=
    hcont.mono fun x hx ↦ ⟨hx.1, hx.2.1, hx.2.2⟩
  obtain ⟨G, hGc, hG0, hG⟩ :=
    Complex.exists_continuousOn_exp_eq_div_of_starConvex_prod hU hU0 hcont' hne
  have hCmk0 : Cmk 0 = 0 := by
    funext l
    simp [Cmk]
  refine ⟨G, hGc, hG0, fun x hx ↦ ?_⟩
  have hR0 : R (0, x.2) = 1 := by
    have hne0 := hne (0, x.2) (Set.mk_mem_prod hU0 hx.2)
    simp only [R, hCmk0] at hne0 ⊢
    exact div_self (div_ne_zero_iff.1 hne0).1
  rw [hG x hx, hR0, div_one]

end AbelianGauge
