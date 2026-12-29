/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartitionPrintUnits
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopConstants

/-!
# The two-stop remainder and the common partition comparison with the constants before `L`

RESTRICTION, said first: the Wilson parameter `ρ = 1/2` (QED3.tex 31a47c5 l.949–950; the RG
sections have `0 < ρ < 1`, l.10244), as in the statements composed; both statements are REDUCTIONS.
prop:term-remainder (l.14961–14971) on the two tori and thm:term-common-partition
(l.15103–15149), in the print's units, with the constants `𝒮`, `M₀`, `c_δ` of the terminal input
bound after `α` and BEFORE the blocking factor `L`, the block basis `b_E`, the cube exponent `m`,
the exponent `p` and `ε`. The print chooses its constants "before the charge, mesh, volume and
twist: local inverses before `M`, weakened kernels after `M`, then charge ceilings valid at every
smaller charge" (l.20847–20849), and its stop conditions are "uniform in the cutoff"
(l.14846–14852). The charge ceiling `ē` stays after `(L, b_E, m, p, ε)`: it depends on the cube
side `L^m` through the photon constant `C_B`, whose `s_d = (2L+1)M` (l.5863, l.5962–5964,
l.21022–21023). The constants are those of
`exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits`, whose source binds them
from `α` alone.

* `AbelianGauge.exists_constants_forall_density_eq_mul_one_add_of_twoFlowStops_printedUnits`.
* `AbelianGauge.exists_constants_matterDefect_matterPartition_le_of_flowStops_printedUnits`.

## References

* QED3.tex 31a47c5: l.949–950, l.5863, l.5962–5964, l.10244, l.14846–14852, l.14961–14971,
  l.15103–15149, l.20845–20919, l.21022–21023.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian ChamberDirac Finset
open AbelianGauge.Extraction
open scoped NNReal ComplexOrder

universe u v w

namespace AbelianGauge

/-- **prop:term-remainder on the two tori at two stops of one flow, IN THE PRINT'S UNITS, with
`𝒮`, `M₀`, `c_δ` bound after `α` and before `L`** (QED3.tex 31a47c5 l.14961–14971, the head
l.14962: `R ∈ {R^*, LR^*}`). RESTRICTION: `ρ = 1/2`. REDUCTION, NOT the source statement, on the
premises of `exists_forall_density_eq_mul_one_add_of_twoFlowStops_printedUnits` at each stop, named
first and all standing (M1, VAC and M2 at each stop, the kernel clause `hP`, the READING `ε_B =
2 e_i C₀ ℓ_i² P_i ≤ c_δ` at each stop, the numerical premises); its weaker-than-print items and
its generalisation stand. ORDER OF THE BINDERS: `α`; `∃ 𝒮 ≥ 1, ∃ M₀, ∃ c_δ > 0`, which depend on
`α` only (those of `exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits`);
`L` with `L` odd and `13 ≤ L`, the block basis `b_E`, the cube exponent `m`, the exponent `p`,
`ε` with `0 ≤ ε ≤ 1/200`; `∃ ē > 0`, which depends on `(L, b_E, m, p, ε)` through the cube side
`L^m` in the photon constant `C_B` (`s_d = (2L+1)M`, l.5863, l.5962–5964); then as that statement:
the photon constants, `C^F`, `γ^F`, `r`, `K`, `v_K`, stop 1, stop 2. No constant comes later than
in the print's order (l.20847–20849). Conclusion: that of the statement above. -/
theorem exists_constants_forall_density_eq_mul_one_add_of_twoFlowStops_printedUnits {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L → 13 ≤ L → ∀ {κb : Type*} [Fintype κb],
      OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L) → ∀ (m : ℕ) (p : ℝ) {ε : ℝ},
      0 ≤ ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r K : ℕ) (vK : ℝ), 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      ∀ T₁ : ℕ,
      depthSizeIndex L m r T₁ vK 0 ≤ 0 → stopDepth L m r T₁ vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T₁ K vK)) ≤ ē →
      ∀ j₁ : ℕ, j₁ + 1 = stopLevel L m r T₁ K vK →
      ∀ P₁ : ℝ, 0 ≤ P₁ → P₁ ≤ depthLogCharge L vK (K - (j₁ + 1)) ^ p →
      ∀ {N₁ : ℕ} [NeZero N₁], N₁ = L * (L ^ m * chamberFlowSide L m T₁ K (j₁ + 1)) →
      ∀ {e₁ : ℝ}, e₁ = Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) →
      ∀ (μk₁ : ℝ) (sc₁ K'₁ : ℕ) [NeZero K'₁] [LinearOrder ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ (j₁ + 1) * N₁) sc₁ (Fin 2 ⊕ Fin 2))] {Cb₁ : Type w}
        [Fintype Cb₁] [DecidableEq Cb₁] (cube₁ : ChamberSite (L ^ (j₁ + 1) * N₁) → Cb₁)
            (εv₁ ms₁ : ℂ)
        (Pol₁ : Finset (Finset Cb₁))
        (𝔓₁ : Finset Cb₁ → (LatticeLink (Fin 3 → ZMod (L ^ (j₁ + 1) * N₁)) (Fin 3) → ℂ) → ℂ)
        (𝓔₁ : Finset Cb₁ → (LatticeLink (Fin 3 → ZMod (L ^ (j₁ + 1) * N₁)) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (j₁ + 1) * N₁)) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg (L ^ (j₁ + 1) * N₁) sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y₁ : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ) → ℂ)
        (Λ₁ : (Fin 3 → ℝ) → ℂ) (cR₁ : (Fin 3 → ℝ) → ℝ) (cκ₁ cfl₁ κ₁ : ℝ)
        (h₁ : ActivityLeg (L ^ (j₁ + 1) * N₁) sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
            (d₁ : Finset Cb₁ → ℝ)
        (wt₁ : ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₁ g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ P₁,
        dirMean A = 0 →
        Y₁ θ A = Λ₁ θ * chamberTerminalDensity (1 / 2) μk₁ L (j₁ + 1) N₁ sc₁ rfl cube₁ e₁ α
          (fun _ ↦ Real.pi / e₁) εv₁ ms₁ Pol₁ 𝔓₁ 𝓔₁ h𝓔₁
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) ↦ θ l.dir / (e₁ * N₁)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ₁ θ * (Complex.exp (-(εv₁ * (N₁ : ℂ) ^ 3) + ∑ X ∈ Pol₁, 𝔓₁ X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) * N₁)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₁ + 1)) μk₁
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) * N₁)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₁ + 1)) μk₁
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR₁ θ : ℝ) : ℂ)) →
      activityNorm h₁ κ₁ d₁ (connectionDomain (ι := Fin 3) (L ^ (j₁ + 1)) N₁ (L ^ m)
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α (connectionThreshold e₁ ε 1) (connectionThreshold e₁ ε 2)
          (connectionThreshold e₁ ε 3) (e₁ ^ (-1 + 2 * ε)) (e₁ ^ (-1 + 3 * ε))) 𝓔₁ ≤
        ENNReal.ofReal (e₁ ^ (1 / 4 - 7 * ε)) →
      ‖ms₁‖ ≤ e₁ ^ (3 / 4 - 8 * ε) →
      2 * e₁ * terminalCalibConst CP γP CF γF * (N₁ : ℝ) ^ 2 * P₁ ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * (N₁ : ℝ) ^ 2 * P₁ ≤ e₁ ^ (-ε) →
      0 < μk₁ → μk₁ ≤ 1 →
      sc₁ * K'₁ = L ^ (j₁ + 1) * N₁ → L ^ (j₁ + 1) ∣ sc₁ → Odd (sc₁ / L ^ (j₁ + 1)) →
      3 * sc₁ + L ^ (j₁ + 1) ≤ L ^ (j₁ + 1) * N₁ → 4 * L ^ (j₁ + 1) < sc₁ →
      M₀ * ((L ^ (j₁ + 1) : ℕ) : ℝ) ≤ sc₁ →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₁ → 0 ≤ cfl₁ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N₁ : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j₁ + 1))⁻¹ + μk₁⁻¹) ≤ e₁ ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₁ + 5 * cfl₁ + 6) * (N₁ : ℝ) ^ 3 ≤ e₁ ^ (-ε) →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e₁ ^ (-(1 / 4) + ε) ≤ h₁ g) → (∀ Z ∈ Pol₁, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol₁ with y ∈ Z, Real.exp (-κ₁ * d₁ Z) ≤ cκ₁) →
      (Fintype.card Cb₁ : ℝ) ≤ (N₁ : ℝ) ^ 3 →
      (∀ g, wt₁ g = (terminalCalibConst CP γP CF γF)⁻¹ * e₁ ^ (-(1 / 4) + ε)) →
      ∀ T₂ : ℕ,
      depthSizeIndex L m r T₂ vK 0 ≤ 0 → stopDepth L m r T₂ vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T₂ K vK)) ≤ ē →
      ∀ j₂ : ℕ, j₂ + 1 = stopLevel L m r T₂ K vK →
      ∀ P₂ : ℝ, 0 ≤ P₂ → P₂ ≤ depthLogCharge L vK (K - (j₂ + 1)) ^ p →
      ∀ {N₂ : ℕ} [NeZero N₂], N₂ = L * (L ^ m * chamberFlowSide L m T₂ K (j₂ + 1)) →
      ∀ {e₂ : ℝ}, e₂ = Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) →
      ∀ (μk₂ : ℝ) (sc₂ K'₂ : ℕ) [NeZero K'₂] [LinearOrder ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ (j₂ + 1) * N₂) sc₂ (Fin 2 ⊕ Fin 2))] {Cb₂ : Type w}
        [Fintype Cb₂] [DecidableEq Cb₂] (cube₂ : ChamberSite (L ^ (j₂ + 1) * N₂) → Cb₂)
            (εv₂ ms₂ : ℂ)
        (Pol₂ : Finset (Finset Cb₂))
        (𝔓₂ : Finset Cb₂ → (LatticeLink (Fin 3 → ZMod (L ^ (j₂ + 1) * N₂)) (Fin 3) → ℂ) → ℂ)
        (𝓔₂ : Finset Cb₂ → (LatticeLink (Fin 3 → ZMod (L ^ (j₂ + 1) * N₂)) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (j₂ + 1) * N₂)) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg (L ^ (j₂ + 1) * N₂) sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔₂ : ∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y₂ : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ) → ℂ)
        (Λ₂ : (Fin 3 → ℝ) → ℂ) (cR₂ : (Fin 3 → ℝ) → ℝ) (cκ₂ cfl₂ κ₂ : ℝ)
        (h₂ : ActivityLeg (L ^ (j₂ + 1) * N₂) sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
            (d₂ : Finset Cb₂ → ℝ)
        (wt₂ : ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₂ g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ P₂,
        dirMean A = 0 →
        Y₂ θ A = Λ₂ θ * chamberTerminalDensity (1 / 2) μk₂ L (j₂ + 1) N₂ sc₂ rfl cube₂ e₂ α
          (fun _ ↦ Real.pi / e₂) εv₂ ms₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) ↦ θ l.dir / (e₂ * N₂)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ₂ θ * (Complex.exp (-(εv₂ * (N₂ : ℂ) ^ 3) + ∑ X ∈ Pol₂, 𝔓₂ X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₂ + 1) * N₂)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j₂ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₂ + 1)) μk₂
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₂ + 1) * N₂)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j₂ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₂ + 1)) μk₂
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR₂ θ : ℝ) : ℂ)) →
      activityNorm h₂ κ₂ d₂ (connectionDomain (ι := Fin 3) (L ^ (j₂ + 1)) N₂ (L ^ m)
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α (connectionThreshold e₂ ε 1) (connectionThreshold e₂ ε 2)
          (connectionThreshold e₂ ε 3) (e₂ ^ (-1 + 2 * ε)) (e₂ ^ (-1 + 3 * ε))) 𝓔₂ ≤
        ENNReal.ofReal (e₂ ^ (1 / 4 - 7 * ε)) →
      ‖ms₂‖ ≤ e₂ ^ (3 / 4 - 8 * ε) →
      2 * e₂ * terminalCalibConst CP γP CF γF * (N₂ : ℝ) ^ 2 * P₂ ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * (N₂ : ℝ) ^ 2 * P₂ ≤ e₂ ^ (-ε) →
      0 < μk₂ → μk₂ ≤ 1 →
      sc₂ * K'₂ = L ^ (j₂ + 1) * N₂ → L ^ (j₂ + 1) ∣ sc₂ → Odd (sc₂ / L ^ (j₂ + 1)) →
      3 * sc₂ + L ^ (j₂ + 1) ≤ L ^ (j₂ + 1) * N₂ → 4 * L ^ (j₂ + 1) < sc₂ →
      M₀ * ((L ^ (j₂ + 1) : ℕ) : ℝ) ≤ sc₂ →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₂ → 0 ≤ cfl₂ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N₂ : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j₂ + 1))⁻¹ + μk₂⁻¹) ≤ e₂ ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₂ + 5 * cfl₂ + 6) * (N₂ : ℝ) ^ 3 ≤ e₂ ^ (-ε) →
      e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e₂ ^ (-(1 / 4) + ε) ≤ h₂ g) → (∀ Z ∈ Pol₂, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol₂ with y ∈ Z, Real.exp (-κ₂ * d₂ Z) ≤ cκ₂) →
      (Fintype.card Cb₂ : ℝ) ≤ (N₂ : ℝ) ^ 3 →
      (∀ g, wt₂ g = (terminalCalibConst CP γP CF γF)⁻¹ * e₂ ^ (-(1 / 4) + ε)) →
      ((∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ P₁,
        dirMean A = 0 → ∃ r : ℂ, Y₁ θ A = ((cR₁ θ : ℝ) : ℂ) * (1 + r) ∧
          ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε)) ∧
      ∀ (c q : ℝ) (Yc : (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ) → ℂ), 0 < c →
        (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ),
          Y₁ θ A = Yc (c • (A + fun l ↦ θ l.dir / (q * c * N₁)))) →
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (c * P₁), dirMean A = 0 →
          ∃ r : ℂ, Yc (A + fun l ↦ θ l.dir / (q * N₁)) = ((cR₁ θ : ℝ) : ℂ) * (1 + r) ∧
            ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε)) ∧
      ((∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ P₂,
        dirMean A = 0 → ∃ r : ℂ, Y₂ θ A = ((cR₂ θ : ℝ) : ℂ) * (1 + r) ∧
          ‖r‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε)) ∧
      ∀ (c q : ℝ) (Yc : (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ) → ℂ), 0 < c →
        (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ),
          Y₂ θ A = Yc (c • (A + fun l ↦ θ l.dir / (q * c * N₂)))) →
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (c * P₂), dirMean A = 0 →
          ∃ r : ℂ, Yc (A + fun l ↦ θ l.dir / (q * N₂)) = ((cR₂ θ : ℝ) : ℂ) * (1 + r) ∧
            ‖r‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε)) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H'⟩ :=
    exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, ?_⟩
  intro L _ hL hL13 κb _ bE m p ε hε0 hε
  obtain ⟨ē, hē, H⟩ := H' L hL hL13 bE m p hε0 hε
  refine ⟨ē, hē, ?_⟩
  intro CP γP hCP hγP hP CF γF hCF hγF r K vK hvK hscale h31 T₁ hTd₁ hK₁ hē₁ j₁ hj₁ P₁ hP0₁ hPle₁
    N₁ _ hN₁ e₁ he₁ μk₁ sc₁ K'₁ _ _ _ Cb₁ _ _ cube₁ εv₁ ms₁ Pol₁ 𝔓₁ 𝓔₁ h𝓔₁ Y₁ Λ₁ cR₁ cκ₁ cfl₁ κ₁ h₁
    d₁ wt₁ _ hM1₁ hvac₁ hE₁ hm₁ hεδ₁ hs4₁ hμ₁ hμ1₁ hNK₁ hdvd₁ hodd₁ hN3₁ h4₁ hM₁ h226₁ hcκ0₁ hcfl₁
    hsa₁ hsb₁ hsc₁ hh₁ hne₁ hcκ₁ hCb₁ hwt₁ T₂ hTd₂ hK₂ hē₂ j₂ hj₂ P₂ hP0₂ hPle₂ N₂ _ hN₂ e₂ he₂ μk₂
    sc₂ K'₂ _ _ _ Cb₂ _ _ cube₂ εv₂ ms₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂ Y₂ Λ₂ cR₂ cκ₂ cfl₂ κ₂ h₂ d₂ wt₂ _ hM1₂ hvac₂
    hE₂ hm₂ hεδ₂ hs4₂ hμ₂ hμ1₂ hNK₂ hdvd₂ hodd₂ hN3₂ h4₂ hM₂ h226₂ hcκ0₂ hcfl₂ hsa₂ hsb₂ hsc₂ hh₂
    hne₂ hcκ₂ hCb₂ hwt₂
  exact ⟨H hCP hγP hP hCF hγF r T₁ K vK hvK hscale h31 hTd₁ hK₁ hē₁ j₁ hj₁ P₁ hP0₁ hPle₁ hN₁ he₁
    μk₁ sc₁ K'₁ cube₁ εv₁ ms₁ Pol₁ 𝔓₁ 𝓔₁ h𝓔₁ Y₁ Λ₁ cR₁ cκ₁ cfl₁ κ₁ h₁ d₁ wt₁ hM1₁ hvac₁ hE₁ hm₁
    hεδ₁ hs4₁ hμ₁ hμ1₁ hNK₁ hdvd₁ hodd₁ hN3₁ h4₁ hM₁ h226₁ hcκ0₁ hcfl₁ hsa₁ hsb₁ hsc₁ hh₁ hne₁ hcκ₁
    hCb₁ hwt₁, H hCP hγP hP hCF hγF r T₂ K vK hvK hscale h31 hTd₂ hK₂ hē₂ j₂ hj₂ P₂ hP0₂ hPle₂ hN₂
    he₂ μk₂ sc₂ K'₂ cube₂ εv₂ ms₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂ Y₂ Λ₂ cR₂ cκ₂ cfl₂ κ₂ h₂ d₂ wt₂ hM1₂ hvac₂ hE₂ hm₂
    hεδ₂ hs4₂ hμ₂ hμ1₂ hNK₂ hdvd₂ hodd₂ hN3₂ h4₂ hM₂ h226₂ hcκ0₂ hcfl₂ hsa₂ hsb₂ hsc₂ hh₂ hne₂ hcκ₂
    hCb₂ hwt₂⟩

/-- **thm:term-common-partition with prop:term-remainder IN THE PRINT'S UNITS at two stops of one
flow, with `𝒮`, `M₀`, `c_δ` bound after `α` and before `L`** (QED3.tex 31a47c5 l.15103–15149
through l.14961–14971). RESTRICTION: `ρ = 1/2` (l.949–950; the RG sections have `0 < ρ < 1`,
l.10244). REDUCTION, NOT the source statement. PREMISES, named first and all standing: those of
`exists_matterDefect_matterPartition_le_of_flowStops_printedUnits` (at each stop M1, VAC, M2 in
print units and the READING `ε_B = 2 e_i C₀ ℓ_i² P_i ≤ c_δ`; the kernel clause `hP`; the reading
`hY_i` of the tower density at the carrier field; `hcR_i`; the premises of
`exists_matterDefect_matterPartition_le_of_remainder_perStop` other than `hrem`). WEAKER than the
print: the items of that statement other than the order of `𝒮`, `M₀`, `c_δ`, among them the two
cube index types in one universe. ORDER OF THE BINDERS: `α`; the comparison's `κ`, `C`, `κ'`,
`C'`, `C^F`, `γ^F`; `∃ 𝒮 ≥ 1, ∃ M₀, ∃ c_δ > 0`, which depend on `α` only (those of
`exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits`); `L` with `L` odd and
`13 ≤ L`, the block basis `b_E`, the cube exponent `m`, `p`, `ε` with `0 ≤ ε ≤ 1/200`; `∃ ē > 0`,
which depends on `(L, b_E, m, p, ε)` through the cube side `L^m` in the photon constant `C_B`
(`s_d = (2L+1)M`, l.5863, l.5962–5964); then as that statement: the photon constants, the tower
basis and data, `r`, `K`, `v_K`, `q`, stop 1, stop 2, the comparison's remaining data. No constant
comes later than in the print's order, "before the charge, mesh, volume and twist: local inverses
before `M`, weakened kernels after `M`, then charge ceilings valid at every smaller charge"
(l.20847–20849). The premise `M₀ L^{k_i} ≤ sc_i` at each stop involves no constant chosen after
`m`. Conclusion: that of the statement above. -/
theorem exists_constants_matterDefect_matterPartition_le_of_flowStops_printedUnits {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∃ κ' > 0, ∃ C' ≥ 0, ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧
      1 ≤ responseScaleConst CF γF ∧
      ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 13 ≤ L → ∀ {κb : Type*} [Fintype κb],
        OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L) → ∀ (m : ℕ) (p : ℝ) {ε : ℝ},
      0 ≤ ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {ιb : Type v} [Fintype ιb] (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L))
        {mf mc εvf v₁ v₂ V₁ V₂ : ℝ} {p₀ : ℕ} {R₁ R₂ : (Fin 3 → ℝ) → ℝ},
      ∀ (r K : ℕ) (vK : ℝ), 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      ∀ {q : ℝ}, q = Real.exp (-depthLogCharge L vK K) →
      ∀ T₁ : ℕ,
      depthSizeIndex L m r T₁ vK 0 ≤ 0 → stopDepth L m r T₁ vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T₁ K vK)) ≤ ē →
      ∀ j₁ : ℕ, j₁ + 1 = stopLevel L m r T₁ K vK →
      ∀ P₁ : ℝ, 0 ≤ P₁ → P₁ ≤ depthLogCharge L vK (K - (j₁ + 1)) ^ p →
      ∀ {N₁ : ℕ} [NeZero N₁], N₁ = L * (L ^ m * chamberFlowSide L m T₁ K (j₁ + 1)) →
      ∀ {e₁ : ℝ}, e₁ = Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) →
      ∀ (μk₁ : ℝ) (sc₁ K'₁ : ℕ) [NeZero K'₁] [LinearOrder ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ (j₁ + 1) * N₁) sc₁ (Fin 2 ⊕ Fin 2))] {Cb₁ : Type w}
        [Fintype Cb₁] [DecidableEq Cb₁] (cube₁ : ChamberSite (L ^ (j₁ + 1) * N₁) → Cb₁)
            (εv₁ ms₁ : ℂ)
        (Pol₁ : Finset (Finset Cb₁))
        (𝔓₁ : Finset Cb₁ → (LatticeLink (Fin 3 → ZMod (L ^ (j₁ + 1) * N₁)) (Fin 3) → ℂ) → ℂ)
        (𝓔₁ : Finset Cb₁ → (LatticeLink (Fin 3 → ZMod (L ^ (j₁ + 1) * N₁)) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (j₁ + 1) * N₁)) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg (L ^ (j₁ + 1) * N₁) sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y₁ : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ) → ℂ)
        (Λ₁ : (Fin 3 → ℝ) → ℂ) (cR₁ : (Fin 3 → ℝ) → ℝ) (cκ₁ cfl₁ κ₁ : ℝ)
        (h₁ : ActivityLeg (L ^ (j₁ + 1) * N₁) sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
            (d₁ : Finset Cb₁ → ℝ)
        (wt₁ : ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₁ g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ P₁,
        dirMean A = 0 →
        Y₁ θ A = Λ₁ θ * chamberTerminalDensity (1 / 2) μk₁ L (j₁ + 1) N₁ sc₁ rfl cube₁ e₁ α
          (fun _ ↦ Real.pi / e₁) εv₁ ms₁ Pol₁ 𝔓₁ 𝓔₁ h𝓔₁
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) ↦ θ l.dir / (e₁ * N₁)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ₁ θ * (Complex.exp (-(εv₁ * (N₁ : ℂ) ^ 3) + ∑ X ∈ Pol₁, 𝔓₁ X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) * N₁)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₁ + 1)) μk₁
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) * N₁)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₁ + 1)) μk₁
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR₁ θ : ℝ) : ℂ)) →
      activityNorm h₁ κ₁ d₁ (connectionDomain (ι := Fin 3) (L ^ (j₁ + 1)) N₁ (L ^ m)
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α (connectionThreshold e₁ ε 1) (connectionThreshold e₁ ε 2)
          (connectionThreshold e₁ ε 3) (e₁ ^ (-1 + 2 * ε)) (e₁ ^ (-1 + 3 * ε))) 𝓔₁ ≤
        ENNReal.ofReal (e₁ ^ (1 / 4 - 7 * ε)) →
      ‖ms₁‖ ≤ e₁ ^ (3 / 4 - 8 * ε) →
      2 * e₁ * terminalCalibConst CP γP CF γF * (N₁ : ℝ) ^ 2 * P₁ ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * (N₁ : ℝ) ^ 2 * P₁ ≤ e₁ ^ (-ε) →
      0 < μk₁ → μk₁ ≤ 1 →
      sc₁ * K'₁ = L ^ (j₁ + 1) * N₁ → L ^ (j₁ + 1) ∣ sc₁ → Odd (sc₁ / L ^ (j₁ + 1)) →
      3 * sc₁ + L ^ (j₁ + 1) ≤ L ^ (j₁ + 1) * N₁ → 4 * L ^ (j₁ + 1) < sc₁ →
      M₀ * ((L ^ (j₁ + 1) : ℕ) : ℝ) ≤ sc₁ →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₁ → 0 ≤ cfl₁ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N₁ : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j₁ + 1))⁻¹ + μk₁⁻¹) ≤ e₁ ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₁ + 5 * cfl₁ + 6) * (N₁ : ℝ) ^ 3 ≤ e₁ ^ (-ε) →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e₁ ^ (-(1 / 4) + ε) ≤ h₁ g) → (∀ Z ∈ Pol₁, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol₁ with y ∈ Z, Real.exp (-κ₁ * d₁ Z) ≤ cκ₁) →
      (Fintype.card Cb₁ : ℝ) ≤ (N₁ : ℝ) ^ 3 →
      (∀ g, wt₁ g = (terminalCalibConst CP γP CF γF)⁻¹ * e₁ ^ (-(1 / 4) + ε)) →
      (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ),
        Y₁ θ A =
          towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b (j₁ + 1) N₁
              (fun j : Fin (j₁ + 1) ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
              (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
              (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ (j₁ + 1) : ℕ)) : ℝ) : ℂ))
              (towerCurlScale L (Fin 3) (j₁ + 1) • (A + fun l ↦
                θ l.dir / (q * towerCurlScale L (Fin 3) (j₁ + 1) * N₁)))) →
      (∀ θ : Fin 3 → ℝ, cR₁ θ =
          (det (chamberDirac (ZMod.torusCast (towerSize L N₁ (j₁ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ (j₁ + 1) : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ (j₁ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
          (Real.exp (-V₁) * R₁ θ)) →
      ∀ T₂ : ℕ,
      depthSizeIndex L m r T₂ vK 0 ≤ 0 → stopDepth L m r T₂ vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T₂ K vK)) ≤ ē →
      ∀ j₂ : ℕ, j₂ + 1 = stopLevel L m r T₂ K vK →
      ∀ P₂ : ℝ, 0 ≤ P₂ → P₂ ≤ depthLogCharge L vK (K - (j₂ + 1)) ^ p →
      ∀ {N₂ : ℕ} [NeZero N₂], N₂ = L * (L ^ m * chamberFlowSide L m T₂ K (j₂ + 1)) →
      ∀ {e₂ : ℝ}, e₂ = Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) →
      ∀ (μk₂ : ℝ) (sc₂ K'₂ : ℕ) [NeZero K'₂] [LinearOrder ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ (j₂ + 1) * N₂) sc₂ (Fin 2 ⊕ Fin 2))] {Cb₂ : Type w}
        [Fintype Cb₂] [DecidableEq Cb₂] (cube₂ : ChamberSite (L ^ (j₂ + 1) * N₂) → Cb₂)
            (εv₂ ms₂ : ℂ)
        (Pol₂ : Finset (Finset Cb₂))
        (𝔓₂ : Finset Cb₂ → (LatticeLink (Fin 3 → ZMod (L ^ (j₂ + 1) * N₂)) (Fin 3) → ℂ) → ℂ)
        (𝓔₂ : Finset Cb₂ → (LatticeLink (Fin 3 → ZMod (L ^ (j₂ + 1) * N₂)) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (j₂ + 1) * N₂)) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg (L ^ (j₂ + 1) * N₂) sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔₂ : ∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y₂ : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ) → ℂ)
        (Λ₂ : (Fin 3 → ℝ) → ℂ) (cR₂ : (Fin 3 → ℝ) → ℝ) (cκ₂ cfl₂ κ₂ : ℝ)
        (h₂ : ActivityLeg (L ^ (j₂ + 1) * N₂) sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
            (d₂ : Finset Cb₂ → ℝ)
        (wt₂ : ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₂ g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ P₂,
        dirMean A = 0 →
        Y₂ θ A = Λ₂ θ * chamberTerminalDensity (1 / 2) μk₂ L (j₂ + 1) N₂ sc₂ rfl cube₂ e₂ α
          (fun _ ↦ Real.pi / e₂) εv₂ ms₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) ↦ θ l.dir / (e₂ * N₂)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ₂ θ * (Complex.exp (-(εv₂ * (N₂ : ℂ) ^ 3) + ∑ X ∈ Pol₂, 𝔓₂ X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₂ + 1) * N₂)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j₂ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₂ + 1)) μk₂
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₂ + 1) * N₂)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j₂ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₂ + 1)) μk₂
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR₂ θ : ℝ) : ℂ)) →
      activityNorm h₂ κ₂ d₂ (connectionDomain (ι := Fin 3) (L ^ (j₂ + 1)) N₂ (L ^ m)
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α (connectionThreshold e₂ ε 1) (connectionThreshold e₂ ε 2)
          (connectionThreshold e₂ ε 3) (e₂ ^ (-1 + 2 * ε)) (e₂ ^ (-1 + 3 * ε))) 𝓔₂ ≤
        ENNReal.ofReal (e₂ ^ (1 / 4 - 7 * ε)) →
      ‖ms₂‖ ≤ e₂ ^ (3 / 4 - 8 * ε) →
      2 * e₂ * terminalCalibConst CP γP CF γF * (N₂ : ℝ) ^ 2 * P₂ ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * (N₂ : ℝ) ^ 2 * P₂ ≤ e₂ ^ (-ε) →
      0 < μk₂ → μk₂ ≤ 1 →
      sc₂ * K'₂ = L ^ (j₂ + 1) * N₂ → L ^ (j₂ + 1) ∣ sc₂ → Odd (sc₂ / L ^ (j₂ + 1)) →
      3 * sc₂ + L ^ (j₂ + 1) ≤ L ^ (j₂ + 1) * N₂ → 4 * L ^ (j₂ + 1) < sc₂ →
      M₀ * ((L ^ (j₂ + 1) : ℕ) : ℝ) ≤ sc₂ →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₂ → 0 ≤ cfl₂ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N₂ : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j₂ + 1))⁻¹ + μk₂⁻¹) ≤ e₂ ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₂ + 5 * cfl₂ + 6) * (N₂ : ℝ) ^ 3 ≤ e₂ ^ (-ε) →
      e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e₂ ^ (-(1 / 4) + ε) ≤ h₂ g) → (∀ Z ∈ Pol₂, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol₂ with y ∈ Z, Real.exp (-κ₂ * d₂ Z) ≤ cκ₂) →
      (Fintype.card Cb₂ : ℝ) ≤ (N₂ : ℝ) ^ 3 →
      (∀ g, wt₂ g = (terminalCalibConst CP γP CF γF)⁻¹ * e₂ ^ (-(1 / 4) + ε)) →
      (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ),
        Y₂ θ A =
          towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b (j₂ + 1) N₂
              (fun j : Fin (j₂ + 1) ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
              (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
              (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ (j₂ + 1) : ℕ)) : ℝ) : ℂ))
              (towerCurlScale L (Fin 3) (j₂ + 1) • (A + fun l ↦
                θ l.dir / (q * towerCurlScale L (Fin 3) (j₂ + 1) * N₂)))) →
      (∀ θ : Fin 3 → ℝ, cR₂ θ =
          (det (chamberDirac (ZMod.torusCast (towerSize L N₂ (j₂ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ (j₂ + 1) : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ (j₂ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
          (Real.exp (-V₂) * R₂ θ)) →
      ∀ {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
        [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
        [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
        (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
          (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ (j₁ + 1)) i)) (Fin 3) 1))
        (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
          (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ (j₂ + 1)) i)) (Fin 3) 1))
        {dl : List (Fin 3)} {Cs γs mbar μm : ℝ} {Tm d : ℕ},
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁
            (j₁ + 1)) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂
            (j₂ + 1)) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ (j₁ + 1)) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ (j₂ + 1)) →
      1 ≤ v₁ → 1 ≤ v₂ → 28 ≤ p₀ * v₁ ^ (p₀ - 1) → 28 ≤ p₀ * v₂ ^ (p₀ - 1) →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v₁ ^ p₀ / 2) + Real.exp (-P₁ ^ 2 / (2 *
          terminalCalibConst CP γP CF γF ^ 2))) ≤ e₁ →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v₂ ^ p₀ / 2) + Real.exp (-P₂ ^ 2 / (2 *
          terminalCalibConst CP γP CF γF ^ 2))) ≤ e₂ →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤ e₁ →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤ e₂ →
      0 < μm → μm ≤ mf * (L : ℝ) ^ (j₁ + 1) → mf * (L : ℝ) ^ (j₁ + 1) ≤ 1 →
      μm ≤ mf * (L : ℝ) ^ (j₂ + 1) → mf * (L : ℝ) ^ (j₂ + 1) ≤ 1 →
      R₁ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j₁ + 1))) (mf * (L : ℝ) ^ (j₁ + 1))
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j₁ + 1))) (mf * (L : ℝ) ^ (j₁ + 1))
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      R₂ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₂ + 1) * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ (j₂ + 1) : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j₂ + 1))) (mf * (L : ℝ) ^ (j₂ + 1))
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₂ + 1) * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ (j₂ + 1) : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j₂ + 1))) (mf * (L : ℝ) ^ (j₂ + 1))
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      Cs = twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C' κ' μm →
      γs = twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ' μm →
      |V₁| ≤ e₁ ^ (1 / 4 - 9 * ε) → |V₂| ≤ e₂ ^ (1 / 4 - 9 * ε) →
      towerSize L N₂ (j₂ + 1) = L * towerSize L N₁ (j₁ + 1) → 0 < mf → mf ≤ 1 → 0 < mbar →
      mf * ((towerSize L N₁ (j₁ + 1) : ℕ) : ℝ) = depthMass L mbar d * (L : ℝ) ^ (Tm + d) →
      |matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮F, H358⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_perStop
  refine (exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits hα0
    hα1).elim fun 𝒮 h𝒮H ↦ h𝒮H.2.elim fun M₀ hM ↦ hM.elim fun cδ hcδH ↦ ?_
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮F, 𝒮, h𝒮H.1, M₀, cδ,
    hcδH.1, ?_⟩
  intro L _ hL hL13 κb _ bE m p ε hε0 hε
  obtain ⟨ē, hē, H⟩ := hcδH.2 L hL hL13 bE m p hε0 hε
  refine ⟨ē, hē, ?_⟩
  intro CP γP hCP hγP hP ιb _ b mf mc εvf v₁ v₂ V₁ V₂ p₀ R₁ R₂ r K vK hvK hscale h31 q hq T₁ hTd₁
    hK₁ hē₁ j₁ hj₁ P₁ hP0₁ hPle₁ N₁ _ hN₁ e₁ he₁ μk₁ sc₁ K'₁ _ _ _ Cb₁ _ _ cube₁ εv₁ ms₁ Pol₁ 𝔓₁ 𝓔₁
    h𝓔₁ Y₁ Λ₁ cR₁ cκ₁ cfl₁ κ₁ h₁ d₁ wt₁ _ hM1₁ hvac₁ hE₁ hm₁ hεδ₁ hs4₁ hμ₁ hμ1₁ hNK₁ hdvd₁ hodd₁
    hN3₁ h4₁ hM₁ h226₁ hcκ0₁ hcfl₁ hsa₁ hsb₁ hsc₁ hh₁ hne₁ hcκ₁ hCb₁ hwt₁ hY₁ hcR₁ T₂ hTd₂ hK₂ hē₂
    j₂ hj₂ P₂ hP0₂ hPle₂ N₂ _ hN₂ e₂ he₂ μk₂ sc₂ K'₂ _ _ _ Cb₂ _ _ cube₂ εv₂ ms₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂ Y₂
    Λ₂ cR₂ cκ₂ cfl₂ κ₂ h₂ d₂ wt₂ _ hM1₂ hvac₂ hE₂ hm₂ hεδ₂ hs4₂ hμ₂ hμ1₂ hNK₂ hdvd₂ hodd₂ hN3₂ h4₂
    hM₂ h226₂ hcκ0₂ hcfl₂ hsa₂ hsb₂ hsc₂ hh₂ hne₂ hcκ₂ hCb₂ hwt₂ hY₂ hcR₂ F₁ F₂ _ _ _ _ _ _ _ _ _ _
    f₁ f₂ dl Cs γs mbar μm Tm d hf₁ hf₂ hdl hdl3 hdl₁ hdl₂ hv₁ hv₂ h28₁ h28₂ hgt₁ hgt₂ htt₁ htt₂
    hμm hμm₁ hμu₁ hμm₂ hμu₂ hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hmf hmf1 hmbar hmn
  have hCF0 : 0 ≤ CF := by linarith
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.exp_pos _
  have he₁0 : 0 < e₁ := by
    rw [he₁]
    exact Real.exp_pos _
  have he₂0 : 0 < e₂ := by
    rw [he₂]
    exact Real.exp_pos _
  have hC₀1 : 1 ≤ terminalCalibConst CP γP CF γF := one_le_terminalCalibConst CP γP hCF0 hγF
  obtain ⟨-, hc₁⟩ := H hCP hγP hP hCF0 hγF r T₁ K vK hvK hscale h31 hTd₁ hK₁ hē₁ j₁ hj₁ P₁ hP0₁
    hPle₁ hN₁ he₁ μk₁ sc₁ K'₁ cube₁ εv₁ ms₁ Pol₁ 𝔓₁ 𝓔₁ h𝓔₁ Y₁ Λ₁ cR₁ cκ₁ cfl₁ κ₁ h₁ d₁ wt₁ hM1₁
    hvac₁ hE₁ hm₁ hεδ₁ hs4₁ hμ₁ hμ1₁ hNK₁ hdvd₁ hodd₁ hN3₁ h4₁ hM₁ h226₁ hcκ0₁ hcfl₁ hsa₁ hsb₁ hsc₁
    hh₁ hne₁ hcκ₁ hCb₁ hwt₁
  have hrem₁ : ∀ θ : Fin 3 → ℝ,
      ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) (j₁ + 1) * P₁),
      dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b (j₁ + 1) N₁
          (fun j : Fin (j₁ + 1) ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
          (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ (j₁ + 1) : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₁)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₁ (j₁ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ (j₁ + 1) : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ (j₁ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₁) * R₁ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε) := by
    intro θ A hA hmean
    obtain ⟨r', hr', hb'⟩ := hc₁ (towerCurlScale L (Fin 3) (j₁ + 1)) q
      (fun B ↦ towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b (j₁ + 1) N₁
          (fun j : Fin (j₁ + 1) ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
          (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ (j₁ + 1) : ℕ)) : ℝ) : ℂ)) B)
      (towerCurlScale_pos _) hY₁ θ A hA hmean
    rw [hcR₁ θ] at hr'
    exact ⟨r', hr', hb'⟩
  obtain ⟨-, hc₂⟩ := H hCP hγP hP hCF0 hγF r T₂ K vK hvK hscale h31 hTd₂ hK₂ hē₂ j₂ hj₂ P₂ hP0₂
    hPle₂ hN₂ he₂ μk₂ sc₂ K'₂ cube₂ εv₂ ms₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂ Y₂ Λ₂ cR₂ cκ₂ cfl₂ κ₂ h₂ d₂ wt₂ hM1₂
    hvac₂ hE₂ hm₂ hεδ₂ hs4₂ hμ₂ hμ1₂ hNK₂ hdvd₂ hodd₂ hN3₂ h4₂ hM₂ h226₂ hcκ0₂ hcfl₂ hsa₂ hsb₂ hsc₂
    hh₂ hne₂ hcκ₂ hCb₂ hwt₂
  have hrem₂ : ∀ θ : Fin 3 → ℝ,
      ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) (j₂ + 1) * P₂),
      dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b (j₂ + 1) N₂
          (fun j : Fin (j₂ + 1) ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
          (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ (j₂ + 1) : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₂)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₂ (j₂ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ (j₂ + 1) : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ (j₂ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₂) * R₂ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε) := by
    intro θ A hA hmean
    obtain ⟨r', hr', hb'⟩ := hc₂ (towerCurlScale L (Fin 3) (j₂ + 1)) q
      (fun B ↦ towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b (j₂ + 1) N₂
          (fun j : Fin (j₂ + 1) ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
          (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ (j₂ + 1) : ℕ)) : ℝ) : ℂ)) B)
      (towerCurlScale_pos _) hY₂ θ A hA hmean
    rw [hcR₂ θ] at hr'
    exact ⟨r', hr', hb'⟩
  exact H358 b N₁ (j₁ + 1) N₂ (j₂ + 1) f₁ f₂ hL (by omega) hq0 hf₁ hf₂ hdl hdl3 hdl₁ hdl₂ hv₁ hv₂
    h28₁ h28₂ hC₀1 hP0₁ hP0₂ hε0 hε he₁0 he₂0 hsc₁ hsc₂ hgt₁ hgt₂ htt₁ htt₂ hrem₁ hrem₂ (by omega)
    (by omega) hμm hμm₁ hμu₁ hμm₂ hμu₂ hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hmf hmf1 hmbar hmn

end AbelianGauge
