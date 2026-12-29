/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderTowerDensity

/-!
# The terminal remainder on the two tori

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) with its head "For a controlled real pair on
`R ∈ {R^*, LR^*}`" (l.14962) as one statement at two stops, the constants chosen once (one `C₀`,
l.14823).
RESTRICTION, said first: the Wilson parameter `ρ = 1/2` (l.949–950; the RG sections have
`0 < ρ < 1`, l.10244). REDUCTION on M1, VAC (the vacuum identity with `Λ`) and M2 and on the
READING `ε_B ≤ c_δ`, as `exists_forall_density_eq_mul_one_add_of_stop`.

* `AbelianGauge.exists_towerFineDensity_eq_mul_one_add_of_twoStops`.

## References

* QED3.tex 31a47c5: l.949–950, l.10244, l.14823, l.14961–14998.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal ComplexOrder

universe w

namespace AbelianGauge

/-- **prop:term-remainder on the two tori** (QED3.tex 31a47c5 l.14961–14971, the head l.14962:
`R ∈ {R^*, LR^*}`). RESTRICTION, said first: `ρ = 1/2` (l.949–950; the RG sections have
`0 < ρ < 1`, l.10244). REDUCTION, NOT the source statement, on M1, VAC, M2 and the READING
`ε_B ≤ c_δ` at EACH stop (as `exists_continuousOn_towerFineDensity_eq_mul_one_add_of_stop`). The
constants `𝒮`, `M₀`, `c_δ` are chosen ONCE, before both stops (one `C₀` for both, l.14823); `L`,
the level-zero charge `q = e^{-v̂_K}`, `ε`, the basis, `p₀` and the fine data are shared; the stop
depths, sides and terminal data are per stop (the two cube index types in one universe).
`Y_i` is the tower density and `c_i` the normaliser at stop `i`, by their defining
hypotheses. The relation of the head's pair,
`L^{k₂} N₂ = L · L^{k₁} N₁`, is NOT a hypothesis: the statement holds at any two stops
(GENERALISATION). Conclusion: at both stops one remainder, continuous in `(θ, A)` on the set, with
the identity and the bound `½ e_i^{1/4-9ε}`. NOT STATED: the controlled pair as an object (its
content enters through M1, VAC and M2). -/
theorem exists_towerFineDensity_eq_mul_one_add_of_twoStops {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (L : ℕ) [NeZero L] {K : ℕ} {vK q : ℝ}, q = Real.exp (-depthLogCharge L vK K) →
      ∀ {ιb : Type*} [Fintype ιb] (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L))
        (p₀ : ℕ) {εvf mf mc ε : ℝ},
      ∀ (μk₁ : ℝ) {s₁ k₁ : ℕ}, s₁ ≤ K → k₁ = K - s₁ → ∀ (N₁ : ℕ) [NeZero N₁] {T₁ : ℕ}
        [NeZero T₁] (sc₁ K'₁ : ℕ) [NeZero K'₁] [LinearOrder ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2))] {Cb₁ : Type w}
        [Fintype Cb₁] [DecidableEq Cb₁]
        (hT₁ : T₁ = L ^ k₁ * N₁) (cube₁ : ChamberSite T₁ → Cb₁) {e₁ : ℝ},
      e₁ = Real.exp (-depthLogCharge L vK s₁) →
      ∀ (εv₁ m₁ : ℂ) (Pol₁ : Finset (Finset Cb₁))
        (𝔓₁ : Finset Cb₁ → (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) → ℂ)
        (𝓔₁ : Finset Cb₁ → (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Λ₁ : (Fin 3 → ℝ) → ℂ) (cκ₁ cfl₁ p₁ κ₁ : ℝ)
        (h₁ : ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d₁ : Finset Cb₁ → ℝ)
        (dom₁ : Set ((LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ)))
        (wt₁ : ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₁ g)]
        {v₁ V₁ : ℝ} {R₁ : (Fin 3 → ℝ) → ℝ}
        {Y₁ : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ) → ℂ}
        {cR₁ : (Fin 3 → ℝ) → ℝ},
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p₁),
        dirMean A = 0 →
        Y₁ θ A = Λ₁ θ * chamberTerminalDensity (1 / 2) μk₁ L k₁ N₁ sc₁ hT₁ cube₁ q α
          (fun _ ↦ Real.pi / q) εv₁ m₁ Pol₁ 𝔓₁ 𝓔₁ h𝓔₁
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) ↦ θ l.dir / (q * N₁)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ₁ θ * (Complex.exp (-(εv₁ * (N₁ : ℂ) ^ 3) + ∑ X ∈ Pol₁, 𝔓₁ X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₁) μk₁
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₁) μk₁
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR₁ θ : ℝ) : ℂ)) →
      activityNorm h₁ κ₁ d₁ dom₁ 𝓔₁ ≤ ENNReal.ofReal (e₁ ^ (1 / 4 - 7 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p₁),
        dirMean A = 0 →
        (chamberPhotonField L k₁ N₁ hT₁ (A - gradient (Pi.single · 1) (basePointPotential A 0) +
          fun l : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) ↦ θ l.dir / (q * N₁)), 0) ∈ dom₁) →
      ‖m₁‖ ≤ e₁ ^ (3 / 4 - 8 * ε) →
      2 * |q| * terminalCalibConst CP γP CF γF * (N₁ : ℝ) ^ 2 * (towerCurlScale L (Fin 3) k₁ * p₁) ≤
        cδ →
      0 ≤ p₁ → 4 * terminalCalibConst CP γP CF γF * (N₁ : ℝ) ^ 2 * p₁ ≤ e₁ ^ (-ε) →
      1 < L → Odd L → 1 ≤ k₁ → 0 < μk₁ → μk₁ ≤ 1 →
      sc₁ * K'₁ = L ^ k₁ * N₁ → L ^ k₁ ∣ sc₁ → Odd (sc₁ / L ^ k₁) → 3 * sc₁ + L ^ k₁ ≤ L ^ k₁ * N₁ →
      4 * L ^ k₁ < sc₁ → M₀ * ((L ^ k₁ : ℕ) : ℝ) ≤ sc₁ →
      e₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 / 6 → 226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₁ → 0 ≤ cfl₁ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N₁ : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) k₁)⁻¹ + μk₁⁻¹) ≤ e₁ ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₁ + 5 * cfl₁ + 6) * (N₁ : ℝ) ^ 3 ≤ e₁ ^ (-ε) →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e₁ ^ (-(1 / 4) + ε) ≤ h₁ g) → (∀ Z ∈ Pol₁, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol₁ with y ∈ Z, Real.exp (-κ₁ * d₁ Z) ≤ cκ₁) →
      (Fintype.card Cb₁ : ℝ) ≤ (N₁ : ℝ) ^ 3 →
      (∀ g, wt₁ g = (terminalCalibConst CP γP CF γF)⁻¹ * e₁ ^ (-(1 / 4) + ε)) →
      0 < mf → mf * (L : ℝ) ^ k₁ ≤ 1 →
      R₁ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (mf * (L : ℝ) ^ k₁)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (mf * (L : ℝ) ^ k₁)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ),
        Y₁ θ A =
          towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b k₁ N₁
              (fun j : Fin k₁ ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
              (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
              (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ k₁ : ℕ)) : ℝ) : ℂ))
              (A + fun l ↦ θ l.dir / (q * N₁))) →
      (∀ θ : Fin 3 → ℝ, cR₁ θ =
          (det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
          (Real.exp (-V₁) * R₁ θ)) →
      ∀ (μk₂ : ℝ) {s₂ k₂ : ℕ}, s₂ ≤ K → k₂ = K - s₂ → ∀ (N₂ : ℕ) [NeZero N₂] {T₂ : ℕ}
        [NeZero T₂] (sc₂ K'₂ : ℕ) [NeZero K'₂] [LinearOrder ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2))] {Cb₂ : Type w}
        [Fintype Cb₂] [DecidableEq Cb₂]
        (hT₂ : T₂ = L ^ k₂ * N₂) (cube₂ : ChamberSite T₂ → Cb₂) {e₂ : ℝ},
      e₂ = Real.exp (-depthLogCharge L vK s₂) →
      ∀ (εv₂ m₂ : ℂ) (Pol₂ : Finset (Finset Cb₂))
        (𝔓₂ : Finset Cb₂ → (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) → ℂ)
        (𝓔₂ : Finset Cb₂ → (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔₂ : ∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Λ₂ : (Fin 3 → ℝ) → ℂ) (cκ₂ cfl₂ p₂ κ₂ : ℝ)
        (h₂ : ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d₂ : Finset Cb₂ → ℝ)
        (dom₂ : Set ((LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ)))
        (wt₂ : ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₂ g)]
        {v₂ V₂ : ℝ} {R₂ : (Fin 3 → ℝ) → ℝ}
        {Y₂ : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ) → ℂ}
        {cR₂ : (Fin 3 → ℝ) → ℝ},
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p₂),
        dirMean A = 0 →
        Y₂ θ A = Λ₂ θ * chamberTerminalDensity (1 / 2) μk₂ L k₂ N₂ sc₂ hT₂ cube₂ q α
          (fun _ ↦ Real.pi / q) εv₂ m₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) ↦ θ l.dir / (q * N₂)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ₂ θ * (Complex.exp (-(εv₂ * (N₂ : ℂ) ^ 3) + ∑ X ∈ Pol₂, 𝔓₂ X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₂) μk₂
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₂) μk₂
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR₂ θ : ℝ) : ℂ)) →
      activityNorm h₂ κ₂ d₂ dom₂ 𝓔₂ ≤ ENNReal.ofReal (e₂ ^ (1 / 4 - 7 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p₂),
        dirMean A = 0 →
        (chamberPhotonField L k₂ N₂ hT₂ (A - gradient (Pi.single · 1) (basePointPotential A 0) +
          fun l : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) ↦ θ l.dir / (q * N₂)), 0) ∈ dom₂) →
      ‖m₂‖ ≤ e₂ ^ (3 / 4 - 8 * ε) →
      2 * |q| * terminalCalibConst CP γP CF γF * (N₂ : ℝ) ^ 2 * (towerCurlScale L (Fin 3) k₂ * p₂) ≤
        cδ →
      0 ≤ p₂ → 4 * terminalCalibConst CP γP CF γF * (N₂ : ℝ) ^ 2 * p₂ ≤ e₂ ^ (-ε) →
      1 < L → Odd L → 1 ≤ k₂ → 0 < μk₂ → μk₂ ≤ 1 →
      sc₂ * K'₂ = L ^ k₂ * N₂ → L ^ k₂ ∣ sc₂ → Odd (sc₂ / L ^ k₂) → 3 * sc₂ + L ^ k₂ ≤ L ^ k₂ * N₂ →
      4 * L ^ k₂ < sc₂ → M₀ * ((L ^ k₂ : ℕ) : ℝ) ≤ sc₂ →
      e₂ ≤ 1 → 0 ≤ ε → ε ≤ 1 / 6 → 226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₂ → 0 ≤ cfl₂ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N₂ : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) k₂)⁻¹ + μk₂⁻¹) ≤ e₂ ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₂ + 5 * cfl₂ + 6) * (N₂ : ℝ) ^ 3 ≤ e₂ ^ (-ε) →
      e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e₂ ^ (-(1 / 4) + ε) ≤ h₂ g) → (∀ Z ∈ Pol₂, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol₂ with y ∈ Z, Real.exp (-κ₂ * d₂ Z) ≤ cκ₂) →
      (Fintype.card Cb₂ : ℝ) ≤ (N₂ : ℝ) ^ 3 →
      (∀ g, wt₂ g = (terminalCalibConst CP γP CF γF)⁻¹ * e₂ ^ (-(1 / 4) + ε)) →
      0 < mf → mf * (L : ℝ) ^ k₂ ≤ 1 →
      R₂ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (mf * (L : ℝ) ^ k₂)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (mf * (L : ℝ) ^ k₂)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ),
        Y₂ θ A =
          towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b k₂ N₂
              (fun j : Fin k₂ ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
              (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
              (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ k₂ : ℕ)) : ℝ) : ℂ))
              (A + fun l ↦ θ l.dir / (q * N₂))) →
      (∀ θ : Fin 3 → ℝ, cR₂ θ =
          (det (chamberDirac (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ k₂ : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
          (Real.exp (-V₂) * R₂ θ)) →
      (∃ r : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ) → ℂ,
        ContinuousOn r {x | x.2 ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p₁) ∧
          dirMean x.2 = 0} ∧
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p₁),
          dirMean A = 0 → Y₁ θ A = ((cR₁ θ : ℝ) : ℂ) * (1 + r (θ, A)) ∧
            ‖r (θ, A)‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε)) ∧
      (∃ r : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ) → ℂ,
        ContinuousOn r {x | x.2 ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p₂) ∧
          dirMean x.2 = 0} ∧
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p₂),
          dirMean A = 0 → Y₂ θ A = ((cR₂ θ : ℝ) : ℂ) * (1 + r (θ, A)) ∧
            ‖r (θ, A)‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε)) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_continuousOn_towerFineDensity_eq_mul_one_add_of_stop hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, ?_⟩
  intro CP γP hCP hγP hP CF γF hCF hγF L _ K vK q hq ιb _ b p₀ εvf mf mc ε μk₁ s₁ k₁ hs₁ hk₁ N₁ _ T₁
    _ sc₁ K'₁ _ _ _ Cb₁ _ _ hT₁ cube₁ e₁ he₁ εv₁ m₁ Pol₁ 𝔓₁ 𝓔₁ h𝓔₁ Λ₁ cκ₁ cfl₁ p₁ κ₁ h₁ d₁ dom₁ wt₁
    _ v₁ V₁ R₁ Y₁ cR₁ hM1₁ hvac₁ hE₁ hζ₁ hm₁ hεδ₁ hp₁ hs4₁ hL1₁ hLo₁ hk1₁ hμ₁ hμ1₁ hNK₁ hdvd₁ hodd₁
    hN3₁ h4₁ hM₁ he1₁ hε0₁ hε₁ h226₁ hcκ0₁ hcfl₁ hsc1₁ hsc2₁ hsc3₁ hh₁ hne₁ hcκ₁ hCb₁ hwt₁ hmf₁
    hmf1₁ hR₁ hY₁ hcR₁ μk₂ s₂ k₂ hs₂ hk₂ N₂ _ T₂ _ sc₂ K'₂ _ _ _ Cb₂ _ _ hT₂ cube₂ e₂ he₂ εv₂ m₂
    Pol₂ 𝔓₂ 𝓔₂ h𝓔₂ Λ₂ cκ₂ cfl₂ p₂ κ₂ h₂ d₂ dom₂ wt₂ _ v₂ V₂ R₂ Y₂ cR₂ hM1₂ hvac₂ hE₂ hζ₂ hm₂ hεδ₂
    hp₂ hs4₂ hL1₂ hLo₂ hk1₂ hμ₂ hμ1₂ hNK₂ hdvd₂ hodd₂ hN3₂ h4₂ hM₂ he1₂ hε0₂ hε₂ h226₂ hcκ0₂ hcfl₂
    hsc1₂ hsc2₂ hsc3₂ hh₂ hne₂ hcκ₂ hCb₂ hwt₂ hmf₂ hmf1₂ hR₂ hY₂ hcR₂
  exact ⟨ H (K := K) (vK := vK) (q := q) (ιb := ιb) (εvf := εvf) (mf := mf) (mc := mc) (ε := ε)
    (s := s₁) (k := k₁) (T := T₁) (Cb := Cb₁) (e := e₁) (v := v₁) (V := V₁) (R := R₁) (Y := Y₁)
    (cR := cR₁) hCP hγP hP hCF hγF L hq b p₀ μk₁ hs₁ hk₁ N₁ sc₁ K'₁ hT₁ cube₁ he₁ εv₁ m₁ Pol₁ 𝔓₁ 𝓔₁
    h𝓔₁ Λ₁ cκ₁ cfl₁ p₁ κ₁ h₁ d₁ dom₁ wt₁ hM1₁ hvac₁ hE₁ hζ₁ hm₁ hεδ₁ hp₁ hs4₁ hL1₁ hLo₁ hk1₁ hμ₁
    hμ1₁ hNK₁ hdvd₁ hodd₁ hN3₁ h4₁ hM₁ he1₁ hε0₁ hε₁ h226₁ hcκ0₁ hcfl₁ hsc1₁ hsc2₁ hsc3₁ hh₁ hne₁
    hcκ₁ hCb₁ hwt₁ hmf₁ hmf1₁ hR₁ hY₁ hcR₁,
    H (K := K) (vK := vK) (q := q) (ιb := ιb) (εvf := εvf) (mf := mf) (mc := mc) (ε := ε) (s := s₂)
    (k := k₂) (T := T₂) (Cb := Cb₂) (e := e₂) (v := v₂) (V := V₂) (R := R₂) (Y := Y₂) (cR := cR₂)
    hCP hγP hP hCF hγF L hq b p₀ μk₂ hs₂ hk₂ N₂ sc₂ K'₂ hT₂ cube₂ he₂ εv₂ m₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂ Λ₂ cκ₂
    cfl₂ p₂ κ₂ h₂ d₂ dom₂ wt₂ hM1₂ hvac₂ hE₂ hζ₂ hm₂ hεδ₂ hp₂ hs4₂ hL1₂ hLo₂ hk1₂ hμ₂ hμ1₂ hNK₂
    hdvd₂ hodd₂ hN3₂ h4₂ hM₂ he1₂ hε0₂ hε₂ h226₂ hcκ0₂ hcfl₂ hsc1₂ hsc2₂ hsc3₂ hh₂ hne₂ hcκ₂ hCb₂
    hwt₂ hmf₂ hmf1₂ hR₂ hY₂ hcR₂⟩

end AbelianGauge
