/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderTowerDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartitionPerStop

/-!
# The common partition comparison reduced to the terminal premises

QED3.tex 31a47c5 thm:term-common-partition (l.15103–15149) through prop:term-remainder
(l.14961–14971) at both stops. RESTRICTION, said first: the Wilson parameter `ρ = 1/2`
(l.949–950; the RG sections have `0 < ρ < 1`, l.10244). A REDUCTION: the premise `hrem` of
`exists_matterDefect_matterPartition_le_of_remainder_perStop` at both stops is discharged by
`exists_continuousOn_towerFineDensity_eq_mul_one_add_of_stop` at the charges and the calibrated
`C₀` of the print, and replaced by its premises M1, VAC, M2 and the READING `ε_B ≤ c_δ` at each
stop; the other premises of the per-stop comparison stay.

* `AbelianGauge.exists_matterDefect_matterPartition_le_of_terminalPremises_perStop`.

## References

* QED3.tex 31a47c5: l.949–950, l.10244, l.14140–14152, l.14734, l.14823–14840, l.14901–14902,
  l.14961–14998, l.15103–15149.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian ChamberDirac Finset
open AbelianGauge.Extraction
open scoped NNReal ComplexOrder

universe u v w

namespace AbelianGauge

/-- **thm:term-common-partition with prop:term-remainder at both stops reduced to the terminal
premises** (QED3.tex 31a47c5 l.15103–15149 through l.14961–14971). RESTRICTION, said first:
`ρ = 1/2` (l.949–950; the RG sections have `0 < ρ < 1`, l.10244). REDUCTION, NOT the source
statement. PREMISES, named first, at EACH stop `i` (lanes C9 and C9-B): (M1, l.14140–14152)
`Y_i(θ, A) = Λ_i(θ) y_k^x(A^g + c_θ; 0)` on the terminal set; (VAC, l.14734, l.14988–14990)
`Λ_i(θ) e^{-ε^v N_i³ + ∑ 𝔓_i(0)} det D^tw(θ + π𝟙) / det D^tw(π𝟙) = c_i(θ)`; (M2, l.14901–14902)
the activity and mass bounds with the domain clause; the READING `ε_B ≤ c_δ` (l.17388–17390,
l.17416–17418). `Y_i` is the tower density and `c_i(θ) = det D_0(A_χ)/det D_0(1) · e^{-V_i}
R_i(θ)`, by their defining hypotheses. Then the premises of
`exists_matterDefect_matterPartition_le_of_remainder_perStop` other than `hrem`: three of the six
stop conditions at each stop (eq:term-stop-conditions l.14831–14840), the terminal vacuum
`abs V_i ≤ e_i^α` (l.15119–15124), the zero-flux and threshold data. DISCHARGED: `hrem` at both
stops, at the level-zero charge `q = e^{-v̂_K}`, the stop charges `e_i = e^{-v̂_{s_i}}`,
`k_i = K - s_i` and `C₀ = terminalCalibConst C_P γ_P C^F γ^F` with the comparison's own `C^F`,
`γ^F` (one `C₀`, l.14823); `0 < q`, `0 < e_i`, `1 ≤ C₀`. WEAKER, besides: the hypotheses of
`exists_forall_density_eq_mul_one_add_of_stop` at each stop (the first three stop conditions at
the operator's `b_k`, `μ_k`, the compiled route uses the third, l.14837; `226 𝒮² ≤ C₀²`; the
kernel clause of the photon constants; `e_i ≤ 1`; the carrier's window; the antiperiodic
character); the two cube index types in one universe. BINDER ORDER: `α`; the comparison's
constants `κ`, `C`, `κ'`, `C'`, `C^F`, `γ^F`; `∃ 𝒮 ≥ 1`, `∃ M₀`, `∃ c_δ > 0`; the photon
constants; then `L` and every datum. -/
theorem exists_matterDefect_matterPartition_le_of_terminalPremises_perStop {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∃ κ' > 0, ∃ C' ≥ 0, ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧
      1 ≤ responseScaleConst CF γF ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {L : ℕ} [NeZero L] {ιb : Type v} [Fintype ιb]
      (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L)) (N₁ k₁ N₂ k₂ : ℕ) [NeZero N₁]
      [NeZero N₂] {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
      [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
      [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
      (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i)) (Fin 3) 1))
      (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i)) (Fin 3) 1))
      {dl : List (Fin 3)} {q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂ ε e₁ e₂ V₁ V₂ mbar μm : ℝ} {p₀ T d : ℕ}
      {R₁ R₂ : (Fin 3 → ℝ) → ℝ},
      ∀ {K : ℕ} {vK : ℝ}, q = Real.exp (-depthLogCharge L vK K) →
      C₀ = terminalCalibConst CP γP CF γF →
      ∀ (μk₁ : ℝ) {s₁ : ℕ}, s₁ ≤ K → k₁ = K - s₁ → ∀ {T₁ : ℕ}
        [NeZero T₁] (sc₁ K'₁ : ℕ) [NeZero K'₁] [LinearOrder ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2))] {Cb₁ : Type w}
        [Fintype Cb₁] [DecidableEq Cb₁]
        (hT₁ : T₁ = L ^ k₁ * N₁) (cube₁ : ChamberSite T₁ → Cb₁),
      e₁ = Real.exp (-depthLogCharge L vK s₁) →
      ∀ (εv₁ m₁ : ℂ) (Pol₁ : Finset (Finset Cb₁))
        (𝔓₁ : Finset Cb₁ → (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) → ℂ)
        (𝓔₁ : Finset Cb₁ → (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Λ₁ : (Fin 3 → ℝ) → ℂ) (cκ₁ cfl₁ κ₁ : ℝ)
        (h₁ : ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d₁ : Finset Cb₁ → ℝ)
        (dom₁ : Set ((LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ)))
        (wt₁ : ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₁ g)]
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
      4 * terminalCalibConst CP γP CF γF * (N₁ : ℝ) ^ 2 * p₁ ≤ e₁ ^ (-ε) →
      0 < μk₁ → μk₁ ≤ 1 →
      sc₁ * K'₁ = L ^ k₁ * N₁ → L ^ k₁ ∣ sc₁ → Odd (sc₁ / L ^ k₁) → 3 * sc₁ + L ^ k₁ ≤ L ^ k₁ * N₁ →
      4 * L ^ k₁ < sc₁ → M₀ * ((L ^ k₁ : ℕ) : ℝ) ≤ sc₁ →
      e₁ ≤ 1 → 226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₁ → 0 ≤ cfl₁ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N₁ : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) k₁)⁻¹ + μk₁⁻¹) ≤ e₁ ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₁ + 5 * cfl₁ + 6) * (N₁ : ℝ) ^ 3 ≤ e₁ ^ (-ε) →
      (∀ g, e₁ ^ (-(1 / 4) + ε) ≤ h₁ g) → (∀ Z ∈ Pol₁, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol₁ with y ∈ Z, Real.exp (-κ₁ * d₁ Z) ≤ cκ₁) →
      (Fintype.card Cb₁ : ℝ) ≤ (N₁ : ℝ) ^ 3 →
      (∀ g, wt₁ g = (terminalCalibConst CP γP CF γF)⁻¹ * e₁ ^ (-(1 / 4) + ε)) →
      (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ),
        Y₁ θ A =
          towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b k₁ N₁
              (fun j : Fin k₁ ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
              (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
              (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ k₁ : ℕ)) : ℝ) : ℂ))
              (A + fun l ↦ θ l.dir / (q * N₁))) →
      (∀ θ : Fin 3 → ℝ, cR₁ θ =
          (det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
          (Real.exp (-V₁) * R₁ θ)) →
      ∀ (μk₂ : ℝ) {s₂ : ℕ}, s₂ ≤ K → k₂ = K - s₂ → ∀ {T₂ : ℕ}
        [NeZero T₂] (sc₂ K'₂ : ℕ) [NeZero K'₂] [LinearOrder ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2))] {Cb₂ : Type w}
        [Fintype Cb₂] [DecidableEq Cb₂]
        (hT₂ : T₂ = L ^ k₂ * N₂) (cube₂ : ChamberSite T₂ → Cb₂),
      e₂ = Real.exp (-depthLogCharge L vK s₂) →
      ∀ (εv₂ m₂ : ℂ) (Pol₂ : Finset (Finset Cb₂))
        (𝔓₂ : Finset Cb₂ → (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) → ℂ)
        (𝓔₂ : Finset Cb₂ → (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔₂ : ∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Λ₂ : (Fin 3 → ℝ) → ℂ) (cκ₂ cfl₂ κ₂ : ℝ)
        (h₂ : ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d₂ : Finset Cb₂ → ℝ)
        (dom₂ : Set ((LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ)))
        (wt₂ : ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₂ g)]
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
      4 * terminalCalibConst CP γP CF γF * (N₂ : ℝ) ^ 2 * p₂ ≤ e₂ ^ (-ε) →
      0 < μk₂ → μk₂ ≤ 1 →
      sc₂ * K'₂ = L ^ k₂ * N₂ → L ^ k₂ ∣ sc₂ → Odd (sc₂ / L ^ k₂) → 3 * sc₂ + L ^ k₂ ≤ L ^ k₂ * N₂ →
      4 * L ^ k₂ < sc₂ → M₀ * ((L ^ k₂ : ℕ) : ℝ) ≤ sc₂ →
      e₂ ≤ 1 → 226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₂ → 0 ≤ cfl₂ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N₂ : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) k₂)⁻¹ + μk₂⁻¹) ≤ e₂ ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₂ + 5 * cfl₂ + 6) * (N₂ : ℝ) ^ 3 ≤ e₂ ^ (-ε) →
      (∀ g, e₂ ^ (-(1 / 4) + ε) ≤ h₂ g) → (∀ Z ∈ Pol₂, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol₂ with y ∈ Z, Real.exp (-κ₂ * d₂ Z) ≤ cκ₂) →
      (Fintype.card Cb₂ : ℝ) ≤ (N₂ : ℝ) ^ 3 →
      (∀ g, wt₂ g = (terminalCalibConst CP γP CF γF)⁻¹ * e₂ ^ (-(1 / 4) + ε)) →
      (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ),
        Y₂ θ A =
          towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b k₂ N₂
              (fun j : Fin k₂ ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
              (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
              (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ k₂ : ℕ)) : ℝ) : ℂ))
              (A + fun l ↦ θ l.dir / (q * N₂))) →
      (∀ θ : Fin 3 → ℝ, cR₂ θ =
          (det (chamberDirac (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ k₂ : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
          (Real.exp (-V₂) * R₂ θ)) →
      Odd L → 2 ≤ L →
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ k₁) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ k₂) →
      1 ≤ v₁ → 1 ≤ v₂ → 28 ≤ p₀ * v₁ ^ (p₀ - 1) → 28 ≤ p₀ * v₂ ^ (p₀ - 1) →
      0 ≤ p₁ → 0 ≤ p₂ →
      0 ≤ ε → ε ≤ 1 / 200 →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 → e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v₁ ^ p₀ / 2) + Real.exp (-p₁ ^ 2 / (2 * C₀ ^ 2))) ≤ e₁ →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v₂ ^ p₀ / 2) + Real.exp (-p₂ ^ 2 / (2 * C₀ ^ 2))) ≤ e₂ →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤ e₁ →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤ e₂ →
      1 ≤ k₁ → 1 ≤ k₂ → 0 < μm → μm ≤ m * (L : ℝ) ^ k₁ → m * (L : ℝ) ^ k₁ ≤ 1 →
      μm ≤ m * (L : ℝ) ^ k₂ → m * (L : ℝ) ^ k₂ ≤ 1 →
      R₁ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      R₂ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      Cs = twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C' κ' μm →
      γs = twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ' μm →
      |V₁| ≤ e₁ ^ (1 / 4 - 9 * ε) → |V₂| ≤ e₂ ^ (1 / 4 - 9 * ε) →
      towerSize L N₂ k₂ = L * towerSize L N₁ k₁ → 0 < m → m ≤ 1 → 0 < mbar →
      m * ((towerSize L N₁ k₁ : ℕ) : ℝ) = depthMass L mbar d * (L : ℝ) ^ (T + d) →
      |matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮F, H358⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_perStop
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_continuousOn_towerFineDensity_eq_mul_one_add_of_stop hα0 hα1
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮F, 𝒮, h𝒮, M₀, cδ, hcδ, ?_⟩
  intro CP γP hCP hγP hP L _ ιb _ b N₁ k₁ N₂ k₂ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl q m mc εv v₁
    v₂ C₀ Cs γs p₁ p₂ ε e₁ e₂ V₁ V₂ mbar μm p₀ T d R₁ R₂ K vK hq hC₀ μk₁ s₁ hsa hka T₁ _ sc₁ K'₁ _ _
    _ Cb₁ _ _ hT₁ cube₁ hea εv₁ m₁ Pol₁ 𝔓₁ 𝓔₁ h𝓔₁ Λ₁ cκ₁ cfl₁ κ₁ h₁ d₁ dom₁ wt₁ _ Y₁ cR₁ hM1a hvaca
    hEa hζa hma hεδa hs4a hμa hμ1a hNKa hdvda hodda hN3a h4a hMa he1a h226a hcκ0a hcfla hsc1a hsc2a
    hha hnea hcκa hCba hwta hYa hcRa μk₂ s₂ hsb hkb T₂ _ sc₂ K'₂ _ _ _ Cb₂ _ _ hT₂ cube₂ heb εv₂ m₂
    Pol₂ 𝔓₂ 𝓔₂ h𝓔₂ Λ₂ cκ₂ cfl₂ κ₂ h₂ d₂ dom₂ wt₂ _ Y₂ cR₂ hM1b hvacb hEb hζb hmb hεδb hs4b hμb hμ1b
    hNKb hdvdb hoddb hN3b h4b hMb he1b h226b hcκ0b hcflb hsc1b hsc2b hhb hneb hcκb hCbb hwtb hYb
    hcRb hL hL2 hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂ hp₁ hp₂ hε hε200 hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁
    hs₆₂ hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂ hμ₂ hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn
  subst hC₀
  have hL1 : 1 < L := by omega
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.exp_pos _
  have he₁0 : 0 < e₁ := by
    rw [hea]
    exact Real.exp_pos _
  have he₂0 : 0 < e₂ := by
    rw [heb]
    exact Real.exp_pos _
  have hε6 : ε ≤ 1 / 6 := by linarith
  have hCF0 : 0 ≤ CF := by linarith
  have hC₀1 : 1 ≤ terminalCalibConst CP γP CF γF := one_le_terminalCalibConst CP γP hCF0 hγF
  obtain ⟨r₁, -, hr₁⟩ := H (K := K) (vK := vK) (q := q) (ιb := ιb) (εvf := εv) (mf := m) (mc := mc)
    (ε := ε) (s := s₁) (k := k₁) (T := T₁) (Cb := Cb₁) (e := e₁) (v := v₁) (V := V₁) (R := R₁)
    (Y := Y₁) (cR := cR₁) hCP hγP hP hCF0 hγF L hq b p₀ μk₁ hsa hka N₁ sc₁ K'₁ hT₁ cube₁ hea εv₁ m₁
    Pol₁ 𝔓₁ 𝓔₁ h𝓔₁ Λ₁ cκ₁ cfl₁ p₁ κ₁ h₁ d₁ dom₁ wt₁ hM1a hvaca hEa hζa hma hεδa hp₁ hs4a hL1 hL hk₁
    hμa hμ1a hNKa hdvda hodda hN3a h4a hMa he1a hε hε6 h226a hcκ0a hcfla hsc1a hsc2a hs₃₁ hha hnea
    hcκa hCba hwta hm hμ₁ hR₁ hYa hcRa
  obtain ⟨r₂, -, hr₂⟩ := H (K := K) (vK := vK) (q := q) (ιb := ιb) (εvf := εv) (mf := m) (mc := mc)
    (ε := ε) (s := s₂) (k := k₂) (T := T₂) (Cb := Cb₂) (e := e₂) (v := v₂) (V := V₂) (R := R₂)
    (Y := Y₂) (cR := cR₂) hCP hγP hP hCF0 hγF L hq b p₀ μk₂ hsb hkb N₂ sc₂ K'₂ hT₂ cube₂ heb εv₂ m₂
    Pol₂ 𝔓₂ 𝓔₂ h𝓔₂ Λ₂ cκ₂ cfl₂ p₂ κ₂ h₂ d₂ dom₂ wt₂ hM1b hvacb hEb hζb hmb hεδb hp₂ hs4b hL1 hL hk₂
    hμb hμ1b hNKb hdvdb hoddb hN3b h4b hMb he1b hε hε6 h226b hcκ0b hcflb hsc1b hsc2b hs₃₂ hhb hneb
    hcκb hCbb hwtb hm hμ₂ hR₂ hYb hcRb
  exact H358 b N₁ k₁ N₂ k₂ f₁ f₂ hL hL2 hq0 hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂ hC₀1 hp₁ hp₂
    hε hε200 he₁0 he₂0 hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂
    (fun θ A hA hmean ↦ ⟨r₁ (θ, A), by
      have h := (hr₁ θ A hA hmean).1
      rw [hYa θ A, hcRa θ] at h
      exact h, (hr₁ θ A hA hmean).2⟩)
    (fun θ A hA hmean ↦ ⟨r₂ (θ, A), by
      have h := (hr₂ θ A hA hmean).1
      rw [hYb θ A, hcRb θ] at h
      exact h, (hr₂ θ A hA hmean).2⟩)
    hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂ hμ₂ hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn

end AbelianGauge
