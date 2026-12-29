/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldSeamMarks
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldIntegralBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ComplementJetCells

/-!
# The small-field representation, the entire complement and its fourth jet at the marks

QED3.tex 31a47c5, prop:interacting-complement (l.19067–19090, proof l.19092–19262) at the fine
field of the marks `a(t) = e⁻¹ ∑_c t_c â_c` (eq:interacting-marked-connections l.17154–17159):
the small-field measure `v_sf` with the representation
`ν̄^{a(t)}(𝔊) / ν̄(F_N) = ∫ e^{𝒢(t; θ, A)} v_sf(dθ dA)` (l.19078–19084), the normalized complement
`L(t) = ν̄^{a(t)}(F_N \ 𝔊) / ν̄(F_N)` entire (l.19085–19087) and its fourth jet of coefficient
norm at most `λ_L^{N_*}` (l.19087–19089), as one reduction to the logarithm of the terminal
ratio at the marks and its bounds; the bound `2` of the small-field part (l.19191–19204) is
discharged through the representation.

* `exists_smallFieldMeasure_complementJet_of_seamStop_marks`.

## References

* QED3.tex 31a47c5 l.17154–17159, prop:interacting-complement l.19067–19262.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- REDUCTION, premises first: `hG`, the logarithm `𝒢` of the terminal ratio at the marks
(prop:interacting-factor l.18094–18106) on the stop density of the marks at the gauge-fixed
field `A^g + c_θ`, `Y(A^g + c_θ; 𝒞(t)) = Y(A^g + c_θ; 𝒞(0)) e^{𝒢(t; θ, A)}`; the bounds of the
logarithm at every point of `[-π, π]³ × {χ_* = 1}`: `hℓ` and `hw` (the order-two and order-one
Schwarz steps of the singleton components, l.19191–19195), `hmix` (eq:interacting-mixed-logarithm
l.18974–18978, the components of at least two cells) and `𝒢(0; ·) = 0`. WEAKER THAN THE PRINT,
said next: the data, the frame and the probe data of
`exists_smallFieldMeasure_representation_of_seamStop_marks` (`Y = towerFineDensity` in printed
units), the placement on the mesh `v = η w'` (l.17133–17138); eq:interacting-jet-conditions
(l.19073–19078) for any `κ ≥ 0` (the print's `κ̄₁ = 6 e_*^{1/4-9ε}` is one); the scalar data of
`weightedCoeffNorm_complementJet_le_pow_of_towerGood_cells` (`F` any finite set of cells of
`{0, …, 2L - 1}³` with `N_*` its cardinality; any `𝐃 ≥ 48 B² (2 r_β + 4)³`; any `t_2 > 0` with
`N_* t_2² ≤ e²` and `4 N_* 𝐃 t_2² ≤ e²`; the radius `t_x / 4`); the logarithm is a function of
the marks of `F`, its bounds asked on the whole set off which `v_sf` vanishes, every twist
included; the positivity of the density (l.19120–19146) is not stated.
**The four clauses of prop:interacting-complement at the marks** (QED3.tex 31a47c5
l.19078–19089, proof l.19112–19262): a finite measure `v_sf`, null off `[-π, π]³ × {χ_* = 1}`,
of mass `μ̄(𝔊) ∈ [1 - ϖ₀, 1]`, with `ν̄^{a(t)}(𝔊) / ν̄(F_N) = ∫ e^{𝒢(t; θ, A)} v_sf(dθ dA)` on the
polydisc `‖t_c‖ < t_x`; `L(t) = ν̄^{a(t)}(F_N \ 𝔊) / ν̄(F_N)` analytic on all of `ℂ^F`; and the
truncation of the Taylor polynomial of `L` of order `4 N_*` to exponents at most four in every
mark has coefficient norm at radius `t_x / 4` at most `λ_L^{N_*}`, with the printed `ϖ_L`,
`M_L`, `λ_L`. -/
theorem exists_smallFieldMeasure_complementJet_of_seamStop_marks
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p₀ : ℕ, 2 ≤ p₀ → ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (zβ : ProbeSpace)
        (w' : ProbeLattice) (F : Finset (Fin 3 → ℕ)),
      towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - zβ‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * (L : ℝ) ^ (j + 1) ≤ h →
      (∀ y : ProbeSpace, ‖y - (zβ + latticePoint η w')‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ tx : ℝ, 0 < tx →
      tx * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) →
      ∀ P : ℝ, 1 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ C₀ : ℝ, 1 ≤ C₀ →
      ∀ (𝒢 : (F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) → ℂ)
        (ℓ₀ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) → F → ℂ → ℂ)
        (B₀ ϖp κ s t₂ D rad lamL : ℝ),
      (∀ t : (Fin 3 → ℕ) → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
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
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar (p₀ : ℝ)
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar (p₀ : ℝ))) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η (latticePoint η w') β u)
                  (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) =
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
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
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar (p₀ : ℝ)
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar (p₀ : ℝ))) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, (0 : (Fin 3 → ℕ) → ℂ) u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η (latticePoint η w') β u)
                  (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) *
        Complex.exp (𝒢 (fun u ↦ t u) (θ, A))) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P,
        ∀ u, ∀ y : ℂ, ‖y‖ ≤ t₂ → ‖ℓ₀ x u y‖ ≤ B₀ * ‖y‖ ^ 2 / tx ^ 2) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P,
        ∀ u, ∀ y : ℂ, ‖y‖ ≤ t₂ → ‖𝒢 (Pi.single u y) x - ℓ₀ x u y‖ ≤ 3 / 8 * ‖y‖ / tx) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P,
        ∀ T' : Finset F, 2 ≤ T'.card → ∀ t : F → ℂ, (∀ b, ‖t b‖ ≤ t₂) →
          ‖Function.variableSetComponent (fun t ↦ 𝒢 t x) T' t‖ ≤ ϖp) →
      (∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P,
        𝒢 0 x = 0) →
      B₀ ≤ 1 / 4 → 0 < s → s < 1 → 0 ≤ κ → 2 * ϖp ≤ κ ^ Fintype.card F →
      (Fintype.card F : ℝ) * κ ^ (1 - s) ≤ 1 / 2 → 0 < t₂ →
      8 * (Fintype.card F : ℝ) * t₂ ≤ tx → 1 ≤ Fintype.card F →
      (Fintype.card F : ℝ) * t₂ ^ 2 ≤ e ^ 2 → 4 * (Fintype.card F : ℝ) * D * t₂ ^ 2 ≤ e ^ 2 →
      48 * B ^ 2 * (2 * rβ + 4) ^ 3 ≤ D →
      18 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 *
          Real.exp (-depthLogCharge L vK (K - (j + 1)) ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(P - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4 →
      rad = tx / 4 →
      lamL = ((√(18 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 *
          Real.exp (-depthLogCharge L vK (K - (j + 1)) ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(P - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (D / 2)) ^ (1 / 3 : ℝ) *
        (2 + Real.exp (D / 2)) ^ (2 / 3 : ℝ)) ^ (1 / Fintype.card F : ℝ) * 5 *
          (2 * Fintype.card F * rad / t₂) ^ 4 →
      ∃ vsf : Measure ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ)),
        IsFiniteMeasure vsf ∧
        vsf ((Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
          terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P)ᶜ = 0 ∧
        vsf.real Set.univ =
          (zeroFluxLaw (m := fun _ : Fin 3 ↦
              towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) pauli
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K +
              (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1)
            (2 * Real.pi / Real.exp (-depthLogCharge L vK K))).real
          ((fun x ↦ plaquetteRelabel 2
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
              (WithLp.toLp 2 (fieldStrength (fun ν ↦ CubicalCochain.cubicProjHom
                (fun _ : Fin 3 ↦
                towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (Pi.single ν 1)) (2 * Real.pi / Real.exp (-depthLogCharge L vK K)) 1
                x))) ⁻¹'
            towerGood (Fin 3) L bE (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
              (fun i ↦ (depthLogCharge L vK (K - (j + 1)) +
                ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
              (towerCurlScale L (Fin 3) (j + 1) * P)) ∧
        1 - (18 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 *
            Real.exp (-depthLogCharge L vK (K - (j + 1)) ^ p₀ / 2) +
          6 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 *
            Real.exp (-(P - 1) ^ 2 / (2 * C₀ ^ 2))) ≤ vsf.real Set.univ ∧
        vsf.real Set.univ ≤ 1 ∧
        (∀ t : (Fin 3 → ℕ) → ℂ, (∀ i, ‖t i‖ < tx) →
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ Y in towerGood (Fin 3) L bE (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
              (fun i ↦ (depthLogCharge L vK (K - (j + 1)) +
                ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
              (towerCurlScale L (Fin 3) (j + 1) * P),
        fineWeight (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
          ((fun l ↦ ((towerTransversePotential (Fin 3) L (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1))) Y l +
            θ l.dir / (Real.exp (-depthLogCharge L vK K) *
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) : ℕ)) : ℝ) :
                ℂ)) +
            (fun l : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η (latticePoint η w') β u)
                  (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))).map
          (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))).subtypeL)) /
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ Y,
        fineWeight (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
          ((fun l ↦ ((towerTransversePotential (Fin 3) L (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1))) Y l +
            θ l.dir / (Real.exp (-depthLogCharge L vK K) *
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) : ℕ)) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))).map
          (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))).subtypeL)) =
          ∫ x, Complex.exp (𝒢 (fun u ↦ t u) x) ∂vsf) ∧
        AnalyticOnNhd ℂ (fun t : F → ℂ ↦
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ Y in (towerGood (Fin 3) L bE (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
              (fun i ↦ (depthLogCharge L vK (K - (j + 1)) +
                ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
              (towerCurlScale L (Fin 3) (j + 1) * P))ᶜ,
        fineWeight (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
          ((fun l ↦ ((towerTransversePotential (Fin 3) L (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1))) Y l +
            θ l.dir / (Real.exp (-depthLogCharge L vK K) *
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) : ℕ)) : ℝ) :
                ℂ)) +
            (fun l : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η (latticePoint η w') β u)
                  (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))).map
          (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))).subtypeL)) /
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ Y,
        fineWeight (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
          ((fun l ↦ ((towerTransversePotential (Fin 3) L (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1))) Y l +
            θ l.dir / (Real.exp (-depthLogCharge L vK K) *
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) : ℕ)) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))).map
          (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
              (j + 1))).subtypeL))) Set.univ ∧
        MvPolynomial.weightedCoeffNorm rad
          (∑ ξ ∈ Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : F ↦ 4),
            MvPolynomial.monomial ξ ((∑ n ∈ Finset.range (4 * Fintype.card F + 1),
              ∑ vv : Fin n → F, MvPolynomial.C (((n.factorial : ℂ))⁻¹ *
                iteratedFDeriv ℂ n (fun z : F → ℂ ↦
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ Y in (towerGood (Fin 3) L bE (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
              (fun i ↦ (depthLogCharge L vK (K - (j + 1)) +
                ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
              (towerCurlScale L (Fin 3) (j + 1) * P))ᶜ,
        fineWeight (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
          ((fun l ↦ ((towerTransversePotential (Fin 3) L (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1))) Y l +
            θ l.dir / (Real.exp (-depthLogCharge L vK K) *
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) : ℕ)) : ℝ) :
                ℂ)) +
            (fun l : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u, z u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η (latticePoint η w') β u)
                  (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))).map
          (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))).subtypeL)) /
          (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
            ((2 * Real.pi) ^ 3)⁻¹ • ∫ Y,
        fineWeight (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
          ((fun l ↦ ((towerTransversePotential (Fin 3) L (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1))) Y l +
            θ l.dir / (Real.exp (-depthLogCharge L vK K) *
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) : ℕ)) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))).map
          (exactCurvatureSpace (Fin 3)
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
              (j + 1))).subtypeL))) 0
                  (fun l ↦ Pi.single (vv l) 1)) * ∏ l, MvPolynomial.X (vv l)).coeff ξ)) ≤
          lamL ^ Fintype.card F := by
  intro κd hκd1 hκd2 ε hε hεbar hα p₀ hp₀
  have hL1 : 1 < L := by
    have := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
    omega
  have hρa : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  refine (exists_smallFieldMeasure_representation_of_seamStop_marks hρ hρ1 L hL hα0 hα1 bE hbE
    hLfl κd hκd1 hκd2 ε hε hεbar hα p₀ hp₀).mono fun m Hm ↦ ?_
  intro p
  refine (Hm p).imp fun ē hē ↦
    ⟨hē.1, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hmbar hstop j hj ↦ ?_⟩
  have hN2 : 2 ≤ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) := by
    rw [towerSize_eq]
    have h1 : 0 < L ^ m * chamberFlowSide L m T K (j + 1) := NeZero.pos _
    calc 2 ≤ L := by omega
      _ ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) := Nat.le_mul_of_pos_right L h1
      _ ≤ L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) :=
        Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hV := (partitionFreeBound_hypotheses_witness (L := L) (j + 1)
    (L * (L ^ m * chamberFlowSide L m T K (j + 1))) hN2).1
  have hl : ([0, 1] : List (Fin 3)).Nodup := by decide
  have hk : 2 + 1 < 2 + ([0, 1] : List (Fin 3)).length := by decide
  have hside : ∀ μ ∈ ([0, 1] : List (Fin 3)),
      2 ≤ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) := fun _ _ ↦ hN2
  have hv15 : 15 ≤ depthLogCharge L vK (K - (j + 1)) := by
    have h0 : (0 : ℝ) ≤ ((K - (j + 1) : ℕ) : ℝ) / 2 * Real.log L :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (Real.log_natCast_nonneg L)
    rw [depthLogCharge]
    linarith
  have hv3 : (3 : ℝ) ≤ depthLogCharge L vK (K - (j + 1)) := le_trans (by norm_num) hv15
  have h28 : 28 ≤ (p₀ : ℝ) * depthLogCharge L vK (K - (j + 1)) ^ (p₀ - 1) := by
    have hpow : depthLogCharge L vK (K - (j + 1)) ≤
        depthLogCharge L vK (K - (j + 1)) ^ (p₀ - 1) :=
      calc depthLogCharge L vK (K - (j + 1)) = depthLogCharge L vK (K - (j + 1)) ^ 1 :=
            (pow_one _).symm
        _ ≤ depthLogCharge L vK (K - (j + 1)) ^ (p₀ - 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
    have hp : (2 : ℝ) ≤ p₀ := by exact_mod_cast hp₀
    have := mul_le_mul_of_nonneg_right hp
      (by linarith : (0 : ℝ) ≤ depthLogCharge L vK (K - (j + 1)) ^ (p₀ - 1))
    linarith
  have hM₀ : 0 < ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K -
      ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    have := depthMass_pos hL1 hmbar K
    linarith
  intro pc η e B rβ h β zβ w' F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh tx htx
    htxC P hP1 hPp C₀ hC₀ 𝒢 ℓ₀ B₀ ϖp κ s t₂ D rad lamL hG hℓ hw hmix hG0 hB₀ hs0 hs1 hκ hsep
    hNκ ht₂ h8 hN htN htD hD hϖ₀ hrad hlamL
  have HV := hē.2 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hmbar hstop j hj pc η e B rβ h β
    zβ (latticePoint η w') F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh tx htx htxC P hP1
    hPp C₀ hC₀ (fun t x ↦ 𝒢 (fun u ↦ t u) x) hG
  have hfin := HV.choose_spec.1
  have hnull := HV.choose_spec.2.1
  have hhi := HV.choose_spec.2.2.2.2.1
  have hrep := HV.choose_spec.2.2.2.2.2
  have h81 : (1 : ℝ) < 8 * (Fintype.card F : ℝ) := by
    have hc1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast hN
    linarith only [hc1]
  have htt : t₂ < tx := (lt_mul_of_one_lt_left ht₂ h81).trans_le h8
  have hS : MeasurableSet (towerGood (Fin 3) L bE (j + 1)
      (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (fun i ↦ (depthLogCharge L vK (K - (j + 1)) + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
      (towerCurlScale L (Fin 3) (j + 1) * P))ᶜ :=
    (isClosed_towerGood bE (j + 1) _ _ _).measurableSet.compl
  refine ⟨HV.choose, hfin, hnull, HV.choose_spec.2.2.1, HV.choose_spec.2.2.2.1, hhi, hrep, ?_, ?_⟩
  · exact analyticOnNhd_twistAverage_setIntegral_fineWeight_div_marks hL (j + 1)
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (Real.exp_pos (-depthLogCharge L vK K))
      isHermitian_pauli (fun i ↦ (standardWeights_pos i).le) hρ.le
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
      (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
      (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2 hM₀ hV.choose.subtypeₗᵢ
      hV.choose_spec hS
      (fun (u : F) l ↦ e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η (latticePoint η w') β u) (LatticeLink.equivCubicalCell l))
  · refine weightedCoeffNorm_complementJet_le_pow_of_towerGood_cells hL (by omega) (j + 1)
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) bE (Real.exp_pos (-depthLogCharge L vK K))
      isHermitian_pauli pauli_mul_add_pauli_mul standardWeights_pos hρ.le hρa
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
      (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
      (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2 hM₀ hV.choose.subtypeₗᵢ
      hV.choose_spec hl hk hside hv3 h28 hC₀ hP1 hpc hη hη1 he hrβ hβ hβz hB₂ w'
      hadm F hF hD htN htD (fun t ht ↦ ?_) hϖ₀ hN hrad ht₂ h8 hlamL
    exact (congrArg (‖·‖) (hrep t fun i ↦ (ht i).trans htt)).trans_le
      (norm_integral_cexp_le_two_of_components HV.choose hhi hnull hℓ hw hmix hG0 hB₀ htx ht₂.le
        le_rfl hN hs0 hs1 hκ hsep hNκ h8 (fun u ↦ t u) fun u ↦ (ht u).le)

end AbelianGauge
