/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMarkedField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldMeasureAnyMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPartitionFree
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCalibration

/-!
# The small-field representation at the marks

QED3.tex 31a47c5, prop:interacting-complement (l.19078–19084, proof l.19114–19152), at the fine
field of the marks `a(t) = e⁻¹ ∑_c t_c â_c` (eq:interacting-marked-connections l.17154–17159):
the stop premise of `exists_smallFieldMeasure_representation_of_seamStop'` is discharged by the
factor `c₀ ≠ 0` between the stop density of the marks and their iterated box density
(thm:term-density at `𝒞_* = a(t)^{[k_*]}`, l.14051–14055; eq:term-iterated-density
l.14140–14148), at the gauge-fixed field `A^g + c_θ` and at the field `A + c_θ` of
eq:interacting-terminal-ratio (l.18095–18098). The premise left is the logarithm of the terminal
ratio at the marks.

* `exists_smallFieldMeasure_representation_of_seamStop_marks`.
* `exists_smallFieldMeasure_representation_of_seamStop_add_twist_marks`.

## References

* QED3.tex 31a47c5 l.14051–14055, l.14140–14148, l.17154–17159, l.17920–17928,
  l.18095–18098, prop:interacting-complement l.19067–19155.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- REDUCTION, premise first: `hG`, the logarithm of the terminal ratio at the marks
(prop:interacting-factor l.18094–18106) on the stop density of the marks at the gauge-fixed
field `A^g + c_θ`, `Y(A^g + c_θ; 𝒞(t)) = Y(A^g + c_θ; 𝒞(0)) e^{𝒢(t; θ, A)}`. WEAKER THAN THE
PRINT, said next: as `exists_smallFieldMeasure_representation_of_seamStop'`
(`Y = towerFineDensity` in printed units; the hypotheses of `exists_smallFieldMeasure_mass_mem'`;
"`L` entire" and the jet bound not stated), with the data, the frame and the probe data of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_marks`
(`η ≤ 1`, `η L^{k_*} ≤ h`, `e_* ≤ e √h`, the side `L p_c`, one bound `B` of the first and
second partials of `β`, the marks on a finite set `F` of cells), a natural exponent `p₀ ≥ 2`
(for natural `p₀` and `v_* ≥ 15` this is the condition `p₀ v_*^{p₀-1} ≥ 28` of
l.19068–19069), the terminal radius `1 ≤ P ≤ v_*^p`, and the marks on the open polydisc
`‖t_c‖ < t_x` of any radius `t_x > 0` with `t_x (1 + √h C_β) ≤ e_*^{3ε}` (the print's
`t_x = e_*^{3ε} / C_b`, l.17920–17924, is the largest).
**The small-field representation at the marks** (QED3.tex 31a47c5 prop:interacting-complement
l.19078–19084, l.19114–19152, at `a(t) = e⁻¹ ∑_c t_c â_c`, l.17154–17159): a finite measure
`v_sf`, null off `[-π, π]³ × {χ_* = 1}`, of mass `μ̄(𝔊)` with `1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1`, such that
`ν̄^{a(t)}(𝔊) / ν̄(F_N) = ∫ e^{𝒢(t; θ, A)} v_sf(dθ dA)` for every mark of the polydisc, at the
tuned mass, of either sign. The stop premise of the seam form is discharged by the factor
`c₀ ≠ 0` of the stop statement at the marks, which is bound after the data and before the
probe data, the marks, the terminal radius, the twist and the field. -/
theorem exists_smallFieldMeasure_representation_of_seamStop_marks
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
      ∀ tx : ℝ, 0 < tx →
      tx * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) →
      ∀ P : ℝ, 1 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ C₀ : ℝ, 1 ≤ C₀ →
      ∀ G : ((Fin 3 → ℕ) → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) → ℂ,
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
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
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
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) *
        Complex.exp (G t (θ, A))) →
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
        ∀ t : (Fin 3 → ℕ) → ℂ, (∀ i, ‖t i‖ < tx) →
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
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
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
          ∫ x, Complex.exp (G t x) ∂vsf := by
  intro κd hκd1 hκd2 ε hε hεbar hα p₀ hp₀
  have hL1 : 1 < L := by
    have := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
    omega
  refine (exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_marks
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα (p₀ : ℝ)).mono fun m Hm ↦ ?_
  intro p
  obtain ⟨ē, hē, H⟩ := Hm p
  refine ⟨ē, hē, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hmbar hstop j hj ↦ ?_⟩
  obtain ⟨c₀, hc₀, Hc⟩ := H r T K vK mbar c hc hvK hr hscale h31 hT hK hcX
    (by exact_mod_cast (by omega : 1 ≤ p₀)) hmbar hstop j hj
  have hjK : j + 1 ≤ K := by
    rw [hj, (stopLevel_eq hL1 (by linarith) hscale hT hK).1]
    omega
  intro pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh tx htx htxC
    P hP1 hPp C₀ hC₀ G hG
  have HC := Hc pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh
  have hh : 0 < h :=
    lt_of_lt_of_le (mul_pos hη (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)) hah
  have hX : 0 ≤ √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) :=
    mul_nonneg (Real.sqrt_nonneg h) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.sqrt_nonneg h)) (by nlinarith [sq_nonneg h])) hB.le)
  have hmark : ∀ t : (Fin 3 → ℕ) → ℂ, (∀ i, ‖t i‖ < tx) → ∀ u ∈ F,
      ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) := by
    intro t ht u _
    calc ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))
        ≤ tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) :=
          mul_le_mul_of_nonneg_right (ht u).le hX
      _ < tx * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) := by
          have e : tx * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) =
              tx + tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) := by ring
          rw [e]
          linarith
      _ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) := htxC
  have hN2 : 2 ≤ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) := by
    rw [towerSize_eq]
    have h1 : 0 < L ^ m * chamberFlowSide L m T K (j + 1) := NeZero.pos _
    calc 2 ≤ L := by omega
      _ ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) := Nat.le_mul_of_pos_right L h1
      _ ≤ L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) :=
        Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  obtain ⟨⟨V, hV⟩, hσ, hσσ, hw, -, -, -, -, hl, hk, hside⟩ :=
    partitionFreeBound_hypotheses_witness (L := L) (j + 1)
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) hN2
  have hv15 : 15 ≤ depthLogCharge L vK (K - (j + 1)) := by
    have h0 : (0 : ℝ) ≤ ((K - (j + 1) : ℕ) : ℝ) / 2 * Real.log L :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (Real.log_natCast_nonneg L)
    rw [depthLogCharge]
    linarith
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
  have hc : ∀ k : ℕ, towerCurlScale L (Fin 3) k = ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) := by
    intro k
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have h1 : (L : ℝ) ^ (4 * k) / (L : ℝ) ^ (Fintype.card (Fin 3) * k) = (L : ℝ) ^ k := by
      rw [Fintype.card_fin, show 4 * k = k + 3 * k by ring, pow_add, mul_div_assoc,
        div_self (pow_ne_zero _ hL0.ne'), mul_one]
    unfold towerCurlScale
    rw [h1, Real.sqrt_eq_rpow]
  have htw : Real.exp (-depthLogCharge L vK K) * towerCurlScale L (Fin 3) (j + 1) =
      Real.exp (-depthLogCharge L vK (K - (j + 1))) := by
    have h := exp_neg_depthLogCharge_mul_towerCurlScale (L := L) (vK := vK) (K := K)
      (Nat.sub_le K (j + 1))
    rwa [Nat.sub_sub_self hjK] at h
  have hqb : (fun i : Fin (j + 1) ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ (p₀ : ℝ)) =
      fun i : Fin (j + 1) ↦ (depthLogCharge L vK (K - (j + 1)) +
        ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ := by
    funext i
    have hi : (i : ℕ) < j + 1 := i.isLt
    rw [Real.rpow_natCast]
    congr 1
    rw [show K - (j + 1 - 1 - i) = K - (j + 1) + ((i : ℕ) + 1) by omega, depthLogCharge,
      depthLogCharge]
    push_cast
    ring
  exact exists_smallFieldMeasure_representation_of_seamStop'
    (Ystop := fun X x ↦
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
          X x)
    (P := fun θ A ↦
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))
    (𝒞 := fun t ↦
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)))
    (a := fun t ↦
      (fun l : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
        ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
          (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
          (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
    (G := G) (tx := tx)
    hL (by omega) (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) bE
    (Real.exp_pos (-depthLogCharge L vK K)) hσ hσσ hw hρ.le (abs_lt.2 ⟨by linarith, hρ1⟩)
    (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2 hM₀ V.subtypeₗᵢ hV hl hk hside
    (by linarith : (3 : ℝ) ≤ depthLogCharge L vK (K - (j + 1))) h28 hC₀ hP1
    ⟨fun _ _ ↦ c₀, fun _ _ ↦ hc₀, fun t ht θ A hA hA0 ↦
      (HC t (hmark t ht) P (by linarith) hPp θ A hA hA0).trans
        (by rw [htw, hc (j + 1), ← hqb]; rfl)⟩
    (fun t ht θ _ ↦ hG t ht θ) (by funext l; simp) htx

/-- REDUCTION, premise first: `hG`, the logarithm of the terminal ratio at the marks
(prop:interacting-factor l.18094–18106) on the stop density of the marks at the field
`A + c_θ` of eq:interacting-terminal-ratio (l.18095–18098),
`Y(A + c_θ; 𝒞(t)) = Y(A + c_θ; 𝒞(0)) e^{𝒢(t; θ, A)}`. WEAKER THAN THE PRINT, said next: as
`exists_smallFieldMeasure_representation_of_seamStop'`
(`Y = towerFineDensity` in printed units; the hypotheses of `exists_smallFieldMeasure_mass_mem'`;
"`L` entire" and the jet bound not stated), with the data, the frame and the probe data of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower_marks`
(`η ≤ 1`, `η L^{k_*} ≤ h`, `e_* ≤ e √h`, the side `L p_c`, one bound `B` of the first and
second partials of `β`, the marks on a finite set `F` of cells), a natural exponent `p₀ ≥ 2`
(for natural `p₀` and `v_* ≥ 15` this is the condition `p₀ v_*^{p₀-1} ≥ 28` of
l.19068–19069), the terminal radius `1 ≤ P ≤ v_*^p`, and the marks on the open polydisc
`‖t_c‖ < t_x` of any radius `t_x > 0` with `t_x (1 + √h C_β) ≤ e_*^{3ε}` (the print's
`t_x = e_*^{3ε} / C_b`, l.17920–17924, is the largest).
**The small-field representation at the marks** (QED3.tex 31a47c5 prop:interacting-complement
l.19078–19084, l.19114–19152, at `a(t) = e⁻¹ ∑_c t_c â_c`, l.17154–17159): a finite measure
`v_sf`, null off `[-π, π]³ × {χ_* = 1}`, of mass `μ̄(𝔊)` with `1 - ϖ₀ ≤ μ̄(𝔊) ≤ 1`, such that
`ν̄^{a(t)}(𝔊) / ν̄(F_N) = ∫ e^{𝒢(t; θ, A)} v_sf(dθ dA)` for every mark of the polydisc, at the
tuned mass, of either sign. The stop premise of the seam form is discharged by the factor
`c₀ ≠ 0` of the stop statement at the marks, which is bound after the data and before the
probe data, the marks, the terminal radius, the twist and the field. -/
theorem exists_smallFieldMeasure_representation_of_seamStop_add_twist_marks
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
      ∀ tx : ℝ, 0 < tx →
      tx * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) →
      ∀ P : ℝ, 1 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ C₀ : ℝ, 1 ≤ C₀ →
      ∀ G : ((Fin 3 → ℕ) → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) → ℂ,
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
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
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
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, (0 : (Fin 3 → ℕ) → ℂ) u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) *
        Complex.exp (G t (θ, A))) →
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
        ∀ t : (Fin 3 → ℕ) → ℂ, (∀ i, ‖t i‖ < tx) →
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
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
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
          ∫ x, Complex.exp (G t x) ∂vsf := by
  intro κd hκd1 hκd2 ε hε hεbar hα p₀ hp₀
  have hL1 : 1 < L := by
    have := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
    omega
  refine (exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower_marks
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα (p₀ : ℝ)).mono fun m Hm ↦ ?_
  intro p
  obtain ⟨ē, hē, H⟩ := Hm p
  refine ⟨ē, hē, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hmbar hstop j hj ↦ ?_⟩
  obtain ⟨c₀, hc₀, Hc⟩ := H r T K vK mbar c hc hvK hr hscale h31 hT hK hcX
    (by exact_mod_cast (by omega : 1 ≤ p₀)) hmbar hstop j hj
  have hjK : j + 1 ≤ K := by
    rw [hj, (stopLevel_eq hL1 (by linarith) hscale hT hK).1]
    omega
  intro pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh tx htx htxC
    P hP1 hPp C₀ hC₀ G hG
  have HC := Hc pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh
  have hh : 0 < h :=
    lt_of_lt_of_le (mul_pos hη (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)) hah
  have hX : 0 ≤ √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) :=
    mul_nonneg (Real.sqrt_nonneg h) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.sqrt_nonneg h)) (by nlinarith [sq_nonneg h])) hB.le)
  have hmark : ∀ t : (Fin 3 → ℕ) → ℂ, (∀ i, ‖t i‖ < tx) → ∀ u ∈ F,
      ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) := by
    intro t ht u _
    calc ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))
        ≤ tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) :=
          mul_le_mul_of_nonneg_right (ht u).le hX
      _ < tx * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) := by
          have e : tx * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) =
              tx + tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) := by ring
          rw [e]
          linarith
      _ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) := htxC
  have hN2 : 2 ≤ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) := by
    rw [towerSize_eq]
    have h1 : 0 < L ^ m * chamberFlowSide L m T K (j + 1) := NeZero.pos _
    calc 2 ≤ L := by omega
      _ ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) := Nat.le_mul_of_pos_right L h1
      _ ≤ L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) :=
        Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  obtain ⟨⟨V, hV⟩, hσ, hσσ, hw, -, -, -, -, hl, hk, hside⟩ :=
    partitionFreeBound_hypotheses_witness (L := L) (j + 1)
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) hN2
  have hv15 : 15 ≤ depthLogCharge L vK (K - (j + 1)) := by
    have h0 : (0 : ℝ) ≤ ((K - (j + 1) : ℕ) : ℝ) / 2 * Real.log L :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (Real.log_natCast_nonneg L)
    rw [depthLogCharge]
    linarith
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
  have hc : ∀ k : ℕ, towerCurlScale L (Fin 3) k = ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) := by
    intro k
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have h1 : (L : ℝ) ^ (4 * k) / (L : ℝ) ^ (Fintype.card (Fin 3) * k) = (L : ℝ) ^ k := by
      rw [Fintype.card_fin, show 4 * k = k + 3 * k by ring, pow_add, mul_div_assoc,
        div_self (pow_ne_zero _ hL0.ne'), mul_one]
    unfold towerCurlScale
    rw [h1, Real.sqrt_eq_rpow]
  have htw : Real.exp (-depthLogCharge L vK K) * towerCurlScale L (Fin 3) (j + 1) =
      Real.exp (-depthLogCharge L vK (K - (j + 1))) := by
    have h := exp_neg_depthLogCharge_mul_towerCurlScale (L := L) (vK := vK) (K := K)
      (Nat.sub_le K (j + 1))
    rwa [Nat.sub_sub_self hjK] at h
  have hqb : (fun i : Fin (j + 1) ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ (p₀ : ℝ)) =
      fun i : Fin (j + 1) ↦ (depthLogCharge L vK (K - (j + 1)) +
        ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ := by
    funext i
    have hi : (i : ℕ) < j + 1 := i.isLt
    rw [Real.rpow_natCast]
    congr 1
    rw [show K - (j + 1 - 1 - i) = K - (j + 1) + ((i : ℕ) + 1) by omega, depthLogCharge,
      depthLogCharge]
    push_cast
    ring
  exact exists_smallFieldMeasure_representation_of_seamStop'
    (Ystop := fun X x ↦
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
          X x)
    (P := fun θ A ↦
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))
    (𝒞 := fun t ↦
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)))
    (a := fun t ↦
      (fun l : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
        ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
          (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
          (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
    (G := G) (tx := tx)
    hL (by omega) (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) bE
    (Real.exp_pos (-depthLogCharge L vK K)) hσ hσσ hw hρ.le (abs_lt.2 ⟨by linarith, hρ1⟩)
    (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2 hM₀ V.subtypeₗᵢ hV hl hk hside
    (by linarith : (3 : ℝ) ≤ depthLogCharge L vK (K - (j + 1))) h28 hC₀ hP1
    ⟨fun _ _ ↦ c₀, fun _ _ ↦ hc₀, fun t ht θ A hA hA0 ↦
      (HC t (hmark t ht) P (by linarith) hPp θ A hA hA0).trans
        (by rw [htw, hc (j + 1), ← hqb]; rfl)⟩
    (fun t ht θ _ ↦ hG t ht θ) (by funext l; simp) htx

end AbelianGauge
