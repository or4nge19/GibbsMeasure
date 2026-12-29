/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMarkedField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldMeasureAnyMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCalibration

/-!
# The strict positivity of the small-field density at the marks

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19120–19146: the density of the
small-field measure, nonnegative on `{χ_* = 1}` (`towerFineDensity_nonneg_of_mem_terminalSmall'`),
is nonzero by the zero-free terminal partition of prop:interacting-factor (l.18092–18093), hence
strictly positive; at real marks the terminal ratio `e^{𝒢(t; θ, A)}` is a positive real.

* `towerFineDensity_pos_and_cexp_pos_of_tunedStop_marks`.

## References

* QED3.tex 31a47c5 l.14051–14055, l.14140–14148, l.18092–18106, l.19120–19146.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ContDiff ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- REDUCTION, premises first: `hG`, the logarithm `𝒢` of the terminal ratio at the marks
(prop:interacting-factor l.18094–18106, eq:interacting-terminal-ratio l.18095–18098) on the stop
density of the marks at the gauge-fixed field `A^g + c_θ`; `hZ`, the zero-mark terminal density
at the point has positive real part (the zero-free terminal partition of prop:interacting-factor,
l.18092–18093, at the zero mark). WEAKER THAN THE PRINT, said next: the data, the frame and the
probe data of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_marks`; the
density is the iterated box density `Y_r = towerFineDensity` in printed units at the real base
`r = A_χ` (the stop density `Y_*^x(·; 0)` is `c₀ Y_r` for a factor `c₀ ≠ 0` of that statement,
not shown positive); the points are those of `{χ_* = 1}` (`P > 0`) with mean zero in the range of
`c_k⁻¹ A_*`; the marks are real, on the open polydisc `‖t_c‖ < t_x`; `𝒢(t; θ, A) ∈ ℝ`
(l.19142–19146) is not stated, only that its exponential is a positive real.
**The density of the small-field measure is strictly positive** (QED3.tex 31a47c5
prop:interacting-complement, proof l.19120–19146): `0 < Y_{A_χ}(c_k (A + c_θ))`; at every real
mark `t` of the polydisc `0 < Y_{a(t) + A_χ}(c_k (A + c_θ))` and `0 < e^{𝒢(t; θ, A)}`, the
exponential being the ratio of the two (l.19142–19144). -/
theorem towerFineDensity_pos_and_cexp_pos_of_tunedStop_marks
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
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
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
      ∀ tx : ℝ, 0 < tx →
      tx * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) →
      ∀ P : ℝ, 0 < P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ 𝒢 : (F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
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
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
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
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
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
        Complex.exp (𝒢 (fun u ↦ t u) (θ, A))) →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      A ∈ Set.range (fun y ↦ (towerCurlScale L (Fin 3) (j + 1))⁻¹ •
        towerTerminalField (Fin 3) L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) y) →
      0 < (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))).re →
      0 < towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) ∧
      ∀ x : (Fin 3 → ℕ) → ℝ, (∀ i, ‖x i‖ < tx) →
        0 < towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          ((fun l : LatticeLink (Fin 3 → ZMod
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
            ∑ u ∈ F, (x u : ℂ) * ((e⁻¹ * periodizedSource
              (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
              (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
            chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) ∧
        0 < Complex.exp (𝒢 (fun u ↦ (x u : ℂ)) (θ, A)) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  have hL1 : 1 < L := by
    have := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
    omega
  refine (exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_marks
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hm ↦ ?_
  intro p
  refine (Hm p).imp fun ē hē ↦
    ⟨hē.1, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop j hj ↦ ?_⟩
  have Hc := hē.2 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop j hj
  have hc₀ := Hc.choose_spec.1
  have hjK : j + 1 ≤ K := by
    rw [hj, (stopLevel_eq hL1 (by linarith) hscale hT hK).1]
    omega
  have hM₀ : 0 < ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
      depthMass L mbar K - ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i := by
    have := depthMass_pos hL1 hmbar K
    linarith
  have hcs : ∀ k : ℕ, towerCurlScale L (Fin 3) k = ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) := by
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
  have hpos : ∀ a b w : ℂ, 0 < a → 0 < b → b = a * w → 0 < w := by
    intro a b w ha hb hbw
    obtain ⟨ha1, ha2⟩ := Complex.pos_iff.1 ha
    obtain ⟨hb1, hb2⟩ := Complex.pos_iff.1 hb
    have ha' : a = (a.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact ha2.symm)
    have hb' : b = (b.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hb2.symm)
    have hw : w = ((b.re / a.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, ← ha', ← hb', hbw, mul_div_cancel_left₀ w ha.ne']
    rw [hw]
    exact Complex.zero_lt_real.2 (div_pos hb1 ha1)
  intro pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh tx htx htxC
    P hP0 hPp 𝒢 hG θ A hA hA0 hA' hZ
  have HC := Hc.choose_spec.2 pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm
    hF hesh
  have hh : 0 < h :=
    lt_of_lt_of_le (mul_pos hη (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)) hah
  have hX : 0 ≤ √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) :=
    mul_nonneg (Real.sqrt_nonneg h) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.sqrt_nonneg h)) (add_nonneg (add_nonneg zero_le_one hh.le) (by positivity))) hB.le)
  have hmark : ∀ t : (Fin 3 → ℕ) → ℂ, (∀ i, ‖t i‖ < tx) → ∀ u ∈ F,
      ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) := by
    intro t ht u _
    calc ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))
        ≤ tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) :=
          mul_le_mul_of_nonneg_right (ht u).le hX
      _ < tx * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) := by
          have e' : tx * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) =
              tx + tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) := by ring
          rw [e']
          linarith only [htx]
      _ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) := htxC
  have hY0 := HC 0 (hmark 0 fun i ↦ by simpa using htx) P hP0.le hPp θ A hA hA0
  have hnn0 := towerFineDensity_nonneg_of_mem_terminalSmall' hL (j + 1)
    (L * (L ^ m * chamberFlowSide L m T K (j + 1))) isHermitian_pauli
    (fun i ↦ (standardWeights_pos i).le) hρ.le
    (M := ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
    (m := (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1) hM₀ bE
    (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2 (Real.exp (-depthLogCharge L vK K))
    (fun l ↦ CubicalCochain.seam
      (n := fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (LatticeLink.equivCubicalCell l))
    hP0 θ hA hA'
  rw [htw, hcs (j + 1)] at hnn0
  have h0pos := Complex.pos_iff.2 ⟨hZ, (Complex.nonneg_iff.1 hnn0).2⟩
  have h0f : ((fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
      ∑ u ∈ F, (0 : (Fin 3 → ℕ) → ℂ) u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
      chamberSeamField
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) =
      chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) := by
    funext l
    simp
  rw [h0f] at hY0
  refine ⟨h0pos, fun x hx ↦ ?_⟩
  have hYx := HC (fun u ↦ (x u : ℂ)) (hmark (fun u ↦ (x u : ℂ)) fun i ↦ by simpa using hx i) P
    hP0.le hPp θ A hA hA0
  have hGx := hG (fun u ↦ (x u : ℂ)) (fun i ↦ by simpa using hx i) θ A hA hA0
  have hx2 := mul_left_cancel₀ hc₀ ((hYx.symm.trans (hGx.trans (congrArg (· * _) hY0))).trans
    (mul_assoc _ _ _))
  have hxne : towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          ((fun l : LatticeLink (Fin 3 → ZMod
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
            ∑ u ∈ F, (x u : ℂ) * ((e⁻¹ * periodizedSource
              (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
              (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
            chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) ≠ 0 := by
    exact fun h0 ↦ mul_ne_zero h0pos.ne' (Complex.exp_ne_zero _) (hx2.symm.trans h0)
  refine (fun hxp ↦ ⟨hxp, hpos _ _ _ h0pos hxp hx2⟩) ?_
  have hnnx := towerFineDensity_nonneg_of_mem_terminalSmall' hL (j + 1)
    (L * (L ^ m * chamberFlowSide L m T K (j + 1))) isHermitian_pauli
    (fun i ↦ (standardWeights_pos i).le) hρ.le
    (M := ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
    (m := (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1) hM₀ bE
    (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2 (Real.exp (-depthLogCharge L vK K))
    (fun l ↦ ∑ u ∈ F, x u * (e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l)) +
      CubicalCochain.seam
        (n := fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (LatticeLink.equivCubicalCell l))
    hP0 θ hA hA'
  rw [htw, hcs (j + 1)] at hnnx
  have hxf : ((fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
      ∑ u ∈ F, (x u : ℂ) * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
      chamberSeamField
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) =
      fun l ↦ ((∑ u ∈ F, x u * (e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l)) +
        CubicalCochain.seam
          (n := fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := by
    funext l
    simp [chamberSeamField]
  rw [hxf] at hxne ⊢
  exact lt_of_le_of_ne hnnx (Ne.symm hxne)

end AbelianGauge
