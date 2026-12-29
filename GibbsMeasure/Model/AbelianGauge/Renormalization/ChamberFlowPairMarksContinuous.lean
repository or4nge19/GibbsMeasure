/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMarkedField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalSmallFieldMass

/-!
# The terminal ratio at the marks is continuous

QED3.tex 31a47c5 prop:interacting-factor: the normalized terminal ratio
`R_tm(t; θ, A) = Y_*^x(A + c_θ; 𝒞(t)) / Y_*^x(A + c_θ; 0)` "is nonzero, continuous in
`(t, θ, A)`" (l.18095–18103). Here: the iterated box density is jointly continuous in the
external field and the terminal field, and `R_tm` at the marks is continuous on the set of the
marks of the polydisc, the twists and the small mean-zero fields where the tower density at the
zero external field does not vanish.

In `AbelianGauge`:

* `continuous_towerFineDensity_uncurry`.
* `continuousOn_chamberTerminalDensity_add_twist_div_marks`.

## References

* QED3.tex 31a47c5: l.14140–14150, l.17154–17159, l.17927–17931, l.18095–18106.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The iterated box density is jointly continuous in the external field and the terminal
field** (QED3.tex 31a47c5 thm:term-density, the continuity of l.14149–14150, on the right side of
eq:term-iterated-density l.14140–14148, jointly in the external field `a`): the integrand is
jointly continuous and the box is compact. -/
theorem continuous_towerFineDensity_uncurry {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    {L : ℕ} [NeZero L] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L))
    (k N : ℕ) [NeZero N] (qb : Fin k → ℝ) (εv q M m : ℝ) :
    Continuous fun y : (LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℂ) ×
        (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) ↦
      towerFineDensity L γ w ρ b k N qb εv q M m y.1 y.2 := by
  have hf : Continuous fun x : ((LatticeLink (Fin (n + 1) → ZMod (towerSize L N k))
        (Fin (n + 1)) → ℂ) × (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ)) ×
        (TowerBasisIndex (Fin (n + 1)) L κ N k → ℝ) ↦
      fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b k N x.1.2 x.2 l : ℂ)) + x.1.1) :=
    (continuous_fineWeight _ γ w ρ εv q M m).comp ((continuous_pi fun l ↦
      Complex.continuous_ofReal.comp ((continuous_apply l).comp
        ((continuous_towerFieldOfBasis_uncurry b k N).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).add
      (continuous_fst.comp continuous_fst))
  have hbox : IsCompact (towerBox (Fin (n + 1)) L (κ := κ) k N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  unfold towerFineDensity
  exact continuous_parametric_integral_of_continuous hf hbox

/-- WEAKER THAN THE PRINT, said first: the continuity only of "`R_tm` is nonzero, continuous in
`(t, θ, A)` on `𝔻(t_x^+) × ℝ³ × {A ∈ V_t(T_*^0) : χ_*(A) = 1}`" (l.18102–18103), on the part of
that set where the tower density at the zero external field,
`Y(A_χ)((L^{k_*})^{1/2}(A + c_θ))`, does not vanish (that it has no zero there is not shown
here), with `{A : χ_*(A) = 1}` read as `A ∈ terminalSmall P` with `dirMean A = 0`, and the marks
on a finite set `F` of cells; the nonvanishing, the analyticity and the logarithm
(l.18102–18106) are not stated; the data, the frame and the probe data of
`exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div_marks`.

**The terminal ratio at the marks is continuous in `(t, θ, A)`** (QED3.tex 31a47c5
eq:interacting-terminal-ratio l.18095–18103): on that set,
`(t, θ, A) ↦ Y_*(A + c_θ; 𝒞(t)) / Y_*(A + c_θ; 0)` is continuous, `𝒞(t)` the stop image of the
fine field of the marks (l.17154–17159). It equals there the quotient of the tower fine
densities
(`exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div_marks`),
continuous where its denominator does not vanish (`continuous_towerFineDensity_uncurry`); no
premise on the activities, their domain or the blocked operators is used. -/
theorem continuousOn_chamberTerminalDensity_add_twist_div_marks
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
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ContinuousOn (fun s : ((Fin 3 → ℕ) → ℂ) × (Fin 3 → ℝ) ×
          (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) ↦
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
          (s.2.2 +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ s.2.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, s.1 u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) /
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
          (s.2.2 +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ s.2.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) 0)
      {s | (∀ u ∈ F, ‖s.1 u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)) ∧
        s.2.2 ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P ∧
        dirMean s.2.2 = 0 ∧
          towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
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
              (s.2.2 + fun l : LatticeLink
                  (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
                    s.2.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                      ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) ≠ 0} := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div_marks
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hm ↦ ?_
  intro p
  obtain ⟨ē, hē, H⟩ := Hm p
  refine ⟨ē, hē, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop j hj pc
    η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh P hP0 hPle ↦ ?_⟩
  have hcont := continuous_towerFineDensity_uncurry chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE
    (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
    (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2 (Real.exp (-depthLogCharge L vK K))
    (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
  have hX : Continuous fun s : ((Fin 3 → ℕ) → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) ↦
      s.2.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) ↦ s.2.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
            ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)) :=
    (continuous_snd.comp continuous_snd).add (continuous_pi fun l ↦
      ((continuous_apply l.dir).comp (continuous_fst.comp continuous_snd)).div_const _)
  have hA : Continuous fun s : ((Fin 3 → ℕ) → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) ↦
      ((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
        (s.2.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) ↦ s.2.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
            ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) :=
    (continuous_const_smul _).comp hX
  have ha : Continuous fun s : ((Fin 3 → ℕ) → ℂ) × (Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) ↦
      (fun l : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
        ∑ u ∈ F, s.1 u * ((e⁻¹ * periodizedSource
          (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
          (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
      chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) := by
    refine Continuous.add (continuous_pi fun l ↦ ?_) continuous_const
    exact continuous_finsetSum _ fun u _ ↦
      ((continuous_apply u).comp continuous_fst).mul continuous_const
  refine ((hcont.comp (ha.prodMk hA)).continuousOn.div
    (hcont.comp ((continuous_const (y := chamberSeamField
      (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))).prodMk hA)).continuousOn
    (by exact fun s hs ↦ hs.2.2.2)).congr fun s hs ↦ ?_
  exact H r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop j hj pc η e B rβ h β z v
    F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh s.1 hs.1 P hP0 hPle s.2.1 s.2.2 hs.2.1
    hs.2.2.1

end AbelianGauge
