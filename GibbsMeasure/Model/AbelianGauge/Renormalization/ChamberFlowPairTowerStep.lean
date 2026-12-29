/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairIntegratedStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowBlockFactor

/-!
# The integrated step of the trajectory on the sides of the tower

QED3.tex 31a47c5 thm:term-density (eq:term-iterated-density l.14140–14148) is proved by iterating
the exact integrated step (l.14174–14181) on the tower of tori. The carrier's tower reduction
`exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides` takes that step as its
premise `hIN`, for the densities `Z d` (level `t - d`, on the side `L^m K'_{t-1-d}`) and `W d`
(level `t - 1 - d`, on `L (L^m K'_{t-1-d})`), on the photon domains of the tower. This file states
that premise along the pair trajectory at the zero external connection, from the step at the data
of the trajectory
(`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity`).

* `AbelianGauge.exists_chargeCeiling_towerSides_integratedStep_chamberFlowPairActivity`.

## References

* QED3.tex 31a47c5: l.6221–6224, l.12709–12715, l.13421, l.14140–14148, l.14166–14181.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The premise `hIN` of the tower reduction along the trajectory: the integrated step at every
level `1 ≤ i < k_*`, on the sides of the tower, at the zero external connection** (QED3.tex
31a47c5 proof of thm:term-density l.14174–14181, "The exact integrated step gives
`y_{j+1}^x(A'; a^{[j+1]}) = ∫_{Box_j} dμ_I(ζ_j) y_j^x(A_j^min(A') + Sq_j ζ_j; a^{[j]})`", at `a = 0`
and the levels `j ≥ 1`; eq:rgnl-integrated-step l.12709–12715). WEAKER THAN THE PRINT, said first:
those of `exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity`
(the existential frame, the hypotheses of prop:rgfl-scales, the mass sequence `μ` given in the
window), with the free step data of every level as FAMILIES under that statement's hypotheses: the
reference masses `L^i m₀` with `0 < L^i m₀ ≤ 1/L`, the characters `α_χ(i)` with
`e^{i e_i α_χ(i)} = -1` (the print's `π/e_i` is one), the vacua `ε^v(i)` and the external families
`𝔓(i)`; the level-zero step (`hIN₀`, l.14185–14186) is not stated here. THE DENSITIES are binders
fixed by EQUATIONS: `Z i` is the output density of the step of level `i` (the left side of that
statement, for every evenness proof of its step activity) on the side `L^m K'_i`, and `W i` the
density of level `i` with the pair activity `E_i` on the side `L (L^m K'_i)`, both at the zero
external connection; the equations are asked only at the levels `1 ≤ i < k_*`. CONCLUSION: the
premise `hIN` of `exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides` at
`Z d := Z (t - 1 - d)`, `W d := W (t - 1 - d)`, the domain of level `t - d` at the charge `e_{t-d}`
on the tower side (`Dom_{t-d}`, l.6221–6224), the box radius `p_{0,t-1-d} = v̂_{K-(t-1-d)}^{p₀}`,
for `t = k_*` and every side equation `hS`. ON `L`: odd, `L ≠ 0` and the print's
`c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) alone (`four_pow_le_and_le_rpow_of_flowParameter`). Proof:
the tower domain at `e_{t-d} = √L e_{t-1-d}` (l.13421) is the domain of the step read along the side
equation, and the step's integrand is read at `(connectionScale … (0, 0)).1 = 0`. BINDER ORDER:
that of the step statement up to the window of `μ`; then `m₀`, the characters, the vacua, the
external families, `Z`, `W` and their equations; `t = k_*`, `hS`, the depth `d`, the field. -/
theorem exists_chargeCeiling_towerSides_integratedStep_chamberFlowPairActivity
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
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ) (hvK : 1 ≤ vK), 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ m₀ : ℝ, (∀ j, j + 2 ≤ stopLevel L m r T K vK →
        0 < (L : ℝ) ^ (j + 1) * m₀ ∧ (L : ℝ) ^ (j + 1) * m₀ ≤ 1 / L) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ j, j + 2 ≤ stopLevel L m r T K vK →
        ∀ I, Complex.exp (Complex.I * Real.exp (-depthLogCharge L vK (K - (j + 1))) *
          αχ (j + 1) I) = -1) →
      ∀ (εv : ℕ → ℝ)
        (𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ)
        (Z : ∀ i : ℕ,
          (LatticeLink (Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K i)) (Fin 3) → ℝ) → ℂ)
        (W : ∀ i : ℕ,
          (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℝ) → ℂ),
      (∀ j, j + 2 ≤ stopLevel L m r T K vK →
      haveI : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos
        ((zero_lt_one.trans_le hvK).trans_le (le_depthLogCharge (L := L) NeZero.one_le _)) _⟩
      haveI := fact_legWeight_reconstructionRowConstant_pos
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1)
        (Real.exp_pos (-depthLogCharge L vK (K - (j + 1)))) ε
      haveI := fact_sumElim_one_legWeight_pos
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1)
        (Real.exp_pos (-depthLogCharge L vK (K - (j + 1)))) ε
      haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
          (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m))
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
        fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
      ∀ (h𝓔p : ∀ Y ζ,
          stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) ↦
              cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
            (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
            (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
              Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image
                (torusCoarse
                L (chamberFlowSide L m T K (j + 1))))
            (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1))) by ring)
              (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
                rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
            (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
                (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
                (chamberFlowSide L m T K (j + 1))))
            (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
                (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))) by ring)
              (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                  (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
            (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀
                (Real.exp
                (-depthLogCharge L vK (K - (j + 1)))) (αχ (j + 1)))
            (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
                (chamberFlowSide L m T K (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (αχ (j + 1))
              (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                  (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
              (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                  vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
                ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                    (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
              (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
              (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                  (chamberFlowSide L m T K (j + 1)))))
              (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                  (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
              (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 X ζ)
                  (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
                  (j + 1)).1.1) Y ζ ∈
            CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (B : LatticeLink (Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K (j + 1))) (Fin 3) → ℝ),
      Z (j + 1) B =
        chamberTerminalDensity ρ (L * ((L : ℝ) ^ (j + 1) * m₀)) L ((j + 1) + 1) ((L ^ m) *
            (chamberFlowSide L m T K (j + 1))) (L * L ^ (j + 1) * (L ^ m))
            (show L * L ^ (j + 1) * ((L ^ m) * (chamberFlowSide L m T K (j + 1))) = L ^
                ((j + 1) + 1) * ((L ^ m) * (chamberFlowSide L m T K (j + 1))) by ring)
            (fun x ↦ cubeIndex (L * L ^ (j + 1) * (L ^ m)) (chamberFlowSide L m T K (j + 1)) x.1)
                ((L : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (-depthLogCharge L vK (K - (j + 1))))) α
            ((L : ℝ) ^ (-(1 / 2) : ℝ) • (αχ (j + 1)))
            ((L : ℂ) ^ 3 * ((εv (j + 1) : ℂ) +
              chamberVacuumExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
                  (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 +
              (sliceBoxEnergy (Fin 3) L κb ((L ^ m) * (chamberFlowSide L m T K (j + 1)))
                  (depthLogCharge L vK (K - (j + 1)) ^ p0) : ℂ)))
            ((L : ℂ) * (((μ (j + 1)) : ℂ) +
              chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
                  (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1))
            (connectedPolymers (chamberFlowSide L m T K (j + 1)))
            (chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
                (-depthLogCharge L vK (K - (j + 1)))) (αχ (j + 1)) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) (𝔓 (j + 1)))
            (stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1))))) ↦
                cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
              (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
              (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
                  (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
                Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
              (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image
                  (torusCoarse L (chamberFlowSide L m T K (j + 1))))
              (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
                  (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
                  (chamberFlowSide L m T K (j + 1))) by ring)
                (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
                  rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
              (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
                  (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
              (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
                  (chamberFlowSide L m T K (j + 1))))
              (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
                  (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
                  (chamberFlowSide L m T K (j + 1)))) by ring)
                (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                    (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
              (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀
                  (Real.exp (-depthLogCharge L vK (K - (j + 1)))) (αχ (j + 1)))
              (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
                  (chamberFlowSide L m T K (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K - (j +
                      1))))
                  (αχ (j + 1))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                    (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
                (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp
                    (-depthLogCharge L
                    vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
                  ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                      (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
                (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
                (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                    (chamberFlowSide L m T K (j + 1)))))
                (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                    (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
                (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 X ζ)
                    (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
                    (j + 1)).1.1))
            h𝓔p B 0) →
      (∀ j, j + 2 ≤ stopLevel L m r T K vK →
        ∀ B : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) → ℝ,
        W (j + 1) B =
          chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * m₀) L (j + 1)
              (L * ((L ^ m) * (chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * (L ^ m)) rfl
            (fun x ↦ cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
            (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (αχ (j + 1)) (εv (j + 1) : ℂ)
            ((μ (j + 1)) : ℂ) (connectedPolymers (L * (chamberFlowSide L m T K (j + 1))))
            (𝔓 (j + 1)) (extendFamily _
                (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
                (chamberRealActivitySpace.val_mem_chamberActivitySpace (chamberFlowPairActivity ρ L
                m T K vK ε α κd bE mbar p0 μ (j + 1)))) B 0) →
      ∀ t, t = stopLevel L m r T K vK →
      ∀ hS : ∀ d, d < t → towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d =
          L ^ m * chamberFlowSide L m T K (t - 1 - d),
      ∀ d (hd : d < t), d + 1 < t → ∀ A' ∈ chamberPhotonDomain L (t - d)
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) (L ^ (t - d)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (t - d)))) ε α,
        Z (t - 1 - d) (linkTransport (hS d hd) A') =
          ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - (t - 1 - d)) ^ p0))
              (depthLogCharge L vK (K - (t - 1 - d)) ^ p0),
            W (t - 1 - d) (chamberBlockField L (L ^ m * chamberFlowSide L m T K (t - 1 - d))
              (t - 1 - d) bE (linkTransport (hS d hd) A') ζ)
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL2400 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).2
  intro κd hκd1 hκd2 ε hε hεbar hα
  have HS :=
    exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [HS] with m Hm
  intro p0
  obtain ⟨ē, hē, H⟩ := Hm p0
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ m₀ hm₀ αχ hαχ εv 𝔓
    Z W hZ hW t ht hS d hd hd1 A' hA' ↦ ?_⟩
  have hdat := chamberFlowSide_data_of_stopDepth_lt (le_trans (by norm_num) hL8) hL
    (zero_lt_one.trans_le hvK) hscale h31 hT hK
  have htK : stopLevel L m r T K vK ≤ K := hdat.2.1
  have inner : ∀ (i S : ℕ) [NeZero S] (hSi : S = L ^ m * chamberFlowSide L m T K i)
      (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ), 1 ≤ i → i + 1 ≤ stopLevel L m r T K vK →
      B ∈ chamberPhotonDomain L (i + 1) S (L ^ (i + 1)) rfl (L ^ m)
        (Real.exp (-depthLogCharge L vK (K - (i + 1)))) ε α →
      Z i (linkTransport hSi B) =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - i) ^ p0))
            (depthLogCharge L vK (K - i) ^ p0),
          W i (chamberBlockField L (L ^ m * chamberFlowSide L m T K i) i bE
            (linkTransport hSi B) ζ)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    intro i S _ hSi B hi1 hi2 hB
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    subst hSi
    rw [linkTransport_self]
    have hj2 : j + 2 ≤ stopLevel L m r T K vK := by omega
    have hsucc : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) =
        Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) := by
      have h := exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) (NeZero.pos L) (K - (j + 1 + 1))
      rw [show K - (j + 1 + 1) + 1 = K - (j + 1) by omega] at h
      rw [← h, Real.sqrt_eq_rpow, mul_comm]
    have hc : ∀ (n₁ n₂ : ℕ)
        (h₁ : n₁ * (L ^ m * chamberFlowSide L m T K (j + 1)) =
          L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (h₂ : n₂ * (L ^ m * chamberFlowSide L m T K (j + 1)) =
          L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1))) (e : ℝ), n₁ = n₂ →
        chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1)) n₁ h₁ (L ^ m)
            e ε α =
          chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1)) n₂ h₂
            (L ^ m) e ε α := by
      intro n₁ n₂ h₁ h₂ e h
      subst h
      rfl
    have hB' : B ∈ chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
        (L * L ^ (j + 1)) (by ring) (L ^ m)
        ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α := by
      have hce := hc (L ^ (j + 1 + 1)) (L * L ^ (j + 1)) rfl (by ring)
        (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) (by ring)
      rw [hsucc, ← hce]
      exact hB
    obtain ⟨h𝓔p, hstep⟩ := H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ j hj2
      ((L : ℝ) ^ (j + 1) * m₀) m₀ rfl (hm₀ j hj2).1 (hm₀ j hj2).2 (αχ (j + 1)) (hαχ j hj2)
      (εv (j + 1)) (𝔓 (j + 1)) B hB'
    have hs0 : (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1))
        ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K
          (j + 1)))) (Fin 3) → ℂ), 0)).1 = 0 := by
      funext l
      simp only [connectionScale, Pi.zero_apply, mul_zero]
    refine (hZ j hj2 h𝓔p B).trans (hstep.trans (setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun ζ _ ↦ ?_))
    rw [hW j hj2, hs0]
  exact inner (t - 1 - d) _ (hS d hd) A' (by omega) (by omega)
    (by rwa [show t - d = t - 1 - d + 1 by omega] at hA')

end AbelianGauge
