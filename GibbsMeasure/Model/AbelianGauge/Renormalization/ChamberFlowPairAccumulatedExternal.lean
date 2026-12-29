/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopExternal

/-!
# The terminal density at an external connection at the print's external scalar family

QED3.tex 31a47c5 thm:term-density (eq:term-iterated-density l.14140–14148, proof l.14172–14196)
along the pair trajectory, at the external scalar family of the print: `𝔓_0 = 0` (l.13521–13524)
and `𝔓_{i+1}` from `𝔓_i` by eq:rgnl-external-scalar-map (l.13542–13543, l.12659–12663), i.e.
eq:interacting-P-recursion (l.17957–17962), which is `Extraction.accumulatedDeterminant` at the
level family of the flow with `E_i^d = chamberDeterminantTerm` at the level data
`(depthMass L m̄ K, e_i, π/e_i)`. The external-sum identity at every level, the premise of the
four external-connection statements, is discharged by
`sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep`; at that family the statements
here are theorems.

In `AbelianGauge`:

* `exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_accumulated`.
* `exists_chargeCeiling_flowPairNative_stop_eq_mul_tower_of_accumulated`.
* `exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_accumulated`.
* `exists_chargeCeiling_stopDensity_twist_eq_mul_tower_of_accumulated_of_stopTower`.
* `exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_of_accumulated`.

## References

* QED3.tex 31a47c5: l.12659–12663, l.13521–13524, l.13542–13543, l.14051–14055, l.14140–14148,
  l.14172–14196, l.14961–14971, l.17957–17962.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- WEAKER THAN THE PRINT, said first: the external connections are hypotheses (`𝒞₁` of level
one, its transport `𝒞'` in `𝔛_1` and `𝒞₀ = 𝒞'_L`; the print's sampled fine field `a`,
l.14051–14055, is not an object here), and the masses and vacua are the produced ones from
`(m_in, ε_in^v)` with the window `|m_i| ≤ e_i^{3/4-8ε}` below the stop a hypothesis; the frame of
`exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_external`.
APPLICATION of that statement at the print's external scalar family `𝔓_i` (`𝔓_0 = 0`,
l.13521–13524; eq:rgnl-external-scalar-map l.13542–13543; eq:interacting-P-recursion
l.17957–17962): `Extraction.accumulatedDeterminant` at the level family of the flow (polymers
`connectedPolymers (L K'_n)`, classes `X̄^L/L` read through `siteCast`, scalings `𝒞 ↦ 𝒞_L`) with
`E_n^d = chamberDeterminantTerm` at `(depthMass L m̄ K, e_n, π/e_n)`. Its premise, the
external-sum identity of level one, is discharged by
`sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep` at `i = 0`.

**The level-zero integrated step onto the native density of level one at the print's external
scalar family** (QED3.tex 31a47c5 thm:term-density, proof l.14172–14189 at `j = 0`): the
conclusion of `exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_external` with
`𝔓_1 = externalStep(0, E_0^d)`. -/
theorem exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_accumulated
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (0 + 1)))
        (hT' : L * S = L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      A ∈ chamberPhotonDomain L (0 + 1) S (L ^ (0 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α →
      ∀ (C₁ : LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ)
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
          (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) → ℂ),
      (∀ l, C₁ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ 0 *
          (L ^ m * chamberFlowSide L m T K 0) =
            L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) by
          rw [← hS, hS']; ring)) (Equiv.refl (Fin 3)) l) = C' l) →
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)) →
      ∀ C₀ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
          (Fin 3) → ℂ,
      C₀ = (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) (C', 0)).1 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (0 + 1) * depthMass L mbar K) L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (0 + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (0 + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1)))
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
            (0 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport hS' A) C₁ =
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK K ^ p0))
            (depthLogCharge L vK K ^ p0),
          berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K)
              (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
              (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0)
              (linkTransport hT' (chamberBlockField L S 0 bE A z)) C₀))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_external hρ hρ1 L hL hα0 hα1
    bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hm ↦ ?_
  obtain ⟨ē, hē, H⟩ := Hm
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn hμ S _ hS hS' hT' A
    hA C₁ C' hC hC' C₀ hC₀ ↦ ?_⟩
  have h0 : chamberFlowSide L m T K 0 = L * chamberFlowSide L m T K (0 + 1) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos L) m) ?_
    rw [← hS, hS']
    ring
  obtain rfl : C' = fun l ↦ C₁ (LatticeLink.congr (siteCast (ι := Fin 3)
      (outputSide_eq_of_eq_mul L 0 (L ^ m) h0)) (Equiv.refl (Fin 3)) l) :=
    funext fun l ↦ (hC l).symm
  exact H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn hμ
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
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n)))))
    (fun _ _ ↦ rfl) S hS hS' hT' A hA C₁ _ hC hC' C₀ hC₀
    (sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep ρ L m T K
      (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
        (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
      0 h0 (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - 0)))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - 0))) rfl C₁)

/-- WEAKER THAN THE PRINT, said first: the external connections are a family `a_i` on the native
tori with, for `i < k_*`, the transport `𝒞'_i` of `a_{i+1}` in `𝔛_{i+1}` and `a_i = (𝒞'_i)_L` as
hypotheses, and `a_F` the reading of `a_0` on the top torus (the print's sampled fine field `a`,
l.14051–14055, is not an object here); the masses and vacua are the produced ones from
`(m_in, ε_in^v)` with the window `|m_i| ≤ e_i^{3/4-8ε}` below the stop a hypothesis; the constant
`c = det 𝒟_M[1] / det 𝒟_M[e^{i e_0 A_χ}]` and the frame of
`exists_chargeCeiling_flowPairNative_stop_eq_mul_tower_of_external`; the continuity clause is not
stated.
APPLICATION of that statement at the print's external scalar family `𝔓_i` (`𝔓_0 = 0`,
l.13521–13524; eq:rgnl-external-scalar-map l.13542–13543; eq:interacting-P-recursion
l.17957–17962): `Extraction.accumulatedDeterminant` at the level family of the flow (polymers
`connectedPolymers (L K'_n)`, classes `X̄^L/L` read through `siteCast`, scalings `𝒞 ↦ 𝒞_L`) with
`E_n^d = chamberDeterminantTerm` at `(depthMass L m̄ K, e_n, π/e_n)`. Its premise, the
external-sum identity at every level `i < k_*`, is discharged by
`sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep`.

**The top native density at an external connection and the print's external scalar family is `c`
times the iterated box density of the fine weight at the external field** (QED3.tex 31a47c5
eq:term-iterated-density l.14140–14148 at `𝒞_* = a_{k_*}`, proof l.14172–14196). -/
theorem exists_chargeCeiling_flowPairNative_stop_eq_mul_tower_of_accumulated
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
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (a : ∀ i : ℕ, LatticeLink (Fin 3 → ZMod (L ^ i *
          (L * (L ^ m * chamberFlowSide L m T K i)))) (Fin 3) → ℂ)
        (aF : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      (∀ i, i < j + 1 → ∀ (h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
          L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))))
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ i *
          (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℂ),
        (∀ l, a (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l) =
          C' l) →
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ i)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) ∧
          a i = (connectionScale L (L ^ i) (L ^ m * chamberFlowSide L m T K i) (C', 0)).1) →
      (∀ h : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)),
        aF = fun l ↦ a 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) →
      ∀ A ∈ chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1)).1 : ℂ)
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
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A (a (j + 1)) =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0) εIn
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K) mIn
          (aF + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (exists_chargeCeiling_flowPairNative_stop_eq_mul_tower_of_external
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hm ↦ ?_
  obtain ⟨ē, hē, H⟩ := Hm
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn hμ j hj a aF ha haF
    A hA ↦ ?_⟩
  refine H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn hμ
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
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n)))))
    (fun _ _ ↦ rfl) j hj a aF (fun i hi h C' hC' ↦ ⟨(ha i hi h C' hC').1,
      (ha i hi h C' hC').2, ?_⟩) haF A hA
  have hi' : chamberFlowSide L m T K i = L * chamberFlowSide L m T K (i + 1) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos L) (i + 1 + m)) ?_
    calc L ^ (i + 1 + m) * chamberFlowSide L m T K i
        = L * L ^ i * (L ^ m * chamberFlowSide L m T K i) := by ring
      _ = L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))) := h
      _ = L ^ (i + 1 + m) * (L * chamberFlowSide L m T K (i + 1)) := by ring
  obtain rfl : C' = fun l ↦ a (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3)
      (outputSide_eq_of_eq_mul L i (L ^ m) hi')) (Equiv.refl (Fin 3)) l) :=
    funext fun l ↦ (hC' l).symm
  exact sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep ρ L m T K
    (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
      (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
    i hi' (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - i)))
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i))) rfl (a (i + 1))

/-- WEAKER THAN THE PRINT, said first: the external connections are a family `a_i` on the native
tori with, for `i < k_*`, the transport `𝒞'_i` of `a_{i+1}` in `𝔛_{i+1}` and `a_i = (𝒞'_i)_L` as
hypotheses, and `a_F` the reading of `a_0` on the top torus (the print's sampled fine field `a`,
l.14051–14055, is not an object here); the constant `c = det 𝒟_M[1] / det 𝒟_M[e^{i e_0 A_χ}]`, the
data and the frame of
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external` (the exponent
`p₀` bound before the threshold on `m`, the ceiling `ē` before the external connections); the
continuity clause is not stated.
APPLICATION of that statement at the print's external scalar family `𝔓_i` (`𝔓_0 = 0`,
l.13521–13524; eq:rgnl-external-scalar-map l.13542–13543; eq:interacting-P-recursion
l.17957–17962): `Extraction.accumulatedDeterminant` at the level family of the flow (polymers
`connectedPolymers (L K'_n)`, classes `X̄^L/L` read through `siteCast`, scalings `𝒞 ↦ 𝒞_L`) with
`E_n^d = chamberDeterminantTerm` at `(depthMass L m̄ K, e_n, π/e_n)`. Its premise, the
external-sum identity at every level `i < k_*`, is discharged by
`sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep`.

**The stop density along the tuned masses at an external connection and the print's external
scalar family is `c` times the iterated box density of the fine weight at the external field**
(QED3.tex 31a47c5 eq:term-iterated-density l.14140–14148 at `𝒞_* = a_{k_*}`, along the trajectory
of thm:rgfl-terminal-zero-pair l.13647–13667). -/
theorem exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_accumulated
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
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (a : ∀ i : ℕ, LatticeLink (Fin 3 → ZMod (L ^ i *
          (L * (L ^ m * chamberFlowSide L m T K i)))) (Fin 3) → ℂ)
        (aF : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      (∀ i, i < j + 1 → ∀ (h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
          L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))))
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ i *
          (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℂ),
        (∀ l, a (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l) =
          C' l) →
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ i)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) ∧
          a i = (connectionScale L (L ^ i) (L ^ m * chamberFlowSide L m T K i) (C', 0)).1) →
      (∀ h : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)),
        aF = fun l ↦ a 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) →
      ∀ A ∈ chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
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
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A (a (j + 1)) =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (aF + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hm ↦ ?_
  obtain ⟨ē, hē, H⟩ := Hm
  refine ⟨ē, hē, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop j hj a aF ha
    haF A hA ↦ ?_⟩
  refine H r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop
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
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n)))))
    (fun _ _ ↦ rfl) j hj a aF (fun i hi h C' hC' ↦ ⟨(ha i hi h C' hC').1,
      (ha i hi h C' hC').2, ?_⟩) haF A hA
  have hi' : chamberFlowSide L m T K i = L * chamberFlowSide L m T K (i + 1) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos L) (i + 1 + m)) ?_
    calc L ^ (i + 1 + m) * chamberFlowSide L m T K i
        = L * L ^ i * (L ^ m * chamberFlowSide L m T K i) := by ring
      _ = L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))) := h
      _ = L ^ (i + 1 + m) * (L * chamberFlowSide L m T K (i + 1)) := by ring
  obtain rfl : C' = fun l ↦ a (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3)
      (outputSide_eq_of_eq_mul L i (L ^ m) hi')) (Equiv.refl (Fin 3)) l) :=
    funext fun l ↦ (hC' l).symm
  exact sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep ρ L m T K
    (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
      (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
    i hi' (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - i)))
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i))) rfl (a (i + 1))

/-- REDUCTION on the stop identity at external connections, named first: `S_tower`, for every
external scalar family `𝔓'` with `𝔓'_0 = 0` and every external family `a'`, `a'_F` with the
hypotheses of `exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external`, at
every `A ∈ Dom_{k_*}` the terminal density of level `k_*` with the stop activity `E_s`, the terminal
vacuum `v_*` and the terminal mass `m_*` at `(A, a'_{k_*})` is `c` times the tower fine density from
the initial pair `(m_t, ε^v)` at the external field `a'_F + A_χ` (QED3.tex 31a47c5 thm:term-density,
eq:term-iterated-density l.14140–14148 at `𝒞_* = a^{[k]}`). THE STATEMENT THAT FOLLOWS THIS ONE,
with the stop given by its tower identity: `E_s`, `v_*`, `m_*`, `m_t`, `ε^v` are binders in the
place of the pair activity along the tuned masses, the terminal vacuum `0`, the terminal mass `0`
and the tuned initial pair `chamberTunedFlowPair`; the hypotheses that only the tuning of that
statement reads (`c` with `(c + 2) e_*^ε ≤ (1 - L^{-ε/2})/16` and `61 c_X K_pol ≤ c`, `15 ≤ v_K`, `1
≤ p₀`, the window of `κ_d`, `1 - ε < α`, `ρ < 1` and `0 < ρ`, the reflection eigenbasis) are not
hypotheses here (`1 ≤ v_K` is), and the statement is at every `m`. No proof reads the terminal mass
or vacuum: it holds at `m_* ≠ 0`, as at the print's reference stop (eq:rgfl-reference-terminal-input
l.13807–13812). The statement that follows is its instance at the tuned flow. Proof: that of the
statement that follows, with the twin
`exists_chargeCeiling_stopDensity_twist_eq_mul_tower_of_stopTower` in the place of the tuned-flow
statement it applies. -/
theorem exists_chargeCeiling_stopDensity_twist_eq_mul_tower_of_accumulated_of_stopTower
    (ρ : ℝ) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ p0 : ℝ, ∀ m : ℕ, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (Es : chamberFlowPairSpace L m T K vK ε α κd (j + 1)) (vstop mstop : ℂ) (mt εv : ℝ),
      (∀ 𝔓' : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ X C, 𝔓' 0 X C = 0) →
      ∀ (a' : ∀ i : ℕ, LatticeLink (Fin 3 → ZMod (L ^ i *
          (L * (L ^ m * chamberFlowSide L m T K i)))) (Fin 3) → ℂ)
        (aF' : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      (∀ i, i < j + 1 → ∀ (h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
          L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))))
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ i *
          (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℂ),
        (∀ l, a' (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l) =
          C' l) →
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ i)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) ∧
          a' i = (connectionScale L (L ^ i) (L ^ m * chamberFlowSide L m T K i) (C', 0)).1 ∧
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (i + 1)),
              𝔓' (i + 1) X (a' (i + 1)) =
            ∑ X ∈ connectedPolymers (chamberFlowSide L m T K i),
              chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K i) i (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - i)))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i)))
                (connectedPolymers (L * chamberFlowSide L m T K i)) (𝔓' i) X C') →
      (∀ h : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)),
        aF' = fun l ↦ a' 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) →
      ∀ A ∈ chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) vstop mstop
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓' (j + 1))
          (extendFamily _ Es.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A (a' (j + 1)) =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          εv
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          mt
          (aF' + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A)) →
      ∀ (a : ∀ i : ℕ, LatticeLink (Fin 3 → ZMod (L ^ i *
          (L * (L ^ m * chamberFlowSide L m T K i)))) (Fin 3) → ℂ)
        (aF : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      (∀ i, i < j + 1 → ∀ (h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
          L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))))
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ i *
          (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℂ),
        (∀ l, a (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l) =
          C' l) →
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ i)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) ∧
          a i = (connectionScale L (L ^ i) (L ^ m * chamberFlowSide L m T K i) (C', 0)).1) →
      (∀ h : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)),
        aF = fun l ↦ a 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) vstop mstop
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
          (extendFamily _ Es.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) (a (j + 1)) =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          εv
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          mt
          (aF + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd ε hε hεbar p0 m p
  obtain ⟨ē, hē, H⟩ :=
    exists_chargeCeiling_stopDensity_twist_eq_mul_tower_of_stopTower
      ρ L hL hα0 hα1 bE hLfl κd ε hε hεbar p0 m p
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj Es vstop mstop mt εv
    HS a aF ha haF P hP0 hPle θ A hA hA0 ↦ ?_⟩
  refine H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop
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
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n)))))
    (fun _ _ ↦ rfl) j hj Es vstop mstop mt εv HS a aF (fun i hi h C' hC' ↦ ⟨(ha i hi h C' hC').1,
      (ha i hi h C' hC').2, ?_⟩) haF P hP0 hPle θ A hA hA0
  have hi' : chamberFlowSide L m T K i = L * chamberFlowSide L m T K (i + 1) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos L) (i + 1 + m)) ?_
    calc L ^ (i + 1 + m) * chamberFlowSide L m T K i
        = L * L ^ i * (L ^ m * chamberFlowSide L m T K i) := by ring
      _ = L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))) := h
      _ = L ^ (i + 1 + m) * (L * chamberFlowSide L m T K (i + 1)) := by ring
  obtain rfl : C' = fun l ↦ a (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3)
      (outputSide_eq_of_eq_mul L i (L ^ m) hi')) (Equiv.refl (Fin 3)) l) :=
    funext fun l ↦ (hC' l).symm
  exact sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep ρ L m T K
    (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
      (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
    i hi' (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - i)))
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i))) rfl (a (i + 1))

/-- WEAKER THAN THE PRINT, said first: the external connections are a family `a_i` on the native
tori with, for `i < k_*`, the transport `𝒞'_i` of `a_{i+1}` in `𝔛_{i+1}` and `a_i = (𝒞'_i)_L` as
hypotheses, and `a_F` the reading of `a_0` on the top torus (the print's sampled fine field `a`,
l.14051–14055, is not an object here); the constant `c = det 𝒟_M[1] / det 𝒟_M[e^{i e_0 A_χ}]`, the
data and the frame of
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_of_external` (one charge
ceiling for each `m` and `p`, chosen before the external connections); the continuity clause is
not stated.
APPLICATION of that statement at the print's external scalar family `𝔓_i` (`𝔓_0 = 0`,
l.13521–13524; eq:rgnl-external-scalar-map l.13542–13543; eq:interacting-P-recursion
l.17957–17962): `Extraction.accumulatedDeterminant` at the level family of the flow (polymers
`connectedPolymers (L K'_n)`, classes `X̄^L/L` read through `siteCast`, scalings `𝒞 ↦ 𝒞_L`) with
`E_n^d = chamberDeterminantTerm` at `(depthMass L m̄ K, e_n, π/e_n)`. Its premise, the
external-sum identity at every level `i < k_*`, is discharged by
`sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep`.

**The stop density at `(A^g + c_θ, a_{k_*})` along the tuned masses and the print's external
scalar family is `c` times the iterated box density of the fine weight at the external field, read
at `A + c_θ`** (QED3.tex 31a47c5 prop:term-remainder l.14961–14971, the density of its premise
l.14866–14870, at the external connection of l.14051–14055; eq:term-iterated-density
l.14140–14148; the gauge clause l.14151–14152).
Lean proof: the instance at the tuned flow of the statement above (the same at a stop
given by its tower identity), its premise by
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_of_accumulated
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
      ∀ (a : ∀ i : ℕ, LatticeLink (Fin 3 → ZMod (L ^ i *
          (L * (L ^ m * chamberFlowSide L m T K i)))) (Fin 3) → ℂ)
        (aF : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      (∀ i, i < j + 1 → ∀ (h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
          L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))))
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ i *
          (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℂ),
        (∀ l, a (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l) =
          C' l) →
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ i)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) ∧
          a i = (connectionScale L (L ^ i) (L ^ m * chamberFlowSide L m T K i) (C', 0)).1) →
      (∀ h : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)),
        aF = fun l ↦ a 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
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
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) (a (j + 1)) =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (aF + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external hρ hρ1
    L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hb ↦ ?_
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := Hb
  obtain ⟨ē₂, hē₂, H2⟩ :=
    exists_chargeCeiling_stopDensity_twist_eq_mul_tower_of_accumulated_of_stopTower
      ρ L hL hα0 hα1 bE hLfl κd ε hε hεbar p0 m p
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop j hj ↦ ?_⟩
  exact H2 r T K vK mbar (by linarith) hr hscale h31 hT hK hmbar (hstop.trans (min_le_right _ _))
    j hj _ 0 0 _ _ fun 𝔓' h𝔓' ↦ H1 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0
      hmbar (hstop.trans (min_le_left _ _)) 𝔓' h𝔓' j hj

/-- info:
'AbelianGauge.exists_chargeCeiling_stopDensity_twist_eq_mul_tower_of_accumulated_of_stopTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_stopDensity_twist_eq_mul_tower_of_accumulated_of_stopTower


end AbelianGauge
