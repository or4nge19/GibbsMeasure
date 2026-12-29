/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldJoinTheta
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopKernelRowsOneCellLogLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTreeLogRowsLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLogPackageLeafData

/-!
# The premise `hroot` of the probe-ball leaf reduction from the logarithm package of the stop

QED3.tex 31a47c5 eq:transfer-terminal-input l.19808–19816 from eq:interacting-Theta-bound
l.19335–19345, at the leaf's data, for `ρ < 1`: the premise `hroot` of
`exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall` from the smoothness with
compact support of the admitted probes and ONE named premise of the join, `N5` (the logarithm of
the terminal ratio on `Ω_sf`, its tree representation, measurability and the bound on the torus
`|t_c| = r_t`; compact form, the right-hand side of `stopLog_package_iff_compact`). The other three
named premises of the join are theorems at the leaf's data and enter through the `.1` of their
conversions (`ReferenceStopFieldJoinPremises`):

* `N1`: `stopKernelRows_oneCellLog_of_contDiff` (`StopKernelRowsOneCellLogLeafData`);
* `N3`: `stopLegRows_leafData` (`StopLegRowsLeafData`);
* `N4`: `stopTreeLogRows_leafData` (`StopTreeLogRowsLeafData`), its premise `hQ` the first row of
  `N1`, projected under the binders.

`N5` is a theorem at the leaf's data as well, `stopLog_package_of_contDiff`
(`StopLogPackageLeafData`), in its `let` form; it enters through the `.1` of
`stopLog_package_iff_compact`. Four statements:

* `AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage`: the reduction.
* `AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_contDiff`: `hroot` from the
  smoothness with compact support of the admitted probes alone, for `0 < ρ < 1` (the print's
  range, l.516), a theorem.
* `AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage_witness`: the
  hypotheses of both other than `N5` together at a leaf probe.
* `AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_contDiff_witness`: the non-vacuity
  guard of the theorem (every antecedent together at a nonzero probe, at every reference mass).

## References

* QED3.tex 31a47c5: l.19335–19345, l.19808–19816.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCochain EuclideanSpace
open scoped Real ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

open Classical in
/-- WEAKER THAN THE PRINT, said first: a REDUCTION to ONE named premise `N5`, NOT the source
statement (below). RANGE: `0 < ρ < 1` is the print's range (QED3.tex 31a47c5 l.516), not a
weakening; it is narrower only than the carrier lemma
`referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le`,
which allows `ρ ≤ 1` (the leaf `exists_commonPair_referenceWick_le` and its reduction
`exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall` have `ρ < 1`).
HYPOTHESIS, said first: `hβ`, every admitted probe is smooth with compact support (the leaf's
probe class). **The premise `hroot` of the probe-ball leaf reduction from the logarithm package
of the stop** (QED3.tex 31a47c5 eq:transfer-terminal-input l.19808–19816 from
eq:interacting-Theta-bound l.19335–19345), a REDUCTION to ONE named premise, NOT the source
statement: `N5`, the right-hand side (compact form) of `stopLog_package_iff_compact` (owner
QED-GEOM). The other three named premises of the join are THEOREMS here: `N1` is
`stopKernelRows_oneCellLog_of_contDiff`, `N3` is `stopLegRows_leafData` (at `ρ ≤ 1`), `N4` is
`stopTreeLogRows_leafData` with its premise `hQ` the first row of `N1` (the same theorem,
projected under the binders); each enters through the `.1` of its conversion
(`stopKernelRows_oneCellLog_iff_compact`, `stopLegRows_iff_compact`,
`stopTreeLog_rows_iff_compact`), and each receives the smoothness half of `hβ`. CONCLUSION: the
premise `hroot` of `exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall`, token for
token. Proof: `referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises` at these three
dischargers and `N5`. JOINT WITNESS:
`referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage_witness` for `hρ`, `hρ1`, `hβ`
together. `N5` is a THEOREM, `stopLog_package_of_contDiff` (StopLogPackageLeafData), in its
`let` form; the composition is `referenceRoot_chamberTunedPair_le_probeBall_of_contDiff`. No mass
gap is claimed. -/
theorem referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν))
    (N5 :
      ∀ᶠ _CF₀ in (atTop : Filter ℝ), ∀ᶠ _γF₀ in 𝓝[>] (0 : ℝ),
      ∀ (L : ℕ) [NeZero L] (hL : Odd L),
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
        ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
        IsReflectionEigenbasis bE →
        ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
        ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
        ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
          (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
        ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
        ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
        vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
        Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
        ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
        (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
          ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
            y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
        ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
        ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
        ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
        ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
        let rt : ℝ := tx / 4
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
        let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3)
            → ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
            (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberFlowStopDensity ρ L hL m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) mt εv k₀ A ζ
        let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ) → LatticeLink
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ := fun θ A ↦ A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦
            θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
            ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ
            bE mbar ((9 : ℕ) : ℝ) 2).1 i).1
        let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
        let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
            (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) → ExteriorAlgebra ℂ
            (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := fun x X u ↦ localInteraction
            (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1))
            y.1) (fun b : ChamberSite (L ^ (k₀ + 1) * (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun b : ChamberSite (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
            (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
            (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦ x.1 l.dir /
            (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
            ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ ∑ u' : ↥F, u u'
            * (ĉ u' l : ℂ))) X
        let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦
            chamberStopTreeLog ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x (connectedPolymers (L * chamberFlowSide L m Tr K k)) (E x) t
        let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K k),
            chamberFlowAccumulatedDeterminant ρ L m Tr K (depthMass L mbar K) q αχ k X
            (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))
        ∃ G : (↥F → ℂ) → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ,
            (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi
                (fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi), ∀ A ∈ terminalSmall (Fin 3)
                (L * (L ^ m * chamberFlowSide L m Tr K k)) pt, Ystop (P θ A)
                (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = Ystop (P θ A)
                (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t (θ, A))) ∧
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t + W x t - W x 0) ∧
            (∀ t, Measurable fun x ↦ G t x) ∧
            ∃ Bt : ℝ,
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t x)‖ ≤ Bt)) :
    ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∃ Cref eθ : ℝ, 0 < eθ ∧ ∀ e : ℝ, 0 < e → e ≤ eθ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) := by
  have hβ' : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) := fun p hp μ ν ↦ (hβ p hp μ ν).1
  have H1 := stopKernelRows_oneCellLog_of_contDiff hρ hρ1 adm β hβ'
  refine referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises hρ hρ1 adm β hβ
    ((stopKernelRows_oneCellLog_iff_compact adm β).1 H1)
    ((stopLegRows_iff_compact adm β).1 (stopLegRows_leafData hρ hρ1.le adm β hβ'))
    ((stopTreeLog_rows_iff_compact adm β).1 (stopTreeLogRows_leafData hρ hρ1 adm β hβ' ?_)) N5
  refine H1.mono fun CF₀ h1 ↦ h1.mono fun γF₀ h1 ↦ ?_
  intro L _ hL hLfl κb _ bE hbE
  refine (h1 L hL hLfl bE hbE).mono fun m h1 ↦ ?_
  intro mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2
  refine (h1 mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2).elim fun eΘ h1 ↦
    ⟨eΘ, h1.1, fun e he heΘ vK Tr ℓ _ hvK hTr hℓ ↦ ?_⟩
  refine (h1.2 e he heΘ vK Tr ℓ hvK hTr hℓ).elim fun NΘ h1 ↦
    ⟨NΘ, fun N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ ↦ ?_⟩
  exact (h1 N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ).1

open Classical in
/-- WEAKER THAN THE PRINT, said first: the constants of the conclusion are existential: `C_ref`
and the charge ceiling `e_θ` (after the scale `L`, the basis, the block exponent, the reference
mass, the probe and its support ball) and the mesh cutoff `N_θ` (after the charge and the scales
`T`, `ℓ`). The print's thm:interacting-reference-error gives `C_ref = 3·10⁵ C_b⁴ h^{1/8}` for
`Θ₄` and `3·10⁴ C_b⁴ h^{1/8}` for `(1 + |c₂|) Θ₂`, with `C_b = 1 + √h C_β` (QED3.tex 31a47c5
eq:interacting-final-terminal-error l.19347–19352, eq:interacting-mark-radii l.17921), and the
threshold `N_ref(e) = max{0, 3 - log_L h}` (eq:rgfl-reference-threshold l.13479–13482); `e_θ` is
not computed. BINDERS the conclusion depends on: the four generator-order families, the instance
binders (linear orders on `ActivityLeg a b (Fin 2 ⊕ Fin 2)`,
`FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c)`, `(Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2)` and
`ChamberSite c × (Fin 2 ⊕ Fin 2)`), which `chamberTunedPair` reads; the conclusion is stated at
every choice of them (order-independence of the pair is not stated). RANGE: `0 < ρ < 1` is the
print's range (l.516), not a weakening; it is narrower only than the carrier lemma
`referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le`,
which allows `ρ ≤ 1`. HYPOTHESIS, said first: `hβ`, every admitted probe is smooth with compact
support (the leaf's probe class); besides `hρ`, `hρ1`, `hβ` and the four order families there is
no hypothesis (the data `P`, `adm`, `β` are binders). **The premise `hroot` of the probe-ball leaf
reduction at the leaf's data** (QED3.tex 31a47c5 eq:transfer-terminal-input l.19808–19816 from
eq:interacting-Theta-bound l.19335–19345), a THEOREM. CONCLUSION: the premise `hroot` of
`exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall`, token for token (the
conclusion of `referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage`). The four named
premises of the join are theorems at the leaf's data, each entering through the `.1` of its
conversion and each receiving the smoothness half of `hβ`: `N1` is
`stopKernelRows_oneCellLog_of_contDiff`, `N3` is `stopLegRows_leafData` (at `ρ ≤ 1`), `N4` is
`stopTreeLogRows_leafData` (its premise `hQ` the first row of `N1`), `N5` is
`stopLog_package_of_contDiff` through `stopLog_package_iff_compact`. The dischargers' own
weaker-than-print items (said first in their docstrings; for `N5` the twist on the box of `Ω_sf`,
the covariance at `μ₋ = L^{-3}`, `P5` a premise of the frame) are properties of those premises of
the Lean frame; they add no hypothesis here. Proof:
`referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage` at that `N5`. JOINT WITNESS:
`referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage_witness` meets `hρ`, `hρ1` and `hβ`
together at a nonzero probe; none of them depends on the regime (the regime rows are discharged
inside the dischargers). NON-VACUITY:
`referenceRoot_chamberTunedPair_le_probeBall_of_contDiff_witness`, every antecedent together at a
nonzero probe, at every choice of the order families and every reference mass, with the conclusion
delivered. No mass gap is claimed. -/
theorem referenceRoot_chamberTunedPair_le_probeBall_of_contDiff {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν)) :
    ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∃ Cref eθ : ℝ, 0 < eθ ∧ ∀ e : ℝ, 0 < e → e ≤ eθ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) :=
  referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage hρ hρ1 adm β hβ
    ((stopLog_package_iff_compact adm β).1
      (stopLog_package_of_contDiff hρ hρ1 adm β fun p hp μ ν ↦ (hβ p hp μ ν).1))

/-- **`referenceRoot_chamberTunedPair_le_probeBall_of_contDiff` is not vacuous, at any reference
mass**, a WITNESS, NOT a source statement (the theorem's non-vacuity guard). At every choice of the
four generator-order families (the instance binders, read by `chamberTunedPair` in the theorem's
conclusion) there are a Wilson parameter `0 < ρ < 1`, a probe class `Unit` whose one probe is
admitted, smooth with compact support and nonzero (`β_{01}(0) = 1`), an odd scale `L` with the
flow condition, a reflection eigenbasis `bE`, a block exponent `m` and a support radius `r ≥ 0` of
the probe about `0`, such that at EVERY reference mass `0 < m̄ ≤ 1` there are a constant `C_ref`, a
charge `e > 0`, scales `T`, `ℓ ≠ 0` solving the theorem's scale equations, a cutoff `N` and a
lattice point `x` whose sup-norm ball of radius `r + 2` lies in `[p(η/2)/8, 7p(η/2)/8]³`
(`p = ℓ L^N`, `η = L^{-N}`), and the theorem's two bounds hold there with `C_ref`: every
antecedent of the theorem holds together with the others at this datum, at a nonzero probe, at
every reference mass, and the theorem delivers its conclusion. Proof: the datum `ρ`, `β` of
`referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises_witness`, `exists_odd_baseScale`,
`exists_isReflectionEigenbasis`, a support radius from the compactness of the supports, a block
exponent `m` in the eventual set of the theorem with `m ≥ 3` and `m ≥ ⌈6r + 16⌉ + 2`, the theorem
at `z = 0`, at its own ceiling and cutoff, `T = m + d - 1`, `ℓ = L^{T+k-1}`, and the placement of
`exists_latticePoint_cellFit_and_admitted`. Provenance: compiled first by the review RV285 (ruling
511, scratch `rv285_final_nonvacuous_every_mass`); here its support radius is the carrier's
compactness argument and its placement the carrier's `exists_latticePoint_cellFit_and_admitted`.
No mass gap is claimed. -/
theorem referenceRoot_chamberTunedPair_le_probeBall_of_contDiff_witness
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ (ρ : ℝ) (β : Unit → Fin 3 → Fin 3 → ProbeSpace → ℝ) (L m : ℕ) (r : ℝ) (_ : NeZero L)
      (bE : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
        (blockAxialKernel (Fin 3) L)),
      0 < ρ ∧ ρ < 1 ∧
      (∀ p, (fun _ : Unit ↦ True) p → ∀ μ ν,
        ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν)) ∧
      β () 0 1 0 = 1 ∧ Odd L ∧
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
      IsReflectionEigenbasis bE ∧ (∀ μ ν y, β () μ ν y ≠ 0 → ‖y - 0‖ ≤ r) ∧ 0 ≤ r ∧
      ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 →
      ∃ (Cref e : ℝ) (Tr ℓ N : ℕ) (x : ProbeLattice) (_ : NeZero ℓ), 0 < e ∧
      Tr + 1 = m + depthSizeExp L 2
        (-Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ))) 0 ∧
      L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) ∧
      (∀ y : ProbeSpace, ‖y - (0 + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) ∧
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β ()) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β ()) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β ()) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β ()) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β ()) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) := by
  have hscale : ∀ L m d k : ℕ, 2 ≤ L → 3 ≤ m →
      ∃ Tr ℓ : ℕ, Tr + 1 = m + d ∧ L * ℓ = L ^ (Tr + k) ∧ ℓ ≠ 0 ∧ m - 2 ≤ ℓ := by
    intro L m d k hL hm
    refine ⟨m + d - 1, L ^ (m + d - 1 + k - 1), by omega, ?_, pow_ne_zero _ (by omega), ?_⟩
    · rw [← pow_succ']
      congr 1
      omega
    · calc m - 2 ≤ m + d - 1 + k - 1 := by omega
        _ ≤ L ^ (m + d - 1 + k - 1) := (Nat.lt_pow_self (by omega : 1 < L)).le
  obtain ⟨ρ, β, hρ, hρ1, hβ, hβ1⟩ :=
    referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises_witness
  obtain ⟨L, hLo, hL5, -, hfl, -, -⟩ :=
    exists_odd_baseScale (κ := 7 * orderedKappaZero + 7) le_rfl
  have : NeZero L := ⟨by omega⟩
  have hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 := by
    have hf : orderedFluctuationConstant * (L : ℝ) ^ ((-3 / 8 : ℝ) + 6 * orderedEpsilon) ≤
        1 / 16 := hfl
    rw [show (-3 / 8 : ℝ) + 6 * orderedEpsilon = -(3 / 8 : ℝ) + 6 / 200 by
      unfold orderedEpsilon; norm_num, orderedFluctuationConstant_eq_sizeConst_mul_count₀] at hf
    exact hf
  obtain ⟨bE, hbE⟩ : ∃ bE : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L)))
      ℝ (blockAxialKernel (Fin 3) L), IsReflectionEigenbasis bE :=
    exists_isReflectionEigenbasis hLo
  have hK : IsCompact (⋃ μ, ⋃ ν, tsupport (β () μ ν)) :=
    isCompact_iUnion fun μ ↦ isCompact_iUnion fun ν ↦ (hβ () trivial μ ν).2.isCompact
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall 0
  have hr : ∀ μ ν y, β () μ ν y ≠ 0 → ‖y - 0‖ ≤ max r₀ 0 := fun μ ν y hy ↦ by
    have hy' := hr₀ (Set.mem_iUnion₂.2 ⟨μ, ν, subset_tsupport _ hy⟩)
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    rw [sub_zero]
    exact hy'.trans (le_max_left _ _)
  obtain ⟨m, ⟨hm, hm3⟩, hmr⟩ :=
    (((referenceRoot_chamberTunedPair_le_probeBall_of_contDiff hρ hρ1 (fun _ : Unit ↦ True) β hβ
      L hLo hLfl bE hbE).and (eventually_ge_atTop 3)).and
      (eventually_ge_atTop (⌈6 * max r₀ 0 + 16⌉₊ + 2))).exists
  refine ⟨ρ, β, L, m, max r₀ 0, inferInstance, bE, hρ, hρ1, hβ, hβ1, hLo, hLfl, hbE, hr,
    le_max_right _ _, fun mbar hmb hmb1 ↦ ?_⟩
  obtain ⟨Cref, eθ, heθ, HR⟩ := hm mbar hmb hmb1 () trivial 0 (max r₀ 0) hr (le_max_right _ _)
  obtain ⟨Tr, ℓ, hTr, hℓ, hℓ0, hmℓ⟩ := hscale L m
    (depthSizeExp L 2 (-Real.log (eθ * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ))) 0)
    (Int.log L mbar⁻¹).toNat (by omega) hm3
  have : NeZero ℓ := ⟨hℓ0⟩
  obtain ⟨Nθ, HN⟩ := HR eθ heθ le_rfl _ Tr ℓ rfl hTr hℓ
  have hℓr : 6 * max r₀ 0 + 16 ≤ (ℓ : ℝ) := by
    have h1 : (⌈6 * max r₀ 0 + 16⌉₊ : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈6 * max r₀ 0 + 16⌉₊ ≤ m - 2)
    have h2 : ((m - 2 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hmℓ
    exact (Nat.le_ceil _).trans (h1.trans h2)
  obtain ⟨x, -, hx⟩ := exists_latticePoint_cellFit_and_admitted (L := L) (ℓ := ℓ) Nθ
    (le_max_right r₀ 0) hℓr
  exact ⟨Cref, eθ, Tr, ℓ, Nθ, x, inferInstance, heθ, hTr, hℓ, hx, HN Nθ le_rfl x hx⟩

/-- **The hypotheses of `referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage` other than
its named premise `N5` hold together at a leaf probe, with the forms its proof passes to the three
dischargers**: at the datum of `referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises_witness`
(`ρ = 1/2`, the probe class `Unit` with every probe admitted, the two-form `β_{01} = φ = -β_{10}`
of the smooth bump `φ` at `0`, `β_{01}(0) = 1`): `0 < ρ`, `ρ < 1`, `ρ ≤ 1`
(`stopLegRows_leafData`), every admitted probe smooth with compact support (`hβ`) and smooth (the
dischargers' `hβ`). These are also exactly the hypotheses of
`referenceRoot_chamberTunedPair_le_probeBall_of_contDiff` (`hρ`, `hρ1`, `hβ`) and the forms its
proof passes to the four dischargers (the smoothness half to `stopLog_package_of_contDiff`): this
is its joint witness. -/
theorem referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage_witness :
    ∃ (ρ : ℝ) (β : Unit → Fin 3 → Fin 3 → ProbeSpace → ℝ), 0 < ρ ∧ ρ < 1 ∧ ρ ≤ 1 ∧
      (∀ p, (fun _ : Unit ↦ True) p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν)) ∧
      (∀ p, (fun _ : Unit ↦ True) p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν)) ∧ β () 0 1 0 = 1 :=
  referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises_witness.elim fun ρ h ↦ h.elim
    fun β h ↦ ⟨ρ, β, h.1, h.2.1, h.2.1.le, h.2.2.1, fun p hp μ ν ↦ (h.2.2.1 p hp μ ν).1, h.2.2.2⟩

end AbelianGauge

/-- info:
'AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage

/-- info:
'AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopLogPackage_witness

/-- info:
'AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_contDiff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_contDiff

/-- info:
'AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_contDiff_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_contDiff_witness
