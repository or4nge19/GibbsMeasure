/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldJoinBridges

/-!
# The rows of the reference frame at the stop, at the defined objects

QED3.tex 31a47c5: four groups of rows of the reference-root frame at the top tuned pair
(`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog`) at the leaf's
data, each stated twice: with the frame's `let` bodies (the density `Ystop`, the leg map `Hf`, the
kernel difference `Kc`, the probe sets, the tree logarithm `W` of the step-interaction form and the
determinant part `D` written out) and with the defined objects of `ReferenceStopFieldObjects` and
`ReferenceStopObjects` (`chamberFlowStopDensity`, `chamberStopLegMap`, `chamberStopKernelDiff`,
`unitBlockSupport`, `torusSupNeighbourhood`, `polymerUnitNeighbourhood`, `chamberLegPosition`,
`markSeparation`, `chamberStopTreeLog`, `chamberFlowAccumulatedDeterminant`). The two statements of
each group are equivalent, a THEOREM: definitional for the first two groups, and through
`chamberStopTreeLog_connectedPolymers_eq_stepInteraction` for the tree logarithm in the last two.
Neither statement is proved here; each is a premise of the join, and a proof of either form gives
the other.

* `AbelianGauge.stopKernelRows_oneCellLog_iff_compact`: the barred kernel rows of the stop at radius
  `t_x` and the one-cell logarithms of the stop density (l.17382-17384, l.17438-17442,
  l.17471-17488, eq:interacting-terminal-input l.17409-17422, prop:interacting-one-cell
  l.18185-18216).
* `AbelianGauge.stopLegRows_iff_compact`: the leg rows and the row majorants of the leg map
  (l.17494-17503, l.17543-17551, l.17620-17629, l.17645-17660).
* `AbelianGauge.stopTreeLog_rows_iff_compact`: the analyticity of the tree logarithm and its mixed
  second derivative (eq:interacting-tree-interaction l.18499-18508, prop:interacting-tree-log
  l.18792-18809).
* `AbelianGauge.stopLog_package_iff_compact`: the logarithm of the terminal ratio on `Ω_sf`, its
  tree representation, measurability and a bound on the torus `|t_c| = r_t` (prop:interacting-factor
  l.18101-18106, eq:interacting-logarithm l.18142, l.18991-18995).

## References

* QED3.tex 31a47c5: l.17382-17384, l.17409-17422, l.17438-17442, l.17471-17503, l.17543-17551,
  l.17620-17629, l.17645-17660, l.18101-18106, l.18142, l.18185-18216, l.18499-18508,
  l.18792-18809, l.18991-18995.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCochain EuclideanSpace
open scoped Real ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

open Classical in
/-- **The kernel rows and one-cell logarithms of the stop at the defined objects** (QED3.tex
31a47c5 l.17382-17384, l.17409-17422, l.17438-17442, l.17471-17488, l.18185-18216), a THEOREM: the
statement with the frame's `let` bodies of the stop density `Ystop`, the probe sets `Q` and the
barred kernel difference `Kc` (the tree-root bound of the kernel at radius `t_x`, the two mark
derivatives of the kernel with their row supports and row bounds, the one-cell logarithms `g` of
the stop density at every field of `Ω_sf`) is the statement at `chamberFlowStopDensity`,
`unitBlockSupport` and `chamberStopKernelDiff` at the frame's twist
`c_θ(θ)_μ = θ_μ / (e^{-v̂_{K-k}} N')`. Proof: definitional (`Iff.rfl`). Neither side is claimed. -/
theorem stopKernelRows_oneCellLog_iff_compact {ρ : ℝ}
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    (∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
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
      let txp : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ)
      let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
          (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
      let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
      let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
      let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) →
          ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberTerminalDensity ρ
          ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) (399 / 400)
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          (chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
          ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt εv (k₀ + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt (k₀ + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m Tr K (k₀ + 1)))
          (accumulatedDeterminant (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K n))
          (A := fun n ↦ LatticeLink (Fin 3 → ZMod (L ^ n *
          (L * (L ^ m * chamberFlowSide L m Tr K n)))) (Fin 3) → ℂ)
          (fun n ↦ connectedPolymers (L * chamberFlowSide L m Tr K n))
          (fun n Y ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1) then
          (Y.image (torusCoarse L (chamberFlowSide L m Tr K n))).map (siteCast h).toEmbedding else
          ∅) (fun n Cn ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1)
          then (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m Tr K n)
          ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ n *
          (L ^ m * chamberFlowSide L m Tr K n))) (Fin 3) ↦ Cn
          (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
          (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun n ↦ chamberDeterminantTerm ρ L (L ^ m)
          (chamberFlowSide L m Tr K n) n (depthMass L mbar K)
          (Real.exp (-depthLogCharge L vK (K - n))) (fun _ ↦ Real.pi / Real.exp
          (-depthLogCharge L vK (K - n)))) (k₀ + 1)) (extendFamily _
          (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
          ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (fun n ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt n).1)
          (k₀ + 1)).1.1) (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A ζ
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
      let γF : ℝ := γF₀ / 2
      let M : ℝ := ((L ^ m : ℕ) : ℝ)
      let CH : ℝ := legDerivConst M CFc
      let CK : ℝ := 226 * responseScaleConst CFc γF ^ 2
      let C₁ : ℝ := 226 * CFc ^ 2
      let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
      let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
      let M₁ : ℝ := 3 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon)
      let εc : ℝ := √h * Cβ
      let εc' : ℝ := √h * Cβ
      let eV : ℝ := q (k₀ + 1)
      let εV : ℝ := orderedEpsilon
      let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
      let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦ (ofLex j).1.1
      let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
          (ZMod.torusSupDist y y' : ℝ)
      let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℕ := fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
      let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
          ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K
          k))))).filter fun y ↦ ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)))
      let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
      let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℂ := fun x t j j' ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c,
          t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) +
          chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))) (ofLex j).1 (ofLex j').1
          else 0
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx) → ExteriorAlgebra.treeRootNorm bN h_G
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
          (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV ^
          (2 * εV)) ∧
      (∃ (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℂ)
          (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
              2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
              ×ₗ Fin 2) → ℂ)
          (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset
              (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
              2))
          (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
              ×ₗ Fin 2)),
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'),
              ∀ j j', HasDerivAt (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j')
              (A₁f x c (Function.update t c' w) j j') (t c)) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j',
              HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j')
              (t c')) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0 →
              j ∈ Jr₁ x c t) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₂f x c
              c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
              (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
              (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter
              (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
              (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y, ∑ j ∈ univ.filter
              (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
              (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈
              univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z ∈
              Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
              (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp
              (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp
              (-(γF * dY x z y'))))) ∧
      ∃ g : ↥F → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ → ℂ,
          (∀ x ∈ Ωsf, ∀ c, ContinuousOn (g c x) (Metric.ball 0 txp)) ∧
          (∀ x ∈ Ωsf, ∀ c, Set.EqOn (Complex.exp ∘ g c x)
              (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (Pi.single c s : ↥F → ℂ) u *
              (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)))
              (Metric.ball 0 txp)) ∧
          (∀ x ∈ Ωsf, ∀ c, g c x 0 = 0) ∧
          (∀ x ∈ Ωsf, ∀ c, ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s -
              (chamberStopFreeLog ρ L m Tr K k (depthMass L mbar K) q αχ (ĉ 0)) s‖ ≤ M₁)) ↔
    ∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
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
      let txp : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ)
      let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
          (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
      let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
      let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
      let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) →
          ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberFlowStopDensity ρ L hL m Tr K vK orderedEpsilon
          (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) mt εv k₀ A ζ
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
      let γF : ℝ := γF₀ / 2
      let M : ℝ := ((L ^ m : ℕ) : ℝ)
      let CH : ℝ := legDerivConst M CFc
      let CK : ℝ := 226 * responseScaleConst CFc γF ^ 2
      let C₁ : ℝ := 226 * CFc ^ 2
      let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
      let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
      let M₁ : ℝ := 3 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon)
      let εc : ℝ := √h * Cβ
      let εc' : ℝ := √h * Cβ
      let eV : ℝ := q (k₀ + 1)
      let εV : ℝ := orderedEpsilon
      let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
      let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦ (ofLex j).1.1
      let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
          (ZMod.torusSupDist y y' : ℝ)
      let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℕ := fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
      let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
          unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
      let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
      let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℂ := fun x t j j' ↦ chamberStopKernelDiff ρ L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
          (αχ k) (fun c : ↥F ↦ ĉ c) cθ x t j j'
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx) → ExteriorAlgebra.treeRootNorm bN h_G
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
          (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV ^
          (2 * εV)) ∧
      (∃ (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℂ)
          (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
              2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
              ×ₗ Fin 2) → ℂ)
          (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset
              (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
              2))
          (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
              ×ₗ Fin 2)),
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'),
              ∀ j j', HasDerivAt (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j')
              (A₁f x c (Function.update t c' w) j j') (t c)) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j',
              HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j')
              (t c')) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0 →
              j ∈ Jr₁ x c t) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₂f x c
              c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
              (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
              (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter
              (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
              (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y, ∑ j ∈ univ.filter
              (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
              (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈
              univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z ∈
              Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
              (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp
              (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp
              (-(γF * dY x z y'))))) ∧
      ∃ g : ↥F → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ → ℂ,
          (∀ x ∈ Ωsf, ∀ c, ContinuousOn (g c x) (Metric.ball 0 txp)) ∧
          (∀ x ∈ Ωsf, ∀ c, Set.EqOn (Complex.exp ∘ g c x)
              (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (Pi.single c s : ↥F → ℂ) u *
              (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)))
              (Metric.ball 0 txp)) ∧
          (∀ x ∈ Ωsf, ∀ c, g c x 0 = 0) ∧
          (∀ x ∈ Ωsf, ∀ c, ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s -
              (chamberStopFreeLog ρ L m Tr K k (depthMass L mbar K) q αχ (ĉ 0)) s‖ ≤ M₁) :=
  Iff.rfl

open Classical in
/-- **The leg rows of the stop at the defined objects** (QED3.tex 31a47c5 l.17494-17503,
l.17543-17551, l.17620-17629, l.17645-17660), a THEOREM: the statement with the frame's `let`
bodies of the leg map `Hf`, the probe sets `Q`, `P^+` and `X^+` and the positions `pos` (the leg
rows at the polymers and, for every pair of mark derivatives `gF`, `GF` of the leg map, the three
row majorants) is the statement at `chamberStopLegMap`, `unitBlockSupport`,
`torusSupNeighbourhood`, `polymerUnitNeighbourhood` and `chamberLegPosition`. Proof: definitional
(`Iff.rfl`). Neither side is claimed. -/
theorem stopLegRows_iff_compact {ρ : ℝ}
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    (∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
    ∀ (L : ℕ) [NeZero L], Odd L →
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
      let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
          (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
      let γF : ℝ := γF₀ / 2
      let M : ℝ := ((L ^ m : ℕ) : ℝ)
      let hLc : ℝ := 6 * responseScaleConst CFc γF
      let CH : ℝ := legDerivConst M CFc
      let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
      let εc : ℝ := √h * Cβ
      let εc' : ℝ := √h * Cβ
      let bM := Pi.basisFun ℂ (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
      let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
      let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) :=
          fun _ ↦ connectedPolymers (L * chamberFlowSide L m Tr K k)
      let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦ (ofLex j).1.1
      let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
          (ZMod.torusSupDist y y' : ℝ)
      let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
          ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K
          k))))).filter fun y ↦ ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)))
      let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
      let Pz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun x c ↦
          (univ : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))).filter fun y ↦
          ∃ b ∈ Qz x c, ZMod.torusSupDist y b ≤ L ^ m + 1
      let Xp : (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun X ↦
          (univ : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))).filter fun y ↦
          ∃ y', cubeIndex (L ^ m) (L * chamberFlowSide L m Tr K k) y' ∈ X ∧ ZMod.torusSupDist y y'
          ≤ 1
      let eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → ℕ := fun x X j ↦ ZMod.setTorusSupDist {π' x j} (Xp X)
      let pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → Fin 2 → (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ i o ↦ (ofLex i).1.elim
          (fun a ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl a.1.1)) fun r ↦ if ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k then
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl r.1.1.1.1) else if o = 0 then torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl r.1.1.1.1) else torusBlockIndex
          (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl r.1.1.2.1)
      let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
          fun x t ↦ ExteriorAlgebra.pairMap (evalMatrix
          (meanFieldC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c,
          t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))
          (chamberPairQuotient L k (L ^ k * L ^ m) (q k) (399 / 400)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c,
          t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))
          (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
          (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))
          (chamberPairQuotient L k (L ^ k * L ^ m) (q k) (399 / 400)
          (-(chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑
          c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))))
      let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
          (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → Finset
          (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
          (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) := fun _ X ↦ univ.filter fun g ↦ g ∈
          activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).compLeft (Fin 3))
          (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∑ j, ‖bN.repr
          (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) ∧
          (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j,
              ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp
              (-(γF / 4 * eX x X j)) * hLc) ∧
      ∀ (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ((ActivityLeg
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
          (GF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'),
              ∀ i j, HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update (Function.update t c' w) c
              z) (bM i)) j) (bN.repr (gF x c (Function.update t c' w) (bM i)) j) (t c)) →
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt
              (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j)
              (bN.repr (gF x c t (bM i)) j) (t c)) →
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt
              (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
              (bN.repr (GF x c c' t (bM i)) j) (t c')) →
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀
              y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc
              * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
              (-(γF * dY x z y'))) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀
              y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc'
              * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
              (-(γF * dY x z y'))) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈
              supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
              (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c',
              (Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp
              (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp
              (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y'))))) ↔
    ∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
    ∀ (L : ℕ) [NeZero L], Odd L →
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
      let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
          (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
      let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
      let γF : ℝ := γF₀ / 2
      let M : ℝ := ((L ^ m : ℕ) : ℝ)
      let hLc : ℝ := 6 * responseScaleConst CFc γF
      let CH : ℝ := legDerivConst M CFc
      let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
      let εc : ℝ := √h * Cβ
      let εc' : ℝ := √h * Cβ
      let bM := Pi.basisFun ℂ (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
      let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
      let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) :=
          fun _ ↦ connectedPolymers (L * chamberFlowSide L m Tr K k)
      let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦ (ofLex j).1.1
      let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
          (ZMod.torusSupDist y y' : ℝ)
      let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
          unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
      let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
      let Pz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun x c ↦
          torusSupNeighbourhood (Qz x c) (L ^ m + 1)
      let Xp : (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun X ↦
          polymerUnitNeighbourhood (L ^ m) (L * chamberFlowSide L m Tr K k) X
      let eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → ℕ := fun x X j ↦ ZMod.setTorusSupDist {π' x j} (Xp X)
      let pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → Fin 2 → (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ i o ↦ chamberLegPosition L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (L ^ k * L ^ m) (ofLex i).1 o
      let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
          fun x t ↦ chamberStopLegMap ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
          (fun c : ↥F ↦ ĉ c) cθ x t
      let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
          (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → Finset
          (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
          (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) := fun _ X ↦ univ.filter fun g ↦ g ∈
          activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).compLeft (Fin 3))
          (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∑ j, ‖bN.repr
          (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) ∧
          (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j,
              ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp
              (-(γF / 4 * eX x X j)) * hLc) ∧
      ∀ (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ((ActivityLeg
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
          (GF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'),
              ∀ i j, HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update (Function.update t c' w) c
              z) (bM i)) j) (bN.repr (gF x c (Function.update t c' w) (bM i)) j) (t c)) →
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt
              (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j)
              (bN.repr (gF x c t (bM i)) j) (t c)) →
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt
              (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
              (bN.repr (GF x c c' t (bM i)) j) (t c')) →
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀
              y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc
              * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
              (-(γF * dY x z y'))) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀
              y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc'
              * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
              (-(γF * dY x z y'))) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈
              supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
              (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c',
              (Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp
              (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp
              (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))) :=
  Iff.rfl

open Classical in
/-- **The tree-logarithm rows of the stop at the defined objects** (QED3.tex 31a47c5
eq:interacting-tree-interaction l.18499-18508, prop:interacting-tree-log l.18792-18809), a THEOREM:
the statement with the frame's `let` bodies (the tree logarithm `W` in the step-interaction form
`V_0 + ∑_n T_{n+1}(V_+, …)/(n+1)!` through `gaussianForm` and `chamberStepInteraction`, the leg map,
the kernel difference and the separation `d` of the probe sets) is the statement at
`chamberStopTreeLog` at the absorbed activities `E`, `chamberStopLegMap`, `chamberStopKernelDiff`
and `markSeparation`. Proof: the two tree logarithms are equal at every field and mark
(`chamberStopTreeLog_connectedPolymers_eq_stepInteraction`), the rest is definitional. Neither side
is claimed. -/
theorem stopTreeLog_rows_iff_compact {ρ : ℝ}
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    (∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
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
      let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
          (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let γF : ℝ := γF₀ / 2
      let M : ℝ := ((L ^ m : ℕ) : ℝ)
      let rs : ℝ := ((L * chamberFlowSide L m Tr K k : ℕ) : ℝ)
      let dsep : ℝ := M * rs / (8 * L) - 1
      let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
      let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
      let αG : ℝ := 2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
          (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3
      let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
      let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) :=
          fun _ ↦ connectedPolymers (L * chamberFlowSide L m Tr K k)
      let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦ (ofLex j).1.1
      let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
          ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K
          k))))).filter fun y ↦ ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)))
      let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
      let dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℕ := fun x c y ↦
          ZMod.setTorusSupDist {y} (Qz x c)
      let dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → ℕ := fun x c j ↦ dPs x c (π' x j)
      let d : ↥F → ↥F → ℝ := fun c c' ↦ if (Q c).Nonempty ∧ (Q c').Nonempty then
          (ZMod.setTorusSupDist (Q c) (Q c') : ℝ) else dsep
      let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
          fun x t ↦ ExteriorAlgebra.pairMap (evalMatrix
          (meanFieldC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c,
          t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))
          (chamberPairQuotient L k (L ^ k * L ^ m) (q k) (399 / 400)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c,
          t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))
          (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
          (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))
          (chamberPairQuotient L k (L ^ k * L ^ m) (q k) (399 / 400)
          (-(chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑
          c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))))
      let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℂ := fun x t j j' ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c,
          t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) +
          chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))) (ofLex j).1 (ofLex j').1
          else 0
      let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
      let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
      let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
          (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
          (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) → ExteriorAlgebra ℂ
          (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
          (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := fun x X u ↦ localInteraction
          (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ↦
          cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) y.1)
          (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
          (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 0) : ActivityLeg
          (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun b : ChamberSite (L ^ (k₀ + 1) *
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) *
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2)) (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
          (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
          (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
          (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
          (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L *
          (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦ x.1 l.dir /
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
          ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ ∑ u' : ↥F, u u' *
          (ĉ u' l : ℂ))) X
      let Cf : (↥F → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) := fun t l ↦ ∑ u, t u *
          (ĉ u l : ℂ)
      let Dop : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) (Fin 3)
          → ℂ) → Matrix ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ℂ := fun x C ↦ coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
          (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + C + chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (αχ k))) (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + C + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
      let Iw : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ
          ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → ℂ) := fun x t ↦ chamberStepInteraction ρ ((L : ℝ) ^ k * depthMass L mbar K) L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m) rfl
          (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k)
          (399 / 400) (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
          k).1.1) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2)) (Cf t)
      let Vp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ
          ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → ℂ) := fun x t ↦ ExteriorAlgebra.gaussianForm (Dop x (Cf t) - Dop x (Cf 0)) + Iw x t -
          algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv (Iw x t))
      let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ ExteriorAlgebra.algebraMapInv (Iw x t) + ∑' n,
          ExteriorAlgebra.connectedTree (Dop x (Cf 0))⁻¹ (fun σ ↦ σ.equivFin.symm)
          (fun _ : Fin (n + 1) ↦ Vp x t) / ((n + 1).factorial : ℂ)
      (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) ∧
      ∀ (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
          ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
          (DDVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'),
              ∀ S, HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr
              (-(∑ j, ∑ j', Kc x (Function.update (Function.update t c' w) c z) j j' •
              (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) + ∑ X ∈ 𝒳 x,
              ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
              (E x X (Function.update (Function.update t c' w) c z)) - algebraMap ℂ
              (ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
              (E x X (Function.update (Function.update t c' w) c z)))) S)
              (bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (t c)) →
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S, HasDerivAt
              (fun w ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S)
              (bN.ExteriorAlgebra.repr (DDVf x c c' t) S) (t c')) →
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ‖iteratedFDeriv ℂ
              2 (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u))) t
              ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G
              (fun _ ↦ 1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
              (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) *
              ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c'))
              (DVf x c' t) * Real.exp (-ϑ₀ * d c c'))) ↔
    ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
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
      let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
          (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
      let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let γF : ℝ := γF₀ / 2
      let M : ℝ := ((L ^ m : ℕ) : ℝ)
      let rs : ℝ := ((L * chamberFlowSide L m Tr K k : ℕ) : ℝ)
      let dsep : ℝ := M * rs / (8 * L) - 1
      let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
      let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
      let αG : ℝ := 2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
          (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3
      let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
      let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) :=
          fun _ ↦ connectedPolymers (L * chamberFlowSide L m Tr K k)
      let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦ (ofLex j).1.1
      let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
          unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
      let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
      let dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℕ := fun x c y ↦
          ZMod.setTorusSupDist {y} (Qz x c)
      let dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → ℕ := fun x c j ↦ dPs x c (π' x j)
      let d : ↥F → ↥F → ℝ := fun c c' ↦ markSeparation Q dsep c c'
      let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
          fun x t ↦ chamberStopLegMap ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
          (fun c : ↥F ↦ ĉ c) cθ x t
      let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℂ := fun x t j j' ↦ chamberStopKernelDiff ρ L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
          (αχ k) (fun c : ↥F ↦ ĉ c) cθ x t j j'
      let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
      let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
      let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
          (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
          (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) → ExteriorAlgebra ℂ
          (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
          (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := fun x X u ↦ localInteraction
          (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ↦
          cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) y.1)
          (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
          (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 0) : ActivityLeg
          (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun b : ChamberSite (L ^ (k₀ + 1) *
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) *
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2)) (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
          (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
          (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
          (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
          (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L *
          (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦ x.1 l.dir /
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
          ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ ∑ u' : ↥F, u u' *
          (ĉ u' l : ℂ))) X
      let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ chamberStopTreeLog ρ L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
          (399 / 400) (αχ k) (L ^ k * L ^ m) (fun c : ↥F ↦ ĉ c) cθ x (𝒳 x) (E x) t
      (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) ∧
      ∀ (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
          ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
          (DDVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'),
              ∀ S, HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr
              (-(∑ j, ∑ j', Kc x (Function.update (Function.update t c' w) c z) j j' •
              (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) + ∑ X ∈ 𝒳 x,
              ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
              (E x X (Function.update (Function.update t c' w) c z)) - algebraMap ℂ
              (ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
              (E x X (Function.update (Function.update t c' w) c z)))) S)
              (bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (t c)) →
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S, HasDerivAt
              (fun w ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S)
              (bN.ExteriorAlgebra.repr (DDVf x c c' t) S) (t c')) →
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ‖iteratedFDeriv ℂ
              2 (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u))) t
              ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G
              (fun _ ↦ 1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
              (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) *
              ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c'))
              (DVf x c' t) * Real.exp (-ϑ₀ * d c c')) := by
  constructor
  · intro H
    refine H.mono fun _ H ↦ ?_
    intro L _ hL hA κb _ bE hbE
    refine (H L hL hA bE hbE).mono fun m H ↦ ?_
    intro mbar h1 h2 p hp z r hs hr B hB hB1 hB2
    refine (H mbar h1 h2 p hp z r hs hr B hB hB1 hB2).imp fun eΘ H ↦ ⟨H.1, ?_⟩
    intro e he heΘ vK Tr ℓ _ hvK hTr hℓ
    refine (H.2 e he heΘ vK Tr ℓ hvK hTr hℓ).imp fun NΘ H ↦ ?_
    intro N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
    have H := H N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
    intro k F tx pt Ωsf cθ γF M rs dsep h_G ϑ₀ αG bN 𝒳 π' Q Qz dPs dP d Hf Kc μs mtc E W
    have hW : _ = W := funext fun x ↦ funext fun t ↦
      (chamberStopTreeLog_connectedPolymers_eq_stepInteraction ρ L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
          (399 / 400) (αχ k) (L ^ k * L ^ m) (fun c : ↥F ↦ ĉ c)
          cθ x
          (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) mtc
          (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1) t).symm
    exact hW ▸ H
  · intro H
    refine H.mono fun _ H ↦ ?_
    intro L _ hL hA κb _ bE hbE
    refine (H L hL hA bE hbE).mono fun m H ↦ ?_
    intro mbar h1 h2 p hp z r hs hr B hB hB1 hB2
    refine (H mbar h1 h2 p hp z r hs hr B hB hB1 hB2).imp fun eΘ H ↦ ⟨H.1, ?_⟩
    intro e he heΘ vK Tr ℓ _ hvK hTr hℓ
    refine (H.2 e he heΘ vK Tr ℓ hvK hTr hℓ).imp fun NΘ H ↦ ?_
    intro N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
    have H := H N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
    intro k F tx pt Ωsf P γF M rs dsep h_G ϑ₀ αG bN 𝒳 π' Q Qz dPs dP d Hf Kc μs mtc E Cf Dop Iw Vp W
    have hW : _ = W := funext fun x ↦ funext fun t ↦
      (chamberStopTreeLog_connectedPolymers_eq_stepInteraction ρ L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
          (399 / 400) (αχ k) (L ^ k * L ^ m) (fun c : ↥F ↦ ĉ c)
          (fun θ μ ↦ θ μ / (Real.exp (-depthLogCharge L vK (K - k)) *
            ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))) x
          (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) mtc
          (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1) t)
    exact hW ▸ H

open Classical in
/-- **The logarithm of the terminal ratio at the defined objects** (QED3.tex 31a47c5
prop:interacting-factor l.18101-18106, eq:interacting-logarithm l.18142, l.18991-18995), a THEOREM:
the statement with the frame's `let` bodies (some `G` with the ratio identity of the stop density at
every field of `Ω_sf`, `G = D + W - W(0)` on `Ω_sf`, measurability, and a bound on `|e^G|` on the
torus `|t_c| = r_t`) is the
statement at `chamberFlowStopDensity`, `chamberStopTreeLog` at the absorbed activities `E` and the
polymer sum of `chamberFlowAccumulatedDeterminant`. Proof: as
`stopTreeLog_rows_iff_compact`. Neither side is claimed. -/
theorem stopLog_package_iff_compact {ρ : ℝ}
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    (∀ᶠ _CF₀ in (atTop : Filter ℝ), ∀ᶠ _γF₀ in 𝓝[>] (0 : ℝ),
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
      let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) →
          ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberTerminalDensity ρ
          ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) (399 / 400)
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          (chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
          ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt εv (k₀ + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt (k₀ + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m Tr K (k₀ + 1)))
          (accumulatedDeterminant (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K n))
          (A := fun n ↦ LatticeLink (Fin 3 → ZMod (L ^ n *
          (L * (L ^ m * chamberFlowSide L m Tr K n)))) (Fin 3) → ℂ)
          (fun n ↦ connectedPolymers (L * chamberFlowSide L m Tr K n))
          (fun n Y ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1) then
          (Y.image (torusCoarse L (chamberFlowSide L m Tr K n))).map (siteCast h).toEmbedding else
          ∅) (fun n Cn ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1)
          then (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m Tr K n)
          ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ n *
          (L ^ m * chamberFlowSide L m Tr K n))) (Fin 3) ↦ Cn
          (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
          (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun n ↦ chamberDeterminantTerm ρ L (L ^ m)
          (chamberFlowSide L m Tr K n) n (depthMass L mbar K)
          (Real.exp (-depthLogCharge L vK (K - n))) (fun _ ↦ Real.pi / Real.exp
          (-depthLogCharge L vK (K - n)))) (k₀ + 1)) (extendFamily _
          (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
          ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (fun n ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt n).1)
          (k₀ + 1)).1.1) (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A ζ
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
      let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
      let Cf : (↥F → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) := fun t l ↦ ∑ u, t u *
          (ĉ u l : ℂ)
      let Dop : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) (Fin 3)
          → ℂ) → Matrix ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ℂ := fun x C ↦ coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
          (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + C + chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (αχ k))) (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + C + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
      let Iw : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ
          ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → ℂ) := fun x t ↦ chamberStepInteraction ρ ((L : ℝ) ^ k * depthMass L mbar K) L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m) rfl
          (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k)
          (399 / 400) (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
          k).1.1) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2)) (Cf t)
      let Vp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ
          ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → ℂ) := fun x t ↦ ExteriorAlgebra.gaussianForm (Dop x (Cf t) - Dop x (Cf 0)) + Iw x t -
          algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv (Iw x t))
      let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ ExteriorAlgebra.algebraMapInv (Iw x t) + ∑' n,
          ExteriorAlgebra.connectedTree (Dop x (Cf 0))⁻¹ (fun σ ↦ σ.equivFin.symm)
          (fun _ : Fin (n + 1) ↦ Vp x t) / ((n + 1).factorial : ℂ)
      let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K k),
          accumulatedDeterminant (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K j))
          (A := fun j ↦ LatticeLink (Fin 3 → ZMod (L ^ j *
          (L * (L ^ m * chamberFlowSide L m Tr K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m Tr K j))
          (fun j X ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m Tr K j))).map (siteCast h).toEmbedding else
          ∅) (fun j c ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1)
          then (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m Tr K j)
          ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j *
          (L ^ m * chamberFlowSide L m Tr K j))) (Fin 3) ↦ c
          (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
          (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun j ↦ chamberDeterminantTerm ρ L (L ^ m)
          (chamberFlowSide L m Tr K j) j (depthMass L mbar K) (q j) (αχ j)) k X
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
          (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t x)‖ ≤ Bt)) ↔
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
      let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) →
          ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberFlowStopDensity ρ L hL m Tr K vK orderedEpsilon
          (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) mt εv k₀ A ζ
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
      let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
      let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
          (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
          (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) → ExteriorAlgebra ℂ
          (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
          (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := fun x X u ↦ localInteraction
          (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ↦
          cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) y.1)
          (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
          (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 0) : ActivityLeg
          (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun b : ChamberSite (L ^ (k₀ + 1) *
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) *
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2)) (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
          (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
          (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
          (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
          (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L *
          (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦ x.1 l.dir /
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
          ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ ∑ u' : ↥F, u u' *
          (ĉ u' l : ℂ))) X
      let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ chamberStopTreeLog ρ L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
          (399 / 400) (αχ k) (L ^ k * L ^ m) (fun c : ↥F ↦ ĉ c) cθ x
          (connectedPolymers (L * chamberFlowSide L m Tr K k)) (E x) t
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
          (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t x)‖ ≤ Bt) := by
  constructor
  · intro H
    refine H.mono fun _ H ↦ H.mono fun _ H ↦ ?_
    intro L _ hL hA κb _ bE hbE
    refine (H L hL hA bE hbE).mono fun m H ↦ ?_
    intro mbar h1 h2 p hp z r hs hr B hB hB1 hB2
    refine (H mbar h1 h2 p hp z r hs hr B hB hB1 hB2).imp fun eΘ H ↦ ⟨H.1, ?_⟩
    intro e he heΘ vK Tr ℓ _ hvK hTr hℓ
    refine (H.2 e he heΘ vK Tr ℓ hvK hTr hℓ).imp fun NΘ H ↦ ?_
    intro N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
    have H := H N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
    intro k F tx rt pt Ωsf mt εv Ystop P cθ μs mtc E W D
    have hW : _ = W := funext fun x ↦ funext fun t ↦
      (chamberStopTreeLog_connectedPolymers_eq_stepInteraction ρ L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
          (399 / 400) (αχ k) (L ^ k * L ^ m) (fun c : ↥F ↦ ĉ c)
          cθ x
          (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) mtc
          (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1) t).symm
    exact hW ▸ H
  · intro H
    refine H.mono fun _ H ↦ H.mono fun _ H ↦ ?_
    intro L _ hL hA κb _ bE hbE
    refine (H L hL hA bE hbE).mono fun m H ↦ ?_
    intro mbar h1 h2 p hp z r hs hr B hB hB1 hB2
    refine (H mbar h1 h2 p hp z r hs hr B hB hB1 hB2).imp fun eΘ H ↦ ⟨H.1, ?_⟩
    intro e he heΘ vK Tr ℓ _ hvK hTr hℓ
    refine (H.2 e he heΘ vK Tr ℓ hvK hTr hℓ).imp fun NΘ H ↦ ?_
    intro N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
    have H := H N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
    intro k F tx rt pt Ωsf mt εv Ystop P μs mtc Cf Dop Iw Vp W D
    have hW : _ = W := funext fun x ↦ funext fun t ↦
      (chamberStopTreeLog_connectedPolymers_eq_stepInteraction ρ L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
          (399 / 400) (αχ k) (L ^ k * L ^ m) (fun c : ↥F ↦ ĉ c)
          (fun θ μ ↦ θ μ / (Real.exp (-depthLogCharge L vK (K - k)) *
            ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))) x
          (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) mtc
          (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1) t)
    exact hW ▸ H

end AbelianGauge

/-- info:
'AbelianGauge.stopKernelRows_oneCellLog_iff_compact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopKernelRows_oneCellLog_iff_compact

/-- info:
'AbelianGauge.stopLegRows_iff_compact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopLegRows_iff_compact

/-- info:
'AbelianGauge.stopTreeLog_rows_iff_compact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopTreeLog_rows_iff_compact

/-- info:
'AbelianGauge.stopLog_package_iff_compact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopLog_package_iff_compact
