/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceRootFlowStopOrders
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTerminalInputPhotonBase
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTree

/-!
# The objects of the stop at a field: density, leg map, kernel, tree logarithm, geometry

QED3.tex 31a47c5: the objects that the reference-root frame
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog` reads at a field
`x = (θ, A)` of the stop, each a data definition with the lemma that unfolds it (as
`chamberStopFreeLog` for the free logarithm):

* `AbelianGauge.chamberFlowStopDensity`: the level-`k` density `y_k^x(A; ζ)` of the chamber flow
  at a flow pair `(m_t, ε^v)` (l.12715 at the stop of eq:rgfl-reference-stop l.13484-13491);
* `AbelianGauge.chamberStopLegMap`: the substituted leg map `H_*^#(𝒜 + 𝒞(t))` of the fine
  generators (eq:interacting-terminal-input l.17409-17422, eq:interacting-leg-first l.17491-17497);
* `AbelianGauge.chamberStopKernelDiff`: the barred rows of
  `K(t) = D_*(𝒜 + 𝒞(t)) - D_*(𝒜)` (eq:interacting-tree-interaction l.18499-18505);
* `AbelianGauge.chamberStopTreeLog`: `W(t) = V_0(t) + ∑_{n ≥ 1} T_n(V_+(t), …, V_+(t))/n!`
  (eq:interacting-tree-interaction l.18499-18505, prop:interacting-tree-log l.18792-18800);
* `AbelianGauge.unitBlockSupport`, `AbelianGauge.torusSupNeighbourhood`: `P_B` and
  `P_B^+ = {y : d(y, P_B) ≤ M + 1}` (l.17346-17352);
* `AbelianGauge.polymerUnitNeighbourhood`: the unit-site one-neighbourhood `X^+` (l.18553-18555);
* `AbelianGauge.chamberLegPosition`: the positions `pos(u)` of a generator (l.17457-17459);
* `AbelianGauge.markSeparation`: `d(P_c, P_{c'})` (eq:interacting-tree-mixed l.18802-18809).

## References

* QED3.tex 31a47c5: l.12715, l.13484-13491, l.17346-17352, l.17409-17422, l.17457-17459,
  l.17491-17497, l.18499-18505, l.18553-18555, l.18792-18809.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Matrix ExteriorAlgebra ChamberDirac AffineSignedPerm LatticeGauge
  LatticeGauge.Abelian CubicalCell CubicalCochain EuclideanSpace

namespace AbelianGauge

open Extraction Polymer

/-- **The stop density of the chamber flow at a flow pair** `y_k^x(A; ζ)` (QED3.tex 31a47c5
l.12715, at the level `k = k₀ + 1 ≥ 1` of the chamber flow; at the reference stop `k = k_*` of
eq:rgfl-reference-stop l.13484-13491): `chamberTerminalDensity` on the torus
`(ℤ/L^k L L^m N_k)³` at the coarse mass `L^k μ̂_K` (`μ̂_K = depthMass L m̄ K`), the cubes of side
`L^k L^m`, the charge `q_k = e^{-v̂_{K-k}}`, the seam `α_χ = π/q_k`, the vacuum energy and the
mass of the flow pair `(m_t, ε^v)` (`chamberFlowPairVacuumOf`, `chamberFlowPairProducedOf`), the
accumulated determinant activities and the extended pair activity at level `k`. The
reference-root frame reads it at the tuned pair, `(m_t, ε^v) = chamberTunedFlowPair`, as its
`Ystop`; this body is that `let` token for token (`chamberFlowStopDensity_def`). The level is
written `k₀ + 1` since the pair activity at level `0` is of another type.
JUNK BRANCHES: those of `chamberFlowAccumulatedDeterminant` (the side equation
`N_j = L N_{j+1}` read at the levels below `k` only). -/
def chamberFlowStopDensity (ρ : ℝ) (L : ℕ) [NeZero L] (hL : Odd L) (m T K : ℕ) (vK ε α κd : ℝ)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (mbar p₀ mt εv : ℝ) (k₀ : ℕ) [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (A : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) →
      ℝ)
    (ζ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K
      (k₀ + 1))))) (Fin 3) → ℂ) :
    ℂ :=
  chamberTerminalDensity ρ ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
    (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
    (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) x.1)
    (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) α
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
    (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p₀
      (chamberFlowProjectedFamily L hL m T K bE) mt εv (k₀ + 1) : ℂ)
    ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p₀
      (chamberFlowProjectedFamily L hL m T K bE) mt (k₀ + 1)).1 : ℂ)
    (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)))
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
      (k₀ + 1))
    (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p₀
      (chamberFlowProjectedFamily L hL m T K bE)
      (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p₀
        (chamberFlowProjectedFamily L hL m T K bE) mt n).1) (k₀ + 1)).1.1)
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
      A ζ

theorem chamberFlowStopDensity_def
    (ρ : ℝ) (L : ℕ) [NeZero L] (hL : Odd L) (m T K : ℕ) (vK ε α κd : ℝ)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (mbar p₀ mt εv : ℝ) (k₀ : ℕ) [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (A : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) →
      ℝ)
    (ζ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K
      (k₀ + 1))))) (Fin 3) → ℂ) :
    chamberFlowStopDensity ρ L hL m T K vK ε α κd bE mbar p₀ mt εv k₀ A ζ =
      chamberTerminalDensity ρ ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
        (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
        (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) x.1)
        (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) α
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
        (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p₀
          (chamberFlowProjectedFamily L hL m T K bE) mt εv (k₀ + 1) : ℂ)
        ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p₀
          (chamberFlowProjectedFamily L hL m T K bE) mt (k₀ + 1)).1 : ℂ)
        (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)))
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
          (k₀ + 1))
        (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p₀
          (chamberFlowProjectedFamily L hL m T K bE)
          (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p₀
            (chamberFlowProjectedFamily L hL m T K bE) mt n).1) (k₀ + 1)).1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          A ζ :=
  rfl

/-- **The substituted leg map of the stop at a field** `H_*^#(𝒜 + 𝒞(t))` (QED3.tex 31a47c5
eq:interacting-terminal-input l.17409-17422, eq:interacting-leg-first l.17491-17497): at the
field `x = (θ, A)`, the photon field
`𝒜 = η_k H_k^ph(A + c_θ(θ))` (`chamberPhotonField` at `x.2 + c_θ(x.1)`), the marked field
`𝒞(t) = ∑_c t_c ĉ_c` and the seam `A_χ`, the pair map of the evaluated mean field and barred
mean field against the pair quotients at `B` and `-B`, `B = 𝒜 + 𝒞(t) + A_χ`. This is the `Hf` of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField` by its defining equation
(`chamberStopLegMap_def`). -/
def chamberStopLegMap (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ) :
    (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
  pairMap
    (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α
        (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
    (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α
        (-(chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))))

theorem chamberStopLegMap_def (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ) :
    chamberStopLegMap ρ L k N' hT μ q α αχ sc ĉ cθ x t =
      pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α
            (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α
            (-(chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))) :=
  rfl

/-- **The barred rows of the kernel difference of the stop at a field** (QED3.tex 31a47c5
eq:interacting-tree-interaction l.18499-18505: `K(t) = D_*(𝒜 + 𝒞(t)) - D_*(𝒜)`, paired in
`-⟨Ψ̄, K(t) Ψ⟩`): on the generator indices `j = ((y, s), b)` of the coarse torus, the entry
`(D_*(𝒜 + 𝒞(t) + A_χ) - D_*(𝒜 + A_χ))((y, s), (y', s'))` when `j` is barred (`b = 1`) and `j'`
unbarred (`b = 0`), and `0` otherwise, with `D_* = coarseOperatorC` at the coarse mass `μ`, the
charge `q` and the photon field `𝒜` of `chamberStopLegMap`. -/
def chamberStopKernelDiff (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {σ : Type*}
    [Fintype σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ)
    (j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) :
    ℂ :=
  if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
    (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ
      (linkPhaseC q (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)) -
    coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ
      (linkPhaseC q (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          chamberSeamField T αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          chamberSeamField T αχ))) (ofLex j).1 (ofLex j').1 else 0

theorem chamberStopKernelDiff_def
    (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {σ : Type*}
    [Fintype σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ)
    (j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) :
    chamberStopKernelDiff ρ L k N' hT μ q αχ ĉ cθ x t j j' =
      if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)) -
        coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              chamberSeamField T αχ))) (ofLex j).1 (ofLex j').1 else 0 :=
  rfl

/-- **The tree logarithm of the stop at a field** (QED3.tex 31a47c5
eq:interacting-tree-interaction l.18499-18505, prop:interacting-tree-log l.18792-18800):
`W(t) = V_0(t) + ∑_{n ≥ 0} T_{n+1}(V_+(t), …, V_+(t))/(n+1)!` with
`V(t) = -⟨Ψ̄, K(t) Ψ⟩ + ∑_{X ∈ 𝒳} E(X; t)[H_*^#(𝒜 + 𝒞(t)) Ψ]`, `V_0(t) = ∑_X E_{00}(X; t)` (the
scalar parts `algebraMapInv`) and `V_+ = V - V_0`, the connected tree functionals `T_n`
(`connectedTree`) at the covariance `D_*(𝒜 + A_χ)⁻¹`, the activities `E` on the polymers `𝒳`,
the kernel `chamberStopKernelDiff` and the leg map `chamberStopLegMap`. The edge sets are
enumerated by `Finset.equivFin` (`connectedTree` does not depend on the enumeration,
`connectedTree_congr_enum`). JUNK BRANCHES, named: the series `∑'` is `0` where it is not
summable, and the inverse is `0` where `D_*(𝒜 + A_χ)` is singular; the analyticity and the
summability are statements about this object, not parts of it. -/
def chamberStopTreeLog (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) {Pg : Type*} (𝒳 : Finset Pg)
    (E : Pg → (σ → ℂ) → ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (t : σ → ℂ) :
    ℂ :=
  ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (E X t) +
    ∑' n, ExteriorAlgebra.connectedTree (n := n + 1)
      (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N' hT
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
            chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' hT
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
            chamberSeamField T αχ)))⁻¹ (fun s ↦ s.equivFin.symm)
      (fun _ ↦
        (-(∑ j, ∑ j', chamberStopKernelDiff ρ L k N' hT μ q αχ ĉ cθ x t j j' •
            (ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
              ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map
            (chamberStopLegMap ρ L k N' hT μ q α αχ sc ĉ cθ x t)
            (E X t) -
          algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
            (∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv
              (E X t)))) /
      ((n + 1).factorial : ℂ)

theorem chamberStopTreeLog_def (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) {Pg : Type*} (𝒳 : Finset Pg)
    (E : Pg → (σ → ℂ) → ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (t : σ → ℂ) :
    chamberStopTreeLog ρ L k N' hT μ q α αχ sc ĉ cθ x 𝒳 E t =
      ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (E X t) +
        ∑' n, ExteriorAlgebra.connectedTree (n := n + 1)
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ)))⁻¹ (fun s ↦ s.equivFin.symm)
          (fun _ ↦
            (-(∑ j, ∑ j', chamberStopKernelDiff ρ L k N' hT μ q αχ ĉ cθ x t j j' •
                (ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                  ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
              ∑ X ∈ 𝒳, ExteriorAlgebra.map
                (chamberStopLegMap ρ L k N' hT μ q α αχ sc ĉ cθ x t)
                (E X t) -
              algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                (∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv
                  (E X t)))) /
          ((n + 1).factorial : ℂ) :=
  rfl

/-- **The unit-block support of a direction** `P_B` (QED3.tex 31a47c5 l.17346-17349): for a
real link field `B` on the fine torus `(ℤ/nN)³`, the unit sites `y` of `(ℤ/N)³` whose block
contains an endpoint of a bond of `supp B`: the images under `torusCoarse n N` of the fine sites
`y` with `B ≠ 0` on a link starting at `y` or ending at `y`. -/
def unitBlockSupport (n N : ℕ) [NeZero n] [NeZero N]
    (B : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) :
    Finset (Fin 3 → ZMod N) :=
  ((univ : Finset (Fin 3 → ZMod (n * N))).filter fun y ↦
    ∃ μ, B ⟨y, μ⟩ ≠ 0 ∨ B ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse n N)

theorem unitBlockSupport_def (n N : ℕ) [NeZero n] [NeZero N]
    (B : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) :
    unitBlockSupport n N B =
      ((univ : Finset (Fin 3 → ZMod (n * N))).filter fun y ↦
        ∃ μ, B ⟨y, μ⟩ ≠ 0 ∨ B ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse n N) :=
  rfl

/-- **The `R`-neighbourhood of a set of unit sites** in the periodic sup distance (QED3.tex
31a47c5 l.17350-17352: `P_B^+ = {y : d(y, P_B) ≤ M + 1}` at `R = M + 1`). It is empty when `P`
is empty. -/
def torusSupNeighbourhood {N : ℕ} [NeZero N] (P : Finset (Fin 3 → ZMod N)) (R : ℕ) :
    Finset (Fin 3 → ZMod N) :=
  univ.filter fun y ↦ ∃ b ∈ P, ZMod.torusSupDist y b ≤ R

theorem torusSupNeighbourhood_def {N : ℕ} [NeZero N] (P : Finset (Fin 3 → ZMod N)) (R : ℕ) :
    torusSupNeighbourhood P R =
      univ.filter fun y ↦ ∃ b ∈ P, ZMod.torusSupDist y b ≤ R :=
  rfl

/-- **The unit-site one-neighbourhood of a polymer** `X^+` (QED3.tex 31a47c5 l.18553-18555):
the unit sites `y` of `(ℤ/n)³` within periodic sup distance `1` of a unit site whose cube of side
`s` (`cubeIndex s Kc`) lies in the polymer `X`. -/
def polymerUnitNeighbourhood (s Kc : ℕ) {n : ℕ} [NeZero n]
    (X : Finset (Fin 3 → ZMod Kc)) :
    Finset (Fin 3 → ZMod n) :=
  (univ : Finset (Fin 3 → ZMod n)).filter fun y ↦
    ∃ y' : Fin 3 → ZMod n, cubeIndex s Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1

theorem polymerUnitNeighbourhood_def (s Kc : ℕ) {n : ℕ} [NeZero n]
    (X : Finset (Fin 3 → ZMod Kc)) :
    polymerUnitNeighbourhood s Kc X =
      (univ : Finset (Fin 3 → ZMod n)).filter fun y ↦
        ∃ y' : Fin 3 → ZMod n, cubeIndex s Kc y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1 :=
  rfl

/-- **The positions of a generator** `pos(u)` (QED3.tex 31a47c5 l.17457-17459, read at the
two indices `o : Fin 2`): the unit block of the site of an ordinary leg; for a pair leg the block
of its first point when the two points are within fine sup distance `L^k`, and otherwise the
blocks of the first (`o = 0`) and of the second (`o = 1`) point. This is the host's reading
(`posL` of the leg rows): at fine distance exactly `L^k` the print (`d_X(x, x') ≥ 1`,
l.17458-17459, with `d_X` of l.8563) also includes the block of the second point. -/
def chamberLegPosition (L k N' : ℕ) [NeZero N'] {T : ℕ} (hT : T = L ^ k * N')
    (sc : ℕ) (g : ActivityLeg T sc (Fin 2 ⊕ Fin 2)) (o : Fin 2) :
    Fin 3 → ZMod N' :=
  g.elim (fun a ↦ torusBlockIndex (L ^ k) N' (siteCast hT a.1.1)) fun r ↦
    if ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k then
      torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1)
    else if o = 0 then torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1)
    else torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.2.1)

theorem chamberLegPosition_def (L k N' : ℕ) [NeZero N'] {T : ℕ} (hT : T = L ^ k * N')
    (sc : ℕ) (g : ActivityLeg T sc (Fin 2 ⊕ Fin 2)) (o : Fin 2) :
    chamberLegPosition L k N' hT sc g o =
      g.elim (fun a ↦ torusBlockIndex (L ^ k) N' (siteCast hT a.1.1)) fun r ↦
        if ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k then
          torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1)
        else if o = 0 then torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1)
        else torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.2.1) :=
  rfl

/-- **The separation of two marks** `d(P_c, P_{c'})` (QED3.tex 31a47c5
eq:interacting-tree-mixed l.18802-18809, for nonempty unit-site sets): the periodic sup distance
of the two sets when both are nonempty. JUNK BRANCH, named: `dsep` when one of them is empty
(the print assumes nonempty sets). -/
def markSeparation {N : ℕ} [NeZero N] {σ : Type*} (P : σ → Finset (Fin 3 → ZMod N))
    (dsep : ℝ) (c c' : σ) :
    ℝ :=
  if (P c).Nonempty ∧ (P c').Nonempty then (ZMod.setTorusSupDist (P c) (P c') : ℝ)
    else dsep

theorem markSeparation_def {N : ℕ} [NeZero N] {σ : Type*} (P : σ → Finset (Fin 3 → ZMod N))
    (dsep : ℝ) (c c' : σ) :
    markSeparation P dsep c c' =
      if (P c).Nonempty ∧ (P c').Nonempty then (ZMod.setTorusSupDist (P c) (P c') : ℝ)
        else dsep :=
  rfl

end AbelianGauge

/-- info: 'AbelianGauge.chamberFlowStopDensity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberFlowStopDensity

/-- info: 'AbelianGauge.chamberFlowStopDensity_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberFlowStopDensity_def

/-- info: 'AbelianGauge.chamberStopLegMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopLegMap

/-- info: 'AbelianGauge.chamberStopLegMap_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopLegMap_def

/-- info: 'AbelianGauge.chamberStopKernelDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopKernelDiff

/-- info: 'AbelianGauge.chamberStopKernelDiff_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopKernelDiff_def

/-- info: 'AbelianGauge.chamberStopTreeLog' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopTreeLog

/-- info: 'AbelianGauge.chamberStopTreeLog_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopTreeLog_def

/-- info: 'AbelianGauge.unitBlockSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.unitBlockSupport

/-- info: 'AbelianGauge.unitBlockSupport_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.unitBlockSupport_def

/-- info: 'AbelianGauge.torusSupNeighbourhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.torusSupNeighbourhood

/-- info: 'AbelianGauge.torusSupNeighbourhood_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.torusSupNeighbourhood_def

/-- info: 'AbelianGauge.polymerUnitNeighbourhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.polymerUnitNeighbourhood

/-- info: 'AbelianGauge.polymerUnitNeighbourhood_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.polymerUnitNeighbourhood_def

/-- info: 'AbelianGauge.chamberLegPosition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberLegPosition

/-- info: 'AbelianGauge.chamberLegPosition_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberLegPosition_def

/-- info: 'AbelianGauge.markSeparation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.markSeparation

/-- info: 'AbelianGauge.markSeparation_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.markSeparation_def
