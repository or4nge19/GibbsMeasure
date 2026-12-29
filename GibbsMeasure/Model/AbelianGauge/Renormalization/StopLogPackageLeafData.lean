/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopKernelRowsOneCellLogLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldJoinBridges
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailPolymerGeometry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailRootedPolymerSum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTreeLogPhotonBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTopPairLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopMassWindow
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopLogMeasurable

/-!
# The logarithm of the terminal ratio at the leaf's data

QED3.tex 31a47c5 prop:interacting-factor l.18094-18107 (the terminal ratio and its logarithm), the
tree representation l.18991-18995 and the first line of prop:interacting-differentiated-norms
l.18521-18536, at the data of the leaf reduction (eq:rgfl-physical-scales l.13338-13342,
eq:rgfl-reference-stop l.13484-13491), in the frame's text with the frame's `let` bodies: the
join's named premise N5 (some `G` with the ratio identity on `Ω_sf`, `G = D + W - W(0)`, the
measurability in the field and a bound of `e^G` on the torus `|t_c| = r_t`), composed from the
ratio identity, the measurability and the torus bound at the leaf's objects, whose premises (the
first line of eq:interacting-differentiated-norms and the tree smallness) are proved here at the
leaf's data.

* `AbelianGauge.gaussianForm_add_stepInteraction_sub_eq_barredRows_add_sum_map`: the interaction
  of the tree representation in the frame's barred-row form.
* `AbelianGauge.stopTreeGeometry_coarseTorus`: the geometry premises of the first line at the
  stop's objects.
* `AbelianGauge.exists_treeRootNorm_stopInteraction_le`: the first line at the stop's objects, a
  reduction to the activity bound and the quadratic row.
* `AbelianGauge.eventually_exists_treeRootNorm_stopInteraction_le_leafData`: the first line and
  the tree smallness at the leaf's data.
* `AbelianGauge.stopLog_package_of_treeRootNorm_leafData`: the logarithm package at one leaf datum,
  a reduction to the first line, the tree smallness and the analyticity of the determinant part.
* `AbelianGauge.stopLog_package_of_contDiff`: the join's named premise N5 in its `let` form, for
  smooth probes.

## References

* QED3.tex 31a47c5: l.13338-13342, l.13484-13491, l.14696-14699, l.18094-18107, l.18499-18607,
  l.18991-18995.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCochain EuclideanSpace
open scoped Real ContDiff

universe u

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

/-- **The interaction of the tree representation in the frame's form** (QED3.tex 31a47c5
eq:interacting-tree-interaction l.18499-18505): at the stop's photon base, the interaction
`V_+(t) = -⟨Ψ̄, (D_*(𝒜 + 𝒞(t) + A_χ) - D_*(𝒜 + 𝒞(0) + A_χ)) Ψ⟩ + I(t) - V_0(t)` written through
`gaussianForm` and the evaluated step interaction `I(t)` with `V_0 = algebraMapInv I(t)` is the
frame's `-∑ K(j, j') ψ_j ψ_j' + ∑_X H_*^#(E^a(X; t)) - ∑_X E^a_{00}(X; t)`, with the barred rows
`K` of `D_*(𝒜 + 𝒞(t) + A_χ) - D_*(𝒜 + A_χ)` and the leg map `chamberStopLegMap`. Proof:
`chamberStepInteraction_eq_sum_map_chamberStopLegMap`, `algebraMapInv_map`,
`gaussianForm_eq_neg_sum_barredRows` and `𝒞(0) = 0`. -/
theorem gaussianForm_add_stepInteraction_sub_eq_barredRows_add_sum_map
    (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite T → Cb) (m : ℂ) {Pol : Finset (Finset Cb)}
    (hPol : ∀ c, {c} ∈ Pol)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) (t : σ → ℂ) :
    ExteriorAlgebra.gaussianForm
        (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) + chamberSeamField T αχ)) -
          coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) + chamberSeamField T αχ))) +
      chamberStepInteraction ρ μ L k N' sc hT cube q α αχ m Pol 𝓔
        (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir))
        (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) -
      algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (ExteriorAlgebra.algebraMapInv (chamberStepInteraction ρ μ L k N' sc hT cube q α αχ m Pol
          𝓔 (chamberPhotonField L k N' hT
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir))
          (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)))) =
    -(∑ j, ∑ j', (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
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
                chamberSeamField T αχ))) (ofLex j).1 (ofLex j').1 else 0) •
        (ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
          ExteriorAlgebra.ι ℂ
            (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
      ∑ X ∈ Pol, ExteriorAlgebra.map (chamberStopLegMap ρ L k N' hT μ q α αχ sc ĉ cθ x t)
        (localInteraction cube
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m
          (fun X ↦ 𝓔 X (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir),
            fun l ↦ ∑ u, t u * (ĉ u l : ℂ))) X) -
      algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (∑ X ∈ Pol, ExteriorAlgebra.algebraMapInv (localInteraction cube
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m
          (fun X ↦ 𝓔 X (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir),
            fun l ↦ ∑ u, t u * (ĉ u l : ℂ))) X)) := by
  have hC : (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) = ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) = 0 := funext fun l ↦ by simp
  rw [chamberStepInteraction_eq_sum_map_chamberStopLegMap ρ L k N' hT μ q α αχ sc ĉ cθ x cube m
    hPol 𝓔 t, map_sum, ExteriorAlgebra.gaussianForm_eq_neg_sum_barredRows, h0, add_zero, ← hC]
  simp only [ExteriorAlgebra.algebraMapInv_map]

open Classical in
/-- **The geometry premises of the first line at the stop's objects** (QED3.tex 31a47c5, proof of
prop:interacting-differentiated-norms l.18551-18607: the positions in `X^+`, l.18555-18559; the
diameter of `X^+`, l.18562; the triangle inequality through `X^+`; the rooted polymer sum
eq:interacting-rooted-polymer-sum l.18594-18607 at the rate `γ^F/4`), a THEOREM: on the unit sites
`(ℤ/N')³`, `N' = M K`, of the cube torus `(ℤ/K)³`, for the generators of `activityLegs` of each
polymer of `𝒫`, their positions `chamberLegPosition`, `X^+ = polymerUnitNeighbourhood`,
`e_X(j) = d({π(j)}, X^+)`, `D_X = diam X^+`, `d_M = Polymer.size`, `d_J(i, j) = d(π(i), π(j))`
and `0 ≤ ϑ₀`, `ϑ₀ M ≤ 1`, `16 ≤ γ^F M`, `κ_V ≥ κ₀ + 1`, `K_V ≥ K₀`: the premises `B_heX`,
`B_hd0`, `B_hd`, `B_hDX`, `B_hdiam` and `B_hpol` of
`exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le`. Proof:
`referenceTail_geometry_coarseTorus` (no probe objects),
`chamberLegPosition_mem_polymerUnitNeighbourhood` and
`referenceTail_rootedPolymerSums_coarseTorus`. -/
theorem stopTreeGeometry_coarseTorus (L k : ℕ) [NeZero L] {M Kc N' : ℕ} [NeZero M] [NeZero Kc]
    [NeZero N'] (hn : M * Kc = N') {gF ϑ₀ κV KV : ℝ} (hϑ₀ : 0 ≤ ϑ₀) (hϑM : ϑ₀ * M ≤ 1)
    (hγM : 16 ≤ gF * M) (hκV : decay₀ + 1 ≤ κV) (hKV : count₀ ≤ KV) :
    (∀ X ∈ connectedPolymers Kc, ∀ i ∈ (univ : Finset (ActivityLeg (L ^ k * N') (L ^ k * M)
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).filter fun g ↦ g ∈ activityLegs ((Int.castAddHom
          (ZMod (L ^ k * N'))).compLeft (Fin 3)) (L ^ k * M) Kc X,
      ∀ (o : Fin 2) (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2),
        ((ZMod.setTorusSupDist {(ofLex j).1.1} (polymerUnitNeighbourhood M Kc X) : ℕ) : ℝ) ≤
          ZMod.torusSupDist (chamberLegPosition L k N' rfl (L ^ k * M) (ofLex i).1 o)
            (ofLex j).1.1) ∧
    (∀ j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2,
      ZMod.torusSupDist (ofLex j).1.1 (ofLex j).1.1 = 0) ∧
    (∀ X ∈ connectedPolymers Kc, ∀ i j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2,
      (ZMod.torusSupDist (ofLex i).1.1 (ofLex j).1.1 : ℝ) ≤
        ((ZMod.setTorusSupDist {(ofLex i).1.1} (polymerUnitNeighbourhood M Kc X) : ℕ) : ℝ) +
          ((((polymerUnitNeighbourhood M Kc X : Finset (Fin 3 → ZMod N')) ×ˢ
            polymerUnitNeighbourhood M Kc X).sup fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ) : ℝ) +
          ((ZMod.setTorusSupDist {(ofLex j).1.1} (polymerUnitNeighbourhood M Kc X) : ℕ) : ℝ)) ∧
    (∀ X ∈ connectedPolymers Kc, (0 : ℝ) ≤
      ((((polymerUnitNeighbourhood M Kc X : Finset (Fin 3 → ZMod N')) ×ˢ
        polymerUnitNeighbourhood M Kc X).sup fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ) : ℝ)) ∧
    (∀ X ∈ connectedPolymers Kc, ϑ₀ *
      ((((polymerUnitNeighbourhood M Kc X : Finset (Fin 3 → ZMod N')) ×ˢ
        polymerUnitNeighbourhood M Kc X).sup fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ) : ℝ) ≤
        Polymer.size Kc X + 3) ∧
    (∀ j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, ∑ X ∈ connectedPolymers Kc,
      Real.exp (-(gF / 4 *
        ((ZMod.setTorusSupDist {(ofLex j).1.1} (polymerUnitNeighbourhood M Kc X) : ℕ) : ℝ))) *
        Real.exp (-((κV - 1) * Polymer.size Kc X)) ≤ 32 * KV) := by
  have hp : ∀ μ, (Int.castAddHom (ZMod (L ^ k * N'))).compLeft (Fin 3) (Pi.single μ 1) =
      Pi.single μ 1 := fun μ ↦ by
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp
    · simp [Pi.single_eq_of_ne hν]
  have G := referenceTail_geometry_coarseTorus (Ξ := Unit) (F := Empty)
    (Ig := ActivityLeg (L ^ k * N') (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
    (Jg := ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) hn Set.univ
    (fun _ ↦ connectedPolymers Kc) (fun _ _ X hX ↦ hX) (polymerUnitNeighbourhood M Kc)
    (fun _ ↦ rfl) (fun _ j ↦ (ofLex j).1.1)
    (fun _ i o ↦ chamberLegPosition L k N' rfl (L ^ k * M) (ofLex i).1 o)
    (fun _ X ↦ (univ : Finset (ActivityLeg (L ^ k * N') (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2)).filter fun g ↦ g ∈ activityLegs ((Int.castAddHom
        (ZMod (L ^ k * N'))).compLeft (Fin 3)) (L ^ k * M) Kc X)
    (fun _ _ X _ i hi o ↦ chamberLegPosition_mem_polymerUnitNeighbourhood L k hp X i
      (mem_filter.1 hi).2 o)
    (fun _ c ↦ c.elim) (fun _ c ↦ c.elim) (fun _ c ↦ c.elim) (fun _ c ↦ c.elim)
    (fun _ _ c ↦ c.elim) (fun _ i j ↦ ZMod.torusSupDist (ofLex i).1.1 (ofLex j).1.1)
    (fun _ _ _ ↦ rfl)
    (fun _ X j ↦ ZMod.setTorusSupDist {(ofLex j).1.1} (polymerUnitNeighbourhood M Kc X))
    (fun _ _ _ ↦ rfl)
    (fun _ X ↦ ((((polymerUnitNeighbourhood M Kc X : Finset (Fin 3 → ZMod N')) ×ˢ
      polymerUnitNeighbourhood M Kc X).sup fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ) : ℝ))
    (fun _ X ↦ Polymer.size Kc X) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ c ↦ c.elim)
    (fun _ c ↦ c.elim) (fun _ c ↦ c.elim) (fun _ c ↦ c.elim) (fun _ c ↦ c.elim)
    (fun _ c ↦ c.elim) (fun _ c ↦ c.elim) (fun _ c ↦ c.elim)
    (fun _ z X ↦ (ZMod.setTorusSupDist {z} (polymerUnitNeighbourhood M Kc X) : ℝ))
    (fun _ _ _ ↦ rfl) (fun _ y y' ↦ (ZMod.torusSupDist y y' : ℝ)) (fun _ _ _ ↦ rfl)
    (fun _ c ↦ c.elim) (fun _ c ↦ c.elim) hϑ₀ hϑM
  have R := referenceTail_rootedPolymerSums_coarseTorus (Ξ := Unit) (F := Empty)
    (Jg := ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) hn Set.univ
    (fun _ ↦ connectedPolymers Kc) (fun _ _ X hX ↦ hX) (polymerUnitNeighbourhood M Kc)
    (fun _ ↦ rfl) (fun _ j ↦ (ofLex j).1.1)
    (fun _ X j ↦ ZMod.setTorusSupDist {(ofLex j).1.1} (polymerUnitNeighbourhood M Kc X))
    (fun _ _ _ ↦ rfl) (fun _ X ↦ Polymer.size Kc X) (fun _ _ ↦ rfl) (fun _ c ↦ c.elim)
    (fun _ z X ↦ (ZMod.setTorusSupDist {z} (polymerUnitNeighbourhood M Kc X) : ℝ))
    (fun _ _ _ ↦ rfl) hγM hκV hKV
  refine ⟨fun X hX i hi o j ↦ G.2.2.2.1 () trivial X hX i hi o j,
    fun j ↦ ZMod.torusSupDist_self _, fun X hX i j ↦ G.1 () trivial X hX i j,
    fun X _ ↦ Nat.cast_nonneg _, fun X hX ↦ G.2.1 () trivial X hX,
    fun j ↦ R.1 () trivial j⟩

open Classical in
/-- WEAKER THAN THE PRINT, said first: as
`exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le` (the constants `𝒮`, `C_L`,
`γ₀`, `M₀`, `c_δ` existential after `ρ` and `α`; the kernel clause of the photon constants, the
fourth stop condition, the charge ceilings and the carrier's Hölder window are hypotheses), with
the rooted polymer sum at `16 ≤ γ^F M` (the print's `γ^F M/4 ≥ 4`, l.18604) and `ϑ₀ M ≤ 1`.
REDUCTION, premises named first: the activity bound `B_hE` of the absorbed activities of the
activity `𝓐` on the closed polydisc of radius `t_x` and the quadratic row `B_hQ` (the first row of
the join's N1) on `|t|_∞ ≤ t_x`. DISCHARGED: the positions, the supports
(`subset_activityLegs_of_repr_localInteraction_ne_zero`), the geometry and the rooted polymer sum
(`stopTreeGeometry_coarseTorus`), the legs (inside the cited statement).
**The first line of eq:interacting-differentiated-norms at the stop's objects, in the
step-interaction form** (QED3.tex 31a47c5 prop:interacting-differentiated-norms l.18521-18536 on
`|t|_∞ ≤ t_x`, eq:interacting-tree-interaction l.18499-18508): on the unit sites `(ℤ/N')³`,
`N' = L (M s)`, of the cube torus `(ℤ/Ls)³`, for the step interaction `I(t)` of the absorbed
activities of `𝓐` at the photon base `𝒜 = H_k^ph(A + c_θ(θ))` and the marks `𝒞(t) = ∑_c t_c ĉ_c`,
`ρ_G(V_+(t); w_δ) ≤ 4 h_G² C_K e_V^{2ε_V} + 650 K_V e_V^{1/4-7ε_V}` for
`V_+(t) = gaussianForm (D_*(𝒜 + 𝒞(t) + A_χ) - D_*(𝒜 + 𝒞(0) + A_χ)) + I(t) - V_0(t)`, `w_δ` the
diameter weight at `ϑ₀` of the block sup distance. Proof:
`exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le` and
`gaussianForm_add_stepInteraction_sub_eq_barredRows_add_sum_map`. -/
theorem exists_treeRootNorm_stopInteraction_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ CL : ℝ, 0 ≤ CL ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ,
      0 < cδ ∧ cδ ≤ 1 / 4 ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (CF γF : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (M s : ℕ) [NeZero M] [NeZero s],
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      Odd (L ^ k * M / L ^ k) → 3 * (L ^ k * M) + L ^ k ≤ L ^ k * (L * (M * s)) →
      4 * L ^ k < L ^ k * M → M₀ * ((L ^ k : ℕ) : ℝ) ≤ ((L ^ k * M : ℕ) : ℝ) →
      ∀ (q P : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
        [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * s)))) (Fin 3) → ℝ)
        (e es h Cβ ε tx : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * ((L * (M * s) : ℕ) : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → es ^ (3 * ε) ≤ cδ →
      3 * ((L ^ k * M : ℕ) : ℝ) * es ^ (3 * ε) ≤ ((L ^ k : ℕ) : ℝ) →
      tx < es ^ (3 * ε) / (√h * Cβ) →
      ∀ (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) (L * (M * s)) P) →
      ∀ (e' ε' α' κ' R₀ : ℝ)
        (𝓐 : chamberRealActivitySpace (L ^ k) (L * (M * s)) M (L * s) e' ε' α' κ' R₀) (mt : ℂ),
      ∀ gF ϑ₀ hLc : ℝ, 0 < gF → gF ≤ γ₀ → 0 ≤ ϑ₀ → ϑ₀ ≤ gF / 2 →
      6 * CL * (24 / gF) ^ 3 ≤ hLc → ϑ₀ * M ≤ 1 → 16 ≤ gF * M →
      ∀ hG κV CK eV εV KV : ℝ, 0 ≤ hG → decay₀ + 1 ≤ κV → count₀ ≤ KV → 0 < eV →
      (∀ x ∈ Ω, ∀ X ∈ connectedPolymers (L * s),
        ∀ u ∈ Set.univ.pi (fun _ : σ ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm
          (Pi.basisFun ℂ (ActivityLeg (L ^ k * (L * (M * s))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun _ ↦ 5 * hLc * hG)
          (localInteraction (fun y : ChamberSite (L ^ k * (L * (M * s))) ↦
              cubeIndex (L ^ k * M) (L * s) y.1)
            (fun b : ChamberSite (L ^ k * (L * (M * s))) × (Fin 2 ⊕ Fin 2) ↦
              (toLex (Sum.inl b, 0) :
                ActivityLeg (L ^ k * (L * (M * s))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun b : ChamberSite (L ^ k * (L * (M * s))) × (Fin 2 ⊕ Fin 2) ↦
              (toLex (Sum.inl b, 1) :
                ActivityLeg (L ^ k * (L * (M * s))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) mt
            (fun X ↦ extendFamily _ 𝓐.1.1 X (chamberPhotonField L k (L * (M * s)) rfl
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦ cθ x.1 l.dir),
              fun l ↦ ∑ v, u v * (ĉ v l : ℂ))) X) ≤
          eV ^ (1 / 4 - 7 * εV) * Real.exp (-(κV * Polymer.size (L * s) X))) →
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ExteriorAlgebra.treeRootNorm
          (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * s))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) hG
          (ExteriorAlgebra.diamWeight ϑ₀
            (fun i j : ((Fin 3 → ZMod (L * (M * s))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
              ZMod.torusSupDist (ofLex i).1.1 (ofLex j).1.1))
          (∑ j, ∑ j', (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
              (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * s)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun y ↦ torusBlockIndex (L ^ k) (L * (M * s)) (siteCast rfl y))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberPhotonField L k (L * (M * s)) rfl
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦
                      cθ x.1 l.dir) +
                    ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
                    chamberSeamField (L ^ k * (L * (M * s))) αχ))
                (chamberSitePhase L k q (chamberPhotonField L k (L * (M * s)) rfl
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦
                      cθ x.1 l.dir) +
                    ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
                    chamberSeamField (L ^ k * (L * (M * s))) αχ)) -
              coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * s)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun y ↦ torusBlockIndex (L ^ k) (L * (M * s)) (siteCast rfl y))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberPhotonField L k (L * (M * s)) rfl
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦
                      cθ x.1 l.dir) +
                    chamberSeamField (L ^ k * (L * (M * s))) αχ))
                (chamberSitePhase L k q (chamberPhotonField L k (L * (M * s)) rfl
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦
                      cθ x.1 l.dir) +
                    chamberSeamField (L ^ k * (L * (M * s))) αχ))) (ofLex j).1 (ofLex j').1
              else 0) •
            (ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * s))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
              ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * s))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
          4 * hG ^ 2 * CK * eV ^ (2 * εV)) →
      ∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ExteriorAlgebra.treeRootNorm
          (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * s))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) hG
          (ExteriorAlgebra.diamWeight ϑ₀
            (fun i j : ((Fin 3 → ZMod (L * (M * s))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
              ZMod.torusSupDist (ofLex i).1.1 (ofLex j).1.1))
          (ExteriorAlgebra.gaussianForm
              (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * s)))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ
                  (fun y ↦ torusBlockIndex (L ^ k) (L * (M * s)) (siteCast rfl y))
                  ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                  (linkPhaseC q (chamberPhotonField L k (L * (M * s)) rfl
                      (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦
                        cθ x.1 l.dir) +
                      (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) +
                      chamberSeamField (L ^ k * (L * (M * s))) αχ))
                  (chamberSitePhase L k q (chamberPhotonField L k (L * (M * s)) rfl
                      (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦
                        cθ x.1 l.dir) +
                      (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) +
                      chamberSeamField (L ^ k * (L * (M * s))) αχ)) -
                coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * s)))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ
                  (fun y ↦ torusBlockIndex (L ^ k) (L * (M * s)) (siteCast rfl y))
                  ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                  (linkPhaseC q (chamberPhotonField L k (L * (M * s)) rfl
                      (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦
                        cθ x.1 l.dir) +
                      (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) +
                      chamberSeamField (L ^ k * (L * (M * s))) αχ))
                  (chamberSitePhase L k q (chamberPhotonField L k (L * (M * s)) rfl
                      (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦
                        cθ x.1 l.dir) +
                      (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) +
                      chamberSeamField (L ^ k * (L * (M * s))) αχ))) +
            chamberStepInteraction ρ μ L k (L * (M * s)) (L ^ k * M) rfl
              (fun y ↦ cubeIndex (L ^ k * M) (L * s) y.1) q α αχ mt (connectedPolymers (L * s))
              (extendFamily _ 𝓐.1.1)
              (chamberPhotonField L k (L * (M * s)) rfl
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦ cθ x.1 l.dir))
              (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) -
            algebraMap ℂ (ExteriorAlgebra ℂ
              (((Fin 3 → ZMod (L * (M * s))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
              (ExteriorAlgebra.algebraMapInv (chamberStepInteraction ρ μ L k (L * (M * s))
                (L ^ k * M) rfl (fun y ↦ cubeIndex (L ^ k * M) (L * s) y.1) q α αχ mt
                (connectedPolymers (L * s)) (extendFamily _ 𝓐.1.1)
                (chamberPhotonField L k (L * (M * s)) rfl
                  (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦
                    cθ x.1 l.dir))
                (fun l ↦ ∑ u, t u * (ĉ u l : ℂ))))) ≤
          4 * hG ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV) := by
  obtain ⟨𝒮, h𝒮, CL, hCL, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, H⟩ :=
    exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le.{u, 0} hρ hρ1 hα0 hα1
  refine ⟨𝒮, h𝒮, CL, hCL, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, fun {CP γP} hCP hγP hP CF γF L _ hLo
    hL1 k hk M s _ _ μ μm hμm0 hμm hμ1 hodd hN3 h4 hM q P αχ _ _ σ _ ĉ e es h Cβ ε tx hes0 hes1 hh
    hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ hes3 h3sc htx cθ Ω hΩ e' ε' α' κ' R₀ 𝓐 mt gF ϑ₀ hLc hgF
    hgγ hϑ₀ hϑ hL hϑM hγM hG κV CK eV εV KV hG0 hκV hKV heV hE hQ x hx t ht ↦ ?_⟩
  have hn : M * (L * s) = L * (M * s) := by ring
  have G := stopTreeGeometry_coarseTorus L k hn hϑ₀ hϑM hγM hκV hKV
  have hc₀ : (0 : ℝ) ≤ count₀ := by
    rw [Polymer.count₀_eq]
    positivity
  have key := H (CP := CP) (γP := γP) hCP hγP hP CF γF L hLo hL1 k hk (L * (M * s))
    (T := L ^ k * (L * (M * s))) rfl μ μm hμm0 hμm hμ1 (L ^ k * M) (L * s) (by ring)
    (dvd_mul_right _ _) hodd hN3 h4 hM q P αχ σ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ
    hcond hP0 hs₄ hecδ hes3 h3sc htx cθ Ω hΩ
    (fun x t ↦ chamberStopLegMap ρ L k (L * (M * s)) rfl μ q α αχ (L ^ k * M) ĉ cθ x t)
    (fun _ _ ↦ rfl) (fun g o ↦ chamberLegPosition L k (L * (M * s)) rfl (L ^ k * M) g o)
    (fun _ _ ↦ rfl) (fun _ hd _ ↦ by simp [chamberLegPosition, hd])
    (fun _ hd ↦ ⟨by simp [chamberLegPosition], by simp [chamberLegPosition, hd]⟩)
    (Finset (Fin 3 → ZMod (L * s))) (fun _ ↦ connectedPolymers (L * s))
    (fun _ X ↦ (univ : Finset (ActivityLeg (L ^ k * (L * (M * s))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2)).filter fun g ↦ g ∈ activityLegs ((Int.castAddHom
        (ZMod (L ^ k * (L * (M * s))))).compLeft (Fin 3)) (L ^ k * M) (L * s) X)
    (fun _ X j ↦ ZMod.setTorusSupDist {(ofLex j).1.1} (polymerUnitNeighbourhood M (L * s) X))
    (fun _ _ X hX i hi o j ↦ G.1 X hX i hi o j) gF ϑ₀ hLc hgF hgγ hϑ₀ hϑ hL
    (fun x X u ↦ localInteraction (fun y : ChamberSite (L ^ k * (L * (M * s))) ↦
        cubeIndex (L ^ k * M) (L * s) y.1)
      (fun b : ChamberSite (L ^ k * (L * (M * s))) × (Fin 2 ⊕ Fin 2) ↦
        (toLex (Sum.inl b, 0) :
          ActivityLeg (L ^ k * (L * (M * s))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (fun b : ChamberSite (L ^ k * (L * (M * s))) × (Fin 2 ⊕ Fin 2) ↦
        (toLex (Sum.inl b, 1) :
          ActivityLeg (L ^ k * (L * (M * s))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) mt
      (fun X ↦ extendFamily _ 𝓐.1.1 X (chamberPhotonField L k (L * (M * s)) rfl
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦ cθ x.1 l.dir),
        fun l ↦ ∑ v, u v * (ĉ v l : ℂ))) X)
    (fun x t j j' ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * s)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (fun y ↦ torusBlockIndex (L ^ k) (L * (M * s)) (siteCast rfl y))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k (L * (M * s)) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦ cθ x.1 l.dir) +
            ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * (L * (M * s))) αχ))
        (chamberSitePhase L k q (chamberPhotonField L k (L * (M * s)) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦ cθ x.1 l.dir) +
            ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * (L * (M * s))) αχ)) -
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * s)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (fun y ↦ torusBlockIndex (L ^ k) (L * (M * s)) (siteCast rfl y))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k (L * (M * s)) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦ cθ x.1 l.dir) +
            chamberSeamField (L ^ k * (L * (M * s))) αχ))
        (chamberSitePhase L k q (chamberPhotonField L k (L * (M * s)) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (M * s))) (Fin 3) ↦ cθ x.1 l.dir) +
            chamberSeamField (L ^ k * (L * (M * s))) αχ))) (ofLex j).1 (ofLex j').1 else 0)
    (fun _ i j ↦ ZMod.torusSupDist (ofLex i).1.1 (ofLex j).1.1)
    (fun _ X ↦ ((((polymerUnitNeighbourhood M (L * s) X : Finset (Fin 3 → ZMod (L * (M * s)))) ×ˢ
      polymerUnitNeighbourhood M (L * s) X).sup fun p ↦ ZMod.torusSupDist p.1 p.2 : ℕ) : ℝ))
    (fun _ X ↦ Polymer.size (L * s) X) hG κV CK eV εV KV hG0 (hc₀.trans hKV) heV hE
    (fun _ _ t _ X _ S hS g hg ↦ mem_filter.2 ⟨mem_univ _,
      Extraction.subset_activityLegs_of_repr_localInteraction_ne_zero 𝓐 _ mt X _ S hS g hg⟩)
    (fun _ _ j ↦ G.2.1 j) (fun _ _ X hX i j ↦ G.2.2.1 X hX i j)
    (fun _ _ X hX ↦ G.2.2.2.1 X hX) (fun _ _ X hX ↦ G.2.2.2.2.1 X hX)
    (fun _ _ j ↦ G.2.2.2.2.2 j) hQ x hx t ht
  rw [gaussianForm_add_stepInteraction_sub_eq_barredRows_add_sum_map ρ L k (L * (M * s)) rfl μ q α
    αχ (L ^ k * M) ĉ cθ x (fun y ↦ cubeIndex (L ^ k * M) (L * s) y.1) mt
    singleton_mem_connectedPolymers (extendFamily _ 𝓐.1.1) t]
  exact key

open Classical in
/-- HYPOTHESIS ADDED, said first: the smoothness `hβ` of the admitted probes (as N1's discharger).
WEAKER THAN THE PRINT, said first: the ceiling and `N_Θ` existential; `μ₋ = L^{-3}`, the print's
lower mass (l.14696-14699). **The first line of eq:interacting-differentiated-norms and the tree
smallness at the leaf's data** (QED3.tex 31a47c5 prop:interacting-differentiated-norms
l.18521-18536 under eq:interacting-tree-smallness, at the data of eq:rgfl-physical-scales
l.13338-13342 and eq:rgfl-reference-stop l.13484-13491), a THEOREM: in the binder order of the
join's named premise N5 (no constant is chosen before `L`; the constants `C^F₀`, `γ^F₀` of N1's rows
and those of `exists_treeRootNorm_stopInteraction_le` are fixed inside, before `L`, ruling 496), for
the interaction `V_+` of N5's `let` text: `L^{-3} ≤ μ_* = L^k m̂(K)`, and there are
`ϑ₀ ∈ [0, θ_CT/2]` and `r̄` with the tree smallness `α_G r̄ ≤ 1/2` at `μ₋ = L^{-3}` and
`ρ_G(V_+(t; x); w_δ) ≤ r̄` at `h_G = 1 + √((1 - L⁻¹)⁻¹ + L³)` for every field of `Ω_sf` and every
mark `|t|_∞ ≤ t_x`. Proof: `exists_treeRootNorm_stopInteraction_le` at `α = 399/400`,
`C^F = γ^F = 1`, `μ₋ = μ = μ_*` there, `γ^F = γ^F₀/8`, N1's `ϑ₀`, `C_K`, `K_V = K₀`; the activity
bound from `exists_chargeCeiling_referenceTail_stopActivity_of_topPair` at `p_s = 19`,
`a = 5 h_L h_G ≤ e_*^{-1/4+ε}`; the quadratic row from
`eventually_exists_chargeCeiling_stopKernelRows_leafData`; the closed conditions from the joint
regime theorem `eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData`, the
frame's leaf regime theorem `exists_chargeCeiling_topPairFrame_closedConditions_leafData` and
`stopCoarseWindow_of_le`; the regime rows `5 h_L h_G ≤ e_*^{-1/4+ε}`
(`tendsto_rpow_neg_nhdsGT_zero`) and the tree smallness (`treeSmall_eventually`) below one
ceiling; `L^{-3} < μ_*` from
`inv_pow_three_lt_pow_stopLevel_mul_depthMass_and_le_inv`. No mass gap is claimed. -/
theorem eventually_exists_treeRootNorm_stopInteraction_le_leafData {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν)) :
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
      (L : ℝ)⁻¹ ^ 3 ≤ (L : ℝ) ^ k * depthMass L mbar K ∧
      ∃ ϑ₀ rbar : ℝ, 0 ≤ ϑ₀ ∧ ϑ₀ ≤ (L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2 ∧
        (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
          (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3) * rbar ≤ 1 / 2 ∧
        ∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx) →
          ExteriorAlgebra.treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹))
            (ExteriorAlgebra.diamWeight ϑ₀ (fun i j : ((Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
              ZMod.torusSupDist (ofLex i).1.1 (ofLex j).1.1)) (Vp x t) ≤ rbar := by
  obtain ⟨𝒮, h𝒮, CL, hCL, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, HB⟩ :=
    exists_treeRootNorm_stopInteraction_le.{0} hρ hρ1.le (α := 399 / 400) (by norm_num)
      (by norm_num)
  obtain ⟨CF₀, HT1⟩ :=
    (eventually_exists_chargeCeiling_stopKernelRows_leafData hρ hρ1 adm β hβ).exists
  obtain ⟨γF₀, HT2, hγF₀⟩ := (HT1.and (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 8 * γ₀))).exists
  intro L _ hL hLfl κb _ bE hbE
  have hL8 : 4 ^ 8 ≤ L := (leafData_flowParameters hLfl).1
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hγF0 : 0 < γF₀ := hγF₀.1
  have hgF : 0 < γF₀ / 8 := by positivity
  have hgγ : γF₀ / 8 ≤ γ₀ := by linarith [hγF₀.2]
  have hκ0 : 0 ≤ decay₀ := by
    unfold decay₀
    positivity
  have hc₀ : (0 : ℝ) ≤ count₀ := by
    rw [Polymer.count₀_eq]
    positivity
  refine (exists_photonConstants (ι := Fin 3) (by norm_num : (0 : ℝ) ≤ 399 / 400)
    (by norm_num : (399 / 400 : ℝ) < 1) L hL bE).elim fun CP hP₁ ↦ hP₁.elim fun γP hP ↦ ?_
  have hCP : 0 ≤ CP := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hP.1
  have hC₀ : 0 ≤ terminalCalibConst CP γP 1 1 :=
    zero_le_one.trans (one_le_terminalCalibConst CP γP zero_le_one one_pos)
  obtain ⟨c₁, hc₁, HR⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ es : ℝ, 0 < es → es ≤ c₁ →
      5 * (6 * CL * (24 / (γF₀ / 8)) ^ 3) * (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)) ≤
        es ^ (-1 / 4 + orderedEpsilon) ∧
      (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
          (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3) *
        (4 * (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)) ^ 2 *
            (226 * responseScaleConst (3 * responseScaleConst CF₀ γF₀) (γF₀ / 2) ^ 2) *
            es ^ (2 * orderedEpsilon) +
          650 * count₀ * es ^ (1 / 4 - 7 * orderedEpsilon)) ≤ 1 / 2 := by
    have h1 := (tendsto_rpow_neg_nhdsGT_zero (by norm_num [orderedEpsilon] :
      (-1 / 4 + orderedEpsilon : ℝ) < 0)).eventually_ge_atTop
      (5 * (6 * CL * (24 / (γF₀ / 8)) ^ 3) * (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)))
    have h2 := treeSmall_eventually (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 *
        ((L : ℝ)⁻¹ ^ 3)⁻¹ * (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3)
      (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹))
      (226 * responseScaleConst (3 * responseScaleConst CF₀ γF₀) (γF₀ / 2) ^ 2) count₀
      orderedEpsilon (by norm_num [orderedEpsilon]) (by norm_num [orderedEpsilon])
    obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and h2)
    have hc0 : (0 : ℝ) < c := hc
    exact ⟨c / 2, by linarith, fun es hes hle ↦ hsub ⟨hes, by linarith⟩⟩
  filter_upwards [HT2 L hL hLfl bE hbE,
    eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData hρ hρ1 hL hLfl bE hbE,
    exists_chargeCeiling_topPairFrame_closedConditions_leafData hL hLfl,
    exists_chargeCeiling_referenceTail_stopActivity_of_topPair hρ hρ1 L hL bE hbE hLfl,
    eventually_le_natCast_pow hL1 M₀, eventually_sixteen_le_mul_pow hgF hL2,
    eventually_ge_atTop 1] with m HTm HSm HFm HEm hM₀ h16 hm1
  intro mbar hmbar hmbar1 p hp z r hβz hr B hB hB₁ hB₂
  obtain ⟨e₁, he₁, HTe⟩ := HTm mbar hmbar hmbar1 p hp z r hβz hr B hB hB₁ hB₂
  refine (HSm mbar hmbar hmbar1 r hr 𝒮 0 0 0 (terminalCalibConst CP γP 1 1) 0 1 cδ 0 0
    (by linarith) le_rfl hC₀ le_rfl one_pos hcδ le_rfl (by norm_num)).elim fun cs hcs ↦
    hcs.2.2.elim fun eS heS ↦ ?_
  refine (HFm mbar hmbar hmbar1 r B hr hB 0 0 0 1 1 le_rfl le_rfl one_pos one_pos
    (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) rfl).elim fun eF heF ↦ ?_
  obtain ⟨ē, hē, HE⟩ := HEm ((19 : ℕ) : ℝ)
  have hh1 : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 (by linarith)
  refine ⟨min (min e₁ eS) (min eF (min (ē / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ))
      (c₁ / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)))),
    lt_min (lt_min he₁ heS.1) (lt_min heF.1 (lt_min (div_pos hē hsh) (div_pos hc₁ hsh))),
    fun e he heΘ vK Tr ℓ _ hvK hTr hℓ ↦ ?_⟩
  have he1 : e ≤ e₁ := heΘ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have heS' : e ≤ eS := heΘ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have heF' : e ≤ eF := heΘ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heE : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ ē := (le_div_iff₀ hsh).1
    (heΘ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hec : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ c₁ := (le_div_iff₀ hsh).1
    (heΘ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨N₁, hN₁⟩ := HTe e he he1 vK Tr ℓ hvK hTr hℓ
  refine ⟨max N₁ 3, fun N hN w hw K k₀ hKN hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ ↦ ?_⟩
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  have hK3 : 3 ≤ K := by omega
  have hR := hN₁ N (le_of_max_le_left hN) w hw K k₀ hKN hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
  have hS := heS.2 e he heS' vK Tr N K hvK hTr hKN hK3 k₀ hk₀
  have hF := heF.2 e he heF' vK Tr N K ℓ hvK hTr hℓ hKN hK3 k₀ hk₀
  have hqf : q = fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) := funext hq
  subst hqf hh hCβ
  have hS1 := hS.2.1
  have hS3 := hS.2.2.2.1
  have hS5 := hS.2.2.2.2.2.1
  have hS16 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS17 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS20 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS22 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hF1 := hF.2.1
  have hF2 := hF.2.2.1
  have hF8 := hF.2.2.2.2.2.2.2.2.1
  have hF10 := hF.2.2.2.2.2.2.2.2.2.2.1
  have hF11 := hF.2.2.2.2.2.2.2.2.2.2.2.1
  have hF12 := hF.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF13 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF14 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF15 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF16 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF17 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF18 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF25 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh0 : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by linarith
  obtain ⟨hah, hqe⟩ := le_and_le_mul_sqrt_of_eq_div (Nat.cast_nonneg _) he.le
    (Nat.one_le_cast.2 hL1.le) hF17 hF18
  have hCβ0 : 0 < 2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
      (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
        3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * B := by
    positivity
  have hcw := stopCoarseWindow_of_le (k := k₀ + 1) hL hL5 hm1
    (by omega : 1 ≤ chamberFlowSide L m Tr K (k₀ + 1)) hM₀
  have hsum : ∀ (t : ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) → ℂ) l,
      ((L ^ (k₀ + 1) : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
        ‖t‖ * (2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
          (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
            3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * B / e) := fun t l ↦
    natCast_mul_norm_sum_coe_smul_marks_le (N := L ^ (k₀ + 1)) hF14 hF11 hF12 he
      (pow_pos (by omega) _) hB hr (hβ p hp) hβz hB₁ hB₂ hah _ hw _ hF15 ĉ hĉ t l
  have h3sc : 3 * ((L ^ (k₀ + 1) * L ^ m : ℕ) : ℝ) *
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) ≤
        ((L ^ (k₀ + 1) : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hS20 (Nat.cast_nonneg (L ^ (k₀ + 1)))
    rw [mul_one] at h
    calc 3 * ((L ^ (k₀ + 1) * L ^ m : ℕ) : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) =
        ((L ^ (k₀ + 1) : ℕ) : ℝ) * (3 * ((L ^ m : ℕ) : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon)) := by
          push_cast
          ring
      _ ≤ ((L ^ (k₀ + 1) : ℕ) : ℝ) := h
  have hesc : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ≤ c₁ := hqe.trans hec
  have HRe := HR _ (Real.exp_pos _) hesc
  have hEa := HE mbar hmbar hmbar1 e he heE vK Tr hvK hTr N K hKN hK3 k₀ hk₀ (β p) z
    ((L : ℝ) ^ (-(N : ℤ))) r B hF11 hF12 hr hB (hβ p hp) hβz hB₁ hB₂ hF13 (ℓ * L ^ N) w hF14
    hw (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) hF15 _ e _ hh0 he hF17 hF18 rfl
    ĉ hĉ (depthLogCharge L vK (K - (k₀ + 1)) ^ 19) hS3 hF25
    (5 * (6 * CL * (24 / (γF₀ / 8)) ^ 3) * (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)))
    (by positivity) HRe.1
  have hμ3 := (inv_pow_three_lt_pow_stopLevel_mul_depthMass_and_le_inv hL1
    (by linarith : (0 : ℝ) < vK) hF2 hTr hK3 hmbar).1
  rw [← hk₀] at hμ3
  have hM0 : (0 : ℝ) < ((L ^ m : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos (by omega) m)
  have hϑ0 : 0 ≤ min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2)
      (min (γF₀ / 2 / 8) (1 / ((L ^ m : ℕ) : ℝ))) := le_min (by positivity) (le_min (by positivity)
    (by positivity))
  have hϑg : min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2)
      (min (γF₀ / 2 / 8) (1 / ((L ^ m : ℕ) : ℝ))) ≤ γF₀ / 8 / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (le_of_eq (by ring)))
  have hϑM : min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2)
      (min (γF₀ / 2 / 8) (1 / ((L ^ m : ℕ) : ℝ))) * ((L ^ m : ℕ) : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hM0.le).trans
      (le_of_eq (one_div_mul_cancel hM0.ne'))
  intro k F tx pt Ωsf P' μs mtc Cf Dop Iw Vp
  have htx : tx < Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) /
      (√((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) * (2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
        (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
          3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * B)) :=
    div_lt_div_of_pos_left (Real.rpow_pos_of_pos (Real.exp_pos _) _) (by positivity)
      (by linarith)
  have HL := HB (CP := CP) (γP := γP) hCP hP.2.1 hP.2.2.2.1 1 1 L hL hL1 (k₀ + 1) (by omega)
    (L ^ m) (chamberFlowSide L m Tr K (k₀ + 1)) ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K)
    ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) hS1 le_rfl (hF10 (k₀ + 1) le_rfl)
    hcw.2.2.1 hcw.2.2.2.1 hcw.2.2.2.2.1 hcw.2.2.2.2.2
    (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) (depthLogCharge L vK (K - (k₀ + 1)) ^ 19)
    (αχ (k₀ + 1)) ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) (fun c ↦ ĉ c) e
    (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) _ _ orderedEpsilon tx (Real.exp_pos _) hF16
    hh0 hCβ0 hqe (by norm_num [orderedEpsilon]) (abs_of_pos (Real.exp_pos _)).le hsum hS5 hS3
    hS22 hS16 hS17 h3sc htx
    (fun θ μ ↦ θ μ / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
      ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))) Ωsf (fun x hx ↦ hx.2)
    _ _ _ _ _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
      (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1))
    mtc (γF₀ / 8) _ (6 * CL * (24 / (γF₀ / 8)) ^ 3) hgF hgγ hϑ0 hϑg le_rfl hϑM h16
    (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)) (7 * decay₀ + 7)
    (226 * responseScaleConst (3 * responseScaleConst CF₀ γF₀) (γF₀ / 2) ^ 2)
    (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) orderedEpsilon count₀ (by positivity)
    (by linarith) le_rfl (Real.exp_pos _) (fun x hx X _ u hu ↦ hEa.2.1 x hx X u hu) hR.1
  exact ⟨hμ3.le, _, _, hϑ0, min_le_left _ _, HRe.2, fun x hx t ht ↦ HL x hx t ht⟩

open Classical in
/-- WEAKER THAN THE PRINT, said first: the twist on the box `[-π, π]³` of `Ω_sf` in the ratio
identity (the print has `θ ∈ ℝ³`, l.18101-18104); the covariance at the print's lower mass
`μ₋ = L^{-3}` (l.14696-14699); `P5` has no print line. REDUCTION at one leaf datum, premises
named first: (HD) the determinant part analytic on `𝔻(t_x^+)` (the conclusion of
`exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData`) and (HB) the first line of
eq:interacting-differentiated-norms with the tree smallness (the conclusion of
`eventually_exists_treeRootNorm_stopInteraction_le_leafData`), both in those statements' text,
with `0 < √h C_β`. **The logarithm package of the terminal ratio at one leaf datum** (QED3.tex
31a47c5 prop:interacting-factor l.18094-18107, the tree representation l.18991-18995): the body of
the join's named premise N5 in its `let` form at that datum, for `G = D + W - W(0)`. Proof:
`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_of_mem` (`S_hG`), `rfl` (`hrep`),
`measurable_add_treeLog_sub_leafData` (`P4`) and `exists_norm_exp_treeLog_le_leafData_of_line`
(`P5`, the determinant part continuous on the closed polydisc of radius `r_t = t_x/4 < t_x^+`). -/
theorem stopLog_package_of_treeRootNorm_leafData {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m Tr K : ℕ) (vK mbar : ℝ) (k₀ : ℕ) (q : ℕ → ℝ)
    (hq : ∀ i, q i = Real.exp (-depthLogCharge L vK (K - i)))
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (hαχ : ∀ i, αχ i = fun _ ↦ Real.pi / q i)
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ) (h Cβ : ℝ) (hc0 : 0 < √h * Cβ)
    (HD :
    AnalyticOnNhd ℂ (fun t : ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) → ℂ ↦
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K (k₀ + 1)),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m Tr K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m Tr K j))
          (fun j X ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m Tr K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m Tr K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m Tr K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K j) j
            (depthMass L mbar K) (q j) (αχ j))
          (k₀ + 1) X (fun l ↦ ∑ c : ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)),
            t c * (ĉ c l : ℂ)))
      (Set.univ.pi fun _ : ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) ↦
        Metric.ball (0 : ℂ) (q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ))))
    (HB :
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
      (L : ℝ)⁻¹ ^ 3 ≤ (L : ℝ) ^ k * depthMass L mbar K ∧
      ∃ ϑ₀ rbar : ℝ, 0 ≤ ϑ₀ ∧ ϑ₀ ≤ (L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2 ∧
        (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
          (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3) * rbar ≤ 1 / 2 ∧
        ∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx) →
          ExteriorAlgebra.treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹))
            (ExteriorAlgebra.diamWeight ϑ₀ (fun i j : ((Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
              ZMod.torusSupDist (ofLex i).1.1 (ofLex j).1.1)) (Vp x t) ≤ rbar) :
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
          (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t x)‖ ≤ Bt) := by
  obtain ⟨hμ3, ϑ₀, rbar, hϑ0, hϑ, hsmall, hline⟩ := HB
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hμe : (L : ℝ)⁻¹ ^ 3 ≤ 12 * Real.exp 1 := by
    have h1 : (L : ℝ)⁻¹ ^ 3 ≤ 1 :=
      pow_le_one₀ (inv_nonneg.2 hL0.le) (inv_le_one_of_one_le₀ (by exact_mod_cast hL1.le))
    have h2 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have ha0 : 0 < q (k₀ + 1) ^ (3 * orderedEpsilon) := by
    rw [hq]
    exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  intro k F tx rt pt Ωsf mt εv Ystop P' μs mtc Cf Dop Iw Vp W D
  have htx0 : 0 < tx := div_pos ha0 (by linarith)
  have hrt : rt ≤ tx := div_le_self htx0.le (by norm_num)
  have hrtp : rt < q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ) :=
    hrt.trans_lt (div_lt_div_of_pos_left ha0 hc0 (by linarith))
  refine ⟨fun t x ↦ D t + W x t - W x 0, fun t ht θ hθ A hA ↦ ?_, fun x _ t _ ↦ rfl,
    fun t ↦ ?_, ?_⟩
  · exact chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_of_mem hρ0 hρ1 L hL hL1 bE m
      Tr K vK mbar k₀ q hq αχ hαχ F ĉ pt tx (pow_pos (inv_pos.2 hL0) 3) hμ3 hμe hϑ0 hϑ
      (fun _ i j ↦ ZMod.torusSupDist (ofLex i).1.1 (ofLex j).1.1) hsmall
      (fun θ' hθ' A' hA' t' ht' ↦ hline (θ', A') ⟨hθ', hA'⟩ t' fun b ↦ (ht' b).le) t ht θ hθ A hA
  · exact measurable_add_treeLog_sub_leafData (ρ := ρ) L hL bE m Tr K vK mbar k₀ q αχ F ĉ
      D t
  · exact exists_norm_exp_treeLog_le_leafData_of_line hρ0 hρ1 L hL hL1 bE m Tr K vK mbar k₀
      q hq αχ hαχ F ĉ pt rt (pow_pos (inv_pos.2 hL0) 3) hμ3 hμe hϑ0 hϑ
      (fun _ i j ↦ ZMod.torusSupDist (ofLex i).1.1 (ofLex j).1.1) hsmall
      (fun x hx t ht ↦ hline x hx t fun b ↦ (ht b).trans hrt)
      (HD.continuousOn.mono fun t ht i _ ↦ mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 (ht i trivial)).trans_lt hrtp))

open Classical in
/-- HYPOTHESIS ADDED, said first: the smoothness `hβ` of the admitted probes (`β p μ ν` is `C^∞`
for `adm p`), which N5's text does not bind; the join's leaf supplies it (its probe class is smooth
with compact support), as for N1's discharger `stopKernelRows_oneCellLog_of_contDiff`.
WEAKER THAN THE PRINT, said first: the twist on the box `[-π, π]³` of `Ω_sf` in the ratio identity
(the print has `θ ∈ ℝ³`, l.18101-18104; N5 reads the box); the covariance at the print's lower mass
`μ₋ = L^{-3}` (l.14696-14699); `P5` has no print line (a premise of the frame).
**The logarithm of the terminal ratio at the leaf's data: the join's named premise N5** (QED3.tex
31a47c5 prop:interacting-factor l.18094-18107, eq:interacting-terminal-ratio, the tree
representation l.18991-18995, eq:interacting-tree-interaction l.18499-18513,
prop:interacting-differentiated-norms l.18521-18536, at the data of eq:rgfl-physical-scales
l.13338-13342 and eq:rgfl-reference-stop l.13484-13491), a THEOREM. The statement is, token for
token, the `let` form of N5: the left-hand
side of the conversion `stopLog_package_iff_compact` (ReferenceStopFieldJoinPremises, QED-TWIN's
branch), with `S_hG` on all of `Ω_sf` (ruling 481), for `G = D + W - W(0)`. Proof: the package at
one leaf datum `stopLog_package_of_treeRootNorm_leafData` (`S_hG`, `hrep`, `P4`, `P5`), its
premises the first line of eq:interacting-differentiated-norms with the tree smallness
(`eventually_exists_treeRootNorm_stopInteraction_le_leafData`) and the analyticity of `D` on
`𝔻(t_x^+)` (`exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData`), the ceiling their
minimum and `N_Θ` the maximum of theirs and `3`. UNIFORMITY
in `L` (ruling 496): N5 reads no constant chosen before `L` (its `C^F₀`, `γ^F₀` are unused); the
constants fixed inside before `L` (those of `exists_treeRootNorm_stopInteraction_le` and N1's
`C^F₀`, `γ^F₀`) do not depend on `L`, and every constant depending on `L` enters only the eventual
set in `m`, the charge ceiling and `N_Θ`, all after `L`. JOINT WITNESS (rulings 452, 454): the
hypotheses `0 < ρ < 1`, `hβ` are those of `stopKernelRows_oneCellLog_of_contDiff`, met together with
N5's probe premises and a leaf datum below every ceiling by
`stopKernelRows_oneCellLog_of_contDiff_witness`; no hypothesis is regime-dependent (the regime rows
are discharged inside). No mass gap is claimed. -/
theorem stopLog_package_of_contDiff {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν)) :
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
          (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t x)‖ ≤ Bt) := by
  refine Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ?_
  intro L _ hL hLfl κb _ bE hbE
  have hL13 : 13 ≤ L := le_trans (by norm_num) (leafData_flowParameters hLfl).1
  have hL1 : 1 < L := by omega
  filter_upwards [eventually_exists_treeRootNorm_stopInteraction_le_leafData hρ hρ1 adm β hβ L hL
      hLfl bE hbE, exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData hρ hρ1.le hL hL13]
    with m HBm HDm
  intro mbar hmbar hmbar1 p hp z r hβz hr B hB hB₁ hB₂
  obtain ⟨e₁, he₁, HBe⟩ := HBm mbar hmbar hmbar1 p hp z r hβz hr B hB hB₁ hB₂
  obtain ⟨e₂, he₂, HDe⟩ := HDm mbar hmbar hmbar1
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun e he heΘ vK Tr ℓ _ hvK hTr hℓ ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := HBe e he (heΘ.trans (min_le_left _ _)) vK Tr ℓ hvK hTr hℓ
  refine ⟨max N₁ 3, fun N hN w hw K k₀ hKN hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ ↦ ?_⟩
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  have hK3 : 3 ≤ K := by omega
  have hh0 : (0 : ℝ) < h := by
    rw [hh]
    exact Nat.cast_pos.2 (pow_pos (by omega) _)
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    positivity
  exact stopLog_package_of_treeRootNorm_leafData hρ.le hρ1.le L hL hL1 bE m Tr K vK mbar k₀ q hq
    αχ hαχ ĉ h Cβ (mul_pos (Real.sqrt_pos.2 hh0) hCβ0)
    (HDe e he (heΘ.trans (min_le_right _ _)) vK Tr N K ℓ hvK hTr hℓ hKN hK3 k₀ hk₀ q hq
      αχ hαχ (β p) z r B hr hB (hβ p hp) hβz hB₁ hB₂ w hw
      (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L))
      (fun c hc μ ↦ Finset.mem_range.1 (Fintype.mem_piFinset.1 hc μ)) ĉ hĉ h Cβ hh hCβ)
    (hN₁ N (le_of_max_le_left hN) w hw K k₀ hKN hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ)

end AbelianGauge

/-- info: 'AbelianGauge.gaussianForm_add_stepInteraction_sub_eq_barredRows_add_sum_map'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.gaussianForm_add_stepInteraction_sub_eq_barredRows_add_sum_map

/-- info: 'AbelianGauge.stopTreeGeometry_coarseTorus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopTreeGeometry_coarseTorus

/-- info: 'AbelianGauge.exists_treeRootNorm_stopInteraction_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_treeRootNorm_stopInteraction_le

/-- info: 'AbelianGauge.eventually_exists_treeRootNorm_stopInteraction_le_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_treeRootNorm_stopInteraction_le_leafData

/-- info: 'AbelianGauge.stopLog_package_of_treeRootNorm_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopLog_package_of_treeRootNorm_leafData

/-- info: 'AbelianGauge.stopLog_package_of_contDiff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopLog_package_of_contDiff
