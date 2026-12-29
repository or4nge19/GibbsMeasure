/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceProjectedScalarBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopActivityProjected
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceThetaSeamStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRatioSeveralMarksFlowStop

/-!
# The statements at the top tuned pair at the leaf's data, the mass window discharged

QED3.tex 31a47c5, thm:rgfl-common-pair (l.13749–13793): the reference torus is run from the top
tuned pair `P_N(e)` at the projection of the top system, and its masses obey the scalar bounds
`|m_j| ≤ ⅛ e_j^{3/4-8ε}` up to its stop (`eventually_exists_chargeCeiling_projectedScalarBounds`,
no premise). The statements of the reference frame at the top tuned pair took the mass window
`|m_j| ≤ e_j^{3/4-8ε}` of that trajectory as a premise; here each is stated at the leaf's data
(`r = 2`, `ε = ε̄ = 1/200`, `α = 399/400`, `κ_d = 7 decay₀ + 7`, `p₀ = 9`, the charge `e_L` with
`v_K = -log(e_L √h)`, `T_r + 1 = m + i_0`, `K = N_L + ⌊log_L m̄⁻¹⌋ ≥ 3`, `0 < m̄ ≤ 1`, below one
ceiling on `e_L √h`) with that premise discharged, the regime of the flow derived from the ceiling
(`exists_chargeCeiling_leafData_regime`). Every other premise is kept, in its statement's order.

* `exists_chargeCeiling_referenceTail_stopActivity_of_topPair`: the activity premises of the
  reference frame at the reference trajectory's absorbed activity and terminal mass.
* `exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_leaf`: the stop
  identity at the marks of the reference torus run from the top tuned pair.
* `exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_topPair`: the factor statement
  (prop:interacting-factor) at a level of the reference trajectory.

The premise `hwin` of the reference-root frame at the top tuned pair
(`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog`) is, at the leaf's
data, the conclusion of `eventually_exists_chargeCeiling_projectedScalarBounds` with the factor `⅛`
dropped. That frame is not restated here: a restatement at the leaf's data exceeds the default
heartbeat budget of one declaration.

Nothing here is a claim about a mass gap.

## References

* QED3.tex 31a47c5: l.13749–13812, l.18078–18106, l.18465–18497, l.19335–19345.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

section TopPairActivity

open Finset Filter Topology ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  CubicalCochain EuclideanSpace
open scoped ContDiff
open Extraction Polymer
open Classical in
/-- NO WINDOW PREMISE. As `exists_chargeCeiling_referenceTail_stopActivity_of_projected`, said
first there (one charge ceiling of its own; `κ_V = κ_d`, `d_M = d`; derivative elements by
existence; the Hölder part of the marked field not used; the photon fluctuation family only), at
the leaf's data (`r = 2`, `ε = ε̄`, `α = 399/400`, `κ_d = 7 decay₀ + 7`, `p₀ = 9`; the charge `e_L`
with `v_K = -log(e_L √h)`, `T_r + 1 = m + i_0`, `K = N_L + ⌊log_L m̄⁻¹⌋ ≥ 3`, one ceiling on
`e_L √h`, the regime of the flow derived from it). **The activity premises of the reference frame
at the trajectory of the reference torus run from the top tuned pair** (QED3.tex 31a47c5
l.18465–18497, thm:rgfl-common-pair l.13749–13793): the mass sequence `μ` is the trajectory's own
(the masses produced at the projected photon family from the top tuned pair) and the terminal mass
is its value `m_* = μ_{k_*}` at the stop. The premise of the mass window is DISCHARGED by
`eventually_exists_chargeCeiling_projectedScalarBounds` (at the stop with the print's `⅛`,
l.13807–13812, here used without it). Conclusion: verbatim that of
`exists_chargeCeiling_referenceTail_stopActivity_of_projected` at these objects. No mass gap is
claimed. -/
theorem exists_chargeCeiling_referenceTail_stopActivity_of_topPair {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ᶠ m in atTop, ∀ ps : ℝ, ∃ ē : ℝ, 0 < ē ∧
    ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ eL : ℝ, 0 < eL →
    eL * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
    ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (eL * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
    Tr + 1 = m + depthSizeExp L 2 vK 0 →
    ∀ (NL K : ℕ), K = NL + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m 2 Tr K vK →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (wl : ProbeLattice),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ : ℝ, 0 < h → 0 < e →
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) = e * √(η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
          η
          (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ pt : ℝ, 0 ≤ pt → pt ≤ depthLogCharge L vK (K - (k₀ + 1)) ^ ps →
      ∀ a : ℝ, 0 ≤ a → a ≤ Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 / 4 +
        orderedEpsilon) →
    let μ : ℕ → ℝ := fun i ↦
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
    let mt : ℂ := ((μ (k₀ + 1) : ℝ) : ℂ)
    let tx : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) / (1 + √h *
      Cβ)
    let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ)) :=
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) pt
    let bM := Pi.basisFun ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
    let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) →
        Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) →
        Finset (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
          (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) :=
      fun _ X ↦ univ.filter fun g ↦ g ∈ activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
        (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).compLeft (Fin 3))
          (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X
    let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) →
        Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
            ℂ) :=
      fun x X u ↦ localInteraction
        (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ↦
          cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) y.1)
        (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ×
            (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
              chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ×
            (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
              chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mt
        (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
          (chamberFlowProjectedFamily L hL m Tr K bE) μ (k₀ + 1)).1.1 X
          (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
                chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦
              x.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
                ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))),
            fun l ↦ ∑ u' : ↥F, u u' * (ĉ u' l : ℂ))) X
    let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) :=
      fun c ↦ ((univ : Finset (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1)))))).filter fun y ↦
          ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
        (torusCoarse (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
    let 𝒳P : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F →
        Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1)))) :=
      fun _ c ↦ univ.filter fun X ↦
        ¬Disjoint X ((Q c).image (cubeIndex (L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1))))
    (∀ x ∈ Ωsf, ∀ X, ∀ S, DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) ∧
      (∀ x ∈ Ωsf, ∀ X, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ a) (E x X u) ≤
          Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 / 4 - 7 * orderedEpsilon) *
            Real.exp (-((7 * decay₀ + 7) * size (L * chamberFlowSide L m Tr K (k₀ + 1)) X))) ∧
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
        bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X) ∧
      ∃ (DEf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F →
          Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
              ℂ))
        (DDEf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F → ↥F →
          Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
              ℂ)),
        (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
            (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c)) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
            (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
          ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr
              (E x X (Function.update (Function.update t c' z) c w)) S)
            (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          DifferentiableOn ℂ
            (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S)
            (Metric.closedBall (t c') (tx / 2))) ∧
        (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
          bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
          bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X) ∧
        (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, X ∉ 𝒳P x c →
          DEf x c X t = 0) ∧
        ∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X,
          X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0  := by
  obtain ⟨hL8, hL2400, hL2, hκd, hε0, hε1, hεα, hα0, hα1, h18⟩ := leafData_flowParameters hLfl
  filter_upwards [exists_chargeCeiling_referenceTail_stopActivity_of_projected hρ hρ1.le L hL hL8
    hL2400 hα0 hα1 bE hbE hLfl
    (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα,
    eventually_exists_chargeCeiling_projectedScalarBounds hρ hρ1 L hL hLfl bE hbE] with m H₁ H₂
  intro ps
  obtain ⟨ē₁, hē₁, H₁⟩ := H₁ 9 ps
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_chargeCeiling_leafData_regime hL2 m
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁ (lt_min hē₂ hē₃),
    fun mbar hmbar hmbar1 eL heL hce vK Tr hvK hTr NL K hKN hK3 ↦ ?_⟩
  obtain ⟨hvK15, hscale, h31, hsi, hsd, -, hEv⟩ := H₃ mbar eL vK Tr K hmbar heL
    (hce.trans ((min_le_right _ _).trans (min_le_right _ _))) hvK hTr hK3
  have W := H₂ mbar hmbar hmbar1 eL heL (hce.trans ((min_le_right _ _).trans (min_le_left _ _)))
    vK Tr hvK hTr NL K hKN hK3
  have hw : ∀ i ≤ stopLevel L m 2 Tr K vK,
      |(chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1| ≤
        Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * orderedEpsilon) :=
    fun i hi ↦ (W i hi).1.trans
      (mul_le_of_le_one_left (Real.rpow_nonneg (Real.exp_pos _).le _) h18)
  intro k₀ hk₀ β z η r B hη hη1 hr0 hB hβ hβz hB₁ hB₂ hsep p wl hnp hadm F hF h e Cβ hh he hes has
    hCβ ĉ hĉ pt hpt0 hpt a ha0 ha μ mt
  exact H₁ 2 Tr K vK mbar (le_trans (by norm_num) hvK15) le_rfl hscale h31 hsi hsd hmbar
    ((hEv _).trans (hce.trans (min_le_left _ _))) k₀ hk₀ β z η r B hη hη1 hr0 hB hβ hβz hB₁ hB₂
    hsep p wl hnp hadm F hF h e Cβ hh he hes has hCβ ĉ hĉ pt hpt0 hpt a ha0 ha μ
    (fun i hi ↦ hw i hi.le) mt
    ((Complex.norm_real _).trans_le ((Real.norm_eq_abs _).trans_le (hw _ hk₀.le)))

end TopPairActivity

section TopPairStopIdentity

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ContDiff
open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven
/-- NO WINDOW PREMISE. As
`exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_topPair` (the photon
fluctuation family only), at the leaf's data (`r = 2`, `ε = ε̄`, `α = 399/400`,
`κ_d = 7 decay₀ + 7`, `p₀ = 9`; the charge `e_L` with `v_K = -log(e_L √h)`, `T_r + 1 = m + i_0`,
`K = N_L + ⌊log_L m̄⁻¹⌋ ≥ 3`, one ceiling on `e_L √h`, the regime of the flow derived from it).
**The stop identity at the antiperiodic base of the reference torus run from the top tuned pair**
(QED3.tex 31a47c5 eq:interacting-terminal-ratio l.18095–18098, thm:term-density l.14140–14152,
thm:rgfl-common-pair l.13749–13793). The premise of the mass window at the projected sequence is
DISCHARGED by `eventually_exists_chargeCeiling_projectedScalarBounds`. Conclusion: verbatim that of
`exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_topPair` at these
objects. No mass gap is claimed. -/
theorem exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_leaf
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
    ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ eL : ℝ, 0 < eL →
    eL * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
    ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (eL * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
    Tr + 1 = m + depthSizeExp L 2 vK 0 →
    ∀ (NL K : ℕ), K = NL + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      let Z := chamberFlowProjectedFamily L hL m Tr K bE
      let mIn := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
        ρ bE mbar ((9 : ℕ) : ℝ) 2).1
      let εIn := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
        ρ bE mbar ((9 : ℕ) : ℝ) 2).2
      ∀ j : ℕ, j + 1 = stopLevel L m 2 Tr K vK →
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (j + 1))) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * ((L ^ (j + 1) : ℕ) : ℝ) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (j + 1)))))
          (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (j + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (j + 1)))) η
          (referenceCellForm pc η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ ej mj : ℕ → ℝ, ej 0 = Real.exp (-depthLogCharge L vK K) → mj 0 = depthMass L mbar K →
      ∀ vt : ℝ, vt = depthLogCharge L vK (K - (j + 1)) →
      ∀ tx : ℝ, tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * orderedEpsilon) →
      ∀ pt : ℝ, 0 ≤ pt → pt ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      (∃ c : (Fin 3 → ℝ) →
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (j + 1)))) (Fin 3) → ℝ) →
          ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀
        A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K (j + 1))) pt,
          dirMean A = 0 →
        chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m Tr K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m Tr K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) (399 / 400)
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
            ((9 : ℕ) : ℝ) Z mIn εIn (j + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
            ((9 : ℕ) : ℝ) Z mIn (j + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m Tr K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m Tr K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m Tr K n))
            (fun n Y ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m Tr K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1)
              then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m Tr K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m Tr K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 *
            decay₀ + 7) mbar ((9 : ℕ) : ℝ) Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀
              + 7) mbar ((9 : ℕ) : ℝ) Z mIn n).1)
            (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m Tr K (j + 1)) : ℕ) : ℝ)))
          (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = c θ A * towerFineDensity L
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE (j + 1)
        (L * (L ^ m * chamberFlowSide L m Tr K (j + 1)))
        (fun i ↦ (vt + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ (9 : ℕ))
        εIn (ej 0) (ρ / 2 * ∑ i,
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0)
        mIn ((fun l : LatticeLink
        (Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j + 1))) (j + 1)))
          (Fin 3) ↦
        ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j + 1))) (j + 1))
          fun _ ↦ Real.pi / ej 0)
        (towerCurlScale L (Fin 3) (j + 1) • (A + fun lt ↦ θ lt.dir /
          ((ej 0) * towerCurlScale L (Fin 3) (j + 1) *
            ((L * (L ^ m * chamberFlowSide L m Tr K (j + 1)) : ℕ) : ℝ)))))  := by
  obtain ⟨-, -, hL2, hκd, hε0, hε1, hεα, hα0, hα1, h18⟩ := leafData_flowParameters hLfl
  filter_upwards [exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_topPair
    hρ hρ1 L hL hα0 hα1 bE hbE
    hLfl (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα 9,
    eventually_exists_chargeCeiling_projectedScalarBounds hρ hρ1 L hL hLfl bE hbE] with m H₁ H₂
  intro p
  obtain ⟨ē₁, hē₁, H₁⟩ := H₁ p
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_chargeCeiling_leafData_regime hL2 m
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁ (lt_min hē₂ hē₃),
    fun mbar hmbar hmbar1 eL heL hce vK Tr hvK hTr NL K hKN hK3 ↦ ?_⟩
  obtain ⟨hvK15, hscale, h31, hsi, hsd, -, hEv⟩ := H₃ mbar eL vK Tr K hmbar heL
    (hce.trans ((min_le_right _ _).trans (min_le_right _ _))) hvK hTr hK3
  have W := H₂ mbar hmbar hmbar1 eL heL (hce.trans ((min_le_right _ _).trans (min_le_left _ _)))
    vK Tr hvK hTr NL K hKN hK3
  exact H₁ 2 Tr K vK mbar (le_trans (by norm_num) hvK15) le_rfl hscale h31 hsi hsd hmbar
    ((hEv _).trans (hce.trans (min_le_left _ _))) fun i hi ↦ (W i hi.le).1.trans
      (mul_le_of_le_one_left (Real.rpow_nonneg (Real.exp_pos _).le _) h18)

end TopPairStopIdentity

section TopPairFactor

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction ExteriorAlgebra Filter Topology
open scoped NNReal Matrix.Norms.L2Operator
open SimpleGraph EuclideanSpace Polymer CubicalCochain
/-- NO WINDOW PREMISE. As
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_projected_flowStop`, said first
there (its frame's weaker-than-print items; the order families on the first legs and on the sites
one explicit argument `o`), at the leaf's data (`r = 2`, `ε = ε̄`, `α = 399/400`,
`κ_d = 7 decay₀ + 7`, `p₀ = 9`; the charge `e_L` with `v_K = -log(e_L √h)`, `T_r + 1 = m + i_0`,
`K = N_L + ⌊log_L m̄⁻¹⌋ ≥ 3`, one ceiling on `e_L √h`, the regime of the flow derived from it).
**prop:interacting-factor at a level of the reference trajectory run from the top tuned pair**
(QED3.tex 31a47c5 prop:interacting-factor l.18078–18106, thm:rgfl-common-pair l.13749–13793): the
mass sequence `μ` is the trajectory's own (the masses produced at the projected photon family from
the top tuned pair). The premise of the mass window `|μ_i| ≤ e_i^{3/4-8ε}`, `i ≤ k_*`, is
DISCHARGED by `eventually_exists_chargeCeiling_projectedScalarBounds`. Every other premise of that
statement is kept. Conclusion: verbatim that of
`exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_projected_flowStop` at these
objects. No mass gap is claimed. -/
theorem exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_topPair {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    (o : (∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))) ×
      (∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2)))) :
    ∃ 𝒮H : ℝ, 1 ≤ 𝒮H ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L] (hL : Odd L),
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
    ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ eL : ℝ, 0 < eL →
    eL * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
    ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (eL * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
    Tr + 1 = m + depthSizeExp L 2 vK 0 →
    ∀ (NL K : ℕ), K = NL + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    let μ : ℕ → ℝ := letI := o.1; letI := o.2; fun i ↦
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
    ∀ k₀ : ℕ, k₀ + 1 ≤ stopLevel L m 2 Tr K vK →
    let k : ℕ := k₀ + 1
    let N : ℕ := L * (L ^ m * chamberFlowSide L m Tr K k)
    let T : ℕ := L ^ k * N
    let hT : T = L ^ k * N := rfl
    let sc : ℕ := L ^ k * L ^ m
    let q : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))
    let cube : ChamberSite T → Fin 3 → ZMod (L * chamberFlowSide L m Tr K k) :=
      fun x ↦ cubeIndex sc (L * chamberFlowSide L m Tr K k) x.1
    let mc : ℂ := ((μ (k₀ + 1) : ℝ) : ℂ)
    let Pol : Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) :=
      connectedPolymers (L * chamberFlowSide L m Tr K k)
    let 𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
          (k₀ + 1))))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1))))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) :=
      letI := o.1; letI := o.2;
      extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀
        + 7) mbar ((9 : ℕ) : ℝ)
        (chamberFlowProjectedFamily L hL m Tr K bE) μ (k₀ + 1)).1.1
    let h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _) :=
      letI := o.1; letI := o.2;
      extendFamily_mem_even_of_mem_chamberActivitySpace
        (chamberRealActivitySpace.val_mem_chamberActivitySpace _)
    let dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) :=
      connectionDomain (ι := Fin 3) (L ^ (k₀ + 1))
        (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) (399
          / 400)
        (connectionThreshold q orderedEpsilon 1) (connectionThreshold q orderedEpsilon 2)
          (connectionThreshold q orderedEpsilon 3)
        (q ^ (-1 + 2 * orderedEpsilon)) (q ^ (-1 + 3 * orderedEpsilon))
    ∀ (μk : ℝ) (_ : 0 < μk) (_ : μk ≤ 1)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (_ : αχ = fun _ ↦ Real.pi / q) (εv : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k)) →
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {r : ℝ} (_ : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (_ : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l))
      (Metric.ball 0 r))
    (V : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
      ExteriorAlgebra.WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    {M : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, ‖∑ i, t i * c i l‖ ≤ M)
    (_ : 12 * ((L : ℝ) ^ k * |q| * M) ≤ 1) (_ : 24 * ((L : ℝ) ^ k * |q| * M) ≤ μk)
    {𝒮₀ : ℝ}
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮₀)
    (_ : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮₀ ≤ 1 / 2)
    {C₀ cfl : ℝ}
    {𝒮 : ℝ} (_ : 1 ≤ 𝒮) (_ : 2 * 𝒮₀ ≤ 𝒮) {g₁ : ℝ}
    (_ : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / μk ≤ g₁)
    {P : Finset (Fin 3 → ZMod N)} {εB : ℝ} (_ : 0 ≤ εB) (_ : 146 * εB * 𝒮 ≤ 1 / 2)
    (_ : 1 ≤ C₀) (_ : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2)
    (_ : q ^ (1 / 4 - 9 * orderedEpsilon) ≤ 1 / 8)
    (_ : 0 ≤ cfl) (_ : 4 * C₀ * (N : ℝ) ^ 3 * g₁ ≤ q ^ (-(1 / 4) + orderedEpsilon))
    (_ : 4 * (2 * C₀ + Polymer.count₀ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ q ^ (-orderedEpsilon))
    (_ : εB ≤ q ^ (1 - orderedEpsilon) / 2)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (_ : ∀ g, wt g = C₀⁻¹ * q ^ (-(1 / 4) + orderedEpsilon))
    (K' : ℕ) [NeZero K'] (_ : sc * K' = L ^ k * N) (_ : L ^ k ∣ sc)
    (_ : Odd (sc / L ^ k)) (_ : 3 * sc + L ^ k ≤ L ^ k * N) (_ : 4 * L ^ k < sc)
    (_ : M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc) (_ : |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ)
    (_ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))
          (chamberSitePhase L k q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤
        𝒮₀)
    {θ₁ : ℝ} (_ : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, |(∑ i, t i * c i l).im| ≤ θ₁)
    (_ : (L : ℝ) ^ k * |q| * θ₁ ≤ 1 / 4) (_ : |q| * (3 * sc * θ₁) ≤ 1)
    {Cr : ℝ} (_ : 𝒮H ≤ Cr) (_ : 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ≤ Cr)
    (_ : 4 * Cr ≤ C₀)
    (_ : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
      (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V θ A t) = chamberStepInteraction ρ μk L k N
        sc hT cube q (399 / 400) αχ mc Pol 𝓔 (chamberPhotonField L k N hT
          (fun l ↦ A l + θ l.dir / (q * N))) (fun l ↦ ∑ i, t i * c i l)) ∧
      AnalyticOnNhd ℂ (V θ A) (Metric.ball 0 r) ∧
      (∀ x, bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ P ∧
          torusBlockIndex (L ^ k) N
            (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈ P) ∧
      (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) ∧
      (∀ x, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈ P then 1 else 0)) ∧
      (∃ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ ∧
        δ * ((L ^ k : ℕ) : ℝ) ≤ cδ ∧ ∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
          |q * ((chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) ⟨x, ν⟩).re -
            θ ν / (q * T)) - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) ∧
      ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
        (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)),
          fun l ↦ ∑ i, t i * c i l) ∈ dom),
    ∃ G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, G 0 (θ, A) = 0) ∧ ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
        AnalyticOnNhd ℂ (fun t ↦ G t (θ, A)) (Metric.ball 0 r) ∧
        (∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) →
          chamberTerminalDensity ρ μk L k N sc hT cube q (399 / 400) αχ εv mc Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) =
            chamberTerminalDensity ρ μk L k N sc hT cube q (399 / 400) αχ εv mc Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) *
              Complex.exp (G t (θ, A))) ∧
        ∀ i : σ, ContinuousOn (fun u : ℂ ↦ G (Pi.single i u) (θ, A)) (Metric.ball 0 r) ∧
          ∀ u ∈ Metric.ball (0 : ℂ) r, Complex.exp (G (Pi.single i u) (θ, A)) =
            chamberTerminalDensity ρ μk L k N sc hT cube q (399 / 400) αχ εv mc Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ u * c i l) /
              chamberTerminalDensity ρ μk L k N sc hT cube q (399 / 400) αχ εv mc Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ 0 * c i l)  := by
  refine (exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_projected_flowStop hρ
    hρ1.le (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) o).elim
    fun 𝒮H H ↦ H.2.elim fun M₀ H' ↦ H'.elim fun cδ H'' ↦
    ⟨𝒮H, H.1, M₀, cδ, H''.1, fun L _ hL hLfl κb _ bE hbE ↦ ?_⟩
  obtain ⟨hL8, hL2400, hL2, hκd, hε0, hε1, hεα, -, -, h18⟩ := leafData_flowParameters hLfl
  refine ((H''.2 L hL hL8 hL2400 bE hbE hLfl (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1
    hεα).and ((@eventually_exists_chargeCeiling_projectedScalarBounds ρ hρ hρ1 _ o.1 _ o.2) L hL
      hLfl bE hbE)).mono fun m hm ↦ ?_
  refine (hm.1 ((9 : ℕ) : ℝ)).elim fun ē₁ H₁ ↦ hm.2.elim fun ē₂ H₂ ↦
    (exists_chargeCeiling_leafData_regime hL2 m).elim fun ē₃ H₃ ↦
    ⟨min ē₁ (min ē₂ ē₃), lt_min H₁.1 (lt_min H₂.1 H₃.1),
      fun mbar hmbar hmbar1 eL heL hce vK Tr hvK hTr NL K hKN hK3 ↦ ?_⟩
  have R := H₃.2 mbar eL vK Tr K hmbar heL
    (hce.trans ((min_le_right _ _).trans (min_le_right _ _))) hvK hTr hK3
  have W := H₂.2 mbar hmbar hmbar1 eL heL
    (hce.trans ((min_le_right _ _).trans (min_le_left _ _))) vK Tr hvK hTr NL K hKN hK3
  intro μ
  exact H₁.2 2 Tr K vK mbar (le_trans (by norm_num) R.1) le_rfl R.2.1 R.2.2.1 R.2.2.2.1
    R.2.2.2.2.1 hmbar ((R.2.2.2.2.2.2 _).trans (hce.trans (min_le_left _ _))) μ fun i hi ↦
      (W i hi).1.trans
        (mul_le_of_le_one_left (Real.rpow_nonneg (Real.exp_pos _).le _) h18)

end TopPairFactor

end AbelianGauge

/-- info:
'AbelianGauge.exists_chargeCeiling_referenceTail_stopActivity_of_topPair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_referenceTail_stopActivity_of_topPair

/-- info:
'AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_leaf'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_leaf

/-- info:
'AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_topPair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_photon_segment_topPair
