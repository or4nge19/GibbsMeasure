/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopActivityCauchy
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryContinuation

/-!
# The activity premises of the reference frame at the projected activity of the reference torus

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms at the reference torus run from
the top pair (thm:rgfl-common-pair, l.13749–13793): the trajectory reads the projection of the
top system, its activity is bounded by its own continuation estimate (l.13790–13791), and its
terminal mass `m_*` need not vanish (eq:rgfl-reference-terminal-input, l.13807–13812); the
absorbed activity `E^a = 𝓔_* - 1_{X an M-cube} m_* ⟨ψ̄, ψ⟩_X` (l.18465–18470) carries it.

* `AbelianGauge.exists_chargeCeiling_referenceTail_stopActivity_of_projected`: the activity
  premises `B_hEan`, `B_hE`, `B_hsupp`, `B_hDE'`, `B_hDDE`, `B_hDEb`, `B_hDEd`, `B_hsuppD`,
  `B_hsuppDD`, `B_hloc`, `B_hlocDD` of the reference frame at the absorbed activity of the
  trajectory at the flow's projected photon families (`chamberFlowProjectedFamily`) and any mass
  sequence in the mass window, with any terminal mass in the window. A corollary of
  `exists_chargeCeiling_referenceTail_localInteraction_of_stop` (the trajectory as binders) and of
  the continuation estimate at the projected sequence
  (`exists_chargeCeiling_norm_chamberFlowPairActivityOf_projected_le_of_rate`).

## References

* QED3.tex 31a47c5: l.13602–13610, l.13749–13793, l.13807–13812, l.18035–18039, l.18465–18497.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  CubicalCochain EuclideanSpace
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer

open Classical in
/-- WEAKER THAN THE PRINT, said first: as `exists_chargeCeiling_referenceTail_stopActivity_of_flow`
(one charge ceiling of its own: the smaller of the ceilings of the continuation estimate, of the
admission clause and of the absorption condition `(4 + 4 M³) e_*^ε ≤ 1`; `κ_V = κ_d`, `d_M = d`;
derivative elements by existence; the Hölder part of the marked field not used); the photon
fluctuation family only (as the continuation estimate at a sequence). PREMISES, named first, as in
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_projected_le_of_rate`: the masses `μ_i` of the
trajectory lie in the mass window `|μ_i| ≤ e_i^{3/4-8ε}` below the stop (the print's hypothesis on
the produced masses of the reference torus, l.13602–13610: their agreement with the top trajectory
is not proved here), and the terminal mass `m_*` lies in the window `|m_*| ≤ e_*^{3/4-8ε}`
(WEAKER as a hypothesis than the print's `|m_*| ≤ e_*^{3/4-8ε}/8`, l.13807–13812).
**The activity premises of the reference frame at the projected activity with a terminal mass**
(QED3.tex 31a47c5 l.18465–18497 at the reference torus run from the top pair, l.13749–13793): for
the fixed parameters, every rate `κ_d` of the window and `0 < ε ≤ 1/200` with `1 - ε < α`, for all
large `m` and every `p₀`, `p_s` there is a ceiling `ē > 0` such that for every datum of
prop:rgfl-scales with `e_{k_*} ≤ ē`, at the stop `k₀ + 1 = k_*`, for the probe data of the frame,
every `0 ≤ p_t ≤ v̂^{p_s}`, every weight `0 ≤ a ≤ e_*^{-1/4+ε}`, every mass sequence `μ` and
terminal mass `m_*` as above, with `𝓔_*` the activity at level `k_*` of the trajectory at the
projected photon families and the masses `μ` (`chamberFlowPairActivityOf …
chamberFlowProjectedFamily … μ`) and
`E^a(θ, A)(X; u) = 𝓔_*(X; H^ph_*(P θ A), ∑_c u_c ĉ_c) - 1_{X an M-cube} m_* ⟨ψ̄, ψ⟩_X`:
`B_hEan`, `B_hE` (at `w^E = e_*^{1/4-7ε}`), `B_hsupp`, and derivative elements with `B_hDE'`,
`B_hDDE`, `B_hDEb`, `B_hDEd`, `B_hsuppD`, `B_hsuppDD`, `B_hloc`, `B_hlocDD`. Proof: the activity
norm at most `4 e_*^{1/4-6ε}` (the continuation estimate at the projected sequence), the absorbed
bound `four_mul_rpow_add_mass_le_rpow` at `c = 1`, and
`exists_chargeCeiling_referenceTail_localInteraction_of_stop`. -/
theorem exists_chargeCeiling_referenceTail_stopActivity_of_projected {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∀ (p₀ : ℕ) (ps : ℝ), ∃ ē : ℝ, 0 < ē ∧
    ∀ (rf T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ rf →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) → (31 * L + 16 : ℝ) < vK ^ rf →
      depthSizeIndex L m rf T vK 0 ≤ 0 → stopDepth L m rf T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (wl : ProbeLattice),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ : ℝ, 0 < h → 0 < e →
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) = e * √(η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ pt : ℝ, 0 ≤ pt → pt ≤ depthLogCharge L vK (K - (k₀ + 1)) ^ ps →
      ∀ a : ℝ, 0 ≤ a → a ≤ Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 / 4 + ε) →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m rf T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ mt : ℂ, ‖mt‖ ≤ Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 / 4 - 8 * ε) →
    let tx : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) / (1 + √h * Cβ)
    let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ)) :=
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) pt
    let bM := Pi.basisFun ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
    let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) →
        Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        Finset (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
          (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) :=
      fun _ X ↦ univ.filter fun g ↦ g ∈ activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
        (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))).compLeft (Fin 3))
          (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) X
    let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) →
        Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) → (↥F → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
            ℂ) :=
      fun x X u ↦ localInteraction
        (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) ↦
          cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) y.1)
        (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) ×
            (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
              chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) ×
            (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
              chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mt
        (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
          (chamberFlowProjectedFamily L hL m T K bE) μ (k₀ + 1)).1.1 X
          (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
                chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) ↦
              x.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
                ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))),
            fun l ↦ ∑ u' : ↥F, u u' * (ĉ u' l : ℂ))) X
    let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) :=
      fun c ↦ ((univ : Finset (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))))).filter fun y ↦
          ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
        (torusCoarse (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
    let 𝒳P : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F →
        Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1)))) :=
      fun _ c ↦ univ.filter fun X ↦
        ¬Disjoint X ((Q c).image (cubeIndex (L ^ m) (L * chamberFlowSide L m T K (k₀ + 1))))
    (∀ x ∈ Ωsf, ∀ X, ∀ S, DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) ∧
      (∀ x ∈ Ωsf, ∀ X, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ a) (E x X u) ≤
          Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 / 4 - 7 * ε) *
            Real.exp (-(κd * size (L * chamberFlowSide L m T K (k₀ + 1)) X))) ∧
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
        bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X) ∧
      ∃ (DEf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F →
          Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) → (↥F → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
              ℂ))
        (DDEf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F → ↥F →
          Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) → (↥F → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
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
          X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  filter_upwards [exists_chargeCeiling_norm_chamberFlowPairActivityOf_projected_le_of_rate hρ hρ1 L
    hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m Hm
  intro p₀ ps
  obtain ⟨ē₁, hē₁, H₁⟩ := Hm (p₀ : ℝ)
  obtain ⟨ē₂, hē₂, H₂⟩ := exists_chargeCeiling_referenceTail_localInteraction_of_stop hα0 hα1 L
    hL hL13 bE m ps hε hεbar
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_mul_rpow_le (4 + 4 * 1 * ((L ^ m : ℕ) : ℝ) ^ 3) one_pos hε)
  refine ⟨min (min ē₁ ē₂) ē₃, lt_min (lt_min hē₁ hē₂) hē₃, fun rf T K vK mbar hvK hr hscale h31
    hT hK hmbar hstop k₀ hk₀ β z η r B hη hη1 hr0 hB hβ hβz hB₁ hB₂ hsep p wl hnp hadm F hF h e Cβ
    hh he hes has hCβ ĉ hĉ pt hpt0 hpt a ha0 ha μ hμ mt hmt ↦ ?_⟩
  intro tx Ωsf bM supp E Q 𝒳P
  have hes0 : 0 < Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) := Real.exp_pos _
  have hstop' : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ≤ min (min ē₁ ē₂) ē₃ := by
    rw [hk₀]
    exact hstop
  have hB4 := H₁ rf T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans ((min_le_left _ _).trans (min_le_left _ _))) μ hμ (k₀ + 1) hk₀.le
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε k₀
  have hn := chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le hes0
    (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
      (chamberFlowProjectedFamily L hL m T K bE) μ (k₀ + 1))
    ((chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd k₀ _).symm.trans_le
      (hB4.1.trans hB4.2.1))
  have hnorm : activityNorm (fun g : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 / 4 : ℝ))
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * chamberFlowSide L m T K (k₀ + 1)))
        (connectionDomain (ι := Fin 3) (L ^ (k₀ + 1))
          (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 1)
          (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 2)
          (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 3)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 + 2 * ε))
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 + 3 * ε)))
        (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
          (chamberFlowProjectedFamily L hL m T K bE) μ (k₀ + 1)).1.1) ≤
        ENNReal.ofReal (4 * Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 / 4 - 6 * ε)) := by
    rw [← activityNorm_restrictFamily, restrictFamily_extendFamily]
    exact hn
  have habs : (4 + 4 * 1 * ((L ^ m : ℕ) : ℝ) ^ 3) *
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ ε ≤ 1 :=
    H₃ _ hes0 (hstop'.trans (min_le_right _ _))
  have hBm := four_mul_rpow_add_mass_le_rpow hes0 ha0 ha (c := 1) (by rwa [one_mul])
    (Nat.cast_nonneg _) habs
  exact H₂ rf T K vK (by linarith) hscale h31 hT hK
    (hstop.trans ((min_le_left _ _).trans (min_le_right _ _))) k₀ hk₀ β z η r B hη hη1 hr0 hB hβ
    hβz hB₁ hB₂ hsep p wl hnp hadm F hF h e Cβ hh he hes has hCβ ĉ hĉ pt hpt0 hpt a ha0 ha κd
    (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
      (chamberFlowProjectedFamily L hL m T K bE) μ (k₀ + 1) :
      chamberRealActivitySpace (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
        (L ^ m) (L * chamberFlowSide L m T K (k₀ + 1))
        (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε α κd ((L : ℝ) * ((L ^ m : ℕ) : ℝ)))
    _ mt hnorm (by positivity) hBm E fun _ _ _ ↦ rfl

end AbelianGauge

/-- info: 'AbelianGauge.exists_chargeCeiling_referenceTail_stopActivity_of_projected' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_referenceTail_stopActivity_of_projected
