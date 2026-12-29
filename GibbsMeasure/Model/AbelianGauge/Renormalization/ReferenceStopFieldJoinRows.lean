/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailCoarseMetric
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailPolymerGeometry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailRootedPolymerSum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailProbeSets
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailSeparation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedWitness

/-!
# The coarse-torus rows of the reference frame at the join's objects

QED3.tex 31a47c5: the rows of the tail of the reference-root frame at the top tuned pair
(`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog`) that are
statements about the coarse torus of the stop, its polymers and the probe sets, stated at the
objects the join of that frame uses (the defined objects of `ReferenceStopFieldObjects` and the
distances of the coarse torus), in the frame's order and text.

* `AbelianGauge.stopGeometryRows_leafData`: the thirty-three coarse-torus rows.
* `AbelianGauge.stopGeometryRows_leafData_witness`: its hypotheses at one datum.

## References

* QED3.tex 31a47c5: l.17346-17352, l.17440-17447, l.18453-18454, l.18551-18761, l.18802-18809,
  l.18937-18946.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCochain EuclideanSpace
open scoped Real ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

open Classical in
/-- **The coarse-torus rows of the reference frame's tail at the join's objects** (QED3.tex
31a47c5: the probe sets `P_c`, `P_c^+` l.17346-17352, the lattice sum l.17440-17447, the geometry
of the proof of prop:interacting-differentiated-norms l.18551-18761 and the separation of
eq:interacting-tree-mixed l.18802-18809; distances, diameters and sizes natural numbers,
l.18453-18454, l.18937-18946), a THEOREM in the frame's form. At the stop `k = k₀ + 1`, on the
coarse torus `(ℤ/N')³`, `N' = L L^m N_k`, with the join's objects (the coarse site `π'`, the sup
distance `d_Y`, `d_J`, `P_c = unitBlockSupport`, `P_c^+ = torusSupNeighbourhood`,
`X^+ = polymerUnitNeighbourhood`, `e_X`, the positions `chamberLegPosition`, the supports in
`activityLegs`, `d_{Ps}`, `d_P`, `d = markSeparation`, the polymers `𝒳_c` meeting the cubes of
`P_c`, `D_X = diam X^+`, `d_M = Polymer.size`, `d_{XP}`, `d_{PX}`, `d_Z`, `d_0`), the thirty-three
rows `B_hd0`, `B_hd`, `B_hDX`, `B_hdiam`, `B_hpol`, `B_h𝒳c`, `B_hmeet`, `B_hcount`, `B_hdY0`,
`B_hdYtri`, `B_hsumY`, `B_heX`, `B_hXP`, `B_hdZ`, `B_hcmp`, `B_hdXP`, `B_hpolD`, `B_hPc`, `B_h𝒳c₁`,
`B_hd₁`, `B_hd₀`, `B_hd₁Z`, `B_hd₁0`, `B_hdM0`, `B_htri`, `B_hd₀sep`, `B_hpol₁`, `B_hdYs`, `B_hdPs`,
`B_hdPz`, `B_hsepQ`, `B_hQc`, `hsep` of
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog`, in its order
and text, over any set of fields. HYPOTHESES: the torus equation `L^k N' = L p` and the admitted
placement of the probe; a nonzero copy (the zero probe goes through
`forall_order_referenceRoot_le_of_copy_eq_zero`); the cells in the box `c_μ < 2L`; the rates
`0 < γ_F ≤ 12`, `16 ≤ γ_F L^m`, `κ_0 + 1 ≤ κ_V`, `K_0 ≤ K_V`, `0 ≤ ϑ_0`, `ϑ_0 L^m ≤ 1`.
REGIME-DEPENDENT: the torus equation and the placement (at the leaf's data:
`exists_chargeCeiling_topPairFrame_closedConditions_leafData`, `exists_leafData_probeBall_witness`),
`16 ≤ γ_F L^m` (eventually in `m`, `eventually_sixteen_le_mul_pow`) and the nonzero copy. Proof:
`referenceTail_metric_coarseTorus`, `referenceTail_geometry_coarseTorus` (the positions by
`chamberLegPosition_mem_polymerUnitNeighbourhood`), `referenceTail_rootedPolymerSums_coarseTorus`,
`referenceTail_hPc_hQc_admittedPlacement`, `referenceTail_hcount_admittedPlacement`,
`referenceTail_hd₀sep_admittedPlacement`, `referenceTail_separation_admittedPlacement`,
`referenceTail_probeSets_nonempty_admittedPlacement`, `Polymer.size_nonneg`. Witness:
`stopGeometryRows_leafData_witness`. -/
theorem stopGeometryRows_leafData
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {L : ℕ} [NeZero L] {m Tr K k₀ p : ℕ}
    (hnp : L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) = L * p)
    {η r e : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    (hne : ∃ c₀, ĉ c₀ ≠ 0) {F : Finset (Fin 3 → ℕ)} (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L)
    {γF κV KV ϑ₀ : ℝ} (hγ : 0 < γF) (hγ12 : γF ≤ 12) (hγM : 16 ≤ γF * ((L ^ m : ℕ) : ℝ))
    (hκV : decay₀ + 1 ≤ κV) (hKV : count₀ ≤ KV) (hϑ₀ : 0 ≤ ϑ₀) (hϑM : ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 1)
    (Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ))) :
  let k : ℕ := k₀ + 1
  let M : ℝ := ((L ^ m : ℕ) : ℝ)
  let rs : ℝ := ((L * chamberFlowSide L m Tr K k : ℕ) : ℝ)
  let dsep : ℝ := M * rs / (8 * L) - 1
  let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) := fun _ ↦
      connectedPolymers (L * chamberFlowSide L m Tr K k)
  let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
      (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) :=
      fun _ j ↦ (ofLex j).1.1
  let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
      (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
      (ZMod.torusSupDist y y' : ℝ)
  let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
      (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
      (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℕ := fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
  let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
      unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
  let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) :=
      fun _ c ↦ Q c
  let Pz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) :=
      fun x c ↦ torusSupNeighbourhood (Qz x c) (L ^ m + 1)
  let Xp : (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) → Finset
      (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun X ↦ polymerUnitNeighbourhood
      (L ^ m) (L * chamberFlowSide L m Tr K k) X
  let eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) →
      (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) →
      ℕ := fun x X j ↦ ZMod.setTorusSupDist {π' x j} (Xp X)
  let pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → Fin 2 →
      (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ i o ↦ chamberLegPosition L
      k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (L ^ k * L ^ m) (ofLex i).1 o
  let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
      (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
      (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → Finset
      (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
      (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) := fun _ X ↦ univ.filter fun g ↦ g ∈
      activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
      (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).compLeft (Fin 3)) (L ^ (k₀ + 1) * L ^ m)
      (L * chamberFlowSide L m Tr K (k₀ + 1)) X
  let dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → ↥F → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℕ :=
      fun x c y ↦ ZMod.setTorusSupDist {y} (Qz x c)
  let dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → ↥F → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
      (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℕ := fun x c j ↦ dPs x c (π' x j)
  let d : ↥F → ↥F → ℝ := fun c c' ↦ markSeparation Q dsep c c'
  let sF : ℝ := (24 / γF) ^ 3
  let pβ : ℝ := ((2 * r + 4) / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
  let 𝒳P : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → ↥F → Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) :=
      fun x c ↦ (𝒳 x).filter fun X ↦ ¬Disjoint X ((Qz x c).image
      (cubeIndex (L ^ m) (L * chamberFlowSide L m Tr K k)))
  let DX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k)) → ℝ := fun _ X ↦
      (((Xp X ×ˢ Xp X).sup fun q ↦ ZMod.torusSupDist q.1 q.2 : ℕ) : ℝ)
  let dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k)) → ℝ := fun _ X ↦
      Polymer.size (L * chamberFlowSide L m Tr K k) X
  let dXP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → ↥F → Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k)) → ℝ :=
      fun x c X ↦ (ZMod.setTorusSupDist (Xp X) (Qz x c) : ℝ)
  let dPX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → ↥F → Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k)) → ℝ :=
      fun x c X ↦ (ZMod.setTorusSupDist (Xp X) (Pz x c) : ℝ)
  let dZ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → Finset
      (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k)) → ℝ := fun _ z X ↦
      (ZMod.setTorusSupDist {z} (Xp X) : ℝ)
  let d₀f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
      (Fin 3) → ℝ)) → ↥F → ↥F → ℝ := fun x c c' ↦ (ZMod.setTorusSupDist (Pz x c) (Pz x c') : ℝ)
  (∀ x ∈ Ωsf, ∀ j, dJ x j j = 0) ∧
  (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x X + eX x X j) ∧
  (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ DX x X) ∧
  (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) ∧
  (∀ x ∈ Ωsf, ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * eX x X j)) * Real.exp (-((κV - 1) * dM x X)) ≤
      32 * KV) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, 𝒳P x c ⊆ 𝒳 x) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, ∀ j, (dP x c j : ℝ) ≤ DX x X + eX x X j) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∑ X ∈ 𝒳P x c, Real.exp (-((κV - 1) * dM x X)) ≤ KV * pβ) ∧
  (∀ x ∈ Ωsf, ∀ ξ y, 0 ≤ dY x ξ y) ∧
  (∀ x ∈ Ωsf, ∀ ξ y z, dY x ξ z ≤ dY x ξ y + dY x y z) ∧
  (∀ x ∈ Ωsf, ∀ ξ, ∑ y, Real.exp (-(γF / 2 * dY x ξ y)) ≤ sF) ∧
  (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k j, (eX x X j : ℝ) ≤ dY x (pos x i k) (π' x j)) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dXP x c X ≤ dY x (pos x i k)
      z + (M + 1)) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dZ x z X ≤ dY x (pos x i k)
      z) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ j, (dP x c j : ℝ) ≤ DX x X + dXP x c X + eX x X j) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dXP x c X) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 2 * dZ x z X)) * Real.exp
      (-((κV - 1) * dM x X)) ≤ 32 * KV) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ((Pz x c).card : ℝ) ≤ pβ) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, dPX x c X = 0) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dPX x c X ≤ dY x (pos x i k)
      z) ∧
  (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Pz x c, ∀ z' ∈ Pz x c', d₀f x c c' ≤ dY x z z' ∧ d₀f x c
      c' ≤ dY x z' z) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX x c X) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dPX x c X) ∧
  (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ dM x X) ∧
  (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ X ∈ 𝒳 x, d₀f x c c' ≤ dPX x c X + dPX x c' X + M * dM x X + 2
      * M + 2) ∧
  (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → dsep - 2 * M - 2 ≤ d₀f x c c') ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * dZ x z X)) * Real.exp
      (-((κV - 1) * dM x X)) ≤ 32 * KV) ∧
  (∀ x ∈ Ωsf, ∀ ξ y, dY x ξ y = dY x y ξ) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ j, dP x c j = dPs x c (π' x j)) ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y, ∀ z ∈ Qz x c, (dPs x c y : ℝ) ≤ dY x y z) ∧
  (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Qz x c, ∀ z' ∈ Qz x c', dsep ≤ dY x z z') ∧
  (∀ x ∈ Ωsf, ∀ c : ↥F, ((Qz x c).card : ℝ) ≤ pβ) ∧
  (∀ c c', c ≠ c' → dsep ≤ d c c') := by
  intro k M rs dsep 𝒳 π' dY dJ Q Qz Pz Xp eX pos supp dPs dP d sF pβ 𝒳P DX dM dXP dPX dZ d₀f
  have hn : L ^ m * (L * chamberFlowSide L m Tr K k) = L * (L ^ m * chamberFlowSide L m Tr K k) :=
    Nat.mul_left_comm _ _ _
  have HM := referenceTail_metric_coarseTorus Ωsf 𝒳 π' Qz
    (fun _ X ↦ ((Xp X ×ˢ Xp X).sup fun q ↦ ZMod.torusSupDist q.1 q.2 : ℕ))
    (fun _ X ↦ ((Xp X ×ˢ Xp X).sup fun q ↦ ZMod.torusSupDist q.1 q.2 : ℕ))
    (fun x c X ↦ ZMod.setTorusSupDist (Xp X) (Qz x c)) (fun x c X ↦ ZMod.setTorusSupDist (Xp X)
        (Pz x c))
    hγ hγ12 rfl
  have hsupp : ∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ o, pos x i o ∈ Xp X := by
    intro x _ X _ i hi o
    simp only [supp, Finset.mem_filter] at hi
    exact chamberLegPosition_mem_polymerUnitNeighbourhood L k (fun μ ↦ ZMod.torusCast_single _ μ) X
        i
      hi.2 o
  have HG := referenceTail_geometry_coarseTorus hn Ωsf 𝒳 (fun _ _ _ hX ↦ hX) Xp (fun _ ↦ rfl) π' pos
    supp hsupp Qz Pz (fun _ _ ↦ rfl) 𝒳P (fun _ _ _ X hX ↦ (Finset.mem_filter.1 hX).2) dJ
    (fun _ _ _ ↦ rfl) eX (fun _ _ _ ↦ rfl) DX dM (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) dXP dPX
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) dP dPs (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) dZ
    (fun _ _ _ ↦ rfl) dY (fun _ _ _ ↦ rfl) d₀f (fun _ _ _ ↦ rfl) hϑ₀ hϑM
  have HR := referenceTail_rootedPolymerSums_coarseTorus hn Ωsf 𝒳 (fun _ _ _ hX ↦ hX) Xp
    (fun _ ↦ rfl) π' eX (fun _ _ _ ↦ rfl) dM (fun _ _ ↦ rfl) Pz dZ (fun _ _ _ ↦ rfl) hγM hκV hKV
  have HPc := referenceTail_hPc_hQc_admittedPlacement L m Tr K k hη hη1 hr le_rfl hβz v ĉ hĉ F
    Ωsf Qz Pz (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have HC := referenceTail_hcount_admittedPlacement L m Tr K k hη hη1 hr le_rfl hβz v ĉ hĉ F Ωsf
    Qz Pz (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 𝒳P (fun _ _ ↦ rfl) dM (fun _ _ ↦ rfl) hκV hKV
  have HS0 := referenceTail_hd₀sep_admittedPlacement L m Tr K k hnp hη hη1 hr hβz v hadm ĉ hĉ F hF
    hne Ωsf Qz Pz (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) dY (fun _ _ _ ↦ rfl) d₀f (fun _ _ _ ↦ rfl) rfl
  have hdsep : dsep = ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ) / (8 * L) - 1 := by
    simp only [dsep, M, rs]
    push_cast
    ring
  have HSep := referenceTail_separation_admittedPlacement (t := L ^ k)
    (N₁ := L * (L ^ m * chamberFlowSide L m Tr K k)) hnp (Nat.pos_of_ne_zero (NeZero.ne L)) hη hη1
        hr
    hβz v hadm (κ₀ := e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹) ĉ hĉ F hF Ωsf hdsep
    (fun c ↦ unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c))
        (fun _ ↦ rfl)
  have HNE := referenceTail_probeSets_nonempty_admittedPlacement L m Tr K k ĉ hĉ hne Ωsf Qz
    (fun _ _ ↦ rfl)
  exact ⟨HM.1, HG.1, HM.2.2.2.2.1, HG.2.1, HR.1, (fun x _ c ↦ Finset.filter_subset _ _), HG.2.2.1,
      HC, HM.2.1, HM.2.2.1, HM.2.2.2.2.2.2.2.2.2, HG.2.2.2.1, HG.2.2.2.2.1, HG.2.2.2.2.2.1,
      HG.2.2.2.2.2.2.1, HM.2.2.2.2.2.1, HR.2.1, HPc.1, HG.2.2.2.2.2.2.2.1, HG.2.2.2.2.2.2.2.2.1,
      HG.2.2.2.2.2.2.2.2.2.1, (HG.2.2.2.2.2.2.2.2.2.2.2.2 HNE), HM.2.2.2.2.2.2.1,
      (fun _ _ X _ ↦ Polymer.size_nonneg X), HG.2.2.2.2.2.2.2.2.2.2.1, HS0, HR.2.2, HM.2.2.2.1,
      HG.2.2.2.2.2.2.2.2.2.2.2.1, HM.2.2.2.2.2.2.2.2.1, HSep.2, HPc.2, HSep.1⟩

/-- **Witness at non-constant data** for `stopGeometryRows_leafData`: for odd `L ≥ 5`, at the
stop `k = 1`, a cube exponent with `4L < L^m`, a torus equation, a smooth probe with its support
ball and an admitted placement, a copy of the probe that is not zero and a box of cells (from
`exists_probeGain_stop_markedField_witness`), and `16 ≤ 12 L^m`: the hypotheses of
`stopGeometryRows_leafData` hold together at `e = 1`, `γ_F = 12`, `κ_V = κ_0 + 1`, `K_V = K_0`,
`ϑ_0 = 0`. Its hypotheses `hγ12` (`12 ≤ 12`), `hϑ₀` (`0 ≤ 0`) and `hϑM` (`0 · L^m ≤ 1`) hold
trivially at those values and are not restated in the conclusion. -/
theorem stopGeometryRows_leafData_witness {L : ℕ} [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) :
    ∃ (m Tr K p : ℕ) (η r : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
      (F : Finset (Fin 3 → ℕ)),
      L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (0 + 1))) = L * p ∧ 0 < η ∧ η ≤ 1 ∧
      0 ≤ r ∧ (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) ∧
      (∃ c₀ : Fin 3 → ℕ, (fun l : LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) * (L * (L ^ m *
          chamberFlowSide L m Tr K (0 + 1))))) (Fin 3) ↦ (1 : ℝ)⁻¹ * (√((L ^ (0 + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (0 + 1))))
            η (referenceCellForm p η v β c₀) (LatticeLink.equivCubicalCell l)) ≠ 0) ∧
      (∀ c ∈ F, ∀ μ, c μ < 2 * L) ∧ (0 : ℝ) < 12 ∧ 16 ≤ (12 : ℝ) * ((L ^ m : ℕ) : ℝ) ∧
      decay₀ + 1 ≤ decay₀ + 1 ∧ count₀ ≤ count₀ := by
  obtain ⟨_, _, _, _, m, T, K, _, _, _, h4L, _, _, _, _, _, g, z, η, r, _, _, hη, hr, _, _, hgz,
    _, _, hη1, p, v, hp, hadm, F, _, hF, _, h0F, _, _, hcopy, _⟩ :=
    exists_probeGain_stop_markedField_witness hL hL5 (0 + 1) 0 0 1 1 one_pos
  have hLk : (0 : ℝ) < ((L ^ (0 + 1) : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) _
  have h21' : 21 ≤ L ^ m := Nat.succ_le_of_lt (lt_of_le_of_lt (by omega : 20 ≤ 4 * L) h4L)
  have h21 : (21 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := by exact_mod_cast h21'
  refine ⟨m, T, K, p, η, r, g, z, v, F, hp, hη, hη1, hr, hgz, hadm, ⟨0, fun h0 ↦ ?_⟩, hF,
    by norm_num, by linarith, le_rfl, le_rfl⟩
  obtain ⟨l, hl⟩ := hcopy 0 h0F
  have h1 := congrFun h0 l
  simp only [Pi.zero_apply] at h1
  exact hl ((mul_eq_zero.1 h1).resolve_left
    (mul_ne_zero (inv_ne_zero one_ne_zero) (inv_ne_zero (Real.sqrt_pos.2 hLk).ne')))

end AbelianGauge

/-- info:
'AbelianGauge.stopGeometryRows_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopGeometryRows_leafData

/-- info:
'AbelianGauge.stopGeometryRows_leafData_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopGeometryRows_leafData_witness
