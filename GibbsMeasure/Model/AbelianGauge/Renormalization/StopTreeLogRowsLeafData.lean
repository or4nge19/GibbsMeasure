/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLegRowsLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairControlledDatum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTreeLogPhotonBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTopPairLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailPolymerGeometry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailRootedPolymerSum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailSeparation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceRootLeafConversion
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopTreeConditions
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonDomainPreservation

/-!
# The tree-logarithm rows of the stop at the leaf's data

The join of the reference frame (QED-TWIN r12/r13, premises.md) names, as its premise N4, the rows
`hW` and `hmixed` of the reference frame at the photon base of the stop (prop:interacting-tree-log,
QED3.tex 31a47c5 l.18792-18809, eq:interacting-tree-mixed l.18913-18946). This file proves N4 at
the leaf's data in the frame's `let` form, a reduction to the quadratic row `B_hQ` of the stop
kernel (row 1 of the join's premise N1), every other premise discharged.

* `AbelianGauge.stopTreeLogRows_leafData`: N4 at the leaf's data, with `B_hQ` named;
  `AbelianGauge.stopTreeLogRows_leafData_hypotheses_witness`: its hypotheses and data binders met
  together at the leaf's side `L = 3^800` by a nonzero probe.

* `AbelianGauge.exists_chargeCeiling_stopLegRows_ceilings_leafData_witness_leafSide`: the joint
  witness of the further closed conditions of the leg rows at the leaf's own side `L = 3^800`.

## References

* QED3.tex 31a47c5: l.13338-13342, l.13377, l.13484-13491, l.17279-17281, l.17631-17642,
  l.18792-18809, l.18913-18946, l.20874-20876.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCochain EuclideanSpace
open scoped Real ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

/-- **Joint witness at the leaf's own side** for
`exists_chargeCeiling_stopLegRows_ceilings_leafData` (ruling 452; ruling 498, item 0): at
`L = 3^800`, where the leaf's flow condition `61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` holds
(`flowParameter_le_at_three_pow_eight_hundred`, the first conjunct; it gives `4^8 ≤ L` by
`leafData_flowParameters`), `L` odd, `c_δ = 1/4`, `m̄ = 1/2` and a block exponent `m ≥ 2` of
the statement's `eventually`, the leaf datum of `exists_leafData_probeBall_witness` below the
statement's ceiling (a charge `e > 0`, `v_K = -log(e√h)`, the reference side, the spacing, the
cutoff `K ≥ 3` and the stop `k₀ + 1 = k_*`) meets every premise together, and the four
conclusions hold there at `q_i = e^{-v̂_{K-i}}`. The regime-dependent premises (the charge below
the ceiling, the stop level) are the ones the probe witness realises. -/
theorem exists_chargeCeiling_stopLegRows_ceilings_leafData_witness_leafSide :
    61 * (sizeConst * count₀) * ((3 ^ 800 : ℕ) : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
    ∃ (m : ℕ) (e vK : ℝ) (Tr N K ℓ k₀ : ℕ), 0 < e ∧
      vK = -Real.log (e * √((3 ^ 800) ^ (Int.log (3 ^ 800) (1 / 2 : ℝ)⁻¹).toNat : ℕ)) ∧
      Tr + 1 = m + depthSizeExp (3 ^ 800) 2 vK 0 ∧
      (3 ^ 800) * ℓ = (3 ^ 800) ^ (Tr + (Int.log (3 ^ 800) (1 / 2 : ℝ)⁻¹).toNat) ∧
      K = N + (Int.log (3 ^ 800) (1 / 2 : ℝ)⁻¹).toNat ∧ 3 ≤ K ∧
      k₀ + 1 = stopLevel (3 ^ 800) m 2 Tr K vK ∧
      Real.exp (-depthLogCharge (3 ^ 800) vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) ≤ 1 / 4 ∧
      12 * (((3 ^ 800) ^ (k₀ + 1) * (3 ^ 800) ^ m : ℕ) : ℝ) *
          Real.exp (-depthLogCharge (3 ^ 800) vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) ≤
        (((3 ^ 800) ^ (k₀ + 1) : ℕ) : ℝ) ∧
      2 * (((3 ^ 800) ^ m : ℕ) : ℝ) + 2 <
        (((3 ^ 800) * ((3 ^ 800) ^ m * chamberFlowSide (3 ^ 800) m Tr K (k₀ + 1)) : ℕ) : ℝ) /
          (8 * (((3 ^ 800) : ℕ) : ℝ)) - 1 ∧
      (3 ^ 800) ^ (k₀ + 1) *
          ((3 ^ 800) * ((3 ^ 800) ^ m * chamberFlowSide (3 ^ 800) m Tr K (k₀ + 1))) =
        (3 ^ 800) * (ℓ * (3 ^ 800) ^ N) := by
  have hodd : Odd (3 ^ 800 : ℕ) := Odd.pow ⟨1, rfl⟩
  have h13' : ∀ n : ℕ, 3 ≤ n → 13 ≤ 3 ^ n := fun n hn ↦
    le_trans (by norm_num : 13 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by norm_num) hn)
  have h13 : 13 ≤ (3 ^ 800 : ℕ) := h13' 800 (by norm_num)
  refine ⟨flowParameter_le_at_three_pow_eight_hundred, ?_⟩
  obtain ⟨m, hm, hm2⟩ := ((exists_chargeCeiling_stopLegRows_ceilings_leafData (L := 3 ^ 800) hodd
    h13 (1 / 4) (by norm_num)).and (eventually_ge_atTop 2)).exists
  obtain ⟨e₀, he₀, H⟩ := hm (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨_, _, -, -, -, -, -, -, e, vK, Tr, N, K, ℓ, k₀, _, he, hee, hvK, hTr, hℓ, hK, hK3, hk₀,
    -⟩ := exists_leafData_probeBall_witness (L := 3 ^ 800) h13 hm2 (mbar := 1 / 2) (by norm_num)
      he₀
  exact ⟨m, e, vK, Tr, N, K, ℓ, k₀, he, hvK, hTr, hℓ, hK, hK3, hk₀,
    H e he hee vK Tr N K ℓ hvK hTr hℓ hK hK3 k₀ hk₀
      (fun i ↦ Real.exp (-depthLogCharge (3 ^ 800) vK (K - i))) fun _ ↦ rfl⟩

open Classical in
/-- WEAKER THAN THE PRINT, said first: the inputs carry the said-first items of
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack` (one pack of constants
existential after `ρ` and `α`; the carrier's Hölder window), of
`exists_chargeCeiling_stopLegMap_conditions_leafData` (the fourth stop condition with `≤`) and of
`exists_chargeCeiling_referenceTail_stopActivity_of_topPair` (`ρ < 1`, the join's own binder;
leaf #2 has `ρ < 1`); the smoothness of the admitted probes is a hypothesis `hβ` (the join's
binder). NAMED PREMISE `hQ`: the quadratic row `B_hQ` of the stop kernel at the radius `t_x`, in
the form of row 1 of the join's premise N1 (QED-TWIN r13 premises.md, N1 in the let form: N1's
head, the lets row 1 reads, row 1; the unused binder `hL` written `Odd L →`, as QED-TWIN writes it
in N3). It is QED-GEOM's to discharge (N1's discharger); this statement is a REDUCTION to it.
**The tree-logarithm rows of the stop at the leaf's data: the join's named premise N4, in the
frame's `let` form** (QED-TWIN r13 premises.md N4; QED3.tex 31a47c5 prop:interacting-tree-log
l.18792-18809, eq:interacting-tree-mixed l.18913-18946, the absorbed activity l.18465-18497, at
the stop of eq:rgfl-reference-stop l.13484-13491): eventually in `γ^F₀ → 0⁺`, for every odd `L`
with the flow parameter condition and every block basis, eventually in `m`, at every leaf datum
below one charge ceiling and from one cutoff on, with the frame's `let` objects, the tree
logarithm `W` is analytic on the polydisc of radius `t_x` and the tree-mixed bound holds for every
pair of derivative elements. L-UNIFORM (ruling 496 Q2): the set of `γ^F₀` depends on `ρ`, `α`
and on the constant `C^F₀` chosen from `hQ`'s head only, not on `L`. The compact N4 is
`(stopTreeLog_rows_iff_compact adm β).1` of this statement (QED-TWIN's branch; a join line owed).
DISCHARGED, each by the declaration named: the photon kernel clause (`exists_photonConstants`);
the window, the stop clause, the charge bounds, the fourth stop condition and
`e_*^{1-ε} ≤ 2 c_δ` (`exists_chargeCeiling_stopLegMap_conditions_leafData`); `e_*^{3ε} ≤ c_δ`,
`12 s_c e_*^{3ε} ≤ L^k` and the torus equation
(`exists_chargeCeiling_stopLegRows_ceilings_leafData`); `μ₋ = L^{-3} < L^k m̂_K`
(`stopLevel_scales_of_three_le`); `b₋ = 1 - L⁻¹ ≤ b_k` (`sub_le_blockPenaltyCoeff`); the
enlarged-inverse smallness at `μ₋ = L^{-3}` (`eventually_mul_rpow_le`); `B_hEan` and `B_hE` at the
weight `5 h_L h_G` (`exists_chargeCeiling_referenceTail_stopActivity_of_topPair`), with
`5 h_L h_G ≤ e_*^{-1/4+ε}` and the tree smallness at `K_pol = K₀`
(`exists_chargeCeiling_treeConditions_referenceStop`); `B_hsupp` at every mark
(`Extraction.subset_activityLegs_of_repr_localInteraction_ne_zero`); `B_heX`
(`chamberLegPosition_mem_polymerUnitNeighbourhood`); `B_hd0`; `B_hd`
(`ZMod.setTorusSupDist_le_add_sup_add`); `B_hDX`; `B_hdiam`
(`Polymer.mul_cast_sup_torusSupDist_filter_le`, `ϑ₀ M ≤ 1`); `B_hpol`
(`Polymer.sum_exp_neg_setTorusSupDist_mul_exp_neg_size_le`, `16 ≤ γ^F M` eventually in `m`,
`eventually_sixteen_le_mul_pow`); `d_J` the site distance; the path condition at a nonzero probe
(`pathCondition_of_nonempty`, `referenceTail_separation_admittedPlacement`,
`referenceTail_probeSets_nonempty_admittedPlacement`); the tree logarithm in the frame's form
(`chamberStopTreeLog_connectedPolymers_eq_stepInteraction`). At a ZERO probe (every copy
`ĉ_c = 0`) the frame's path condition is false (`d = d_sep > 0` while `d_P = 0`); there `W` and
the activities do not depend on the marks, `W` is analytic as a constant and the mixed derivative
vanishes, so the rows hold directly. Proof:
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack` at the stop
(`α = 399/400`, `μ = L^k m̂_K`, `μ₋ = L^{-3}`, the window `s_c = L^k L^m`, `e_* = q_k`,
`ε = ε̄`, `κ_V = 7 κ₀ + 7`, `C^F = γ^F = 1` in the fourth stop condition). -/
theorem stopTreeLogRows_leafData {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν))
    (hQ :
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
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
      let γF : ℝ := γF₀ / 2
      let M : ℝ := ((L ^ m : ℕ) : ℝ)
      let CK : ℝ := 226 * responseScaleConst CFc γF ^ 2
      let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
      let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
      let eV : ℝ := q (k₀ + 1)
      let εV : ℝ := orderedEpsilon
      let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
      let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦ (ofLex j).1.1
      let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2) → ℕ := fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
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
          (2 * εV))) :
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
              (DVf x c' t) * Real.exp (-ϑ₀ * d c c')) := by
  refine (exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack.{0, 0} hρ hρ1.le
    (α := 399 / 400) (by norm_num) (by norm_num)).elim fun 𝒮 h𝒮 ↦ ?_
  refine h𝒮.2.elim fun CL hCL' ↦ ?_
  have hCL := hCL'.1
  refine hCL'.2.elim fun γ₀ hγ₀' ↦ ?_
  have hγ₀ := hγ₀'.1
  refine hγ₀'.2.2.elim fun M₀ hM₀' ↦ ?_
  refine hM₀'.elim fun cδ hcδ' ↦ ?_
  have hcδ := hcδ'.1
  refine (exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl zero_lt_one 3 ⟨1, by norm_num⟩
    (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))).elim fun CP hCP' ↦ ?_
  refine hCP'.elim fun γP hγP' ↦ ?_
  have hCP := hγP'.1
  have hγP := hγP'.2.1
  have hP := hγP'.2.2.2.1
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  refine hQ.exists.elim fun CF₀ hQ₀ ↦ ?_
  filter_upwards [hQ₀, Ioo_mem_nhdsGT (lt_min one_pos (mul_pos two_pos hγ₀))] with γF₀ hQγ hγF₀
  intro L _ hLo hLfl κb _ bE hbE
  have hLp := leafData_flowParameters hLfl
  have hL8 := hLp.1
  have hL2 := hLp.2.2.1
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hγ0 : 0 < γF₀ := hγF₀.1
  have hγ2 : γF₀ < 2 * γ₀ := hγF₀.2.trans_le (min_le_right _ _)
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε28 : orderedEpsilon < 1 / 28 := by norm_num [orderedEpsilon]
  have hinv : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r)
  have hinv3 : 0 < (L : ℝ)⁻¹ ^ 3 := pow_pos (inv_pos.2 hL0) 3
  have hG0 : 0 ≤ 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹) :=
    add_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hLc0 : 0 ≤ 6 * CL * (24 / (γF₀ / 2)) ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) hCL) (pow_nonneg (div_nonneg (by norm_num)
      (half_pos hγ0).le) 3)
  have hKV : (0 : ℝ) ≤ count₀ := zero_le_one.trans Polymer.one_le_count₀
  filter_upwards [hQγ L hLo hLfl bE hbE,
    exists_chargeCeiling_stopLegMap_conditions_leafData hLo hL13 𝒮 M₀ cδ hcδ CP γP 1 1,
    exists_chargeCeiling_stopLegRows_ceilings_leafData hLo hL13 cδ hcδ,
    exists_chargeCeiling_referenceTail_stopActivity_of_topPair hρ hρ1 L hLo bE hbE hLfl,
    eventually_sixteen_le_mul_pow (half_pos hγ0) hL2] with m hQm hm hm' hA h16
  intro mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2
  have hh0 : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  have hsh0 : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 hh0
  refine (hQm mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2).elim fun eQ hQe ↦ ?_
  refine (hm mbar hmbar hmbar1).elim fun e₀ hE₀ ↦ ?_
  refine (hm' mbar hmbar hmbar1).elim fun e₁ hE₁ ↦ ?_
  refine (hA ((19 : ℕ) : ℝ)).elim fun ēA hEA ↦ ?_
  refine (exists_chargeCeiling_leafData_regime hL2 m).elim fun eb hEb ↦ ?_
  refine (exists_chargeCeiling_leafData_stopScale hL1 m hmbar).elim fun es hEs ↦ ?_
  refine (exists_chargeCeiling_treeConditions_referenceStop hL1 hε0 hε28 hh0 m
    (r := 2) one_le_two (6 * CL * (24 / (γF₀ / 2)) ^ 3)
    (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹))
    (226 * responseScaleConst (3 * responseScaleConst CF₀ γF₀) (γF₀ / 2) ^ 2)
    (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
      (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3) count₀).elim fun eT hET ↦ ?_
  refine (exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_mul_rpow_le (2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / (L : ℝ)⁻¹ ^ 3) * (1328 * 𝒮 ^ 2))
      (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos two_pos hε0))).elim fun c₄ hC₄ ↦ ?_
  refine ⟨min eQ (min e₀ (min e₁ (min es (min eT (min (ēA / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) :
    ℝ)) (min (eb / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ))
      (c₄ / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)))))))),
    lt_min hQe.1 (lt_min hE₀.1 (lt_min hE₁.1 (lt_min hEs.1 (lt_min hET.1 (lt_min
      (div_pos hEA.1 hsh0) (lt_min (div_pos hEb.1 hsh0) (div_pos hC₄.1 hsh0))))))),
    fun e he heΘ vK Tr ℓ _ hvK hTr hℓ ↦ ?_⟩
  have heQ' : e ≤ eQ := heΘ.trans (min_le_left _ _)
  have h1 := heΘ.trans (min_le_right _ _)
  have he₀' : e ≤ e₀ := h1.trans (min_le_left _ _)
  have h2 := h1.trans (min_le_right _ _)
  have he₁' : e ≤ e₁ := h2.trans (min_le_left _ _)
  have h3 := h2.trans (min_le_right _ _)
  have hes' : e ≤ es := h3.trans (min_le_left _ _)
  have h4' := h3.trans (min_le_right _ _)
  have heT' : e ≤ eT := h4'.trans (min_le_left _ _)
  have h5 := h4'.trans (min_le_right _ _)
  have heA : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ ēA :=
    (le_div_iff₀ hsh0).1 (h5.trans (min_le_left _ _))
  have h6 := h5.trans (min_le_right _ _)
  have heb : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ eb :=
    (le_div_iff₀ hsh0).1 (h6.trans (min_le_left _ _))
  have hec : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ c₄ :=
    (le_div_iff₀ hsh0).1 (h6.trans (min_le_right _ _))
  refine (hQe.2 e he heQ' vK Tr ℓ hvK hTr hℓ).elim fun NQ HQ' ↦
    ⟨max NQ 3, fun N hN w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ ↦ ?_⟩
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  have hK3 : 3 ≤ K := by omega
  have hQrow := HQ' N (le_of_max_le_left hN) w hw K k₀ hK hk₀ q hq αχ hαχ ĉ hĉ h Cβ hh hCβ
  have hqf : q = fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) := funext hq
  subst hqf
  have hF : ∀ c ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)), ∀ μ, c μ < 2 * L :=
    fun c hc μ ↦ Finset.mem_range.1 (Fintype.mem_piFinset.1 hc μ)
  have R := hE₀.2 e he he₀' vK Tr N K ℓ hvK hTr hℓ hK hK3 k₀ hk₀
    (fun i ↦ Real.exp (-depthLogCharge L vK (K - i))) (fun _ ↦ rfl) (β p) z r B hr hB
    (hβ p hp) hsupp hB1 hB2 w hw _ hF ĉ hĉ h Cβ hh hCβ
  have R' := hE₁.2 e he he₁' vK Tr N K ℓ hvK hTr hℓ hK hK3 k₀ hk₀
    (fun i ↦ Real.exp (-depthLogCharge L vK (K - i))) (fun _ ↦ rfl)
  have hW := R.1
  have hstop := R.2.1
  have hq0 := R.2.2.1
  have hqk1 := R.2.2.2.1
  have hh0' := R.2.2.2.2.1
  have hCβ0 := R.2.2.2.2.2.1
  have hqe := R.2.2.2.2.2.2.1
  have hqabs := R.2.2.2.2.2.2.2.1
  have hP0 := R.2.2.2.2.2.2.2.2.2.1
  have hs₄ := R.2.2.2.2.2.2.2.2.2.2.1
  have hecδ := R.2.2.2.2.2.2.2.2.2.2.2.1
  have hμ1 := R.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hes3 := R'.1
  have h12 := R'.2.1
  have hE6 := R'.2.2.2
  have Rg := hEb.2 mbar e vK Tr K hmbar he heb hvK hTr hK3
  have hsc := stopLevel_scales_of_three_le hL1 (by linarith only [Rg.1]) Rg.2.1 Rg.2.2.1
    (Or.inr hTr) hK3 hmbar
  have hμL : (L : ℝ)⁻¹ ^ 3 < (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K := by
    rw [hk₀]; exact hsc.2.2.2.2.1
  have hS := hEs.2 e he hes' vK Tr N K hvK hTr hK hK3
  have has : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨
      (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2 := by
    rw [hh, hk₀]; exact hS.2.1
  have hesq : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) =
      e * √((L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ)) := by
    rw [hk₀]; exact hS.2.2.1
  have hT := hET.2 e he heT' vK hvK Tr K hTr hK3
  have hTa : 5 * (6 * CL * (24 / (γF₀ / 2)) ^ 3) *
      (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)) ≤
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 / 4 + orderedEpsilon) := by
    rw [hk₀]; exact hT.1
  have hTs : (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
      (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3) *
      (4 * (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)) ^ 2 *
        (226 * responseScaleConst (3 * responseScaleConst CF₀ γF₀) (γF₀ / 2) ^ 2) *
        Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (2 * orderedEpsilon) +
      650 * count₀ * Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 / 4 - 7 * orderedEpsilon))
      ≤ 1 / 2 := by
    rw [hk₀]; exact hT.2.2.1
  have hη0 : (0 : ℝ) < (L : ℝ) ^ (-(N : ℤ)) := zpow_pos hL0 _
  have hη1 : (L : ℝ) ^ (-(N : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hL1r.le (by simp)
  have hsep := (separations_of_admittedPlacement hE6 (by omega : 0 < L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hw)).1
  have hAct := hEA.2 mbar hmbar hmbar1 e he heA vK Tr hvK hTr N K hK hK3 k₀ hk₀ (β p) z
    ((L : ℝ) ^ (-(N : ℤ))) r B hη0 hη1 hr hB (hβ p hp) hsupp hB1 hB2 hsep (ℓ * L ^ N) w hE6 hw
    (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) hF h e Cβ hh0' he hesq has hCβ ĉ hĉ
    (depthLogCharge L vK (K - (k₀ + 1)) ^ 19) hP0 (Real.rpow_natCast _ 19).ge
    (5 * (6 * CL * (24 / (γF₀ / 2)) ^ 3) * (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)))
    (mul_nonneg (mul_nonneg (by norm_num) hLc0) hG0) hTa
  have hec2 : e * √h ≤ c₄ := by rw [hh]; exact hec
  have hcond := hC₄.2 _ hq0 (hqe.trans hec2)
  have h3sc : 3 * ((L ^ (k₀ + 1) * L ^ m : ℕ) : ℝ) *
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) ≤
      ((L ^ (k₀ + 1) : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 12)
      (Nat.cast_nonneg _)) (Real.rpow_nonneg hq0.le _)).trans h12
  have htx0 : 0 < Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) /
      (1 + √h * Cβ) :=
    div_pos (Real.rpow_pos_of_pos hq0 _)
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Real.sqrt_nonneg _) hCβ0.le))
  have htx : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) /
      (1 + √h * Cβ) < Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) /
      (√h * Cβ) :=
    div_lt_div_of_pos_left (Real.rpow_pos_of_pos hq0 _)
      (mul_pos (Real.sqrt_pos.2 hh0') hCβ0) (by linarith)
  have hϑ0 : 0 ≤ min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2)
      (min (γF₀ / 2 / 8) (1 / ((L ^ m : ℕ) : ℝ))) :=
    le_min (by positivity) (le_min (div_nonneg (half_pos hγ0).le (by norm_num))
      (one_div_nonneg.2 (Nat.cast_nonneg _)))
  have hϑ : min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2)
      (min (γF₀ / 2 / 8) (1 / ((L ^ m : ℕ) : ℝ))) ≤ γF₀ / 2 / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith only [hγ0]))
  have hϑM : min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2)
      (min (γF₀ / 2 / 8) (1 / ((L ^ m : ℕ) : ℝ))) * ((L ^ m : ℕ) : ℝ) ≤ 1 := by
    have hM0 : ((L ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (by omega))
    refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [one_div, inv_mul_cancel₀ hM0]
  have hγr : γF₀ / 2 ≤ γ₀ := by linarith only [hγ2]
  have h4 : 4 ≤ γF₀ / 2 / 4 * ((L ^ m : ℕ) : ℝ) := by linarith only [h16]
  have hκ : decay₀ ≤ 7 * decay₀ + 7 - 1 := by linarith only [Polymer.decay₀_nonneg]
  have hn : L ^ m * (L * chamberFlowSide L m Tr K (k₀ + 1)) =
      L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) := by ring
  have hposs : ∀ r : HolderPair (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
      (L ^ (k₀ + 1) * L ^ m) × (Fin 2 ⊕ Fin 2),
      ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ (k₀ + 1) → ∀ o,
        chamberLegPosition L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
          (L ^ (k₀ + 1) * L ^ m)
          (Sum.inr r) o = torusBlockIndex (L ^ (k₀ + 1))
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (siteCast rfl r.1.1.1.1) :=
    fun r hr o ↦ by simp only [chamberLegPosition, Sum.elim_inr, ite_eq_left hr]
  have hposl : ∀ r : HolderPair (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
      (L ^ (k₀ + 1) * L ^ m) × (Fin 2 ⊕ Fin 2),
      ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ (k₀ + 1) →
        chamberLegPosition L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
          (L ^ (k₀ + 1) * L ^ m)
          (Sum.inr r) 0 = torusBlockIndex (L ^ (k₀ + 1))
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (siteCast rfl r.1.1.1.1) ∧
        chamberLegPosition L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
          (L ^ (k₀ + 1) * L ^ m)
          (Sum.inr r) 1 = torusBlockIndex (L ^ (k₀ + 1))
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (siteCast rfl r.1.1.2.1) :=
    fun r hr ↦ ⟨by simp only [chamberLegPosition, Sum.elim_inr, ite_eq_right hr, ↓reduceIte],
      by simp only [chamberLegPosition, Sum.elim_inr, ite_eq_right hr,
        ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]⟩
  intro k F tx pt Ωsf P γF M rs dsep h_G ϑ₀ αG bN 𝒳 π' Q Qz dPs dP d Hf Kc μs mtc E Cf Dop Iw Vp W
  by_cases hz : ∃ c₀, ĉ c₀ ≠ 0
  · have hne : ∀ c : ↥F, (Q c).Nonempty := fun c ↦
      referenceTail_probeSets_nonempty_admittedPlacement L m Tr K (k₀ + 1) ĉ hĉ hz (F := F)
        (Set.univ : Set Unit) (fun _ c ↦ Q c) (fun _ _ ↦ rfl) () trivial c
    have hdsep : dsep =
        ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ) / (8 * L) - 1 := by
      simp only [dsep, M, rs, k]
      push_cast
      ring
    have hsepQ := (referenceTail_separation_admittedPlacement (t := L ^ (k₀ + 1))
      (N₁ := L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) hE6 (by omega) hη0 hη1 hr hsupp
      (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) hw ĉ hĉ
      (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) hF (Set.univ : Set Unit) hdsep
      (fun c ↦ ((univ : Finset (Fin 3 → ZMod (L ^ (k₀ + 1) *
        (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).filter fun y ↦
          ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
        (torusCoarse (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))
      (fun _ ↦ rfl)).2 () trivial
    have hPC := pathCondition_of_nonempty (Ξ := (Fin 3 → ℝ) × (LatticeLink (Fin 3 →
      ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) Q hne dsep hsepQ
    refine hcδ'.2.2 hCP0 hγP hP 1 1 L hLo hL1 (k₀ + 1) (by omega)
      (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
      ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) ((L : ℝ)⁻¹ ^ 3) hinv3 hμL.le hμ1
      (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) hW.1 hW.2.1
      hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2
      (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) pt (αχ (k₀ + 1)) ↥F (fun c : ↥F ↦ ĉ c) e
      (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) h Cβ orderedEpsilon tx hq0 hqk1 hh0' hCβ0
      hqe hε0.le hqabs hstop hcond hP0 hs₄ hecδ hes3 h3sc htx0 htx
      (fun θ μ ↦ θ μ / (Real.exp (-depthLogCharge L vK (K - k)) *
        ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ)))
      Ωsf (fun x hx ↦ (Set.mem_prod.1 hx).2) Hf (fun _ _ ↦ rfl)
      (chamberLegPosition L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
        (L ^ (k₀ + 1) * L ^ m)) (fun _ _ ↦ rfl) hposs hposl
      (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1)))) 𝒳
      (fun _ X ↦ univ.filter fun g ↦ g ∈ activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
        (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).compLeft (Fin 3))
          (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X)
      (fun _ X j ↦ ZMod.setTorusSupDist {(ofLex j).1.1}
        (polymerUnitNeighbourhood (n := L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (L ^ m)
          (L * chamberFlowSide L m Tr K (k₀ + 1)) X)) ?_ γF ϑ₀ (6 * CL * (24 / (γF₀ / 2)) ^ 3)
      (half_pos hγ0) hγr hϑ0 hϑ le_rfl E Kc (fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j))
      (fun _ X ↦ ((((polymerUnitNeighbourhood (n := L * (L ^ m * chamberFlowSide L m Tr K
        (k₀ + 1))) (L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X) ×ˢ
        (polymerUnitNeighbourhood (n := L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (L ^ m)
          (L * chamberFlowSide L m Tr K (k₀ + 1)) X)).sup
          fun pq ↦ ZMod.torusSupDist pq.1 pq.2 : ℕ) : ℝ))
      (fun _ X ↦ Polymer.size (L * chamberFlowSide L m Tr K (k₀ + 1)) X) h_G (7 * decay₀ + 7)
      (226 * responseScaleConst (3 * responseScaleConst CF₀ γF₀) (γF₀ / 2) ^ 2)
      (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) orderedEpsilon count₀ hG0 hKV hq0
      (fun x hx X _ u hu ↦ hAct.2.1 x hx X u hu) ?_ (fun _ _ j ↦ ZMod.torusSupDist_self _) ?_
      (fun _ _ _ _ ↦ Nat.cast_nonneg _)
      (fun _ _ X hX ↦ Polymer.mul_cast_sup_torusSupDist_filter_le hn hX hϑ0 hϑM) ?_ hQrow
      (1 - (L : ℝ)⁻¹) hinv (sub_le_blockPenaltyCoeff hL1r (by omega)) (min_le_left _ _) rfl αG rfl
      hTs (fun _ _ _ _ ↦ rfl) (fun x hx X _ S ↦ hAct.1 x hx X S) (fun _ _ _ _ ↦ le_rfl) dP
      (fun x c y ↦ ((ZMod.setTorusSupDist {y.1} (Q c) : ℕ) : ℝ)) d (fun x _ c j ↦ hPC.1 x c j)
      (fun x _ ↦ hPC.2.1 x) (fun n s ↦ s.equivFin.symm) W ?_
    · intro x _ X _ i hi o j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hmem := chamberLegPosition_mem_polymerUnitNeighbourhood L (k₀ + 1)
        (N' := (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (M := L ^ m)
        (fun μ ↦ ZMod.torusCast_single _ μ) X i hi o
      exact Nat.cast_le.2 ((ZMod.setTorusSupDist_le (Finset.mem_singleton_self _) hmem).trans_eq
        (ZMod.torusSupDist_comm _ _))
    · intro x _ t _ X _ s hs g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Extraction.subset_activityLegs_of_repr_localInteraction_ne_zero
        (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
          ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hLo m Tr K bE) μs (k₀ + 1) :
          chamberRealActivitySpace (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))
            (L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1))
            (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ((L : ℝ) * ((L ^ m : ℕ) : ℝ))) _ _ X _ s hs g hg
    · intro x _ X hX i j
      have h := ZMod.setTorusSupDist_le_add_sup_add
        (Polymer.nonempty_filter_exists_cubeIndex_mem hn hX) {(ofLex i).1.1} {(ofLex j).1.1}
      rw [ZMod.setTorusSupDist_singleton_singleton,
        ZMod.setTorusSupDist_comm _ {(ofLex j).1.1}] at h
      exact_mod_cast h
    · intro x _ j
      exact Polymer.sum_exp_neg_setTorusSupDist_mul_exp_neg_size_le hn (𝒳 x) (fun _ h ↦ h)
        (ofLex j).1.1 h4 hκ
    · intro x t
      exact (chamberStopTreeLog_connectedPolymers_eq_stepInteraction ρ L k
        (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K)
        (Real.exp (-depthLogCharge L vK (K - k))) (399 / 400) (αχ k) (L ^ k * L ^ m)
        (fun c : ↥F ↦ ĉ c) (fun θ μ ↦ θ μ / (Real.exp (-depthLogCharge L vK (K - k)) *
          ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))) x
        (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) mtc
        (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hLo m Tr K bE) μs
          k).1.1) t).symm
  · simp only [not_exists, not_not] at hz
    have hz' : ∀ (c : Fin 3 → ℕ) l, ĉ c l = 0 := fun c l ↦ congrFun (hz c) l
    have hWc : ∀ x t, W x t = W x 0 := fun x t ↦ by
      simp only [W, Iw, Vp, Cf, hz', Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]
    have hEc : ∀ x X t, E x X t = E x X 0 := fun x X t ↦ by
      simp only [E, hz', Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]
    have hαG : 0 ≤ αG := by
      have h1 : 0 < (1 - (L : ℝ)⁻¹)⁻¹ := inv_pos.2 hinv
      have h2 : 0 < ((L : ℝ)⁻¹ ^ 3)⁻¹ := inv_pos.2 hinv3
      have h3 : 0 ≤ (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3 := by positivity
      exact add_nonneg (mul_nonneg zero_le_two h1.le)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) h2.le) h3)
    have hRN : ∀ (Wt : Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℝ), 0 ≤ Wt → ∀ y,
        0 ≤ ExteriorAlgebra.treeRootNorm bN h_G Wt y := by
      intro Wt hWt y
      unfold ExteriorAlgebra.treeRootNorm
      exact Finset.sum_nonneg fun p' _ ↦ mul_nonneg (pow_nonneg hG0 p')
        (Real.iSup_nonneg fun i ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (norm_nonneg _) (hWt s))
    refine ⟨fun x _ ↦ ?_, fun DVf DDVf _ _ x _ c c' _ t _ ↦ ?_⟩
    · rw [show W x = fun _ ↦ W x 0 from funext (hWc x)]
      exact analyticOnNhd_const
    · have hf : (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u))) =
          fun _ ↦ W x 0 - ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X 0) :=
        funext fun u ↦ congrArg₂ (fun a b ↦ a - b) (hWc x u)
          (Finset.sum_congr rfl fun X _ ↦ congrArg _ (hEc x X u))
      rw [hf, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
      simp only [Pi.zero_apply, _root_.zero_apply, norm_zero]
      exact add_nonneg (mul_nonneg zero_le_two
        (ExteriorAlgebra.treeSumNorm_nonneg bN hG0 (fun _ ↦ zero_le_one) _))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hαG)
          (ExteriorAlgebra.treeSumNorm_nonneg bN hG0 (fun _ ↦ (Real.exp_pos _).le) _))
          (hRN _ (fun _ ↦ (Real.exp_pos _).le) _)) (Real.exp_pos _).le)

/-- **Joint witness at the leaf's own side** for the hypotheses of `stopTreeLogRows_leafData`
(ruling 452/454): `ρ = 1/2` (`0 < ρ < 1`); at `L = 3^800`, where the leaf's flow condition holds
(`flowParameter_le_at_three_pow_eight_hundred`), for every block exponent `m ≥ 2` and every
ceiling `e₀ > 0`, the two-form `β` of `exists_leafData_probeBall_witness` (`β_{01} = φ`,
`β_{10} = -φ`, `φ` the smooth bump at `0`, `β_{01}(0) = 1`) is admitted (`adm = True`) and
smooth (`hβ`), supported in the unit ball, with bounded first and second partial derivatives, and
there is a leaf datum below `e₀` (`v_K = -log(e√h)` at `m̄ = 1/2`, the reference side, the
spacing, the cutoff `K ≥ 3`, the stop, a lattice point whose ball lies in the admitted cell). So
the data binders of N4 are met together at the leaf's side by a NONZERO probe (the branch of the
proof through the frame's path condition). The theorem's premise `hQ` (row 1 of N1) is not
witnessed here: it is owed to N1's discharger on QED-GEOM's branch, with its own joint witness.
The regime-dependent conditions of the frame are not hypotheses of `stopTreeLogRows_leafData`:
they are discharged inside it below its ceiling. -/
theorem stopTreeLogRows_leafData_hypotheses_witness :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    61 * (sizeConst * count₀) * ((3 ^ 800 : ℕ) : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
    ∀ m : ℕ, 2 ≤ m → ∀ e₀ : ℝ, 0 < e₀ →
    ∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (B : ℝ), 0 < B ∧
      (∀ p : Unit, (fun _ ↦ True) p → ∀ μ ν, ContDiff ℝ ∞ ((fun (_ : Unit) ↦ β) p μ ν)) ∧
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - 0‖ ≤ 1) ∧ (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) ∧
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) ∧ β 0 1 0 = 1 ∧
    ∃ (e vK : ℝ) (Tr N K ℓ k₀ : ℕ) (x : ProbeLattice), 0 < e ∧ e ≤ e₀ ∧
      vK = -Real.log (e * √((3 ^ 800) ^ (Int.log (3 ^ 800) (1 / 2 : ℝ)⁻¹).toNat : ℕ)) ∧
      Tr + 1 = m + depthSizeExp (3 ^ 800) 2 vK 0 ∧
      (3 ^ 800) * ℓ = (3 ^ 800) ^ (Tr + (Int.log (3 ^ 800) (1 / 2 : ℝ)⁻¹).toNat) ∧
      K = N + (Int.log (3 ^ 800) (1 / 2 : ℝ)⁻¹).toNat ∧ 3 ≤ K ∧
      k₀ + 1 = stopLevel (3 ^ 800) m 2 Tr K vK ∧
      ∀ y : ProbeSpace,
        ‖y - ((0 : ProbeSpace) + latticePoint (((3 ^ 800 : ℕ) : ℝ) ^ (-(N : ℤ))) x)‖ ≤ 1 + 2 →
        ∀ μ, ((ℓ * (3 ^ 800) ^ N : ℕ) : ℝ) * ((((3 ^ 800 : ℕ) : ℝ) ^ (-(N : ℤ))) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * (3 ^ 800) ^ N : ℕ) : ℝ) * ((((3 ^ 800 : ℕ) : ℝ) ^ (-(N : ℤ))) / 2)) /
            8 := by
  have h13' : ∀ n : ℕ, 3 ≤ n → 13 ≤ 3 ^ n := fun n hn ↦
    le_trans (by norm_num : 13 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by norm_num) hn)
  have h13 : 13 ≤ (3 ^ 800 : ℕ) := h13' 800 (by norm_num)
  refine ⟨by norm_num, by norm_num, flowParameter_le_at_three_pow_eight_hundred,
    fun m hm e₀ he₀ ↦ ?_⟩
  have W := exists_leafData_probeBall_witness (L := 3 ^ 800) h13 hm (mbar := 1 / 2) (by norm_num)
    he₀
  exact W.elim fun β hβ ↦ hβ.elim fun B hB ↦ ⟨β, B, hB.1, fun _ _ ↦ hB.2.1, hB.2.2.1,
    hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.exists_chargeCeiling_stopLegRows_ceilings_leafData_witness_leafSide' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_stopLegRows_ceilings_leafData_witness_leafSide

/-- info: 'AbelianGauge.stopTreeLogRows_leafData' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopTreeLogRows_leafData

/-- info: 'AbelianGauge.stopTreeLogRows_leafData_hypotheses_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopTreeLogRows_leafData_hypotheses_witness
