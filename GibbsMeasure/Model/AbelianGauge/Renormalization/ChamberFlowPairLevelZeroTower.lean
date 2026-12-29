/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairLevelZeroOutput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroTowerExternalBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberMassCounterterm

/-!
# The level-zero step of the pair trajectory, the bound of `F` supplied

QED3.tex 31a47c5 eq:rgnl-integrated-step at `k = 0` (l.12710–12716) with eq:rgnl-F-bound
(l.11822–11824) supplied, at the level-zero data of the pair trajectory and `𝒞' = 0`, with the
level-one density the trajectory's (the first identity of the iteration in the proof of
thm:term-density, l.14173–14189): the supply of the bound of `F` on the sides of the tower
(`exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField`)
composed with
`exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivity_of_rate`.

* `exists_chargeCeiling_chamberTerminalDensity_flowPairOne_eq_setIntegral_levelZero` (in
  `AbelianGauge`).

## References

* QED3.tex 31a47c5: l.6237–6238, l.11822–11824, l.12710–12716, l.12730–12734, l.13528,
  l.13587–13588, l.13612–13613, l.14173–14189.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  EuclideanSpace Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- WEAKER than the print, said first: (1) the frame of
`exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate` (an existential threshold on `m`,
one ceiling `ē` asked of `e_{k_*}`, the hypotheses of prop:rgfl-scales), with `0 < k_*` and the
non-degenerate level data of level `0`; the radius exponent `p₀` is bound BEFORE the threshold on
`m` (the supply of the bound of `F` binds it first); (2) the external family `𝔓'` of level `1` is a
parameter tied to the step's output family only by the equality of the sums at the zero external
connection (the trajectory's `𝔓_1` is not defined on the carrier; l.13612–13613 is not stated
here), and the level-zero family `𝔓_0` and vacuum `ε^v_0` are free; (3) the vacuum and the mass of
level `1` are the step's outputs `L³(ε^v_0 + δε_0^0)` and `L μ_0` (l.12730–12734; `E_0 = 0`,
l.13528): their identity with `chamberFlowPairVacuum` and `chamberFlowPairProduced` at level `1` is
not stated here; (4) the reference mass `L m̄_K` and the character `L^{-1/2} π/e_0` (`= π/e_1`) are
written as the step's output data; (5) "Its coupling maps are the actual trajectory maps"
(l.14185–14186) enters for the ACTIVITY only. The weaker-than-print items of the two composed
statements apply. NOT a REDUCTION: its only premise on another object is the equality of the sums of
the free family `𝔓'`.

**E6(b) at the trajectory's level-zero data, with the level-one density the trajectory's**
(QED3.tex 31a47c5 eq:rgnl-integrated-step at `k = 0`, l.12710–12716, with eq:rgnl-F-bound
l.11822–11824 supplied; the first identity of the iteration in the proof of thm:term-density,
l.14173–14189, at `j = 0`): for every side `S = L^m K'_0` of the tower and every field `A` on it
with `A ∈ Dom_1` (charge `e_1 = L^{1/2} e_0`, Hölder exponent `α`), the integrated density of level
`1` of the pair trajectory (activity `𝓔_1`, read on its native side `L (L^m K'_1)`) at `(A, 0)` is
the box integral, radius `v̂_K^{p₀} = (-log e_0)^{p₀}`, for the standard Gaussian of the
coordinates, of the counting Berezin integral of the level-zero density at the trajectory's
level-zero data (`m̄_K`, `e_0`, `π/e_0`, `ε^v_0`, `μ_0`, `𝔓_0`) at the block field
`A_0^min(A) + Sq_0 ζ` read on `L S`, at `𝒞 = 0`. Proof: the supply of the bound of `F`
(`exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField`) at
`𝒞' = 0`, with `G` the unit type and `f = 0` (the reblocked determinant shift is a scalar,
`reblockFamily_algebraMap`), its data discharged at the trajectory's level-zero data (`K'_0 ≥ 13`,
`0 < m̄_K ≤ 1`, `e^{i e_0 π/e_0} = -1`, `Γ = γ₅`, `‖μ_0‖ ≤ 8 e_0^{3/4-8ε}`, `e_0 ≤ e_{k_*}`, `lblk`
the cube of a chosen point of each slice basis set), then
`exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivity_of_rate` and
`chamberTerminalDensity_congr_of_apply_eq`.

HYPOTHESES ON `L`: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)` beside the print's condition
`c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377); they follow from it by arithmetic
(`four_pow_le_and_le_rpow_of_flowParameter`). -/
theorem exists_chargeCeiling_chamberTerminalDensity_flowPairOne_eq_setIntegral_levelZero
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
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
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      0 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
      ∀ (εv₀ : ℂ)
        (𝔓₀ : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K 0)) →
          (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (0 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓' X 0 =
        ∑ Y ∈ connectedPolymers (chamberFlowSide L m T K 0),
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K 0) with
              X.image (torusCoarse L (chamberFlowSide L m T K 0)) = Y,
            (𝔓₀ X 0 + externalDeterminant (chamberDeterminantTerm ρ L (L ^ m)
              (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X 0) →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hT : L * S = L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      linkTransport hS A ∈ chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
          (L * L ^ 0) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α →
      chamberTerminalDensity ρ ((L : ℝ) * depthMass L mbar K) L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) •
            fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
          ((L : ℂ) ^ 3 * (εv₀ + (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
            (depthLogCharge L vK K ^ p0) : ℂ))) ((L : ℂ) * (μ 0 : ℂ))
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
            (linkTransport hS A)) 0 =
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK K ^ p0))
            (depthLogCharge L vK K ^ p0),
          berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K)
              (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) εv₀ (μ 0 : ℂ)
              (connectedPolymers (L * chamberFlowSide L m T K 0)) 𝔓₀
              (linkTransport hT (chamberBlockField L S 0 bE A z)) 0))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  filter_upwards
    [exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivity_of_rate
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    Filter.eventually_map.1
      (exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField
        (κb := κb) (G := Unit) hρ hρ1 L hL hL5 hε hεbar bE hα0 hα1 p0)] with m H1m H2m
  obtain ⟨ē₁, hē₁, H1⟩ := H1m p0
  obtain ⟨ē₂, hē₂, H2⟩ := @H2m ⟨pow_ne_zero m (NeZero.ne L)⟩
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop μ hμ
    ht h ↦ ?_⟩
  intro εv₀ 𝔓₀ 𝔓' h𝔓 S _ hS hT A hA
  have hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
    ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact Real.sqrt_pos.2 (by norm_num)
      · exact activityLegWeight_pos hw₁ hw₂ _⟩
  have hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
      (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
  have hpos : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have he0 : Real.exp (-depthLogCharge L vK K) ≤ ē₂ := by
    have h0le := exp_neg_depthLogCharge_le_of_le_stopLevel (m := m) (r := r) (T := T) (K := K)
      (vK := vK) hL1.le (Nat.zero_le (stopLevel L m r T K vK))
    rw [Nat.sub_zero] at h0le
    exact h0le.trans (hstop.trans (min_le_right _ _))
  obtain ⟨-, HEB⟩ := H2 _ he he0
  have hK13 : 13 ≤ chamberFlowSide L m T K 0 := by
    have hexp : T + (K - 0) - m - 1 ≠ 0 := by omega
    exact hL13.trans (le_self_pow (by omega) hexp)
  have hμ0 : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
  have hμ1 : depthMass L mbar K ≤ 1 :=
    (depthMass_le_one_div_pow_of_succ_le hL1 hmbar (j := 0) h.2.2.1).trans
      ((div_le_one (by exact_mod_cast pow_pos (NeZero.pos L) _)).2
        (by exact_mod_cast Nat.one_le_pow _ _ (NeZero.pos L)))
  have hanti : ∀ i, chamberGammaFive * chamberGamma i * chamberGammaFive = -chamberGamma i :=
    fun i ↦ by
      rw [chamberGammaFive_mul_chamberGamma, Matrix.neg_mul, Matrix.mul_assoc,
        chamberGammaFive_mul_self, Matrix.mul_one]
  have hm : ‖(μ 0 : ℂ)‖ ≤ 8 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) := by
    have h0 := hμ 0 ht
    rw [Nat.sub_zero] at h0
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.rpow_nonneg he.le (3 / 4 - 8 * ε)]
  have hp0eq : depthLogCharge L vK K ^ p0 =
      (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ p0 := by
    rw [Real.log_exp, neg_neg]
  let lblk : (Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K 0)) × κb ⊕
      NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K 0) →
        Fin 3 → ZMod (L * chamberFlowSide L m T K 0) :=
    fun Υ ↦ cubeIndex (L ^ m) (L * chamberFlowSide L m T K 0)
      (sliceBasisPoints_nonempty (L := L) Υ).choose
  have hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (L ^ m * chamberFlowSide L m T K 0) Υ,
      cubeIndex (L ^ m) (L * chamberFlowSide L m T K 0) x = lblk Υ :=
    fun Υ ↦ ⟨_, sliceBasisPoints_subset_sliceBasisSites Υ
      (sliceBasisPoints_nonempty (L := L) Υ).choose_spec, rfl⟩
  have HE := (HEB (chamberFlowSide L m T K 0) hK13 (depthMass L mbar K) hμ0 hμ1
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    (fun _ ↦ by rw [exp_I_mul_ofReal_mul_ofReal_pi_div he.ne']; norm_num)
    chamberGammaFive isHermitian_chamberGammaFive chamberGammaFive_mul_self hanti α hα0 εv₀
    (μ 0 : ℂ) hm 𝔓₀ (depthLogCharge L vK K ^ p0) hp0eq (by ring)
    (fun _ ↦ mem_connectedPolymers)
    (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
    (fun _ ↦ rfl) lblk hlblk 0
    (fun x ↦ cubeIndex (L * L ^ 0 * L ^ m) (chamberFlowSide L m T K 0) x.1) S hS hT A 0 hA
    (zero_mem_differenceDomain_chamber hpos)).2
  have h0 : (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0)
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0)))
        (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp [connectionScale]
  rw [h0] at HE
  have S1 := H1 r T K vK mbar hvK hr hscale h31 hTs hKs hmbar (hstop.trans (min_le_left _ _)) μ hμ
    ht h ((L : ℝ) * depthMass L mbar K)
    ((L : ℝ) ^ (-(1 / 2) : ℝ) •
      fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    ((L : ℂ) ^ 3 * (εv₀ + (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
      (depthLogCharge L vK K ^ p0) : ℂ))) ((L : ℂ) * (μ 0 : ℂ))
    (fun (Y : Finset (Fin 3 → ZMod (chamberFlowSide L m T K 0)))
        (C'' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0)))
          (Fin 3) → ℂ) ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K 0) with
          X.image (torusCoarse L (chamberFlowSide L m T K 0)) = Y,
        (𝔓₀ X (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) (C'', 0)).1 +
          externalDeterminant (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K 0) 0
            (depthMass L mbar K) (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X
            (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) (C'', 0)).1))
    𝔓' (by simp only [h0]; exact h𝔓) (linkTransport hS A) hA
    (fun Y ζ ↦ by apply levelZeroStepActivity_mem_even)
  refine (S1.symm.trans ?_).trans HE
  apply chamberTerminalDensity_congr_of_apply_eq
  · rfl
  · intro X
    simp only [reblockFamily_algebraMap, one_div]

end AbelianGauge
