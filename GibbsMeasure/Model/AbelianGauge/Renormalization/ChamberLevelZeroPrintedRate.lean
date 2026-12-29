/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairPrinted
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionSpec
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevels
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonDomainPreservation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberMassCounterterm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationLogarithmHolomorphy
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBlockPhase

/-!
# The level-zero premise of the tuned pair at every decay rate

QED3.tex 31a47c5 eq:rgfl-window-estimates (l.13552–13573) "include `j = 0` with `E = Ẽ = 0`,
using the chamber case of thm:rgnl-current-step" (l.13587–13588), at every decay rate `κ` of
eq:rg-contraction-polymer-parameters (l.10016–10019, `7 κ₀ + 7 ≤ κ ≤ L (κ - 6 κ₀ - 4) - 1`).

* `exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate`: the premise `hprint₀` of
  `chamberTunedFlowPair_spec_of_printed` (TunedPairPrinted) at EVERY rate `κ_d` of the window,
  for every `0 < ε ≤ 1/200`, every large `m` and every `p₀`, below one charge ceiling asked at the
  stop, at the flow data of prop:rgfl-scales: a theorem about the carrier's objects.
* `exists_chargeCeiling_levelZeroPrinted_size`, `exists_chargeCeiling_levelZeroPrinted_lipschitz`:
  clauses (a)–(b) and (c) at generic data (cube side `M`, torus `K'`, charge `e`, mass, character,
  box radius), below one charge ceiling, from lane C9's level-zero membership with the bound and
  eq:rgnl-coupling-Lipschitz at `k = 0`.
* `Extraction.activityNorm_restrictFamily_add_sub_add_le`: the difference of two one-connection
  families with the same first summand is bounded by the pair norm of the difference of the
  second summands (QED3.tex 31a47c5 l.13585–13586, "For differences the determinant term
  cancels", with the restriction to `𝒞 = 0`, l.8675–8678).
* `levelZeroSizeLine_le`, `levelZeroLipschitzLine_le`: the numerical steps from the bounds of
  the level-zero statements to the size and Lipschitz lines of eq:rgfl-window-estimates.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): eq:rgfl-window-estimates (l.13552–13590), prop:rgfl-scales
  (l.13403–13431), eq:rg-contraction-polymer-parameters (l.10016–10019), the one-connection
  spaces and the restriction (l.8665–8678).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology SimpleGraph Metric Parametrix

namespace AbelianGauge

open Extraction Polymer

namespace Extraction

/-- **The difference of two one-connection families with a common summand** (home:
`HolomorphicActivity`, after `activityNorm_restrictFamily`; QED3.tex 31a47c5 l.13585–13586, "For
differences the determinant term cancels", with the restriction to `𝒞 = 0`, l.8675–8678): if
`dom × {0}` lies in `dom'` and `F - F'` is `D` read at `(𝒜, 0)`, the norm of
`(R + F)|_dom - (R + F')|_dom` is at most the norm of `D` on `dom'`. -/
theorem activityNorm_restrictFamily_add_sub_add_le {C G T₁ T₂ : Type*} [Fintype G]
    [LinearOrder G] [Zero T₂] {w : G → ℝ} {κ : ℝ} {d : Finset C → ℝ} {dom : Set T₁}
    {dom' : Set (T₁ × T₂)} {R F F' : Finset C → T₁ → ExteriorAlgebra ℂ (G → ℂ)}
    {D : Finset C → T₁ × T₂ → ExteriorAlgebra ℂ (G → ℂ)}
    (hdom : ∀ A ∈ dom, (A, (0 : T₂)) ∈ dom') (hD : ∀ X A, F X A - F' X A = D X (A, 0)) :
    activityNorm w κ d Set.univ (restrictFamily dom (fun X A ↦ R X A + F X A) -
        restrictFamily dom (fun X A ↦ R X A + F' X A)) ≤ activityNorm w κ d dom' D := by
  have h : restrictFamily dom (fun X A ↦ R X A + F X A) -
      restrictFamily dom (fun X A ↦ R X A + F' X A) =
      restrictFamily dom (fun X A ↦ D X (A, 0)) := by
    funext X A
    simp only [restrictFamily, Pi.sub_apply, add_sub_add_left_eq_sub, hD]
  rw [h, activityNorm_restrictFamily]
  exact activityNorm_comp_le_of_mapsTo (f := fun A ↦ (A, (0 : T₂))) hdom D

end Extraction

section Lines

/-- **The size line at level zero** (QED3.tex 31a47c5 eq:rgfl-window-estimates l.13561–13565 at
`j = 0`, `E = 0`): for `0 < x ≤ 1`, `0 ≤ e ≤ x` and `0 ≤ ε ≤ 1/200`,
`x^{1/4-2ε} + e^{1/4-6ε} ≤ x^{1/4-7ε} (2 x^ε)`; at `x = L^{1/2} e_0` the left side is the bound of
`Φ_0(m, 0)` in `K_1` and the right side is the printed size line. -/
theorem levelZeroSizeLine_le {x e ε : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (he : 0 ≤ e) (hex : e ≤ x)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 200) :
    x ^ (1 / 4 - 2 * ε) + e ^ (1 / 4 - 6 * ε) ≤ x ^ (1 / 4 - 7 * ε) * (2 * x ^ ε) := by
  have h1 : x ^ (1 / 4 - 2 * ε) ≤ x ^ (1 / 4 - 6 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have h2 : e ^ (1 / 4 - 6 * ε) ≤ x ^ (1 / 4 - 6 * ε) :=
    Real.rpow_le_rpow he hex (by linarith)
  have h3 : x ^ (1 / 4 - 7 * ε) * (2 * x ^ ε) = 2 * x ^ (1 / 4 - 6 * ε) := by
    rw [mul_left_comm, ← Real.rpow_add hx, show 1 / 4 - 7 * ε + ε = 1 / 4 - 6 * ε by ring]
  linarith

/-- **The Lipschitz line at level zero** (QED3.tex 31a47c5 eq:rgfl-window-estimates
l.13566–13571 at `j = 0`, `E = Ẽ = 0`): for `0 < x`, `0 ≤ e ≤ x`, `ε ≤ 1/200` and `Q ≥ 0`,
`e^{1/4-6ε} Q ≤ x^{1/4-7ε} (x^ε Q)`; at `x = L^{1/2} e_0` and `Q = |μ - μ'| / e_0^{3/4-8ε}` the left
side is eq:rgnl-coupling-Lipschitz at `k = 0` and the right side is the printed line. -/
theorem levelZeroLipschitzLine_le {x e ε Q : ℝ} (hx : 0 < x) (he : 0 ≤ e) (hex : e ≤ x)
    (hε1 : ε ≤ 1 / 200) (hQ : 0 ≤ Q) :
    e ^ (1 / 4 - 6 * ε) * Q ≤ x ^ (1 / 4 - 7 * ε) * (x ^ ε * Q) := by
  have h2 : e ^ (1 / 4 - 6 * ε) ≤ x ^ (1 / 4 - 6 * ε) :=
    Real.rpow_le_rpow he hex (by linarith)
  have h3 : x ^ (1 / 4 - 7 * ε) * (x ^ ε * Q) = x ^ (1 / 4 - 6 * ε) * Q := by
    rw [← mul_assoc, ← Real.rpow_add hx, show 1 / 4 - 7 * ε + ε = 1 / 4 - 6 * ε by ring]
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 hQ

end Lines

section EveryRate

/-- **The level-zero data of the tuned flow** (QED3.tex 31a47c5 prop:rgfl-scales l.13403–13431,
eq:rgfl-scale-ranges l.13410–13422, `m̄ > 0` l.13335): under the hypotheses of prop:rgfl-scales and
`K > s_*`, the bare mass `μ̂_K` lies in `[0, 1]`, the torus side `K'_0` of level zero is odd and at
least `13`, the volume condition `L^m v̂_K² ≤ L L^m K'_0` of the determinant term holds
(`(-log e_0)² = v̂_K²`), and the level-zero charge `e_0` is at most the charge `e_{k_*}` at the stop
(`v̂` increases with the depth). -/
theorem chamberFlowLevelZero_data (L : ℕ) [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) {m r T K : ℕ}
    {vK mbar : ℝ} (hvK : 1 ≤ vK) (hr : 2 ≤ r)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) (h31 : (31 * L + 16 : ℝ) < vK ^ r)
    (hT : depthSizeIndex L m r T vK 0 ≤ 0) (hK : stopDepth L m r T vK < K) (hmbar : 0 < mbar) :
    0 ≤ depthMass L mbar K ∧ depthMass L mbar K ≤ 1 ∧ 13 ≤ chamberFlowSide L m T K 0 ∧
      Odd (chamberFlowSide L m T K 0) ∧
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) ∧
      Real.exp (-depthLogCharge L vK K) ≤
        Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) := by
  have hL1 : 1 < L := by omega
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  obtain ⟨-, hodd, h13⟩ := unitSide_eq_chamberFlowSide (K := K) (j := 0) hL13 hL hvK0 hscale h31
    hT (by omega)
  have hvol : ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
      ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) := by
    rw [Real.log_exp, neg_neg]
    have hv := sq_depthLogCharge_le_unitSide hL13 hvK hr hscale h31 hT hK.le
    calc ((L ^ m : ℕ) : ℝ) * depthLogCharge L vK K ^ 2
        ≤ ((L ^ m : ℕ) : ℝ) * ((L : ℝ) * (L : ℝ) ^ (T + K - m - 1)) :=
          mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
      _ = ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) := by
          simp only [chamberFlowSide, Nat.sub_zero]
          push_cast
          ring
  have he0 : Real.exp (-depthLogCharge L vK K) ≤
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hc : ((K - stopLevel L m r T K vK : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1'
    have hprod : ((K - stopLevel L m r T K vK : ℕ) : ℝ) / 2 * Real.log L ≤
        (K : ℝ) / 2 * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith only [hc]) hlog
    simp only [depthLogCharge]
    linarith only [hprod]
  exact ⟨(depthMass_pos hL1 hmbar K).le, depthMass_le_one hL1 hmbar K, h13, hodd, hvol, he0⟩

/-- **The level-zero member of `K_1` with its activity bound, below one charge ceiling, at generic
data** (QED3.tex 31a47c5 eq:rgfl-window-estimates l.13561–13565 at `j = 0`, `E = 0`,
l.13587–13588; the step at level zero l.12869–12876). A theorem about the carrier's objects.
WEAKER THAN THE PRINT, said first: the existential threshold on `M` and the existential ceiling
`ē` after `p`; the restricted family is the carrier's `𝓛δE_0^det(·; 𝒜, 0) + E_0^*(μ, 0)` (for the
printed `Φ_0` the labels of
`exists_chargeCeiling_levelZeroStepActivity_zero_mem_chamberRealSingleActivitySpace` hold).
ORDER OF THE BINDERS: the rate `κ` and `ε` (arguments), then `∀ᶠ M`, then `p`, then `ē`, then the
charge `e ≤ ē`, the data `K', m₀, α_χ` and the box radius `p₀' = (-log e)^p`. CONCLUSION:
`L^{1/2} e ≤ 1`, and for every `|μ| ≤ e^{3/4-8ε}` the restriction to `R̃_1` of
`𝓛δE_0^det(·; 𝒜, 0) + E_0^*(μ, 0)` is the family of a member `F` of `K_1` at the charge `L^{1/2} e`
whose activity norm is at most `(L^{1/2} e)^{1/4-2ε} + e^{1/4-6ε}`. Proof: lane C9's level-zero
membership with the bound at `C^F = 32 a' e^{27(κ+2)}`; the calibration of the determinant term
and `L^{1/2} e ≤ 1` below the ceiling. -/
theorem exists_chargeCeiling_levelZeroPrinted_size (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {κ : ℝ}
    (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)}
    (hbE : IsReflectionEigenbasis bE) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 200)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (p : ℝ), ∃ ē : ℝ, 0 < ē ∧
      ∀ e : ℝ, 0 < e → e ≤ ē → ∀ (K' : ℕ) [NeZero K'] (m₀ : ℝ), 0 ≤ m₀ → m₀ ≤ 1 →
      13 ≤ K' → Odd K' → (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ p₀' : ℝ, (-Real.log e) ^ p = p₀' → ∀ [Fact (0 < p₀')]
        [Fact (∀ g : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
          0 < activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
          (fun g : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
            activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
          (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      (L : ℝ) ^ (1 / 2 : ℝ) * e ≤ 1 ∧
      ∀ μ : ℝ,
          |μ| ≤ e ^ (3 / 4 - 8 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (M * K') (M) (K')
            ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε α κ
            ((L : ℝ) * (M : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (M * K') (M) ((L : ℝ) * (M : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * K'))
                  (fun X ↦ X.image (torusCoarse L (K')))
                  (chamberLegScaling (show L ^ 0 * (L * (M * K')) =
                      L * L ^ 0 * (M * K') by ring)
                    (show L ^ 0 * M ≤ L * L ^ 0 * M by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (M * K'))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M *
                    K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (M)
                      (K') 0 (m₀)
                      (e)
                      αχ) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                  (fun x ↦ torusCoarse L (M * K')
                    (torusCoarse (L ^ 0) (L * (M * K')) x)) L
                  (m₀) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M *
                    K')))) L 1 ZMod.torusLift)
                  (e) α
                  αχ (μ : ℂ)
                  (connectedPolymers (L * K')) bE
                  (p₀')
                  (fun g : ActivityLeg (L ^ 0 * (L * (M * K')))
                      (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (e ^ (-1 / 4 : ℝ) / 4)
                      (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * K'))
                  (connectedPolymers (L * K'))
                  (connectedPolymers (L * K')) Y A) ∧
            activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
              F.1.1 ≤ ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) +
                e ^ (1 / 4 - 6 * ε)) := by
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨γd, -, a', -, -, H₁⟩ :=
    exists_chargeCeiling_levelZeroStepActivity_zero_mem_chamberRealSingleActivitySpace ρ hρ hρ1
      hκ L hL hL5 hLκ hα0 hα1 hbE hε hε1 (αh := 1 / 2) (by norm_num) (by norm_num)
  refine H₁.mono fun M HM ↦ ?_
  intro _ p
  obtain ⟨ē₁, hē₁, G₁⟩ := HM p
  obtain ⟨ē₃, hē₃, G₃⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    ((eventually_mul_rpow_le (8 * (sizeConst * count₀) * (L : ℝ) ^ 3 *
      determinantCalibConst (32 * a' * Real.exp (27 * (κ + 2))) 0 0 M * (M : ℝ) ^ 3) one_pos
        (by linarith : (0 : ℝ) < 2 * ε)).and
      (eventually_mul_rpow_le ((L : ℝ) ^ (1 / 2 : ℝ)) one_pos one_pos))
  refine ⟨min ē₁ ē₃, lt_min hē₁ hē₃, fun e he heē K' _ m₀ hm0 hm1 h13 hodd hvol αχ hχ p₀' hp₀'
    _ _ _ ↦ ?_⟩
  subst hp₀'
  obtain ⟨hcal, hx1⟩ := G₃ e he (heē.trans (min_le_right _ _))
  rw [Real.rpow_one] at hx1
  have hμ8 : ∀ μ : ℝ, |μ| ≤ e ^ (3 / 4 - 8 * ε) → ‖(μ : ℂ)‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) :=
    fun μ hμ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h0 := Real.rpow_pos_of_pos he (3 / 4 - 8 * ε)
      linarith
  refine ⟨hx1, fun μ hμ ↦ ?_⟩
  obtain ⟨E, hE, hEeq, hEn⟩ :=
    G₁ e he (heē.trans (min_le_left _ _)) (32 * a' * Real.exp (27 * (κ + 2))) 0 0 le_rfl le_rfl
      hcal K' m₀ hm0 hm1 h13 hodd hvol α hα0 αχ hχ (μ : ℂ) (hμ8 μ hμ) (Complex.conj_ofReal μ)
      (fun _ ↦ mem_connectedPolymers) (fun _ ↦ mem_connectedPolymers)
      (fun _ ↦ mem_connectedPolymers) (fun _ ↦ mem_connectedPolymers)
      (fun g : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
      (fun _ ↦ rfl)
      (chamberLegScaling (show L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K') by ring)
        (show L ^ 0 * M ≤ L * L ^ 0 * M by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
  exact ⟨⟨E, hE⟩, hEeq, hEn⟩

/-- **The level-zero Lipschitz bound, below one charge ceiling, at generic data** (QED3.tex
31a47c5 eq:rgfl-window-estimates l.13566–13571 at `j = 0`, `E = Ẽ = 0`, l.13585–13588: "For
differences the determinant term cancels"). A theorem about the carrier's objects. WEAKER THAN THE
PRINT, said first: the existential threshold on `M` and the existential ceiling `ē` after `p`.
ORDER OF THE BINDERS: as `exists_chargeCeiling_levelZeroPrinted_size`. CONCLUSION: for
`|μ|, |μ'| ≤ e^{3/4-8ε}` the activity norm of the difference of the restrictions to `R̃_1` of
`𝓛δE_0^det(·; 𝒜, 0) + E_0^*(μ, 0)` and of the same at `μ'` is at most
`e^{1/4-6ε} |μ - μ'| / e^{3/4-8ε}`. Proof: the determinant terms cancel and the restriction to
`𝒞 = 0` has norm at most one (`activityNorm_restrictFamily_add_sub_add_le`, l.8675–8678);
eq:rgnl-coupling-Lipschitz at `k = 0` (`exists_chargeCeiling_levelZeroScaledCorrection_lipschitz`).
-/
theorem exists_chargeCeiling_levelZeroPrinted_lipschitz (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 200)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (p : ℝ), ∃ ē : ℝ, 0 < ē ∧
      ∀ e : ℝ, 0 < e → e ≤ ē → ∀ (K' : ℕ) [NeZero K'] (m₀ : ℝ), 0 ≤ m₀ → m₀ ≤ 1 →
      13 ≤ K' → Odd K' → (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ p₀' : ℝ, (-Real.log e) ^ p = p₀' → ∀ [Fact (0 < p₀')]
        [Fact (∀ g : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
          0 < activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
          (fun g : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
            activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
          (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      ∀ μ μ' : ℝ, |μ| ≤ e ^ (3 / 4 - 8 * ε) → |μ'| ≤ e ^ (3 / 4 - 8 * ε) →
            activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
            (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (M * K') (M) ((L : ℝ) * (M : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * K'))
                  (fun X ↦ X.image (torusCoarse L (K')))
                  (chamberLegScaling (show L ^ 0 * (L * (M * K')) =
                      L * L ^ 0 * (M * K') by ring)
                    (show L ^ 0 * M ≤ L * L ^ 0 * M by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (M * K'))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M *
                    K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (M)
                      (K') 0 (m₀)
                      (e)
                      αχ) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                  (fun x ↦ torusCoarse L (M * K')
                    (torusCoarse (L ^ 0) (L * (M * K')) x)) L
                  (m₀) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M *
                    K')))) L 1 ZMod.torusLift)
                  (e) α
                  αχ (μ : ℂ)
                  (connectedPolymers (L * K')) bE
                  (p₀')
                  (fun g : ActivityLeg (L ^ 0 * (L * (M * K')))
                      (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (e ^ (-1 / 4 : ℝ) / 4)
                      (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * K'))
                  (connectedPolymers (L * K'))
                  (connectedPolymers (L * K')) Y A) -
            restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (M * K') (M) ((L : ℝ) * (M : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * K'))
                  (fun X ↦ X.image (torusCoarse L (K')))
                  (chamberLegScaling (show L ^ 0 * (L * (M * K')) =
                      L * L ^ 0 * (M * K') by ring)
                    (show L ^ 0 * M ≤ L * L ^ 0 * M by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (M * K'))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M *
                    K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (M)
                      (K') 0 (m₀)
                      (e)
                      αχ) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                  (fun x ↦ torusCoarse L (M * K')
                    (torusCoarse (L ^ 0) (L * (M * K')) x)) L
                  (m₀) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M *
                    K')))) L 1 ZMod.torusLift)
                  (e) α
                  αχ (μ' : ℂ)
                  (connectedPolymers (L * K')) bE
                  (p₀')
                  (fun g : ActivityLeg (L ^ 0 * (L * (M * K')))
                      (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (e ^ (-1 / 4 : ℝ) / 4)
                      (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * K'))
                  (connectedPolymers (L * K'))
                  (connectedPolymers (L * K')) Y A)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (|μ - μ'| / e ^ (3 / 4 - 8 * ε))) := by
  have hw0 : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> simp
  refine (exists_chargeCeiling_levelZeroScaledCorrection_lipschitz ![6, 6 * √2, 6 * √2, 6] ρ hρ
    hρ1 hw0 rfl hκ L hL hL5 hLκ (bL := (L : ℝ)⁻¹) (by positivity) hα0 hα1 bE).mono
    fun M HM ↦ ?_
  intro _ p
  obtain ⟨ē₂, hē₂, G₂⟩ := HM ε p hε hε1
  refine ⟨ē₂, hē₂, fun e he heē K' _ m₀ hm0 _ h13 _ _ αχ _ p₀' hp₀' _ _ _ ↦ ?_⟩
  subst hp₀'
  have hx : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hμ1 : ∀ μ : ℝ, |μ| ≤ e ^ (3 / 4 - 8 * ε) → ‖(μ : ℂ)‖ ≤ e ^ (3 / 4 - 8 * ε) :=
    fun μ hμ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hμ
  have hanti : ∀ ν, chamberGammaFive * chamberGamma ν * chamberGammaFive = -chamberGamma ν :=
    fun ν ↦ by
      rw [chamberGammaFive_mul_chamberGamma, neg_mul, mul_assoc, chamberGammaFive_mul_self,
        mul_one]
  have h𝒳 : ∀ X ∈ connectedPolymers (L * K'), X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ by
    have hc := mem_connectedPolymers.1 hX
    obtain ⟨⟨y, hy⟩⟩ := hc.nonempty
    exact ⟨⟨y, Finset.mem_coe.1 hy⟩, hc⟩
  have h𝒴 : ∀ Y ∈ connectedPolymers (L * K'), ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected := fun Y hY ↦ mem_connectedPolymers.1 hY
  obtain ⟨lblk, hlblk⟩ := exists_lblk (L := L) (N := M * K') (K := L * K') (M := M) (κb := κb)
  intro μ μ' hμ hμ'
  have hLip := G₂ e he heē chamberGammaFive isHermitian_chamberGammaFive
    chamberGammaFive_mul_self hanti K' m₀ hm0 h13 α hα0 αχ (μ : ℂ) (μ' : ℂ) (hμ1 μ hμ)
    (hμ1 μ' hμ') (connectedPolymers (L * K')) h𝒳
    (fun g : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1)
    (fun _ ↦ rfl) h𝒴 (fun _ ↦ mem_connectedPolymers) h𝒴 lblk hlblk rfl
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hLip
  exact (activityNorm_restrictFamily_add_sub_add_le
    (by intro A hA; exact ⟨hA, zero_mem_differenceDomain_chamber hx⟩)
    (by intro X A; rfl)).trans hLip

/-- **The level-zero premise `hprint₀` of the tuned pair at EVERY decay rate** (QED3.tex 31a47c5
l.13587–13588, "These arguments include `j = 0` with `E = Ẽ = 0`, using the chamber case of
thm:rgnl-current-step", in eq:rgfl-window-estimates l.13552–13573, at every rate `κ_d` of
eq:rg-contraction-polymer-parameters l.10016–10019). A THEOREM about the carrier's objects: no
premise is the conclusion of another statement.

WEAKER THAN THE PRINT, said first: the existential frame (an existential threshold on the
exponent `m` of the cube side `L^m`; an existential charge ceiling `ē` chosen after the rate, `ε`,
`m` and `p₀`, asked of the charge at the stop `e_{k_*} = exp(-v̂_{K-k_*})`: that the print's
`e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies it is not shown); the hypotheses of prop:rgfl-scales
(l.13403–13431) and `m̄ > 0` (l.13335) are kept; the restricted level-zero family is the carrier's
`𝓛δE_0^det(·; 𝒜, 0) + E_0^*(μ, 0)` of
`exists_chargeCeiling_levelZeroStepActivity_zero_mem_chamberRealSingleActivitySpace` (for the
printed `Φ_0` that statement's labels hold: a reduction on the printed `C_d` at `k = 0` and the
step's density identities); the `‖·‖^x` clause (l.13574) is
not stated. The rate is NOT a weakening: every rate of the window.

HYPOTHESIS ON `L` NOT IN THE PRINT'S WORDS: `4 ^ 8 ≤ L` (`hL8`); the print has `L` odd with
`L ≥ 13` (l.13358) and `c_fl L^{-3/8+6/200} ≤ 1/16`, `L^{-5/8} ≤ 1/4` (l.13377–13378); that the
print's conditions imply it is not shown.

ORDER OF THE BINDERS (that of the consumer
`exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero_of_rate`): the rate `κ_d` first,
then `ε`, then the threshold on `m`, then `p₀`, then the ceiling `ē`, then the data
`r, T, K, v_K, m̄`, their hypotheses, the charge at the stop and the level data `h`. The rate
`κ_d`, `ε`, `m`, `p₀` come before `ē`: the ceiling depends on them; it does not depend on the data.

CONCLUSION: the text of `hprint₀` of `chamberTunedFlowPair_spec_of_printed` (TunedPairPrinted) at
`κ := κ_d`: for `|μ| ≤ e_0^{3/4-8ε}` (a) the restricted family `𝓛δE_0^det(·; 𝒜, 0) + E_0^*(μ, 0)`
on `R̃_1` is the family of a member of `K_1` at the charge `L^{1/2} e_0`; (b) every such member has
the size line `‖F‖ ≤ (L^{1/2} e_0)^{1/4-7ε} · 2 (L^{1/2} e_0)^ε`; (c) every two have the Lipschitz
line `‖F - F'‖ ≤ (L^{1/2} e_0)^{1/4-7ε} (L^{1/2} e_0)^ε |μ - μ'| / e_0^{3/4-8ε}` (the determinant
term cancels, l.13585–13586). Proof: `exists_chargeCeiling_levelZeroPrinted_size` (lane C9's
level-zero membership with the bound, l.12869–12876) and
`exists_chargeCeiling_levelZeroPrinted_lipschitz` (eq:rgnl-coupling-Lipschitz at `k = 0`) at
`M = L^m`, `K' = K'_0`, `q = e_0 = exp(-v̂_K)`, the mass `μ̂_K`, `α_χ = π / e_0` and the radius
`(-log e_0)^{p₀} = v̂_K^{p₀}`; the data: `K'_0` odd and at least `13`
(`unitSide_eq_chamberFlowSide`), the volume `L^m v̂_K² ≤ L L^m K'_0`
(`sq_depthLogCharge_le_unitSide`), `0 ≤ μ̂_K ≤ 1`, `e_0 ≤ e_{k_*}` (`v̂` increases with the
depth). No rescaling of the fluctuation generator enters.

Label RV133-u. THE LEVEL-ZERO WINDOW LINES AND MEMBERSHIP OF THE ONE-CONNECTION STEP, EVERY
RATE, IN AN EXISTENTIAL FRAME. QED3.tex 31a47c5 l.13587–13588 ('These arguments include j=0 with
E=Ẽ=0, using the chamber case of thm:rgnl-current-step') for the second and third lines of
eq:rgfl-window-estimates (l.13566–13571) and the membership 𝓔⁺ ∈ K_1 (l.12717 at k = 0, 𝓔⁺ =
𝓛δE_0^det + E_0^*(m,0), l.12734, at 𝒞 = 0, l.12869–12876): for |μ| ≤ w_0^m = e_0^{3/4−8ε}, (a)
the family 𝓛δE_0^det(·; 𝒜, 0) + E_0^*(μ, 0) restricted to R̃_1 is the family of a member of K_1
at the charge e_1 = L^{1/2}e_0; (b) ‖Φ_0(μ,0)‖ ≤ w_1^E·2e_1^ε; (c) ‖Φ_0(μ,0) − Φ_0(μ′,0)‖ ≤
w_1^E·e_1^ε·|μ − μ′|/w_0^m. At every rate 7κ₀+7 ≤ κ_d ≤ L(κ_d − 6κ₀ − 4) − 1 (l.10017–10018) and
0 < ε ≤ 1/200. NOT STATED: the size line in ‖·‖^x (l.13574); the first line of the window
(l.13562–13565, trivial at E = Ẽ = 0). THE FAMILY is the carrier's (chamberDeterminantTerm at
the bare mass depthMass L m̄ K, levelZeroSingleScaledCorrection); that it is the printed 𝓔⁺
carries the labels of
exists_chargeCeiling_levelZeroStepActivity_zero_mem_chamberRealSingleActivitySpace. EXISTENTIAL
FRAME, weaker than the print: a threshold on the exponent m of M = L^m (eventually in m) and a
charge ceiling ē asked of the stop charge, e_{k_*} ≤ ē; that the print's M and its ceiling (0 <
e√h ≤ ē₁, l.13380; e_* ≤ e_K ≤ ē₁, l.13415) meet them is not shown. HYPOTHESES NOT IN THE
PRINT'S WORDS: 4⁸ ≤ L (the print: L odd ≥ 13, l.13358, with c_fl L^{−3/8+6/200} ≤ 1/16,
l.13377); the scale hypotheses of prop:rgfl-scales in the carrier's form (depthSizeIndex,
stopDepth); m̄ > 0. GENERALISATION: 0 ≤ α < 1; real p₀. BINDER ORDER: ρ, L, α, the block basis;
∀ κ_d; ∀ ε; eventually in m; ∀ p₀; ∃ ē; ∀ r, T, K, v_K, m̄ with their hypotheses and e_{k_*} ≤
ē; the level data. ē depends on κ_d, ε, m, p₀ and not on the volume data. -/
theorem exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (0 + 1)),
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
        (Nat.cast_pos.2 (NeZero.pos L)) _) he);
      ((∀ μ : ℝ,
          |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                  (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                      L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                    (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                      (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                      (Real.exp (-depthLogCharge L vK K))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                  (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                    (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                  (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                  (Real.exp (-depthLogCharge L vK K)) α
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                  (depthLogCharge L vK K ^ p0)
                  (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                      (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A)) ∧
      (∀ μ : ℝ,
          |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          ∀ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                  (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                      L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                    (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                      (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                      (Real.exp (-depthLogCharge L vK K))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                  (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                    (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                  (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                  (Real.exp (-depthLogCharge L vK K)) α
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                  (depthLogCharge L vK K ^ p0)
                  (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                      (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) →
          ‖F‖ ≤
            ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK K)) ^ (1 / 4 - 7 * ε) *
              (2 * ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ ε)) ∧
      ∀ μ μ' : ℝ,
          |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          |μ'| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          ∀ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                  (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                      L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                    (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                      (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                      (Real.exp (-depthLogCharge L vK K))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                  (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                    (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                  (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                  (Real.exp (-depthLogCharge L vK K)) α
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                  (depthLogCharge L vK K ^ p0)
                  (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                      (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) →
          ∀ F' : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F'.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
              (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3))
              (fun Y A ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                  (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                      L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                    (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                  (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                  (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                    (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                      (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                      (Real.exp (-depthLogCharge L vK K))
                      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y (A, 0) +
                levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                  (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                  (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                    (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                  (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                  (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                    chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                  (Real.exp (-depthLogCharge L vK K)) α
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ' : ℂ)
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                  (depthLogCharge L vK K ^ p0)
                  (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                      (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) →
          ‖F - F'‖ ≤
            ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK K)) ^ (1 / 4 - 7 * ε) *
              (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ ε *
                (|μ - μ'| / Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε)))) := by
  intro κd hκ hLκ ε hε hε1
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have HA := exists_chargeCeiling_levelZeroPrinted_size ρ hρ hρ1 hκ L hL hL5 hLκ hα0 hα1 hbE hε
    hε1
  have HC := exists_chargeCeiling_levelZeroPrinted_lipschitz ρ hρ hρ1 hκ L hL hL5 hLκ hα0 hα1 bE
    hε hε1
  refine ((Filter.eventually_map.1 HA).and (Filter.eventually_map.1 HC)).mono fun m hm ↦ ?_
  beta_reduce at hm
  intro p0
  have Hp₁ := @hm.1 ⟨pow_ne_zero m (NeZero.ne L)⟩ p0
  have Hp₂ := @hm.2 ⟨pow_ne_zero m (NeZero.ne L)⟩ p0
  refine Hp₁.elim fun ē₁ hē₁ ↦ Hp₂.elim fun ē₂ hē₂ ↦ ⟨min ē₁ ē₂, lt_min hē₁.1 hē₂.1,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop h ↦ ?_⟩
  have hd : 0 < depthLogCharge L vK K := h.2.1
  have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
  have hdat := chamberFlowLevelZero_data L hL hL13 hvK hr hscale h31 hT hK hmbar
  have he0 : Real.exp (-depthLogCharge L vK K) ≤ min ē₁ ē₂ := hdat.2.2.2.2.2.trans hstop
  have hrad : (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ p0 =
      depthLogCharge L vK K ^ p0 := by
    rw [Real.log_exp, neg_neg]
  have hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos hd _⟩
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
  have hχq : ∀ q : ℝ, q ≠ 0 → Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) = -1 := by
    intro q hq
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
    have h2 : Complex.I * q * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
      rw [Complex.ofReal_div]
      calc Complex.I * q * ((Real.pi : ℂ) / q) = Real.pi * Complex.I * (q / q) := by ring
        _ = Real.pi * Complex.I := by rw [div_self hq', mul_one]
    rw [h2]
    exact Complex.exp_pi_mul_I
  have hA := hē₁.2 (Real.exp (-depthLogCharge L vK K)) he (he0.trans (min_le_left _ _))
    (chamberFlowSide L m T K 0) (depthMass L mbar K) hdat.1 hdat.2.1 hdat.2.2.1 hdat.2.2.2.1
    hdat.2.2.2.2.1
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (fun _ ↦ hχq _ he.ne')
    (depthLogCharge L vK K ^ p0) hrad
  have hC := hē₂.2 (Real.exp (-depthLogCharge L vK K)) he (he0.trans (min_le_right _ _))
    (chamberFlowSide L m T K 0) (depthMass L mbar K) hdat.1 hdat.2.1 hdat.2.2.1 hdat.2.2.2.1
    hdat.2.2.2.2.1
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (fun _ ↦ hχq _ he.ne')
    (depthLogCharge L vK K ^ p0) hrad
  have hx : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hex : Real.exp (-depthLogCharge L vK K) ≤
      (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
    le_mul_of_one_le_left he.le (Real.one_le_rpow hL1' (by norm_num))
  have hwt : ∀ {N sc : ℕ} (ξ : ActivityLeg N sc (Fin 2 ⊕ Fin 2)),
      ((activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 : ℝ)) (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 + ε)) ξ).toNNReal : ℝ) =
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 : ℝ)) (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 + ε)) ξ := fun ξ ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos hx _).le
      (Real.rpow_pos_of_pos hx _).le _)
  refine ⟨fun μ hμ ↦ ?_, fun μ hμ F hF ↦ ?_, fun μ μ' hμ hμ' F hF F' hF' ↦ ?_⟩
  · exact (hA.2 μ hμ).imp fun _ hF₀ ↦ hF₀.1
  · refine (hA.2 μ hμ).elim fun F₀ hF₀ ↦ ?_
    have hFF : F.1.1 = F₀.1.1 := hF.trans hF₀.1.symm
    have hn : ‖F‖ = ‖F.1‖ := rfl
    rw [hn, norm_holomorphicActivitySpace]
    simp only [hwt]
    rw [hFF]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hF₀.2).trans
      (levelZeroSizeLine_le hx hA.1 he.le hex hε.le hε1)
  · have hn : ‖F - F'‖ = ‖F.1 - F'.1‖ := rfl
    rw [hn, norm_holomorphicActivitySpace]
    simp only [hwt]
    rw [Submodule.coe_sub, hF, hF']
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hC μ μ' hμ hμ')).trans
      (levelZeroLipschitzLine_le hx he.le hex hε1
        (div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos he _).le))

end EveryRate

end AbelianGauge
