/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationLogarithmReality

/-!
# The charge clause of the scaled correction at the antiperiodic character

[NL1, prop:rgnl-scaled-correction] (QED3.tex 31a47c5 l.12525–12544) at the source's antiperiodic
fermions (l.948–949, `e^{iqα_χ} = -1`) and frame `τ_k`, `τ(z', z)`: the charge requirement of
`K_{k+1}^{x,ℂ}` (eq:rg-activity-symmetries, l.8647–8654) for `E_k^*(m, 𝓔)`, with the lift values
`hV` of `isChargeConjugate_chamberScaledCorrection_seam_of_val_eq` discharged at the chain
constants. The chain's `E_k^#` reads its activity `𝓔^r(𝒜 - A_χ, 𝒞)` at `(𝒜 + A_χ, 𝒞)`; the
first clause of the chain (the box-coordinate continuity of `F(z, Y)`,
`val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation`) applies there because the seam
keeps the domains: `𝒜 + A_χ ∈ R̃_k^-` for `𝒜 ∈ R̃_k^-` and the translated remainder is analytic
on `R̃_k × 𝔛_k` (`Extraction.add_seam_mem_splitGaugeDomain`,
`Extraction.sub_seam_mem_splitGaugeDomain`, `chamber_seam_noWrap`,
`Extraction.IsAnalyticOn.comp_sub_fst`).

* `eventually_isChargeConjugate_chamberScaledCorrection_seam`: at the chain constants of
  `…_le_chamber_transport` and the source's polymer families, `E_k^*(m_k, 𝓔)` at `α_χ` is charge
  symmetric on the level-`(k+1)` connection domain for every `m_k` and every `𝓔 ∈ K_k^{x,ℂ}`.
* `eventually_isChargeConjugate_chamberSingleScaledCorrection_seam`: the same for the
  one-connection correction of `E ∈ K_k^ℂ` on `R̃_{k+1}` (the charge requirement of `K_{k+1}`).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), §§ RGNL symmetries and scaled
  correction.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

section SeamChargeChain

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **The charge clause of `E_k^*` at the antiperiodic character, at the chain constants** (the
charge part of [NL1, prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12528 and l.12583–12584,
the charge requirement eq:rg-activity-symmetries of `K_{k+1}^{x,ℂ}`, l.8647–8654, at the source's
antiperiodic fermions l.948–949 and frame `τ_k`, `τ(z', z)`): for every sufficiently large power
`M` of the odd `L`, every `ε ∈ (0, 1/200]` and every small charge `e`, at the chain data of
`…_le_chamber_transport` (`k ≥ 1`, `K' ≥ 13` odd, the source's polymer families: all connected
polymers in `𝒳`, `𝒴`, `Λ` and `𝒳'`), every character with `e^{iqα_χ{ν}} = -1`, every `m_k` and
every `𝓔 ∈ K_k^{x,ℂ}` (any decay rate `κ`), `E_k^*(m_k, 𝓔)` at `α_χ` is charge symmetric for
`Cg = chamberChargeConj (i γ₂)` on the level-`(k+1)` connection domain
(`isChargeConjugate_chamberScaledCorrection_seam_of_val_eq` with its lift values `hV` the chain's
first clause at the seam-shifted pair `(𝒜 + A_χ, 𝒞)` and activity `𝓔^r(· - A_χ, ·)`). -/
theorem eventually_isChargeConjugate_chamberScaledCorrection_seam
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K']
          (m : ℝ)
          (q : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      Odd K' →
      1 ≤ k →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ {αχ : Set.powersetCard (Fin 3) 1 → ℝ},
      (∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ (mₖ : ℂ) {κ : ℝ} (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3)
        (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ ((L : ℝ) * M) →
      IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
        (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))) 𝒴
          Λp 𝒳' mₖ 𝓔) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  obtain ⟨_ϑ, _hϑ, _C, _hC, _CV, _hCV, _CC, _hCC, _CP, _γP, _hCP, _hγP, _hγP1, _κd, _hκ, _hLκ,
    hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber_transport
      w ρ hw hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, 2 * L ≤ M ∧ Odd M :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦
      ⟨(Nat.mul_le_mul_right L (by omega : 2 ≤ L)).trans
        ((sq L).symm.le.trans (Nat.pow_le_pow_right (by omega) hj)), hL.pow⟩)
  refine (hev.and hpow).mono fun M hM ↦ ?_
  intro _ ε hε hε'
  refine (hM.1 ε hε hε').elim fun ē hēē ↦ ?_
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1' (by linarith))
  refine (exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le 1 hc0 hε)).elim
    fun ē₂ hē₂₂ ↦ ?_
  refine ⟨min ē ē₂, lt_min hēē.1 hē₂₂.1, fun e he heē₀ ↦ ?_⟩
  have hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    (one_mul (e ^ ε)).symm.le.trans (hē₂₂.2 e he (heē₀.trans (min_le_right _ _)))
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hK'o hk 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀ αχ hχ mₖ κ 𝓔 h𝓔
  have hX : ∀ X : Finset (Fin 3 → ZMod (L * K')), ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected → X.Nonempty := fun X h ↦
    Finset.coe_nonempty.1 (Set.nonempty_coe_sort.1 h.nonempty)
  have key := hēē.2 e he (heē₀.trans (min_le_left _ _)) (k := k) (K' := K') m q ν' 𝒳 p₀ wW wl
    hwW hK' hk (𝒴 := 𝒴) (fun Y hY ↦ (h𝒴 Y).1 hY) hm0 hm1 hq hθ₀ hθ₁
    (fun X hX' ↦ ⟨hX X ((h𝒳 X).1 hX'), (h𝒳 X).1 hX'⟩) hwW7 hwl hν' hν'M hCT hΛp (𝒳' := 𝒳')
    (fun X hX' ↦ (h𝒳' X).1 hX') hp₀
  have hsc := chamberScale_conditions (L := L) (M := M) hL3 NeZero.one_le hK'
  have hnw := chamber_seam_noWrap hL3 (NeZero.one_le (n := M)) hK'
  have hdomE := (mem_chamberActivitySpace_iff.1 h𝓔).2.2.1
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain (L ^ k) (L * (M * K')) (connectionThreshold_pos he 1)
      (connectionThreshold_pos he 2) (connectionThreshold_pos he 3) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _)
  have hch : IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) Set.univ
      (extendFamily _ 𝓔) :=
    hdomE.univ_of_eq_add (c := 0) (fun _ _ ↦ (add_zero _).symm) hdomE h0
      (fun _ hζ ↦ neg_mem_connectionDomain hζ) fun _ _ hζ ↦ extendFamily_apply_of_notMem _ hζ
  have hl : ∀ X ζ, extendFamily _ 𝓔 X ζ ∈ supportAlg ℂ
      {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ} := by
    intro X ζ
    by_cases h : ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))
    · rw [extendFamily_apply_of_mem _ h]
      exact mem_supportAlg_of_mem_adjoin_gen ((mem_chamberActivitySpace_iff.1 h𝓔).1.2.1 X ⟨ζ, h⟩)
    · rw [extendFamily_apply_of_notMem _ h]
      exact zero_mem _
  -- the remainder, analytic on the level-`k` domain, and its translate by `A_χ`
  have hAn := isAnalyticOn_remainderFamily
    (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ψ := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
    (ψb := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1) (𝒮 := smallPolymers (L * K') L) (ν := ν')
    (σ := polymerLiftSign (L ^ k * M) (L * K')) (ζ₀ := 0)
    (isAnalyticOn_map_extendFamily_of_mem_chamberActivitySpace hθ0
      (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K')))))) h𝓔)
  have hmap : Set.MapsTo (fun ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) →
      ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ↦
      (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) := fun ζ hζ ↦
    ⟨Extraction.sub_seam_mem_splitGaugeDomain hζ.1 hnw αχ, hζ.2⟩
  have hAn' := fun X S ↦ ((hAn.comp_sub_fst fun l ↦ ((CubicalCochain.seam
      (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) X
      S).mono fun ζ hζ ↦ hmap hζ
  have hRe := remainderFamily_mem_even
    (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
    (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
    (polymerLiftSign (L ^ k * M) (L * K')) 0 (E := fun X ζ ↦ ExteriorAlgebra.map
      (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X ζ)) fun X ζ ↦
      map_mem_even _ (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔 X ζ)
  exact isChargeConjugate_chamberScaledCorrection_seam_of_val_eq w ρ L α bE M k K' m q hχ hL
    hM.2.2 hK'o ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' mₖ 𝓔 hM.2.1 hch hl
    (fun X ζ ↦ extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔 X ζ) h𝒳 h𝒴 hΛp
    (domF := splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
      ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
      ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
      differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (fun ζ hζ ↦ connectionScale_mem_splitGaugeDomain (ι := Fin 3) (n := L ^ k) (N' := M * K')
      (M := M) hL1 he (by linarith) hθ0 (NeZero.pos M) (by positivity) hsc.1 hsc.2 hc hζ)
    fun ζ hζ Y z ↦ key.1 _ _ _ (fun X S ↦ hAn' X S)
      (fun X ζ' ↦ hRe X (ζ'.1 - fun l ↦ ((CubicalCochain.seam
        (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ'.2))
      (fun X ↦ localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) _ X)
      (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)
      (Extraction.add_seam_mem_splitGaugeDomain
        (Set.mem_prod.1 (mem_splitGaugeDomain_prod_of_or_neg hζ)).1 hnw αχ)
      (Set.mem_prod.1 (mem_splitGaugeDomain_prod_of_or_neg hζ)).2 Y z

/-- **The charge clause of the one-connection correction at the antiperiodic character, at the
chain constants** (the charge part of [NL1, prop:rgnl-scaled-correction] read on `K_k`, QED3.tex
31a47c5 l.12542–12543 and l.12619–12625, the charge requirement of `K_{k+1}`, l.8673–8674 with
l.8647–8654, at the source's antiperiodic fermions l.948–949 and frame): at the data of
`eventually_isChargeConjugate_chamberScaledCorrection_seam`, for every `E ∈ K_k^ℂ`
(`chamberSingleActivitySpace`, any decay rate `κ`) and every `m_k`, the one-connection correction
at `α_χ` is charge symmetric on the level-`(k+1)` gauge domain `R̃_{k+1}`
(`isChargeConjugate_chamberSingleScaledCorrection_seam_of_val_eq`; its lift values `hV` are the
chain's first clause at the seam-shifted pair, for the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)`,
analytic on `R̃_k × 𝔛_k` by
`restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace`). -/
theorem eventually_isChargeConjugate_chamberSingleScaledCorrection_seam
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K']
          (m : ℝ)
          (q : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      Odd K' →
      1 ≤ k →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ {αχ : Set.powersetCard (Fin 3) 1 → ℝ},
      (∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ (mₖ : ℂ) {κ : ℝ} (E : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3)
        (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ ((L : ℝ) * M) →
      IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
        (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))) 𝒴
          Λp 𝒳' mₖ E) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  obtain ⟨_ϑ, _hϑ, _C, _hC, _CV, _hCV, _CC, _hCC, _CP, _γP, _hCP, _hγP, _hγP1, _κd, _hκ, _hLκ,
    hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber_transport
      w ρ hw hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, 2 * L ≤ M ∧ Odd M :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦
      ⟨(Nat.mul_le_mul_right L (by omega : 2 ≤ L)).trans
        ((sq L).symm.le.trans (Nat.pow_le_pow_right (by omega) hj)), hL.pow⟩)
  refine (hev.and hpow).mono fun M hM ↦ ?_
  intro _ ε hε hε'
  refine (hM.1 ε hε hε').elim fun ē hēē ↦ ?_
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1' (by linarith))
  refine (exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le 1 hc0 hε)).elim
    fun ē₂ hē₂₂ ↦ ?_
  refine ⟨min ē ē₂, lt_min hēē.1 hē₂₂.1, fun e he heē₀ ↦ ?_⟩
  have hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    (one_mul (e ^ ε)).symm.le.trans (hē₂₂.2 e he (heē₀.trans (min_le_right _ _)))
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hK'o hk 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀ αχ hχ mₖ κ E hE
  have hX : ∀ X : Finset (Fin 3 → ZMod (L * K')), ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected → X.Nonempty := fun X h ↦
    Finset.coe_nonempty.1 (Set.nonempty_coe_sort.1 h.nonempty)
  have key := hēē.2 e he (heē₀.trans (min_le_left _ _)) (k := k) (K' := K') m q ν' 𝒳 p₀ wW wl
    hwW hK' hk (𝒴 := 𝒴) (fun Y hY ↦ (h𝒴 Y).1 hY) hm0 hm1 hq hθ₀ hθ₁
    (fun X hX' ↦ ⟨hX X ((h𝒳 X).1 hX'), (h𝒳 X).1 hX'⟩) hwW7 hwl hν' hν'M hCT hΛp (𝒳' := 𝒳')
    (fun X hX' ↦ (h𝒳' X).1 hX') hp₀
  have hsc := chamberScale_conditions (L := L) (M := M) hL3 NeZero.one_le hK'
  have hnw := chamber_seam_noWrap hL3 (NeZero.one_le (n := M)) hK'
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  obtain ⟨-, -, hev⟩ := isChargeConjugate_extendFamily_fst_of_mem_chamberSingleActivitySpace hE
  have hpre := restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace he hθ0
    hE
  -- the first-connection lift on all pairs, analytic on the level-`k` domain
  have hG : IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily Set.univ (restrictFamily Set.univ
        fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ E X ζ.1)) := fun X S ↦
    (hpre.1 X S).congr fun ζ hζ ↦ by
      rw [extendFamily_apply_of_mem _ hζ, extendFamily_apply_of_mem _ (Set.mem_univ ζ)]
      rfl
  have hAn := isAnalyticOn_remainderFamily
    (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ψ := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
    (ψb := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1) (𝒮 := smallPolymers (L * K') L) (ν := ν')
    (σ := polymerLiftSign (L ^ k * M) (L * K')) (ζ₀ := 0)
    (hG.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K')))))))
  have hmap : Set.MapsTo (fun ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) →
      ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ↦
      (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) := fun ζ hζ ↦
    ⟨Extraction.sub_seam_mem_splitGaugeDomain hζ.1 hnw αχ, hζ.2⟩
  have hAn' := fun X S ↦ ((hAn.comp_sub_fst fun l ↦ ((CubicalCochain.seam
      (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) X
      S).mono fun ζ hζ ↦ hmap hζ
  have hRe := remainderFamily_mem_even
    (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
    (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
    (polymerLiftSign (L ^ k * M) (L * K')) 0 (E := fun X ζ ↦ ExteriorAlgebra.map
      (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K')))))) (extendFamily Set.univ (restrictFamily Set.univ
              fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                extendFamily _ E X ζ.1) X ζ)) fun X ζ ↦ map_mem_even _ (by
      rw [extendFamily_apply_of_mem _ (Set.mem_univ ζ)]
      exact hev X ζ)
  exact isChargeConjugate_chamberSingleScaledCorrection_seam_of_val_eq w ρ L α bE M k K' m q hχ hL
    hM.2.2 hK'o ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' mₖ hE hM.2.1 h𝒳 h𝒴 hΛp
    (domF := splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
      ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
      ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
      differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (fun A hA ↦ connectionScale_mem_splitGaugeDomain (ι := Fin 3) (n := L ^ k) (N' := M * K')
      (M := M) hL1 he (by linarith) hθ0 (NeZero.pos M) (by positivity) hsc.1 hsc.2 hc
      (ζ := (A, 0)) ⟨hA, zero_mem_differenceDomain_chamber he'⟩)
    fun ζ hζ Y z ↦ key.1 _ _ _ (fun X S ↦ hAn' X S)
      (fun X ζ' ↦ hRe X (ζ'.1 - fun l ↦ ((CubicalCochain.seam
        (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ'.2))
      (fun X ↦ localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) _ X)
      (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)
      (Extraction.add_seam_mem_splitGaugeDomain
        (Set.mem_prod.1 (mem_splitGaugeDomain_prod_of_or_neg hζ)).1 hnw αχ)
      (Set.mem_prod.1 (mem_splitGaugeDomain_prod_of_or_neg hζ)).2 Y z

end SeamChargeChain

end AbelianGauge
