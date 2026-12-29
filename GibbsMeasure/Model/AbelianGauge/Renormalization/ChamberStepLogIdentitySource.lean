/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepLogIdentityChamber
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionHolomorphy
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity

/-!
# Route item B3 at the source data of the step

The instance of `exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm`
(route item B3 in the frame of the chamber chain) at the data of thm:rgnl-current-step (QED3.tex
31a47c5 l.12695–12716 with the proof l.12807–12817): the weights `![6, 6√2, 6√2, 6]`, the source
phase frame `τ_{k+1} = τ_k + τ(z', z) ∘ β₁` (`nestedPhaseMap`, `coarseTransportMap`), the site
weight `η_k³/48`, the polymer sets `𝒫_k = connectedPolymers (L K')`, the field weight `w_W = 1`, the
leg weights of the chain, and the pairs `ζ = (𝒜, 𝒞) = connectionScale (H_{k+1}^ph A', 𝒞')` of
`A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}` (eq:rg-connection-scaling). Every hypothesis of the frame theorem
is discharged at these data, so this is also the compiled joint instance of its hypothesis set at
the data the print uses.

* `exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm_source`

## References

* QED3.tex 31a47c5: l.12695–12716, l.12807–12817, l.9520–9545 (eq:rg-scaled-domain-inclusion),
  l.7618–7657 (the coarse transports).
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

section Source

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **Route item B3 at the source data of the step** (QED3.tex 31a47c5 l.12807–12817: "`Ξ_k^x =
exp{Σ_X ev E_k^#(m, 𝓔)(X; A, 𝒞)}`. The second equality is eq:rgnl-log-identity evaluated by `ev`",
with `Ξ_k^x = ∫ dμ_I(W) dμ̂_k(ζ) e^{V_k^x}`, l.10733–10741). Weaker than the print, first: `k ≥ 1`
only (level zero is owed separately). The instance of
`exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm` at the data of
thm:rgnl-current-step (l.12695–12701): FBM1's weights `![6, 6√2, 6√2, 6]`
(`sum_smul_bondDirection_standard`), `0 < ρ ≤ 1`, the Hölder exponent `α` of the activity space
also as the exponent of the connection domains (as in the typing of the step), the source phase
frame `τ_f = τ_k`, `τ_c = τ(z', z)` with `Λ_c = 3 L^k ⌊L/2⌋`
(`coarseTransportMap_chamber_frame_conditions`, l.7618–7657), the site weight `η_k³/48`, the
polymer sets `𝒳 = 𝒴 = Λ = 𝒫_k = connectedPolymers (L K')` (wall-connected, hence nonempty), the
field weight `w_W = 1`, the leg weights `legWeight (C_T q^{-1/4}/4) (q^{-1/4}/4) (q^{-1/4+ε}/4)`
with `C_T = reconstructionRowConstant L (1 - L⁻¹)`, the charge `e_k = q > 0`, and the pair
`ζ = connectionScale L (L^k) (M K') (H_{k+1}^ph A', 𝒞')` of `A' ∈ Dom_{k+1}` and
`𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q` (eq:rg-connection-scaling), which lies in
`(R̃_k^- - A_χ) × 𝔛_k` by `connectionScale_add_seam_mem_splitGaugeDomain_prod` below the further
ceiling `q^ε ≤ 1 - L^{-7/8+ε/2}` (READING of eq:rg-scaled-domain-inclusion, l.9540–9545: the
print uses `L^{-3/4} ≤ 1/2 ≤ 1 - e_k^ε`, which implies it). For every decay rate `κ_d` of the window
fixed before `M` and the ceiling, every `α_χ`, every `𝓔 ∈ K_k^{x,ℂ}(κ_d)` in `Ball_k^x(4)` and
`|m_k| ≤ 4 q^{3/4-8ε}`: the normalised box average of the unit-Gaussian `W`-integral of
`exp (ev Σ_{Y ∈ 𝒫_k} F(Y))` is `exp Σ_{X ∈ 𝒫_k} ev E_k^#(X; 𝒜, 𝒞)` (`ev` with its insertions in
the external factor; label L5's `ev` is the instance `φ₀ = φ = ψ^c`, `P = 1`,
`Q = evalMatrix H_k δ_k`), with `F(Y)` the chain's finite activity at the mass
`m_k + m(𝓔)`, the remainder at `(ζ'.1 - A_χ, ζ'.2)` and the pair `ζ' = (𝒜 + A_χ, 𝒞)`, written with
`chamberSeamField` as in route step B2, and `E_k^#` the chamber activity logarithm of the typing of
the step. No owed premise. GENERALISATION, not claims of the print: every pair of insertions and
readings, every basis and weights of the external generators, every `ρ ∈ (0, 1]`. -/
theorem exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm_source
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      ∀ {k K' : ℕ} [NeZero K'] (m₀ : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (p₀ : ℝ) [Fact (0 < p₀)]
          [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
            (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
            (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
            (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
            (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      13 ≤ K' →
      1 ≤ k →
      0 ≤ m₀ →
      m₀ ≤ 1 / (L ^ k : ℕ) →
      p₀ ≤ q ^ (-ε / 4) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L *
        (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
        (connectionThreshold q ε 3) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
        activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * q ^ (3 / 4 - 8 * ε) →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ = connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C') →
        ∀ {E' J' : Type*} [AddCommGroup E'] [Module ℂ E'] [Fintype J'] [LinearOrder J']
          (bo : Module.Basis J' ℂ E') (wo : J' → ℝ) [Fact (∀ j, 0 < wo j)]
          [Fact (∀ j, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) wo
            (ofLex j : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ J'))]
          (φ₀ φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E')
          (P Pb : Matrix ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)
          (Q Qb : Matrix ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
            (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)) ℂ)
          (x : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
            WeightedEven (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
              Fin 2)).prod bo).reindex toLex) (fun j ↦ Sum.elim (fun _ ↦ (1 : ℝ)) wo (ofLex j))),
        (∀ z ∈ Set.univ.pi
            (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
              Set.Icc (-p₀) p₀),
          val _ _ (x z) = secondEvaluation
            (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) E' ∘ₗ
              φ₀)
            (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) E' ∘ₗ
              φ) (fromCols P 0) (fromCols Pb 0) (fromCols 0 Q) (fromCols 0 Qb)
            (∑ Y ∈ connectedPolymers (L * K'), chamberFiniteActivity chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast _)
              (torusBlockIndex (L ^ k) (L * (M * K'))) m₀ chamberGammaFive
              (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
              (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))))
              q (1 / (L ^ k : ℕ))
              (blockPenaltyCoeff L k) α (L ^ k)
              (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
              (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m₀) ((1 / (L ^ k : ℕ) : ℝ) ^ α)
              (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (mₖ + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
              (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
                cubeIndex (L ^ k * M) (L * K') x.1)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K'))) 0)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L)
                (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (polymerLiftSign (L ^ k * M) (L * K')) 0
                (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
                  ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                    FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                      (Fin 3 → ZMod (L * (M * K'))))))
                  (extendFamily _ 𝓔 X ζ)) X
                (ζ.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2))
              (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
                cubeIndex (L ^ k * M) (L * K') x.1)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K'))) 0)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (mₖ + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔) 0)
              (connectedPolymers (L * K'))
              (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
              (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2) Y)) →
        ∀ Φ : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
          WeightedEven bo wo,
        (∀ z ∈ Set.univ.pi
            (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
              Set.Icc (-p₀) p₀),
          val bo wo (Φ z) = berezinPartial
            (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (ExteriorAlgebra.map
              (LinearMap.inl ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) E')
              (IsNilpotent.exp (gaussianForm (1 : Matrix ((Fin 3 → ZMod (L * (M * K'))) ×
                (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))) *
              val _ _ (NormedSpace.exp (x z)))) →
        ∀ Ψ : Finset (Fin 3 → ZMod (L * K')) → WeightedEven bo wo,
        (∀ X ∈ connectedPolymers (L * K'), val bo wo (Ψ X) = ExteriorAlgebra.map (φ ∘ₗ pairMap Q Qb)
          (chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K')) mₖ 𝓔 X ζ)) →
        ((Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal⁻¹ •
          ∫ z in Set.univ.pi
              (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
                Set.Icc (-p₀) p₀),
            Φ z ∂(Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1) =
          NormedSpace.exp (∑ X ∈ connectedPolymers (L * K'), Ψ X) := by
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hw0 : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp
  have hw3 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last (2 + 1))| ≤ 6 := by
    rw [show (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last (2 + 1)) = 6 from rfl,
      abs_of_pos (by norm_num)]
  have hB3 := exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm
    ![6, 6 * √2, 6 * √2, 6] ρ sum_smul_bondDirection_standard hρ hw0 hw3
    (abs_le.2 ⟨by linarith, hρ1⟩) L hL hL8 hα0 hα1 hα0 hα1 bE
  refine fun κd hκ hLκ ↦ (hB3 κd hκ hLκ).mono fun M hM ↦ ?_
  intro _ ε hε hε'
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1' (by linarith))
  refine (hM ε hε hε').elim fun ē hē ↦ ?_
  refine (exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le 1 hc0 hε)).elim
    fun ē₂ hē₂ ↦ ?_
  refine ⟨min ē ē₂, lt_min hē.1 hē₂.1, fun q hq hqē ↦ ?_⟩
  have hc : q ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    (one_mul (q ^ ε)).symm.le.trans (hē₂.2 q hq (hqē.trans (min_le_right _ _)))
  intro k K' _ m₀ _ _ _ _ p₀ _ _ _ hK' hk hm0 hm1 hp₀ αχ mₖ 𝓔 h𝓔 hn hm A' hA' C' hC' ζ hζ E' J'
    _ _ _ _ bo wo _ _ φ₀ φ P Pb Q Qb x hx Φ hΦ Ψ hΨ
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) hq
  have hle : ∀ i : ℕ, connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i / 4 ≤
      connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i := fun i ↦ by
    have := connectionThreshold_pos (ε := ε) hLq i
    linarith
  have hdom := connectionScale_add_seam_mem_splitGaugeDomain_prod (M := M) hL3 hK' hq
    (by linarith) hα0 hc αχ
    (ζ := (chamberPhotonField L (k + 1) (M * K')
      (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C'))
    ⟨splitGaugeDomain_mono (hle 1) (hle 2) (hle 3) (hle 1) (hle 2) (hle 3) hA', hC'⟩
  subst hζ
  have hLk : ((L ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  have hθ₀ : q ^ (-3 / 4 + ε) / (L ^ k : ℕ) * (L ^ k : ℕ) = q ^ (-3 / 4 + ε) :=
    div_mul_cancel₀ _ hLk
  have hθ₁ : (q ^ (-3 / 4 + ε) + q ^ (-1 + 2 * ε) + q ^ (-3 / 4 + 4 * ε) / 4) / (L ^ k : ℕ) *
      (L ^ k : ℕ) = q ^ (-3 / 4 + ε) + q ^ (-1 + 2 * ε) + q ^ (-3 / 4 + 4 * ε) / 4 :=
    div_mul_cancel₀ _ hLk
  have hν'M : (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) * (48 * ((L ^ k * M : ℕ) : ℝ) ^ 3) =
      (M : ℝ) ^ 3 := by
    rw [Nat.cast_mul]
    field_simp
  have hfc := coarseTransportMap_chamber_frame_conditions hL k M K'
  exact hē.2 q hq (hqē.trans (min_le_left _ _)) (k := k) (K' := K') m₀ q
    (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
    (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4)) le_rfl hK' hk
    (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
    (((2 + 1) * (L ^ k * (L / 2)) : ℕ) : ℝ) hfc.1 hfc.2.1 hfc.2.2.1 hfc.2.2.2
    (𝒴 := connectedPolymers (L * K')) (fun Y hY ↦ mem_connectedPolymers.1 hY) hm0 hm1
    (abs_of_pos hq) hθ₀ hθ₁
    (fun X hX ↦ ⟨Finset.coe_nonempty.1 (Set.nonempty_coe_sort.1
      (mem_connectedPolymers.1 hX).nonempty), mem_connectedPolymers.1 hX⟩)
    (by norm_num) rfl (by positivity) hν'M rfl (Λp := connectedPolymers (L * K'))
    (fun Y ↦ mem_connectedPolymers) (𝒳' := connectedPolymers (L * K'))
    (fun X hX ↦ mem_connectedPolymers.1 hX) hp₀ αχ mₖ 𝓔 h𝓔 hn hm _
    (Set.mem_prod.1 hdom).1 (Set.mem_prod.1 hdom).2 bo wo φ₀ φ P Pb Q Qb x hx Φ hΦ Ψ hΨ

end Source

end AbelianGauge
