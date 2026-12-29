/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLegFirstRowsPhoton
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TreeLogRealCovariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionTreeNorm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverseBridge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScale

/-!
# The tree logarithm at the photon base of the stop

QED3.tex 31a47c5, prop:interacting-tree-log (l.18792–18809) and eq:interacting-tree-mixed at the
stop's field `x = (θ, A)`: the interaction `V_+(t) = -⟨Ψ̄, K(t) Ψ⟩ + ∑_X E^a(X)[H_*^# Ψ] - V_0` of
eq:interacting-tree-interaction (l.18499–18508) along the marks `𝒞(t) = ∑_c t_c ĉ_c` at the base
`𝒜 = H_*^ph(A + c_θ(θ)) + A_χ` of eq:terminal-common-gauge (l.14871–14875), and the tree logarithm
`W(t) = V_0(t) + ∑_{n ≥ 1} T_n(V_+(t), …, V_+(t))/n!` at the covariance `D_*(𝒜)⁻¹` (l.18801). These
are the premises `hW` and `hmixed` of the reference frame
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`).

* `AbelianGauge.exists_differentiableOn_repr_stopLegMap_chamberPhotonField`: the leg substitution
  `H_*^#` is holomorphic on `𝔻(t_x^+)` at every field of the stop.
* `AbelianGauge.exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le`: the first
  line of eq:interacting-differentiated-norms on `|t|_∞ ≤ t_x` at every field, a REDUCTION to the
  frame's activity, geometry and quadratic inputs at the radius `t_x`.
* `AbelianGauge.referenceTail_hDV_hdDV_of_differentiableOn`: derivative elements of an
  exterior-algebra family holomorphic on a larger polydisc, in the text of `B_hDV`, `B_hdDV`;
  `..._witness`.
* `AbelianGauge.analyticOnNhd_and_treeMixed_chamberRealBase`: prop:interacting-tree-log at the
  coarse operator of a real base, `W` analytic and the mixed bound for every pair of derivative
  elements, a REDUCTION.
* `AbelianGauge.exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField`: `hW` and `hmixed` of
  the reference frame at the photon base of the stop, a REDUCTION on the coarse kernel's
  holomorphy at the base and the frame's line-1 inputs at the radius `t_x`; `..._witness`: an
  earlier witness with one mark and no polymers, its vacuities stated there (RV271).
* `AbelianGauge.exists_differentiableOn_barredRows_coarseOperatorC_sub_chamberPhotonField`: the
  barred coarse kernel at the photon base is holomorphic on `𝔻(t_x)` at every field (the premise
  (K) of the previous statement, discharged).
* `AbelianGauge.exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack`: `hW` and
  `hmixed` without (K), at one joined pack of constants;
  `exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness`: its JOINT witness (ruling 452) -
  two marks, `K_pol = 1`, `ε_V = 1/56`, the tree smallness, with `B_hQ` at the radius `t_x` its one
  hypothesis; inside the regime for those items, OUTSIDE it for `C_K`, the mark separation, `μ₋` and
  `b₋` (RV275, ruling 472).
* Regime implications (ruling 454): `pathCondition_of_nonempty` (witness
  `pathCondition_witness`),
  `treeSmall_eventually`, `inv_pow_three_le_stopMass` (`..._witness`), `stopCharge_le_mul_sqrt`
  (`..._witness`); `not_supplierFloor_le_one` and `le_kernelConst_one_of_supplierFloor` (RV275's
  reading of the photon-base `B_hQ` supplier at `C_K = 1`; `..._witness`).

## References

* QED3.tex 31a47c5: l.14871–14875, l.17409–17413, l.17494–17508, l.17686–17699, l.17780–17805,
  l.17919–17935, l.18499–18549, l.18792–18809, l.18913–18946.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Matrix ExteriorAlgebra ChamberDirac AffineSignedPerm LatticeGauge
  LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

universe u v

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: as
`exists_terminalInput_expWeight_sum_mark_chamberPhotonField` (`𝒮`, `M₀`, `c_δ` existential; the
kernel clause of the photon constants a hypothesis; the fourth stop condition with `≤`; the
reading `e_*^{1-ε} ≤ 2 c_δ`; the carrier's window `sc' ≥ M₀ L^k`; the stop clause a hypothesis).
**The stop's leg substitution is holomorphic in the marks at every field of the stop** (QED3.tex
31a47c5 eq:interacting-tree-interaction l.18499–18508: `H_*^#` is analytic where the fine block
operator is invertible, l.17697–17699, which holds on `𝔻(t_x^+)` by eq:interacting-terminal-input
and the enlarged inverse, l.17409–17413, l.17686–17699, l.17919–17935): in the setting of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`, for every `x ∈ Ω`, every vector
`m` of the fine generators and every coarse generator `j`, the coefficient `(Hf x t m)_j` is
complex differentiable on the open polydisc `𝔻(t_x^+)`, `t_x^+ = e_*^{3ε}/(√h C_β)`: the premise
`hHf` of `analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle` on `𝔻(t_x)` for every
`t_x ≤ t_x^+`. Its hypotheses are those of
`exists_terminalInput_expWeight_sum_mark_chamberPhotonField` (witness
`exists_terminalInput_chamberPhotonField_witness`). Proof: the first conjunct of that statement and
`differentiableOn_repr_stopLegMap_of_det_ne_zero` on the basis vectors, then linearity. -/
theorem exists_differentiableOn_repr_stopLegMap_chamberPhotonField {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (CF γF : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T] (hT : T = L ^ k * N'),
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc' K' : ℕ) [NeZero K'], sc' * K' = L ^ k * N' → L ^ k ∣ sc' → Odd (sc' / L ^ k) →
      3 * sc' + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc' → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc' →
      ∀ (q α P : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
        [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
        [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (e es h Cβ ε : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N' : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ →
      ∀ (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) N' P) →
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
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
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))))) →
      ∀ x ∈ Ω, ∀ (m : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)
        (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2),
        DifferentiableOn ℂ (fun t ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr (Hf x t m) j)
          (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ))) := by
  obtain ⟨_aF, -, -, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_terminalInput_expWeight_sum_mark_chamberPhotonField.{u} hρ hρ1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun {CP γP} hCP hγP hP CF γF L _ hLo hL1 k hk N' _ T _ hT μ μm
    hμm0 hμm hμ1 sc' K' _ hNK hdvd hodd hN3 h4 hM q α P αχ sc _ _ σ _ ĉ e es h Cβ ε hes0 hes1
    hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ cθ Ω hΩ Hf hHf x hx m j ↦ ?_⟩
  have hb : ∀ i, DifferentiableOn ℂ (fun t ↦
      (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
        (Hf x t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ))) := by
    intro i
    refine differentiableOn_repr_stopLegMap_of_det_ne_zero ρ μ q α L k hT αχ sc ĉ
      (chamberPhotonField L k N' hT
        (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir))
      (fun t ht ↦ ?_) (Hf x) (hHf x) i j
    subst hT
    have key := (H hCP hγP hP CF γF L hLo hL1 k hk N' μ μm hμm0 hμm hμ1 sc' K' hNK hdvd hodd hN3
      h4 hM q P σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ (cθ x.1) αχ
      x.2 (hΩ x hx) t ht).1.ne_zero
    have e' : ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
        B + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ =
          ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + (B + chamberSeamField (L ^ k * N') αχ) :=
      fun B ↦ by abel
    rw [e']
    exact key
  have hlin : ∀ t, (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
      (Hf x t m) j = ∑ i, m i *
        (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (Hf x t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j := by
    intro t
    simp only [Pi.basisFun_repr]
    conv_lhs => rw [← (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).sum_repr m]
    simp only [map_sum, map_smul, Pi.basisFun_repr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [hlin]
  exact DifferentiableOn.fun_sum fun i _ ↦ (hb i).const_mul (m i)

/-- WEAKER THAN THE PRINT, said first: as
`exists_differentiableOn_repr_stopLegMap_chamberPhotonField` (`𝒮`, `M₀`, `c_δ` existential; the
kernel clause of the photon constants a hypothesis; the fourth stop condition with `≤`; the
reading `e_*^{1-ε} ≤ 2 c_δ`; the carrier's window `sc' ≥ M₀ L^k`; the stop clause a hypothesis).
**The coarse kernel at the photon base is holomorphic on the mark polydisc at every field of the
stop** (QED3.tex 31a47c5 eq:interacting-terminal-input with the enlarged inverse,
l.17409–17413, l.17686–17699, the marks l.17919–17935; the kernel `K_C` of the barred generators,
l.18501–18504): in the setting of `exists_terminalInput_expWeight_sum_mark_chamberPhotonField`,
for every field `x = (θ, A)` of `Ω`, every radius `t_x ≤ t_x^+ = e_*^{3ε}/(√h C_β)` and all
generators `j`, `j'`, the barred row entry of `D_*(𝒜_x + 𝒞(t)) - D_*(𝒜_x)`,
`𝒜_x = H_k^ph(A + c_θ(θ)) + A_χ`, is holomorphic on the open polydisc of radius `t_x`: the
premise (K) of `exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField`, which is therefore
not an input (`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack`). Its
hypotheses are those of `exists_terminalInput_expWeight_sum_mark_chamberPhotonField` and
`t_x ≤ t_x^+` (witness `exists_terminalInput_chamberPhotonField_witness`, at `t_x = t_x^+`).
Proof (RV271 scratch A): the fine block operator is invertible along `𝒞(t)` by the first conjunct
of `exists_terminalInput_expWeight_sum_mark_chamberPhotonField`, then
`differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC` at the base `𝒜_x`. -/
theorem exists_differentiableOn_barredRows_coarseOperatorC_sub_chamberPhotonField
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (CF γF : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T] (hT : T = L ^ k * N'),
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q P : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (e es h Cβ ε tx : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N' : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → tx ≤ es ^ (3 * ε) / (√h * Cβ) →
      ∀ (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) N' P) →
      ∀ x ∈ Ω, ∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2,
        DifferentiableOn ℂ (fun t ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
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
                chamberSeamField T αχ))) (ofLex j).1 (ofLex j').1 else 0)
          (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) := by
  obtain ⟨_aF, -, -, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_terminalInput_expWeight_sum_mark_chamberPhotonField.{u} hρ hρ1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun {CP γP} hCP hγP hP CF γF L _ hLo hL1 k hk N' _ T _ hT μ μm
    hμm0 hμm hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q P αχ _ σ _ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ
    hesh hε hqe hĉ hcond hP0 hs₄ hecδ htx cθ Ω hΩ x hx j j' ↦ ?_⟩
  subst hT
  have e' : ∀ t : σ → ℂ, chamberPhotonField L k N' rfl
      (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
      ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ =
      ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
        (chamberPhotonField L k N' rfl
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
          chamberSeamField (L ^ k * N') αχ) := fun t ↦ by abel
  have key := (differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ L k (N' := N') rfl μ q ĉ
    (chamberPhotonField L k N' rfl
      (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
      chamberSeamField (L ^ k * N') αχ)
    (S := Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx)
    (fun t ht ↦ (H hCP hγP hP CF γF L hLo hL1 k hk N' μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3
      h4 hM q P σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ (cθ x.1) αχ
      x.2 (hΩ x hx) t
      (fun b _ ↦ mem_ball_zero_iff.2
        ((mem_ball_zero_iff.1 (ht b trivial)).trans_le htx))).1.ne_zero)
    (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast rfl y))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC q (chamberPhotonField L k N' rfl
        (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
        chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N' rfl
        (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
        chamberSeamField (L ^ k * N') αχ)))
    (Equiv.refl _)).1 j j'
  refine key.congr fun t _ ↦ ?_
  rw [e' t]
  rfl

/-- WEAKER THAN THE PRINT, said first: as `exists_sum_norm_repr_stopLegMap_chamberPhotonField_le`
(the constants existential after `ρ` and `α`; the kernel clause of the photon constants a
hypothesis; the fourth stop condition with `≤`; the readings `e_*^{1-ε} ≤ 2 c_δ`, `e_*^{3ε} ≤ c_δ`,
`3 s_c e_*^{3ε} ≤ L^k`; the Hölder window is the carrier's window; the positions are hypotheses)
and as `ExteriorAlgebra.treeRootNorm_neg_add_sum_map_sub_algebraMap_le` (one mark at a time).
PREMISES THAT REMAIN, named first, each in the text of a premise of the reference frame at the
radius `t_x` of the print's line (the frame states them on `|t|_∞ ≤ t_x/2`): the activity bound
`B_hE` (as the frame), the supports `B_hsupp` on `|t|_∞ ≤ t_x` (the T3 rows prove it at every
mark: `subset_activityLegs_of_repr_localInteraction_ne_zero`), the geometry `B_hd0`, `B_hd`,
`B_hDX`, `B_hdiam`, the rooted polymer sum `B_hpol` (as the frame), and the quadratic term `B_hQ`
on `|t|_∞ ≤ t_x` (at the seam base `exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le`
on `𝔻(t_x^+)`; at the base `x`, QED-GEOM's base-`x` row). DISCHARGED: the legs `B_hleg`, `B_hfix`
at the photon base on `|t|_∞ ≤ t_x` (`exists_sum_norm_repr_stopLegMap_chamberPhotonField_le`).
**The first line of eq:interacting-differentiated-norms at every field of the stop** (QED3.tex
31a47c5 prop:interacting-differentiated-norms l.18534–18536 on `|t|_∞ ≤ t_x`, eq:interacting-tree-
interaction l.18499–18508, the legs of prop:interacting-local-insertions l.17494, l.17506,
l.17619–17629): for every field `x ∈ Ω` and `|t_b| ≤ t_x`,
`ρ_G(V_+(t); w_δ) ≤ 4 h_G² C_K e_*^{2ε} + 650 K_pol e_*^{1/4-7ε}` for
`V_+(t) = -⟨Ψ̄, K(t) Ψ⟩ + ∑_X E^a(X)[H_*^#(t) Ψ] - ∑_X E^a_{00}(X)` with the substitution of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`. Its hypotheses are contained in
those of `exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField` (joint witness there). Proof:
the legs at `|t|_∞ ≤ t_x` and `ExteriorAlgebra.treeRootNorm_neg_add_sum_map_sub_algebraMap_le`. -/
theorem exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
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
      ∀ (N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T] (hT : T = L ^ k * N'),
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q P : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
        [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (e es h Cβ ε tx : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N' : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → es ^ (3 * ε) ≤ cδ →
      3 * (sc : ℝ) * es ^ (3 * ε) ≤ ((L ^ k : ℕ) : ℝ) → tx < es ^ (3 * ε) / (√h * Cβ) →
      ∀ (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) N' P) →
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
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
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))))) →
      ∀ posL : ActivityLeg T sc (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 3 → ZMod N',
      (∀ (a : ChamberSite T × (Fin 2 ⊕ Fin 2)) o,
        posL (Sum.inl a) o = torusBlockIndex (L ^ k) N' (siteCast hT a.1.1)) →
      (∀ r : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k → ∀ o,
          posL (Sum.inr r) o = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1)) →
      (∀ r : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k →
          posL (Sum.inr r) 0 = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1) ∧
            posL (Sum.inr r) 1 = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.2.1)) →
      ∀ (Pg : Type v)
        (𝒳 : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Finset Pg)
        (supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg →
          Finset (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (eX : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ),
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ o j,
        (eX x X j : ℝ) ≤ ZMod.torusSupDist (posL (ofLex i).1 o) (ofLex j).1.1) →
      ∀ gF ϑ₀ hLc : ℝ, 0 < gF → gF ≤ γ₀ → 0 ≤ ϑ₀ → ϑ₀ ≤ gF / 2 →
      6 * CL * (24 / gF) ^ 3 ≤ hLc →
      ∀ (E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg → (σ → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (Kc : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
            ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
        (dJ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
            ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
        (DX dM : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg → ℝ)
        (hG κV CK eV εV KV : ℝ),
      0 ≤ hG → 0 ≤ KV → 0 < eV →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : σ ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm
          (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun _ ↦ 5 * hLc * hG)
          (E x X u) ≤
            eV ^ (1 / 4 - 7 * εV) * Real.exp (-(κV * dM x X))) →
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ X ∈ 𝒳 x, ∀ s,
        (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (E x X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ω, ∀ j, dJ x j j = 0) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x X + eX x X j) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, 0 ≤ DX x X) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) →
      (∀ x ∈ Ω, ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(gF / 4 * eX x X j)) *
        Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ExteriorAlgebra.treeRootNorm
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) hG
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
            (ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
              ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
          4 * hG ^ 2 * CK * eV ^ (2 * εV)) →
      ∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ExteriorAlgebra.treeRootNorm
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) hG
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ x))
          (-(∑ j, ∑ j', Kc x t j j' •
            (ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
              ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
            ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x t) (E x X t) -
            algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
              (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X t))) ≤
          4 * hG ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV) := by
  obtain ⟨𝒮, h𝒮, CL, hCL, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, H⟩ :=
    exists_sum_norm_repr_stopLegMap_chamberPhotonField_le.{u, v} hρ hρ1 hα0 hα1
  refine ⟨𝒮, h𝒮, CL, hCL, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, fun {CP γP} hCP hγP hP CF γF L _ hLo
    hL1 k hk N' _ T _ hT μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q P αχ _ _ σ _ ĉ e es
    h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ hes3 h3sc htx cθ Ω hΩ Hf hHf
    posL hpos₁ hposs hposl Pg 𝒳 supp eX heX gF ϑ₀ hLc hgF hgγ hϑ₀ hϑ hL E Kc dJ DX dM hG κV CK eV
    εV KV hG0 hKV heV hE hsupp hd0 hd hDX hdiam hpol hQ x hx t ht ↦ ?_⟩
  have hl := (H hCP hγP hP CF γF L hLo hL1 k hk N' hT μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3
    h4 hM q P αχ σ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ hes3 h3sc
    htx cθ Ω hΩ Hf hHf posL hpos₁ hposs hposl).2 Pg 𝒳 supp eX heX gF ϑ₀ hLc hgF hgγ hϑ₀ hϑ hL
  have hLc0 : 0 ≤ hLc :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num) hCL)
      (pow_nonneg (div_nonneg (by norm_num) hgF.le) 3)) hL
  exact ExteriorAlgebra.treeRootNorm_neg_add_sum_map_sub_algebraMap_le
    (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (Hf x t) (𝒳 x)
    (fun X ↦ E x X t) (∑ j, ∑ j', Kc x t j j' •
      (ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
        ExteriorAlgebra.ι ℂ
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j')))
    (supp x) (dJ x) (eX x) (DX x) (dM x) hLc0 hG0 hϑ₀ hgF.le hKV heV
    (fun X hX ↦ hE x hx X hX t fun b _ ↦ mem_closedBall_zero_iff.2 (ht b))
    (hsupp x hx t ht) (hl.1 x hx t ht) (hl.2 x hx t ht) (hd0 x hx) (hd x hx) (hDX x hx)
    (hdiam x hx) (hpol x hx) (hQ x hx t ht)

/-- **The derivative premises `B_hDV`, `B_hdDV` from holomorphy on a larger polydisc**, the
exterior-algebra analogue of `referenceTail_hF_hF'_hG'_of_differentiableOn` (QED3.tex 31a47c5
l.18499–18508: `V_+` is analytic in the marks). PREMISES, named first: `t_x/2 < R`, and every
coefficient of `V(u)` on the basis `b.ExteriorAlgebra` is holomorphic on the open polydisc of
radius `R`. CONCLUSION: there are derivative elements `DV` (coefficientwise the derivative in
`t_c`) and `DDV` (that of `DV` in `t_{c'}`) with the frame's `B_hDV` and `B_hdDV` on
`|t|_∞ ≤ t_x/2`. Proof: as `referenceTail_hF_hF'_hG'_of_differentiableOn`, coefficientwise. -/
theorem referenceTail_hDV_hdDV_of_differentiableOn {C J N : Type*} [AddCommGroup N]
    [Module ℂ N] [Finite C] [DecidableEq C] [Finite J] [LinearOrder J]
    (bJ : Module.Basis J ℂ N) {V : (C → ℂ) → ExteriorAlgebra ℂ N} {tx R : ℝ}
    (htxR : tx / 2 < R)
    (hV : ∀ S, DifferentiableOn ℂ (fun u ↦ bJ.ExteriorAlgebra.repr (V u) S)
      (Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R)) :
    ∃ (DVf : C → (C → ℂ) → ExteriorAlgebra ℂ N)
      (DDVf : C → C → (C → ℂ) → ExteriorAlgebra ℂ N),
      (∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S,
        HasDerivAt (fun z ↦ bJ.ExteriorAlgebra.repr
            (V (Function.update (Function.update t c' w) c z)) S)
          (bJ.ExteriorAlgebra.repr (DVf c (Function.update t c' w)) S) (t c)) ∧
      ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S,
        HasDerivAt (fun w ↦ bJ.ExteriorAlgebra.repr (DVf c (Function.update t c' w)) S)
          (bJ.ExteriorAlgebra.repr (DDVf c c' t) S) (t c') := by
  have : Fintype C := Fintype.ofFinite C
  have hU : IsOpen (Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hmem : ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      t ∈ Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R :=
    fun t ht ↦ Set.mem_univ_pi.2 fun b ↦ mem_ball_zero_iff.2 ((ht b).trans_lt htxR)
  have hrep : ∀ (f : Finset J → ℂ) (S : Finset J),
      bJ.ExteriorAlgebra.repr (bJ.ExteriorAlgebra.equivFun.symm f) S = f S :=
    fun f S ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hfd : ∀ S, DifferentiableOn ℂ (fderiv ℂ (fun u ↦ bJ.ExteriorAlgebra.repr (V u) S))
      (Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R) := fun S ↦
    (((hV S).contDiffOn_of_finiteDimensional (n := 1 + 1) hU).fderiv_of_isOpen hU
      le_rfl).differentiableOn one_ne_zero
  refine ⟨fun c s ↦ bJ.ExteriorAlgebra.equivFun.symm fun S ↦
      fderiv ℂ (fun u ↦ bJ.ExteriorAlgebra.repr (V u) S) s (Pi.single c 1),
    fun c c' s ↦ bJ.ExteriorAlgebra.equivFun.symm fun S ↦
      fderiv ℂ (fun u ↦ fderiv ℂ (fun u ↦ bJ.ExteriorAlgebra.repr (V u) S) u (Pi.single c 1)) s
        (Pi.single c' 1), ?_, ?_⟩
  · intro c c' hcc t ht
    have hcont : Continuous fun w : ℂ ↦ Function.update t c' w :=
      continuous_const.update c' continuous_id
    have hev : ∀ᶠ w in 𝓝 (t c'), Function.update t c' w ∈
        Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R :=
      (hcont.tendsto' (t c') t (Function.update_eq_self c' t)).eventually_mem
        (hU.mem_nhds (hmem t ht))
    refine hev.mono fun w hw S ↦ ?_
    simp only [hrep]
    have h := ((hV S).differentiableAt (hU.mem_nhds hw)).hasDerivAt_update_apply c
    rw [Function.update_of_ne hcc] at h
    exact h
  · intro c c' _ t ht S
    simp only [hrep]
    exact (((hfd S).differentiableAt (hU.mem_nhds (hmem t ht))).clm_apply
      (differentiableAt_const _)).hasDerivAt_update_apply c'

/-- **Witness at a non-constant family** for `referenceTail_hDV_hdDV_of_differentiableOn`: with
two marks, `V(u) = u_0 · 1` in the exterior algebra of `ℂ¹` (non-constant), `t_x = 1` and `R = 1`,
the hypotheses hold. -/
theorem referenceTail_hDV_hdDV_of_differentiableOn_witness :
    let V : (Fin 2 → ℂ) → ExteriorAlgebra ℂ (Fin 1 → ℂ) := fun u ↦ algebraMap ℂ _ (u 0)
    V (Pi.single 0 1) ≠ V 0 ∧ (1 : ℝ) / 2 < 1 ∧
    ∀ S, DifferentiableOn ℂ (fun u ↦ (Pi.basisFun ℂ (Fin 1)).ExteriorAlgebra.repr (V u) S)
      (Set.univ.pi fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1) := by
  intro V
  refine ⟨fun h ↦ ?_, by norm_num, fun S ↦ ?_⟩
  · have h1 := congrArg ExteriorAlgebra.algebraMapInv h
    simp [V] at h1
  · have e : (fun u : Fin 2 → ℂ ↦ (Pi.basisFun ℂ (Fin 1)).ExteriorAlgebra.repr (V u) S) =
        fun u ↦ u 0 * (Pi.basisFun ℂ (Fin 1)).ExteriorAlgebra.repr 1 S := by
      funext u
      simp only [V, Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [e]
    exact ((differentiable_apply (𝕜 := ℂ) (0 : Fin 2)).mul_const _).differentiableOn

/-- WEAKER THAN THE PRINT, said first: as
`analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle` (one field; the tree norms of
`treeSumNorm`, `treeRootNorm` at `h_G = 1 + (b₋⁻¹ + μ₋⁻¹)^{1/2}`).
REDUCTION, premises named first: the coarse kernel `K`, the substitution `H` and the activities
holomorphic (on the open, open and closed polydisc of radius `t_x`); the first line of
eq:interacting-differentiated-norms `ρ_G(V_+(t); w_δ) ≤ r̄` on the open polydisc with the tree
smallness `α_G r̄ ≤ 1/2`; the index distances above the site distances and the path condition
`d(c, c') ≤ d_P(c, y) + d(y, y') + d_P(c', y')`. DISCHARGED: the covariance bounds at
`D_*(B₀)⁻¹` for every REAL base `B₀` of the level-`k` chamber data (the `U(1)` form of the link
phases, `linkPhaseC_ofReal_eq_circle`, block phases of modulus one), and derivative elements for
the analyticity clause (`referenceTail_hDV_hdDV_of_differentiableOn`), so that `W` is analytic
with no derivative premise.
**prop:interacting-tree-log at the coarse operator of a real base** (QED3.tex 31a47c5
l.18792–18809, l.18913–18946, with eq:interacting-Gaussian-covariance l.17798–17804): on the torus
`(ℤ/L^k N')³`, for `W(t) = V_0(t) + ∑_{n ≥ 0} T_{n+1}(V_+(t), …)/(n+1)!` at the covariance
`D_k(B₀)⁻¹`, `W` is analytic on the open polydisc of radius `t_x`, and for every pair of
derivative elements with `B_hDV`, `B_hdDV` the bound eq:interacting-tree-mixed holds on
`|t|_∞ ≤ t_x/2`, in the text of the frame's `hmixed`. Its hypotheses are contained in those of
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField` at `B₀ = H^ph(A + c_θ) + A_χ`
(joint witness there). -/
theorem analyticOnNhd_and_treeMixed_chamberRealBase {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')]
    [LinearOrder ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))] {μ μm bm ϑ₀ : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (hμe : μm ≤ 12 * Real.exp 1) (hbm0 : 0 < bm)
    (hbm : bm ≤ blockPenaltyCoeff L k) (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (q : ℝ) (B₀ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hB₀ : ∀ l, (B₀ l).im = 0) {σ : Type*} [Fintype σ] [DecidableEq σ] {Mg Pg I : Type*}
    [AddCommGroup Mg] [Module ℂ Mg] [Finite I] [LinearOrder I] (bM : Module.Basis I ℂ Mg)
    (𝒳 : Finset Pg) (E : Pg → (σ → ℂ) → ExteriorAlgebra ℂ Mg)
    (Kc : (σ → ℂ) → ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
      ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
    (Hf : (σ → ℂ) → Mg →ₗ[ℂ] (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    {tx : ℝ} (htx : 0 < tx)
    (hKc : ∀ j j', DifferentiableOn ℂ (fun s ↦ Kc s j j')
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hHf : ∀ m j, DifferentiableOn ℂ (fun s ↦
      (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr (Hf s m) j)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hEan : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun s ↦ bM.ExteriorAlgebra.repr (E X s) S)
      (Set.univ.pi fun _ : σ ↦ Metric.closedBall (0 : ℂ) tx))
    (dJ : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
      ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
    (hdJ : ∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2,
      (ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1 : ℝ) ≤ dJ j j')
    (dP : σ → ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
    (dPX : σ → (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) → ℝ)
    (hdP : ∀ c j, dPX c (ofLex j).1 ≤ dP c j) (d : σ → σ → ℝ)
    (hD : ∀ c c', c ≠ c' → ∀ y y' : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2),
      d c c' ≤ dPX c y + ZMod.torusSupDist y.1 y'.1 + dPX c' y') {rbar : ℝ}
    (hρb : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      ExteriorAlgebra.treeRootNorm
        (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (1 + √(bm⁻¹ + μm⁻¹))
        (ExteriorAlgebra.diamWeight ϑ₀ dJ)
        (-(∑ j, ∑ j', Kc t j j' •
            (ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
              ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (Hf t)
            (E X t) -
          algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
            (∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv
              (E X t))) ≤ rbar)
    (hsmall : (2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) *
      rbar ≤ 1 / 2)
    (eT : ∀ n, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s) (W : (σ → ℂ) → ℂ)
    (hWd : ∀ t, W t = ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (E X t) +
      ∑' n, ExteriorAlgebra.connectedTree
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast rfl y))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B₀)
          (chamberSitePhase L k q B₀))⁻¹ (eT (n + 1))
        (fun _ ↦
          (-(∑ j, ∑ j', Kc t j j' •
              (ExteriorAlgebra.ι ℂ
                  (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                ExteriorAlgebra.ι ℂ
                  (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
            ∑ X ∈ 𝒳, ExteriorAlgebra.map (Hf t)
              (E X t) -
            algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
              (∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv
                (E X t)))) /
        ((n + 1).factorial : ℂ)) :
    AnalyticOnNhd ℂ W (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) ∧
    ∀ (DVf : σ → (σ → ℂ) →
        ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
      (DDVf : σ → σ → (σ → ℂ) →
        ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (-(∑ j, ∑ j', Kc (Function.update (Function.update t c' w) c z) j j' •
                (ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                  ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
              ∑ X ∈ 𝒳, ExteriorAlgebra.map (Hf (Function.update (Function.update t c' w) c z))
                (E X (Function.update (Function.update t c' w) c z)) -
              algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                (∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv
                  (E X (Function.update (Function.update t c' w) c z)))) S)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DVf c (Function.update t c' w)) S) (t c)) →
      (∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S,
        HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DVf c (Function.update t c' w)) S)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DDVf c c' t) S) (t c')) →
      ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖iteratedFDeriv ℂ 2 (W - fun u ↦ ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (E X u)) t
            ![Pi.single c 1, Pi.single c' 1]‖ ≤
          2 * ExteriorAlgebra.treeSumNorm
              (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
              (1 + √(bm⁻¹ + μm⁻¹)) (fun _ ↦ 1) (DDVf c c' t) +
            2 * (2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) *
              ExteriorAlgebra.treeSumNorm
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
                (1 + √(bm⁻¹ + μm⁻¹)) (ExteriorAlgebra.setDistWeight ϑ₀ (dP c))
                (DVf c t) *
              ExteriorAlgebra.treeRootNorm
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
                (1 + √(bm⁻¹ + μm⁻¹)) (ExteriorAlgebra.setDistWeight ϑ₀ (dP c'))
                (DVf c' t) *
              Real.exp (-ϑ₀ * d c c') := by
  -- the covariance `D_k(B₀)⁻¹` in the `U(1)` form
  obtain ⟨r, hr⟩ := exists_eq_ofReal_of_im_eq_zero hB₀
  have hψ := norm_chamberSitePhase_of_im_eq_zero L k q hB₀
  have hK6 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3)| / 2 * (|ρ| + 1) ≤ 6 := by
    have hw3 : (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3) = 6 := rfl
    rw [hw3, abs_of_nonneg hρ, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hAd : (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast rfl y))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B₀)
          (chamberSitePhase L k q B₀))⁻¹ =
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (EuclideanSpace.torusCoarse (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (fun l ↦ ((Circle.exp (q * r (LatticeLink.equivCubicalCell.symm l)) : Circle) : ℂ))
        (chamberSitePhase L k q B₀))⁻¹ := by
    have h1 : linkPhaseC q B₀ =
        fun l ↦ ((Circle.exp (q * r (LatticeLink.equivCubicalCell.symm l)) : Circle) : ℂ) := by
      rw [hr, linkPhaseC_ofReal_eq_circle]
    have h2 := torusBlockIndex_siteCast_rfl_eq_torusCoarse (ι := Fin 3) (L ^ k) N'
    rw [h1, h2]
  -- the coefficients of `V_+` are holomorphic on the open polydisc
  have hEo : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun s ↦ bM.ExteriorAlgebra.repr (E X s) S)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) := fun X hX S ↦
    (hEan X hX S).mono (Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall)
  have hV := differentiableOn_repr_polymerInteraction bM
    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 𝒳 hKc hHf hEo
  obtain ⟨DV₀, DDV₀, hDV₀, hdDV₀⟩ := referenceTail_hDV_hdDV_of_differentiableOn
    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (by linarith : tx / 2 < tx)
    hV
  have hW : W = fun s ↦ (fun u ↦ ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (E X u)) s +
      ∑' n, ExteriorAlgebra.connectedTree
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast rfl y))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B₀)
          (chamberSitePhase L k q B₀))⁻¹.submatrix (Equiv.refl _) (Equiv.refl _)) (eT (n + 1))
        (fun _ ↦
          (-(∑ j, ∑ j', Kc s j j' •
              (ExteriorAlgebra.ι ℂ
                  (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                ExteriorAlgebra.ι ℂ
                  (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
            ∑ X ∈ 𝒳, ExteriorAlgebra.map (Hf s)
              (E X s) -
            algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
              (∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv
                (E X s)))) /
        ((n + 1).factorial : ℂ) := funext fun s ↦ hWd s
  have key := fun {DVf : σ → (σ → ℂ) →
      ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    {DDVf : σ → σ → (σ → ℂ) →
      ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)} ↦
    analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle (a := L ^ k) (N := N')
      (Equiv.refl _) isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hK6 hbm0 hbm hμm0
      hμm hμe hϑ₀ hϑ₀θ (fun l ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm l)))
      (chamberSitePhase L k q B₀) hψ hAd eT bM 𝒳 (Ea := E) (Kc := Kc) (Hf := Hf)
      (V₀ := fun u ↦ ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (E X u)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      htx hKc hHf hEan dJ hdJ dP dPX hdP d hD hρb hsmall (DVf := DVf) (DDVf := DDVf)
  refine ⟨?_, fun DVf DDVf hDV hdDV ↦ ?_⟩
  · rw [hW]
    exact (key hDV₀ hdDV₀).1
  · rw [hW]
    exact (key hDV hdDV).2

/-- WEAKER THAN THE PRINT, said first: as
`exists_differentiableOn_repr_stopLegMap_chamberPhotonField`,
`exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le` and
`analyticOnNhd_and_treeMixed_chamberRealBase` (one pack of constants `𝒮`, `C_L`, `γ₀`, `M₀`, `c_δ`
existential after `ρ` and `α`, joined from those of the first two by monotonicity; the Hölder
window is the carrier's window; the positions are hypotheses; the covariance at a lower bound
`0 < b₋ ≤ b_k`, `h_G = 1 + (b₋⁻¹ + μ₋⁻¹)^{1/2}`, `α_G = 2b₋⁻¹ + 4eμ₋⁻¹(24/θ_CT)³`,
`ϑ₀ ≤ θ_CT/2`, `θ_CT = μ₋/(12e)`).
REDUCTION, premises that remain named first: (K) the coarse kernel at the base, the barred rows of
`D_*(𝒜_x + 𝒞(t)) - D_*(𝒜_x)`, is holomorphic on the open polydisc of radius `t_x` at every field
(the seam-base form `exists_differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC`
at the base `x`: QED-GEOM's base-`x` row); (R) the frame's line-1 inputs at the radius `t_x` of
the print's line (l.18536): `B_hsupp` and `B_hQ` on `|t|_∞ ≤ t_x` (the frame states them on
`|t|_∞ ≤ t_x/2`), with `B_hE`, `B_hEan`, `B_hd0`, `B_hd`, `B_hDX`, `B_hdiam`, `B_hpol` in the
frame's text; (C) closed conditions on constants the join chooses: the tree smallness
`α_G (4 h_G² C_K e_*^{2ε} + 650 K_pol e_*^{1/4-7ε}) ≤ 1/2` (the frame's `B__hsmall₃` at
`α_V = α_G`), the index distance `d_J` above the site distance, and the path condition
`d(c, c') ≤ d_P(c, y) + d(y, y') + d_P(c', y')` with `d_P(c, y) ≤ d_P(c, j)` at the sites `y` of
`j` (l.18937–18946). DISCHARGED: the substitution `H_*^#` holomorphic on `𝔻(t_x^+)`
(`exists_differentiableOn_repr_stopLegMap_chamberPhotonField`), the first line of
eq:interacting-differentiated-norms on `|t|_∞ ≤ t_x`
(`exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le`, the legs at the photon
base), the covariance bounds at `D_*(𝒜_x)⁻¹` (`𝒜_x` real) and derivative elements for the
analyticity clause (`analyticOnNhd_and_treeMixed_chamberRealBase`). REGIME-DEPENDENT hypotheses
(ruling 454; corrected after RV271 Q2): `t_x < t_x^+` (the frame's `t_x = e_*^{3ε}/(1 + √h C_β)`),
the charge ceilings `e_*^{1-ε} ≤ 2 c_δ`, `e_*^{3ε} ≤ c_δ`, `3 s_c e_*^{3ε} ≤ L^k`, the tree
smallness (C), `ϑ₀ ≤ θ_CT/2`, the enlarged-inverse smallness
`2((1 - L⁻¹)⁻¹ + 4/μ₋) 1328 𝒮² e_*^{2ε} ≤ 1/2` at this statement's own `𝒮` (RV275, ruling 472: no
compiled implication; the frame states it at its own constant), and also the kernel clause of the
photon constants, the fourth stop condition, the Hölder window, the stop clause on `ĉ`
(`h-c-hat`), `e_* ≤ e √h`, `μ₋ ≤ μ`, the path condition, `γ_F ≤ γ₀` and the bound
`6 C_L (24/γ_F)³ ≤ h_L`; the regime implications compiled are listed at
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack`, the corollary with (K)
discharged.
**The premises `hW` and `hmixed` of the reference frame at the photon base of the stop**
(QED3.tex 31a47c5 prop:interacting-tree-log l.18792–18809 and eq:interacting-tree-mixed
l.18913–18946 at `V_+` of eq:interacting-tree-interaction l.18499–18508 along
`B = H_k^ph(A + c_θ(θ)) + 𝒞(t) + A_χ`, eq:terminal-common-gauge l.14871–14875, the marks
l.17919–17935): on the torus `(ℤ/L^k N')³`, for every field `x = (θ, A)` of `Ω` with
`|curl A| ≤ P`, the substitution `Hf` of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`, the kernel `K_x` tied to the
coarse operator at the base, and
`W x = V_0 + ∑_{n ≥ 0} T_{n+1}(V_+, …)/(n+1)!` at the covariance `D_*(𝒜_x)⁻¹`: `W x` is analytic
on the open polydisc of radius `t_x` (`hW`), and for every pair of derivative elements with the
frame's `B_hDV`, `B_hdDV` the frame's `hmixed` holds. -/
theorem exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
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
      ∀ (N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T] (hT : T = L ^ k * N'),
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q P : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
        [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] (σ : Type u) [Fintype σ]
        [DecidableEq σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
        (e es h Cβ ε tx : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N' : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → es ^ (3 * ε) ≤ cδ →
      3 * (sc : ℝ) * es ^ (3 * ε) ≤ ((L ^ k : ℕ) : ℝ) → 0 < tx →
      tx < es ^ (3 * ε) / (√h * Cβ) →
      ∀ (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) N' P) →
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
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
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))))) →
      ∀ posL : ActivityLeg T sc (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 3 → ZMod N',
      (∀ (a : ChamberSite T × (Fin 2 ⊕ Fin 2)) o,
        posL (Sum.inl a) o = torusBlockIndex (L ^ k) N' (siteCast hT a.1.1)) →
      (∀ r : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k → ∀ o,
          posL (Sum.inr r) o = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1)) →
      (∀ r : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k →
          posL (Sum.inr r) 0 = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1) ∧
            posL (Sum.inr r) 1 = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.2.1)) →
      ∀ (Pg : Type v)
        (𝒳 : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Finset Pg)
        (supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg →
          Finset (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (eX : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ),
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ o j,
        (eX x X j : ℝ) ≤ ZMod.torusSupDist (posL (ofLex i).1 o) (ofLex j).1.1) →
      ∀ gF ϑ₀ hLc : ℝ, 0 < gF → gF ≤ γ₀ → 0 ≤ ϑ₀ → ϑ₀ ≤ gF / 2 →
      6 * CL * (24 / gF) ^ 3 ≤ hLc →
      ∀ (E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg → (σ → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (Kc : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
            ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
        (dJ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
            ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
        (DX dM : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg → ℝ)
        (hG κV CK eV εV KV : ℝ),
      0 ≤ hG → 0 ≤ KV → 0 < eV →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : σ ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm
          (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun _ ↦ 5 * hLc * hG)
          (E x X u) ≤
            eV ^ (1 / 4 - 7 * εV) * Real.exp (-(κV * dM x X))) →
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ X ∈ 𝒳 x, ∀ s,
        (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (E x X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ω, ∀ j, dJ x j j = 0) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x X + eX x X j) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, 0 ≤ DX x X) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) →
      (∀ x ∈ Ω, ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(gF / 4 * eX x X j)) *
        Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ExteriorAlgebra.treeRootNorm
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) hG
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
            (ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
              ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
          4 * hG ^ 2 * CK * eV ^ (2 * εV)) →
      ∀ bm : ℝ, 0 < bm → bm ≤ blockPenaltyCoeff L k → ϑ₀ ≤ μm / (12 * Real.exp 1) / 2 →
      hG = 1 + √(bm⁻¹ + μm⁻¹) →
      ∀ αG : ℝ, αG = (2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) →
      αG * (4 * hG ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 →
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ)
        (j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2),
        Kc x t j j' = if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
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
                chamberSeamField T αχ))) (ofLex j).1 (ofLex j').1 else 0) →
      (∀ x ∈ Ω, ∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2,
        DifferentiableOn ℂ (fun t ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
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
                chamberSeamField T αχ))) (ofLex j).1 (ofLex j').1 else 0)
          (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx)) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦
        (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (E x X u) S) (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) →
      (∀ x ∈ Ω, ∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2,
        (ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1 : ℝ) ≤ dJ x j j') →
      ∀ (dP : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
        (dPX : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ →
          (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) → ℝ) (d : σ → σ → ℝ),
      (∀ x ∈ Ω, ∀ c j, dPX x c (ofLex j).1 ≤ dP x c j) →
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ y y' : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2),
        d c c' ≤ dPX x c y + ZMod.torusSupDist y.1 y'.1 + dPX x c' y') →
      ∀ (eT : ∀ n, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s)
        (W : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) → ℂ),
      (∀ x t, W x t = ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X t) +
        ∑' n, ExteriorAlgebra.connectedTree
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ)))⁻¹ (eT (n + 1))
          (fun _ ↦
            (-(∑ j, ∑ j', Kc x t j j' •
                (ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                  ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
              ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x t)
                (E x X t) -
              algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                  (E x X t)))) /
          ((n + 1).factorial : ℂ)) →
      (∀ x ∈ Ω, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx)) ∧
      ∀ (DVf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ → (σ → ℂ) →
          ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (DDVf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ → σ → (σ → ℂ) →
          ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (-(∑ j, ∑ j', Kc x (Function.update (Function.update t c' w) c z) j j' •
                (ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                  ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
              ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
                (E x X (Function.update (Function.update t c' w) c z)) -
              algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                  (E x X (Function.update (Function.update t c' w) c z)))) S)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DVf x c (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S,
        HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DVf x c (Function.update t c' w)) S)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DDVf x c c' t) S) (t c')) →
      ∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖iteratedFDeriv ℂ 2 (W x - fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u)) t
            ![Pi.single c 1, Pi.single c' 1]‖ ≤
          2 * ExteriorAlgebra.treeSumNorm
              (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
              hG (fun _ ↦ 1) (DDVf x c c' t) +
            2 * αG *
              ExteriorAlgebra.treeSumNorm
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
                hG (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c))
                (DVf x c t) *
              ExteriorAlgebra.treeRootNorm
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
                hG (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c'))
                (DVf x c' t) *
              Real.exp (-ϑ₀ * d c c') := by
  obtain ⟨𝒮₁, h𝒮₁, M₀₁, cδ₁, hcδ₁, H₁⟩ :=
    exists_differentiableOn_repr_stopLegMap_chamberPhotonField.{u} hρ hρ1
  obtain ⟨𝒮₂, h𝒮₂, CL, hCL, γ₀, hγ₀, hγ₀1, M₀₂, cδ₂, hcδ₂, hcδ₂4, H₂⟩ :=
    exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le.{u, v} hρ hρ1 hα0 hα1
  refine ⟨max 𝒮₁ 𝒮₂, h𝒮₁.trans (le_max_left _ _), CL, hCL, γ₀, hγ₀, hγ₀1, max M₀₁ M₀₂,
    min cδ₁ cδ₂, lt_min hcδ₁ hcδ₂, (min_le_right _ _).trans hcδ₂4, fun {CP γP} hCP hγP hP CF γF L
    _ hLo hL1 k hk N' _ T _ hT μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q P αχ _ _ σ _ _
    ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ hes3 h3sc htx0 htx cθ Ω
    hΩ Hf hHf posL hpos₁ hposs hposl Pg 𝒳 supp eX heX gF ϑ₀ hLc hgF hgγ hϑ₀ hϑ hL E Kc dJ DX dM
    hG κV CK eV εV KV hG0 hKV heV hE hsupp hd0 hd hDX hdiam hpol hQ bm hbm0 hbm hϑμ hhG αG hαG
    hsmall hKct hKd hEan hdJ dP dPX d hdP hD eT W hWd ↦ ?_⟩
  -- the joint constants, by monotonicity
  have hX : 0 ≤ 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) := by
    have hL' : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hL1)
    have h1 : 0 < (1 - (L : ℝ)⁻¹)⁻¹ := inv_pos.2 (sub_pos.2 hL')
    have h2 : 0 < 4 / μm := div_pos (by norm_num) hμm0
    linarith
  have hcondS : ∀ 𝒮' : ℝ, 0 ≤ 𝒮' → 𝒮' ≤ max 𝒮₁ 𝒮₂ →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮' ^ 2) * es ^ (2 * ε) ≤ 1 / 2 :=
    fun 𝒮' h0 h1 ↦ le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by norm_num)) hX)
      (Real.rpow_pos_of_pos hes0 _).le) hcond
  have hM₁ : M₀₁ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans hM
  have hM₂ : M₀₂ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans hM
  have hecδ₁ : es ^ (1 - ε) ≤ 2 * cδ₁ := hecδ.trans (by linarith [min_le_left cδ₁ cδ₂])
  have hecδ₂ : es ^ (1 - ε) ≤ 2 * cδ₂ := hecδ.trans (by linarith [min_le_right cδ₁ cδ₂])
  have hline := H₂ hCP hγP hP CF γF L hLo hL1 k hk N' hT μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3
    h4 hM₂ q P αχ σ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ
    (hcondS 𝒮₂ (by linarith) (le_max_right _ _)) hP0 hs₄ hecδ₂ (hes3.trans (min_le_right _ _))
    h3sc htx cθ Ω hΩ Hf hHf posL hpos₁ hposs hposl Pg 𝒳 supp eX heX gF ϑ₀ hLc hgF hgγ hϑ₀ hϑ hL E
    Kc dJ DX dM hG κV CK eV εV KV hG0 hKV heV hE hsupp hd0 hd hDX hdiam hpol hQ
  have hdiff := H₁ hCP hγP hP CF γF L hLo hL1 k hk N' hT μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3
    h4 hM₁ q α P αχ sc σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ
    (hcondS 𝒮₁ (by linarith) (le_max_left _ _)) hP0 hs₄ hecδ₁ cθ Ω hΩ Hf hHf
  subst hT hhG hαG
  have hμe : μm ≤ 12 * Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have AB := fun x (hx : x ∈ Ω) ↦ analyticOnNhd_and_treeMixed_chamberRealBase hρ.le hρ1 L k N'
    hμm0 hμm hμe hbm0 hbm hϑ₀ hϑμ q
    (chamberPhotonField L k N' rfl
      (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
      chamberSeamField (L ^ k * N') αχ) (fun l ↦ by simp [chamberPhotonField, chamberSeamField])
    (Pi.basisFun ℂ (ActivityLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (𝒳 x) (E x) (Kc x)
    (Hf x) htx0 (fun j j' ↦ (hKd x hx j j').congr fun s _ ↦ hKct x s j j')
    (fun m j ↦ (hdiff x hx m j).mono (Set.pi_mono fun _ _ ↦ Metric.ball_subset_ball htx.le))
    (hEan x hx) (dJ x) (hdJ x hx) (dP x) (dPX x) (hdP x hx) d (hD x hx)
    (fun t ht ↦ hline x hx t fun b ↦ (mem_ball_zero_iff.1 (ht b trivial)).le) hsmall eT (W x)
    (hWd x)
  exact ⟨fun x hx ↦ (AB x hx).1,
    fun DVf DDVf hDV hdDV x hx ↦ (AB x hx).2 (DVf x) (DDVf x) (hDV x hx) (hdDV x hx)⟩

/-- WEAKER THAN THE PRINT, said first: as
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField` (one pack of constants `𝒮`, `C_L`,
`γ₀`, `M₀`, `c_δ` existential after `ρ` and `α`, joined by monotonicity from that statement's
pack and that of `exists_differentiableOn_barredRows_coarseOperatorC_sub_chamberPhotonField`;
the Hölder window is the carrier's window; the positions are hypotheses; the covariance at a lower
bound `0 < b₋ ≤ b_k`).
REDUCTION, premises that remain named first: (R) the frame's line-1 inputs at the radius `t_x`
(`B_hsupp` and `B_hQ` on `|t|_∞ ≤ t_x`, with `B_hE`, `B_hEan`, `B_hd0`, `B_hd`, `B_hDX`,
`B_hdiam`, `B_hpol` in the frame's text); (C) the closed conditions of
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField` (the tree smallness, the index distance
`d_J` above the site distance, the path condition). DISCHARGED: the premise (K) of that statement,
the coarse kernel at the base holomorphic on `𝔻(t_x)`
(`exists_differentiableOn_barredRows_coarseOperatorC_sub_chamberPhotonField`, from `t_x < t_x^+`),
and everything that statement discharges. REGIME-DEPENDENT hypotheses (ruling 454; RV271 Q2): the
kernel clause of the photon constants (`CP`, `γP`), the fourth stop condition
`4 C_0 N'² P ≤ e_*^{-ε}`, the Hölder window (`sc K' = L^k N'`, `L^k ∣ sc`, `sc/L^k` odd,
`3 sc + L^k ≤ L^k N'`, `4 L^k < sc`, `M₀ L^k ≤ sc`), the stop clause
`L^k |𝒞(t)| ≤ |t| C_β/e` on the marks, `e_* ≤ e √h`, `μ₋ ≤ μ`, the charge ceilings
`e_*^{1-ε} ≤ 2 c_δ`, `e_*^{3ε} ≤ c_δ`, `3 s_c e_*^{3ε} ≤ L^k`, `t_x < t_x^+`, `γ_F ≤ γ₀`, the
bound `6 C_L (24/γ_F)³ ≤ h_L`, the tree smallness, `ϑ₀ ≤ θ_CT/2`, the path condition and the
enlarged-inverse smallness `2((1 - L⁻¹)⁻¹ + 4/μ₋) 1328 𝒮² e_*^{2ε} ≤ 1/2` at this statement's own
`𝒮` (RV275, ruling 472: no compiled implication; the frame states it at its own constant). Regime
implications compiled here: the path condition at the join's distances for nonempty sets `Q_c`
(`pathCondition_of_nonempty`), the tree smallness eventually in `e_V → 0⁺` for `0 < ε_V < 1/28` at
any `K_pol` (`treeSmall_eventually`), `μ₋ = L^{-3} ≤ L^k m̂(K)` at stop depth at most two
(`inv_pow_three_le_stopMass`) and `e_* = e √(η L^k) ≤ e √h` (`stopCharge_le_mul_sqrt`).
**The premises `hW` and `hmixed` of the reference frame at the photon base of the stop, with the
coarse kernel at the base discharged** (QED3.tex 31a47c5 prop:interacting-tree-log
l.18792–18809, eq:interacting-tree-mixed l.18913–18946, `V_+` of l.18499–18508, the base of
eq:terminal-common-gauge l.14871–14875, the marks l.17919–17935): the conclusion of
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField` under its hypotheses without (K).
JOINT witness `exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness`. -/
theorem exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack {ρ : ℝ}
    (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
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
      ∀ (N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T] (hT : T = L ^ k * N'),
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q P : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
        [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] (σ : Type u) [Fintype σ]
        [DecidableEq σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
        (e es h Cβ ε tx : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N' : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → es ^ (3 * ε) ≤ cδ →
      3 * (sc : ℝ) * es ^ (3 * ε) ≤ ((L ^ k : ℕ) : ℝ) → 0 < tx →
      tx < es ^ (3 * ε) / (√h * Cβ) →
      ∀ (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) N' P) →
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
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
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))))) →
      ∀ posL : ActivityLeg T sc (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 3 → ZMod N',
      (∀ (a : ChamberSite T × (Fin 2 ⊕ Fin 2)) o,
        posL (Sum.inl a) o = torusBlockIndex (L ^ k) N' (siteCast hT a.1.1)) →
      (∀ r : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k → ∀ o,
          posL (Sum.inr r) o = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1)) →
      (∀ r : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k →
          posL (Sum.inr r) 0 = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1) ∧
            posL (Sum.inr r) 1 = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.2.1)) →
      ∀ (Pg : Type v)
        (𝒳 : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Finset Pg)
        (supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg →
          Finset (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (eX : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ),
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ o j,
        (eX x X j : ℝ) ≤ ZMod.torusSupDist (posL (ofLex i).1 o) (ofLex j).1.1) →
      ∀ gF ϑ₀ hLc : ℝ, 0 < gF → gF ≤ γ₀ → 0 ≤ ϑ₀ → ϑ₀ ≤ gF / 2 →
      6 * CL * (24 / gF) ^ 3 ≤ hLc →
      ∀ (E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg → (σ → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (Kc : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
            ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
        (dJ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
            ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
        (DX dM : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg → ℝ)
        (hG κV CK eV εV KV : ℝ),
      0 ≤ hG → 0 ≤ KV → 0 < eV →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : σ ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm
          (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun _ ↦ 5 * hLc * hG)
          (E x X u) ≤
            eV ^ (1 / 4 - 7 * εV) * Real.exp (-(κV * dM x X))) →
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ X ∈ 𝒳 x, ∀ s,
        (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (E x X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ω, ∀ j, dJ x j j = 0) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x X + eX x X j) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, 0 ≤ DX x X) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) →
      (∀ x ∈ Ω, ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(gF / 4 * eX x X j)) *
        Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ExteriorAlgebra.treeRootNorm
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) hG
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
            (ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
              ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
          4 * hG ^ 2 * CK * eV ^ (2 * εV)) →
      ∀ bm : ℝ, 0 < bm → bm ≤ blockPenaltyCoeff L k → ϑ₀ ≤ μm / (12 * Real.exp 1) / 2 →
      hG = 1 + √(bm⁻¹ + μm⁻¹) →
      ∀ αG : ℝ, αG = (2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) →
      αG * (4 * hG ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 →
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ)
        (j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2),
        Kc x t j j' = if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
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
                chamberSeamField T αχ))) (ofLex j).1 (ofLex j').1 else 0) →
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦
        (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (E x X u) S) (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) →
      (∀ x ∈ Ω, ∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2,
        (ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1 : ℝ) ≤ dJ x j j') →
      ∀ (dP : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ)
        (dPX : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ →
          (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) → ℝ) (d : σ → σ → ℝ),
      (∀ x ∈ Ω, ∀ c j, dPX x c (ofLex j).1 ≤ dP x c j) →
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ y y' : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2),
        d c c' ≤ dPX x c y + ZMod.torusSupDist y.1 y'.1 + dPX x c' y') →
      ∀ (eT : ∀ n, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s)
        (W : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) → ℂ),
      (∀ x t, W x t = ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X t) +
        ∑' n, ExteriorAlgebra.connectedTree
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ)))⁻¹ (eT (n + 1))
          (fun _ ↦
            (-(∑ j, ∑ j', Kc x t j j' •
                (ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                  ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
              ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x t)
                (E x X t) -
              algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                  (E x X t)))) /
          ((n + 1).factorial : ℂ)) →
      (∀ x ∈ Ω, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx)) ∧
      ∀ (DVf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ → (σ → ℂ) →
          ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (DDVf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ → σ → (σ → ℂ) →
          ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (-(∑ j, ∑ j', Kc x (Function.update (Function.update t c' w) c z) j j' •
                (ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                  ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
              ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
                (E x X (Function.update (Function.update t c' w) c z)) -
              algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                  (E x X (Function.update (Function.update t c' w) c z)))) S)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DVf x c (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S,
        HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DVf x c (Function.update t c' w)) S)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DDVf x c c' t) S) (t c')) →
      ∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖iteratedFDeriv ℂ 2 (W x - fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u)) t
            ![Pi.single c 1, Pi.single c' 1]‖ ≤
          2 * ExteriorAlgebra.treeSumNorm
              (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
              hG (fun _ ↦ 1) (DDVf x c c' t) +
            2 * αG *
              ExteriorAlgebra.treeSumNorm
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
                hG (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c))
                (DVf x c t) *
              ExteriorAlgebra.treeRootNorm
                (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
                hG (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c'))
                (DVf x c' t) *
              Real.exp (-ϑ₀ * d c c') := by
  obtain ⟨𝒮₁, h𝒮₁, M₀₁, cδ₁, hcδ₁, H₁⟩ :=
    exists_differentiableOn_barredRows_coarseOperatorC_sub_chamberPhotonField.{u} hρ hρ1
  obtain ⟨𝒮₂, h𝒮₂, CL, hCL, γ₀, hγ₀, hγ₀1, M₀₂, cδ₂, hcδ₂, hcδ₂4, H₂⟩ :=
    exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField.{u, v} hρ hρ1 hα0 hα1
  refine ⟨max 𝒮₁ 𝒮₂, h𝒮₁.trans (le_max_left _ _), CL, hCL, γ₀, hγ₀, hγ₀1, max M₀₁ M₀₂,
    min cδ₁ cδ₂, lt_min hcδ₁ hcδ₂, (min_le_right _ _).trans hcδ₂4, fun {CP γP} hCP hγP hP CF γF L
    _ hLo hL1 k hk N' _ T _ hT μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q P αχ _ _ σ _ _
    ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ hes3 h3sc htx0 htx cθ Ω
    hΩ Hf hHf posL hpos₁ hposs hposl Pg 𝒳 supp eX heX gF ϑ₀ hLc hgF hgγ hϑ₀ hϑ hL E Kc dJ DX dM
    hG κV CK eV εV KV hG0 hKV heV hE hsupp hd0 hd hDX hdiam hpol hQ bm hbm0 hbm hϑμ hhG αG hαG
    hsmall hKct hEan hdJ dP dPX d hdP hD eT W hWd ↦ ?_⟩
  -- the joint constants, by monotonicity
  have hX : 0 ≤ 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) := by
    have hL' : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hL1)
    have h1 : 0 < (1 - (L : ℝ)⁻¹)⁻¹ := inv_pos.2 (sub_pos.2 hL')
    have h2 : 0 < 4 / μm := div_pos (by norm_num) hμm0
    linarith
  have hcondS : ∀ 𝒮' : ℝ, 0 ≤ 𝒮' → 𝒮' ≤ max 𝒮₁ 𝒮₂ →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮' ^ 2) * es ^ (2 * ε) ≤ 1 / 2 :=
    fun 𝒮' h0 h1 ↦ le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by norm_num)) hX)
      (Real.rpow_pos_of_pos hes0 _).le) hcond
  have hM₁ : M₀₁ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans hM
  have hM₂ : M₀₂ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans hM
  have hecδ₁ : es ^ (1 - ε) ≤ 2 * cδ₁ := hecδ.trans (by linarith [min_le_left cδ₁ cδ₂])
  have hecδ₂ : es ^ (1 - ε) ≤ 2 * cδ₂ := hecδ.trans (by linarith [min_le_right cδ₁ cδ₂])
  have hKd := H₁ hCP hγP hP CF γF L hLo hL1 k hk N' hT μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3
    h4 hM₁ q P αχ σ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ
    (hcondS 𝒮₁ (by linarith) (le_max_left _ _)) hP0 hs₄ hecδ₁ htx.le cθ Ω hΩ
  exact H₂ hCP hγP hP CF γF L hLo hL1 k hk N' hT μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3 h4 hM₂
    q P αχ σ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ
    (hcondS 𝒮₂ (by linarith) (le_max_right _ _)) hP0 hs₄ hecδ₂ (hes3.trans (min_le_right _ _))
    h3sc htx0 htx cθ Ω hΩ Hf hHf posL hpos₁ hposs hposl Pg 𝒳 supp eX heX gF ϑ₀ hLc hgF hgγ hϑ₀
    hϑ hL E Kc dJ DX dM hG κV CK eV εV KV hG0 hKV heV hE hsupp hd0 hd hDX hdiam hpol hQ bm hbm0
    hbm hϑμ hhG αG hαG hsmall hKct hKd hEan hdJ dP dPX d hdP hD eT W hWd

/-- **JOINT witness (ruling 452) for `exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField`**:
one instance at which ALL its premises hold together except `B_hQ` on `|t|_∞ ≤ t_x` at the base, the
conclusion of an owed frame row (QED-GEOM's base-`x` row; its seam-base form
`exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le` has the witness
`exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_witness`), which is a hypothesis here.
The instance: `ρ = 1`, `α = 1/2`, `L = 3`, `k = 1`, the window `sc = 3 W`, `K' = 4`, `N = 4 W` with
`W` odd and large, `μ = μ₋ = 1`, one mark with the copy `ĉ = 1` (a nonzero probe field), `e = h =
1`, `C_β = 3`, `ε = 1/2`, the stop charge `q = e_*` below the thresholds of the statement, of the
enlarged inverse and `1/(8 α_G h_G² + 1)`, the radius `t_x = e_*^{3/2}/4` (the frame's `e_*^{3ε}/(1
+ √h C_β)`), EVERY character, map `c_θ` and set `Ω` of fields with `|curl A| ≤ P`, `P > 0`, where
the field `A = ∇χ` of `χ(y) = val(y_0)` is not constant, the positions of
`exists_activityLeg_positions`, `b₋ = b_1 = 1`, `h_G = 1 + √2`, `α_G` the covariance constant at `μ₋
= 1`, `ϑ₀ = min(γ₀/2, θ_CT/2) > 0`, `C_K = 1`, `e_V = e_*`, `ε_V = 1/2`, `K_pol = 0`, the index
distance `d_J` = the sup distance of the blocks, `d_P = 0`, `d = 0`, and the coarse kernel at the
base (its holomorphy on `𝔻(t_x)` proved here at the instance, from the enlarged inverse and
`differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC`). LIMIT, said: no polymers
(`𝒳 = ∅`): the activity and geometry premises (`B_hE`, `B_hEan`, `B_hsupp`, `B_hd0`, `B_hd`,
`B_hDX`, `B_hdiam`, `B_hpol`, `B_heX`) are T3 and T7 rows of the frame with their own witnesses,
vacuous here. REGIME (ruling 454): `t_x < t_x^+` holds at the frame's `t_x` by
`div_lt_div_of_pos_left`; the tree smallness is the frame's `B__hsmall₃` at `α_V = α_G`; the charge
ceilings are those of the T4 rows (RV268). VACUITIES, said (RV271 Q2): ONE mark, so every
hypothesis with `c ≠ c'` (the path condition) is vacuous; `K_pol = 0` (below the frame's
`1 ≤ K_V`) and `ε_V = 1/2` (where the frame's `e_V^{1/4-7ε_V} ≤ 1/8` fails, and the tree smallness
fails as soon as `K_pol ≥ 1`) lie outside the frame's regime. The witness inside the regime (two
marks, `K_pol = 1`, `ε_V = 1/56`) is `exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness`. -/
theorem exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_witness :
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (sc : ℕ) (q P tx ϑ₀ hG αG : ℝ), q ≠ 0 ∧
      0 < P ∧ 0 < tx ∧ 0 < ϑ₀ ∧ hG = 1 + √((1 : ℝ)⁻¹ + 1⁻¹) ∧
      αG = 2 * (1 : ℝ)⁻¹ + 4 * Real.exp 1 * (1 : ℝ)⁻¹ * (24 / (1 / (12 * Real.exp 1))) ^ 3 ∧
      ∃ A ∈ terminalSmall (Fin 3) N P, A ⟨0, 0⟩ ≠ A ⟨0, 1⟩ ∧
      ∀ [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
        [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {T : ℕ} [NeZero T]
        (hT : T = 3 ^ 1 * N) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) N P) →
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 1 → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)) (t : Fin 1 → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast hT y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ)))
          (chamberPairQuotient 3 1 sc q (1 / 2)
            (chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ)))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast hT y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ)))
          (chamberPairQuotient 3 1 sc q (1 / 2)
            (-(chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ))))) →
      ∀ (𝒳 : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Finset Unit)
        (E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Unit → (Fin 1 → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      (∀ x, 𝒳 x = ∅) →
      ∀ (Kc : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 1 → ℂ) →
          ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
            ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)) (t : Fin 1 → ℂ)
        (j j' : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2),
        Kc x t j j' = if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] 1
            (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast hT y)) ((3 ^ 1 : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ)) -
          coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] 1
            (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast hT y)) ((3 ^ 1 : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ))) (ofLex j).1 (ofLex j').1 else 0) →
      ∀ (dJ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
          ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
            ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ),
      (∀ x j j', dJ x j j' = ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1) →
      (∀ x ∈ Ω, ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ExteriorAlgebra.treeRootNorm
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) hG
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
            (ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
              ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
          4 * hG ^ 2 * 1 * q ^ (2 * (1 / 2 : ℝ))) →
      ∀ (dP : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 1 →
          ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ) (d : Fin 1 → Fin 1 → ℝ),
      (∀ x c j, dP x c j = 0) → (∀ c c', d c c' = 0) →
      ∀ (eT : ∀ n, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s)
        (W : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 1 → ℂ) → ℂ),
      (∀ x t, W x t = ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X t) +
        ∑' n, ExteriorAlgebra.connectedTree
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] 1
            (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast hT y)) ((3 ^ 1 : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ)))⁻¹ (eT (n + 1))
          (fun _ ↦
            (-(∑ j, ∑ j', Kc x t j j' •
                (ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                  ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
              ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x t)
                (E x X t) -
              algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                  (E x X t)))) /
          ((n + 1).factorial : ℂ)) →
      (∀ x ∈ Ω, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : Fin 1 ↦ Metric.ball (0 : ℂ) tx)) ∧
      ∀ (DVf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 1 → (Fin 1 → ℂ) →
          ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (DDVf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 1 → Fin 1 →
          (Fin 1 → ℂ) →
          ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ Ω, ∀ c c' : Fin 1, c ≠ c' → ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (-(∑ j, ∑ j', Kc x (Function.update (Function.update t c' w) c z) j j' •
                (ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                  ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
              ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
                (E x X (Function.update (Function.update t c' w) c z)) -
              algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                  (E x X (Function.update (Function.update t c' w) c z)))) S)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DVf x c (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ Ω, ∀ c c' : Fin 1, c ≠ c' → ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S,
        HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DVf x c (Function.update t c' w)) S)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DDVf x c c' t) S) (t c')) →
      ∀ x ∈ Ω, ∀ c c' : Fin 1, c ≠ c' → ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖iteratedFDeriv ℂ 2 (W x - fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u)) t
            ![Pi.single c 1, Pi.single c' 1]‖ ≤
          2 * ExteriorAlgebra.treeSumNorm
              (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
              hG (fun _ ↦ 1) (DDVf x c c' t) +
            2 * αG *
              ExteriorAlgebra.treeSumNorm
                (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
                hG (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c))
                (DVf x c t) *
              ExteriorAlgebra.treeRootNorm
                (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
                hG (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c'))
                (DVf x c' t) *
              Real.exp (-ϑ₀ * d c c') := by
  -- the tree smallness at the instance, in an empty context
  have hsm : ∀ a b x : ℝ, 0 ≤ a → 0 ≤ x → x * (8 * a * b ^ 2 + 1) ≤ 1 →
      a * (4 * b ^ 2 * 1 * x ^ (2 * (1 / 2 : ℝ)) + 650 * 0 * x ^ (1 / 4 - 7 * (1 / 2 : ℝ))) ≤
        1 / 2 := by
    intro a b x ha hx h
    rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one, mul_zero, zero_mul, add_zero]
    have h1 : a * (4 * b ^ 2 * 1 * x) = (x * (8 * a * b ^ 2 + 1) - x) / 2 := by ring
    rw [h1]
    linarith
  obtain ⟨𝒮, h𝒮, CL, -, γ₀, hγ₀, -, M₀, cδ, hcδ, -, H⟩ :=
    exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField.{0, 0} (ρ := 1) one_pos le_rfl
      (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨_aF, -, -, 𝒮', h𝒮', M₀', cδ', hcδ', H'⟩ :=
    exists_terminalInput_expWeight_sum_mark_chamberPhotonField.{0} (ρ := 1) one_pos le_rfl
  obtain ⟨CP, γP, hCP, hγP, -, hP, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one 3 ⟨1, by norm_num⟩ (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈max (max M₀ M₀') 5⌉₊ := ⟨_, rfl⟩
  have hc5 : 5 ≤ c := by
    have h1 : (5 : ℝ) ≤ c := by rw [hc]; exact (le_max_right _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hcM : M₀ ≤ c := by
    rw [hc]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hcM' : M₀' ≤ c := by
    rw [hc]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hN0 : NeZero ((2 * c + 1) * 4) := ⟨by omega⟩
  have hTN : NeZero (3 ^ 1 * ((2 * c + 1) * 4)) := ⟨by omega⟩
  have hK4 : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hF1 : Fact (1 < (2 * c + 1) * 4) := ⟨by omega⟩
  have h𝒮m : 1 ≤ max 𝒮 𝒮' := h𝒮.trans (le_max_left _ _)
  obtain ⟨e₀, he₀, he₀1, -, -, hcond₀, -, hĉ⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 ((2 * c + 1) * 4) (by norm_num) (μm := 1) one_pos h𝒮m
  obtain ⟨hG, hhG⟩ : ∃ hG : ℝ, hG = 1 + √((1 : ℝ)⁻¹ + 1⁻¹) := ⟨_, rfl⟩
  obtain ⟨αG, hαG⟩ : ∃ αG : ℝ, αG = 2 * (1 : ℝ)⁻¹ + 4 * Real.exp 1 * (1 : ℝ)⁻¹ *
      (24 / (1 / (12 * Real.exp 1))) ^ 3 := ⟨_, rfl⟩
  have hαG0 : 0 ≤ αG := by rw [hαG]; positivity
  have hZ : 0 < 8 * αG * hG ^ 2 + 1 := by positivity
  have hsc0 : (0 : ℝ) < 3 * (2 * c + 1) := by positivity
  obtain ⟨es, hes⟩ : ∃ es : ℝ, es = min e₀ (min ((min cδ cδ') ^ 2)
      (min (1 / (3 * (2 * c + 1))) (1 / (8 * αG * hG ^ 2 + 1)))) := ⟨_, rfl⟩
  have hcm : 0 < min cδ cδ' := lt_min hcδ hcδ'
  have hes0 : 0 < es := by
    rw [hes]
    exact lt_min he₀ (lt_min (pow_pos hcm 2) (lt_min (by positivity) (by positivity)))
  have hese₀ : es ≤ e₀ := by rw [hes]; exact min_le_left _ _
  have hesc : es ≤ (min cδ cδ') ^ 2 := by
    rw [hes]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hess : es ≤ 1 / (3 * (2 * c + 1)) := by
    rw [hes]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hesZ : es ≤ 1 / (8 * αG * hG ^ 2 + 1) := by
    rw [hes]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hes1 : es ≤ 1 := hese₀.trans he₀1
  have hesh : es ≤ 1 * √1 := by rw [Real.sqrt_one, one_mul]; exact hes1
  have hqe : |es| ≤ es := (abs_of_pos hes0).le
  have hcondm : ∀ 𝒮₀ : ℝ, 1 ≤ 𝒮₀ → 𝒮₀ ≤ max 𝒮 𝒮' → 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) *
      (1328 * 𝒮₀ ^ 2) * es ^ (2 * (1 / 2 : ℝ)) ≤ 1 / 2 := fun 𝒮₀ h1 h2 ↦ by
    have hg : (0 : ℝ) ≤ 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) := by norm_num
    have hsq : 𝒮₀ ^ 2 ≤ (max 𝒮 𝒮') ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have hr : es ^ (2 * (1 / 2 : ℝ)) ≤ e₀ ^ (2 * (1 / 2 : ℝ)) :=
      Real.rpow_le_rpow hes0.le hese₀ (by norm_num)
    have hr0 : 0 ≤ es ^ (2 * (1 / 2 : ℝ)) := Real.rpow_nonneg hes0.le _
    calc 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮₀ ^ 2) * es ^ (2 * (1 / 2 : ℝ)) ≤
          2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * (max 𝒮 𝒮') ^ 2) *
            e₀ ^ (2 * (1 / 2 : ℝ)) := by gcongr
      _ ≤ 1 / 2 := hcond₀
  have hcond := hcondm 𝒮 h𝒮 (le_max_left _ _)
  have hcond' := hcondm 𝒮' h𝒮' (le_max_right _ _)
  have hsq : ∀ cδ₀, min cδ cδ' ≤ cδ₀ → es ^ (1 - 1 / 2 : ℝ) ≤ cδ₀ := fun cδ₀ h0 ↦ by
    have h1 : es ^ (1 - 1 / 2 : ℝ) ≤ ((min cδ cδ') ^ 2) ^ (1 - 1 / 2 : ℝ) :=
      Real.rpow_le_rpow hes0.le hesc (by norm_num)
    have h2 : ((min cδ cδ') ^ 2) ^ (1 - 1 / 2 : ℝ) = min cδ cδ' := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hcm.le]
    rw [h2] at h1
    exact h1.trans h0
  have hecδ : es ^ (1 - 1 / 2 : ℝ) ≤ 2 * cδ := by
    have := hsq cδ (min_le_left _ _); linarith
  have hecδ' : es ^ (1 - 1 / 2 : ℝ) ≤ 2 * cδ' := by
    have := hsq cδ' (min_le_right _ _); linarith
  have hes3 : es ^ (3 * (1 / 2 : ℝ)) ≤ cδ :=
    (Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by norm_num)).trans (hsq cδ (min_le_left _ _))
  have hes31 : es ^ (3 * (1 / 2 : ℝ)) ≤ es := by
    have h := Real.rpow_le_rpow_of_exponent_ge hes0 hes1
      (show (1 : ℝ) ≤ 3 * (1 / 2) by norm_num)
    rwa [Real.rpow_one] at h
  have h3sc : 3 * ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) * es ^ (3 * (1 / 2 : ℝ)) ≤
      ((3 ^ 1 : ℕ) : ℝ) := by
    have e1 : ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) := by push_cast; ring
    rw [e1, show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num]
    have h1 : es * (3 * (2 * c + 1)) ≤ 1 := (le_div_iff₀ hsc0).1 hess
    have h2 : 3 * (3 * (2 * (c : ℝ) + 1)) * es ^ (3 * (1 / 2 : ℝ)) ≤
        3 * (3 * (2 * (c : ℝ) + 1)) * es := mul_le_mul_of_nonneg_left hes31 (by positivity)
    linarith
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = terminalCalibConst CP γP 1 1 := ⟨_, rfl⟩
  have hY : 0 < es ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hes0 _
  have hX1 : (0 : ℝ) < 4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 + 1 := by positivity
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = es ^ (-(1 / 2 : ℝ)) /
      (4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hPd]; exact div_pos hY hX1
  have hs₄ : 4 * terminalCalibConst CP γP 1 1 * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 * P ≤
      es ^ (-(1 / 2 : ℝ)) := by
    rw [← hCc]
    have hN2 : 0 ≤ (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 * P := mul_nonneg (by positivity) hP0.le
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self Cc) hN2
    have h2 : 4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 * P ≤ es ^ (-(1 / 2 : ℝ)) := by
      rw [hPd, ← mul_div_assoc, div_le_iff₀ hX1]
      calc 4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 * es ^ (-(1 / 2 : ℝ)) =
            es ^ (-(1 / 2 : ℝ)) * (4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ es ^ (-(1 / 2 : ℝ)) * (4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hY.le
    linarith
  have hNK : 3 ^ 1 * (2 * c + 1) * 4 = 3 ^ 1 * ((2 * c + 1) * 4) := by ring
  have hdvd : 3 ^ 1 ∣ 3 ^ 1 * (2 * c + 1) := Dvd.intro _ rfl
  have hodd : Odd (3 ^ 1 * (2 * c + 1) / 3 ^ 1) := by
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨c, rfl⟩
  have hN3 : 3 * (3 ^ 1 * (2 * c + 1)) + 3 ^ 1 ≤ 3 ^ 1 * ((2 * c + 1) * 4) := by
    simp only [pow_one]
    omega
  have h4 : 4 * 3 ^ 1 < 3 ^ 1 * (2 * c + 1) := by
    simp only [pow_one]
    omega
  have hMw : ∀ M' : ℝ, M' ≤ c → M' * ((3 ^ 1 : ℕ) : ℝ) ≤ ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) :=
    fun M' hM' ↦ by
      rw [show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num,
        show ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) by push_cast; ring]
      linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  obtain ⟨χ, hχ⟩ : ∃ χ : (Fin 3 → ZMod ((2 * c + 1) * 4)) → ℝ, χ = fun y ↦ ((y 0).val : ℝ) :=
    ⟨_, rfl⟩
  have hA : gradient (Pi.single · 1) χ ∈ terminalSmall (Fin 3) ((2 * c + 1) * 4) P := fun pl ↦ by
    change |LatticeGauge.Abelian.curl (Pi.single · 1) (gradient (Pi.single · 1) χ) pl| ≤ P
    rw [curl_gradient]
    simpa using hP0.le
  have hne : gradient (Pi.single · 1) χ ⟨0, 0⟩ ≠ gradient (Pi.single · 1) χ ⟨0, 1⟩ := by
    simp only [gradient_apply, LatticeLink.target, hχ]
    simp [ZMod.val_one]
  have hR : 0 < es ^ (3 * (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hes0 _
  have htx : es ^ (3 * (1 / 2 : ℝ)) / 4 < es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)) := by
    rw [Real.sqrt_one, one_mul, show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num]
    exact div_lt_div_of_pos_left hR (by norm_num) (by norm_num)
  have hsmall := hsm αG hG es hαG0 hes0.le ((le_div_iff₀ hZ).1 hesZ)
  obtain ⟨ϑ₀, hϑ₀⟩ : ∃ ϑ₀ : ℝ, ϑ₀ = min (γ₀ / 2) (1 / (12 * Real.exp 1) / 2) := ⟨_, rfl⟩
  have hϑ₀0 : 0 < ϑ₀ := by rw [hϑ₀]; exact lt_min (by positivity) (by positivity)
  have hbp : (1 : ℝ) ≤ blockPenaltyCoeff ((3 : ℕ) : ℝ) 1 :=
    (blockPenaltyCoeff_one (by norm_num)).symm.le
  have hG0 : 0 ≤ hG := by rw [hhG]; positivity
  refine ⟨(2 * c + 1) * 4, hN0, hTN, 3 ^ 1 * (2 * c + 1), es, P, es ^ (3 * (1 / 2 : ℝ)) / 4, ϑ₀,
    hG, αG, hes0.ne', hP0, by positivity, hϑ₀0, hhG, hαG, gradient (Pi.single · 1) χ, hA, hne,
    fun hT αχ cθ Ω hΩ Hf hHf 𝒳 E h𝒳 Kc hKct dJ hdJd hQ dP d hdP0 hd0 eT W hWd ↦ ?_⟩
  subst hT
  obtain ⟨posL, hpos₁, hposs, hposl⟩ :=
    exists_activityLeg_positions 3 1 ((2 * c + 1) * 4) (3 ^ 1 * (2 * c + 1))
  refine H hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl ((2 * c + 1) * 4) rfl 1 1
    one_pos le_rfl le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK hdvd hodd hN3 h4 (hMw M₀ hcM) es P αχ
    (Fin 1) (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) (es ^ (3 * (1 / 2 : ℝ)) / 4) hes0 hes1
    one_pos hCβ hesh (by norm_num) hqe hĉ hcond hP0.le hs₄ hecδ hes3 h3sc (by positivity) htx cθ Ω
    hΩ Hf hHf posL (fun a o ↦ by rw [siteCast_rfl]; exact hpos₁ a o)
    (fun r hr o ↦ by rw [siteCast_rfl]; exact hposs r hr o)
    (fun r hr ↦ by rw [siteCast_rfl, siteCast_rfl]; exact hposl r hr) Unit 𝒳 (fun _ _ ↦ ∅)
    (fun _ _ _ ↦ 0) (fun x _ X hX ↦ by simp [h𝒳 x] at hX) γ₀ ϑ₀ (6 * CL * (24 / γ₀) ^ 3) hγ₀
    le_rfl hϑ₀0.le (by rw [hϑ₀]; exact min_le_left _ _) le_rfl E Kc dJ (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) hG 1 1 es (1 / 2) 0 hG0 le_rfl hes0 (fun x _ X hX ↦ by simp [h𝒳 x] at hX)
    (fun x _ t _ X hX ↦ by simp [h𝒳 x] at hX)
    (fun x _ j ↦ by rw [hdJd]; exact ZMod.torusSupDist_self _)
    (fun x _ X hX ↦ by simp [h𝒳 x] at hX) (fun x _ X hX ↦ by simp [h𝒳 x] at hX)
    (fun x _ X hX ↦ by simp [h𝒳 x] at hX) (fun x _ j ↦ by simp [h𝒳 x]) hQ 1 one_pos hbp
    (by rw [hϑ₀]; exact min_le_right _ _) hhG αG hαG hsmall hKct ?_
    (fun x _ X hX ↦ by simp [h𝒳 x] at hX) (fun x _ j j' ↦ le_of_eq (by rw [hdJd])) dP
    (fun _ _ _ ↦ 0) d (fun x _ c j ↦ by rw [hdP0]; simp) (fun x _ c c' _ y y' ↦ by
      rw [hd0]; positivity) eT W hWd
  intro x hx j j'
  have e' : ∀ t : Fin 1 → ℂ, chamberPhotonField 3 1 ((2 * c + 1) * 4) rfl
      (x.2 + fun l : LatticeLink (Fin 3 → ZMod ((2 * c + 1) * 4)) (Fin 3) ↦ cθ x.1 l.dir) +
      ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) +
      chamberSeamField (3 ^ 1 * ((2 * c + 1) * 4)) αχ =
      ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) +
        (chamberPhotonField 3 1 ((2 * c + 1) * 4) rfl
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod ((2 * c + 1) * 4)) (Fin 3) ↦ cθ x.1 l.dir) +
          chamberSeamField (3 ^ 1 * ((2 * c + 1) * 4)) αχ) := fun t ↦ by abel
  have key := (differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC chamberGamma
    ![6, 6 * √2, 6 * √2, 6] 1 3 1 (N' := (2 * c + 1) * 4) rfl 1 es (fun _ _ ↦ 1)
    (chamberPhotonField 3 1 ((2 * c + 1) * 4) rfl
      (x.2 + fun l : LatticeLink (Fin 3 → ZMod ((2 * c + 1) * 4)) (Fin 3) ↦ cθ x.1 l.dir) +
      chamberSeamField (3 ^ 1 * ((2 * c + 1) * 4)) αχ)
    (S := Set.univ.pi fun _ : Fin 1 ↦ Metric.ball (0 : ℂ) (es ^ (3 * (1 / 2 : ℝ)) / 4))
    (fun t ht ↦ (H' hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl ((2 * c + 1) * 4) 1
      1 one_pos le_rfl le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK hdvd hodd hN3 h4 (hMw M₀' hcM') es P
      (Fin 1) (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh
      (by norm_num) hqe hĉ hcond' hP0.le hs₄ hecδ' (cθ x.1) αχ x.2 (hΩ x hx) t
      (fun b _ ↦ mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 (ht b trivial)).trans htx))).1.ne_zero)
    (coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * ((2 * c + 1) * 4))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] 1
      (fun y ↦ torusBlockIndex (3 ^ 1) ((2 * c + 1) * 4) (siteCast rfl y))
      ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
      (linkPhaseC es (chamberPhotonField 3 1 ((2 * c + 1) * 4) rfl
        (x.2 + fun l : LatticeLink (Fin 3 → ZMod ((2 * c + 1) * 4)) (Fin 3) ↦ cθ x.1 l.dir) +
        chamberSeamField (3 ^ 1 * ((2 * c + 1) * 4)) αχ))
      (chamberSitePhase 3 1 es (chamberPhotonField 3 1 ((2 * c + 1) * 4) rfl
        (x.2 + fun l : LatticeLink (Fin 3 → ZMod ((2 * c + 1) * 4)) (Fin 3) ↦ cθ x.1 l.dir) +
        chamberSeamField (3 ^ 1 * ((2 * c + 1) * 4)) αχ)))
    (Equiv.refl _)).1 j j'
  refine key.congr fun t _ ↦ ?_
  rw [e' t]
  rfl

/-- **The path condition of the tree-mixed bound at the join's distances** (QED3.tex 31a47c5
eq:interacting-tree-mixed, proof l.18937–18946: along the path from `P` to `P'` the distance
`d(P, P')` is at most the endpoint distances plus the edge distances), a frame-object corollary
(RV271 scratch B): with `d_{P_s}(c, y) = d({y}, Q_c)` the set distance to the frame's `Q_c`,
`d_P(c, j) = d_{P_s}(c, π' j)`, `d_{P_X}(c, y) = d_{P_s}(c, y.1)` and
`d(c, c') = d(Q_c, Q_{c'})`, for nonempty `Q_c` (a nonzero copy) and the frame's `B_hsepQ` at
`d_Y = torusSupDist`: the premises `hdP` and `hD` of
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField` and the frame's `hsep`
(`d_sep ≤ d(c, c')`). The path inequality `d(A, B) ≤ d({y}, A) + d(y, y') + d({y'}, B)` is proved
inline (the carrier's `ZMod.setTorusSupDist_le_add_sup_add`, TorusSupDistSets.lean, is not on this
branch; the batch collapses the inline step onto it). Witness `pathCondition_witness`. -/
theorem pathCondition_of_nonempty {N : ℕ} {σ Ξ : Type*} (Q : σ → Finset (Fin 3 → ZMod N))
    (hQ : ∀ c, (Q c).Nonempty) (dsep : ℝ)
    (hsepQ : ∀ c c', c ≠ c' → ∀ z ∈ Q c, ∀ z' ∈ Q c', dsep ≤ ZMod.torusSupDist z z') :
    let dPs : Ξ → σ → (Fin 3 → ZMod N) → ℕ := fun _ c y ↦ ZMod.setTorusSupDist {y} (Q c)
    let dP : Ξ → σ → ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ :=
      fun x c j ↦ dPs x c (ofLex j).1.1
    let dPX : Ξ → σ → (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℝ := fun x c y ↦ dPs x c y.1
    let d : σ → σ → ℝ := fun c c' ↦ if (Q c).Nonempty ∧ (Q c').Nonempty then
      (ZMod.setTorusSupDist (Q c) (Q c') : ℝ) else dsep
    (∀ x c j, dPX x c (ofLex j).1 ≤ dP x c j) ∧
    (∀ x, ∀ c c' : σ, c ≠ c' → ∀ y y' : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2),
      d c c' ≤ dPX x c y + ZMod.torusSupDist y.1 y'.1 + dPX x c' y') ∧
    ∀ c c', c ≠ c' → dsep ≤ d c c' := by
  intro dPs dP dPX d
  have hpath : ∀ {A B : Finset (Fin 3 → ZMod N)}, A.Nonempty → B.Nonempty →
      ∀ y y' : Fin 3 → ZMod N, ZMod.setTorusSupDist A B ≤ ZMod.setTorusSupDist {y} A +
        ZMod.torusSupDist y y' + ZMod.setTorusSupDist {y'} B := by
    intro A B hA hB y y'
    obtain ⟨a, ha, b, hb, hab⟩ := ZMod.exists_eq_setTorusSupDist (singleton_nonempty y) hA
    obtain ⟨a', ha', b', hb', hab'⟩ := ZMod.exists_eq_setTorusSupDist (singleton_nonempty y') hB
    rw [mem_singleton] at ha ha'
    subst ha ha'
    rw [hab, hab']
    calc ZMod.setTorusSupDist A B ≤ ZMod.torusSupDist b b' := ZMod.setTorusSupDist_le hb hb'
      _ ≤ ZMod.torusSupDist b a + ZMod.torusSupDist a b' := ZMod.torusSupDist_triangle _ _ _
      _ ≤ ZMod.torusSupDist b a + (ZMod.torusSupDist a a' + ZMod.torusSupDist a' b') :=
          Nat.add_le_add_left (ZMod.torusSupDist_triangle _ _ _) _
      _ = ZMod.torusSupDist a b + ZMod.torusSupDist a a' + ZMod.torusSupDist a' b' := by
          rw [ZMod.torusSupDist_comm b a]; ring
  refine ⟨fun x c j ↦ le_rfl, fun x c c' _ y y' ↦ ?_, fun c c' hcc ↦ ?_⟩
  · simp only [d, dPX, dPs, hQ c, hQ c', and_self, ↓reduceIte]
    exact_mod_cast hpath (hQ c) (hQ c') y.1 y'.1
  · simp only [d, hQ c, hQ c', and_self, ↓reduceIte]
    obtain ⟨a, ha, b, hb, hab⟩ := ZMod.exists_eq_setTorusSupDist (hQ c) (hQ c')
    rw [hab]
    exact hsepQ c c' hcc a ha b hb

/-- **Witness with two marks and a positive separation** for `pathCondition_of_nonempty`: its
hypotheses hold together at `Q 0 = {0}`, `Q 1 = {(2, 0, 0)}` on `(ℤ/5)³`, `d_sep = 2`. -/
theorem pathCondition_witness :
    let Q : Fin 2 → Finset (Fin 3 → ZMod 5) := ![{0}, {![2, 0, 0]}]
    (∀ c, (Q c).Nonempty) ∧
      ∀ c c', c ≠ c' → ∀ z ∈ Q c, ∀ z' ∈ Q c', (2 : ℝ) ≤ ZMod.torusSupDist z z' := by
  intro Q
  have h02 : 2 ≤ ZMod.torusSupDist (0 : Fin 3 → ZMod 5) ![2, 0, 0] :=
    le_of_eq_of_le (by decide) (ZMod.natAbs_valMinAbs_le_torusSupDist _ _ 0)
  have hQ0 : Q 0 = {0} := rfl
  have hQ1 : Q 1 = {![2, 0, 0]} := rfl
  refine ⟨Fin.forall_fin_two.2 ⟨by rw [hQ0]; exact singleton_nonempty _,
    by rw [hQ1]; exact singleton_nonempty _⟩, Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun h ↦ absurd rfl h, ?_⟩,
      Fin.forall_fin_two.2 ⟨?_, fun h ↦ absurd rfl h⟩⟩⟩
  · intro _ z hz z' hz'
    rw [hQ0, mem_singleton] at hz
    rw [hQ1, mem_singleton] at hz'
    subst hz hz'
    exact_mod_cast h02
  · intro _ z hz z' hz'
    rw [hQ1, mem_singleton] at hz
    rw [hQ0, mem_singleton] at hz'
    subst hz hz'
    rw [ZMod.torusSupDist_comm]
    exact_mod_cast h02

/-- **The tree smallness is eventual in the charge** (the closed condition (C) of
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField`, the frame's `B__hsmall₃` at
`α_V = α_G`; eq:interacting-tree-smallness, QED3.tex 31a47c5 l.18521–18527), a regime implication
(ruling 454; RV271 scratch C): for `0 < ε_V` with `7 ε_V < 1/4` (in particular `ε_V < 1/28`),
`α_G (4 h_G² C_K e_V^{2ε_V} + 650 K_pol e_V^{1/4-7ε_V}) ≤ 1/2` for every `e_V` near `0⁺`, at any
fixed `α_G`, `h_G`, `C_K` and `K_pol`. Used at `ε_V = 1/56`, `K_pol = 1` by
`exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness`. -/
theorem treeSmall_eventually (αG hG CK KV εV : ℝ) (hε : 0 < εV) (hε' : 7 * εV < 1 / 4) :
    ∀ᶠ eV in 𝓝[>] (0 : ℝ),
      αG * (4 * hG ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 := by
  have h1 : Tendsto (fun eV : ℝ ↦ eV ^ (2 * εV)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2 * εV)).tendsto 0
    rwa [Real.zero_rpow (by positivity)] at this
  have h2 : Tendsto (fun eV : ℝ ↦ eV ^ (1 / 4 - 7 * εV)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 1 / 4 - 7 * εV)).tendsto 0
    rwa [Real.zero_rpow (by linarith)] at this
  have h3 : Tendsto (fun eV : ℝ ↦
      αG * (4 * hG ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV))) (𝓝 0)
      (𝓝 (αG * (4 * hG ^ 2 * CK * 0 + 650 * KV * 0))) :=
    ((h1.const_mul _).add (h2.const_mul _)).const_mul _
  simp only [mul_zero, add_zero] at h3
  exact nhdsWithin_le_nhds (h3.eventually (eventually_le_nhds (by norm_num)))

/-- **The print's lower mass is below the stop mass at stop depth at most two**, a regime
implication (ruling 454; RV271 scratch E): the covariance bound of
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField` is read at `μ₋ ≤ μ`; at the print's
`μ₋ = L^{-3}` (QED3.tex 31a47c5 l.14696–14699) and the stop mass `μ_* = L^k m̂(K)` with stop
depth `s = K - k ≤ 2`, `L^{-3} ≤ L^k m̂(K)` (`depthMass_bounds`). -/
theorem inv_pow_three_le_stopMass {L : ℕ} (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar)
    {K k s : ℕ} (hks : k + s = K) (hs : s ≤ 2) :
    (L : ℝ)⁻¹ ^ 3 ≤ (L : ℝ) ^ k * depthMass L mbar K := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have he : (L : ℝ) ^ k * depthMass L mbar K = depthMass L mbar s := by
    simp only [depthMass]
    rw [← hks, mul_left_comm, ← zpow_natCast, ← zpow_add₀ hL0.ne']
    congr 2
    push_cast
    ring
  rw [he]
  have hb := (depthMass_bounds hL hm s).1
  have hi0 : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
  have hi1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL.le)
  exact (pow_le_pow_of_le_one hi0 hi1 (by omega : s + 1 ≤ 3)).trans hb.le

/-- **Witness** for `inv_pow_three_le_stopMass`: its hypotheses hold at `L = 3`, `m̄ = 1/2`, stop
level `k = 4`, depth `s = 2`, `K = 6`. -/
theorem inv_pow_three_le_stopMass_witness :
    ((3 : ℕ) : ℝ)⁻¹ ^ 3 ≤ ((3 : ℕ) : ℝ) ^ 4 * depthMass 3 (1 / 2) 6 :=
  inv_pow_three_le_stopMass (by norm_num) (by norm_num) (show 4 + 2 = 6 from rfl) le_rfl

/-- **The stop charge is at most `e √h`**, a regime implication of the hypothesis `e_* ≤ e √h` of
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField` (RV268 scratch 3, `frame_es_le`): at
the probe frame's `e_* = e √(η L^k)` with `η L^k = h/L` or `h/L²` (QED3.tex 31a47c5
l.17919–17925), `1 ≤ L`, `0 ≤ h`, `0 < e`. -/
theorem stopCharge_le_mul_sqrt {e η h : ℝ} {L k : ℕ} (he : 0 < e) (hL : 1 ≤ (L : ℝ))
    (hη : η * (L : ℝ) ^ k = h / L ∨ η * (L : ℝ) ^ k = h / L ^ 2) (hh : 0 ≤ h) :
    e * √(η * (L : ℝ) ^ k) ≤ e * √h := by
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) he.le
  rcases hη with hη | hη <;> rw [hη]
  · exact div_le_self hh hL
  · exact div_le_self hh (one_le_pow₀ hL)

/-- **Witness** for `stopCharge_le_mul_sqrt` at `e = 1`, `L = 3`, `k = 1`, `h = 3`, `η = 1/3`
(`η L^k = h/L`). -/
theorem stopCharge_le_mul_sqrt_witness :
    (1 : ℝ) * √((1 / 3 : ℝ) * ((3 : ℕ) : ℝ) ^ 1) ≤ 1 * √3 :=
  stopCharge_le_mul_sqrt one_pos (by norm_num) (Or.inl (by norm_num)) (by norm_num)

/-- **The supplier's floor excludes `C_K = 1`** (RV275 (D1), ruling 472): the photon-base supplier
of `B_hQ` bounds the quadratic term with `C_K ≥ 1328 𝒮²`, `𝒮 ≥ 1`, so `C_K = 1` is not of its
form. -/
theorem not_supplierFloor_le_one {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮) : ¬ 1328 * 𝒮 ^ 2 ≤ 1 := by
  nlinarith

/-- **The supplier's bound read at `C_K = 1`** (RV275 (D2), ruling 472): a quadratic-term bound
`X ≤ 4 h_G² (1328 S²) e_*^{3ε}` at `ε = 1/2` gives `X ≤ 4 h_G² · 1 · e_*^{2 ε_V}` at `ε_V = 1/56`
when `0 < e_* ≤ 1` and `1328 S² e_* ≤ 1` (the form of `B_hQ` in
`exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness`). -/
theorem le_kernelConst_one_of_supplierFloor (S es hG X : ℝ) (hes0 : 0 < es) (hes1 : es ≤ 1)
    (hsmall : 1328 * S ^ 2 * es ≤ 1)
    (hX : X ≤ 4 * hG ^ 2 * (1328 * S ^ 2) * es ^ (3 * (1 / 2 : ℝ))) :
    X ≤ 4 * hG ^ 2 * 1 * es ^ (2 * (1 / 56 : ℝ)) := by
  have h1 : es ^ (3 * (1 / 2 : ℝ)) = es * es ^ (1 / 2 : ℝ) := by
    rw [show (3 * (1 / 2 : ℝ)) = 1 + 1 / 2 by norm_num, Real.rpow_add hes0, Real.rpow_one]
  have h2 : es ^ (1 / 2 : ℝ) ≤ es ^ (2 * (1 / 56 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by norm_num)
  have h3 : 1328 * S ^ 2 * es ^ (3 * (1 / 2 : ℝ)) ≤ es ^ (2 * (1 / 56 : ℝ)) := by
    rw [h1]
    calc 1328 * S ^ 2 * (es * es ^ (1 / 2 : ℝ)) = (1328 * S ^ 2 * es) * es ^ (1 / 2 : ℝ) := by
          ring
      _ ≤ 1 * es ^ (2 * (1 / 56 : ℝ)) :=
          mul_le_mul hsmall h2 (Real.rpow_nonneg hes0.le _) zero_le_one
      _ = es ^ (2 * (1 / 56 : ℝ)) := one_mul _
  have h4 : 0 ≤ 4 * hG ^ 2 := by positivity
  calc X ≤ 4 * hG ^ 2 * (1328 * S ^ 2) * es ^ (3 * (1 / 2 : ℝ)) := hX
    _ = 4 * hG ^ 2 * (1328 * S ^ 2 * es ^ (3 * (1 / 2 : ℝ))) := by ring
    _ ≤ 4 * hG ^ 2 * es ^ (2 * (1 / 56 : ℝ)) := mul_le_mul_of_nonneg_left h3 h4
    _ = 4 * hG ^ 2 * 1 * es ^ (2 * (1 / 56 : ℝ)) := by ring

/-- **Witness** for `le_kernelConst_one_of_supplierFloor` and `not_supplierFloor_le_one`: at
`S = 1/40`, `e_* = 1/2`, `h_G = 1` and `X = 0` the hypotheses hold, and `𝒮 = 1` is excluded. -/
theorem le_kernelConst_one_of_supplierFloor_witness :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ 1328 * (1 / 40 : ℝ) ^ 2 * (1 / 2) ≤ 1 ∧
      (0 : ℝ) ≤ 4 * 1 ^ 2 * (1328 * (1 / 40 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (3 * (1 / 2 : ℝ)) ∧
      ¬ 1328 * (1 : ℝ) ^ 2 ≤ 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by positivity, not_supplierFloor_le_one le_rfl⟩

/-- **JOINT witness (ruling 452) for
`exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack`, inside the frame's regime
for the items named under REGIME below, OUTSIDE it for `C_K`, the mark separation, `μ₋`, `b₋`,
`ε = 1/2` and `ε_V = 1/56` (the leaf's `ε = ε_V = orderedEpsilon = 1/200`; ruling 454; RV271 Q2;
RV275, ruling 472; RV278, ruling 481)**: one instance at which ALL its premises hold together
except `B_hQ` on
`|t|_∞ ≤ t_x` at the base, the conclusion of an owed frame row (QED-GEOM's base-`x` row), which is
a hypothesis here. The instance: `ρ = 1`, `α = 1/2`, `L = 3`, `k = 1`, the window `sc = 3 W`,
`K' = 4`, `N = 4 W` with `W` odd and large, `μ = μ₋ = 1`, TWO marks with the copies `ĉ = 1`, `e =
h = 1`, `C_β = 6`, `ε = 1/2`, the stop charge `q = e_*` below the thresholds of the statement and in
the eventual set of `treeSmall_eventually` at `ε_V = 1/56`, `K_pol = 1`, the radius `t_x =
e_*^{3/2}/7` (the frame's `e_*^{3ε}/(1 + √h C_β)`), EVERY character, map `c_θ` and set `Ω` of fields
with `|curl A| ≤ P`, `P > 0`, where the field `A = ∇χ` of `χ(y) = val(y_0)` is not constant, the
positions of `exists_activityLeg_positions`, `b₋ = b_1 = 1`, `h_G = 1 + √2`, `α_G` the covariance
constant at `μ₋ = 1`, `ϑ₀ = min(γ₀/2, θ_CT/2) > 0`, `C_K = 1`, `e_V = e_*`, `ε_V = 1/56 < 1/28`,
`K_pol = 1`, the index distance `d_J` = the sup distance of the blocks, `d_P = 0`, `d = 0`. Stated
at the instance: the tree smallness at `K_pol = 1` and the frame's activity exponent
`e_V^{1/4-7ε_V} ≤ 1/8` (both false at the earlier toy values `ε_V = 1/2`, RV271 (D)). LIMIT, said:
no polymers (`𝒳 = ∅`): the activity and geometry premises (`B_hE`, `B_hEan`, `B_hsupp`, `B_hd0`,
`B_hd`, `B_hDX`, `B_hdiam`, `B_hpol`, `B_heX`) are T3 and T7 rows of the frame with their own
witnesses, vacuous here; the path condition is met at `d = d_P = 0` (at the join's distances it is
`pathCondition_of_nonempty`). REGIME: `t_x < t_x^+` by `div_lt_div_of_pos_left`; the tree
smallness by `treeSmall_eventually` (at the leaf's `ε_V = orderedEpsilon`:
`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps`, ReferenceStopRatioLeafData);
`μ₋ = μ`; the charge ceilings and the window as chosen.
OUTSIDE THE REGIME (RV275, ruling 472): `C_K = 1` lies below the floor `1328 S_b² ≤ C_K` of the only
photon-base supplier of `B_hQ` (QED-GEOM's base-`x` row, qed branch StopCoarseKernelPhotonBase:157,
with StopTerminalInputPhotonBase:213 as its frame witness; `not_supplierFloor_le_one`); the
supplier's bound at `C_K = 1328 S_b²` gives `B_hQ` at `C_K = 1`, `ε_V = 1/56` once
`1328 S_b² e_* ≤ 1` (`le_kernelConst_one_of_supplierFloor`), valid when the supplier's constant
`S_b` is at most this statement's `𝒮` and `ϑ₀ ≤ a_F` (recorded, not compiled); the two marks have
the same full support with `d = d_P = 0`, so the path condition is trivial and the frame's
separation fails (the join's distances: `pathCondition_of_nonempty`, `pathCondition_witness`);
`μ₋ = b₋ = 1` (covered by `inv_pow_three_le_stopMass`, `sub_le_blockPenaltyCoeff`,
`treeSmall_eventually`). -/
theorem exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness :
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (sc : ℕ) (q P tx ϑ₀ hG αG : ℝ), q ≠ 0 ∧
      0 < P ∧ 0 < tx ∧ 0 < ϑ₀ ∧ hG = 1 + √((1 : ℝ)⁻¹ + 1⁻¹) ∧
      αG = 2 * (1 : ℝ)⁻¹ + 4 * Real.exp 1 * (1 : ℝ)⁻¹ * (24 / (1 / (12 * Real.exp 1))) ^ 3 ∧
      q ^ (1 / 4 - 7 * (1 / 56 : ℝ)) ≤ 1 / 8 ∧
      αG * (4 * hG ^ 2 * 1 * q ^ (2 * (1 / 56 : ℝ)) + 650 * 1 * q ^ (1 / 4 - 7 * (1 / 56 : ℝ))) ≤
        1 / 2 ∧
      ∃ A ∈ terminalSmall (Fin 3) N P, A ⟨0, 0⟩ ≠ A ⟨0, 1⟩ ∧
      ∀ [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
        [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {T : ℕ} [NeZero T]
        (hT : T = 3 ^ 1 * N) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) N P) →
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 2 → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)) (t : Fin 2 → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast hT y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ)))
          (chamberPairQuotient 3 1 sc q (1 / 2)
            (chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ)))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast hT y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ)))
          (chamberPairQuotient 3 1 sc q (1 / 2)
            (-(chamberPhotonField 3 1 N hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ))))) →
      ∀ (𝒳 : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Finset Unit)
        (E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Unit → (Fin 2 → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      (∀ x, 𝒳 x = ∅) →
      ∀ (Kc : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 2 → ℂ) →
          ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
            ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)) (t : Fin 2 → ℂ)
        (j j' : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2),
        Kc x t j j' = if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] 1
            (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast hT y)) ((3 ^ 1 : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                ∑ c, t c • (fun l ↦ ((fun _ _ ↦ (1 : ℝ)) c l : ℂ)) + chamberSeamField T αχ)) -
          coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] 1
            (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast hT y)) ((3 ^ 1 : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ))) (ofLex j).1 (ofLex j').1 else 0) →
      ∀ (dJ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
          ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
            ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ),
      (∀ x j j', dJ x j j' = ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1) →
      (∀ x ∈ Ω, ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ExteriorAlgebra.treeRootNorm
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) hG
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
            (ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
              ExteriorAlgebra.ι ℂ
                (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
          4 * hG ^ 2 * 1 * q ^ (2 * (1 / 56 : ℝ))) →
      ∀ (dP : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 →
          ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ) (d : Fin 2 → Fin 2 → ℝ),
      (∀ x c j, dP x c j = 0) → (∀ c c', d c c' = 0) →
      ∀ (eT : ∀ n, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s)
        (W : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 2 → ℂ) → ℂ),
      (∀ x t, W x t = ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X t) +
        ∑' n, ExteriorAlgebra.connectedTree
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] 1
            (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast hT y)) ((3 ^ 1 : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ cθ x.1 l.dir) +
                chamberSeamField T αχ)))⁻¹ (eT (n + 1))
          (fun _ ↦
            (-(∑ j, ∑ j', Kc x t j j' •
                (ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                  ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
              ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x t)
                (E x X t) -
              algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                  (E x X t)))) /
          ((n + 1).factorial : ℂ)) →
      (∀ x ∈ Ω, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) tx)) ∧
      ∀ (DVf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 → (Fin 2 → ℂ) →
          ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (DDVf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 → Fin 2 →
          (Fin 2 → ℂ) →
          ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ Ω, ∀ c c' : Fin 2, c ≠ c' → ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (-(∑ j, ∑ j', Kc x (Function.update (Function.update t c' w) c z) j j' •
                (ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
                  ExteriorAlgebra.ι ℂ
                    (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) +
              ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
                (E x X (Function.update (Function.update t c' w) c z)) -
              algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                  (E x X (Function.update (Function.update t c' w) c z)))) S)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DVf x c (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ Ω, ∀ c c' : Fin 2, c ≠ c' → ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S,
        HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DVf x c (Function.update t c' w)) S)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
            (DDVf x c c' t) S) (t c')) →
      ∀ x ∈ Ω, ∀ c c' : Fin 2, c ≠ c' → ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖iteratedFDeriv ℂ 2 (W x - fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u)) t
            ![Pi.single c 1, Pi.single c' 1]‖ ≤
          2 * ExteriorAlgebra.treeSumNorm
              (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
              hG (fun _ ↦ 1) (DDVf x c c' t) +
            2 * αG *
              ExteriorAlgebra.treeSumNorm
                (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
                hG (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c))
                (DVf x c t) *
              ExteriorAlgebra.treeRootNorm
                (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
                hG (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c'))
                (DVf x c' t) *
              Real.exp (-ϑ₀ * d c c') := by
  obtain ⟨𝒮, h𝒮, CL, -, γ₀, hγ₀, -, M₀, cδ, hcδ, -, H⟩ :=
    exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack.{0, 0} (ρ := 1)
      one_pos le_rfl (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨CP, γP, hCP, hγP, -, hP, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one 3 ⟨1, by norm_num⟩ (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈max M₀ 5⌉₊ := ⟨_, rfl⟩
  have hc5 : 5 ≤ c := by
    have h1 : (5 : ℝ) ≤ c := by rw [hc]; exact (le_max_right _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hcM : M₀ ≤ c := by
    rw [hc]; exact (le_max_left _ _).trans (Nat.le_ceil _)
  have hN0 : NeZero ((2 * c + 1) * 4) := ⟨by omega⟩
  have hTN : NeZero (3 ^ 1 * ((2 * c + 1) * 4)) := ⟨by omega⟩
  have hK4 : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hF1 : Fact (1 < (2 * c + 1) * 4) := ⟨by omega⟩
  obtain ⟨e₀, he₀, he₀1, -, -, hcond₀, -, -⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 ((2 * c + 1) * 4) (by norm_num) (μm := 1) one_pos h𝒮
  obtain ⟨hG, hhG⟩ : ∃ hG : ℝ, hG = 1 + √((1 : ℝ)⁻¹ + 1⁻¹) := ⟨_, rfl⟩
  obtain ⟨αG, hαG⟩ : ∃ αG : ℝ, αG = 2 * (1 : ℝ)⁻¹ + 4 * Real.exp 1 * (1 : ℝ)⁻¹ *
      (24 / (1 / (12 * Real.exp 1))) ^ 3 := ⟨_, rfl⟩
  -- the tree smallness at `K_pol = 1`, `ε_V = 1/56` and the frame's activity exponent, eventually
  -- in the charge (`treeSmall_eventually`)
  have hexp : Filter.Tendsto (fun eV : ℝ ↦ eV ^ (1 / 4 - 7 * (1 / 56 : ℝ))) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4 - 7 * (1 / 56))).tendsto 0
    rwa [Real.zero_rpow (by norm_num)] at this
  have hev := (treeSmall_eventually αG hG 1 1 (1 / 56) (by norm_num) (by norm_num)).and
    (nhdsWithin_le_nhds (hexp.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8))))
  obtain ⟨u, hu0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hu0' : (0 : ℝ) < u := hu0
  have hsc0 : (0 : ℝ) < 3 * (2 * c + 1) := by positivity
  obtain ⟨es, hes⟩ : ∃ es : ℝ, es = min e₀ (min (cδ ^ 2)
      (min (1 / (3 * (2 * c + 1))) (u / 2))) := ⟨_, rfl⟩
  have hes0 : 0 < es := by
    rw [hes]
    exact lt_min he₀ (lt_min (pow_pos hcδ 2) (lt_min (by positivity) (by positivity)))
  have hese₀ : es ≤ e₀ := by rw [hes]; exact min_le_left _ _
  have hesc : es ≤ cδ ^ 2 := by
    rw [hes]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hess : es ≤ 1 / (3 * (2 * c + 1)) := by
    rw [hes]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hesu : es < u := by
    have h1 : es ≤ u / 2 := by
      rw [hes]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hreg : αG * (4 * hG ^ 2 * 1 * es ^ (2 * (1 / 56 : ℝ)) +
      650 * 1 * es ^ (1 / 4 - 7 * (1 / 56 : ℝ))) ≤ 1 / 2 ∧
      es ^ (1 / 4 - 7 * (1 / 56 : ℝ)) ≤ 1 / 8 := hu ⟨hes0, hesu⟩
  have hes1 : es ≤ 1 := hese₀.trans he₀1
  have hesh : es ≤ 1 * √1 := by rw [Real.sqrt_one, one_mul]; exact hes1
  have hqe : |es| ≤ es := (abs_of_pos hes0).le
  have hcond : 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) *
      es ^ (2 * (1 / 2 : ℝ)) ≤ 1 / 2 := by
    have hg : (0 : ℝ) ≤ 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) := by norm_num
    have hr : es ^ (2 * (1 / 2 : ℝ)) ≤ e₀ ^ (2 * (1 / 2 : ℝ)) :=
      Real.rpow_le_rpow hes0.le hese₀ (by norm_num)
    calc 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) * es ^ (2 * (1 / 2 : ℝ)) ≤
          2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) * e₀ ^ (2 * (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg hg (by positivity))
      _ ≤ 1 / 2 := hcond₀
  have hsq : es ^ (1 - 1 / 2 : ℝ) ≤ cδ := by
    have h1 : es ^ (1 - 1 / 2 : ℝ) ≤ (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) :=
      Real.rpow_le_rpow hes0.le hesc (by norm_num)
    have h2 : (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) = cδ := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hcδ.le]
    rw [h2] at h1
    exact h1
  have hecδ : es ^ (1 - 1 / 2 : ℝ) ≤ 2 * cδ := by linarith
  have hes3 : es ^ (3 * (1 / 2 : ℝ)) ≤ cδ :=
    (Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by norm_num)).trans hsq
  have hes31 : es ^ (3 * (1 / 2 : ℝ)) ≤ es := by
    have h := Real.rpow_le_rpow_of_exponent_ge hes0 hes1
      (show (1 : ℝ) ≤ 3 * (1 / 2) by norm_num)
    rwa [Real.rpow_one] at h
  have h3sc : 3 * ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) * es ^ (3 * (1 / 2 : ℝ)) ≤
      ((3 ^ 1 : ℕ) : ℝ) := by
    have e1 : ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) := by push_cast; ring
    rw [e1, show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num]
    have h1 : es * (3 * (2 * c + 1)) ≤ 1 := (le_div_iff₀ hsc0).1 hess
    have h2 : 3 * (3 * (2 * (c : ℝ) + 1)) * es ^ (3 * (1 / 2 : ℝ)) ≤
        3 * (3 * (2 * (c : ℝ) + 1)) * es := mul_le_mul_of_nonneg_left hes31 (by positivity)
    linarith
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = terminalCalibConst CP γP 1 1 := ⟨_, rfl⟩
  have hY : 0 < es ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hes0 _
  have hX1 : (0 : ℝ) < 4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 + 1 := by positivity
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = es ^ (-(1 / 2 : ℝ)) /
      (4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hPd]; exact div_pos hY hX1
  have hs₄ : 4 * terminalCalibConst CP γP 1 1 * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 * P ≤
      es ^ (-(1 / 2 : ℝ)) := by
    rw [← hCc]
    have hN2 : 0 ≤ (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 * P := mul_nonneg (by positivity) hP0.le
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self Cc) hN2
    have h2 : 4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 * P ≤ es ^ (-(1 / 2 : ℝ)) := by
      rw [hPd, ← mul_div_assoc, div_le_iff₀ hX1]
      calc 4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 * es ^ (-(1 / 2 : ℝ)) =
            es ^ (-(1 / 2 : ℝ)) * (4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ es ^ (-(1 / 2 : ℝ)) * (4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hY.le
    linarith
  have hNK : 3 ^ 1 * (2 * c + 1) * 4 = 3 ^ 1 * ((2 * c + 1) * 4) := by ring
  have hdvd : 3 ^ 1 ∣ 3 ^ 1 * (2 * c + 1) := Dvd.intro _ rfl
  have hodd : Odd (3 ^ 1 * (2 * c + 1) / 3 ^ 1) := by
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨c, rfl⟩
  have hN3 : 3 * (3 ^ 1 * (2 * c + 1)) + 3 ^ 1 ≤ 3 ^ 1 * ((2 * c + 1) * 4) := by
    simp only [pow_one]
    omega
  have h4 : 4 * 3 ^ 1 < 3 ^ 1 * (2 * c + 1) := by
    simp only [pow_one]
    omega
  have hMw : M₀ * ((3 ^ 1 : ℕ) : ℝ) ≤ ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) := by
    rw [show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num,
      show ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) by push_cast; ring]
    linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  -- two marks with the copy `ĉ = 1`: the stop clause at `C_β = 6`, `e = 1`
  have hĉ : ∀ (t : Fin 2 → ℂ) (l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * ((2 * c + 1) * 4)))
      (Fin 3)), ((3 ^ 1 : ℕ) : ℝ) * ‖(∑ b, t b • (fun _ : LatticeLink
        (Fin 3 → ZMod (3 ^ 1 * ((2 * c + 1) * 4))) (Fin 3) ↦ ((1 : ℝ) : ℂ))) l‖ ≤
        ‖t‖ * (6 / 1) := by
    intro t l
    have e1 : (∑ b, t b • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * ((2 * c + 1) * 4)))
        (Fin 3) ↦ ((1 : ℝ) : ℂ))) l = t 0 + t 1 := by
      simp [Fin.sum_univ_two]
    rw [e1, show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num]
    have h0 : ‖t 0‖ ≤ ‖t‖ := norm_le_pi_norm t 0
    have h1 : ‖t 1‖ ≤ ‖t‖ := norm_le_pi_norm t 1
    have h2 := norm_add_le (t 0) (t 1)
    linarith
  obtain ⟨χ, hχ⟩ : ∃ χ : (Fin 3 → ZMod ((2 * c + 1) * 4)) → ℝ, χ = fun y ↦ ((y 0).val : ℝ) :=
    ⟨_, rfl⟩
  have hA : gradient (Pi.single · 1) χ ∈ terminalSmall (Fin 3) ((2 * c + 1) * 4) P := fun pl ↦ by
    change |LatticeGauge.Abelian.curl (Pi.single · 1) (gradient (Pi.single · 1) χ) pl| ≤ P
    rw [curl_gradient]
    simpa using hP0.le
  have hne : gradient (Pi.single · 1) χ ⟨0, 0⟩ ≠ gradient (Pi.single · 1) χ ⟨0, 1⟩ := by
    simp only [gradient_apply, LatticeLink.target, hχ]
    simp [ZMod.val_one]
  have hR : 0 < es ^ (3 * (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hes0 _
  have htx : es ^ (3 * (1 / 2 : ℝ)) / 7 < es ^ (3 * (1 / 2 : ℝ)) / (√1 * 6) := by
    rw [Real.sqrt_one, one_mul]
    exact div_lt_div_of_pos_left hR (by norm_num) (by norm_num)
  obtain ⟨ϑ₀, hϑ₀⟩ : ∃ ϑ₀ : ℝ, ϑ₀ = min (γ₀ / 2) (1 / (12 * Real.exp 1) / 2) := ⟨_, rfl⟩
  have hϑ₀0 : 0 < ϑ₀ := by rw [hϑ₀]; exact lt_min (by positivity) (by positivity)
  have hbp : (1 : ℝ) ≤ blockPenaltyCoeff ((3 : ℕ) : ℝ) 1 :=
    (blockPenaltyCoeff_one (by norm_num)).symm.le
  have hG0 : 0 ≤ hG := by rw [hhG]; positivity
  refine ⟨(2 * c + 1) * 4, hN0, hTN, 3 ^ 1 * (2 * c + 1), es, P, es ^ (3 * (1 / 2 : ℝ)) / 7, ϑ₀,
    hG, αG, hes0.ne', hP0, by positivity, hϑ₀0, hhG, hαG, hreg.2, hreg.1,
    gradient (Pi.single · 1) χ, hA, hne,
    fun hT αχ cθ Ω hΩ Hf hHf 𝒳 E h𝒳 Kc hKct dJ hdJd hQ dP d hdP0 hd0 eT W hWd ↦ ?_⟩
  subst hT
  obtain ⟨posL, hpos₁, hposs, hposl⟩ :=
    exists_activityLeg_positions 3 1 ((2 * c + 1) * 4) (3 ^ 1 * (2 * c + 1))
  exact H hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl ((2 * c + 1) * 4) rfl 1 1
    one_pos le_rfl le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK hdvd hodd hN3 h4 hMw es P αχ
    (Fin 2) (fun _ _ ↦ 1) 1 es 1 6 (1 / 2) (es ^ (3 * (1 / 2 : ℝ)) / 7) hes0 hes1
    one_pos (by norm_num) hesh (by norm_num) hqe hĉ hcond hP0.le hs₄ hecδ hes3 h3sc
    (by positivity) htx cθ Ω hΩ Hf hHf posL (fun a o ↦ by rw [siteCast_rfl]; exact hpos₁ a o)
    (fun r hr o ↦ by rw [siteCast_rfl]; exact hposs r hr o)
    (fun r hr ↦ by rw [siteCast_rfl, siteCast_rfl]; exact hposl r hr) Unit 𝒳 (fun _ _ ↦ ∅)
    (fun _ _ _ ↦ 0) (fun x _ X hX ↦ by simp [h𝒳 x] at hX) γ₀ ϑ₀ (6 * CL * (24 / γ₀) ^ 3) hγ₀
    le_rfl hϑ₀0.le (by rw [hϑ₀]; exact min_le_left _ _) le_rfl E Kc dJ (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) hG 1 1 es (1 / 56) 1 hG0 zero_le_one hes0 (fun x _ X hX ↦ by simp [h𝒳 x] at hX)
    (fun x _ t _ X hX ↦ by simp [h𝒳 x] at hX)
    (fun x _ j ↦ by rw [hdJd]; exact ZMod.torusSupDist_self _)
    (fun x _ X hX ↦ by simp [h𝒳 x] at hX) (fun x _ X hX ↦ by simp [h𝒳 x] at hX)
    (fun x _ X hX ↦ by simp [h𝒳 x] at hX) (fun x _ j ↦ by simp [h𝒳 x]) hQ 1 one_pos hbp
    (by rw [hϑ₀]; exact min_le_right _ _) hhG αG hαG hreg.1 hKct
    (fun x _ X hX ↦ by simp [h𝒳 x] at hX) (fun x _ j j' ↦ le_of_eq (by rw [hdJd])) dP
    (fun _ _ _ ↦ 0) d (fun x _ c j ↦ by rw [hdP0]; simp) (fun x _ c c' _ y y' ↦ by
      rw [hd0]; positivity) eT W hWd

/-- info:
'AbelianGauge.not_supplierFloor_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_supplierFloor_le_one

/-- info:
'AbelianGauge.le_kernelConst_one_of_supplierFloor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_kernelConst_one_of_supplierFloor

/-- info:
'AbelianGauge.le_kernelConst_one_of_supplierFloor_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_kernelConst_one_of_supplierFloor_witness

end AbelianGauge

/-- info:
'AbelianGauge.exists_differentiableOn_repr_stopLegMap_chamberPhotonField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_differentiableOn_repr_stopLegMap_chamberPhotonField

/-- info:
'AbelianGauge.exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le

/-- info:
'AbelianGauge.referenceTail_hDV_hdDV_of_differentiableOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hDV_hdDV_of_differentiableOn

/-- info:
'AbelianGauge.referenceTail_hDV_hdDV_of_differentiableOn_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hDV_hdDV_of_differentiableOn_witness

/-- info:
'AbelianGauge.analyticOnNhd_and_treeMixed_chamberRealBase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_and_treeMixed_chamberRealBase

/-- info:
'AbelianGauge.exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField

/-- info:
'AbelianGauge.exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_witness

/-- info:
'AbelianGauge.exists_differentiableOn_barredRows_coarseOperatorC_sub_chamberPhotonField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_differentiableOn_barredRows_coarseOperatorC_sub_chamberPhotonField

/-- info:
'AbelianGauge.exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceTail_hW_hmixed_treeLog_chamberPhotonField_joinedPack

/-- info:
'AbelianGauge.exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness

/-- info:
'AbelianGauge.pathCondition_of_nonempty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.pathCondition_of_nonempty

/-- info:
'AbelianGauge.pathCondition_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.pathCondition_witness

/-- info:
'AbelianGauge.treeSmall_eventually'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.treeSmall_eventually

/-- info:
'AbelianGauge.inv_pow_three_le_stopMass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.inv_pow_three_le_stopMass

/-- info:
'AbelianGauge.inv_pow_three_le_stopMass_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.inv_pow_three_le_stopMass_witness

/-- info:
'AbelianGauge.stopCharge_le_mul_sqrt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopCharge_le_mul_sqrt

/-- info:
'AbelianGauge.stopCharge_le_mul_sqrt_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopCharge_le_mul_sqrt_witness
