/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLegMarkRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegChainPremises
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegSeparation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegLocality

/-!
# The mixed derivative of the leg substitution along two marks at the photon base of the stop

QED3.tex 31a47c5, prop:interacting-local-insertions, eq:interacting-leg-mixed (l.17498-17503,
barred and unbarred legs l.17506; proof l.17543-17551, l.17645-17660) at the complex connection
`B = H_k^ph(A + c) + 𝒞(t) + A_χ` of the stop (eq:terminal-common-gauge l.14871-14875, the marks
l.17919-17935).

* `AbelianGauge.exists_referenceTail_hmajM_stopLegMap_chamberPhotonField`: the premise `B_hmajM`
  of the reference frame at every field of the stop, for any `t_c`-derivative `gF` of the leg
  substitution near `t_{c'}` and any `t_{c'}`-derivative `GF` of it (the premises `B_hF`, `B_hG'`
  of the frame), when the sets `P_c⁺`, `P_{c'}⁺` of two marks are disjoint.
* `AbelianGauge.exists_referenceTail_hmajM_stopLegMap_chamberPhotonField_witness`: all its
  hypotheses together at a non-constant field, a positive curvature bound and two marks with
  nonzero copies and disjoint sets, with the derivatives `gF`, `GF` of
  `exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`; `..._witness_pos`: the
  same with the positions of `exists_activityLeg_positions` inside.
* `AbelianGauge.disjoint_of_frameSeparation`: the disjointness of the sets from the frame's
  separation premises; `..._witness`.

## References

* QED3.tex 31a47c5: l.14864-14877, l.17394-17447, l.17488-17508, l.17543-17551, l.17610-17660,
  l.17919-17935.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction Filter Topology
open scoped NNReal

universe u

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: as `exists_referenceTail_hmaj_stopLegMap_chamberPhotonField`
(the constants existential after `ρ` and `α`, not the calibrated `C^F`, `γ^F`; the kernel clause of
the photon constants a hypothesis; the fourth stop condition with `≤`; the charge ceilings
`e_*^{1-ε} ≤ 2 c_δ`, `e_*^{3ε} ≤ c_δ`, `12 s_c e_*^{3ε} ≤ L^k`; for a spinor row and a short pair
the two positions are one block; `|ĉ_c| ≤ M_c` with `ε_c, ε_{c'} ≥ L^k |q| M_c`; the sets `P_c⁺`
contain the unit blocks within `s_c + L^k` fine units of the support of `ĉ_c`; the Hölder window
is the carrier's window; the leg positions are hypotheses); the separation of two marks is the
disjointness of their sets `P_c⁺`, `P_{c'}⁺`, STRONGER than the print's `d(P_B, P_{B'}) ≥ M + 2`
(l.17481, l.17505): the enlarged sets reach `M + 1` blocks beyond `P_B`, so their disjointness
needs `d(P_B, P_{B'}) ≥ 2M + 3`; at the frame it follows from the frame's premises `B_hd₀`,
`B_hd₀sep`, `B_hsep` (`6M + 8 ≤ d_sep`) and `M ≥ 0` (`disjoint_of_frameSeparation`), with the
instance fact `d_Y(z, z) = 0` (`ZMod.torusSupDist_self` at the frame's `d_Y = torusSupDist`), which
is not a frame premise.
**The mixed derivative line of eq:interacting-leg-mixed for the stop's leg substitution: the
premise `B_hmajM` of the reference frame** (QED3.tex 31a47c5 prop:interacting-local-insertions
l.17498-17503, barred and unbarred legs l.17506, proof l.17543-17551 and l.17645-17660; the base
of eq:terminal-common-gauge l.14871-14875; the radius `t_x < t_x^+ = e_*^{3ε}/(√h C_β)`,
l.17919-17935): on the torus `(ℤ/L^k N')³`, for a set `Ω` of fields `x = (θ, A)` with
`|curl A| ≤ P`, every map `c_θ`, the substitution
`Hf x t = pairMap (ev(H_k(B), δ_{α, B})) (ev(H̄_k(B), δ_{α, -B}))` at
`B = H_k^ph(A + c_θ(θ)) + 𝒞(t) + A_χ`, any `t_c`-derivatives `gF` of it near `t_{c'}` (the premise
`B_hF` of the frame), any `t_{c'}`-derivatives `GF` of `gF` (the premise `B_hG'`), positions
`pos` of the activity legs and sets `P_c⁺` of the marks, pairwise disjoint: for every `x ∈ Ω`, two
marks `c ≠ c'`, `|t_b| ≤ t_x`, generator `i` and coarse block `y'`, the row of `GF x c c' t`
summed over `y'` is at most
`C_H² ε_c ε_{c'} ∑_o ∑_{z ∈ P_c⁺, z' ∈ P_{c'}⁺} (e^{-γ d(pos_o, z)} e^{-γ d(z, z')} e^{-γ d(z', y')}
+ e^{-γ d(pos_o, z')} e^{-γ d(z', z)} e^{-γ d(z, y')})` for every `C_H ≥ 203 M C_D²` (`M ≥ 1`,
`s_c ≤ M L^k`) and `0 ≤ γ ≤ γ₀`: `B_hmajM` in the frame's text. Proof:
`sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd` at the
unbarred datum (`γ` at `B`) and the barred datum (`-γᵀ` at `-B`), with the inputs of
`exists_terminalInputs_legData_chamberPhotonField`, the fine data along each mark
(`exists_hasDerivAt_fineMaps_and_insertion_le_of_mark`, near `t_{c'}` for the `t_c`-derivatives),
the transports (`norm_transportDeriv_le_and_norm_pairTransport_le`), and the vanishing of the mixed
derivatives of the data (`hasDerivAt_terminalFineMapsDeriv_blockMaps_and_phases_of_dist` with the
locality in the marks of `PolymerInteractionLegLocality`: an entry, a phase or a transport that
reads a mark reads it on links whose blocks lie in that mark's set, and the two sets are disjoint).
-/
theorem exists_referenceTail_hmajM_stopLegMap_chamberPhotonField {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ CD : ℝ, 1 ≤ CD ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ,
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
      ∀ (q P : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (σ : Type u) [Fintype σ]
        [DecidableEq σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (e es h Cβ ε tx : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N' : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → es ^ (3 * ε) ≤ cδ →
      12 * (sc : ℝ) * es ^ (3 * ε) ≤ ((L ^ k : ℕ) : ℝ) → tx < es ^ (3 * ε) / (√h * Cβ) →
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
      ∀ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update (Function.update t c' w) c z)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          (t c)) →
      ∀ (GF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ → σ → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ i j,
        HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (GF x c c' t
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          (t c')) →
      ∀ Mc : ℝ, (∀ c l, |ĉ c l| ≤ Mc) →
      ∀ (Pz : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ →
        Finset (Fin 3 → ZMod N')),
      (∀ x ∈ Ω, ∀ c l, ĉ c l ≠ 0 → ∀ z', L ^ k * ZMod.torusSupDist
        (torusBlockIndex (L ^ k) N' (siteCast hT l.site)) z' ≤ sc + L ^ k → z' ∈ Pz x c) →
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → Disjoint (Pz x c) (Pz x c')) →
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
      ∀ M CH εc εc' γr : ℝ, 1 ≤ M → (sc : ℝ) ≤ M * (L : ℝ) ^ k → 203 * M * CD ^ 2 ≤ CH →
      (L : ℝ) ^ k * |q| * Mc ≤ εc → (L : ℝ) ^ k * |q| * Mc ≤ εc' → 0 ≤ γr → γr ≤ γ₀ →
      ∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ∀ (i : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
      ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (GF x c c' t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        CH ^ 2 * εc * εc' * ∑ o, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c',
          (Real.exp (-(γr * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
              Real.exp (-(γr * (ZMod.torusSupDist z z' : ℝ))) *
              Real.exp (-(γr * (ZMod.torusSupDist z' y' : ℝ))) +
            Real.exp (-(γr * (ZMod.torusSupDist (posL (ofLex i).1 o) z' : ℝ))) *
              Real.exp (-(γr * (ZMod.torusSupDist z' z : ℝ))) *
              Real.exp (-(γr * (ZMod.torusSupDist z y' : ℝ)))) := by
  obtain ⟨𝒮, h𝒮, CD, hCD, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, H⟩ :=
      exists_terminalInputs_legData_chamberPhotonField.{u} hρ hρ1 hα0 hα1
  refine ⟨𝒮, h𝒮, CD, hCD, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, fun {CP γP} hCP hγP hP CF γF L _ hLo hL1
      k hk N' _ T _ hT μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q P αχ σ _ _ ĉ e es h Cβ ε
      tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ hes3 h12 htx cθ Ω hΩ Hf hHf gF hgF GF
      hGF Mc hMc Pz hPz hPzd posL hpos₁ hposs hposl M CH εc εc' γr hM1 hMsc hCH hεc hεc' hγr0 hγr x
      hx c c' hcc t ht i y' ↦ ?_⟩
  subst hT
  simp only [siteCast_rfl] at hpos₁ hposs hposl hPz hHf
  classical
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hLkn : ((L ^ k : ℕ) : ℝ) = (L : ℝ) ^ k := Nat.cast_pow L k
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb0 : 0 ≤ blockPenaltyCoeff (L : ℝ) k := (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1'.le)).trans
      (sub_le_blockPenaltyCoeff hL1' hk)
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have hMc0 : 0 ≤ Mc := (abs_nonneg _).trans (hMc c ⟨0, 0⟩)
  have hε0 : 0 ≤ (L : ℝ) ^ k * |q| * Mc := mul_nonneg (mul_nonneg (by positivity) (abs_nonneg q))
      hMc0
  have hsc1 : 1 ≤ sc := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h4)
  -- the field of the marks, affine along every mark
  obtain ⟨A0, hA0⟩ : ∃ A0 : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ, A0 =
      chamberPhotonField L k N' rfl (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1
      l.dir) + chamberSeamField (L ^ k * N') αχ := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : (σ → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ, ∀ u, Bf u
      = fun l ↦ A0 l + ∑ b, u b * (ĉ b l : ℂ) := ⟨_, fun _ ↦ rfl⟩
  have hfield : ∀ u : σ → ℂ, chamberPhotonField L k N' rfl (x.2 + fun l : LatticeLink (Fin 3 → ZMod
      N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ b, u b • (fun l ↦ (ĉ b l : ℂ)) + chamberSeamField (L ^ k * N')
      αχ = Bf u := fun u ↦ by
    rw [hBf, hA0]
    funext l
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨B0, hB0⟩ : ∃ B0 : (σ → ℂ) → σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ, ∀ t'
      b, B0 t' b = Bf (Function.update t' b 0) := ⟨_, fun _ _ ↦ rfl⟩
  have hline : ∀ (t' : σ → ℂ) (b : σ) (w : ℂ), Bf (Function.update t' b w) = w • (fun l ↦ (ĉ b l :
      ℂ)) + B0 t' b := by
    intro t' b w
    rw [hB0, hBf, hBf]
    funext l
    have hsum : ∑ b' ∈ univ.erase b, Function.update t' b w b' * (ĉ b' l : ℂ) = ∑ b' ∈ univ.erase b,
        Function.update t' b 0 b' * (ĉ b' l : ℂ) :=
      Finset.sum_congr rfl fun b' hb' ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb'), Function.update_of_ne
            (Finset.ne_of_mem_erase hb')]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_univ
        b), Function.update_self, Function.update_self, hsum]
    ring
  have hlineN : ∀ (t' : σ → ℂ) (b : σ) (w : ℂ), -Bf (Function.update t' b w) = w • (fun l ↦ ((-ĉ b l
      : ℝ) : ℂ)) + -B0 t' b := fun t' b w ↦ by
    rw [hline t' b w]
    funext l
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg]
    ring
  have hBfN : ∀ u, -Bf u = fun l ↦ (-A0) l + ∑ b, u b * -(ĉ b l : ℂ) := fun u ↦ by
    rw [hBf]
    funext l
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  have hBt : ∀ b, Bf t = t b • (fun l ↦ (ĉ b l : ℂ)) + B0 t b := fun b ↦ by
    rw [← hline t b (t b), Function.update_eq_self]
  have hBtN : ∀ b, -Bf t = t b • (fun l ↦ ((-ĉ b l : ℝ) : ℂ)) + -B0 t b := fun b ↦ by
    rw [← hlineN t b (t b), Function.update_eq_self]
  -- the polydisc of the marks
  have hreal : ∀ l, (A0 l).im = 0 := fun l ↦ by
    rw [hA0]
    simp [chamberPhotonField, chamberSeamField]
  have hpd : ∀ t' ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)), (∀ l,
      |(Bf t' l).im| ≤ (‖t'‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) ∧ |q| * ‖t'‖ * (Cβ / e) ≤ es ^ (3 *
      ε) := by
    intro t' ht'
    obtain ⟨him, hqt, -⟩ := abs_im_le_and_norm_chamberSitePhase_le_of_mem_polydisc hLo k N' ĉ hes0
        hh hCβ hesh hqe hĉ (hes3.trans hcδ4) t' ht' A0 hreal
    refine ⟨fun l ↦ ?_, hqt⟩
    have e1 : Bf t' l = (A0 + ∑ b, t' b • (fun l ↦ (ĉ b l : ℂ))) l := by
      rw [hBf]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [e1]
    exact him l
  have hθ0 : ∀ t' : σ → ℂ, 0 ≤ ‖t'‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ) := fun t' ↦ div_nonneg
      (mul_nonneg (norm_nonneg t') (div_pos hCβ he).le) hLk.le
  have hθ3 : ∀ t' ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)), (L : ℝ)
      ^ k * (|q| * (‖t'‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) ≤ 1 / 4 := fun t' ht' ↦ by
    have e1 : (L : ℝ) ^ k * (|q| * (‖t'‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) = |q| * ‖t'‖ * (Cβ /
        e) := by
      rw [hLkn]
      field_simp
    rw [e1]
    exact (hpd t' ht').2.trans (hes3.trans hcδ4)
  have hB2 : ∀ t' ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)), ∀ b l,
      |((t' b • (fun l ↦ (ĉ b l : ℂ)) + B0 t' b) l).im| ≤ (‖t'‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ)) :=
      fun t' ht' b l ↦ by
    rw [← hline t' b (t' b), Function.update_eq_self]
    exact (hpd t' ht').1 l
  have hB2N : ∀ t' ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)), ∀ b l,
      |((t' b • (fun l ↦ ((-ĉ b l : ℝ) : ℂ)) + -B0 t' b) l).im| ≤ (‖t'‖ * (Cβ / e) / ((L ^ k : ℕ) :
      ℝ)) := fun t' ht' b l ↦ by
    rw [← hlineN t' b (t' b), Function.update_eq_self, Pi.neg_apply, Complex.neg_im, abs_neg]
    exact (hpd t' ht').1 l
  have hB3 : ∀ t' ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)), ∀ b l,
      |q * ((t' b • (fun l ↦ (ĉ b l : ℂ)) + B0 t' b) l).im| ≤ |q| * (‖t'‖ * (Cβ / e) / ((L ^ k : ℕ)
      : ℝ)) := fun t' ht' b l ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB2 t' ht' b l) (abs_nonneg q)
  have hB3N : ∀ t' ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)), ∀ b l,
      |q * ((t' b • (fun l ↦ ((-ĉ b l : ℝ) : ℂ)) + -B0 t' b) l).im| ≤ |q| * (‖t'‖ * (Cβ / e) / ((L ^
      k : ℕ) : ℝ)) := fun t' ht' b l ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB2N t' ht' b l) (abs_nonneg q)
  have ht' : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) := fun b _ ↦
      mem_ball_zero_iff.2 ((ht b).trans_lt htx)
  have hnear : ∀ᶠ w in 𝓝 (t c'), Function.update t c' w ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 :
      ℂ) (es ^ (3 * ε) / (√h * Cβ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ((ht c').trans_lt htx))] with w
        hw
    intro b _
    by_cases hb : b = c'
    · rw [hb, Function.update_self]
      exact hw
    · rw [Function.update_of_ne hb]
      exact mem_ball_zero_iff.2 ((ht b).trans_lt htx)
  have hqt : |q| * ‖t‖ * (Cβ / e) ≤ es ^ (3 * ε) := (hpd t ht').2
  have hq3 : |q| * (3 * sc * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) ≤ 1 / 4 := by
    have e1 : |q| * (3 * sc * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) = 3 * sc * (|q| * ‖t‖ * (Cβ /
        e)) / ((L ^ k : ℕ) : ℝ) := by ring
    rw [e1, div_le_iff₀ hLk]
    have h1 := mul_le_mul_of_nonneg_left hqt (by positivity : (0 : ℝ) ≤ 3 * sc)
    linarith
  -- the hop rows of both spin families
  have hhop : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a', ‖bondHopping chamberGamma (![6,
      6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) a a'‖ ≤ 3 * (ρ + 1) := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma) (fun μ a ↦
        (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ.le]
  have hhopN : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a', ‖bondHopping (fun ν ↦
      -(chamberGamma ν)ᵀ) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) a a'‖ ≤ 3 * (ρ + 1)
      := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := fun ν ↦ -(chamberGamma ν)ᵀ) (fun μ a ↦
        (sum_norm_neg_transpose_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ.le]
  -- the ends of the support links of a mark lie in its set
  have hPS : ∀ b l, ĉ b l ≠ 0 → torusBlockIndex (L ^ k) N' l.site ∈ Pz x b ∧ torusBlockIndex (L ^ k)
      N' (l.site + Pi.single l.dir 1) ∈ Pz x b := fun b l hl ↦ by
    refine ⟨hPz x hx b l hl _ ?_, hPz x hx b l hl _ ?_⟩
    · rw [ZMod.torusSupDist_self, mul_zero]
      exact Nat.zero_le _
    · refine (EuclideanSpace.mul_torusSupDist_torusCoarse_le (a := L ^ k) (R := N') l.site (l.site +
        Pi.single l.dir 1)).trans (Nat.add_le_add_right ?_ _)
      exact (torusSupDist_le_one_of_faceNeighbour ⟨l.dir, Or.inl rfl⟩).trans hsc1
  have hPSN : ∀ b l, -ĉ b l ≠ 0 → torusBlockIndex (L ^ k) N' l.site ∈ Pz x b ∧ torusBlockIndex (L ^
      k) N' (l.site + Pi.single l.dir 1) ∈ Pz x b := fun b l hl ↦ hPS b l fun h0 ↦ hl
      (by rw [h0, neg_zero])
  -- the inputs at `B`
  obtain ⟨hFt, hFbt, hS, hSb, hH, hHb, hδS, hδSb⟩ := H hCP hγP hP CF γF L hLo hL1 k hk N' μ μm hμm0
      hμm hμ1 sc K' hNK hdvd hodd hN3 h4 hM q P σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ
      hcond hP0 hs₄ hecδ hes3 (cθ x.1) αχ x.2 (hΩ x hx) t ht' (Bf t) (hfield t).symm
  -- the fine data at `t` along both marks
  obtain ⟨Rc, Ac, A'c, hRc, hAc, hA'c, hFBc, hQ'Bc⟩ :=
      exists_hasDerivAt_fineMaps_and_insertion_le_of_mark hLo k N' chamberGamma hρ.le hρ1 μ hb0 hb1
      hhop q (ĉ c) (hMc c) (hPS c) (B0 t c) (t c) (mul_nonneg (abs_nonneg q) (hθ0 t)) (hB3 t ht' c)
      (hθ3 t ht')
  obtain ⟨R₂, A₂, A'₂, hR₂0, hA₂0, hA'₂0, hFBc2, hQ'Bc2⟩ :=
      exists_hasDerivAt_fineMaps_and_insertion_le_of_mark hLo k N' chamberGamma hρ.le hρ1 μ hb0 hb1
      hhop q (ĉ c') (hMc c') (hPS c') (B0 t c') (t c') (mul_nonneg (abs_nonneg q) (hθ0 t)) (hB3 t
      ht' c') (hθ3 t ht')
  obtain ⟨Rbc, Abc, A'bc, hRbc, hAbc, hA'bc, hFBbc, hQ'Bbc⟩ :=
      exists_hasDerivAt_fineMaps_and_insertion_le_of_mark hLo k N' (fun ν ↦ -(chamberGamma ν)ᵀ)
      hρ.le hρ1 μ hb0 hb1 hhopN q (fun l ↦ -ĉ c l) (fun l ↦ by rw [abs_neg]; exact hMc c l) (hPSN c)
      (-B0 t c) (t c) (mul_nonneg (abs_nonneg q) (hθ0 t)) (hB3N t ht' c) (hθ3 t ht')
  obtain ⟨Rb₂, Ab₂, A'b₂, hRb₂0, hAb₂0, hA'b₂0, hFBbc2, hQ'Bbc2⟩ :=
      exists_hasDerivAt_fineMaps_and_insertion_le_of_mark hLo k N' (fun ν ↦ -(chamberGamma ν)ᵀ)
      hρ.le hρ1 μ hb0 hb1 hhopN q (fun l ↦ -ĉ c' l) (fun l ↦ by rw [abs_neg]; exact hMc c' l) (hPSN
      c') (-B0 t c') (t c') (mul_nonneg (abs_nonneg q) (hθ0 t)) (hB3N t ht' c') (hθ3 t ht')
  -- the transports at `t` along both marks
  obtain ⟨hU1s, hUl, hU1l⟩ := norm_transportDeriv_le_and_norm_pairTransport_le k N' hα0 hα1.le (ĉ c)
      (hMc c) (P' := Pz x c) (fun l hl z' hz' ↦ hPz x hx c l hl z' hz') (B0 t c) (t c) (hθ0 t) (hB2
      t ht' c) hq3 hMsc
  obtain ⟨hU2s, -, hU2l⟩ := norm_transportDeriv_le_and_norm_pairTransport_le k N' hα0 hα1.le (ĉ c')
      (hMc c') (P' := Pz x c') (fun l hl z' hz' ↦ hPz x hx c' l hl z' hz') (B0 t c') (t c') (hθ0 t)
      (hB2 t ht' c') hq3 hMsc
  obtain ⟨hUb1s, hUbl, hUb1l⟩ := norm_transportDeriv_le_and_norm_pairTransport_le k N' hα0 hα1.le
      (fun l ↦ -ĉ c l) (fun l ↦ by rw [abs_neg]; exact hMc c l) (P' := Pz x c) (fun l hl z' hz' ↦
      hPz x hx c l (fun h0 ↦ hl (by rw [h0, neg_zero])) z' hz') (-B0 t c) (t c) (hθ0 t) (hB2N t ht'
      c) hq3 hMsc
  obtain ⟨hUb2s, -, hUb2l⟩ := norm_transportDeriv_le_and_norm_pairTransport_le k N' hα0 hα1.le (fun
      l ↦ -ĉ c' l) (fun l ↦ by rw [abs_neg]; exact hMc c' l) (P' := Pz x c') (fun l hl z' hz' ↦ hPz
      x hx c' l (fun h0 ↦ hl (by rw [h0, neg_zero])) z' hz') (-B0 t c') (t c') (hθ0 t) (hB2N t ht'
      c') hq3 hMsc
  -- the `t_c`-derivatives of the data near `t_{c'}`
  have hent : ∀ {m n : Type} [Fintype m] [Fintype n] {F : ℂ → Matrix m n ℂ} {M : Matrix m n ℂ} {z :
      ℂ}, HasDerivAt F M z → (fun i j ↦ deriv (fun w ↦ F w i j) z : Matrix m n ℂ) = M := fun h ↦
      Matrix.ext fun i j ↦ (hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j).deriv
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℂ → Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2
      ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ, ∀ w, R₁ w
      = (fun i j ↦ deriv (fun z ↦ (((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC
      (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (Bf
      (Function.update (Function.update t c' w) c z))) i + (μ : ℂ) • 1 : Matrix (((Fin 3 → ZMod (L ^
      k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm
      (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ) i j) (t c) : Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm
      (Fin 3)) × (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin
      2)) ℂ) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℂ → Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k
      * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ, ∀ w, A₁ w = (fun i j ↦ deriv (fun z ↦
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm
      (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun y ↦ chamberSitePhase L k q (Bf
      (Function.update (Function.update t c' w) c z)) y.1) : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕
      Fin 2)) (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ) i j) (t c) :
      Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin
      3)) × (Fin 2 ⊕ Fin 2)) ℂ) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨A'₁, hA'₁⟩ : ∃ A'₁ : ℂ → Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin
      2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ, ∀ w, A'₁ w = (fun i j ↦ deriv (fun z ↦
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin
      3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun y ↦ chamberSitePhase L k q (Bf (Function.update
      (Function.update t c' w) c z)) y.1) : Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin
      3)) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ) i j) (t c) : Matrix (((Fin 3 →
      ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin
      2)) ℂ) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Rb₁, hRb₁⟩ : ∃ Rb₁ : ℂ → Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin
      2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ, ∀ w, Rb₁
      w = (fun i j ↦ deriv (fun z ↦ (((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC
      (ZMod.torusCast (L ^ k * N')) (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ
      (linkPhaseC q (-Bf (Function.update (Function.update t c' w) c z))) i + (μ : ℂ) • 1 : Matrix
      (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k
      * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ) i j) (t c) : Matrix (((Fin 3 → ZMod (L ^ k
      * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm
      (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Ab₁, hAb₁⟩ : ∃ Ab₁ : ℂ → Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^
      k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ, ∀ w, Ab₁ w = (fun i j ↦ deriv (fun z ↦
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm
      (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun y ↦ chamberSitePhase L k q (-Bf
      (Function.update (Function.update t c' w) c z)) y.1) : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕
      Fin 2)) (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ) i j) (t c) :
      Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin
      3)) × (Fin 2 ⊕ Fin 2)) ℂ) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨A'b₁, hA'b₁⟩ : ∃ A'b₁ : ℂ → Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ, ∀ w, A'b₁ w = (fun i j ↦ deriv (fun
      z ↦ (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm
      (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun y ↦ chamberSitePhase L k q (-Bf
      (Function.update (Function.update t c' w) c z)) y.1) : Matrix (((Fin 3 → ZMod (L ^ k * N')) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ) i j) (t c) :
      Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod
      N') × (Fin 2 ⊕ Fin 2)) ℂ) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨U₁, hU₁⟩ : ∃ U₁ : ℂ → HolderPair (L ^ k * N') sc → ℂ, ∀ w (y : HolderPair (L ^ k * N')
      sc), U₁ w y = Complex.I * q * (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) y.1.1.1
      (torusOffset y.1.1.1 y.1.2.1)).complexExtend (fun l ↦ (ĉ c l : ℂ)) * pairTransport q (t c •
      (fun l ↦ (ĉ c l : ℂ)) + B0 (Function.update t c' w) c) y.1.1.1 y.1.2.1 := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨Ub₁, hUb₁⟩ : ∃ Ub₁ : ℂ → HolderPair (L ^ k * N') sc → ℂ, ∀ w (y : HolderPair (L ^ k * N')
      sc), Ub₁ w y = Complex.I * q * (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) y.1.1.1
      (torusOffset y.1.1.1 y.1.2.1)).complexExtend (fun l ↦ ((-ĉ c l : ℝ) : ℂ)) * pairTransport q (t
      c • (fun l ↦ ((-ĉ c l : ℝ) : ℂ)) + -B0 (Function.update t c' w) c) y.1.1.1 y.1.2.1 := ⟨_, fun
      _ _ ↦ rfl⟩
  have hev : ∀ᶠ w in 𝓝 (t c'), HasDerivAt (fun z ↦ ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i,
      bondDifferenceC (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (linkPhaseC q (Bf (Function.update (Function.update t c' w) c z))) i + (μ : ℂ) • 1) (R₁ w) (t
      c) ∧ HasDerivAt (fun z ↦ blockAverageUnits (s := Fin 2 ⊕ Fin 2) (fun y : ((Fin 3 → ZMod (L ^ k
      * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun y ↦ chamberSitePhase L k q
      (Bf (Function.update (Function.update t c' w) c z)) y.1)) (A₁ w) (t c) ∧ HasDerivAt (fun z ↦
      blockLiftUnits (s := Fin 2 ⊕ Fin 2) (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin
      3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun y ↦ chamberSitePhase L k q (Bf (Function.update
      (Function.update t c' w) c z)) y.1)) (A'₁ w) (t c) ∧ HasDerivAt (fun z ↦ ((((L ^ k : ℕ) : ℝ)⁻¹
      : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC (ZMod.torusCast (L ^ k * N')) (fun ν ↦ -(chamberGamma ν)ᵀ)
      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (-Bf (Function.update (Function.update t c' w) c z)))
      i + (μ : ℂ) • 1) (Rb₁ w) (t c) ∧ HasDerivAt (fun z ↦ blockAverageUnits (s := Fin 2 ⊕ Fin 2)
      (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1)
      (fun y ↦ chamberSitePhase L k q (-Bf (Function.update (Function.update t c' w) c z)) y.1))
      (Ab₁ w) (t c) ∧ HasDerivAt (fun z ↦ blockLiftUnits (s := Fin 2 ⊕ Fin 2) (fun y : ((Fin 3 →
      ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun y ↦
      chamberSitePhase L k q (-Bf (Function.update (Function.update t c' w) c z)) y.1)) (A'b₁ w) (t
      c) := by
    filter_upwards [hnear] with w hw
    have hwc : Function.update t c' w c = t c := Function.update_of_ne hcc _ _
    have hB3w := hB3 _ hw c
    have hB3Nw := hB3N _ hw c
    rw [hwc] at hB3w hB3Nw
    obtain ⟨R', A', A'', hR', hA', hA'', -, -⟩ :=
        exists_hasDerivAt_fineMaps_and_insertion_le_of_mark hLo k N' chamberGamma hρ.le hρ1 μ hb0
        hb1 hhop q (ĉ c) (hMc c) (hPS c) (B0 (Function.update t c' w) c) (t c) (mul_nonneg
        (abs_nonneg q) (hθ0 _)) hB3w (hθ3 _ hw)
    obtain ⟨Rb', Ab', A'b', hRb', hAb', hA'b', -, -⟩ :=
        exists_hasDerivAt_fineMaps_and_insertion_le_of_mark hLo k N' (fun ν ↦ -(chamberGamma ν)ᵀ)
        hρ.le hρ1 μ hb0 hb1 hhopN q (fun l ↦ -ĉ c l) (fun l ↦ by rw [abs_neg]; exact hMc c l) (hPSN
        c) (-B0 (Function.update t c' w) c) (t c) (mul_nonneg (abs_nonneg q) (hθ0 _)) hB3Nw (hθ3 _
        hw)
    rw [hR₁, hA₁, hA'₁, hRb₁, hAb₁, hA'b₁]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hline]
      rw [hent hR']
      exact hR'
    · simp only [hline]
      rw [hent hA']
      exact hA'
    · simp only [hline]
      rw [hent hA'']
      exact hA''
    · simp only [hlineN]
      rw [hent hRb']
      exact hRb'
    · simp only [hlineN]
      rw [hent hAb']
      exact hAb'
    · simp only [hlineN]
      rw [hent hA'b']
      exact hA'b'
  have eR₁ : R₁ (t c') = Rc := by
    rw [hR₁, Function.update_eq_self]
    simp only [hline]
    exact hent hRc
  have eA₁ : A₁ (t c') = Ac := by
    rw [hA₁, Function.update_eq_self]
    simp only [hline]
    exact hent hAc
  have eA'₁ : A'₁ (t c') = A'c := by
    rw [hA'₁, Function.update_eq_self]
    simp only [hline]
    exact hent hA'c
  have eRb₁ : Rb₁ (t c') = Rbc := by
    rw [hRb₁, Function.update_eq_self]
    simp only [hlineN]
    exact hent hRbc
  have eAb₁ : Ab₁ (t c') = Abc := by
    rw [hAb₁, Function.update_eq_self]
    simp only [hlineN]
    exact hent hAbc
  have eA'b₁ : A'b₁ (t c') = A'bc := by
    rw [hA'b₁, Function.update_eq_self]
    simp only [hlineN]
    exact hent hA'bc
  have hU₁ev : ∀ᶠ w in 𝓝 (t c'), ∀ y : HolderPair (L ^ k * N') sc, HasDerivAt (fun z ↦ pairTransport
      q (Bf (Function.update (Function.update t c' w) c z)) y.1.1.1 y.1.2.1) (U₁ w y) (t c) :=
      Filter.Eventually.of_forall fun w y ↦ by
    rw [hU₁]
    simp only [hline]
    exact Extraction.hasDerivAt_pairTransport_smul_add q _ _ y.1.1.1 y.1.2.1 (t c)
  have hUb₁ev : ∀ᶠ w in 𝓝 (t c'), ∀ y : HolderPair (L ^ k * N') sc, HasDerivAt (fun z ↦
      pairTransport q (-Bf (Function.update (Function.update t c' w) c z)) y.1.1.1 y.1.2.1) (Ub₁ w
      y) (t c) := Filter.Eventually.of_forall fun w y ↦ by
    rw [hUb₁]
    simp only [hlineN]
    exact Extraction.hasDerivAt_pairTransport_smul_add q _ _ y.1.1.1 y.1.2.1 (t c)
  -- the blocks of a short pair are adjacent
  have hblk1 : ∀ y y' : Fin 3 → ZMod (L ^ k * N'), ZMod.torusSupDist y y' ≤ L ^ k →
      ZMod.torusSupDist (torusBlockIndex (L ^ k) N' y) (torusBlockIndex (L ^ k) N' y') ≤ 1 := by
    intro y y' hyy
    refine ZMod.torusSupDist_le_iff.2 fun μ ↦ ?_
    have h1 := mul_natAbs_valMinAbs_torusBlockIndex_sub_le (L := L ^ k) (N := N') y y' μ
    have h2 := (ZMod.natAbs_valMinAbs_le_torusSupDist y y' μ).trans hyy
    have hL1 : 1 ≤ L ^ k := Nat.one_le_iff_ne_zero.2 (pow_ne_zero k (NeZero.ne L))
    by_contra hc
    have h3 : L ^ k * 2 ≤ L ^ k * (torusBlockIndex (L ^ k) N' y μ - torusBlockIndex (L ^ k) N' y'
        μ).valMinAbs.natAbs := Nat.mul_le_mul_left _ (by omega)
    omega
  -- the unit-block map is constant on the blocks of side `L^k`
  have hblk : ∀ (z : Fin 3 → ℤ) (y : Fin 3 → ZMod (L ^ k * N')), blockIndex (L ^ k) z = blockIndex
      (L ^ k) (ZMod.torusLift y) → torusBlockIndex (L ^ k) N' (ZMod.torusCast (L ^ k * N') z) =
      torusBlockIndex (L ^ k) N' y := fun z y hz ↦ by
    simpa only [siteCast_rfl] using torusBlockIndex_siteCast_torusCast_of_blockIndex_eq (n := 2)
        (N := N') rfl hz
  -- the mixed derivatives vanish: the sets of the two marks are disjoint
  have hbox : ∀ (y : HolderPair (L ^ k * N') sc), ∀ z ∈ ({torusBlockIndex (L ^ k) N' y.1.1.1} :
      Finset (Fin 3 → ZMod N')), ∀ z' ∈ ({torusBlockIndex (L ^ k) N' y.1.1.1} : Finset (Fin 3 → ZMod
      N')), (if z = z' then (0 : ℝ) else 2) ≤ 0 + 1 := by
    intro y z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz hz'
    simp
  have hsepz : ∀ z ∈ Pz x c, ∀ z' ∈ Pz x c', (0 : ℝ) + 2 ≤ if z = z' then (0 : ℝ) else 2 := by
    intro z hz z' hz'
    have hne : z ≠ z' := fun h ↦ Finset.disjoint_left.1 (hPzd x hx c c' hcc) hz
        (by rw [h]; exact hz')
    simp [hne]
  have hRloc : ∀ a a' : (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)),
      DependsOn (fun u : σ → ℂ ↦ (((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC
      (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (Bf u)) i +
      (μ : ℂ) • 1 : Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
      (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ) a a') {b |
      torusBlockIndex (L ^ k) N' a.1.1 ∈ Pz x b} := by
    intro a a' u u' huu
    have hd := dependsOn_sum_bondDifferenceC_linkPhaseC_marks chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        q (((L ^ k : ℕ) : ℝ)⁻¹) μ univ A0 (fun b l ↦ (ĉ b l : ℂ)) (torusBlockIndex (L ^ k) N') (Pz
        x) (fun b _ l hl ↦ hPS b l (Complex.ofReal_ne_zero.1 hl)) a a' huu
    beta_reduce
    rw [hBf u, hBf u']
    exact hd
  have hψloc : ∀ v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)), DependsOn (fun u : σ → ℂ ↦
      chamberSitePhase L k q (Bf u) v.1) {b | torusBlockIndex (L ^ k) N' v.1 ∈ Pz x b} := by
    intro v u u' huu
    have hd := dependsOn_chamberSitePhase_marks hLo k q univ A0 (fun b l ↦ (ĉ b l : ℂ))
        (torusBlockIndex (L ^ k) N') (Pz x) (fun b _ l hl ↦ (hPS b l (Complex.ofReal_ne_zero.1
        hl)).1) hblk v.1 huu
    beta_reduce
    rw [hBf u, hBf u']
    exact hd
  have hUloc : ∀ y : HolderPair (L ^ k * N') sc, DependsOn (fun u : σ → ℂ ↦ pairTransport q (Bf u)
      y.1.1.1 y.1.2.1) {b | ∃ z ∈ ({torusBlockIndex (L ^ k) N' y.1.1.1} : Finset (Fin 3 → ZMod N')),
      z ∈ Pz x b} := by
    intro y u u' huu
    have hd : DependsOn (fun u : σ → ℂ ↦ pairTransport q (fun l ↦ A0 l + ∑ b ∈ univ, u b * (fun b l
        ↦ (ĉ b l : ℂ)) b l) y.1.1.1 y.1.2.1) {b | ∃ z ∈ ({torusBlockIndex (L ^ k) N' y.1.1.1} :
        Finset (Fin 3 → ZMod N')), z ∈ Pz x b} := by
      refine ((Extraction.dependsOn_pairTransport q y.1.1.1 y.1.2.1).comp_add_sum_mul A0 univ (fun b
          l ↦ (ĉ b l : ℂ))).mono fun b hb ↦ ?_
      obtain ⟨l, ⟨w, hw, hl⟩, -, hne⟩ := Set.mem_iUnion₂.1 hb
      obtain ⟨h1, -⟩ := Extraction.torusSupDist_le_of_mem_pathLinks hw hl
      refine ⟨_, Finset.mem_singleton_self _, hPz x hx b l (Complex.ofReal_ne_zero.1 hne) _ ?_⟩
      exact (EuclideanSpace.mul_torusSupDist_torusCoarse_le l.site y.1.1.1).trans
          (Nat.add_le_add_right (h1.trans y.2.2) _)
    beta_reduce
    rw [hBf u, hBf u']
    exact hd huu
  obtain ⟨hF₁₂, hA'₁₂, hU₁₂⟩ := hasDerivAt_terminalFineMapsDeriv_blockMaps_and_phases_of_dist (fun y
      : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun y
      : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun u
      ↦ ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC (ZMod.torusCast (L ^ k * N'))
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (Bf u)) i + (μ : ℂ) • 1) (fun u (y :
      ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3))) ↦ chamberSitePhase L k q (Bf u) y.1) (fun
      u (y : HolderPair (L ^ k * N') sc) ↦ pairTransport q (Bf u) y.1.1.1 y.1.2.1) R₁ A₁ A'₁ U₁ A₂
      A'₂ (Pz x) (fun y : HolderPair (L ^ k * N') sc ↦ ({torusBlockIndex (L ^ k) N' y.1.1.1} :
      Finset (Fin 3 → ZMod N'))) (fun z z' : Fin 3 → ZMod N' ↦ if z = z' then (0 : ℝ) else 2) c c'
      (M := 0) (b := blockPenaltyCoeff L k) hRloc hψloc (fun _ _ h ↦ h) hUloc hbox (fun z ↦ by simp)
      le_rfl hsepz (hev.mono fun w hw ↦ hw.1) (hev.mono fun w hw ↦ hw.2.1) (hev.mono fun w hw ↦
      hw.2.2.1) hU₁ev (by simp only [hline]; exact hA₂0) (by simp only [hline]; exact hA'₂0)
  have hRlocb : ∀ a a' : (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)),
      DependsOn (fun u : σ → ℂ ↦ (((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC
      (ZMod.torusCast (L ^ k * N')) (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ
      (linkPhaseC q (-Bf u)) i + (μ : ℂ) • 1 : Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm
      (Fin 3)) × (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin
      2)) ℂ) a a') {b | torusBlockIndex (L ^ k) N' a.1.1 ∈ Pz x b} := by
    intro a a' u u' huu
    have hd := dependsOn_sum_bondDifferenceC_linkPhaseC_marks (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 *
        √2, 6 * √2, 6] ρ q (((L ^ k : ℕ) : ℝ)⁻¹) μ univ (-A0) (fun b l ↦ -(ĉ b l : ℂ))
        (torusBlockIndex (L ^ k) N') (Pz x) (fun b _ l hl ↦ hPS b l fun h0 ↦ hl (by simp [h0])) a a'
        huu
    beta_reduce
    rw [hBfN u, hBfN u']
    exact hd
  have hψlocb : ∀ v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)), DependsOn (fun u : σ → ℂ ↦
      chamberSitePhase L k q (-Bf u) v.1) {b | torusBlockIndex (L ^ k) N' v.1 ∈ Pz x b} := by
    intro v u u' huu
    have hd := dependsOn_chamberSitePhase_marks hLo k q univ (-A0) (fun b l ↦ -(ĉ b l : ℂ))
        (torusBlockIndex (L ^ k) N') (Pz x) (fun b _ l hl ↦ (hPS b l fun h0 ↦ hl (by simp [h0])).1)
        hblk v.1 huu
    beta_reduce
    rw [hBfN u, hBfN u']
    exact hd
  have hUlocb : ∀ y : HolderPair (L ^ k * N') sc, DependsOn (fun u : σ → ℂ ↦ pairTransport q (-Bf u)
      y.1.1.1 y.1.2.1) {b | ∃ z ∈ ({torusBlockIndex (L ^ k) N' y.1.1.1} : Finset (Fin 3 → ZMod N')),
      z ∈ Pz x b} := by
    intro y u u' huu
    have hd : DependsOn (fun u : σ → ℂ ↦ pairTransport q (fun l ↦ (-A0) l + ∑ b ∈ univ, u b * (fun b
        l ↦ -(ĉ b l : ℂ)) b l) y.1.1.1 y.1.2.1) {b | ∃ z ∈ ({torusBlockIndex (L ^ k) N' y.1.1.1} :
        Finset (Fin 3 → ZMod N')), z ∈ Pz x b} := by
      refine ((Extraction.dependsOn_pairTransport q y.1.1.1 y.1.2.1).comp_add_sum_mul (-A0) univ
          (fun b l ↦ -(ĉ b l : ℂ))).mono fun b hb ↦ ?_
      obtain ⟨l, ⟨w, hw, hl⟩, -, hne⟩ := Set.mem_iUnion₂.1 hb
      obtain ⟨h1, -⟩ := Extraction.torusSupDist_le_of_mem_pathLinks hw hl
      refine ⟨_, Finset.mem_singleton_self _, hPz x hx b l (fun h0 ↦ hne (by simp [h0])) _ ?_⟩
      exact (EuclideanSpace.mul_torusSupDist_torusCoarse_le l.site y.1.1.1).trans
          (Nat.add_le_add_right (h1.trans y.2.2) _)
    beta_reduce
    rw [hBfN u, hBfN u']
    exact hd huu
  obtain ⟨hFb₁₂, hA'b₁₂, hUb₁₂⟩ := hasDerivAt_terminalFineMapsDeriv_blockMaps_and_phases_of_dist
      (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1)
      (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1)
      (fun u ↦ ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC (ZMod.torusCast (L ^ k *
      N')) (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (-Bf u)) i + (μ : ℂ)
      • 1) (fun u (y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3))) ↦ chamberSitePhase L k q
      (-Bf u) y.1) (fun u (y : HolderPair (L ^ k * N') sc) ↦ pairTransport q (-Bf u) y.1.1.1
      y.1.2.1) Rb₁ Ab₁ A'b₁ Ub₁ Ab₂ A'b₂ (Pz x) (fun y : HolderPair (L ^ k * N') sc ↦
      ({torusBlockIndex (L ^ k) N' y.1.1.1} : Finset (Fin 3 → ZMod N'))) (fun z z' : Fin 3 → ZMod N'
      ↦ if z = z' then (0 : ℝ) else 2) c c' (M := 0) (b := blockPenaltyCoeff L k) hRlocb hψlocb (fun
      _ _ h ↦ h) hUlocb hbox (fun z ↦ by simp) le_rfl hsepz (hev.mono fun w hw ↦ hw.2.2.2.1)
      (hev.mono fun w hw ↦ hw.2.2.2.2.1) (hev.mono fun w hw ↦ hw.2.2.2.2.2) hUb₁ev
      (by simp only [hlineN]; exact hAb₂0) (by simp only [hlineN]; exact hA'b₂0)
  -- the mixed chain at the stop
  have hFP : ∀ u, Hf x u = ExteriorAlgebra.pairMap (evalMatrix (terminalFieldMaps (((((L ^ k : ℕ) :
      ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 *
      √2, 6 * √2, 6] ρ (linkPhaseC q (Bf u)) i + (μ : ℂ) • 1) (blockAverageUnits (s := Fin 2 ⊕ Fin
      2) (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N'
      y.1) (fun y ↦ chamberSitePhase L k q (Bf u) y.1)) (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (fun y
      : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun y
      ↦ chamberSitePhase L k q (Bf u) y.1)) (blockPenaltyCoeff L k)) (holderQuotient (s := Fin 2 ⊕
      Fin 2) (fun y : HolderPair (L ^ k * N') sc ↦ y.1.1) (fun y : HolderPair (L ^ k * N') sc ↦
      y.1.2) (fun y : HolderPair (L ^ k * N') sc ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1 /
      (L ^ k : ℕ)) ^ α) (fun y : HolderPair (L ^ k * N') sc ↦ pairTransport q (Bf u) y.1.1.1
      y.1.2.1))) (evalMatrix (terminalFieldMaps (((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i,
      bondDifferenceC (ZMod.torusCast (L ^ k * N')) (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 *
      √2, 6] ρ (linkPhaseC q (-Bf u)) i + (μ : ℂ) • 1) (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (fun
      y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun
      y ↦ chamberSitePhase L k q (-Bf u) y.1)) (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (fun y : ((Fin 3
      → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) (fun y ↦
      chamberSitePhase L k q (-Bf u) y.1)) (blockPenaltyCoeff L k)) (holderQuotient (s := Fin 2 ⊕
      Fin 2) (fun y : HolderPair (L ^ k * N') sc ↦ y.1.1) (fun y : HolderPair (L ^ k * N') sc ↦
      y.1.2) (fun y : HolderPair (L ^ k * N') sc ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1 /
      (L ^ k : ℕ)) ^ α) (fun y : HolderPair (L ^ k * N') sc ↦ pairTransport q (-Bf u) y.1.1.1
      y.1.2.1))) := fun u ↦ by
    rw [hHf x u, barMeanFieldC_eq_meanFieldC _ _ _ _ _ _ _ _ _ _ sum_smul_bondDirection_standard, ←
        linkPhaseC_neg, ← chamberSitePhase_neg, hfield u]
    rfl
  have hU₂d : ∀ y : HolderPair (L ^ k * N') sc, HasDerivAt (fun w ↦ pairTransport q (Bf
      (Function.update t c' w)) y.1.1.1 y.1.2.1) (Complex.I * q * (contourSumₗ (Pi.single · (1 :
      ZMod (L ^ k * N'))) y.1.1.1 (torusOffset y.1.1.1 y.1.2.1)).complexExtend (fun l ↦ (ĉ c' l :
      ℂ)) * pairTransport q (t c' • (fun l ↦ (ĉ c' l : ℂ)) + B0 t c') y.1.1.1 y.1.2.1) (t c') := fun
      y ↦ by
    simp only [hline]
    exact Extraction.hasDerivAt_pairTransport_smul_add q _ (B0 t c') y.1.1.1 y.1.2.1 (t c')
  have hUb₂d : ∀ y : HolderPair (L ^ k * N') sc, HasDerivAt (fun w ↦ pairTransport q (-Bf
      (Function.update t c' w)) y.1.1.1 y.1.2.1) (Complex.I * q * (contourSumₗ (Pi.single · (1 :
      ZMod (L ^ k * N'))) y.1.1.1 (torusOffset y.1.1.1 y.1.2.1)).complexExtend (fun l ↦ ((-ĉ c' l :
      ℝ) : ℂ)) * pairTransport q (t c' • (fun l ↦ ((-ĉ c' l : ℝ) : ℂ)) + -B0 t c') y.1.1.1 y.1.2.1)
      (t c') := fun y ↦ by
    simp only [hlineN]
    exact Extraction.hasDerivAt_pairTransport_smul_add q _ (-B0 t c') y.1.1.1 y.1.2.1 (t c')
  have hDl : ∀ y : HolderPair (L ^ k * N') sc, ¬ ZMod.torusSupDist y.1.1.1 y.1.2.1 ≤ L ^ k → 1 ≤
      (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α := fun y hy ↦ by
    have h1 : ((L ^ k : ℕ) : ℝ) ≤ max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1 := le_max_of_le_left
        (by exact_mod_cast (not_le.1 hy).le)
    exact Real.one_le_rpow ((one_le_div hLk).2 h1) hα0
  have hmain := sum_norm_repr_legMixedDeriv_le_of_terminalFieldMaps_of_separated_shortPairs_nearSnd
      (Hf x) (fun w ↦ gF x c (Function.update t c' w)) (GF x c c' t) (fun u ↦ ((((L ^ k : ℕ) : ℝ)⁻¹
      : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 *
      √2, 6] ρ (linkPhaseC q (Bf u)) i + (μ : ℂ) • 1) (fun u ↦ ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑
      i, bondDifferenceC (ZMod.torusCast (L ^ k * N')) (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 *
      √2, 6] ρ (linkPhaseC q (-Bf u)) i + (μ : ℂ) • 1) (fun u ↦ blockAverageUnits (s := Fin 2 ⊕ Fin
      2) (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N'
      y.1) (fun y ↦ chamberSitePhase L k q (Bf u) y.1)) (fun u ↦ blockAverageUnits (s := Fin 2 ⊕ Fin
      2) (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N'
      y.1) (fun y ↦ chamberSitePhase L k q (-Bf u) y.1)) (fun u ↦ blockLiftUnits (s := Fin 2 ⊕ Fin
      2) (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N'
      y.1) (fun y ↦ chamberSitePhase L k q (Bf u) y.1)) (fun u ↦ blockLiftUnits (s := Fin 2 ⊕ Fin 2)
      (fun y : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1)
      (fun y ↦ chamberSitePhase L k q (-Bf u) y.1)) (fun u (y : HolderPair (L ^ k * N') sc) ↦
      pairTransport q (Bf u) y.1.1.1 y.1.2.1) (fun u (y : HolderPair (L ^ k * N') sc) ↦
      pairTransport q (-Bf u) y.1.1.1 y.1.2.1) R₁ Rb₁ A₁ Ab₁ A'₁ A'b₁ U₁ Ub₁ R₂ Rb₂ A₂ Ab₂ A'₂ A'b₂
      (fun y : HolderPair (L ^ k * N') sc ↦ Complex.I * q * (contourSumₗ (Pi.single · (1 : ZMod (L ^
      k * N'))) y.1.1.1 (torusOffset y.1.1.1 y.1.2.1)).complexExtend (fun l ↦ (ĉ c' l : ℂ)) *
      pairTransport q (t c' • (fun l ↦ (ĉ c' l : ℂ)) + B0 t c') y.1.1.1 y.1.2.1) (fun y : HolderPair
      (L ^ k * N') sc ↦ Complex.I * q * (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) y.1.1.1
      (torusOffset y.1.1.1 y.1.2.1)).complexExtend (fun l ↦ ((-ĉ c' l : ℝ) : ℂ)) * pairTransport q
      (t c' • (fun l ↦ ((-ĉ c' l : ℝ) : ℂ)) + -B0 t c') y.1.1.1 y.1.2.1) (fun y : ((Fin 3 → ZMod (L
      ^ k * N')) × SignedPerm (Fin 3)) ↦ torusBlockIndex (L ^ k) N' y.1) Prod.fst (fun y :
      HolderPair (L ^ k * N') sc ↦ y.1.1) (fun y : HolderPair (L ^ k * N') sc ↦ y.1.2) (fun y :
      HolderPair (L ^ k * N') sc ↦ ¬ ZMod.torusSupDist y.1.1.1 y.1.2.1 ≤ L ^ k) (fun y : HolderPair
      (L ^ k * N') sc ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α) (fun y y'
      : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ)) posL c c' hcc (γ := γ₀) (ε := (L : ℝ) ^ k *
      |q| * Mc) (ε' := (L : ℝ) ^ k * |q| * Mc) (CF := CD) (b := blockPenaltyCoeff L k) (M := M)
      (nbr := fun y y' : Fin 3 → ZMod N' ↦ ∃ ν, y' = y + Pi.single ν 1 ∨ y = y' + Pi.single ν 1)
      (P := Pz x c) (P' := Pz x c') (Pc := Pz x c) (Pc' := Pz x c') hFP (hev.mono fun w hw ↦ hw.1)
      (hev.mono fun w hw ↦ hw.2.1) (hev.mono fun w hw ↦ hw.2.2.1) hU₁ev
      (by simp only [hline]; exact hR₂0) (by simp only [hline]; exact hA₂0)
      (by simp only [hline]; exact hA'₂0) hU₂d hF₁₂ hA'₁₂ hU₁₂ hFt (hev.mono fun w hw ↦ hw.2.2.2.1)
      (hev.mono fun w hw ↦ hw.2.2.2.2.1) (hev.mono fun w hw ↦ hw.2.2.2.2.2) hUb₁ev
      (by simp only [hlineN]; exact hRb₂0) (by simp only [hlineN]; exact hAb₂0)
      (by simp only [hlineN]; exact hA'b₂0) hUb₂d hFb₁₂ hA'b₁₂ hUb₁₂ hFbt (hgF x hx c c' hcc t ht)
      (hGF x hx c c' hcc t ht) (fun y ↦ by rw [ZMod.torusSupDist_self, Nat.cast_zero]) (fun y y' y''
      ↦ by exact_mod_cast ZMod.torusSupDist_triangle y y' y'') hγ₀.le hγ₀1
      card_filter_faceNeighbour_le (fun z z' hzz ↦
      by exact_mod_cast torusSupDist_le_one_of_faceNeighbour hzz) (Finset.Subset.refl _)
      (Finset.Subset.refl _) hε0 hε0 hCD hM1 hb0 hb1 (fun y _ ↦ Real.rpow_pos_of_pos (div_pos
      (lt_max_of_lt_right one_pos) hLk) _) (fun y hy ↦ by exact_mod_cast hblk1 _ _ (not_not.1 hy))
      hDl hpos₁ (fun r hr ↦ hposs r (not_not.1 hr)) hposl hS (fun r hr ↦ hδS r (not_not.1 hr)) hH
      (fun y y' ↦ by rw [eR₁, eA₁, eA'₁, hBt c]; exact hFBc y y') (fun y y' ↦
      by rw [hBt c']; exact hFBc2 y y') (fun y y' ↦ by rw [eA'₁]; exact hQ'Bc y y') hQ'Bc2 (fun y hy
      ↦ by rw [hU₁, Function.update_eq_self]; exact hU1s y (not_not.1 hy)) (fun y hy ↦ hU2s y
      (not_not.1 hy)) (fun y hy ↦ by rw [hBt c]; exact hUl y hy) (fun y hy ↦
      by rw [hU₁, Function.update_eq_self]; exact hU1l y hy) hU2l hSb (fun r hr ↦ hδSb r (not_not.1
      hr)) hHb (fun y y' ↦ by rw [eRb₁, eAb₁, eA'b₁, hBtN c]; exact hFBbc y y') (fun y y' ↦
      by rw [hBtN c']; exact hFBbc2 y y') (fun y y' ↦ by rw [eA'b₁]; exact hQ'Bbc y y') hQ'Bbc2 (fun
      y hy ↦ by rw [hUb₁, Function.update_eq_self]; exact hUb1s y (not_not.1 hy)) (fun y hy ↦ hUb2s
      y (not_not.1 hy)) (fun y hy ↦ by rw [hBtN c]; exact hUbl y hy) (fun y hy ↦
      by rw [hUb₁, Function.update_eq_self]; exact hUb1l y hy) hUb2l i y'
  refine hmain.trans ?_
  have hX : ∀ a b : Fin 3 → ZMod N', Real.exp (-(γ₀ * (ZMod.torusSupDist a b : ℝ))) ≤ Real.exp (-(γr
      * (ZMod.torusSupDist a b : ℝ))) := fun a b ↦ Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hγr (Nat.cast_nonneg _)))
  have hsum : ∑ o, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp (-(γ₀ * (ZMod.torusSupDist (posL (ofLex
      i).1 o) z : ℝ))) * Real.exp (-(γ₀ * (ZMod.torusSupDist z z' : ℝ))) * Real.exp (-(γ₀ *
      (ZMod.torusSupDist z' y' : ℝ))) + Real.exp (-(γ₀ * (ZMod.torusSupDist (posL (ofLex i).1 o) z'
      : ℝ))) * Real.exp (-(γ₀ * (ZMod.torusSupDist z' z : ℝ))) * Real.exp (-(γ₀ * (ZMod.torusSupDist
      z y' : ℝ)))) ≤ ∑ o, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp (-(γr * (ZMod.torusSupDist (posL
      (ofLex i).1 o) z : ℝ))) * Real.exp (-(γr * (ZMod.torusSupDist z z' : ℝ))) * Real.exp (-(γr *
      (ZMod.torusSupDist z' y' : ℝ))) + Real.exp (-(γr * (ZMod.torusSupDist (posL (ofLex i).1 o) z'
      : ℝ))) * Real.exp (-(γr * (ZMod.torusSupDist z' z : ℝ))) * Real.exp (-(γr * (ZMod.torusSupDist
      z y' : ℝ)))) := Finset.sum_le_sum fun o _ ↦ Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun
      z' _ ↦ add_le_add (mul_le_mul (mul_le_mul (hX _ _) (hX _ _) (Real.exp_pos _).le (Real.exp_pos
      _).le) (hX _ _) (Real.exp_pos _).le (by positivity)) (mul_le_mul (mul_le_mul (hX _ _) (hX _ _)
      (Real.exp_pos _).le (Real.exp_pos _).le) (hX _ _) (Real.exp_pos _).le (by positivity))
  have hS0 : 0 ≤ ∑ o, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp (-(γ₀ * (ZMod.torusSupDist (posL
      (ofLex i).1 o) z : ℝ))) * Real.exp (-(γ₀ * (ZMod.torusSupDist z z' : ℝ))) * Real.exp (-(γ₀ *
      (ZMod.torusSupDist z' y' : ℝ))) + Real.exp (-(γ₀ * (ZMod.torusSupDist (posL (ofLex i).1 o) z'
      : ℝ))) * Real.exp (-(γ₀ * (ZMod.torusSupDist z' z : ℝ))) * Real.exp (-(γ₀ * (ZMod.torusSupDist
      z y' : ℝ)))) := Finset.sum_nonneg fun o _ ↦ Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun
      z' _ ↦ by positivity
  have hK0 : 0 ≤ 203 * M * CD ^ 2 := by positivity
  have hCH2 : (203 * M * CD ^ 2) ^ 2 ≤ CH ^ 2 := pow_le_pow_left₀ hK0 hCH 2
  exact mul_le_mul (mul_le_mul (mul_le_mul hCH2 hεc hε0 (sq_nonneg _)) hεc' hε0 (mul_nonneg
      (sq_nonneg _) (hε0.trans hεc))) hsum hS0 (mul_nonneg (mul_nonneg (sq_nonneg _) (hε0.trans
      hεc)) (hε0.trans hεc'))

/-- **Joint witness at a non-constant field, a positive curvature bound and two nonzero marks** for
`exists_referenceTail_hmajM_stopLegMap_chamberPhotonField`: all its hypotheses hold together. At the
data of `exists_referenceTail_hmaj_stopLegMap_chamberPhotonField_witness` (`ρ = 1`, `α = 1/2`,
`L = 3`, `k = 1`, `e = h = 1`, `C_β = 3`, `ε = 1/2`, `c_θ = 1`, the character `π/e_*`, the field
`A = ∇χ` of `χ(y) = val(y_0)`, not constant, the curvature bound `P > 0`, the stop charge
`q = e_*`, the radius `t_x = e_*^{1.5}/4 < t_x^+`, `M = W`, `M_c = 1`) on the side
`N = 8 W`, `W = 2c + 1` (`K' = 8`, the window `s_c = 3 W`), two marks whose copies `ĉ_b` are `1` on
one link each, based at the centres of the blocks `0` and `4 W e_0` (`torusBlockCenter`), and the
sets `P_b⁺` of the unit blocks `z` with `3 d(z_b, z) ≤ s_c + 3`: the sets are disjoint (the blocks
are at distance `4 W > 2 (W + 1)`), the copies satisfy the stop clause with `C_β/e = 3`, the
derivatives `gF`, `GF` of the leg substitution exist on the polydisc
(`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField` at the radius `2 t_x`), and every
such pair satisfies `B_hmajM` with `C_H² ε_c ε_{c'} = (203 W C_D²)² (3 e_*)²` at the rate `γ₀ > 0`,
for every choice of positions of the legs (one exists: `exists_activityLeg_positions`). -/
theorem exists_referenceTail_hmajM_stopLegMap_chamberPhotonField_witness :
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (sc : ℕ) (q P tx C γ : ℝ)
      (ĉ : Fin 2 → LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) → ℝ)
      (Pz : Fin 2 → Finset (Fin 3 → ZMod N)), q ≠ 0 ∧ 0 < P ∧ 0 < tx ∧ 0 < γ ∧ ĉ 0 ≠ 0 ∧
      ĉ 1 ≠ 0 ∧ Disjoint (Pz 0) (Pz 1) ∧ ∃ A ∈ terminalSmall (Fin 3) N P, A ⟨0, 0⟩ ≠ A ⟨0, 1⟩ ∧
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 2 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)) (t : Fin 2 → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
          (chamberPairQuotient 3 1 sc q (1 / 2) (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
          (chamberPairQuotient 3 1 sc q (1 / 2) (-(chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))))) →
      (∃ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 → (Fin 2 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (GF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 → Fin 2 →
          (Fin 2 → ℂ) → (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c c' : Fin 2, c ≠ c' →
        ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update (Function.update t c' w) c z)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c)) ∧
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c c' : Fin 2, c ≠ c' →
        ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (GF x c c' t
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c'))) ∧
      ∀ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 → (Fin 2 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c c' : Fin 2, c ≠ c' →
        ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update (Function.update t c' w) c z)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c)) →
      ∀ (GF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 → Fin 2 →
          (Fin 2 → ℂ) → (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c c' : Fin 2, c ≠ c' →
        ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (GF x c c' t
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c')) →
      ∀ posL : ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 3 → ZMod N,
      (∀ (a : ChamberSite (3 ^ 1 * N) × (Fin 2 ⊕ Fin 2)) o,
        posL (Sum.inl a) o = torusBlockIndex (3 ^ 1) N (siteCast rfl a.1.1)) →
      (∀ r : HolderPair (3 ^ 1 * N) sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ 3 ^ 1 → ∀ o,
          posL (Sum.inr r) o = torusBlockIndex (3 ^ 1) N (siteCast rfl r.1.1.1.1)) →
      (∀ r : HolderPair (3 ^ 1 * N) sc × (Fin 2 ⊕ Fin 2),
        ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ 3 ^ 1 →
          posL (Sum.inr r) 0 = torusBlockIndex (3 ^ 1) N (siteCast rfl r.1.1.1.1) ∧
            posL (Sum.inr r) 1 = torusBlockIndex (3 ^ 1) N (siteCast rfl r.1.1.2.1)) →
      ∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c c' : Fin 2, c ≠ c' →
      ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ∀ (i : ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (GF x c c' t
            (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        C * ∑ o, ∑ z ∈ Pz c, ∑ z' ∈ Pz c',
          (Real.exp (-(γ * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z z' : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z' y' : ℝ))) +
            Real.exp (-(γ * (ZMod.torusSupDist (posL (ofLex i).1 o) z' : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z' z : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ)))) := by
  obtain ⟨𝒮, h𝒮, CD, -, γ₀, hγ₀, -, M₀, cδ, hcδ, -, H⟩ :=
    exists_referenceTail_hmajM_stopLegMap_chamberPhotonField.{0} (ρ := 1) one_pos le_rfl
      (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨𝒮', h𝒮', M₀', cδ', hcδ', H'⟩ :=
    exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField.{0} (ρ := 1) one_pos le_rfl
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
  have hN0 : NeZero ((2 * c + 1) * 8) := ⟨by omega⟩
  have hTN : NeZero (3 ^ 1 * ((2 * c + 1) * 8)) := ⟨by omega⟩
  have hK8 : NeZero (8 : ℕ) := ⟨by norm_num⟩
  have hF1 : Fact (1 < (2 * c + 1) * 8) := ⟨by omega⟩
  have h𝒮m : 1 ≤ max 𝒮 𝒮' := h𝒮.trans (le_max_left _ _)
  obtain ⟨e₀, he₀, he₀1, -, -, hcond₀, -, -⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 ((2 * c + 1) * 8) (by norm_num) (μm := 1) one_pos h𝒮m
  have hsc0 : (0 : ℝ) < 12 * (2 * c + 1) := by positivity
  obtain ⟨es, hes⟩ : ∃ es : ℝ, es = min e₀ (min ((min cδ cδ') ^ 2) (1 / (12 * (2 * c + 1)))) :=
    ⟨_, rfl⟩
  have hcm : 0 < min cδ cδ' := lt_min hcδ hcδ'
  have hes0 : 0 < es := by
    rw [hes]; exact lt_min he₀ (lt_min (pow_pos hcm 2) (by positivity))
  have hese₀ : es ≤ e₀ := by rw [hes]; exact min_le_left _ _
  have hesc : es ≤ (min cδ cδ') ^ 2 := by
    rw [hes]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hess : es ≤ 1 / (12 * (2 * c + 1)) := by
    rw [hes]; exact (min_le_right _ _).trans (min_le_right _ _)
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
  have h12 : 12 * ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) * es ^ (3 * (1 / 2 : ℝ)) ≤
      ((3 ^ 1 : ℕ) : ℝ) := by
    have e1 : ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) := by push_cast; ring
    rw [e1, show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num]
    have h1 : es * (12 * (2 * c + 1)) ≤ 1 := (le_div_iff₀ hsc0).1 hess
    have h2 : 12 * (3 * (2 * (c : ℝ) + 1)) * es ^ (3 * (1 / 2 : ℝ)) ≤
        12 * (3 * (2 * (c : ℝ) + 1)) * es := mul_le_mul_of_nonneg_left hes31 (by positivity)
    linarith
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = terminalCalibConst CP γP 1 1 := ⟨_, rfl⟩
  have hY : 0 < es ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hes0 _
  have hX1 : (0 : ℝ) < 4 * |Cc| * (((2 * c + 1) * 8 : ℕ) : ℝ) ^ 2 + 1 := by positivity
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = es ^ (-(1 / 2 : ℝ)) /
      (4 * |Cc| * (((2 * c + 1) * 8 : ℕ) : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hPd]; exact div_pos hY hX1
  have hs₄ : 4 * terminalCalibConst CP γP 1 1 * (((2 * c + 1) * 8 : ℕ) : ℝ) ^ 2 * P ≤
      es ^ (-(1 / 2 : ℝ)) := by
    rw [← hCc]
    have hN2 : 0 ≤ (((2 * c + 1) * 8 : ℕ) : ℝ) ^ 2 * P := mul_nonneg (by positivity) hP0.le
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self Cc) hN2
    have h2 : 4 * |Cc| * (((2 * c + 1) * 8 : ℕ) : ℝ) ^ 2 * P ≤ es ^ (-(1 / 2 : ℝ)) := by
      rw [hPd, ← mul_div_assoc, div_le_iff₀ hX1]
      have h3 : 0 ≤ 4 * |Cc| * (((2 * c + 1) * 8 : ℕ) : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  have hNK : 3 ^ 1 * (2 * c + 1) * 8 = 3 ^ 1 * ((2 * c + 1) * 8) := by ring
  have hdvd : 3 ^ 1 ∣ 3 ^ 1 * (2 * c + 1) := Dvd.intro _ rfl
  have hodd : Odd (3 ^ 1 * (2 * c + 1) / 3 ^ 1) := by
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨c, rfl⟩
  have hN3 : 3 * (3 ^ 1 * (2 * c + 1)) + 3 ^ 1 ≤ 3 ^ 1 * ((2 * c + 1) * 8) := by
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
  obtain ⟨χ, hχ⟩ : ∃ χ : (Fin 3 → ZMod ((2 * c + 1) * 8)) → ℝ, χ = fun y ↦ ((y 0).val : ℝ) :=
    ⟨_, rfl⟩
  have hA : gradient (Pi.single · 1) χ ∈ terminalSmall (Fin 3) ((2 * c + 1) * 8) P := fun pl ↦ by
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
  have htx' : 2 * (es ^ (3 * (1 / 2 : ℝ)) / 4) / 2 <
      es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)) := by
    rw [mul_div_cancel_left₀ _ (two_ne_zero)]
    exact htx
  -- two marks: copies on one link each, at the centres of two blocks at distance `4 (2c + 1)`
  obtain ⟨zb, hzb⟩ : ∃ zb : Fin 2 → Fin 3 → ZMod ((2 * c + 1) * 8),
      zb = ![0, Pi.single 0 ((4 * (2 * c + 1) : ℕ) : ZMod ((2 * c + 1) * 8))] := ⟨_, rfl⟩
  have hz0 : zb 0 = 0 := by rw [hzb]; rfl
  have hz1 : zb 1 = Pi.single 0 ((4 * (2 * c + 1) : ℕ) : ZMod ((2 * c + 1) * 8)) := by
    rw [hzb]; rfl
  have hd01 : 4 * (2 * c + 1) ≤ ZMod.torusSupDist (zb 0) (zb 1) := by
    refine le_trans (le_of_eq ?_) (ZMod.natAbs_valMinAbs_le_torusSupDist (zb 0) (zb 1) 0)
    rw [hz0, hz1, Pi.zero_apply, Pi.single_eq_same, zero_sub, ZMod.natAbs_valMinAbs_neg,
      ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
  obtain ⟨lk, hlk⟩ : ∃ lk : Fin 2 → LatticeLink (Fin 3 → ZMod (3 ^ 1 * ((2 * c + 1) * 8))) (Fin 3),
      lk = fun b ↦ ⟨torusBlockCenter (3 ^ 1) ((2 * c + 1) * 8) (zb b), 0⟩ := ⟨_, rfl⟩
  have hblkc : ∀ b, torusBlockIndex (3 ^ 1) ((2 * c + 1) * 8) (lk b).site = zb b := fun b ↦ by
    rw [hlk]
    exact torusBlockIndex_torusBlockCenter (zb b)
  have hlk01 : lk 0 ≠ lk 1 := fun h ↦ by
    have h1 : zb 0 = zb 1 := by rw [← hblkc 0, ← hblkc 1, h]
    rw [h1, ZMod.torusSupDist_self] at hd01
    omega
  obtain ⟨ĉ, hĉd⟩ : ∃ ĉ : Fin 2 → LatticeLink (Fin 3 → ZMod (3 ^ 1 * ((2 * c + 1) * 8))) (Fin 3) →
      ℝ, ĉ = fun b l ↦ if l = lk b then 1 else 0 := ⟨_, rfl⟩
  have hĉs : ∀ (t : Fin 2 → ℂ) (l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * ((2 * c + 1) * 8))) (Fin 3)),
      ((3 ^ 1 : ℕ) : ℝ) * ‖(∑ b, t b • (fun l ↦ (ĉ b l : ℂ))) l‖ ≤
        ‖t‖ * (((3 ^ 1 : ℕ) : ℝ) / 1) := by
    intro t l
    have hle : ‖(∑ b, t b • (fun l ↦ (ĉ b l : ℂ))) l‖ ≤ ‖t‖ := by
      rw [Finset.sum_apply, Fin.sum_univ_two, hĉd]
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs with h0 h1 h1
      · exact absurd (h0.symm.trans h1) hlk01
      · simpa using norm_le_pi_norm t 0
      · simpa using norm_le_pi_norm t 1
      · simp
    rw [div_one, mul_comm ‖t‖]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hMc1 : ∀ b l, |ĉ b l| ≤ 1 := fun b l ↦ by
    rw [hĉd]
    dsimp only
    split_ifs <;> norm_num
  obtain ⟨Pz, hPzd⟩ : ∃ Pz : Fin 2 → Finset (Fin 3 → ZMod ((2 * c + 1) * 8)), Pz = fun b ↦
      univ.filter (fun z ↦ 3 ^ 1 * ZMod.torusSupDist (zb b) z ≤ 3 ^ 1 * (2 * c + 1) + 3 ^ 1) :=
    ⟨_, rfl⟩
  have hdisj : Disjoint (Pz 0) (Pz 1) := by
    rw [hPzd]
    refine Finset.disjoint_left.2 fun z h0 h1 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_one] at h0 h1
    have ht := ZMod.torusSupDist_triangle (zb 0) z (zb 1)
    rw [ZMod.torusSupDist_comm z (zb 1)] at ht
    omega
  refine ⟨(2 * c + 1) * 8, hN0, hTN, 3 ^ 1 * (2 * c + 1), es, P, es ^ (3 * (1 / 2 : ℝ)) / 4,
    (203 * (2 * c + 1) * CD ^ 2) ^ 2 * (((3 : ℕ) : ℝ) ^ 1 * |es| * 1) *
      (((3 : ℕ) : ℝ) ^ 1 * |es| * 1), γ₀, ĉ, Pz, hes0.ne', hP0, by positivity, hγ₀, ?_, ?_, hdisj,
    gradient (Pi.single · 1) χ, hA, hne, fun Hf hHf ↦ ⟨?_, fun gF hgF GF hGF posL hpos₁ hposs hposl
    x hx c₁ c₂ hc12 t ht i y' ↦ ?_⟩⟩
  · intro h
    have h1 := congrFun h (lk 0)
    rw [hĉd] at h1
    simp at h1
  · intro h
    have h1 := congrFun h (lk 1)
    rw [hĉd] at h1
    simp at h1
  · let _ : ∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2)) := fun _ _ ↦
      IsWellOrder.linearOrder WellOrderingRel
    let _ : ∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2)) := fun _ ↦
      IsWellOrder.linearOrder WellOrderingRel
    obtain ⟨gF, GF, hF, -, hG⟩ := H' hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl
      ((2 * c + 1) * 8) (T := 3 ^ 1 * ((2 * c + 1) * 8)) rfl 1 1 one_pos le_rfl le_rfl
      (3 ^ 1 * (2 * c + 1)) 8 hNK hdvd hodd hN3 h4 (hMw M₀' hcM') es (1 / 2) P
      (fun _ ↦ Real.pi / es) (3 ^ 1 * (2 * c + 1)) (Fin 2) ĉ 1 es 1
      ((3 ^ 1 : ℕ) : ℝ) (1 / 2) (2 * (es ^ (3 * (1 / 2 : ℝ)) / 4)) hes0 hes1 one_pos hCβ hesh
      (by norm_num) hqe hĉs hcond' hP0.le hs₄ hecδ' htx' (fun _ _ ↦ 1)
      {x | x.2 ∈ terminalSmall (Fin 3) ((2 * c + 1) * 8) P} (fun x hx ↦ hx) Hf hHf
    refine ⟨gF, GF, fun x hx c₁ c₂ hc t ht ↦ hF x hx c₁ c₂ hc t fun b ↦ ?_,
      fun x hx c₁ c₂ hc t ht ↦ hG x hx c₁ c₂ hc t fun b ↦ ?_⟩
    · rw [mul_div_cancel_left₀ _ (two_ne_zero)]
      exact ht b
    · rw [mul_div_cancel_left₀ _ (two_ne_zero)]
      exact ht b
  · have hW1 : (1 : ℝ) ≤ 2 * c + 1 := by
      have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith
    refine H hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl ((2 * c + 1) * 8)
      (T := 3 ^ 1 * ((2 * c + 1) * 8)) rfl 1 1 one_pos le_rfl le_rfl (3 ^ 1 * (2 * c + 1)) 8 hNK
      hdvd hodd hN3 h4 (hMw M₀ hcM) es P (fun _ ↦ Real.pi / es) (Fin 2) ĉ 1 es 1
      ((3 ^ 1 : ℕ) : ℝ) (1 / 2) (es ^ (3 * (1 / 2 : ℝ)) / 4) hes0 hes1 one_pos hCβ hesh
      (by norm_num) hqe hĉs hcond hP0.le hs₄ hecδ hes3 h12 htx (fun _ _ ↦ 1)
      {x | x.2 ∈ terminalSmall (Fin 3) ((2 * c + 1) * 8) P} (fun x hx ↦ hx) Hf hHf gF hgF GF hGF 1
      hMc1 (fun _ b ↦ Pz b) (fun x _ b l hl z' hz' ↦ ?_) (fun x _ b b' hbb ↦ ?_) posL hpos₁ hposs
      hposl (2 * c + 1) _ _ _ γ₀ hW1 (le_of_eq (by push_cast; ring)) le_rfl le_rfl le_rfl hγ₀.le
      le_rfl x hx c₁ c₂ hc12 t ht i y'
    · have hlb : l = lk b := by
        by_contra h
        exact hl (by rw [hĉd]; simp [h])
      rw [hlb, siteCast_rfl, hblkc] at hz'
      rw [hPzd]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz'⟩
    · fin_cases b <;> fin_cases b'
      · exact absurd rfl hbb
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hbb

/-- **The disjointness hypothesis of `B_hmajM` from the frame's separation premises** (RV268 (e)):
for a distance `d_Y` with `d_Y(z, z) = 0`, sets `A`, `B` with `d₀ ≤ d_Y(z, z')`, `d₀ ≤ d_Y(z', z)`
for `z ∈ A`, `z' ∈ B` (the frame's `B_hd₀`), `d_sep - 2M - 2 ≤ d₀` (`B_hd₀sep`),
`6M + 8 ≤ d_sep` (`B_hsep`) and `M ≥ 0`: `A` and `B` are disjoint. A frame-object corollary: its
hypotheses are frame premises, except `hd0 : d_Y(z, z) = 0`, an instance fact at the frame's
`d_Y = torusSupDist` (`ZMod.torusSupDist_self`), not a frame premise. -/
theorem disjoint_of_frameSeparation {Z : Type*} (dY : Z → Z → ℝ)
    (hd0 : ∀ z, dY z z = 0) (A B : Finset Z) (d₀ dsep M : ℝ) (hM : 0 ≤ M)
    (hB_hd₀ : ∀ z ∈ A, ∀ z' ∈ B, d₀ ≤ dY z z' ∧ d₀ ≤ dY z' z)
    (hB_hd₀sep : dsep - 2 * M - 2 ≤ d₀) (hB_hsep : 6 * M + 8 ≤ dsep) : Disjoint A B := by
  refine disjoint_left.2 fun z hzA hzB ↦ ?_
  have h := (hB_hd₀ z hzA z hzB).1
  rw [hd0] at h
  linarith

/-- **Witness at a non-constant distance** for `disjoint_of_frameSeparation`: on two points with
`d_Y = 10` off the diagonal, `A = {0}`, `B = {1}`, `d₀ = 10`, `M = 0`, `d_sep = 12`. -/
theorem disjoint_of_frameSeparation_witness :
    Disjoint ({0} : Finset (Fin 2)) {1} :=
  disjoint_of_frameSeparation (fun z z' : Fin 2 ↦ if z = z' then (0 : ℝ) else 10)
    (fun z ↦ by simp) {0} {1} 10 12 0 le_rfl
    (fun z hz z' hz' ↦ by
      rw [Finset.mem_singleton] at hz hz'
      subst hz hz'
      norm_num)
    (by norm_num) (by norm_num)

/-- **The witness of `exists_referenceTail_hmajM_stopLegMap_chamberPhotonField` with the
positions inside** (RV268 D3): as
`exists_referenceTail_hmajM_stopLegMap_chamberPhotonField_witness`, with `B_hmajM` holding at the
positions of `exists_activityLeg_positions`. -/
theorem exists_referenceTail_hmajM_stopLegMap_chamberPhotonField_witness_pos :
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (sc : ℕ) (q P tx C γ : ℝ)
      (ĉ : Fin 2 → LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) → ℝ)
      (Pz : Fin 2 → Finset (Fin 3 → ZMod N)), q ≠ 0 ∧ 0 < P ∧ 0 < tx ∧ 0 < γ ∧ ĉ 0 ≠ 0 ∧
      ĉ 1 ≠ 0 ∧ Disjoint (Pz 0) (Pz 1) ∧ ∃ A ∈ terminalSmall (Fin 3) N P, A ⟨0, 0⟩ ≠ A ⟨0, 1⟩ ∧
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 2 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)) (t : Fin 2 → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
          (chamberPairQuotient 3 1 sc q (1 / 2) (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
          (chamberPairQuotient 3 1 sc q (1 / 2) (-(chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))))) →
      (∃ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 → (Fin 2 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (GF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 → Fin 2 →
          (Fin 2 → ℂ) → (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c c' : Fin 2, c ≠ c' →
        ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update (Function.update t c' w) c z)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c)) ∧
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c c' : Fin 2, c ≠ c' →
        ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (GF x c c' t
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c'))) ∧
      ∀ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 → (Fin 2 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c c' : Fin 2, c ≠ c' →
        ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update (Function.update t c' w) c z)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c)) →
      ∀ (GF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 2 → Fin 2 →
          (Fin 2 → ℂ) → (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c c' : Fin 2, c ≠ c' →
        ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (GF x c c' t
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c')) →
      ∃ posL : ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 3 → ZMod N,
      (∀ (a : ChamberSite (3 ^ 1 * N) × (Fin 2 ⊕ Fin 2)) o,
        posL (Sum.inl a) o = torusBlockIndex (3 ^ 1) N (siteCast rfl a.1.1)) ∧
      (∀ r : HolderPair (3 ^ 1 * N) sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ 3 ^ 1 → ∀ o,
          posL (Sum.inr r) o = torusBlockIndex (3 ^ 1) N (siteCast rfl r.1.1.1.1)) ∧
      (∀ r : HolderPair (3 ^ 1 * N) sc × (Fin 2 ⊕ Fin 2),
        ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ 3 ^ 1 →
          posL (Sum.inr r) 0 = torusBlockIndex (3 ^ 1) N (siteCast rfl r.1.1.1.1) ∧
            posL (Sum.inr r) 1 = torusBlockIndex (3 ^ 1) N (siteCast rfl r.1.1.2.1)) ∧
      ∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c c' : Fin 2, c ≠ c' →
      ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ∀ (i : ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (GF x c c' t
            (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        C * ∑ o, ∑ z ∈ Pz c, ∑ z' ∈ Pz c',
          (Real.exp (-(γ * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z z' : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z' y' : ℝ))) +
            Real.exp (-(γ * (ZMod.torusSupDist (posL (ofLex i).1 o) z' : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z' z : ℝ))) *
              Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ)))) := by
  obtain ⟨N, hN, hTN, sc, q, P, tx, C, γ, ĉ, Pz, hq, hP, htx, hγ, hĉ0, hĉ1, hdis, A, hA, hne, H⟩ :=
    exists_referenceTail_hmajM_stopLegMap_chamberPhotonField_witness
  obtain ⟨posL, h1, h2, h3⟩ := exists_activityLeg_positions 3 1 N sc
  have h1' : ∀ (a : ChamberSite (3 ^ 1 * N) × (Fin 2 ⊕ Fin 2)) o,
      posL (Sum.inl a) o = torusBlockIndex (3 ^ 1) N (siteCast rfl a.1.1) := fun a o ↦ by
    rw [siteCast_rfl]; exact h1 a o
  have h2' : ∀ r : HolderPair (3 ^ 1 * N) sc × (Fin 2 ⊕ Fin 2),
      ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ 3 ^ 1 → ∀ o,
        posL (Sum.inr r) o = torusBlockIndex (3 ^ 1) N (siteCast rfl r.1.1.1.1) :=
    fun r hr o ↦ by rw [siteCast_rfl]; exact h2 r hr o
  have h3' : ∀ r : HolderPair (3 ^ 1 * N) sc × (Fin 2 ⊕ Fin 2),
      ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ 3 ^ 1 →
        posL (Sum.inr r) 0 = torusBlockIndex (3 ^ 1) N (siteCast rfl r.1.1.1.1) ∧
          posL (Sum.inr r) 1 = torusBlockIndex (3 ^ 1) N (siteCast rfl r.1.1.2.1) :=
    fun r hr ↦ by rw [siteCast_rfl, siteCast_rfl]; exact h3 r hr
  exact ⟨N, hN, hTN, sc, q, P, tx, C, γ, ĉ, Pz, hq, hP, htx, hγ, hĉ0, hĉ1, hdis, A, hA, hne,
    fun Hf hHf ↦ ⟨(H Hf hHf).1, fun gF hgF GF hGF ↦
      ⟨posL, h1', h2', h3', (H Hf hHf).2 gF hgF GF hGF posL h1' h2' h3'⟩⟩⟩

end AbelianGauge

/-- info:
'AbelianGauge.exists_referenceTail_hmajM_stopLegMap_chamberPhotonField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceTail_hmajM_stopLegMap_chamberPhotonField

/-- info:
'AbelianGauge.exists_referenceTail_hmajM_stopLegMap_chamberPhotonField_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_referenceTail_hmajM_stopLegMap_chamberPhotonField_witness

/-- info:
'AbelianGauge.disjoint_of_frameSeparation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.disjoint_of_frameSeparation

/-- info:
'AbelianGauge.disjoint_of_frameSeparation_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.disjoint_of_frameSeparation_witness

/-- info:
'AbelianGauge.exists_referenceTail_hmajM_stopLegMap_chamberPhotonField_witness_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceTail_hmajM_stopLegMap_chamberPhotonField_witness_pos
