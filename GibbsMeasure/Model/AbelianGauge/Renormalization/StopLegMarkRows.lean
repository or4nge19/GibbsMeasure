/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLegMarkData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionLegFrame

/-!
# The derivative of the leg substitution along a mark at the photon base of the stop

QED3.tex 31a47c5, prop:interacting-local-insertions, the derivative line of eq:interacting-leg-first
(l.17494-17496, barred and unbarred legs l.17506; proof l.17631-17642) at the complex connection
`B = H_k^ph(A + c) + 𝒞(t) + A_χ` of the stop (eq:terminal-common-gauge l.14871-14875, the marks
l.17919-17935).

* `AbelianGauge.exists_terminalInputs_legData_chamberPhotonField`: the inputs of the leg rows at
  `B`, for the unbarred datum (spin family `γ` at `B`) and the barred one (`-γᵀ` at `-B`, the
  transposed representation, `barMeanFieldC_eq_meanFieldC`): the fine operators are invertible,
  `|S|, |H| ≤ C E` and the short Hölder rows of `δ S` at most `C E` from the block of the first
  point.
* `AbelianGauge.exists_referenceTail_hmaj_stopLegMap_chamberPhotonField`: the premises `B_hmaj`,
  `B_hmaj'` of the reference frame at every field of the stop, for any `t_c`-derivative `gF` of the
  leg substitution (the derivative line of eq:interacting-leg-first).
* `AbelianGauge.exists_referenceTail_hmaj_stopLegMap_chamberPhotonField_witness`: the hypotheses
  together at a non-constant field, a positive curvature bound and a nonzero probe field, with
  the derivatives `gF` of `exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`;
  `..._witness_pos`: the same with the positions of `exists_activityLeg_positions` inside.
* `AbelianGauge.reach_of_admittedPlacement`: the reach hypothesis at the carrier's sets `P_c⁺`;
  `..._witness`.

## References

* QED3.tex 31a47c5: l.14864-14877, l.17394-17447, l.17488-17508, l.17610-17642, l.17919-17935.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

universe u

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: the constants (`𝒮`, the decay constant `C_D`, the rate `γ₀`,
`M₀`, `c_δ`) are existential after `ρ` and `α`, not the calibrated `C^F`, `γ^F` of l.17382-17386
(here `C_D = 3𝒮₁ + 𝒮₂ e^{3ϑ₂} + 𝒮₃ e^{3ϑ₃}` and `γ₀ = min(a, ϑ₂, ϑ₃)`); the kernel clause of the
photon constants is a hypothesis; the fourth stop condition with `≤`; the readings
`e_*^{1-ε} ≤ 2 c_δ` and `e_*^{3ε} ≤ c_δ` (charge ceilings); the Hölder window is the carrier's
window `s_c ≥ M₀ L^k`; the summed stop clause `hĉ`, `L^k |∑_c t_c ĉ_c| ≤ |t|_∞ C_β / e` on every
link, a hypothesis.
**The inputs of the leg rows at the photon base of the stop** (QED3.tex 31a47c5
eq:interacting-terminal-input l.17394-17414 and the barred maps l.17431-17434, at
`B = H_k^ph(A + c) + 𝒞(t) + A_χ`, eq:terminal-common-gauge l.14871-14875, on the open polydisc of
the marks, l.17919-17935). For odd `L > 1`, `k ≥ 1`, every real block field `A` with
`|curl A| ≤ P`, every constant `c`, character `α_χ` and `t` in the polydisc: the blocked operators
`F_k(γ; B)` and `F_k(-γᵀ; -B)` are invertible; their inverses and the field maps `H_k(γ; B)`,
`H_k(-γᵀ; -B)` (the second is `H̄_k(B)`, `barMeanFieldC_eq_meanFieldC`) are at most
`C_D e^{-γ₀ d}` in block majorant; on the short Hölder pairs (sup distance at most `L^k`) the rows
of `δ_{α,B} F_k(γ; B)⁻¹` and of `δ_{α,-B} F_k(-γᵀ; -B)⁻¹`, summed over the fine sites of a unit
block `y'`, are at most `C_D e^{-γ₀ d(w, y')}`, `w` the block of the first point. Proof: as
`exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_le`; the barred inverse by the charge
conjugation (`blockMajorantNorm_inv_blockedOperatorC_neg_transpose_le`,
`isUnit_det_blockedOperatorC_neg_transpose`) from the weighted inverse at `-B`. -/
theorem exists_terminalInputs_legData_chamberPhotonField {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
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
      ∀ (N : ℕ) [NeZero N] [NeZero (L ^ k * N)], ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q P : ℝ) (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ) (e es h Cβ ε : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → es ^ (3 * ε) ≤ cδ →
      ∀ (f : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
      ∀ A ∈ terminalSmall (Fin 3) N P,
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ,
      B = chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
        ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N) αχ →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det ∧
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N))
        (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (-B))
        (chamberSitePhase L k q (-B))).det ∧
      (∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N a.1.1)
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N a.1.1)
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))⁻¹ y y' ≤
        CD * Real.exp (-(γ₀ * (ZMod.torusSupDist y y' : ℝ)))) ∧
      (∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N a.1.1)
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N a.1.1)
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) (fun ν ↦ -(chamberGamma ν)ᵀ)
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (-B)) (chamberSitePhase L k q (-B)))⁻¹ y y' ≤
        CD * Real.exp (-(γ₀ * (ZMod.torusSupDist y y' : ℝ)))) ∧
      (∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N a.1.1) Prod.fst
        (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)) y y' ≤
        CD * Real.exp (-(γ₀ * (ZMod.torusSupDist y y' : ℝ)))) ∧
      (∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N a.1.1) Prod.fst
        (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N)) (fun ν ↦ -(chamberGamma ν)ᵀ)
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (-B)) (chamberSitePhase L k q (-B))) y y' ≤
        CD * Real.exp (-(γ₀ * (ZMod.torusSupDist y y' : ℝ)))) ∧
      (∀ r : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k → ∀ y',
        ∑ e ∈ univ.filter (fun e : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) N e.1.1 = y'),
          ‖(chamberPairQuotient L k sc q α B *
            (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))⁻¹) r e‖ ≤
          CD * Real.exp (-(γ₀ *
            (ZMod.torusSupDist (torusBlockIndex (L ^ k) N r.1.1.1.1) y' : ℝ)))) ∧
      ∀ r : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k → ∀ y',
        ∑ e ∈ univ.filter (fun e : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) N e.1.1 = y'),
          ‖(chamberPairQuotient L k sc q α (-B) *
            (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) (fun ν ↦ -(chamberGamma ν)ᵀ)
              ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q (-B)) (chamberSitePhase L k q (-B)))⁻¹)
            r e‖ ≤
          CD * Real.exp (-(γ₀ *
            (ZMod.torusSupDist (torusBlockIndex (L ^ k) N r.1.1.1.1) y' : ℝ))) := by
  obtain ⟨aF, haF, haF1, 𝒮₁, h𝒮₁, M₁, c₁, hc₁, H₁⟩ :=
    exists_terminalInput_expWeight_sum_mark_chamberPhotonField.{u} hρ hρ1
  obtain ⟨𝒮₂, h𝒮₂, M₂, c₂, hc₂, θ₂, hθ₂, H₂⟩ :=
    exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_le isHermitian_chamberGamma
      chamberGamma_mul_add_chamberGamma_mul hρ hα0 hα1
  have hherm : ∀ ν, (-(chamberGamma ν)ᵀ).IsHermitian := fun ν ↦
    (isHermitian_chamberGamma ν).transpose.neg
  have hcl : ∀ μ ν, -(chamberGamma μ)ᵀ * -(chamberGamma ν)ᵀ +
      -(chamberGamma ν)ᵀ * -(chamberGamma μ)ᵀ = if μ = ν then 2 else 0 := fun μ ν ↦ by
    rw [neg_mul_neg, neg_mul_neg, ← transpose_mul, ← transpose_mul, ← transpose_add, add_comm,
      chamberGamma_mul_add_chamberGamma_mul]
    split_ifs <;> simp
  obtain ⟨𝒮₃, h𝒮₃, M₃, c₃, hc₃, θ₃, hθ₃, H₃⟩ :=
    exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_le hherm hcl hρ hα0 hα1
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ, Cd = 3 * 𝒮₁ + 𝒮₂ * Real.exp (3 * θ₂) + 𝒮₃ * Real.exp (3 * θ₃) :=
    ⟨_, rfl⟩
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : ℝ, γ₀ = min aF (min θ₂ θ₃) := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = max M₁ (max M₂ M₃) := ⟨_, rfl⟩
  obtain ⟨cδ, hcδ⟩ : ∃ cδ : ℝ, cδ = min c₁ (min c₂ (min c₃ (1 / 4))) := ⟨_, rfl⟩
  have hK₂ : 0 ≤ 𝒮₂ * Real.exp (3 * θ₂) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hK₃ : 0 ≤ 𝒮₃ * Real.exp (3 * θ₃) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hCd0 : 0 ≤ Cd := by rw [hCd]; linarith
  have hCd1 : 3 * 𝒮₁ ≤ Cd := by rw [hCd]; linarith
  have hCd2 : 𝒮₂ * Real.exp (3 * θ₂) ≤ Cd := by rw [hCd]; linarith
  have hCd3 : 𝒮₃ * Real.exp (3 * θ₃) ≤ Cd := by rw [hCd]; linarith
  have hCd₁ : 1 ≤ Cd := by linarith
  have hγa : γ₀ ≤ aF := by rw [hγ₀]; exact min_le_left _ _
  have hγ2 : γ₀ ≤ θ₂ := by rw [hγ₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hγ3 : γ₀ ≤ θ₃ := by rw [hγ₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hγ0 : 0 < γ₀ := by rw [hγ₀]; exact lt_min haF (lt_min hθ₂ hθ₃)
  have hM1 : M₁ ≤ M₀ := by rw [hM₀]; exact le_max_left _ _
  have hM2 : M₂ ≤ M₀ := by rw [hM₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : M₃ ≤ M₀ := by rw [hM₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hcδ0 : 0 < cδ := by
    rw [hcδ]; exact lt_min hc₁ (lt_min hc₂ (lt_min hc₃ (by norm_num)))
  have hcδ1 : cδ ≤ c₁ := by rw [hcδ]; exact min_le_left _ _
  have hcδ2 : cδ ≤ c₂ := by rw [hcδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcδ3 : cδ ≤ c₃ := by
    rw [hcδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcδ4 : cδ ≤ 1 / 4 := by
    rw [hcδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨𝒮₁, h𝒮₁, Cd, hCd₁, γ₀, hγ0, hγa.trans haF1, M₀, cδ, hcδ0, hcδ4, fun {CP γP} hCP hγP
    hP CF γF L _ hLo hL1 k hk N _ _ μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q P σ _ ĉ e
    es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ hes3 f αχ A hA t ht B hB ↦ ?_⟩
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb0 : 0 ≤ blockPenaltyCoeff (L : ℝ) k :=
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1'.le)).trans (sub_le_blockPenaltyCoeff hL1' hk)
  have hML : ∀ M', M' ≤ M₀ → M' * ((L ^ k : ℕ) : ℝ) ≤ sc := fun M' hM' ↦
    (mul_le_mul_of_nonneg_right hM' hLk.le).trans hM
  have hec : ∀ c', cδ ≤ c' → es ^ (1 - ε) ≤ 2 * c' := fun c' hc' ↦
    hecδ.trans (mul_le_mul_of_nonneg_left hc' (by norm_num))
  have hμ0 : 0 ≤ μ := (hμm0.trans_le hμm).le
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have hd0 : ∀ y y' : Fin 3 → ZMod N, (0 : ℝ) ≤ (ZMod.torusSupDist y y' : ℝ) :=
    fun _ _ ↦ Nat.cast_nonneg _
  have hfin : ∀ K a : ℝ, K ≤ Cd → γ₀ ≤ a → ∀ y y' : Fin 3 → ZMod N,
      K * Real.exp (-(a * (ZMod.torusSupDist y y' : ℝ))) ≤
        Cd * Real.exp (-(γ₀ * (ZMod.torusSupDist y y' : ℝ))) := fun K a hK ha y y' ↦
    mul_le_mul hK (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ha (hd0 y y'))))
      (Real.exp_pos _).le hCd0
  have hdd0 : ∀ y : Fin 3 → ZMod N, (ZMod.torusSupDist y y : ℝ) = 0 := fun y ↦ by
    rw [ZMod.torusSupDist_self, Nat.cast_zero]
  have hdtri : ∀ x y z : Fin 3 → ZMod N, (ZMod.torusSupDist x z : ℝ) ≤
      (ZMod.torusSupDist x y : ℝ) + (ZMod.torusSupDist y z : ℝ) := fun x y z ↦ by
    rw [← Nat.cast_add, Nat.cast_le]
    exact ZMod.torusSupDist_triangle x y z
  -- the phases on the polydisc
  have hreal : ∀ l, ((chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
      chamberSeamField (L ^ k * N) αχ) l).im = 0 := fun l ↦ by
    simp [chamberPhotonField, chamberSeamField]
  obtain ⟨him, hqt, hph⟩ := abs_im_le_and_norm_chamberSitePhase_le_of_mem_polydisc hLo k N ĉ
    hes0 hh hCβ hesh hqe hĉ (hes3.trans hcδ4) t ht _ hreal
  have eB : chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
      chamberSeamField (L ^ k * N) αχ + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) = B := by
    rw [hB]; abel
  rw [eB] at him hph
  -- the terminal input at `B`
  have K₁ := H₁ hCP hγP hP CF γF L hLo hL1 k hk N μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3 h4
    (hML M₁ hM1) q P σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄
    (hec c₁ hcδ1) f αχ A hA t ht
  have eB₁ : ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + (chamberPhotonField L k N rfl
      (A + fun l ↦ f l.dir) + chamberSeamField (L ^ k * N) αχ) = B := by
    rw [hB]; abel
  have hFt := K₁.1
  have hSt := K₁.2.2.1
  have hHt := K₁.2.2.2
  rw [eB₁] at hFt hSt hHt
  simp only [siteCast_rfl] at hFt hSt hHt
  -- the terminal input at `-B`
  have hA' : -A ∈ terminalSmall (Fin 3) N P := fun p ↦ by
    change |LatticeGauge.Abelian.curl (Pi.single · 1) (-A) p| ≤ P
    rw [map_neg, Pi.neg_apply, abs_neg]
    exact hA p
  have ht' : -t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) :=
    fun c _ ↦ by
      simpa only [Pi.neg_apply, mem_ball_zero_iff, norm_neg] using ht c (Set.mem_univ c)
  have hphn : chamberPhotonField L k N rfl (-A + fun l ↦ (-f) l.dir) =
      -chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) := by
    have h1 : (-A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (-f) l.dir) =
        -(A + fun l ↦ f l.dir) := by
      funext l
      simp only [Pi.add_apply, Pi.neg_apply, neg_add]
    rw [h1, chamberPhotonField_neg]
  have K₁' := H₁ hCP hγP hP CF γF L hLo hL1 k hk N μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3 h4
    (hML M₁ hM1) q P σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄
    (hec c₁ hcδ1) (-f) (-αχ) (-A) hA' (-t) ht'
  have eN : ∑ c, (-t) c • (fun l ↦ (ĉ c l : ℂ)) + (chamberPhotonField L k N rfl
      (-A + fun l ↦ (-f) l.dir) + chamberSeamField (L ^ k * N) (-αχ)) = -B := by
    rw [hphn, chamberSeamField_neg, hB]
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    abel
  have hFN := K₁'.1
  have hW := K₁'.2.1
  rw [eN] at hFN hW
  simp only [siteCast_rfl] at hFN hW
  -- the barred datum by the charge conjugation
  obtain ⟨V, hVV', hV'V, hγV, hVr, hV'r⟩ := exists_chargeConj_chamberGamma_rows_le_one
  have hWb := blockMajorantNorm_inv_blockedOperatorC_neg_transpose_le
    (ZMod.torusCast (L ^ k * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (torusBlockIndex (L ^ k) N) (η := ((L ^ k : ℕ) : ℝ)⁻¹) (b := blockPenaltyCoeff L k) μ
    (linkPhaseC q (-B)) (chamberSitePhase L k q (-B)) sum_smul_bondDirection_standard
    (inv_pos.2 hLk) hVV' hV'V hγV hVr hV'r haF.le hdd0 hdtri hW
  have hFNb := isUnit_det_blockedOperatorC_neg_transpose
    (ZMod.torusCast (L ^ k * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (torusBlockIndex (L ^ k) N) (η := ((L ^ k : ℕ) : ℝ)⁻¹) (b := blockPenaltyCoeff L k) μ
    (linkPhaseC q (-B)) (chamberSitePhase L k q (-B)) sum_smul_bondDirection_standard
    (inv_pos.2 hLk) hVV' hV'V hγV hFN
  have hψn : ∀ x, ‖(((chamberSitePhase L k q (-B) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 := fun x ↦ by
    rw [chamberSitePhase_neg, Pi.inv_apply, inv_inv]
    exact (hph x).2
  have hdecb := blockMajorant_inv_blockedOperatorC_le_and_meanFieldC_le
    (ZMod.torusCast (L ^ k * N)) (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ
    (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹ μ (linkPhaseC q (-B))
    (chamberSitePhase L k q (-B)) hb0 hb1 (by norm_num : (0 : ℝ) ≤ 3 / 2) hψn hWb
  -- the short Hölder rows at `B` and at `-B`
  have hMc : ∀ l, ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
      ‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ) := fun l ↦ by
    rw [le_div_iff₀ hLk, mul_comm]
    exact hĉ t l
  have hMc' : ∀ l, ‖(-∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
      ‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ) := fun l ↦ by
    rw [Pi.neg_apply, norm_neg]
    exact hMc l
  have hqM : |q| * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ)) * ((L ^ k : ℕ) : ℝ) ≤ cδ := by
    rw [mul_assoc, div_mul_cancel₀ _ hLk.ne', ← mul_assoc]
    exact hqt.trans hes3
  have hqP : |q| * P ≤ es * P := mul_le_mul_of_nonneg_right hqe hP0
  have K₂ := H₂ hCP hγP hP CF γF L hLo hL1 k hk N μ hμ0 hμ1 sc K' hNK hdvd hodd hN3 h4
    (hML M₂ hM2) q P es ε P hP0 hes0 hqP hs₄ (hec c₂ hcδ2) f αχ A hA _ _ hMc (hqM.trans hcδ2)
  rw [eB] at K₂
  have K₃ := H₃ hCP hγP hP CF γF L hLo hL1 k hk N μ hμ0 hμ1 sc K' hNK hdvd hodd hN3 h4
    (hML M₃ hM3) q P es ε P hP0 hes0 hqP hs₄ (hec c₃ hcδ3) (-f) (-αχ) (-A) hA' _ _ hMc'
    (hqM.trans hcδ3)
  have eN₃ : chamberPhotonField L k N rfl (-A + fun l ↦ (-f) l.dir) +
      chamberSeamField (L ^ k * N) (-αχ) + -∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) = -B := by
    rw [hphn, chamberSeamField_neg, hB]
    abel
  rw [eN₃] at K₃
  refine ⟨hFt, hFNb, fun y y' ↦ (hSt y y').trans (hfin _ _ (by linarith) hγa y y'),
    fun y y' ↦ (hdecb.1 y y').trans (hfin _ _ (by linarith) hγa y y'),
    fun y y' ↦ (hHt y y').trans (hfin _ _ hCd1 hγa y y'),
    fun y y' ↦ (hdecb.2 y y').trans (hfin _ _ (by linarith) hγa y y'),
    fun r hr y' ↦ ?_, fun r hr y' ↦ ?_⟩
  · exact (sum_norm_le_blockMajorant
      (fun x : {x : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2) //
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k} ↦ torusBlockIndex (L ^ k) N x.1.1.1.1.1)
      (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N a.1.1) _ (a := ⟨r, hr⟩) rfl y').trans
      ((K₂ _ y').trans (hfin _ _ hCd2 hγ2 _ y'))
  · exact (sum_norm_le_blockMajorant
      (fun x : {x : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2) //
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k} ↦ torusBlockIndex (L ^ k) N x.1.1.1.1.1)
      (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N a.1.1) _ (a := ⟨r, hr⟩) rfl y').trans
      ((K₃ _ y').trans (hfin _ _ hCd3 hγ3 _ y'))

/-- WEAKER THAN THE PRINT, said first: as `exists_terminalInputs_legData_chamberPhotonField` (the
constants existential after `ρ` and `α`, not the calibrated `C^F`, `γ^F`; the kernel clause of the
photon constants a hypothesis; the fourth stop condition with `≤`; the charge ceilings); the charge
ceiling `12 s_c e_*^{3ε} ≤ L^k` (the long-pair transport `|U| ≤ 4/3`, l.17631-17642); for a spinor
row and a short pair the two positions are one block (the sum over `o` is twice the print's sum over
`pos(u)`); `|ĉ_c| ≤ M_c` with `ε_c ≥ L^k |q| M_c`; the sets `P_c⁺` contain the unit blocks within
`s_c + L^k` fine units of the support of `ĉ_c` (the print's enlargement of `P_B` to `P_B⁺`, a
hypothesis on the sets); the Hölder window is the carrier's window; the leg positions are
hypotheses; the summed stop clause `hĉ`, `L^k |∑_c t_c ĉ_c| ≤ |t|_∞ C_β / e` on every link, a
hypothesis.
**The derivative line of eq:interacting-leg-first for the stop's leg substitution: the premises
`B_hmaj` and `B_hmaj'` of the reference frame** (QED3.tex 31a47c5 prop:interacting-local-insertions
l.17494-17496, barred and unbarred legs l.17506, proof l.17631-17642; the base of
eq:terminal-common-gauge l.14871-14875; the radius `t_x < t_x^+ = e_*^{3ε}/(√h C_β)`,
l.17919-17935): on the torus `(ℤ/L^k N')³`, for a set `Ω` of fields `x = (θ, A)` with
`|curl A| ≤ P`, every map `c_θ`, the substitution
`Hf x t = pairMap (ev(H_k(B), δ_{α, B})) (ev(H̄_k(B), δ_{α, -B}))` of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField` at
`B = H_k^ph(A + c_θ(θ)) + 𝒞(t) + A_χ`, any `t_c`-derivatives `gF` of it (the premise `B_hF'` of the
frame), positions `pos` of the activity legs and sets `P_c⁺`: for every `x ∈ Ω`, mark `c`,
`|t_b| ≤ t_x`, generator `i` and coarse block `y'`, the row of `gF x c t` summed over `y'` is at
most `C_H ε_c ∑_o ∑_{z ∈ P_c⁺} e^{-γ d(pos_o, z)} e^{-γ d(z, y')}` for every `C_H ≥ 203 M C_D²`
(`M ≥ 1`, `s_c ≤ M L^k`) and `0 ≤ γ ≤ γ₀`: `B_hmaj` in the frame's text, and `B_hmaj'` at `ε_c'`.
Proof: `sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd` at the unbarred datum
(`γ` at `B`) and the barred datum (`-γᵀ` at `-B`, `barMeanFieldC_eq_meanFieldC`), with the inputs
of `exists_terminalInputs_legData_chamberPhotonField`, the fine data along the mark
(`exists_hasDerivAt_fineMaps_and_insertion_le_of_mark`) and the transports
(`norm_transportDeriv_le_and_norm_pairTransport_le`). -/
theorem exists_referenceTail_hmaj_stopLegMap_chamberPhotonField {ρ : ℝ} (hρ : 0 < ρ)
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
      (∀ x ∈ Ω, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update t c w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i))
            j) (t c)) →
      ∀ Mc : ℝ, (∀ c l, |ĉ c l| ≤ Mc) →
      ∀ (Pz : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ →
        Finset (Fin 3 → ZMod N')),
      (∀ x ∈ Ω, ∀ c l, ĉ c l ≠ 0 → ∀ z', L ^ k * ZMod.torusSupDist
        (torusBlockIndex (L ^ k) N' (siteCast hT l.site)) z' ≤ sc + L ^ k → z' ∈ Pz x c) →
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
      ∀ M CH εc γr : ℝ, 1 ≤ M → (sc : ℝ) ≤ M * (L : ℝ) ^ k → 203 * M * CD ^ 2 ≤ CH →
      (L : ℝ) ^ k * |q| * Mc ≤ εc → 0 ≤ γr → γr ≤ γ₀ →
      ∀ x ∈ Ω, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ∀ (i : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
      ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (gF x c t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        CH * εc * ∑ o, ∑ z ∈ Pz x c,
          Real.exp (-(γr * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
            Real.exp (-(γr * (ZMod.torusSupDist z y' : ℝ))) := by
  obtain ⟨𝒮, h𝒮, CD, hCD, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, H⟩ :=
    exists_terminalInputs_legData_chamberPhotonField.{u} hρ hρ1 hα0 hα1
  refine ⟨𝒮, h𝒮, CD, hCD, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, fun {CP γP} hCP hγP hP CF γF L _
    hLo hL1 k hk N' _ T _ hT μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q P αχ σ _ _ ĉ e
    es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ hes3 h12 htx cθ Ω hΩ Hf hHf
    gF hgF Mc hMc Pz hPz posL hpos₁ hposs hposl M CH εc γr hM1 hMsc hCH hεc hγr0 hγr x hx c t
    ht i y' ↦ ?_⟩
  subst hT
  simp only [siteCast_rfl] at hpos₁ hposs hposl hPz hHf
  classical
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hLkn : ((L ^ k : ℕ) : ℝ) = (L : ℝ) ^ k := Nat.cast_pow L k
  have hLk' : (L : ℝ) ^ k ≠ 0 := by rw [← hLkn]; exact hLk.ne'
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb0 : 0 ≤ blockPenaltyCoeff (L : ℝ) k :=
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1'.le)).trans (sub_le_blockPenaltyCoeff hL1' hk)
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have hMc0 : 0 ≤ Mc := (abs_nonneg _).trans (hMc c ⟨0, 0⟩)
  have hε0 : 0 ≤ (L : ℝ) ^ k * |q| * Mc :=
    mul_nonneg (mul_nonneg (by positivity) (abs_nonneg q)) hMc0
  have hsc1 : 1 ≤ sc := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h4)
  -- the line of the mark
  obtain ⟨Bf, hBf⟩ : ∃ Bf : (σ → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      ∀ u, Bf u = chamberPhotonField L k N' rfl
        (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
        ∑ c', u c' • (fun l ↦ (ĉ c' l : ℂ)) + chamberSeamField (L ^ k * N') αχ :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0 : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      A0 = Bf (Function.update t c 0) := ⟨_, rfl⟩
  have hline : ∀ w : ℂ, Bf (Function.update t c w) = w • (fun l ↦ (ĉ c l : ℂ)) + A0 := by
    intro w
    rw [hA0, hBf, hBf, ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c), Function.update_self,
      Function.update_self, zero_smul, zero_add]
    have hsum : ∑ c' ∈ univ.erase c, Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) =
        ∑ c' ∈ univ.erase c, Function.update t c 0 c' • (fun l ↦ (ĉ c' l : ℂ)) :=
      Finset.sum_congr rfl fun c' hc' ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hc'),
          Function.update_of_ne (Finset.ne_of_mem_erase hc')]
    rw [hsum]
    abel
  have hBt : Bf t = t c • (fun l ↦ (ĉ c l : ℂ)) + A0 := by
    rw [← hline (t c), Function.update_eq_self]
  have hlineN : ∀ w : ℂ, -Bf (Function.update t c w) =
      w • (fun l ↦ ((-ĉ c l : ℝ) : ℂ)) + -A0 := fun w ↦ by
    rw [hline w]
    funext l
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg]
    ring
  have hBtN : -Bf t = t c • (fun l ↦ ((-ĉ c l : ℝ) : ℂ)) + -A0 := by
    rw [← hlineN (t c), Function.update_eq_self]
  -- the polydisc at `t`
  have ht' : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) :=
    fun b _ ↦ mem_ball_zero_iff.2 ((ht b).trans_lt htx)
  have hreal : ∀ l, ((chamberPhotonField L k N' rfl
      (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
      chamberSeamField (L ^ k * N') αχ) l).im = 0 := fun l ↦ by
    simp [chamberPhotonField, chamberSeamField]
  obtain ⟨him, hqt, -⟩ := abs_im_le_and_norm_chamberSitePhase_le_of_mem_polydisc hLo k N' ĉ
    hes0 hh hCβ hesh hqe hĉ (hes3.trans hcδ4) t ht' _ hreal
  have eB : chamberPhotonField L k N' rfl
      (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
      chamberSeamField (L ^ k * N') αχ + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) = Bf t := by
    rw [hBf]; abel
  rw [eB] at him
  have hθ0 : 0 ≤ ‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (norm_nonneg t) (div_pos hCβ he).le) hLk.le
  have hB2 : ∀ l, |((t c • (fun l ↦ (ĉ c l : ℂ)) + A0) l).im| ≤
      ‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ) := fun l ↦ by
    rw [← hBt]; exact him l
  have hB2N : ∀ l, |((t c • (fun l ↦ ((-ĉ c l : ℝ) : ℂ)) + -A0) l).im| ≤
      ‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ) := fun l ↦ by
    rw [← hBtN, Pi.neg_apply, Complex.neg_im, abs_neg]; exact him l
  have hq3 : |q| * (3 * sc * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) ≤ 1 / 4 := by
    have e1 : |q| * (3 * sc * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) =
        3 * sc * (|q| * ‖t‖ * (Cβ / e)) / ((L ^ k : ℕ) : ℝ) := by ring
    rw [e1, div_le_iff₀ hLk]
    have h1 := mul_le_mul_of_nonneg_left hqt (by positivity : (0 : ℝ) ≤ 3 * sc)
    linarith
  have hθ3 : (L : ℝ) ^ k * (|q| * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) ≤ 1 / 4 := by
    have e1 : (L : ℝ) ^ k * (|q| * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) =
        |q| * ‖t‖ * (Cβ / e) := by
      rw [hLkn]
      field_simp
    rw [e1]
    exact hqt.trans (hes3.trans hcδ4)
  have hB3 : ∀ l, |q * ((t c • (fun l ↦ (ĉ c l : ℂ)) + A0) l).im| ≤
      |q| * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ)) := fun l ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB2 l) (abs_nonneg q)
  have hB3N : ∀ l, |q * ((t c • (fun l ↦ ((-ĉ c l : ℝ) : ℂ)) + -A0) l).im| ≤
      |q| * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ)) := fun l ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB2N l) (abs_nonneg q)
  -- the inputs at `B`
  obtain ⟨hFt, hFbt, hS, hSb, hH, hHb, hδS, hδSb⟩ := H hCP hγP hP CF γF L hLo hL1 k hk N' μ μm
    hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3 h4 hM q P σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe
    hĉ hcond hP0 hs₄ hecδ hes3 (cθ x.1) αχ x.2 (hΩ x hx) t ht' (Bf t) (hBf t)
  -- the hop rows of both spin families
  have hhop : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a',
      ‖bondHopping chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) a a'‖ ≤
        3 * (ρ + 1) := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ.le]
  have hhopN : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a',
      ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r
        (Fin.last 3) a a'‖ ≤ 3 * (ρ + 1) := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := fun ν ↦ -(chamberGamma ν)ᵀ)
      (fun μ a ↦ (sum_norm_neg_transpose_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans
      (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ.le]
  -- the support of the mark and its enlargement
  obtain ⟨Ps, hPs⟩ : ∃ Ps : Finset (Fin 3 → ZMod N'), Ps = univ.filter (fun z ↦
      ∃ l : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3), ĉ c l ≠ 0 ∧
        (torusBlockIndex (L ^ k) N' l.site = z ∨
          torusBlockIndex (L ^ k) N' (l.site + Pi.single l.dir 1) = z)) := ⟨_, rfl⟩
  have hPsupp : ∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' l.site ∈ Ps ∧
      torusBlockIndex (L ^ k) N' (l.site + Pi.single l.dir 1) ∈ Ps := fun l hl ↦ by
    rw [hPs]
    exact ⟨mem_filter.2 ⟨mem_univ _, l, hl, Or.inl rfl⟩, mem_filter.2 ⟨mem_univ _, l, hl,
      Or.inr rfl⟩⟩
  have hPsuppN : ∀ l, -ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' l.site ∈ Ps ∧
      torusBlockIndex (L ^ k) N' (l.site + Pi.single l.dir 1) ∈ Ps := fun l hl ↦
    hPsupp l fun h0 ↦ hl (by rw [h0, neg_zero])
  have hPP : Ps ⊆ Pz x c := by
    intro z hz
    rw [hPs, mem_filter] at hz
    obtain ⟨-, l, hl, h0 | h0⟩ := hz
    · refine hPz x hx c l hl z ?_
      rw [← h0, ZMod.torusSupDist_self, mul_zero]
      exact Nat.zero_le _
    · refine hPz x hx c l hl z ?_
      rw [← h0]
      refine (EuclideanSpace.mul_torusSupDist_torusCoarse_le (a := L ^ k) (R := N') l.site
        (l.site + Pi.single l.dir 1)).trans (Nat.add_le_add_right ?_ _)
      exact (torusSupDist_le_one_of_faceNeighbour ⟨l.dir, Or.inl rfl⟩).trans hsc1
  -- the fine data along the mark
  obtain ⟨R₁, A₁, A'₁, hR1, hA1, hA'1, hFB, hQ'B⟩ :=
    exists_hasDerivAt_fineMaps_and_insertion_le_of_mark hLo k N' chamberGamma hρ.le hρ1 μ hb0
      hb1 hhop q (ĉ c) (hMc c) hPsupp A0 (t c) (mul_nonneg (abs_nonneg q) hθ0) hB3 hθ3
  obtain ⟨Rb₁, Ab₁, A'b₁, hRb1, hAb1, hA'b1, hFBb, hQ'Bb⟩ :=
    exists_hasDerivAt_fineMaps_and_insertion_le_of_mark hLo k N' (fun ν ↦ -(chamberGamma ν)ᵀ)
      hρ.le hρ1 μ hb0 hb1 hhopN q (fun l ↦ -ĉ c l) (fun l ↦ by rw [abs_neg]; exact hMc c l)
      hPsuppN (-A0) (t c) (mul_nonneg (abs_nonneg q) hθ0) hB3N hθ3
  -- the transports
  obtain ⟨hU1s, hUl, hU1l⟩ := norm_transportDeriv_le_and_norm_pairTransport_le k N' hα0
    hα1.le (ĉ c) (hMc c) (P' := Pz x c) (fun l hl z' hz' ↦ hPz x hx c l hl z' hz') A0 (t c) hθ0
    hB2 hq3 hMsc
  obtain ⟨hUb1s, hUbl, hUb1l⟩ := norm_transportDeriv_le_and_norm_pairTransport_le k N' hα0
    hα1.le (fun l ↦ -ĉ c l) (fun l ↦ by rw [abs_neg]; exact hMc c l) (P' := Pz x c)
    (fun l hl z' hz' ↦ hPz x hx c l (fun h0 ↦ hl (by rw [h0, neg_zero])) z' hz') (-A0) (t c)
    hθ0 hB2N hq3 hMsc
  -- the blocks of a short pair are adjacent
  have hsnd : ∀ y y' : Fin 3 → ZMod (L ^ k * N'), ZMod.torusSupDist y y' ≤ L ^ k →
      ZMod.torusSupDist (torusBlockIndex (L ^ k) N' y) (torusBlockIndex (L ^ k) N' y') ≤ 1 := by
    intro y y' hyy
    refine ZMod.torusSupDist_le_iff.2 fun μ ↦ ?_
    have h1 := mul_natAbs_valMinAbs_torusBlockIndex_sub_le (L := L ^ k) (N := N') y y' μ
    have h2 := (ZMod.natAbs_valMinAbs_le_torusSupDist y y' μ).trans hyy
    have hL1 : 1 ≤ L ^ k := Nat.one_le_iff_ne_zero.2 (pow_ne_zero k (NeZero.ne L))
    by_contra hc
    have h3 : L ^ k * 2 ≤ L ^ k * (torusBlockIndex (L ^ k) N' y μ -
        torusBlockIndex (L ^ k) N' y' μ).valMinAbs.natAbs := Nat.mul_le_mul_left _ (by omega)
    omega
  have hmain := sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd (Hf x)
    (fun _ ↦ gF x c t)
    (fun u ↦ ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC
      (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (linkPhaseC q (Bf u)) i + (μ : ℂ) • 1)
    (fun u ↦ ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC
      (ZMod.torusCast (L ^ k * N')) (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ
      (linkPhaseC q (-Bf u)) i + (μ : ℂ) • 1)
    (fun u ↦ blockAverageUnits (s := Fin 2 ⊕ Fin 2)
      (fun y : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' y.1)
      (fun y ↦ chamberSitePhase L k q (Bf u) y.1))
    (fun u ↦ blockAverageUnits (s := Fin 2 ⊕ Fin 2)
      (fun y : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' y.1)
      (fun y ↦ chamberSitePhase L k q (-Bf u) y.1))
    (fun u ↦ blockLiftUnits (s := Fin 2 ⊕ Fin 2)
      (fun y : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' y.1)
      (fun y ↦ chamberSitePhase L k q (Bf u) y.1))
    (fun u ↦ blockLiftUnits (s := Fin 2 ⊕ Fin 2)
      (fun y : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' y.1)
      (fun y ↦ chamberSitePhase L k q (-Bf u) y.1))
    (fun u (y : HolderPair (L ^ k * N') sc) ↦ pairTransport q (Bf u) y.1.1.1 y.1.2.1)
    (fun u (y : HolderPair (L ^ k * N') sc) ↦ pairTransport q (-Bf u) y.1.1.1 y.1.2.1)
    R₁ Rb₁ A₁ Ab₁ A'₁ A'b₁
    (fun y : HolderPair (L ^ k * N') sc ↦ Complex.I * q *
      (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) y.1.1.1
        (torusOffset y.1.1.1 y.1.2.1)).complexExtend (fun l ↦ (ĉ c l : ℂ)) *
      pairTransport q (t c • (fun l ↦ (ĉ c l : ℂ)) + A0) y.1.1.1 y.1.2.1)
    (fun y : HolderPair (L ^ k * N') sc ↦ Complex.I * q *
      (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) y.1.1.1
        (torusOffset y.1.1.1 y.1.2.1)).complexExtend (fun l ↦ ((-ĉ c l : ℝ) : ℂ)) *
      pairTransport q (t c • (fun l ↦ ((-ĉ c l : ℝ) : ℂ)) + -A0) y.1.1.1 y.1.2.1)
    (fun y : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' y.1)
    Prod.fst (fun y : HolderPair (L ^ k * N') sc ↦ y.1.1) (fun y ↦ y.1.2)
    (fun y ↦ ¬ ZMod.torusSupDist y.1.1.1 y.1.2.1 ≤ L ^ k)
    (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α)
    (fun y y' : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ)) posL c c
    (γ := γ₀) (ε := (L : ℝ) ^ k * |q| * Mc) (CF := CD) (b := blockPenaltyCoeff L k) (M := M)
    (nbr := fun y y' : Fin 3 → ZMod N' ↦ ∃ ν, y' = y + Pi.single ν 1 ∨ y = y' + Pi.single ν 1)
    (P := Ps) (P' := Pz x c)
    (fun u ↦ by
      rw [hHf x u,
        barMeanFieldC_eq_meanFieldC _ _ _ _ _ _ _ _ _ _ sum_smul_bondDirection_standard,
        ← linkPhaseC_neg, ← chamberSitePhase_neg, hBf u]
      rfl)
    (by simp only [hline]; exact hR1) (by simp only [hline]; exact hA1)
    (by simp only [hline]; exact hA'1)
    (fun y ↦ by
      simp only [hline]
      exact Extraction.hasDerivAt_pairTransport_smul_add q _ A0 y.1.1.1 y.1.2.1 (t c))
    hFt (by simp only [hlineN]; exact hRb1) (by simp only [hlineN]; exact hAb1)
    (by simp only [hlineN]; exact hA'b1)
    (fun y ↦ by
      simp only [hlineN]
      exact Extraction.hasDerivAt_pairTransport_smul_add q _ (-A0) y.1.1.1 y.1.2.1 (t c))
    hFbt (hgF x hx c t ht)
    (fun y ↦ by rw [ZMod.torusSupDist_self, Nat.cast_zero])
    (fun y y' y'' ↦ by exact_mod_cast ZMod.torusSupDist_triangle y y' y'')
    hγ₀.le hγ₀1 card_filter_faceNeighbour_le
    (fun z z' hzz ↦ by exact_mod_cast torusSupDist_le_one_of_faceNeighbour hzz) hPP hε0 hCD hM1
    hb0 hb1 (fun y _ ↦ Real.rpow_pos_of_pos (div_pos (lt_max_of_lt_right one_pos) hLk) _)
    (fun y hy ↦ by exact_mod_cast hsnd _ _ (not_not.1 hy))
    (fun y hy ↦ by
      have h1 : ((L ^ k : ℕ) : ℝ) ≤ max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1 :=
        le_max_of_le_left (by exact_mod_cast (not_le.1 hy).le)
      exact Real.one_le_rpow ((one_le_div hLk).2 h1) hα0)
    hpos₁ (fun r hr ↦ hposs r (not_not.1 hr)) hposl hS (fun r hr ↦ hδS r (not_not.1 hr)) hH
    (fun y y' ↦ by rw [hBt]; exact hFB y y') hQ'B (fun y hy ↦ hU1s y (not_not.1 hy))
    (fun y hy ↦ by rw [hBt]; exact hUl y hy) hU1l hSb (fun r hr ↦ hδSb r (not_not.1 hr)) hHb
    (fun y y' ↦ by rw [hBtN]; exact hFBb y y') hQ'Bb (fun y hy ↦ hUb1s y (not_not.1 hy))
    (fun y hy ↦ by rw [hBtN]; exact hUbl y hy) hUb1l i y'
  refine hmain.trans ?_
  have hX : ∀ a b : Fin 3 → ZMod N', Real.exp (-(γ₀ * (ZMod.torusSupDist a b : ℝ))) ≤
      Real.exp (-(γr * (ZMod.torusSupDist a b : ℝ))) := fun a b ↦
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hγr (Nat.cast_nonneg _)))
  have hsum : ∑ o, ∑ z ∈ Pz x c,
      Real.exp (-(γ₀ * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
        Real.exp (-(γ₀ * (ZMod.torusSupDist z y' : ℝ))) ≤
      ∑ o, ∑ z ∈ Pz x c,
        Real.exp (-(γr * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
          Real.exp (-(γr * (ZMod.torusSupDist z y' : ℝ))) :=
    Finset.sum_le_sum fun o _ ↦ Finset.sum_le_sum fun z _ ↦
      mul_le_mul (hX _ _) (hX _ _) (Real.exp_pos _).le (Real.exp_pos _).le
  have hS0 : 0 ≤ ∑ o, ∑ z ∈ Pz x c,
      Real.exp (-(γ₀ * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
        Real.exp (-(γ₀ * (ZMod.torusSupDist z y' : ℝ))) :=
    Finset.sum_nonneg fun o _ ↦ Finset.sum_nonneg fun z _ ↦
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hK0 : 0 ≤ 203 * M * CD ^ 2 := by positivity
  exact mul_le_mul (mul_le_mul hCH hεc hε0 (hK0.trans hCH)) hsum hS0
    (mul_nonneg (hK0.trans hCH) (hε0.trans hεc))

/-- **Witness at a non-constant field, a positive curvature bound and a nonzero probe field** for
`exists_referenceTail_hmaj_stopLegMap_chamberPhotonField` (and so for
`exists_terminalInputs_legData_chamberPhotonField`, whose hypotheses it instantiates): at the data
of `exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_witness` (`ρ = 1`, `α = 1/2`,
`L = 3`, `k = 1`, the window `sc = 3 W`, `K' = 4`, `N = 4 W` with `W` odd and large, `μ = μ₋ = 1`,
one mark with the copy `ĉ = 1`, `e = h = 1`, `C_β = 3`, `ε = 1/2`, `c_θ = 1`, the character `π/e_*`,
the field `A = ∇χ` of `χ(y) = val(y_0)`, not constant, the curvature bound `P > 0`) with the stop
charge `q = e_*` also below `1/(12 W)` and the thresholds of both theorems, the radius
`t_x = e_*^1.5/4 < t_x^+`, `M = W`, `M_c = 1`, the sets `P_c⁺` all unit blocks: the derivatives `gF`
of the leg substitution exist on the polydisc
(`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField` at the radius `2 t_x`), and every
such `gF` satisfies `B_hmaj` with `C_H ε_c = 203 W C_D² · 3 e_*` at the rate `γ₀ > 0`, for every
choice of positions of the legs (one exists: `exists_activityLeg_positions`). -/
theorem exists_referenceTail_hmaj_stopLegMap_chamberPhotonField_witness :
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (sc : ℕ) (q P tx C γ : ℝ), q ≠ 0 ∧
      0 < P ∧ 0 < tx ∧ 0 < γ ∧ ∃ A ∈ terminalSmall (Fin 3) N P, A ⟨0, 0⟩ ≠ A ⟨0, 1⟩ ∧
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 1 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)) (t : Fin 1 → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
          (chamberPairQuotient 3 1 sc q (1 / 2) (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
          (chamberPairQuotient 3 1 sc q (1 / 2) (-(chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))))) →
      (∃ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 1 → (Fin 1 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c : Fin 1, ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update t c w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c t (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i))
            j) (t c))) ∧
      ∀ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 1 → (Fin 1 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c : Fin 1, ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update t c w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c t (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i))
            j) (t c)) →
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
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c : Fin 1, ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ∀ (i : ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (gF x c t (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        C * ∑ o, ∑ z ∈ (univ : Finset (Fin 3 → ZMod N)),
          Real.exp (-(γ * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
            Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ))) := by
  obtain ⟨𝒮, h𝒮, CD, -, γ₀, hγ₀, -, M₀, cδ, hcδ, -, H⟩ :=
    exists_referenceTail_hmaj_stopLegMap_chamberPhotonField.{0} (ρ := 1) one_pos le_rfl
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
  have hN0 : NeZero ((2 * c + 1) * 4) := ⟨by omega⟩
  have hTN : NeZero (3 ^ 1 * ((2 * c + 1) * 4)) := ⟨by omega⟩
  have hK4 : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hF1 : Fact (1 < (2 * c + 1) * 4) := ⟨by omega⟩
  have h𝒮m : 1 ≤ max 𝒮 𝒮' := h𝒮.trans (le_max_left _ _)
  obtain ⟨e₀, he₀, he₀1, -, -, hcond₀, -, hĉ⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 ((2 * c + 1) * 4) (by norm_num) (μm := 1) one_pos h𝒮m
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
      have h3 : 0 ≤ 4 * |Cc| * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 := by positivity
      nlinarith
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
  have htx' : 2 * (es ^ (3 * (1 / 2 : ℝ)) / 4) / 2 <
      es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)) := by
    rw [mul_div_cancel_left₀ _ (two_ne_zero)]
    exact htx
  refine ⟨(2 * c + 1) * 4, hN0, hTN, 3 ^ 1 * (2 * c + 1), es, P, es ^ (3 * (1 / 2 : ℝ)) / 4,
    203 * (2 * c + 1) * CD ^ 2 * (((3 : ℕ) : ℝ) ^ 1 * |es| * 1), γ₀, hes0.ne', hP0, by positivity,
    hγ₀,
    gradient (Pi.single · 1) χ, hA, hne, fun Hf hHf ↦ ⟨?_, fun gF hgF posL hpos₁ hposs hposl x hx
    c' t ht i y' ↦ ?_⟩⟩
  · let _ : ∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2)) := fun _ _ ↦
      IsWellOrder.linearOrder WellOrderingRel
    let _ : ∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2)) := fun _ ↦
      IsWellOrder.linearOrder WellOrderingRel
    obtain ⟨gF, -, -, hgF, -⟩ := H' hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl
      ((2 * c + 1) * 4) (T := 3 ^ 1 * ((2 * c + 1) * 4)) rfl 1 1 one_pos le_rfl le_rfl
      (3 ^ 1 * (2 * c + 1)) 4 hNK hdvd hodd hN3 h4 (hMw M₀' hcM') es (1 / 2) P
      (fun _ ↦ Real.pi / es) (3 ^ 1 * (2 * c + 1)) (Fin 1) (fun _ _ ↦ 1) 1 es 1
      ((3 ^ 1 : ℕ) : ℝ) (1 / 2) (2 * (es ^ (3 * (1 / 2 : ℝ)) / 4)) hes0 hes1 one_pos hCβ hesh
      (by norm_num) hqe hĉ hcond' hP0.le hs₄ hecδ' htx' (fun _ _ ↦ 1)
      {x | x.2 ∈ terminalSmall (Fin 3) ((2 * c + 1) * 4) P} (fun x hx ↦ hx) Hf hHf
    exact ⟨gF, fun x hx c t ht ↦ hgF x hx c t fun b ↦ by
      rw [mul_div_cancel_left₀ _ (two_ne_zero)]; exact ht b⟩
  · have hW1 : (1 : ℝ) ≤ 2 * c + 1 := by
      have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith
    exact H hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl ((2 * c + 1) * 4)
      (T := 3 ^ 1 * ((2 * c + 1) * 4)) rfl 1 1 one_pos le_rfl le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK
      hdvd hodd hN3 h4 (hMw M₀ hcM) es P (fun _ ↦ Real.pi / es) (Fin 1) (fun _ _ ↦ 1) 1 es 1
      ((3 ^ 1 : ℕ) : ℝ) (1 / 2) (es ^ (3 * (1 / 2 : ℝ)) / 4) hes0 hes1 one_pos hCβ hesh
      (by norm_num) hqe hĉ hcond hP0.le hs₄ hecδ hes3 h12 htx (fun _ _ ↦ 1)
      {x | x.2 ∈ terminalSmall (Fin 3) ((2 * c + 1) * 4) P} (fun x hx ↦ hx) Hf hHf gF hgF 1
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ univ) (fun _ _ _ _ _ _ _ ↦ mem_univ _) posL hpos₁ hposs
      hposl (2 * c + 1) _ _ γ₀ hW1 (le_of_eq (by push_cast; ring)) le_rfl le_rfl hγ₀.le le_rfl x hx
      c' t ht i y'

/-- **The reach hypothesis of `B_hmaj`, `B_hmaj'`, `B_hmajM` at the carrier's sets** `P_c⁺`
(QED3.tex 31a47c5 l.17481, l.17505: `P_B⁺` the blocks within `M + 1` of `P_B`; RV268 (d)): for the
blocks `Q` of the support of a copy `ĉ` (`referenceTail_hPc_hQc_admittedPlacement`) and
`P⁺ = {y : d(y, Q) ≤ M + 1}`, every unit block `z'` within `s_c + L^k` fine units of the block of a
support link of `ĉ` lies in `P⁺`, when `s_c ≤ L^k M`. A frame-object corollary: its hypotheses are
the definitions of the frame's sets and the window. -/
theorem reach_of_admittedPlacement (n N₁ M sc : ℕ) [NeZero n] [NeZero N₁] (hsc : sc ≤ n * M)
    (ĉ : LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℝ)
    (Qz Pz : Finset (Fin 3 → ZMod N₁))
    (hQz : Qz = Finset.image (EuclideanSpace.torusCoarse n N₁)
      ((univ : Finset (Fin 3 → ZMod (n * N₁))).filter fun y ↦
        ∃ μ, ĉ ⟨y, μ⟩ ≠ 0 ∨ ĉ ⟨y - Pi.single μ 1, μ⟩ ≠ 0))
    (hPz : Pz = (univ : Finset (Fin 3 → ZMod N₁)).filter fun y ↦
      ∃ b ∈ Qz, ZMod.torusSupDist y b ≤ M + 1) :
    ∀ l : LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3), ĉ l ≠ 0 → ∀ z',
      n * ZMod.torusSupDist (torusBlockIndex n N₁ l.site) z' ≤ sc + n → z' ∈ Pz := by
  intro l hl z' hz'
  have hb : torusBlockIndex n N₁ l.site ∈ Qz := by
    rw [hQz, torusBlockIndex_eq_torusCoarse]
    refine mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, l.dir, Or.inl ?_⟩)
    exact hl
  have hd : ZMod.torusSupDist (torusBlockIndex n N₁ l.site) z' ≤ M + 1 := by
    have h1 : n * ZMod.torusSupDist (torusBlockIndex n N₁ l.site) z' ≤ n * (M + 1) := by
      rw [mul_add, mul_one]; omega
    exact Nat.le_of_mul_le_mul_left h1 (NeZero.pos n)
  rw [hPz]
  exact mem_filter.2 ⟨mem_univ _, _, hb, by rw [ZMod.torusSupDist_comm]; exact hd⟩

/-- **Witness at a nonzero copy** for `reach_of_admittedPlacement`: at `L^k = 3`, `N₁ = 4`,
`M = 1`, `s_c = 3` and the copy `ĉ = 1` on every link, with the frame's sets `Q`, `P⁺` by their
definitions. -/
theorem reach_of_admittedPlacement_witness :
    ∀ l : LatticeLink (Fin 3 → ZMod (3 * 4)) (Fin 3), ∀ z',
      3 * ZMod.torusSupDist (torusBlockIndex 3 4 l.site) z' ≤ 3 + 3 →
      z' ∈ (univ : Finset (Fin 3 → ZMod 4)).filter fun y ↦
        ∃ b ∈ Finset.image (EuclideanSpace.torusCoarse 3 4)
          ((univ : Finset (Fin 3 → ZMod (3 * 4))).filter fun y ↦
            ∃ μ, (fun _ ↦ (1 : ℝ)) (⟨y, μ⟩ : LatticeLink (Fin 3 → ZMod (3 * 4)) (Fin 3)) ≠ 0 ∨
              (fun _ ↦ (1 : ℝ))
                (⟨y - Pi.single μ 1, μ⟩ : LatticeLink (Fin 3 → ZMod (3 * 4)) (Fin 3)) ≠ 0),
          ZMod.torusSupDist y b ≤ 1 + 1 := fun l z' h ↦
  reach_of_admittedPlacement 3 4 1 3 le_rfl (fun _ ↦ 1) _ _ rfl rfl l one_ne_zero z' h

/-- **The witness of `exists_referenceTail_hmaj_stopLegMap_chamberPhotonField` with the positions
inside** (RV268 D3): as `exists_referenceTail_hmaj_stopLegMap_chamberPhotonField_witness`, with
`B_hmaj` holding at the positions of `exists_activityLeg_positions`, so that no universally
quantified object of the witness is left uninhabited. -/
theorem exists_referenceTail_hmaj_stopLegMap_chamberPhotonField_witness_pos :
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (sc : ℕ) (q P tx C γ : ℝ), q ≠ 0 ∧
      0 < P ∧ 0 < tx ∧ 0 < γ ∧ ∃ A ∈ terminalSmall (Fin 3) N P, A ⟨0, 0⟩ ≠ A ⟨0, 1⟩ ∧
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (Fin 1 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)) (t : Fin 1 → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
          (chamberPairQuotient 3 1 sc q (1 / 2) (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun y ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl y))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q))))
          (chamberPairQuotient 3 1 sc q (1 / 2) (-(chamberPhotonField 3 1 N rfl
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ (fun _ _ ↦ (1 : ℝ)) x.1 l.dir) +
              ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q)))))) →
      (∃ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 1 → (Fin 1 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c : Fin 1, ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update t c w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c t (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i))
            j) (t c))) ∧
      ∀ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Fin 1 → (Fin 1 → ℂ) →
          (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) |
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c : Fin 1, ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update t c w)
              (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c t (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i))
            j) (t c)) →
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
          x.2 ∈ terminalSmall (Fin 3) N P}, ∀ c : Fin 1, ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ∀ (i : ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (gF x c t (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        C * ∑ o, ∑ z ∈ (univ : Finset (Fin 3 → ZMod N)),
          Real.exp (-(γ * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
            Real.exp (-(γ * (ZMod.torusSupDist z y' : ℝ))) := by
  obtain ⟨N, hN, hTN, sc, q, P, tx, C, γ, hq, hP, htx, hγ, A, hA, hne, H⟩ :=
    exists_referenceTail_hmaj_stopLegMap_chamberPhotonField_witness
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
  exact ⟨N, hN, hTN, sc, q, P, tx, C, γ, hq, hP, htx, hγ, A, hA, hne, fun Hf hHf ↦
    ⟨(H Hf hHf).1, fun gF hgF ↦ ⟨posL, h1', h2', h3', (H Hf hHf).2 gF hgF posL h1' h2' h3'⟩⟩⟩

end AbelianGauge

/-- info:
'AbelianGauge.exists_terminalInputs_legData_chamberPhotonField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_terminalInputs_legData_chamberPhotonField

/-- info:
'AbelianGauge.exists_referenceTail_hmaj_stopLegMap_chamberPhotonField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceTail_hmaj_stopLegMap_chamberPhotonField

/-- info:
'AbelianGauge.exists_referenceTail_hmaj_stopLegMap_chamberPhotonField_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_referenceTail_hmaj_stopLegMap_chamberPhotonField_witness

/-- info:
'AbelianGauge.reach_of_admittedPlacement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.reach_of_admittedPlacement

/-- info:
'AbelianGauge.reach_of_admittedPlacement_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.reach_of_admittedPlacement_witness

/-- info:
'AbelianGauge.exists_referenceTail_hmaj_stopLegMap_chamberPhotonField_witness_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceTail_hmaj_stopLegMap_chamberPhotonField_witness_pos
