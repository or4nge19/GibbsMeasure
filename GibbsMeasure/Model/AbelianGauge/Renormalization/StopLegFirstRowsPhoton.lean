/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLegFirstRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelColumns

/-!
# The first line of the leg bounds at the photon base of the stop

QED3.tex 31a47c5, prop:interacting-local-insertions, the first line of eq:interacting-leg-first
(l.17494, barred and unbarred legs l.17506; proof l.17610-17618) at the complex connection
`B = H_k^ph(A + c) + 𝒞(t) + A_χ` of the stop (eq:terminal-common-gauge l.14871-14875, the marks
l.17919-17935): the decays of `H_k(B)` and of the short Hölder rows of `F_k(B)⁻¹`
(eq:interacting-terminal-input l.17394-17414) and, by the charge conjugation and `B ↦ -B`, of the
barred ones (l.17431-17434), assembled by `sum_norm_repr_pairMap_evalMatrix_chamberPairQuotient_le`.

* `AbelianGauge.chamberPhotonField_neg`, `AbelianGauge.chamberSeamField_neg`: the photon field and
  the seam are odd.
* `AbelianGauge.exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_le`: the first line at
  every point of the open polydisc of the marks, at every real block field with `|curl A| ≤ P`.

## References

* QED3.tex 31a47c5: l.14864-14877, l.17394-17447, l.17488-17508, l.17610-17618, l.17919-17935.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Kronecker

universe u v

namespace AbelianGauge

/-- The photon field is odd in the block field. -/
theorem chamberPhotonField_neg (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberPhotonField L k N hT (-A) = -chamberPhotonField L k N hT A := by
  funext l
  simp only [chamberPhotonField, map_neg, Pi.neg_apply, Complex.ofReal_neg]

/-- The seam is odd in the character: `A_{-α_χ} = -A_{α_χ}`. -/
theorem chamberSeamField_neg (T : ℕ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    chamberSeamField T (-αχ) = -chamberSeamField T αχ := by
  funext l
  simp only [chamberSeamField, map_neg, Pi.neg_apply, Complex.ofReal_neg]

/-- WEAKER THAN THE PRINT, said first: the constants (`𝒮` of
`exists_terminalInput_expWeight_sum_mark_chamberPhotonField`, the line constant `C_L`, the rate
`γ₀`, `M₀`, `c_δ`) are existential after `ρ` and `α`, not the calibrated `C^F`, `γ^F` of
l.17382-17386 (here `C_L = (3/2)(3𝒮₁ + 𝒮₂ e^{3ϑ₂} + 𝒮₃ e^{3ϑ₃})` and `γ₀ = min(a, ϑ₂, ϑ₃)` from the
decay of `H_k` at rate `a` and the two short-pair decays at rates `ϑ₂`, `ϑ₃`); the kernel clause of
the photon constants is a hypothesis; the fourth stop condition with `≤`; the readings
`e_*^{1-ε} ≤ 2 c_δ`, `e_*^{3ε} ≤ c_δ` and `3 s_c e_*^{3ε} ≤ L^k` (charge ceilings); the Hölder
window is the carrier's window `s_c ≥ M₀ L^k`; the positions of the legs are hypotheses.
**The first line of eq:interacting-leg-first at the photon base of the stop** (QED3.tex 31a47c5
prop:interacting-local-insertions, l.17494, for barred and unbarred legs, l.17506; proof
l.17610-17618; at `B = H_k^ph(A + c) + 𝒞(t) + A_χ`, eq:terminal-common-gauge l.14871-14875, on the
open polydisc `|t_c| < t_x^+ = e_*^{3ε}/(√h C_β)` of the marks, l.17919-17935). For odd `L > 1`,
`k ≥ 1`, every real block field `A` with `|curl A| ≤ P`, every constant `c`, character `α_χ`, every
`t` in the polydisc and positions `pos` of the activity legs (the block of the site for a spinor
leg, of the first point for a short pair, of the two points for a long pair): the coefficient row
of every generator of the substitution `pairMap (ev(H_k(B), δ_{α,B})) (ev(H̄_k(B), δ_{α,-B}))`,
summed over a coarse block `y'`, is at most `3 C_L ∑_o e^{-γ₀ d(pos_o, y')}`, `d` the periodic sup
distance. Proof: `|H_k(B)| ≤ 3𝒮₁ e^{-a d}` and the weighted inverse at `-B`
(`exists_terminalInput_expWeight_sum_mark_chamberPhotonField` at the data and at the negated
data), the barred map by the charge conjugation
(`blockMajorant_barMeanFieldC_le_of_blockMajorantNorm_expWeight_inv`), the short Hölder rows at
`B` and at `-B` for the spin families `γ` and `-γᵀ`
(`exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_le`), the phases and the
imaginary part on the polydisc (`abs_im_le_and_norm_chamberSitePhase_le_of_mem_polydisc`), the long
pairs by `|U| ≤ 3` and the assembly `sum_norm_repr_pairMap_evalMatrix_chamberPairQuotient_le`. -/
theorem exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_le {ρ : ℝ} (hρ : 0 < ρ)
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
      ∀ (N : ℕ) [NeZero N] [NeZero (L ^ k * N)], ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q P : ℝ) [LinearOrder (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ) (e es h Cβ ε : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → es ^ (3 * ε) ≤ cδ →
      3 * (sc : ℝ) * es ^ (3 * ε) ≤ ((L ^ k : ℕ) : ℝ) →
      ∀ (f : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
      ∀ A ∈ terminalSmall (Fin 3) N P,
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ,
      B = chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
        ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N) αχ →
      ∀ posL : ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 3 → ZMod N,
      (∀ (a : ChamberSite (L ^ k * N) × (Fin 2 ⊕ Fin 2)) o,
        posL (Sum.inl a) o = torusBlockIndex (L ^ k) N a.1.1) →
      (∀ r : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k → ∀ o,
          posL (Sum.inr r) o = torusBlockIndex (L ^ k) N r.1.1.1.1) →
      (∀ r : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2),
        ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k →
          posL (Sum.inr r) 0 = torusBlockIndex (L ^ k) N r.1.1.1.1 ∧
            posL (Sum.inr r) 1 = torusBlockIndex (L ^ k) N r.1.1.2.1) →
      ∀ (i : ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (ExteriorAlgebra.pairMap
            (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
              (chamberPairQuotient L k sc q α B))
            (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
              (chamberPairQuotient L k sc q α (-B)))
            (Pi.basisFun ℂ (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        3 * CL * ∑ o, Real.exp (-(γ₀ * (ZMod.torusSupDist (posL (ofLex i).1 o) y' : ℝ))) := by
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
  have hK₁ : 0 ≤ 3 * 𝒮₁ := by linarith
  have hK₂ : 0 ≤ 𝒮₂ * Real.exp (3 * θ₂) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hK₃ : 0 ≤ 𝒮₃ * Real.exp (3 * θ₃) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hCd0 : 0 ≤ Cd := by rw [hCd]; linarith
  have hCd1 : 3 * 𝒮₁ ≤ Cd := by rw [hCd]; linarith
  have hCd2 : 𝒮₂ * Real.exp (3 * θ₂) ≤ Cd := by rw [hCd]; linarith
  have hCd3 : 𝒮₃ * Real.exp (3 * θ₃) ≤ Cd := by rw [hCd]; linarith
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
  refine ⟨𝒮₁, h𝒮₁, 3 / 2 * Cd, mul_nonneg (by norm_num) hCd0, γ₀, hγ0, hγa.trans haF1, M₀, cδ,
    hcδ0, hcδ4, fun {CP γP} hCP hγP hP CF γF L _ hLo hL1 k hk N _ _ μ μm hμm0 hμm hμ1 sc K' _ hNK
    hdvd hodd hN3 h4 hM q P _ _ σ _ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄
    hecδ hes3 h3sc f αχ A hA t ht B hB posL hpos₁ hposs hposl i y' ↦ ?_⟩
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
  -- the phases and the imaginary part on the polydisc
  have hreal : ∀ l, ((chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
      chamberSeamField (L ^ k * N) αχ) l).im = 0 := fun l ↦ by
    simp [chamberPhotonField, chamberSeamField]
  obtain ⟨him, hqt, hph⟩ := abs_im_le_and_norm_chamberSitePhase_le_of_mem_polydisc hLo k N ĉ
    hes0 hh hCβ hesh hqe hĉ (hes3.trans hcδ4) t ht _ hreal
  have eB : chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
      chamberSeamField (L ^ k * N) αχ + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) = B := by
    rw [hB]; abel
  rw [eB] at him hph
  -- the field map at `B`
  have K₁ := H₁ hCP hγP hP CF γF L hLo hL1 k hk N μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3 h4
    (hML M₁ hM1) q P σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄
    (hec c₁ hcδ1) f αχ A hA t ht
  have eB₁ : ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + (chamberPhotonField L k N rfl
      (A + fun l ↦ f l.dir) + chamberSeamField (L ^ k * N) αχ) = B := by
    rw [hB]; abel
  have hH := K₁.2.2.2
  rw [eB₁] at hH
  simp only [siteCast_rfl] at hH
  -- the weighted inverse at `-B`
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
  have hW := K₁'.2.1
  rw [eN, linkPhaseC_neg, chamberSitePhase_neg] at hW
  simp only [siteCast_rfl] at hW
  obtain ⟨V, hVV', hV'V, hγV, hVr, hV'r⟩ := exists_chargeConj_chamberGamma_rows_le_one
  have hdd0 : ∀ y : Fin 3 → ZMod N, (ZMod.torusSupDist y y : ℝ) = 0 := fun y ↦ by
    rw [ZMod.torusSupDist_self, Nat.cast_zero]
  have hdtri : ∀ x y z : Fin 3 → ZMod N, (ZMod.torusSupDist x z : ℝ) ≤
      (ZMod.torusSupDist x y : ℝ) + (ZMod.torusSupDist y z : ℝ) := fun x y z ↦ by
    rw [← Nat.cast_add, Nat.cast_le]
    exact ZMod.torusSupDist_triangle x y z
  have hHb := fun y y' ↦ blockMajorant_barMeanFieldC_le_of_blockMajorantNorm_expWeight_inv
    (ZMod.torusCast (L ^ k * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N)
    (η := ((L ^ k : ℕ) : ℝ)⁻¹) (b := blockPenaltyCoeff L k) μ (linkPhaseC q B)
    (chamberSitePhase L k q B) sum_smul_bondDirection_standard (inv_pos.2 hLk) hb0 hb1 hVV' hV'V
    hγV hVr hV'r haF.le (d := fun y y' : Fin 3 → ZMod N ↦ (ZMod.torusSupDist y y' : ℝ)) hdd0
    hdtri (by norm_num : (0 : ℝ) ≤ 3 / 2) (fun x ↦ (hph x).2) hW y y'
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
  -- the assembly
  have hθ₁ : 0 ≤ ‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (norm_nonneg t) (div_pos hCβ he).le) hLk.le
  have hq3 : |q| * (3 * sc * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) ≤ 1 := by
    have e1 : |q| * (3 * sc * (‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ))) =
        3 * sc * (|q| * ‖t‖ * (Cβ / e)) / ((L ^ k : ℕ) : ℝ) := by ring
    rw [e1, div_le_one hLk]
    exact (mul_le_mul_of_nonneg_left hqt (by positivity)).trans h3sc
  refine (sum_norm_repr_pairMap_evalMatrix_chamberPairQuotient_le (ρ := ρ) (μ := μ) hα0 L hL1 k
    hk N sc B hθ₁ hCd0 him hq3
    (E := fun y y' ↦ Real.exp (-(γ₀ * (ZMod.torusSupDist y y' : ℝ))))
    (fun _ _ ↦ (Real.exp_pos _).le) (fun x ↦ (hph x).1) (fun x ↦ (hph x).2)
    (fun y y' ↦ (hH y y').trans (hfin _ _ hCd1 hγa y y'))
    (fun y y' ↦ (hHb y y').trans (hfin _ _ (by linarith) hγa y y'))
    (fun y y' ↦ (K₂ y y').trans (hfin _ _ hCd2 hγ2 y y'))
    (fun y y' ↦ (K₃ y y').trans (hfin _ _ hCd3 hγ3 y y')) posL hpos₁ hposs hposl i y').trans
    (le_of_eq ?_)
  ring

/-- WEAKER THAN THE PRINT, said first: as
`exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_le` (the constants existential after
`ρ` and `α`, not the calibrated `C^F`, `γ^F`; the kernel clause of the photon constants a
hypothesis; the fourth stop condition with `≤`; the readings `e_*^{1-ε} ≤ 2 c_δ`, `e_*^{3ε} ≤ c_δ`,
`3 s_c e_*^{3ε} ≤ L^k`; the Hölder window is the carrier's window; the positions are hypotheses).
**The first line of eq:interacting-leg-first for the stop's leg substitution at every field of the
stop, on the closed polydisc of radius `t_x`, and the premises `B_hleg`, `B_hfix` of the reference
frame** (QED3.tex 31a47c5 prop:interacting-local-insertions l.17494, l.17506, and its weighted row
l.17619-17629 with `h_L ≥ 6 C_L (24/γ^F)³`; the base of eq:terminal-common-gauge l.14871-14875; the
radius `t_x < t_x^+ = e_*^{3ε}/(√h C_β)`, l.17919-17935): on the torus `(ℤ/L^k N')³`, for a set `Ω`
of fields `x = (θ, A)` with `|curl A| ≤ P`, every map `c_θ`, the substitution
`Hf x t = pairMap (ev(H_k(B), δ_{α, B})) (ev(H̄_k(B), δ_{α, -B}))` of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField` at
`B = H_k^ph(A + c_θ(θ)) + 𝒞(t) + A_χ` and positions `pos` of the activity legs: for every `x ∈ Ω`
and `|t_b| ≤ t_x`, every coefficient row summed over a coarse block `y'` is at most
`3 C_L ∑_o e^{-γ₀ d(pos_o, y')}`; and for every polymer data `𝒳`, `supp`, `e_X` of the frame with
`e_X(j) ≤ d(pos_o, π'(j))` on the supports (`B_heX`), every `0 < γ^F ≤ γ₀`, `0 ≤ ϑ₀ ≤ γ^F/2` and
`h_L ≥ 6 C_L (24/γ^F)³`, the premises `B_hleg` and `B_hfix` in the frame's text. Proof:
`exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_le` at `T = L^k N'` and
`referenceTail_hleg_hfix_of_legRows`. -/
theorem exists_sum_norm_repr_stopLegMap_chamberPhotonField_le {ρ : ℝ} (hρ : 0 < ρ)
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
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ∀ (i : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
        ∑ j ∈ univ.filter
            (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
          ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
          3 * CL * ∑ o, Real.exp (-(γ₀ * (ZMod.torusSupDist (posL (ofLex i).1 o) y' : ℝ)))) ∧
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
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
        ∑ j, ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (Hf x t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ *
            Real.exp (ϑ₀ * eX x X j) ≤ hLc) ∧
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j,
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (Hf x t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ *
            Real.exp (ϑ₀ * eX x X j) ≤ Real.exp (-(gF / 4 * eX x X j)) * hLc) := by
  obtain ⟨𝒮, h𝒮, CL, hCL, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, H⟩ :=
    exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_le.{u} hρ hρ1 hα0 hα1
  refine ⟨𝒮, h𝒮, CL, hCL, γ₀, hγ₀, hγ₀1, M₀, cδ, hcδ, hcδ4, fun {CP γP} hCP hγP hP CF γF L _
    hLo hL1 k hk N' _ T _ hT μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q P αχ _ _ σ _ ĉ e
    es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ hes3 h3sc htx cθ Ω hΩ Hf hHf
    posL hpos₁ hposs hposl ↦ ?_⟩
  subst hT
  simp only [siteCast_rfl] at hpos₁ hposs hposl
  have line1 : ∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ∀ (i : ActivityLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
      ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (Hf x t (Pi.basisFun ℂ (ActivityLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        3 * CL * ∑ o, Real.exp (-(γ₀ * (ZMod.torusSupDist (posL (ofLex i).1 o) y' : ℝ))) := by
    intro x hx t ht i y'
    have ht' : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) :=
      fun c _ ↦ mem_ball_zero_iff.2 ((ht c).trans_lt htx)
    rw [hHf x t]
    simp only [siteCast_rfl]
    exact H hCP hγP hP CF γF L hLo hL1 k hk N' μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3 h4 hM q
      P σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ hes3 h3sc (cθ x.1) αχ
      x.2 (hΩ x hx) t ht' _ rfl posL hpos₁ hposs hposl i y'
  exact ⟨line1, fun Pg 𝒳 supp eX heX gF ϑ₀ hLc hgF hgγ hϑ₀ hϑ hL ↦
    referenceTail_hleg_hfix_of_legRows
      (Pi.basisFun ℂ (ActivityLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) Hf Ω tx
      (fun j ↦ (ofLex j).1.1) (fun i o ↦ posL (ofLex i).1 o) hCL line1 𝒳 supp eX heX hgF
      (hgγ.trans hγ₀1) hgγ hϑ₀ hϑ hL⟩

/-- **Positions of the activity legs** (QED3.tex 31a47c5 l.17457-17459, l.17610-17614): the block of
the site for a spinor leg, the block of the first point (twice) for a short pair (sup distance at
most `L^k`), the blocks of the first and of the second point for a long pair. -/
theorem exists_activityLeg_positions (L k N sc : ℕ) [NeZero L] [NeZero N] [NeZero (L ^ k * N)] :
    ∃ posL : ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 3 → ZMod N,
      (∀ (a : ChamberSite (L ^ k * N) × (Fin 2 ⊕ Fin 2)) o,
        posL (Sum.inl a) o = torusBlockIndex (L ^ k) N a.1.1) ∧
      (∀ r : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k → ∀ o,
          posL (Sum.inr r) o = torusBlockIndex (L ^ k) N r.1.1.1.1) ∧
      ∀ r : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2),
        ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k →
          posL (Sum.inr r) 0 = torusBlockIndex (L ^ k) N r.1.1.1.1 ∧
            posL (Sum.inr r) 1 = torusBlockIndex (L ^ k) N r.1.1.2.1 := by
  refine ⟨fun v o ↦ Sum.elim (fun a ↦ torusBlockIndex (L ^ k) N a.1.1)
    (fun r ↦ if ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k ∨ o = 0 then
      torusBlockIndex (L ^ k) N r.1.1.1.1 else torusBlockIndex (L ^ k) N r.1.1.2.1) v,
    fun a o ↦ rfl, fun r hr o ↦ ?_, fun r hr ↦ ⟨?_, ?_⟩⟩
  · simp [hr]
  · simp
  · simp [hr]

/-- **Witness at a non-constant field, a positive curvature bound and a nonzero probe field** for
`exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_le` (so also for
`exists_sum_norm_repr_stopLegMap_chamberPhotonField_le`, whose further hypotheses are the
definitions of `Hf`, `Ω` and `t_x < t_x^+`): at `ρ = 1`, `α = 1/2`, `L = 3`, `k = 1`, the window
`sc = 3 W`, `K' = 4` with the odd `W = 2 ⌈max(M₀, 5)⌉ + 1`, `N = 4 W`, `μ = μ₋ = 1`, the photon
constants of `exists_photonConstants`, `C^F = γ^F = 1`, one mark with the copy `ĉ = 1` on every
link, `e = h = 1`, `C_β = 3`, `ε = 1/2`, the stop charge `q = e_* = min(e₀, c_δ², 1/(3W))` (`e₀`
of `sum_mark_polydisc_hypotheses_witness`), the character `π/e_*`, the curvature bound
`P = e_*^{-1/2}/(4 |C_cal| N² + 1) > 0`, the field `A = ∇χ` of the coordinate potential
`χ(y) = val(y_0)` (not constant: `1` on the link `(0, e_0)`, `0` on `(0, e_1)`) and the constant
`c = 1`: every hypothesis holds, so the first line holds on the polydisc of radius
`t_x^+ = e_*^{3/2}/3` for every choice of positions of the legs (one exists:
`exists_activityLeg_positions`). -/
theorem exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_witness :
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (sc : ℕ) (q P R CL γ₀ : ℝ), q ≠ 0 ∧
      0 < P ∧ 0 < R ∧ 0 < γ₀ ∧ ∃ A ∈ terminalSmall (Fin 3) N P, A ⟨0, 0⟩ ≠ A ⟨0, 1⟩ ∧
      ∀ [LinearOrder (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))],
      ∀ t ∈ Set.univ.pi fun _ : Fin 1 ↦ Metric.ball (0 : ℂ) R,
      ∀ B : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) → ℂ,
      B = chamberPhotonField 3 1 N rfl (A + fun _ ↦ (1 : ℝ)) +
        ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
        chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q) →
      ∀ posL : ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 3 → ZMod N,
      (∀ (a : ChamberSite (3 ^ 1 * N) × (Fin 2 ⊕ Fin 2)) o,
        posL (Sum.inl a) o = torusBlockIndex (3 ^ 1) N a.1.1) →
      (∀ r : HolderPair (3 ^ 1 * N) sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ 3 ^ 1 → ∀ o,
          posL (Sum.inr r) o = torusBlockIndex (3 ^ 1) N r.1.1.1.1) →
      (∀ r : HolderPair (3 ^ 1 * N) sc × (Fin 2 ⊕ Fin 2),
        ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ 3 ^ 1 →
          posL (Sum.inr r) 0 = torusBlockIndex (3 ^ 1) N r.1.1.1.1 ∧
            posL (Sum.inr r) 1 = torusBlockIndex (3 ^ 1) N r.1.1.2.1) →
      ∀ (i : ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N),
      ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (ExteriorAlgebra.pairMap
            (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] 1 (torusBlockIndex (3 ^ 1) N) ((3 ^ 1 : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff 3 1) 1 (linkPhaseC q B) (chamberSitePhase 3 1 q B))
              (chamberPairQuotient 3 1 sc q (1 / 2) B))
            (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] 1 (torusBlockIndex (3 ^ 1) N) ((3 ^ 1 : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff 3 1) 1 (linkPhaseC q B) (chamberSitePhase 3 1 q B))
              (chamberPairQuotient 3 1 sc q (1 / 2) (-B)))
            (Pi.basisFun ℂ (ActivityLeg (3 ^ 1 * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        3 * CL * ∑ o, Real.exp (-(γ₀ * (ZMod.torusSupDist (posL (ofLex i).1 o) y' : ℝ))) := by
  obtain ⟨𝒮, h𝒮, CL, -, γ₀, hγ₀, -, M₀, cδ, hcδ, -, H⟩ :=
    exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_le.{0} (ρ := 1) one_pos le_rfl
      (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨CP, γP, hCP, hγP, -, hP, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one 3 ⟨1, by norm_num⟩ (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈max M₀ 5⌉₊ := ⟨_, rfl⟩
  have hc5 : 5 ≤ c := by
    have h1 : (5 : ℝ) ≤ c := by rw [hc]; exact (le_max_right _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hcM : M₀ ≤ c := by rw [hc]; exact (le_max_left _ _).trans (Nat.le_ceil _)
  have hN0 : NeZero ((2 * c + 1) * 4) := ⟨by omega⟩
  have hTN : NeZero (3 ^ 1 * ((2 * c + 1) * 4)) := ⟨by omega⟩
  have hK4 : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hF1 : Fact (1 < (2 * c + 1) * 4) := ⟨by omega⟩
  obtain ⟨e₀, he₀, he₀1, -, -, hcond₀, -, hĉ⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 ((2 * c + 1) * 4) (by norm_num) (μm := 1) one_pos h𝒮
  have hsc0 : (0 : ℝ) < 3 * (2 * c + 1) := by positivity
  obtain ⟨es, hes⟩ : ∃ es : ℝ, es = min e₀ (min (cδ ^ 2) (1 / (3 * (2 * c + 1)))) := ⟨_, rfl⟩
  have hes0 : 0 < es := by
    rw [hes]; exact lt_min he₀ (lt_min (pow_pos hcδ 2) (by positivity))
  have hese₀ : es ≤ e₀ := by rw [hes]; exact min_le_left _ _
  have hesc : es ≤ cδ ^ 2 := by rw [hes]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hess : es ≤ 1 / (3 * (2 * c + 1)) := by
    rw [hes]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hes1 : es ≤ 1 := hese₀.trans he₀1
  have hesh : es ≤ 1 * √1 := by rw [Real.sqrt_one, one_mul]; exact hes1
  have hqe : |es| ≤ es := (abs_of_pos hes0).le
  have hg : (0 : ℝ) ≤ 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) (by positivity)
  have hcond : 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) *
      es ^ (2 * (1 / 2 : ℝ)) ≤ 1 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hg) hcond₀
    exact Real.rpow_le_rpow hes0.le hese₀ (by norm_num)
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
  have hM : M₀ * ((3 ^ 1 : ℕ) : ℝ) ≤ ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) := by
    rw [show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num,
      show ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) by push_cast; ring]
    linarith [hcM, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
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
  refine ⟨(2 * c + 1) * 4, hN0, hTN, 3 ^ 1 * (2 * c + 1), es, P,
    es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)), CL, γ₀, hes0.ne', hP0,
    div_pos (Real.rpow_pos_of_pos hes0 _) (by positivity), hγ₀, gradient (Pi.single · 1) χ, hA,
    hne, fun t ht B hB posL hpos₁ hposs hposl i y' ↦ ?_⟩
  exact H hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl ((2 * c + 1) * 4) 1 1
    one_pos le_rfl le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK hdvd hodd hN3 h4 hM es P (Fin 1)
    (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh (by norm_num) hqe
    hĉ hcond hP0.le hs₄ hecδ hes3 h3sc (fun _ ↦ 1) (fun _ ↦ Real.pi / es) _ hA t ht B hB posL
    hpos₁ hposs hposl i y'

end AbelianGauge

/-- info:
'AbelianGauge.chamberPhotonField_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberPhotonField_neg

/-- info:
'AbelianGauge.chamberSeamField_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberSeamField_neg

/-- info:
'AbelianGauge.exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_le

/-- info:
'AbelianGauge.exists_sum_norm_repr_stopLegMap_chamberPhotonField_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_sum_norm_repr_stopLegMap_chamberPhotonField_le

/-- info:
'AbelianGauge.exists_activityLeg_positions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_activityLeg_positions

/-- info:
'AbelianGauge.exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_sum_norm_repr_pairMap_evalMatrix_chamberPhotonField_witness
