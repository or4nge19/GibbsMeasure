/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalSeamInsertionInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopKernelDifferentiable

/-!
# The fine block operator on the polydisc of several marks

QED3.tex 31a47c5 eq:interacting-enlarged-inverse (l.17687–17699) along the marked field
`𝒞(t) = ∑_c t_c ĉ_c` of eq:interacting-marked-connections (l.17155–17158), for `t` in the
polydisc `𝔻(t_x^+)` of independent complex marks (eq:interacting-mark-radii, l.17919–17935):
the several-mark form of the one-mark disc theorem
`det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball`. The enlargement at a complex insertion
is `isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput`; the size of `𝒞(t)` is the
stop clause `L^k |𝒞(t)|_∞ ≤ C_β |t|_∞ / e` of eq:interacting-external-probe-bound
(l.17251–17255), which holds at the stop copies of the reference cells
(`norm_sum_mark_periodizedSource_le_pi_norm`). With the analyticity of
`ReferenceStopKernelDifferentiable.lean` this discharges the invertibility premise there, so the
coarse kernel on its barred rows and the field map are holomorphic on the polydisc of radius
`t_x` (l.17697–17699, l.18499–18508).

* `isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_sum_mark_of_mem_polydisc`: the display
  `‖F_k(𝒞(t) + A_χ)⁻¹‖ ≤ 2𝒮` on `𝔻(t_x^+)` (REDUCTION on the terminal input at the seam).
* `exists_det_blockedOperatorC_sum_mark_ne_zero_of_mem_polydisc`: the terminal input discharged.
* `differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC_of_seamInput`,
  `exists_differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC`: the kernel
  `K̂(t)` and the field map `H_*` complex differentiable on `𝔻(t_x)`.
* `norm_sum_mark_periodizedSource_le_pi_norm`: the stop clause at the stop copies.
* `sum_mark_polydisc_hypotheses_witness`: the hypotheses together at a nonzero probe field.

## References

* QED3.tex 31a47c5: l.17155–17158, l.17251–17255, l.17409–17413, l.17687–17699,
  l.17919–17935, l.18190, l.18499–18508.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian
open AbelianGauge.Extraction
open scoped NNReal ContDiff

universe u v

namespace AbelianGauge

/-- **eq:interacting-enlarged-inverse on the polydisc of several marks: a REDUCTION on the
terminal input at the seam** (QED3.tex 31a47c5 l.17687–17699 at `A = A_χ`, `A_1 = 𝒞(t)`,
`𝒞(t) = ∑_c t_c ĉ_c`, l.17155–17158, on `𝔻(t_x^+)`, l.17919–17935, under l.18190). PREMISE,
named first: `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one (eq:interacting-terminal-input
l.17409–17413). WEAKER than the print, said first: the norm of weight one, not the weight
`e^{γ^F d/2}` of l.17688; the base is the seam (the print's base is any point of `𝒲`); the stop
clause `L^k |𝒞(t)|_∞ ≤ C_β |t|_∞ / e` (l.17251–17255) is a hypothesis
(`norm_sum_mark_periodizedSource_le_pi_norm` at the stop copies). At the chamber data of the stop
level (`0 ≤ ρ ≤ 1`, odd `L > 1`, `k ≥ 1`, `0 < μ₋ ≤ μ`), real copies `ĉ_c`, `|q| ≤ e_*`,
`0 < e_* ≤ e √h`, `e_* ≤ 1`, `C_β > 0`, `ε ≥ 0`, `𝒮 ≥ 1` and the printed condition
`2 g_1 C_K' e_*^{2ε} ≤ 1/2` (`g_1 = (1 - L⁻¹)⁻¹ + 4/μ₋`, `C_K' = 1328 𝒮²`): for every `t` with
`|t_c| < t_x^+ = e_*^{3ε}/(√h C_β)` for every mark, `F_k(𝒞(t) + A_χ)` is invertible and
`‖F_k(𝒞(t) + A_χ)⁻¹‖ ≤ 2𝒮`. Proof: `|𝒞(t)|_∞ ≤ M = |t|_∞ C_β/(e L^k)`, the smallness
`L^k |q| M ≤ 1/4`, `146 L^k |q| M 𝒮 ≤ 1/2` from l.18190, and the enlargement at the complex
insertion `𝒞(t)` (`isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput`). -/
theorem isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_sum_mark_of_mem_polydisc {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ) {e es h Cβ ε : ℝ}
    (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ) (hesh : es ≤ e * √h)
    (hε : 0 ≤ ε) (hq : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    {t : σ → ℂ}
    (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ))) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q
        (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ))).det ∧
    (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q
        (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ)))⁻¹ :
        ℝ) ≤ 2 * 𝒮 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have hr : 0 < es ^ (3 * ε) / (√h * Cβ) :=
    div_pos (Real.rpow_pos_of_pos hes0 _) (mul_pos hs hCβ)
  have htn : ‖t‖ < es ^ (3 * ε) / (√h * Cβ) :=
    (pi_norm_lt_iff hr).2 fun c ↦ mem_ball_zero_iff.1 (Set.mem_univ_pi.1 ht c)
  have ht' : ((‖t‖ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)]
    exact htn
  have hy := abs_mul_norm_mul_div_le_rpow_of_mem_ball hes0 hh hCβ hesh hq ht'
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)] at hy
  have h32 : es ^ (3 * ε) ≤ es ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith)
  have hb0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hg1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm := by
    have h1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ := (one_le_inv₀ hb0).2 (by linarith [inv_pos.2 hL0])
    have h2 : 0 < 4 / μm := div_pos (by norm_num) hμm0
    linarith
  have hy0 : 0 ≤ |q| * ‖t‖ * (Cβ / e) := by positivity
  obtain ⟨h𝔦, hsmall⟩ :=
    le_one_div_four_and_mul_le_of_insertion_condition hg1 h𝒮 hy0 (hy.trans h32) hcond
  have hyM : (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) = |q| * ‖t‖ * (Cβ / e) :=
    calc (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) =
          |q| * ‖t‖ * (Cβ / e) * ((L : ℝ) ^ k / (L : ℝ) ^ k) := by ring
      _ = |q| * ‖t‖ * (Cβ / e) := by rw [div_self hLk.ne', mul_one]
  have hM : ∀ l, ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e) / (L : ℝ) ^ k := by
    intro l
    rw [le_div_iff₀ hLk, mul_comm _ ((L : ℝ) ^ k)]
    have h1 := hĉ t l
    rw [Nat.cast_pow] at h1
    exact h1
  exact isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput hρ hρ1 L hLo hL k hk N'
    (hμm0.trans_le hμm) q αχ _ hM (hyM.trans_le h𝔦) (zero_le_one.trans h𝒮) hS
    (by rw [hyM]; exact hsmall)

/-- **The fine block operator is invertible on the polydisc of several marks, the terminal input
discharged** (QED3.tex 31a47c5 eq:interacting-enlarged-inverse l.17687–17699 along
`𝒞(t) = ∑_c t_c ĉ_c` on `𝔻(t_x^+)`, l.17919–17935, under l.18190). WEAKER than the print, said
first: as `isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_sum_mark_of_mem_polydisc`, with
`𝒮` and `M₀` existential, chosen before the level, the sides, the mass, the charge, the
character, the marks and the copies
(`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`).
On the torus `(ℤ/(L^k L M K'))³`: `det F_k(𝒞(t) + A_χ) ≠ 0` for every `t` of the polydisc. -/
theorem exists_det_blockedOperatorC_sum_mark_ne_zero_of_mem_polydisc {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ k : ℕ, 1 ≤ k → ∀ (M K' : ℕ) [NeZero M] [NeZero K'],
      L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M → 2 ≤ K' →
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℝ)
        (e es h Cβ ε : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q
          (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * (L * (M * K'))) αχ))
        (chamberSitePhase L k q
          (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det ≠ 0 := by
  obtain ⟨_ϑ, -, 𝒮, h𝒮, M₀, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hLo hL
  refine ⟨𝒮, h𝒮, M₀, fun k hk M K' _ _ hLM hodd h4 hM₀ hK' μ μm hμm0 hμm hμ1 q αχ σ _ ĉ e es h
    Cβ ε hes0 hes1 hh hCβ hesh hε hq hĉ hcond t ht ↦ ?_⟩
  exact (isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_sum_mark_of_mem_polydisc hρ.le
    hρ1 L hLo hL k hk (L * (M * K')) hμm0 hμm q αχ ĉ hes0 hes1 hh hCβ hesh hε hq hĉ h𝒮
    (H k hk M K' hLM hodd h4 hM₀ hK' μ (hμm0.trans_le hμm) hμ1 q αχ).2.2 hcond ht).1.ne_zero

/-- **The coarse kernel and the field map are holomorphic on the polydisc `𝔻(t_x)`: a REDUCTION on
the terminal input at the seam** (QED3.tex 31a47c5 eq:interacting-tree-interaction l.18499–18508,
"It is even and analytic", with l.17697–17699 and eq:interacting-mark-radii l.17919–17925). PREMISE,
named first: `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` (weight one; eq:interacting-terminal-input l.17409–17413). WEAKER
than the print, said first: as
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_sum_mark_of_mem_polydisc` (the base is the
seam; the stop clause a hypothesis); the field map is given by its entries `meanFieldC`, the input
of the premise `hHf` of `analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle` through
`differentiableOn_pairMap_apply` (the barred map at `-A` is the same statement at the copies `-ĉ_c`
and the character `-α_χ`). Under the hypotheses of that theorem, on the polydisc
`|t_c| < t_x = e_*^{3ε}/(1 + √h C_β)` of every mark: the entries of `K̂(t)` (the barred rows of
`D_*(𝒞(t) + A_χ) - D₀`, relabelled along `eY`; the premise `hKc`) and of `H_*(𝒞(t) + A_χ)` are
complex differentiable. The invertibility premise of
`differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC` is discharged on
`𝔻(t_x) ⊆ 𝔻(t_x^+)`. -/
theorem differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC_of_seamInput
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ) {e es h Cβ ε : ℝ}
    (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ) (hesh : es ≤ e * √h)
    (hε : 0 ≤ ε) (hq : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    (D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ)
    {Y : Type*} [LinearOrder Y] (eY : Y ≃ (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) :
    (∀ j j' : Y ×ₗ Fin 2, DifferentiableOn ℂ (fun t ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q
          (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ)) - D₀)
        (eY (ofLex j).1) (eY (ofLex j').1) else 0)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (1 + √h * Cβ)))) ∧
    ∀ a c, DifferentiableOn ℂ (fun t ↦ meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N'))
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ
      (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q
        (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ)) a c)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (1 + √h * Cβ))) := by
  have hsub : (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (1 + √h * Cβ))) ⊆
      Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) :=
    Set.pi_mono fun _ _ ↦ Metric.ball_subset_ball (div_le_div_of_nonneg_left
      (Real.rpow_pos_of_pos hes0 _).le (mul_pos (Real.sqrt_pos.2 hh) hCβ) (by linarith))
  exact differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ L k (N' := N') rfl μ q ĉ (chamberSeamField (L ^ k * N') αχ)
    (fun t ht ↦ (isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_sum_mark_of_mem_polydisc
      hρ hρ1 L hLo hL k hk N' hμm0 hμm q αχ ĉ hes0 hes1 hh hCβ hesh hε hq hĉ h𝒮 hS hcond
      (hsub ht)).1.ne_zero) D₀ eY

/-- **The coarse kernel and the field map are holomorphic on `𝔻(t_x)`, the terminal input
discharged** (QED3.tex 31a47c5 l.18499–18508 with l.17697–17699 and l.17919–17925). WEAKER than
the print, said first: as
`differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC_of_seamInput`, with
`𝒮` and `M₀` existential, chosen before the level, the sides, the mass, the charge, the
character, the marks, the copies, `D₀` and the relabelling. On the torus `(ℤ/(L^k L M K'))³` the
premise `hKc` and the entries of the field map hold on the polydisc of radius `t_x`. -/
theorem exists_differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ k : ℕ, 1 ≤ k → ∀ (M K' : ℕ) [NeZero M] [NeZero K'],
      L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M → 2 ≤ K' →
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℝ)
        (e es h Cβ ε : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      ∀ (D₀ : Matrix ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)
        (Y : Type v) [LinearOrder Y] (eY : Y ≃ (Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)),
      (∀ j j' : Y ×ₗ Fin 2, DifferentiableOn ℂ (fun t ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ)) - D₀)
          (eY (ofLex j).1) (eY (ofLex j').1) else 0)
        (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (1 + √h * Cβ)))) ∧
      ∀ a c, DifferentiableOn ℂ (fun t ↦ meanFieldC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * (L * (M * K'))) αχ))
        (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * (L * (M * K'))) αχ)) a c)
        (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (1 + √h * Cβ))) := by
  obtain ⟨_ϑ, -, 𝒮, h𝒮, M₀, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hLo hL
  refine ⟨𝒮, h𝒮, M₀, fun k hk M K' _ _ hLM hodd h4 hM₀ hK' μ μm hμm0 hμm hμ1 q αχ σ _ ĉ e es h
    Cβ ε hes0 hes1 hh hCβ hesh hε hq hĉ hcond D₀ Y _ eY ↦ ?_⟩
  exact differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC_of_seamInput
    hρ.le hρ1 L hLo hL k hk (L * (M * K')) hμm0 hμm q αχ ĉ hes0 hes1 hh hCβ hesh hε hq hĉ h𝒮
    (H k hk M K' hLM hodd h4 hM₀ hK' μ (hμm0.trans_le hμm) hμ1 q αχ).2.2 hcond D₀ eY

/-- **The stop clause of the marked field at the stop copies, in the form of the polydisc**
(QED3.tex 31a47c5 eq:interacting-external-probe-bound l.17251–17255, the sup part
`|a(t)|_ext ≤ C_β |t|_∞ / e`, with eq:interacting-marked-connections l.17155–17158): for the
copies `ĉ_c = e⁻¹ N^{-1/2} S_c` of a finite set `F` of cells, `S_c` the periodized source of
`referenceCellForm p η v β c` on `(ℤ/n)³`, under the hypotheses of
`stopClauses_norm_sum_mul_periodizedSource_referenceCellForm` (a smooth two-form `β` supported in
`‖y - z‖ ≤ r` with partials bounded by `B > 0`, `η ≤ 1`, `η N ≤ h`, an admitted placement `v`):
`N ‖𝒞(t)(l)‖ ≤ |t|_∞ C_β / e` for every `t : F → ℂ` and link `l`,
`C_β = 2 √h (1 + h + 3h²) B`. This is the hypothesis on the copies of
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_sum_mark_of_mem_polydisc` at `N = L^k`. -/
theorem norm_sum_mark_periodizedSource_le_pi_norm {n N L p : ℕ} (hnp : n = L * p)
    {η e B r h : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 < e) (hN : 0 < N) (hB : 0 < B)
    (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν))
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hah : η * N ≤ h) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L)
    (ĉ : F → LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√(N : ℝ))⁻¹ * periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η v β (c : Fin 3 → ℕ)) (LatticeLink.equivCubicalCell l))
    (t : F → ℂ) (l : LatticeLink (Fin 3 → ZMod n) (Fin 3)) :
    (N : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
      ‖t‖ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) := by
  classical
  obtain ⟨t', ht'⟩ : ∃ t' : (Fin 3 → ℕ) → ℂ,
      t' = fun c ↦ if hc : c ∈ F then t ⟨c, hc⟩ else 0 := ⟨_, rfl⟩
  have hC : ∀ l, (∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l = ∑ c ∈ F, t' c *
      ((e⁻¹ * (√(N : ℝ))⁻¹ * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := fun l ↦ by
    rw [Finset.sum_apply, ← Finset.sum_coe_sort (s := F)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, ht', hĉ, Finset.coe_mem, ↓reduceDIte,
      Subtype.coe_eta]
  have ht : ∀ c ∈ F, ‖t' c‖ ≤ ‖t‖ := fun c hc ↦ by
    simp only [ht', hc, ↓reduceDIte]
    exact norm_le_pi_norm t ⟨c, hc⟩
  exact (stopClauses_norm_sum_mul_periodizedSource_referenceCellForm hnp hη hη1 he hN hB hr
    (norm_nonneg t) hβ hβz hB₁ hB₂ hah v hadm F hF t' ht _ hC).2 l

/-- **Witness at a nonzero probe field** for the hypotheses of
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_sum_mark_of_mem_polydisc` and
`differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC_of_seamInput` other
than the terminal input at the seam (discharged in the two existential forms): for every `L > 1`,
level `k`, side `N'`, `μ₋ > 0` and `𝒮 ≥ 1`, at one mark with the copy `ĉ = 1` on every link,
`e = h = 1`, `C_β = L^k`, `ε = 1/2` and `q = e_* = (4 g_1 · 1328 𝒮²)⁻¹`
(`g_1 = (1 - L⁻¹)⁻¹ + 4/μ₋`): `0 < e_* ≤ 1`, `e_* ≤ e √h`, `|q| ≤ e_*`, the printed condition
`2 g_1 C_K' e_*^{2ε} ≤ 1/2` (with equality), a polydisc `𝔻(t_x)` of positive radius and the stop
clause `L^k |𝒞(t)|_∞ ≤ C_β |t|_∞ / e`. -/
theorem sum_mark_polydisc_hypotheses_witness (L k N' : ℕ) [NeZero L] (hL : 1 < L) {μm 𝒮 : ℝ}
    (hμm0 : 0 < μm) (h𝒮 : 1 ≤ 𝒮) :
    ∃ es : ℝ, 0 < es ∧ es ≤ 1 ∧ es ≤ 1 * √1 ∧ |es| ≤ es ∧
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * (1 / 2 : ℝ)) ≤ 1 / 2 ∧
      0 < es ^ (3 * (1 / 2 : ℝ)) / (1 + √1 * ((L ^ k : ℕ) : ℝ)) ∧
      ∀ (t : Fin 1 → ℂ) (l : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3)),
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c •
          (fun _ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ))) l‖ ≤
          ‖t‖ * (((L ^ k : ℕ) : ℝ) / 1) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hb0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hg1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm := by
    have h1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ := (one_le_inv₀ hb0).2 (by linarith [inv_pos.2 hL0])
    have h2 : 0 < 4 / μm := div_pos (by norm_num) hμm0
    linarith
  have hS2 : (1 : ℝ) ≤ 𝒮 ^ 2 := one_le_pow₀ h𝒮
  have hgS : 1 ≤ ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * 𝒮 ^ 2 := one_le_mul_of_one_le_of_one_le hg1 hS2
  have hP1 : 1 ≤ 4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * 1328 * 𝒮 ^ 2 := by linarith
  have hP : 0 < 4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * 1328 * 𝒮 ^ 2 := by linarith
  have hes1 := inv_le_one_of_one_le₀ hP1
  refine ⟨(4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * 1328 * 𝒮 ^ 2)⁻¹, inv_pos.2 hP, hes1, ?_,
    (abs_of_pos (inv_pos.2 hP)).le, ?_, ?_, fun t l ↦ ?_⟩
  · rw [Real.sqrt_one, one_mul]
    exact hes1
  · rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    refine le_of_eq ?_
    have e : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) =
        1 / 2 * (4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * 1328 * 𝒮 ^ 2) := by ring
    rw [e, mul_assoc (1 / 2 : ℝ), mul_inv_cancel₀ hP.ne', mul_one]
  · exact div_pos (Real.rpow_pos_of_pos (inv_pos.2 hP) _) (by positivity)
  · simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, mul_one,
      div_one]
    rw [mul_comm ((L ^ k : ℕ) : ℝ)]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm t 0) (Nat.cast_nonneg _)

end AbelianGauge

/-- info:
'AbelianGauge.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_sum_mark_of_mem_polydisc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_sum_mark_of_mem_polydisc

/-- info:
'AbelianGauge.exists_det_blockedOperatorC_sum_mark_ne_zero_of_mem_polydisc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_det_blockedOperatorC_sum_mark_ne_zero_of_mem_polydisc

/-- info:
'AbelianGauge.differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC_of_seamInput'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC_of_seamInput

/-- info:
'AbelianGauge.exists_differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_differentiableOn_barredRows_coarseOperatorC_sum_mark_sub_and_meanFieldC

/-- info:
'AbelianGauge.norm_sum_mark_periodizedSource_le_pi_norm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_sum_mark_periodizedSource_le_pi_norm

/-- info:
'AbelianGauge.sum_mark_polydisc_hypotheses_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_mark_polydisc_hypotheses_witness
