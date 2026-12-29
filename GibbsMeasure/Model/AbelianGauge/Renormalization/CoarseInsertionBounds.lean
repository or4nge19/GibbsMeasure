/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormEntries
public import GibbsMeasure.Model.ChamberDirac.TerminalEnlarged
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTraceLog

/-!
# The two insertion bounds of the coarse logarithm

The proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18220–18227): with
`K = D_*(c_θ + t ĉ_c) - D_*(c_θ)`, "the real covariance and the integrated insertion bounds give"
`‖D_*(c_θ)⁻¹ K‖_op ≤ 2 g_1 C_K e_*^{2ε}` and `‖D_*(c_θ)⁻¹ K‖_{𝔖_1} ≤ 4 g_1 C_K p_β e_*^{2ε}`.
The printed sources: the covariance `‖D_*(A)⁻¹‖_op ≤ g_1` (eq:interacting-complex-covariance
l.17818–17824, `g_1 = b₋⁻¹ + 4/μ₋` l.17784); the insertion bounds `‖∂_B D_*‖_{γ^F/2} ≤ C_K ε_B`,
`∑_{y, y'} |∂_B D_*|(y, y') ≤ C_K ε_B |P_B|` (eq:interacting-coarse-first l.17473–17478), enlarged
with `C_K'` (eq:interacting-enlarged-derivative l.17712–17717) and integrated along a segment
(l.17723–17726); the matrix norms `‖O‖_op ≤ 2‖O‖_0`, `‖O‖_{𝔖_1} ≤ 4 ∑_{y, y'} |O|(y, y')`
(eq:interacting-matrix-norms l.17374–17378); `|P_c^+| ≤ p_β` (eq:interacting-support-number
l.17283–17284); `ε_B = e_*|B|_∞` (l.17351) with `e_* |𝒞(t)|_∞ < e_*^{3ε}` on the mark disc
(l.17919–17932).

WEAKER than the print, first: the constant is `C_K' = 1328 𝒮²` (the enlarged derivative, the
constant of the carrier's segment bounds), where the proof writes `C_K = 226 𝒮²`; `|g_D^0| ≤ B_1`
is unchanged since `B_1` and the condition l.18190 carry `C_K'`. The covariance bound and the
hypotheses of the segment bounds of `ChamberDirac` (TerminalEnlarged) are PREMISES.

* `norm_inv_mul_le_and_traceNorm_inv_mul_le_of_blockMajorant`: from `‖D⁻¹‖ ≤ g_1`,
  `‖K‖_w ≤ C ε` and `∑_{y, y'} |K|(y, y') ≤ C ε P`, blocks of at most four rows and weights at
  least one: `‖D⁻¹ K‖ ≤ 2 g_1 C ε` and `‖D⁻¹ K‖_{𝔖_1} ≤ 4 g_1 C ε P`
  (`Matrix.l2_opNorm_le_sqrt_mul_blockMajorantNorm`,
  `Matrix.traceNorm_le_mul_sum_sum_blockMajorant`).
* `insertionBounds_terminalCoarseMaps_of_segment`: **reduction of the two insertion bounds** to the
  covariance bound at `T = 0` and the hypotheses of
  `ChamberDirac.blockMajorantNorm_terminalCoarseMaps_sub_le_of_segment` and
  `ChamberDirac.sum_sum_blockMajorant_terminalCoarseMaps_sub_le_of_segment`, for the terminal
  coarse maps `D(T) = b - b² Q(T) S(T) Q'(T)` (the carrier's `coarseOperatorC` is these maps).
* `norm_tsum_trace_log_terminalCoarseMaps_le_of_segment`: **reduction of `|g_D^0| ≤ B_1`** to the
  same premises: the two insertion bounds are discharged.

The identification of the stop-level probe with the placed probe of the consumer
(`abs_referenceFreeCoeff_le_of_freeLog`, AG/ReferenceFreeJet) is premise (P1) of
`exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero`; it is owed.

## References

* QED3.tex 31a47c5: l.18220–18227, l.17283–17284, l.17351, l.17374–17378, l.17473–17478,
  l.17712–17726, l.17784, l.17818–17824, l.17919–17932.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac
open scoped NNReal Matrix.Norms.L2Operator

namespace AbelianGauge

/-- **The two insertion bounds from the covariance and the block majorants** (QED3.tex 31a47c5
l.18222–18227 with eq:interacting-matrix-norms l.17374–17378): if every block has at most four
rows, the weights are at least one, `‖D⁻¹‖ ≤ g_1`, `‖K‖_w ≤ C ε` and
`∑_{y, y'} |K|(y, y') ≤ C ε P`, then `‖D⁻¹ K‖ ≤ 2 g_1 C ε` and `‖D⁻¹ K‖_{𝔖_1} ≤ 4 g_1 C ε P`. -/
theorem norm_inv_mul_le_and_traceNorm_inv_mul_le_of_blockMajorant {Y ι : Type*} [Fintype Y]
    [DecidableEq Y] [Fintype ι] [DecidableEq ι] (π : ι → Y) (hπ : ∀ y, #{a | π a = y} ≤ 4)
    {w : Y → Y → ℝ≥0} (hw1 : ∀ y y', 1 ≤ w y y') {D K : Matrix ι ι ℂ} {g₁ C ε P : ℝ}
    (hD : ‖D⁻¹‖ ≤ g₁) (hKw : (blockMajorantNorm w π π K : ℝ) ≤ C * ε)
    (hKs : ∑ y, ∑ y', blockMajorant π π K y y' ≤ C * ε * P) :
    ‖D⁻¹ * K‖ ≤ 2 * g₁ * C * ε ∧ traceNorm (D⁻¹ * K) ≤ 4 * g₁ * C * ε * P := by
  have hg₁ : 0 ≤ g₁ := (norm_nonneg _).trans hD
  have h4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hop : ‖K‖ ≤ 2 * (C * ε) := by
    have h := l2_opNorm_le_sqrt_mul_blockMajorantNorm hw1 (p := π) (q := π) (c := 4) hπ K
    rw [h4] at h
    linarith
  have htr : traceNorm K ≤ 4 * (C * ε * P) := by
    have h := traceNorm_le_mul_sum_sum_blockMajorant π hπ K
    push_cast at h
    linarith
  constructor
  · calc ‖D⁻¹ * K‖ ≤ ‖D⁻¹‖ * ‖K‖ := norm_mul_le _ _
      _ ≤ g₁ * (2 * (C * ε)) := mul_le_mul hD hop (norm_nonneg _) hg₁
      _ = 2 * g₁ * C * ε := by ring
  · calc traceNorm (D⁻¹ * K) ≤ ‖D⁻¹‖ * traceNorm K := traceNorm_mul_le_norm_mul _ _
      _ ≤ g₁ * (4 * (C * ε * P)) := mul_le_mul hD htr (traceNorm_nonneg _) hg₁
      _ = 4 * g₁ * C * ε * P := by ring

/-- **Reduction of the two insertion bounds to the covariance and the segment bounds** (QED3.tex
31a47c5 l.18222–18227, from eq:interacting-complex-covariance l.17818–17824 and
eq:interacting-enlarged-derivative integrated along a segment l.17712–17726). PREMISES (named
first): the covariance bound `‖D(0)⁻¹‖ ≤ g_1` and the hypotheses of
`ChamberDirac.blockMajorantNorm_terminalCoarseMaps_sub_le_of_segment` and
`ChamberDirac.sum_sum_blockMajorant_terminalCoarseMaps_sub_le_of_segment` along the real segment
of a curve `s ↦ (R, Q, Q')`; coarse blocks of at most four rows. Then for `T ∈ [0, 1]`,
`‖D(0)⁻¹ (D(T) - D(0))‖ ≤ 2 g_1 C_K' ε` and `‖D(0)⁻¹ (D(T) - D(0))‖_{𝔖_1} ≤ 4 g_1 C_K' ε |P|`
with `C_K' = 1328 𝒮²`. WEAKER than the print: `C_K'` for the proof's `C_K`. NOT the source
statement. -/
theorem insertionBounds_terminalCoarseMaps_of_segment {Y ι κ : Type*} [Fintype Y]
    [DecidableEq Y] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (π : ι → Y)
    (π' : κ → Y) {w : Y → Y → ℝ≥0} (hw1 : ∀ y y', 1 ≤ w y y')
    (hw : ∀ i j k, w i k ≤ w i j * w j k)
    {R : ℂ → Matrix ι ι ℂ} {Q : ℂ → Matrix κ ι ℂ} {Q' : ℂ → Matrix ι κ ℂ}
    {R₁ : ℝ → Matrix ι ι ℂ} {Q₁ : ℝ → Matrix κ ι ℂ} {Q'₁ : ℝ → Matrix ι κ ℂ} {b : ℝ}
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R (R₁ t) (t : ℂ))
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q (Q₁ t) (t : ℂ))
    (hQ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q' (Q'₁ t) (t : ℂ))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {𝒮 ε : ℝ} (h𝒮 : 1 ≤ 𝒮) (hε : 0 ≤ ε) {P : Finset Y}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (terminalFineMaps (R t) (Q t) (Q' t) b).det)
    (hS : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (blockMajorantNorm w π π (terminalPropagatorMaps (R t) (Q t) (Q' t) b) : ℝ) ≤ 2 * 𝒮)
    (hFB : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π
      (terminalFineMapsDeriv b (Q t) (Q' t) (R₁ t) (Q₁ t) (Q'₁ t)) : ℝ) ≤ 146 * ε)
    (hFBs : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ z, ∑ z', blockMajorant π π
      (terminalFineMapsDeriv b (Q t) (Q' t) (R₁ t) (Q₁ t) (Q'₁ t)) z z' ≤ 146 * ε * #P)
    (hQn : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π' π (Q t) : ℝ) ≤ 3 / 2)
    (hQ'n : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π' (Q' t) : ℝ) ≤ 3 / 2)
    (hQ₁n : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π' π (Q₁ t) : ℝ) ≤ 9 / 4 * ε)
    (hQ'₁n : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π' (Q'₁ t) : ℝ) ≤ 9 / 4 * ε)
    (hQ₁ : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ y, ∑ z, blockMajorant π' π (Q₁ t) y z ≤ 9 / 4 * ε * #P)
    (hQ'₁ : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ z, ∑ y, blockMajorant π π' (Q'₁ t) z y ≤
      9 / 4 * ε * #P)
    (hπ' : ∀ y, #{a | π' a = y} ≤ 4) {g₁ : ℝ}
    (hD : ‖(terminalCoarseMaps (R 0) (Q 0) (Q' 0) b)⁻¹‖ ≤ g₁) {T : ℝ}
    (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    ‖((terminalCoarseMaps (R 0) (Q 0) (Q' 0) b)⁻¹ *
      (terminalCoarseMaps (R T) (Q T) (Q' T) b - terminalCoarseMaps (R 0) (Q 0) (Q' 0) b))‖ ≤
        2 * g₁ * (1328 * 𝒮 ^ 2) * ε ∧
      traceNorm ((terminalCoarseMaps (R 0) (Q 0) (Q' 0) b)⁻¹ *
      (terminalCoarseMaps (R T) (Q T) (Q' T) b - terminalCoarseMaps (R 0) (Q 0) (Q' 0) b)) ≤
        4 * g₁ * (1328 * 𝒮 ^ 2) * ε * #P :=
  norm_inv_mul_le_and_traceNorm_inv_mul_le_of_blockMajorant π' hπ' hw1 hD
    (blockMajorantNorm_terminalCoarseMaps_sub_le_of_segment π π' hw hR hQ hQ' hb0 hb1 h𝒮 hε hF
      hS hFB hQn hQ'n hQ₁n hQ'₁n hT)
    (sum_sum_blockMajorant_terminalCoarseMaps_sub_le_of_segment π π' hw1 hw hR hQ hQ' hb0 hb1 h𝒮
      hε hF hS hQn hQ'n hFBs hQ₁ hQ'₁ hT)

/-- **Reduction of `|g_D^0| ≤ B_1` to the covariance and the segment bounds** (QED3.tex 31a47c5
l.18169–18172, l.18180, proof l.18220–18235): under the premises of
`insertionBounds_terminalCoarseMaps_of_segment`, an invertible `D(0)`, `ε ≤ x`, `|P| ≤ p` and
`2 g_1 C_K' x ≤ 1/2` (`C_K' = 1328 𝒮²`, l.18190), the trace of the logarithmic series of
`X = D(0)⁻¹ (D(T) - D(0))` has modulus at most `16 g_1 C_K' p x` (`B_1` at `x = e_*^{2ε}`,
`p = p_β`) and exponential `det D(T) / det D(0)`: the two insertion bounds of
`norm_tsum_trace_log_inv_mul_le_coarseLogConst` are discharged. NOT the source statement (the
covariance and the segment hypotheses are premises). -/
theorem norm_tsum_trace_log_terminalCoarseMaps_le_of_segment {Y ι κ : Type*} [Fintype Y]
    [DecidableEq Y] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (π : ι → Y)
    (π' : κ → Y) {w : Y → Y → ℝ≥0} (hw1 : ∀ y y', 1 ≤ w y y')
    (hw : ∀ i j k, w i k ≤ w i j * w j k)
    {R : ℂ → Matrix ι ι ℂ} {Q : ℂ → Matrix κ ι ℂ} {Q' : ℂ → Matrix ι κ ℂ}
    {R₁ : ℝ → Matrix ι ι ℂ} {Q₁ : ℝ → Matrix κ ι ℂ} {Q'₁ : ℝ → Matrix ι κ ℂ} {b : ℝ}
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R (R₁ t) (t : ℂ))
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q (Q₁ t) (t : ℂ))
    (hQ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q' (Q'₁ t) (t : ℂ))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {𝒮 ε : ℝ} (h𝒮 : 1 ≤ 𝒮) (hε : 0 ≤ ε) {P : Finset Y}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (terminalFineMaps (R t) (Q t) (Q' t) b).det)
    (hS : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (blockMajorantNorm w π π (terminalPropagatorMaps (R t) (Q t) (Q' t) b) : ℝ) ≤ 2 * 𝒮)
    (hFB : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π
      (terminalFineMapsDeriv b (Q t) (Q' t) (R₁ t) (Q₁ t) (Q'₁ t)) : ℝ) ≤ 146 * ε)
    (hFBs : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ z, ∑ z', blockMajorant π π
      (terminalFineMapsDeriv b (Q t) (Q' t) (R₁ t) (Q₁ t) (Q'₁ t)) z z' ≤ 146 * ε * #P)
    (hQn : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π' π (Q t) : ℝ) ≤ 3 / 2)
    (hQ'n : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π' (Q' t) : ℝ) ≤ 3 / 2)
    (hQ₁n : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π' π (Q₁ t) : ℝ) ≤ 9 / 4 * ε)
    (hQ'₁n : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π' (Q'₁ t) : ℝ) ≤ 9 / 4 * ε)
    (hQ₁ : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ y, ∑ z, blockMajorant π' π (Q₁ t) y z ≤ 9 / 4 * ε * #P)
    (hQ'₁ : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ z, ∑ y, blockMajorant π π' (Q'₁ t) z y ≤
      9 / 4 * ε * #P)
    (hπ' : ∀ y, #{a | π' a = y} ≤ 4) {g₁ : ℝ}
    (hD : ‖(terminalCoarseMaps (R 0) (Q 0) (Q' 0) b)⁻¹‖ ≤ g₁) {T : ℝ}
    (hT : T ∈ Set.Icc (0 : ℝ) 1)
    (hDu : IsUnit (terminalCoarseMaps (R 0) (Q 0) (Q' 0) b).det) {p x : ℝ} (hP : (#P : ℝ) ≤ p)
    (hεx : ε ≤ x) (hcond : 2 * g₁ * (1328 * 𝒮 ^ 2) * x ≤ 1 / 2) :
    ‖∑' i : ℕ, (-1) ^ (i + 1) * (((terminalCoarseMaps (R 0) (Q 0) (Q' 0) b)⁻¹ *
      (terminalCoarseMaps (R T) (Q T) (Q' T) b - terminalCoarseMaps (R 0) (Q 0) (Q' 0) b))
        ^ i).trace / i‖ ≤
        16 * g₁ * (1328 * 𝒮 ^ 2) * p * x ∧
      Complex.exp (∑' i : ℕ, (-1) ^ (i + 1) * (((terminalCoarseMaps (R 0) (Q 0) (Q' 0) b)⁻¹ *
      (terminalCoarseMaps (R T) (Q T) (Q' T) b - terminalCoarseMaps (R 0) (Q 0) (Q' 0) b))
        ^ i).trace / i) =
        (terminalCoarseMaps (R T) (Q T) (Q' T) b).det /
          (terminalCoarseMaps (R 0) (Q 0) (Q' 0) b).det := by
  obtain ⟨hop, htr⟩ := insertionBounds_terminalCoarseMaps_of_segment π π' hw1 hw hR hQ hQ' hb0
    hb1 h𝒮 hε hF hS hFB hFBs hQn hQ'n hQ₁n hQ'₁n hQ₁ hQ'₁ hπ' hD hT
  have hg₁ : 0 ≤ g₁ := (norm_nonneg _).trans hD
  have hx0 : 0 ≤ x := hε.trans hεx
  have hp0 : 0 ≤ p := (Nat.cast_nonneg _).trans hP
  have hC : 0 ≤ 1328 * 𝒮 ^ 2 := by positivity
  have hop' := hop.trans
    (mul_le_mul_of_nonneg_left hεx (mul_nonneg (mul_nonneg zero_le_two hg₁) hC))
  have htr' := htr.trans (show 4 * g₁ * (1328 * 𝒮 ^ 2) * ε * #P ≤
      4 * g₁ * (1328 * 𝒮 ^ 2) * p * x by
    calc 4 * g₁ * (1328 * 𝒮 ^ 2) * ε * #P = 4 * g₁ * (1328 * 𝒮 ^ 2) * (ε * #P) := by ring
      _ ≤ 4 * g₁ * (1328 * 𝒮 ^ 2) * (x * p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hεx hP (Nat.cast_nonneg _) hx0)
            (mul_nonneg (mul_nonneg (by norm_num) hg₁) hC)
      _ = 4 * g₁ * (1328 * 𝒮 ^ 2) * p * x := by ring)
  have h := norm_tsum_trace_log_inv_mul_le_coarseLogConst hop' htr' hDu hg₁ hC le_rfl hp0 hx0
    hcond
  refine ⟨h.1, h.2.trans ?_⟩
  rw [add_sub_cancel]

end AbelianGauge
