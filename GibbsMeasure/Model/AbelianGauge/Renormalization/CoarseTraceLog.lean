/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberExternalTelescope
public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeLog

/-!
# The terminal coarse log determinant

QED3.tex 31a47c5 eq:interacting-free-coarse-log (l.18169–18172):
`g_D^θ(t) = tr log (1 + D_*(c_θ)⁻¹ [D_*(c_θ + t ĉ_c) - D_*(c_θ)])`, the logarithm being the matrix
power series, with `B_1 = 16 g_1 C_K' p_β e_*^{2ε}` (eq:interacting-free-log-constants, l.18180)
and the condition `2 g_1 C_K' e_*^{2ε} ≤ 1/2` (eq:interacting-one-cell-conditions, l.18190). The
proof of prop:interacting-one-cell (l.18220–18235): the real covariance and the integrated
insertion bounds give `‖D_*(c_θ)⁻¹ K‖_op ≤ 2 g_1 C_K e_*^{2ε} ≤ 1/2` and
`‖D_*(c_θ)⁻¹ K‖_{𝔖_1} ≤ 4 g_1 C_K p_β e_*^{2ε}`; so the series converges, vanishes at zero and has
modulus at most `B_1`, and triangularizing identifies its exponential with
`det D_*(c_θ + t ĉ_c) / det D_*(c_θ)`; combined with eq:interacting-determinant-telescope.

WEAKER than the print, first: the two insertion bounds are PREMISES (their printed sources and the
reduction to the covariance and the segment bounds are in
`Renormalization/CoarseInsertionBounds`), and the bound is stated at one connection where they
hold; analyticity in `t` is not stated here.

* `two_mul_log_two_mul_le_coarseLogConst`: `2 log 2 · 4 g_1 C_K p x ≤ 16 g_1 C_K' p x` for
  `C_K ≤ C_K'` (`C_K = 226 𝒮² ≤ C_K' = 1328 𝒮²`, l.17442, l.17678).
* `norm_tsum_trace_log_inv_mul_le_coarseLogConst`: the matrix form. For `IsUnit (det D)`, the two
  insertion bounds at `X = D⁻¹ K`, `C_K ≤ C_K'` and `2 g_1 C_K' x ≤ 1/2`, the trace of the
  logarithmic series of `X` has modulus at most `16 g_1 C_K' p x` and exponential
  `det (D + K) / det D` (`Matrix.norm_tsum_trace_log_le_of_le_half`,
  `Matrix.exp_tsum_trace_log_inv_mul`); `tsum_trace_log_zero`: the series vanishes at `X = 0`.
* `norm_tsum_trace_log_coarseOperatorC_le_and_exp_eq`: **reduction of the bound of `g_D^0` on the
  two insertion bounds** at the coarse operator `D_k` of a level `k ≥ 1` with `D_k(0)` at the seam
  `A_χ` (`det D_k(A_χ)` is a unit for `μ > 0`, `isUnit_det_coarseOperatorC_chamberSeamField`);
  `tsum_trace_log_coarseOperatorC_zero`: `g = 0` at the zero connection.
* `exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero`: **reduction of the first two
  displays of eq:transfer-free-input** composing the telescope
  `exists_chargeCeiling_eq_exp_sum_range_mul_of_levelZero`, the bound above and
  `abs_referenceFreeCoeff_le_of_telescope`: of the three inputs of the last, the telescope `htel`
  and the coarse-log bound `hg` are discharged; the premises left are the level-zero factor at the
  placed probe, eq:interacting-P-probe-gain and the two insertion bounds at the stop.
* Witnesses: `exists_coarseLogConst_data` (the matrix form at a nonzero insertion),
  `exists_eStar_coarseLogCond` (the printed condition at a positive `e_*`).

## References

* QED3.tex 31a47c5: l.18169–18235, l.17991–18027, L19835–19846.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian CubicalCochain
open scoped Matrix.Norms.L2Operator

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **The arithmetic of `B_1`** (QED3.tex 31a47c5 l.18180, l.18226–18230): for `C_K ≤ C_K'` and
nonnegative `g_1`, `C_K`, `p`, `x`: `2 log 2 · 4 g_1 C_K p x ≤ 16 g_1 C_K' p x`. -/
theorem two_mul_log_two_mul_le_coarseLogConst {g₁ CK CK' p x : ℝ} (hg₁ : 0 ≤ g₁)
    (hCK0 : 0 ≤ CK) (hCK : CK ≤ CK') (hp : 0 ≤ p) (hx : 0 ≤ x) :
    2 * Real.log 2 * (4 * g₁ * CK * p * x) ≤ 16 * g₁ * CK' * p * x := by
  have hl : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have h1 : g₁ * CK * p * x ≤ g₁ * CK' * p * x := by gcongr
  have h0 : 0 ≤ g₁ * CK * p * x := by positivity
  calc 2 * Real.log 2 * (4 * g₁ * CK * p * x) = 8 * Real.log 2 * (g₁ * CK * p * x) := by ring
    _ ≤ 16 * (g₁ * CK' * p * x) := mul_le_mul (by linarith) h1 h0 (by norm_num)
    _ = 16 * g₁ * CK' * p * x := by ring

/-- **The bound of the coarse logarithm in matrix form** (QED3.tex 31a47c5 l.18220–18235): if
`det D` is a unit and `X = D⁻¹ K` obeys the two insertion bounds `‖X‖ ≤ 2 g_1 C_K x` and
`‖X‖_{𝔖_1} ≤ 4 g_1 C_K p x` (`x = e_*^{2ε}`), with `C_K ≤ C_K'` and `2 g_1 C_K' x ≤ 1/2`, then the
trace of the logarithmic series of `X` has modulus at most `16 g_1 C_K' p x` (`B_1`) and its
exponential is `det (D + K) / det D`. The insertion bounds are hypotheses. -/
theorem norm_tsum_trace_log_inv_mul_le_coarseLogConst {n : Type*} [Fintype n] [DecidableEq n]
    {D K : Matrix n n ℂ} {g₁ CK CK' p x : ℝ} (hop : ‖D⁻¹ * K‖ ≤ 2 * g₁ * CK * x)
    (htr : traceNorm (D⁻¹ * K) ≤ 4 * g₁ * CK * p * x) (hD : IsUnit D.det) (hg₁ : 0 ≤ g₁)
    (hCK0 : 0 ≤ CK) (hCK : CK ≤ CK') (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hcond : 2 * g₁ * CK' * x ≤ 1 / 2) :
    ‖∑' i : ℕ, (-1) ^ (i + 1) * ((D⁻¹ * K) ^ i).trace / i‖ ≤ 16 * g₁ * CK' * p * x ∧
      Complex.exp (∑' i : ℕ, (-1) ^ (i + 1) * ((D⁻¹ * K) ^ i).trace / i) =
        (D + K).det / D.det := by
  have hle : 2 * g₁ * CK * x ≤ 2 * g₁ * CK' * x := by gcongr
  have hhalf : ‖D⁻¹ * K‖ ≤ 1 / 2 := (hop.trans hle).trans hcond
  have hl : 0 ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_nonneg one_le_two)
  refine ⟨(norm_tsum_trace_log_le_of_le_half hhalf).trans
    ((mul_le_mul_of_nonneg_left htr hl).trans
      (two_mul_log_two_mul_le_coarseLogConst hg₁ hCK0 hCK hp hx)), ?_⟩
  exact exp_tsum_trace_log_inv_mul hD
    (spectralRadius_lt_one_of_norm_lt_one (hhalf.trans_lt (by norm_num)))

/-- The logarithmic series vanishes at `X = 0` (QED3.tex 31a47c5 l.18229: "vanishes at zero"). -/
theorem tsum_trace_log_zero {n : Type*} [Fintype n] [DecidableEq n] :
    ∑' i : ℕ, (-1) ^ (i + 1) * ((0 : Matrix n n ℂ) ^ i).trace / i = 0 := by
  refine (tsum_congr fun i ↦ ?_).trans tsum_zero
  rcases i with _ | i
  · simp
  · simp

/-- **Reduction of the bound of `g_D^0` on the two insertion bounds** (QED3.tex 31a47c5
eq:interacting-free-coarse-log l.18169–18172, `B_1` l.18180, proof l.18220–18235). PREMISES
(named first): the two insertion bounds `‖X‖ ≤ 2 g_1 C_K x`, `‖X‖_{𝔖_1} ≤ 4 g_1 C_K p x` for
`X = D_k(A_χ)⁻¹ (D_k(a + A_χ) - D_k(A_χ))` (owed: `Renormalization/CoarseInsertionBounds`). At the
coarse operator `D_k` of a level `k ≥ 1` on `(ℤ/T)³`, `T = L^k N'` (Hermitian `γ`, balanced
nonnegative weights, `ρ ≥ 0`, mass `μ > 0`, any charge, real character `α_χ`, `D_k(0)` at the
seam `A_χ`) and a complex connection `a`, with `C_K ≤ C_K'` and `2 g_1 C_K' x ≤ 1/2`: the trace of
the logarithmic series of `X` has modulus at most `16 g_1 C_K' p x` and exponential
`det D_k(a + A_χ) / det D_k(A_χ)`. NOT the source statement. -/
theorem norm_tsum_trace_log_coarseOperatorC_le_and_exp_eq {s : Type*} [DecidableEq s]
    [Fintype s] {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (L : ℕ) [NeZero L] (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) {T N' : ℕ} [NeZero T] [NeZero N']
    (hT : T = L ^ k * N') {μ : ℝ} (hμ : 0 < μ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (a : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {g₁ CK CK' p x : ℝ}
    (hop : ‖((coarseOperatorC (n := 2)
          (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
        ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (a + chamberSeamField T αχ))
            (chamberSitePhase L k q (a + chamberSeamField T αχ))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberSeamField T αχ)))))‖
      ≤ 2 * g₁ * CK * x)
    (htr : traceNorm ((coarseOperatorC (n := 2)
          (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
        ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (a + chamberSeamField T αχ))
            (chamberSitePhase L k q (a + chamberSeamField T αχ))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberSeamField T αχ)))))
      ≤ 4 * g₁ * CK * p * x)
    (hg₁ : 0 ≤ g₁) (hCK0 : 0 ≤ CK) (hCK : CK ≤ CK') (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hcond : 2 * g₁ * CK' * x ≤ 1 / 2) :
    ‖∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC (n := 2)
          (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
        ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (a + chamberSeamField T αχ))
            (chamberSitePhase L k q (a + chamberSeamField T αχ))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberSeamField T αχ)))))
        ^ i).trace / i‖ ≤ 16 * g₁ * CK' * p * x ∧
      Complex.exp (∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC (n := 2)
          (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
        ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (a + chamberSeamField T αχ))
            (chamberSitePhase L k q (a + chamberSeamField T αχ))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberSeamField T αχ)))))
        ^ i).trace / i) =
        (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (a + chamberSeamField T αχ))
          (chamberSitePhase L k q (a + chamberSeamField T αχ))).det /
        (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ))).det := by
  have h := norm_tsum_trace_log_inv_mul_le_coarseLogConst hop htr
    (isUnit_det_coarseOperatorC_chamberSeamField hγ hw0 hwb hρ L hL k hk hT hμ q αχ)
    hg₁ hCK0 hCK hp hx hcond
  refine ⟨h.1, h.2.trans ?_⟩
  rw [add_sub_cancel]

/-- **`g_D^0` vanishes at the zero connection** (QED3.tex 31a47c5 l.18229): at `a = 0` the
insertion `D_k(0 + A_χ) - D_k(A_χ)` is zero. -/
theorem tsum_trace_log_coarseOperatorC_zero {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (k : ℕ) {T N' : ℕ}
    [NeZero T] [NeZero N'] (hT : T = L ^ k * N') (μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    ∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC (n := 2)
          (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ *
        ((coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (0 + chamberSeamField T αχ))
            (chamberSitePhase L k q (0 + chamberSeamField T αχ))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberSeamField T αχ)))))
        ^ i).trace / i = 0 := by
  simp only [zero_add, sub_self, mul_zero]
  exact tsum_trace_log_zero

/-- **Reduction of the first two displays of eq:transfer-free-input at the reference coefficients
to the level-zero factor at the placed probe, eq:interacting-P-probe-gain and the two insertion
bounds** (QED3.tex 31a47c5 l.18195–18235 with l.17991–18027 and L19835–19846).
Label RV118-h: REDUCTION on (P1), (P2), (P3); NOT the source statement. (P1) is the level-zero step
of eq:interacting-determinant-telescope (l.18008–18027 at j = 0) in ratio form at the consumer's
free ratio; it contains the identification of the placed probe with a_0(t) (l.18003–18007) AND the
level-zero frame: K′₀ = L K′₁, q₁ = L^{1/2}q₀, the characters, a_0 = (a_1)_L, m₀ = m̄η,
n = L M K′₀ are not hypotheses. (P2) is eq:interacting-P-probe-gain on the range form
Σ_{j<k} Σ_X E_j^det(X, a_j(t)), the right side of eq:interacting-P-telescope (l.17998–18000), which
the printed proof bounds (l.18260–18262, l.18318–18337); the print states it for Σ_X 𝔓_*. (P3) are
the two norms of l.18224–18227 at θ = 0. All three on the circle |t| = e_*^{3ε}/C_b only.
WEAKER than the print, first: three PREMISES, named first, on the circle `|t| = t_x = e_*^{3ε}/C_b`,
for a level family `a(t)` of the probe: (P1) the free ratio `N_0(t)` of the placed probe on
`(ℤ/n)³` is `exp (∑_{X ∈ 𝒫_0} E_0^det(X, a_0(t))) · det D_1(a_1(t)) / det D_1(0)` (the level-zero
factor of the telescope, lane C9-B, together with the identification of the placed probe with
`a_0(t)` and the level-zero frame of label RV118-h; all owed); (P2) eq:interacting-P-probe-gain
for `S(t) = ∑_{j < k} ∑_X E_j^det(X, a_j(t))`; (P3) the two insertion bounds at the stop `k` for
`X(t) = D_k(0)⁻¹ (D_k(a_k(t)) - D_k(0))`; also the charge ceiling and the cube threshold of the
telescope. With the data hypotheses of
`exists_chargeCeiling_eq_exp_sum_range_mul_of_levelZero` at every `t` of the circle, `0 < m̄ η`,
`C_b ≥ 1`, `e > 0`, `e_* ≥ e/L`, `C_fr ≥ 0`, `0 ≤ C_K ≤ C_K'`, `g_1, p_β ≥ 0`,
`2 g_1 C_K' e_*^{2ε} ≤ 1/2` and `C_fr e_*^{4ε} + B_wr + B_1 ≤ 1/4`,
`B_1 = 16 g_1 C_K' p_β e_*^{2ε}`: `|c_2| ≤ C_b² e_*^{-6ε}`, `|c_4| ≤ 16 C_b⁴ e_*^{-12ε}`,
`|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}` with `J = C_b² L^{6ε}`. Of the three inputs of
`abs_referenceFreeCoeff_le_of_telescope`, `htel` (the telescope above level zero and the
triangularization) and `hg` (`|g_D^0| ≤ B_1`) are discharged here; `hS` is (P2).
NOT the source statement. -/
theorem exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ (M : ℕ) [NeZero M], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ (K' : ℕ → ℕ) [∀ j, NeZero (K' j)] (q : ℕ → ℝ) (m₀ : ℝ)
        (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ)
        (a : ℂ → ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (M * K' j)))) (Fin 3) → ℂ)
        (n p : ℕ) [NeZero n] (mbar η : ℝ) (v : ProbeSpace)
        (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (Cb eStar e Cfr Bwr g₁ CK CK' pβ : ℝ),
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb →
          AffineSignedPerm.chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ n)
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            (mbar * η + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (cubicBackground (fun _ : Fin 3 ↦ n) 1)
            (fun b ↦ √η * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0) b) t =
          Complex.exp (∑ X ∈ connectedPolymers (L * K' 0),
              externalDeterminant (chamberDeterminantTerm ρ L M (K' 0) 0 m₀ (q 0) (αχ 0)) X
                (a t 0)) *
            ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ 1 * (L * (M * K' 1)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * K' 1)) (siteCast rfl x))
              ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
              (linkPhaseC (q 1)
                (a t 1 + chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))
              (chamberSitePhase L 1 (q 1)
                (a t 1 + chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ 1 * (L * (M * K' 1)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * K' 1)) (siteCast rfl x))
              ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) ((L : ℝ) ^ 1 * m₀)
              (linkPhaseC (q 1)
                (chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))
              (chamberSitePhase L 1 (q 1)
                (chamberSeamField (L ^ 1 * (L * (M * K' 1))) (αχ 1)))).det)) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb →
          ‖∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * K' j),
              externalDeterminant (chamberDeterminantTerm ρ L M (K' j) j m₀ (q j) (αχ j)) X
                (a t j)‖ ≤ Cfr * eStar ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → ‖((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
              (linkPhaseC (q k)
                (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
              (chamberSitePhase L k (q k)
                (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k))))⁻¹ *
            ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
                (linkPhaseC (q k)
                  (a t k + chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
                (chamberSitePhase L k (q k)
                  (a t k + chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))) -
              (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
                (linkPhaseC (q k)
                  (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
                (chamberSitePhase L k (q k)
                  (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k))))))‖
            ≤ 2 * g₁ * CK * eStar ^ (2 * ε)) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → traceNorm ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
              (linkPhaseC (q k)
                (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
              (chamberSitePhase L k (q k)
                (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k))))⁻¹ *
            ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
                (linkPhaseC (q k)
                  (a t k + chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
                (chamberSitePhase L k (q k)
                  (a t k + chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))) -
              (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
                (linkPhaseC (q k)
                  (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
                (chamberSitePhase L k (q k)
                  (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k))))))
            ≤ 4 * g₁ * CK * pβ * eStar ^ (2 * ε)) →
        1 ≤ k → ∀ hK : ∀ j, 1 ≤ j → j < k → K' j = L * K' (j + 1),
        (∀ j, 1 ≤ j → j < k → 13 ≤ K' j) →
        (∀ j, 1 ≤ j → j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, 1 ≤ j → j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, 1 ≤ j → j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, 1 ≤ j → j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, 1 ≤ j → j < k → (L : ℝ) ^ j * m₀ ≤ 1) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → ∀ j (h1 : 1 ≤ j) (hj : j < k),
          a t j = (connectionScale L (L ^ j) (M * K' j)
            ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (M * K' j))) (Fin 3) ↦
              a t (j + 1) (LatticeLink.congr
                (siteCast (outputSide_eq_of_eq_mul L j M (hK j h1 hj))) (Equiv.refl (Fin 3)) l)),
              0)).1) →
        (∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → ∀ j, 1 ≤ j → j < k →
          IsLocallyGaugeBounded (L ^ j) (L * (M * K' j)) M ((5 * M : ℕ) : ℝ) (q j ^ (-1 + ε))
            (a t j + chamberSeamField (L ^ j * (L * (M * K' j))) (αχ j))) →
        0 < mbar * η → 1 ≤ Cb → 0 < e → e / L ≤ eStar → 0 ≤ Cfr → 0 ≤ g₁ → 0 ≤ CK → CK ≤ CK' →
        0 ≤ pβ → 2 * g₁ * CK' * eStar ^ (2 * ε) ≤ 1 / 2 →
        Cfr * eStar ^ (4 * ε) + Bwr + 16 * g₁ * CK' * pβ * eStar ^ (2 * ε) ≤ 1 / 4 →
        |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 2| ≤
            Cb ^ 2 * eStar ^ (-6 * ε) ∧
          |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 4| ≤
            16 * Cb ^ 4 * eStar ^ (-12 * ε) ∧
          |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 2| ≤
            Cb ^ 2 * (L : ℝ) ^ (6 * ε) * e ^ (-6 * ε) ∧
          |referenceFreeCoeff n p (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ mbar η v β 4| ≤
            16 * (Cb ^ 2 * (L : ℝ) ^ (6 * ε)) ^ 2 * e ^ (-12 * ε) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_eq_exp_sum_range_mul_of_levelZero hρ hρ1 L hL hL1 hε
  refine ⟨ē₀, hē₀, M₀, fun M _ hLM hodd h4 hM₀ K' _ q m₀ αχ k a n p _ mbar η v β Cb eStar e Cfr
    Bwr g₁ CK CK' pβ hP1 hP2 hop htr hk hK h13 hq0 hq hα hχ hm₀ hm1 ha hB hm hCb he heL hCfr hg₁
    hCK0 hCK hpβ hcond hB₀ ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have heS : 0 < eStar := (div_pos he hL0).trans_le heL
  have hx : 0 ≤ eStar ^ (2 * ε) := Real.rpow_nonneg heS.le _
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hw0 : ∀ i, 0 ≤ (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := fun i ↦ (standardWeights_pos i).le
  have hμ : 0 < (L : ℝ) ^ k * m₀ := mul_pos (pow_pos hL0 k) hm₀
  have hG (t : ℂ) (ht : ‖t‖ = eStar ^ (3 * ε) / Cb) :=
    norm_tsum_trace_log_coarseOperatorC_le_and_exp_eq hγ hw0 sum_smul_bondDirection_standard
      hρ.le L hL1 k hk (T := L ^ k * (L * (M * K' k))) (N' := L * (M * K' k)) rfl hμ (q k)
      (αχ k) (a t k) (hop t ht) (htr t ht) hg₁ hCK0 hCK hpβ hx hcond
  refine abs_referenceFreeCoeff_le_of_telescope hρ.le hw0 hm v β hCb he hL0 hε.le heL hCfr hB₀
    (fun t ↦ ∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * K' j),
      externalDeterminant (chamberDeterminantTerm ρ L M (K' j) j m₀ (q j) (αχ j)) X (a t j))
    (fun t ↦ ∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
          (linkPhaseC (q k)
            (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
          (chamberSitePhase L k (q k)
            (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k))))⁻¹ *
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (a t k + chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
            (chamberSitePhase L k (q k)
              (a t k + chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K' k)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K' k)) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m₀)
            (linkPhaseC (q k)
              (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k)))
            (chamberSitePhase L k (q k)
              (chamberSeamField (L ^ k * (L * (M * K' k))) (αχ k))))))
      ^ i).trace / i) (fun t ht ↦ ?_) hP2 fun t ht ↦ (hG t ht).1
  exact (H M hLM hodd h4 hM₀ K' q m₀ αχ k (a t) hk hK h13 hq0 hq hα hχ hm₀ hm1 (ha t ht)
    (hB t ht) _ (hP1 t ht)).trans (by rw [← (hG t ht).2])

/-- **The hypotheses of `norm_tsum_trace_log_inv_mul_le_coarseLogConst` hold at a nonzero
insertion** (witness): `D = 1`, `K = (1/4) • 1` on `Fin 1`, `g_1 = C_K = C_K' = p = 1` and
`x = 1/4`. -/
theorem exists_coarseLogConst_data :
    ∃ D K : Matrix (Fin 1) (Fin 1) ℂ, IsUnit D.det ∧ K ≠ 0 ∧
      ‖D⁻¹ * K‖ ≤ 2 * 1 * 1 * (1 / 4 : ℝ) ∧ traceNorm (D⁻¹ * K) ≤ 4 * 1 * 1 * 1 * (1 / 4 : ℝ) ∧
      2 * 1 * 1 * (1 / 4 : ℝ) ≤ 1 / 2 := by
  have hK : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ * ((1 / 4 : ℂ) • 1)‖ ≤ 1 / 4 := by
    rw [inv_one, one_mul, norm_smul]
    calc ‖(1 / 4 : ℂ)‖ * ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ ‖(1 / 4 : ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left l2_opNorm_one_le (norm_nonneg _)
      _ = 1 / 4 := by norm_num
  refine ⟨1, (1 / 4 : ℂ) • 1, by simp, smul_ne_zero (by norm_num) one_ne_zero, ?_, ?_,
    by norm_num⟩
  · linarith
  · have h := traceNorm_le_card_mul_norm ((1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ * ((1 / 4 : ℂ) • 1))
    rw [Fintype.card_fin, Nat.cast_one, one_mul] at h
    linarith

/-- **The printed condition `2 g_1 C_K' e_*^{2ε} ≤ 1/2` holds at a positive `e_*`** (witness of
l.18190): for `g_1 C_K' > 0` and `ε > 0`, `e_* = (4 g_1 C_K')^{-1/(2ε)}` gives equality. -/
theorem exists_eStar_coarseLogCond {g₁ CK' ε : ℝ} (hg : 0 < g₁ * CK') (hε : 0 < ε) :
    ∃ eStar : ℝ, 0 < eStar ∧ 2 * g₁ * CK' * eStar ^ (2 * ε) = 1 / 2 := by
  have h4 : 0 < 4 * (g₁ * CK') := by positivity
  refine ⟨(4 * (g₁ * CK')) ^ (-(1 / (2 * ε))), Real.rpow_pos_of_pos h4 _, ?_⟩
  rw [← Real.rpow_mul h4.le, neg_mul, one_div_mul_cancel (by positivity), Real.rpow_neg_one,
    show 2 * g₁ * CK' = 2 * (g₁ * CK') by ring, mul_inv_eq_iff_eq_mul₀ h4.ne']
  ring

end AbelianGauge
