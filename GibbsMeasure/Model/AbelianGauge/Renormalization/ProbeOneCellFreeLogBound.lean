/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellGain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellInsertion
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTraceLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeSupportBox
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantInput

/-!
# The bound `|ℓ₀| ≤ B₀` of the one-cell free logarithm

QED3.tex 31a47c5 eq:interacting-free-log-bound (l.18207): `|ℓ₀(t)| ≤ B₀` for `|t| ≤ t_x`, with
`B₀ = C_fr e_*^{4ε} + B_wr + B_1` (eq:interacting-free-log-constants, l.18176–18181) and
`t_x = e_*^{3ε}/C_b`, `C_b = 1 + √h C_β` (l.17920–17922). Proof l.18338–18341: the probe gain
eq:interacting-P-probe-gain (l.18204–18206) "together with `|g_D^0| ≤ B_1`", the latter from the
two insertion bounds of l.18220–18230.

* `card_image_cubeIndex_pow_probe_referenceCellForm_le`: the blocks of side `L^k` (the coarse sites
  of `D_k`) met by the stop probe of a cell copy number at most `((2r + 4)/a_* + 2M + 4)³`, the
  count that the trace-norm bound of l.18227 takes from `p_β`.
* `mul_mul_le_mul_mul_swap`: the arithmetic of that bound.
* `norm_tsum_trace_log_chamberProbe_le_of_mem_ball`: `|g_D^0(t)| ≤ 16 g_1 C_K' p e_*^{2ε}` on the
  printed disc, a REDUCTION on the terminal input at the seam.
* `exists_norm_oneCellFreeLog_le`: eq:interacting-free-log-bound at the object `ℓ₀` of
  `oneCellFreeLog_neg_eq_and_conj_ofReal_eq`, a THEOREM.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain ChamberDirac
open scoped ContDiff NNReal

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section FreeLogBound

/-- **The unit blocks of the stop probe of a cell copy** (QED3.tex 31a47c5 l.18220–18227: the
trace-norm insertion bound `‖D_*(c_θ)⁻¹ K‖_{𝔖_1} ≤ 4 g_1 C_K p_β e_*^{2ε}` takes from `p_β` the
number of the unit blocks met by the probe; eq:interacting-support-number l.17283–17284 with
`D_β^buf` read as `2r + 4`, `η ≤ 1`). For the stop probe `ĉ = e⁻¹ L^{-k/2} â_c` of the copy in
the cell `c` (`â_c` the periodized source of `referenceCellForm p η v β c`, `β` supported in the
ball of radius `r` about `z`): the blocks `cubeIndex (L^k) (L M K'_k)` of side `L^k` (the coarse
sites of `D_k`) that contain an endpoint of a link with `ĉ ≠ 0` number at most
`((2r + 4)/(η L^k) + 2M + 4)³`, `M = L^m`. -/
theorem card_image_cubeIndex_pow_probe_referenceCellForm_le (L m T K k : ℕ) [NeZero L]
    {η r e : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (p : ℕ) (v : ProbeSpace)
    (c : Fin 3 → ℕ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ)
    (hĉ : ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) :
    ((((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter
        fun x ↦ ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
          (cubeIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)))).card : ℝ) ≤
      ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 := by
  have hbox := forall_val_sub_le_of_mul_periodizedSource_referenceCellForm
    (n := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) hη hβz p v c
    (e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹)
  have hB := fun (x : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
      (μ : Fin 3) (hx : ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0) ↦
    hbox x μ (by simpa only [hĉ] using hx)
  have hL0 : 0 < L := NeZero.pos L
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 hL0) k
  have haj : 0 < η * (L : ℝ) ^ k := mul_pos hη hLk
  have key : ∀ x : ℝ, x * η ≤ 2 * r + 4 * η →
      x / ((L ^ k : ℕ) : ℝ) ≤ (2 * r + 4) / (1 * (η * (L : ℝ) ^ k)) := by
    intro x hx
    rw [one_mul, Nat.cast_pow, div_le_div_iff₀ hLk haj]
    calc x * (η * (L : ℝ) ^ k) = x * η * (L : ℝ) ^ k := by ring
      _ ≤ (2 * r + 4 * η) * (L : ℝ) ^ k := mul_le_mul_of_nonneg_right hx hLk.le
      _ ≤ (2 * r + 4) * (L : ℝ) ^ k := mul_le_mul_of_nonneg_right (by linarith) hLk.le
  have h := (card_probeCubes_le (s := L ^ k) (N := L * (L ^ m * chamberFlowSide L m T K k)) rfl
    ĉ _ hB (D := 2 * r + 4) (M := 1) (Λ := 1) (by linarith) le_rfl haj le_rfl (mul_one _)
    (key _ (cast_floor_add_one_mul_le hη hr))).2
  have hM1 : (1 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.one_le_cast.2 (pow_pos hL0 m)
  have h0 : 0 ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) := div_nonneg (by linarith) haj.le
  rw [one_pow, one_mul] at h
  exact h.trans (pow_le_pow_left₀ (by linarith) (by linarith) 3)

/-- `a i c ≤ a p x` for `0 ≤ a`, `i ≤ x`, `c ≤ p`, `0 ≤ c` and `0 ≤ x` (the arithmetic of the
trace-norm bound `4 g_1 C_K' 𝔦 #P ≤ 4 g_1 C_K' p_β e_*^{2ε}`). -/
theorem mul_mul_le_mul_mul_swap {a i x c p : ℝ} (ha : 0 ≤ a) (hi : i ≤ x) (hc : c ≤ p)
    (hc0 : 0 ≤ c) (hx : 0 ≤ x) : a * i * c ≤ a * p * x :=
  calc a * i * c = a * (i * c) := by ring
    _ ≤ a * (x * p) := mul_le_mul_of_nonneg_left (mul_le_mul hi hc hc0 hx) ha
    _ = a * p * x := by ring

open scoped Matrix.Norms.L2Operator in
/-- **`|g_D^0| ≤ B_1` on the printed disc: a REDUCTION on the terminal input at the seam**
(QED3.tex 31a47c5 prop:interacting-one-cell, proof l.18220–18230: the series "converges, is
analytic, vanishes at zero, and has modulus at most `B_1`", `B_1 = 16 g_1 C_K' p_β e_*^{2ε}`,
l.18180; at `θ = 0`, on `|t| < t_x^+`, l.17923, under l.18190). PREMISE, named first: the terminal
input at the seam `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one
(eq:interacting-terminal-input l.17409–17413; discharged in `exists_norm_oneCellFreeLog_le`).
WEAKER than the print, said first: the base is the seam (`g_D^0` only); `|q| ≤ e_*` and the probe
bound `L^k |ĉ| ≤ C_β / e` are hypotheses; `k ≥ 1`, `ρ ≤ 1`, `0 < μ₋ ≤ μ`; `p_β` enters as any
bound `p` of the number of the blocks of a set `P` that contains the endpoint blocks of the
supporting bonds of `ĉ`. At the chamber data of `norm_insertion_chamberProbe_le_of_mem_ball`,
every `t` of the printed disc has `|g(t)| ≤ 16 g_1 C_K' p e_*^{2ε}`, `g` the trace-log series of
eq:interacting-free-coarse-log (l.18169–18172) at `C₀ = A_χ`, `g_1 = (1 - L⁻¹)⁻¹ + 4/μ₋`,
`C_K' = 1328 𝒮²`. Route: the two insertion bounds of
`insertionBounds_chamberProbe_of_terminalInput` at the blocks `P` (the trace norm with `#P`), then
`norm_tsum_trace_log_coarseOperatorC_le_and_exp_eq` at `x = e_*^{2ε}`. -/
theorem norm_tsum_trace_log_chamberProbe_le_of_mem_ball {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N' : ℕ) [NeZero N']
    [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm) (hμm : μm ≤ μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ) {P : Finset (Fin 3 → ZMod N')}
    (hĉP : ∀ (y : Fin 3 → ZMod (L ^ k * N')) (ν : Fin 3), ĉ ⟨y, ν⟩ ≠ 0 →
      torusBlockIndex (L ^ k) N' y ∈ P ∧ torusBlockIndex (L ^ k) N' (y + Pi.single ν 1) ∈ P)
    {e es h Cβ ε pβ : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ)
    (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (hq : |q| ≤ es)
    (hĉ : ∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) (hP : (#P : ℝ) ≤ pβ) {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hS : (Matrix.blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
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
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ))) :
    ‖∑' i : ℕ, (-1) ^ (i + 1) *
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ *
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
          (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
            chamberSeamField (L ^ k * N') αχ))) -
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ))))) ^ i).trace / i‖ ≤
      16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * pβ * es ^ (2 * ε) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have hM : ∀ l, |ĉ l| ≤ Cβ / e / (L : ℝ) ^ k := fun l ↦ by
    rw [le_div_iff₀ hLk, mul_comm]
    have h1 := hĉ l
    push_cast at h1
    exact h1
  have h𝔦eq : (L : ℝ) ^ k * |q| * ‖t‖ * (Cβ / e / (L : ℝ) ^ k) = |q| * ‖t‖ * (Cβ / e) := by
    have h1 : (L : ℝ) ^ k * |q| * ‖t‖ * (Cβ / e / (L : ℝ) ^ k) =
        |q| * ‖t‖ * (Cβ / e) * ((L : ℝ) ^ k / (L : ℝ) ^ k) := by ring
    rw [h1, div_self hLk.ne', mul_one]
  have h𝔦3 : (L : ℝ) ^ k * |q| * ‖t‖ * (Cβ / e / (L : ℝ) ^ k) ≤ es ^ (3 * ε) := by
    rw [h𝔦eq]
    exact abs_mul_norm_mul_div_le_rpow_of_mem_ball hes0 hh hCβ hesh hq ht
  have h32 : es ^ (3 * ε) ≤ es ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith)
  have hb0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hg1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm := by
    have hLi : 0 < (L : ℝ)⁻¹ := inv_pos.2 hL0
    have h1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ := (one_le_inv₀ hb0).2 (by linarith)
    have h2 : 0 < 4 / μm := div_pos (by norm_num) hμm0
    linarith
  have hg0 : 0 ≤ 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
  have hg4 : 0 ≤ 4 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * ‖t‖ * (Cβ / e / (L : ℝ) ^ k) :=
    mul_nonneg (by positivity) (div_nonneg (div_pos hCβ he).le hLk.le)
  have h𝔦x : (L : ℝ) ^ k * |q| * ‖t‖ * (Cβ / e / (L : ℝ) ^ k) ≤ es ^ (2 * ε) := h𝔦3.trans h32
  obtain ⟨h𝔦, hsmall⟩ :=
    le_one_div_four_and_mul_le_of_insertion_condition hg1 h𝒮 h𝔦0 h𝔦x hcond
  obtain ⟨hop, htr⟩ := insertionBounds_chamberProbe_of_terminalInput hρ hρ1 L hLo hL k hk N'
    hμm0 hμm q αχ ĉ hĉP hM t h𝔦 h𝒮 hS hsmall
  have e1 : (t • fun l ↦ (ĉ l : ℂ)) = fun l ↦ t * (ĉ l : ℂ) := rfl
  rw [e1] at hop htr
  have hx0 : 0 ≤ es ^ (2 * ε) := Real.rpow_nonneg hes0.le _
  have hp0 : 0 ≤ pβ := (Nat.cast_nonneg _).trans hP
  exact (norm_tsum_trace_log_coarseOperatorC_le_and_exp_eq isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL k hk
    (T := L ^ k * N') (N' := N') rfl (hμm0.trans_le hμm) q αχ (fun l ↦ t * (ĉ l : ℂ))
    (hop.trans (mul_le_mul_of_nonneg_left h𝔦x hg0))
    (htr.trans (mul_mul_le_mul_mul_swap hg4 h𝔦x hP (Nat.cast_nonneg _) hx0))
    (by linarith) (by positivity) le_rfl hp0 hx0 hcond).1

/-- **eq:interacting-free-log-bound: `|ℓ₀(t)| ≤ B₀` for `|t| ≤ t_x`** (QED3.tex 31a47c5
prop:interacting-one-cell l.18207 with eq:interacting-free-log-constants l.18176–18181 and
`t_x = e_*^{3ε}/(1 + √h C_β)`, l.17920–17922; proof l.18338–18341), ONE statement at the object
`ℓ₀` of `oneCellFreeLog_neg_eq_and_conj_ofReal_eq` (level `k`, the stop probe `ĉ` of the copy in
the cell `c`), a THEOREM: no premise is another statement's conclusion. HYPOTHESES BEYOND
l.18186–18194, said first: the frame of the probe gain at a cell copy,
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm` (the
existential `a` and `ē₀`, not identified with the print's frame; the separation
`2 (r + 5η/2) < n η` of the periodic copies; one bound `B` of the first and second partials of
`β`; per-level masses `0 ≤ m_j ≤ L^{-j}`; real characters; `e_* ≤ 1`, `ε ≤ 1/2`); the frame of
the insertion bound `norm_insertion_chamberProbe_le_of_mem_ball` (the base is the seam `A_χ` of a
real character, `θ = 0`, `g_D^0` only; the coarse charge `|q| ≤ e_*`; `𝒮` and `M₀` the existential
constants of the terminal input at the seam,
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`, with `M₀ ≤ M`, `K'_k ≥ 2`,
`0 < μ₋ ≤ μ ≤ 1`, `k ≥ 1`, `ρ ≤ 1`); `η ≤ 1`; `D_β^buf` read as any
`D ≥ 2r + 4`. The printed `2 g_1 C_K' e_*^{2ε} ≤ 1/2` (l.18190) and `r_* > 31L + 16` are
hypotheses as in the print; `B₀ ≤ 1/4`, `τ_s ≥ 1`, `52 B_1 e^{-τ_s} ≤ e_*^{1/4-9ε}` and the factor
conditions are not used. THE CONSTANT IS NOT THE PRINT'S `B₀` in: `C_K' = 1328 𝒮²` at the
existential `𝒮` (the print calibrates `𝒮 = C^F (24/γ^F)³`, l.17440), `C_d` the printed
`determinantCalibConst` at the existential threshold `a`; otherwise the tokens are the print's:
`C_fr = 2592 C_d K_pol C_β² (M² D³ L⁴ h⁻² + 8 M⁵ h)`, `B_wr = 16 e⁶ C_d M³ K_pol p_β e^{-r_*}`,
`B_1 = 16 g_1 C_K' p_β e_*^{2ε}`, `K_pol = count₀`, `p_β = (D/a_* + 2M + 4)³`, `r_* = L K'_k`,
`g_1 = b₋⁻¹ + 4/μ₋`, `b₋ = 1 - L⁻¹`, `M = L^m`. Not stated here: `N₀ = e^{ℓ₀}`, the analyticity,
the evenness, reality and cell independence (separate statements), `w_c`. Route (l.18338–18341):
the probe gain at the copy (its first clause, on `|t| √h C_β < e_*^{3ε}`, at the level family of
`t ĉ`), `es^{-2ε} |t|² ≤ es^{4ε}` on `|t| ≤ t_x`, and `|g_D^0| ≤ B_1` from
`norm_tsum_trace_log_chamberProbe_le_of_mem_ball` at the blocks met by the probe
(`card_image_cubeIndex_pow_probe_referenceCellForm_le`). -/
theorem exists_norm_oneCellFreeLog_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh)
    (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      k ≤ K → m + 1 ≤ T + (K - k) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ),
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (aj : ℕ → ℝ) (as es h Cβ D e : ℝ), 0 < h → 0 < e →
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      η * ((L ^ k : ℕ) : ℝ) = as → (as = h / L ∨ as = h / L ^ 2) → es = e * √as → es ≤ 1 →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ D →
      (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
        ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      1 ≤ k → M₀ ≤ ((L ^ m : ℕ) : ℝ) → 2 ≤ chamberFlowSide L m T K k →
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (q : ℝ) (αc : Set.powersetCard (Fin 3) 1 → ℝ), |q| ≤ es →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t : ℂ, ‖t‖ ≤ es ^ (3 * ε) / (1 + √h * Cβ) →
      ‖(∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
          accumulatedDeterminant
            (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
            (A := fun j ↦ LatticeLink
              (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
            (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
            (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
              then (X.image (torusCoarse L (chamberFlowSide L m T K j))).map
                (siteCast h).toEmbedding else ∅)
            (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
              then (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                  c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
              (mj j) (ej j) (αχ j))
            k X (fun l ↦ t * (ĉ l : ℂ))) +
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k)
                (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                αc))
              (chamberSitePhase L k q (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                αc)))⁻¹ *
            ((coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k)
                  (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                  αc))
                (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                  αc))) -
              (coarseOperatorC (n := 2)
                (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k)
                  (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                  αc))
                (chamberSitePhase L k q (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
                  αc))))) ^ i).trace / i‖ ≤
        2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
          8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (4 * ε) +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) +
        16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 * es ^ (2 * ε) := by
  obtain ⟨_ϑ, -, 𝒮, h𝒮, M₀, HS⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hL (by omega)
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm hρ hρ1 L
      hL hL5 hε hε2 hαh0 hαh1
  refine ⟨𝒮, h𝒮, M₀, a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata
    Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v c ĉ aj as es h Cβ D e hh he hĉ has hash
    hes hes1 hCβ hD hlevj hrs hk hM₀ hK' μ μm hμm0 hμm hμ1 q αc hq hcond t ht ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hL0 k)
  have has0 : 0 < as := by
    rw [← has]
    exact mul_pos hη hLk
  have hash' : as ≤ h := by
    rcases hash with h1 | h1
    · rw [h1]
      exact div_le_self hh.le hL1'
    · rw [h1]
      exact div_le_self hh.le (one_le_pow₀ hL1')
  have hah : η * ((L ^ k : ℕ) : ℝ) ≤ h := by
    rw [has]
    exact hash'
  have hes0 : 0 < es := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 has0)
  have hesh : es ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hash') he.le
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos two_pos hsh)
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) hB
  have hD0 : 0 ≤ D := by linarith
  have h3 : 0 < es ^ (3 * ε) := Real.rpow_pos_of_pos hes0 _
  have hCb : 0 < 1 + √h * Cβ := add_pos_of_pos_of_nonneg one_pos (mul_pos hsh hCβ0).le
  have ht1 : ‖t‖ * (1 + √h * Cβ) ≤ es ^ (3 * ε) := (le_div_iff₀ hCb).1 ht
  have hdisc : ‖t‖ * (√h * Cβ) < es ^ (3 * ε) := by
    rcases (norm_nonneg t).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact h3
    · linarith
  have hball : t ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) := by
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ (mul_pos hsh hCβ0)]
    exact hdisc
  obtain ⟨A, hA, hAeq⟩ := exists_levelFamily_eq_rpow_mul L m T K k hlev (fun l ↦ t * (ĉ l : ℂ))
  have hAk : A k = fun l ↦ t * (ĉ l : ℂ) := by
    funext l
    rw [hAeq k rfl l, sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul]
    obtain ⟨x, μ'⟩ := l
    simp only [LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply]
  have key := (H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata Cd hCd
    β z η r B hη hr hB hβ hβz hB₁ hB₂ hsep p v c ĉ aj as es h Cβ D e hh he hĉ has hash hes hes1
    hCβ (by linarith) hlevj hrs t hdisc A hA hAk).1
  rw [hAk] at key
  have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he
    (pow_pos hL0 k) hB hβ hβz hB₁ hB₂ hsep hah p v c ĉ hĉ).2.2.2
  have hcl' : ∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e := fun l ↦ by
    rw [hCβ]
    exact hcl l
  have hS := (HS k hk (L ^ m) (chamberFlowSide L m T K k) hLM hoddM h4 hM₀ hK' μ
    (hμm0.trans_le hμm) hμ1 q αc).2.2
  have hcount := card_image_cubeIndex_pow_probe_referenceCellForm_le L m T K k hη hη1 hr hβz p
    v c ĉ hĉ
  have has' : η * (L : ℝ) ^ k = as := by rw [← has, Nat.cast_pow]
  have hq0 : 0 ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4 := by
    have h1 : 0 ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) := by
      rw [has']
      exact div_nonneg (by linarith) has0.le
    have h2 : (0 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hle : (2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4 ≤
      D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4 := by
    have h1 : (2 * r + 4) / (η * (L : ℝ) ^ k) ≤ D / as := by
      rw [has']
      exact div_le_div_of_nonneg_right hD has0.le
    linarith
  have hPβ := hcount.trans (pow_le_pow_left₀ hq0 hle 3)
  have hg := norm_tsum_trace_log_chamberProbe_le_of_mem_ball hρ.le hρ1 L hL (by omega) k hk
    (L * (L ^ m * chamberFlowSide L m T K k)) hμm0 hμm q αc ĉ
    (P := ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter
      fun x ↦ ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
        (cubeIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))))
    (fun y ν hy ↦ ⟨mem_image.2 ⟨y, mem_filter.2 ⟨mem_univ _, ν, Or.inl hy⟩, rfl⟩,
      mem_image.2 ⟨y + Pi.single ν 1, mem_filter.2 ⟨mem_univ _, ν,
        Or.inr (by rwa [add_sub_cancel_right])⟩, rfl⟩⟩)
    hes0 hes1 hh hCβ0 hesh hε.le hq hcl' hPβ h𝒮 hS hcond hball
  have hc0 : (0 : ℝ) ≤ count₀ := by
    unfold Polymer.count₀
    positivity
  have hCd0 : 0 ≤ Cd := by
    rw [hCd]
    exact determinantCalibConst_nonneg CF CPph (Nat.cast_nonneg _)
  have hY0 : 0 ≤ ((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
      8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hD0 3)) (by positivity))
      (mul_nonneg (by positivity) hh.le)
  have hX0 : 0 ≤ 2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 *
      ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCd0) hc0) (sq_nonneg _)) hY0
  have ht3 : ‖t‖ ≤ es ^ (3 * ε) :=
    ht.trans (div_le_self h3.le (by linarith [mul_pos hsh hCβ0]))
  have hsq : es ^ (-2 * ε) * ‖t‖ ^ 2 ≤ es ^ (4 * ε) := by
    have h1 : ‖t‖ ^ 2 ≤ (es ^ (3 * ε)) ^ 2 := pow_le_pow_left₀ (norm_nonneg t) ht3 2
    have h2 : es ^ (-2 * ε) * (es ^ (3 * ε)) ^ 2 = es ^ (4 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hes0.le, ← Real.rpow_add hes0]
      congr 1
      push_cast
      ring
    calc es ^ (-2 * ε) * ‖t‖ ^ 2 ≤ es ^ (-2 * ε) * (es ^ (3 * ε)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hes0.le _)
      _ = es ^ (4 * ε) := h2
  have hX : 2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 *
      ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (-2 * ε) * ‖t‖ ^ 2 ≤
      2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 *
      ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (4 * ε) :=
    (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hsq hX0)
  refine (norm_add_le _ _).trans ?_
  linarith [add_le_add key hg, hX]

end FreeLogBound

end AbelianGauge
