/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseProbeInsertion
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SeamTerminalInput

/-!
# The insertion bound of the one-cell coarse logarithm on the printed disc

The first bound of the proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18220–18225),
`‖D_*(c_θ)⁻¹ K‖_op ≤ 2 g_1 C_K e_*^{2ε} ≤ 1/2` for `K = D_*(c_θ + t ĉ_c) - D_*(c_θ)`, on the
disc `|t| < t_x^+ = e_*^{3ε}/(√h C_β)` of eq:interacting-mark-radii (l.17919–17923), under the
condition `2 g_1 C_K' e_*^{2ε} ≤ 1/2` of eq:interacting-one-cell-conditions (l.18190).

WEAKER than the print, said first: the base is the seam `A_χ` (`θ = 0`, the base of `g_D^0`); the
charge of the coarse operator is a hypothesis `|q| ≤ e_*` (the print's `ε_B = e_* |B|_∞`,
l.17351); the sup bound of the probe `L^k |ĉ| ≤ C_β / e` (l.17253–17254, at the copy
`stopClauses_mul_periodizedSource_referenceCellForm`) is a hypothesis; `𝒮` is the existential
constant of the terminal input at the seam,
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le` (the print calibrates
`𝒮 = C^F (24/γ^F)³`, l.17440), with the side conditions `M ≥ M₀`, `K' ≥ 2` and
`0 < μ₋ ≤ μ ≤ 1` of that statement, `k ≥ 1` and `ρ ≤ 1`.
The radius is the PRINTED one, and the condition is the printed l.18190 with the print's own
`C_K' = 1328 𝒮²` (l.17678): the integrated insertion bound (l.17714–17725) carries `C_K'`. The
print displays `2 g_1 C_K e_*^{2ε}` with `C_K = 226 𝒮²` (l.18225, l.17442); the compiled bound is
`2 g_1 (1328 𝒮²) e_*^{3ε}`; the two are not comparable.

* `abs_mul_norm_mul_div_le_rpow_of_mem_ball`: on the disc `|q| |t| C_β / e ≤ e_*^{3ε}`
  (l.17931–17934, `e_* |𝒞(t)|_∞ < e_*^{3ε}`).
* `le_one_div_four_and_mul_le_of_insertion_condition`: the condition l.18190 gives the smallness
  `𝔦 ≤ 1/4` and `146 𝔦 𝒮 ≤ 1/2` of the segment bounds.
* `norm_insertion_chamberProbe_le_of_mem_ball`: the bound on the disc, a REDUCTION on the terminal
  input at the seam (`insertionBounds_chamberProbe_of_terminalInput`).
* `exists_norm_insertion_chamberProbe_le_of_mem_ball`: the bound on the disc with the terminal
  input discharged (`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`).

## References

* QED3.tex 31a47c5: l.17253–17254, l.17351, l.17440, l.17678, l.17714–17725, l.17784,
  l.17919–17934, l.18189–18194, l.18220–18225.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The probe charge on the printed disc** (QED3.tex 31a47c5 l.17931–17934 with
eq:interacting-mark-radii l.17919–17923 and `e_* ≤ e √h`): for `0 < e_*`, `0 < h`, `0 < C_β`,
`e_* ≤ e √h`, `|q| ≤ e_*` and `|t| < e_*^{3ε}/(√h C_β)`: `|q| |t| C_β / e ≤ e_*^{3ε}`. -/
theorem abs_mul_norm_mul_div_le_rpow_of_mem_ball {q e es h Cβ ε : ℝ} {t : ℂ} (hes : 0 < es)
    (hh : 0 < h) (hCβ : 0 < Cβ) (hesh : es ≤ e * √h) (hq : |q| ≤ es)
    (ht : t ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ))) :
    |q| * ‖t‖ * (Cβ / e) ≤ es ^ (3 * ε) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes.trans_le hesh) hs.le
  have ht' : ‖t‖ ≤ es ^ (3 * ε) / (√h * Cβ) := by
    rw [Metric.mem_ball, dist_zero_right] at ht
    exact ht.le
  have hx : 0 ≤ es ^ (3 * ε) := Real.rpow_nonneg hes.le _
  calc |q| * ‖t‖ * (Cβ / e) ≤ es * (es ^ (3 * ε) / (√h * Cβ)) * (Cβ / e) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hq ht' (norm_nonneg _) hes.le)
          (div_pos hCβ he).le
    _ = es * (es ^ (3 * ε) / (√h * e)) := by
        rw [mul_assoc, div_mul_div_comm, show √h * Cβ * e = √h * e * Cβ by ring,
          mul_div_mul_right _ _ hCβ.ne']
    _ ≤ es * (es ^ (3 * ε) / es) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hx hes (by rw [mul_comm]; exact hesh)) hes.le
    _ = es ^ (3 * ε) := by
        rw [mul_div_assoc']
        exact mul_div_cancel_left₀ _ hes.ne'

/-- **The printed condition gives the smallness of the segment bounds** (QED3.tex 31a47c5
eq:interacting-one-cell-conditions l.18190, `2 g_1 C_K' e_*^{2ε} ≤ 1/2` with `C_K' = 1328 𝒮²`):
for `g ≥ 1`, `𝒮 ≥ 1` and `0 ≤ y ≤ x` with `2 g (1328 𝒮²) x ≤ 1/2`: `y ≤ 1/4` and
`146 y 𝒮 ≤ 1/2`. -/
theorem le_one_div_four_and_mul_le_of_insertion_condition {g S x y : ℝ} (hg : 1 ≤ g)
    (hS : 1 ≤ S) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hc : 2 * g * (1328 * S ^ 2) * x ≤ 1 / 2) :
    y ≤ 1 / 4 ∧ 146 * y * S ≤ 1 / 2 := by
  have hx0 : 0 ≤ x := hy0.trans hyx
  have hP : 0 ≤ S ^ 2 * x := by positivity
  have e1 : 2 * g * (1328 * S ^ 2) * x = 2656 * (g * (S ^ 2 * x)) := by ring
  have h2 : S ^ 2 * x ≤ g * (S ^ 2 * x) := le_mul_of_one_le_left hP hg
  have hS2 : 1 ≤ S ^ 2 := one_le_pow₀ hS
  have h3 : x ≤ S ^ 2 * x := le_mul_of_one_le_left hx0 hS2
  have hSS : S ≤ S ^ 2 := by nlinarith
  have h5 : y * S ≤ x * S := mul_le_mul_of_nonneg_right hyx (by linarith)
  have h6 : x * S ≤ x * S ^ 2 := mul_le_mul_of_nonneg_left hSS hx0
  have hgP : 0 ≤ g * (S ^ 2 * x) := mul_nonneg (by linarith) hP
  exact ⟨by linarith, by linarith⟩

open scoped Matrix.Norms.L2Operator in
/-- A THEOREM [:117: a REDUCTION; premise, named first: the terminal input at the seam,
`‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one], certified on its statement and binders.
The first bound of the proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18220–18225) IN THE
FORM `‖D_k(A_χ)⁻¹ K(t)‖_op ≤ 2 g_1 C_K' e_*^{3ε}` and `≤ 1/2`, `K(t) = D_k(t ĉ + A_χ) − D_k(A_χ)`,
on the printed disc `|t| < e_*^{3ε}/(√h C_β)` (l.17923), under the first clause of
eq:interacting-one-cell-conditions (l.18190), with `C_K' = 1328 𝒮²` (l.17678) and `g_1 = (1 − L⁻¹)⁻¹
+ 4/μ₋` (l.14724, l.17784). NOT the print's displayed inequality: the print writes `2 g_1 C_K
e_*^{2ε}` with `C_K = 226 𝒮²` (l.17442), the constant of eq:interacting-coarse-first on `𝒲`
(l.17468–17479); here the probe is the enlargement of the real base and the constant is that of the
enlarged set (l.17675–17725); the two bounds are not comparable. The operator norm only: the
trace-norm bound of l.18226–18227, which the bound `|g_D^0| ≤ B_1` uses (l.18229–18231, l.18340), is
not in this statement. BINDER ORDER: `𝒮 ≥ 1` and `M₀` after `(ρ, L)` only, before the level `k ≥ 1`,
the cube side `M ≥ M₀`, `K' ≥ 2`, the masses `0 < μ₋ ≤ μ ≤ 1`, the charge, the character, the probe,
`e`, `e_*`, `h`, `C_β`, `ε` and `t`. WEAKER than the print: the base is the seam (`θ = 0`); `𝒮` is
this library's constant, not the calibrated `𝒮 = C^F (24/γ^F)³` (l.17440), and the clause of l.18190
is asked at this constant; `|q| ≤ e_*` (l.17351) and the probe bound `L^k |ĉ| ≤ C_β/e`
(l.17253–17254) are hypotheses, `ĉ` any real link field with that bound; `L ∣ M`, `M/L` odd, `4L <
M`. At `ε = 0` the condition cannot hold. **The insertion bound of the one-cell coarse logarithm on
the printed disc: a REDUCTION on the terminal input at the seam** (QED3.tex 31a47c5
prop:interacting-one-cell, proof l.18220–18225, `‖D_*(c_θ)⁻¹ K‖_op ≤ 2 g_1 C_K e_*^{2ε} ≤ 1/2`, at
`θ = 0`, on `|t| < t_x^+`, l.17923). PREMISE, named first: the terminal input at the seam
`‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one (eq:interacting-terminal-input
l.17409–17413; discharged in `exists_norm_insertion_chamberProbe_le_of_mem_ball`). WEAKER than the
print, said first: the base is the seam (`g_D^0` only); `|q| ≤ e_*` and the probe bound `L^k |ĉ| ≤
C_β / e` (l.17253–17254) are hypotheses; `k ≥ 1`, `ρ ≤ 1`, `0 < μ₋ ≤ μ`. At the chamber data of the
stop level (doubled Pauli spins, weights `(6, 6√2, 6√2, 6)`, odd `L > 1`, mesh `L^{-k}`, penalty
`b_k`, the blocks of side `L^k` of `(ℤ/(L^k N'))³`), with the printed condition `2 g_1 C_K' e_*^{2ε}
≤ 1/2` (l.18190, `g_1 = (1 - L⁻¹)⁻¹ + 4/μ₋`, l.17784 and l.14724, `C_K' = 1328 𝒮²`, l.17678), every
`t` of the printed disc `|t| < e_*^{3ε}/(√h C_β)` has `X(t) = D_k(A_χ)⁻¹ (D_k(t ĉ + A_χ) -
D_k(A_χ))` with `‖X(t)‖ ≤ 2 g_1 C_K' e_*^{3ε}` and `‖X(t)‖ ≤ 1/2`, in the tokens of the premise
`hop` of `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog`. -/
theorem norm_insertion_chamberProbe_le_of_mem_ball {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N' : ℕ) [NeZero N']
    [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm) (hμm : μm ≤ μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ) {e es h Cβ ε : ℝ}
    (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ) (hesh : es ≤ e * √h)
    (hε : 0 ≤ ε) (hq : |q| ≤ es) (hĉ : ∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) {𝒮 : ℝ}
    (h𝒮 : 1 ≤ 𝒮)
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
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ))) :
    ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ *
      ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))) -
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ))))‖ ≤
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (3 * ε) ∧
    ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ *
      ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))) -
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ))))‖ ≤ 1 / 2 := by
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
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * ‖t‖ * (Cβ / e / (L : ℝ) ^ k) :=
    mul_nonneg (by positivity) (div_nonneg (div_pos hCβ he).le hLk.le)
  obtain ⟨h𝔦, hsmall⟩ :=
    le_one_div_four_and_mul_le_of_insertion_condition hg1 h𝒮 h𝔦0 (h𝔦3.trans h32) hcond
  have key := (insertionBounds_chamberProbe_of_terminalInput hρ hρ1 L hLo hL k hk N' hμm0 hμm q
    αχ ĉ (P := Finset.univ) (fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩) hM t h𝔦 h𝒮 hS
    hsmall).1
  have e1 : (t • fun l ↦ (ĉ l : ℂ)) = fun l ↦ t * (ĉ l : ℂ) := rfl
  rw [e1] at key
  have hb : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) *
      ((L : ℝ) ^ k * |q| * ‖t‖ * (Cβ / e / (L : ℝ) ^ k)) ≤
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (3 * ε) :=
    mul_le_mul_of_nonneg_left h𝔦3 hg0
  have hb2 : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (3 * ε) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h32 hg0).trans hcond
  exact ⟨key.trans hb, (key.trans hb).trans hb2⟩

open scoped Matrix.Norms.L2Operator in
/-- A THEOREM [:117: a REDUCTION; premise, named first: the terminal input at the seam,
`‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one], certified on its statement and binders.
The first bound of the proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18220–18225) IN THE
FORM `‖D_k(A_χ)⁻¹ K(t)‖_op ≤ 2 g_1 C_K' e_*^{3ε}` and `≤ 1/2`, `K(t) = D_k(t ĉ + A_χ) − D_k(A_χ)`,
on the printed disc `|t| < e_*^{3ε}/(√h C_β)` (l.17923), under the first clause of
eq:interacting-one-cell-conditions (l.18190), with `C_K' = 1328 𝒮²` (l.17678) and `g_1 = (1 − L⁻¹)⁻¹
+ 4/μ₋` (l.14724, l.17784). NOT the print's displayed inequality: the print writes `2 g_1 C_K
e_*^{2ε}` with `C_K = 226 𝒮²` (l.17442), the constant of eq:interacting-coarse-first on `𝒲`
(l.17468–17479); here the probe is the enlargement of the real base and the constant is that of the
enlarged set (l.17675–17725); the two bounds are not comparable. The operator norm only: the
trace-norm bound of l.18226–18227, which the bound `|g_D^0| ≤ B_1` uses (l.18229–18231, l.18340), is
not in this statement. BINDER ORDER: `𝒮 ≥ 1` and `M₀` after `(ρ, L)` only, before the level `k ≥ 1`,
the cube side `M ≥ M₀`, `K' ≥ 2`, the masses `0 < μ₋ ≤ μ ≤ 1`, the charge, the character, the probe,
`e`, `e_*`, `h`, `C_β`, `ε` and `t`. WEAKER than the print: the base is the seam (`θ = 0`); `𝒮` is
this library's constant, not the calibrated `𝒮 = C^F (24/γ^F)³` (l.17440), and the clause of l.18190
is asked at this constant; `|q| ≤ e_*` (l.17351) and the probe bound `L^k |ĉ| ≤ C_β/e`
(l.17253–17254) are hypotheses, `ĉ` any real link field with that bound; `L ∣ M`, `M/L` odd, `4L <
M`. At `ε = 0` the condition cannot hold. **The insertion bound of the one-cell coarse logarithm on
the printed disc, the terminal input discharged** (QED3.tex 31a47c5 prop:interacting-one-cell, proof
l.18220–18225, at `θ = 0`, on `|t| < t_x^+`, l.17923, under l.18190). WEAKER than the print, said
first: `𝒮` and `M₀` are the existential constants of
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le` (chosen before the level, the
cube side `M ≥ M₀`, the coarse side `K' ≥ 2`, the mass in `(0, 1]`, the charge, the character and
the probe; the print calibrates `𝒮 = C^F (24/γ^F)³`, l.17440); the base is the seam; `|q| ≤ e_*` and
the probe bound `L^k |ĉ| ≤ C_β / e` are hypotheses; `k ≥ 1`, `0 < ρ ≤ 1`. On the torus `(ℤ/(L^k L M
K'))³`: `‖X(t)‖ ≤ 2 g_1 C_K' e_*^{3ε}` and `‖X(t)‖ ≤ 1/2` as in
`norm_insertion_chamberProbe_le_of_mem_ball`. -/
theorem exists_norm_insertion_chamberProbe_le_of_mem_ball {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ k : ℕ, 1 ≤ k → ∀ (M K' : ℕ) [NeZero M] [NeZero K'],
      L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M → 2 ≤ K' →
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℝ) (e es h Cβ ε : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))⁻¹ *
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q
            ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * (L * (M * K'))) αχ))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))))‖ ≤
        2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (3 * ε) ∧
      ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))⁻¹ *
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q
            ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * (L * (M * K'))) αχ))) -
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))))‖ ≤ 1 / 2 := by
  obtain ⟨_ϑ, -, 𝒮, h𝒮, M₀, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hLo hL
  refine ⟨𝒮, h𝒮, M₀, fun k hk M K' _ _ hLM hodd h4 hM₀ hK' μ μm hμm0 hμm hμ1 q αχ ĉ e es h Cβ ε
    hes0 hes1 hh hCβ hesh hε hq hĉ hcond t ht ↦ ?_⟩
  exact norm_insertion_chamberProbe_le_of_mem_ball hρ.le hρ1 L hLo hL k hk (L * (M * K')) hμm0
    hμm q αχ ĉ hes0 hes1 hh hCβ hesh hε hq hĉ h𝒮
    (H k hk M K' hLM hodd h4 hM₀ hK' μ (hμm0.trans_le hμm) hμ1 q αχ).2.2 hcond ht

end AbelianGauge
