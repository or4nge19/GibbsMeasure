/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellErrorSeamTwist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistPrintRoute
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensityAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCurve
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseProbeInsertion
public import GibbsMeasure.Model.ChamberDirac.DeterminantExpansionGauge

/-!
# The analyticity and insertion premises of the one-cell error at the antiperiodic seam

QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18168–18172 with its proof l.18220–18229 ("the
series … converges, is analytic") at the probe `t ĉ_c` (l.17155–17158), and the insertion bounds
l.18220–18227. The logarithmic series of the insertion is holomorphic in the insertion parameter
at a fixed twist (the mechanism of `analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_curve`, in
`t` instead of `θ`); at the antiperiodic seam it is analytic on the disc through the pure-twist
form at `θ + π𝟙`, where the fine invertibility and the insertion bound below one hold at every
`t` (`isUnit_det_and_norm_twistCurveInsertion_le_of_strip`). The insertion data of `t ĉ` follow
from `|ĉ| ≤ M` and the support of `ĉ`. With these, the one-cell error at the seam is a reduction
on the unformed objects only (`G`, `f`, the identity `exp G = exp 𝔓 · f/f(0) · exp g_D^θ`).

* `AffineSignedPerm.nestedPhaseMap_mul_apply`: `τ_k(t A) = t τ_k(A)`.
* `AffineSignedPerm.analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_insertion`: holomorphy in
  the insertion parameter.
* `AbelianGauge.insertionData_chamberProbe_of_abs_le`: the insertion data from `|ĉ| ≤ M`.
* `AbelianGauge.analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_probe`,
  `AbelianGauge.analyticOnNhd_tsum_trace_log_seam_probe`: the chamber instances.
* `AbelianGauge.exists_oneCellError_analyticOnNhd_and_norm_le_of_seam_probe`: the reduction.

## References

* QED3.tex 31a47c5: l.948–949, l.6428–6431, l.17155–17158, l.17340–17342, l.18088–18091,
  l.18168–18172, l.18190–18193, l.18210–18216, l.18220–18229, l.18353–18408.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AffineSignedPerm

/-- **The nested phases are `ℂ`-linear**: `τ_k(t A) = t τ_k(A)` for a complex scalar `t`. -/
theorem nestedPhaseMap_mul_apply {n : ℕ} {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (L k : ℕ) (lift : X → (Fin (n + 1) → ℤ)) (t : ℂ)
    (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) (v : X × SignedPerm (Fin (n + 1))) :
    nestedPhaseMap p L k lift (fun z ↦ t * A z) v = t * nestedPhaseMap p L k lift A v := by
  rw [show (fun z ↦ t * A z) = t • A from rfl, map_smul, Pi.smul_apply, smul_eq_mul]

section Insertion

variable {n L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ η b μ : ℝ)

open scoped Matrix.Norms.L2Operator in
/-- **The logarithmic series of the insertion is holomorphic in the insertion parameter**
(QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18169–18172, proof l.18220–18229: "the series
… converges, is analytic", in `t` at a fixed twist). HOLOMORPHY ON AN OPEN SET UNDER TWO
HYPOTHESES, said first: `U` is any open set of a complex normed space on which the fine block
operator at the insertion point `(c_θ e^{c(x)}, ψ_θ V(x))` is invertible and
`‖D(c_θ)⁻¹ (D(c_θ e^{c(x)}, ψ_θ V(x)) - D(c_θ))‖ < 1` (`L²` operator norm); the link exponents
`c` and the block phases `V` are analytic on `U`; the twist `θ` is fixed (complex). The entries of
`D` at the insertion point are analytic on `U` (`analyticOnNhd_coarseOperatorC_apply`) and the
trace of the logarithmic series of an analytic family of norm below one is analytic
(`Matrix.analyticOnNhd_tsum_trace_log_comp`). The same series in the twist is
`analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_curve`. -/
theorem analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_insertion {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U) (θ : Fin (n + 1) → ℂ)
    (c : E → CubicalCell (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) 1 → ℂ)
    (V : E → (Fin (n + 1) → ZMod (L ^ k * J)) → ℂˣ)
    (hc : ∀ l, AnalyticOnNhd ℂ (fun x ↦ c x l) U)
    (hV : ∀ y, AnalyticOnNhd ℂ (fun x ↦ (V x y : ℂ)) U)
    (hF : ∀ x ∈ U, (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
      (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (c x l))
      (twistBlockPhase L k J θ * V x)).det ≠ 0)
    (hX : ∀ x ∈ U, ‖(twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ *
      (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
        (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (c x l))
        (twistBlockPhase L k J θ * V x) -
        twistCoarseOperatorC p γ w ρ η b μ θ)‖ < 1) :
    AnalyticOnNhd ℂ (fun x ↦ ∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (c x l))
          (twistBlockPhase L k J θ * V x) -
          twistCoarseOperatorC p γ w ρ η b μ θ)) ^ i).trace / i) U := by
  have hD1 : ∀ a a', AnalyticOnNhd ℂ (fun x ↦ coarseOperatorC p γ w ρ
      (torusBlockIndex (L ^ k) J) η b μ
      (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (c x l))
      (twistBlockPhase L k J θ * V x) a a') U := fun a a' ↦
    analyticOnNhd_coarseOperatorC_apply p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
      (fun l ↦ analyticOnNhd_const.mul (hc l).cexp)
      (fun _ _ l ↦ mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (fun v ↦ by
        simp only [Pi.mul_apply, Units.val_mul]
        exact analyticOnNhd_const.mul (hV v)) hF a a'
  have hDi : ∀ a a', AnalyticOnNhd ℂ
      (fun _ : E ↦ (twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ a a') U :=
    fun _ _ ↦ analyticOnNhd_const
  have hXe : ∀ a a', AnalyticOnNhd ℂ (fun x ↦ ((twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ *
      (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
        (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (c x l))
        (twistBlockPhase L k J θ * V x) -
        twistCoarseOperatorC p γ w ρ η b μ θ)) a a') U := fun a a' ↦
    Matrix.analyticOnNhd_mul_apply hDi (fun i j ↦ by
      simp only [Matrix.sub_apply]
      exact (hD1 i j).sub analyticOnNhd_const) a a'
  exact Matrix.analyticOnNhd_tsum_trace_log_comp hU hXe hX

end Insertion

end AffineSignedPerm

namespace AbelianGauge

/-- **The insertion data of the probe from its sup bound** (QED3.tex 31a47c5 l.18220–18227 at
`𝒞(t) = t ĉ` of l.17155–17158; the phase direction l.17340–17342). On `(ℤ/L^k (L N))³` with the
blocks of side `L^k`, odd `L`: for a REAL bond field `ĉ` with `|ĉ| ≤ M` whose supporting bonds
have both endpoint blocks in `P`, a charge `q` and `t` with `L^k |q| ‖t‖ M ≤ ε`, the bond charges
of `i q t ĉ` sit on bonds with both endpoint blocks in `P` and are at most `L^{-k} ε`, and the
block phase direction `i q τ_k(t ĉ)` is at most `(3/2) ε` on the blocks of `P` and vanishes off
them: the three insertion hypotheses of `isUnit_det_and_norm_twistCurveInsertion_le_of_strip` on
the probe curve. The charges as in the proof of `insertionBounds_chamberProbe_of_terminalInput`;
the phase by `τ_k(t ĉ) = t τ_k(ĉ)` and `norm_I_mul_nestedPhaseMap_ofReal_le`, and off `P` by
`AffineSignedPerm.norm_nestedPhaseMap_le_of_block` at zero. -/
theorem insertionData_chamberProbe_of_abs_le (L : ℕ) [NeZero L] (hL : Odd L) (k N : ℕ)
    [NeZero N] (q : ℝ) (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ)
    {P : Finset (Fin 3 → ZMod (L * N))}
    (hĉP : ∀ (y : Fin 3 → ZMod (L ^ k * (L * N))) (ν : Fin 3), ĉ ⟨y, ν⟩ ≠ 0 →
      torusBlockIndex (L ^ k) (L * N) y ∈ P ∧
        torusBlockIndex (L ^ k) (L * N) (y + Pi.single ν 1) ∈ P)
    {M : ℝ} (hM : ∀ l, |ĉ l| ≤ M) {ε : ℝ} (t : ℂ) (hε : (L : ℝ) ^ k * |q| * ‖t‖ * M ≤ ε) :
      (∀ y, bondChargeC (ZMod.torusCast (L ^ k * (L * N)))
          (fun l ↦ Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) y
          (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) (L * N) y.1 ∈ P ∧
          torusBlockIndex (L ^ k) (L * N)
            (chamberNeighbor (ZMod.torusCast (L ^ k * (L * N))) y (Fin.last 3)).1 ∈ P) ∧
      (∀ y, ‖bondChargeC (ZMod.torusCast (L ^ k * (L * N)))
          (fun l ↦ Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) y
          (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε) ∧
      ∀ y, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
          (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1)‖ ≤
        3 / 2 * ε * (if torusBlockIndex (L ^ k) (L * N) y ∈ P then 1 else 0) := by
  have hLk : (L : ℝ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, 0⟩)
  have hcb : ∀ b, ‖Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm b) : ℂ))‖ ≤
      |q| * ‖t‖ * M := fun b ↦ by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc |q| * (‖t‖ * |ĉ (LatticeLink.equivCubicalCell.symm b)|) ≤ |q| * (‖t‖ * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
            (abs_nonneg _)
      _ = |q| * ‖t‖ * M := by ring
  refine ⟨fun x hx ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [chamberNeighbor_last_fst, ZMod.torusCast_single]
    unfold bondChargeC at hx
    split_ifs at hx with h1 h2
    · simp only [LatticeLink.equivCubicalCell_symm_linkEquiv] at hx
      have hc : ĉ ⟨x.1, x.2.right 0⟩ ≠ 0 := fun h0 ↦ hx (by rw [h0]; simp)
      obtain ⟨h3, h4⟩ := hĉP _ _ hc
      rw [h2]
      simpa using And.intro h3 h4
    · simp only [LatticeLink.equivCubicalCell_symm_linkEquiv, ZMod.torusCast_single,
        neg_ne_zero] at hx
      have hc : ĉ ⟨x.1 - Pi.single (x.2.right 0) 1, x.2.right 0⟩ ≠ 0 :=
        fun h0 ↦ hx (by rw [h0]; simp)
      obtain ⟨h3, h4⟩ := hĉP _ _ hc
      have h2' : x.2.left (x.2.right 0) = -1 := (Int.units_eq_one_or _).resolve_left h2
      rw [h2']
      rw [sub_add_cancel] at h4
      simpa [sub_eq_add_neg] using And.intro h4 h3
    · exact absurd rfl h1
  · have e : ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * ‖t‖ * M) = |q| * ‖t‖ * M := by
      rw [Nat.cast_pow,
        show (L : ℝ) ^ k * |q| * ‖t‖ * M = (L : ℝ) ^ k * (|q| * ‖t‖ * M) by ring,
        inv_mul_cancel_left₀ hLk]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hε (inv_nonneg.2 (Nat.cast_nonneg _)))
    rw [e]
    unfold bondChargeC
    split_ifs with h1 h2
    · exact hcb _
    · rw [norm_neg]
      exact hcb _
    · exact absurd rfl h1
  · rw [nestedPhaseMap_mul_apply]
    by_cases hy : torusBlockIndex (L ^ k) (L * N) y ∈ P
    · simp only [hy, ↓reduceIte, mul_one]
      have hA0 : ∀ l, |q * ĉ l| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M) := fun l ↦ by
        rw [Nat.cast_pow, mul_assoc ((L : ℝ) ^ k), inv_mul_cancel_left₀ hLk, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM l) (abs_nonneg q)
      have hb := norm_I_mul_nestedPhaseMap_ofReal_le hL k q ĉ
        (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) k) (abs_nonneg q)) hM0) hA0 y
      generalize nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
        (fun z ↦ (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1) = τ at hb ⊢
      rw [show Complex.I * q * (t * τ) = t * (Complex.I * q * τ) by ring, norm_mul]
      calc ‖t‖ * ‖Complex.I * q * τ‖ ≤ ‖t‖ * (3 / 2 * ((L : ℝ) ^ k * |q| * M)) :=
            mul_le_mul_of_nonneg_left hb (norm_nonneg t)
        _ = 3 / 2 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) := by ring
        _ ≤ 3 / 2 * ε := by linarith
    · simp only [hy, ↓reduceIte, mul_zero]
      have hτ := AffineSignedPerm.norm_nestedPhaseMap_le_of_block hL
        (fun z ↦ (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1) 0 fun y' μ hy' ↦ by
          have h0 : ĉ ⟨y', μ⟩ = 0 := by
            by_contra hne
            have h1 : torusBlockIndex (L ^ k) (L * N) y' = torusBlockIndex (L ^ k) (L * N) y :=
              hy'
            exact hy (h1 ▸ (hĉP y' μ hne).1)
          have h0' : ĉ (LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (y', μ))) = 0 := by
            rw [LatticeLink.equivCubicalCell_symm_linkEquiv]
            exact h0
          change ‖((ĉ (LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (y', μ))) : ℝ) :
            ℂ)‖ ≤ 0
          simp only [h0', Complex.ofReal_zero, norm_zero, le_refl]
      rw [mul_zero, norm_le_zero_iff] at hτ
      simp [hτ]

open scoped Matrix.Norms.L2Operator in
/-- **The shifted pure-twist family is holomorphic in the insertion parameter at a real twist**
(QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18169–18172, proof l.18220–18229, at the twist
`θ + π𝟙` of the antiperiodic seam). NARROWER THAN THE PRINT, said first: the insertion data of
`t ĉ` are hypotheses at every `t` of the disc (`insertionData_chamberProbe_of_abs_le` gives them
from `|ĉ| ≤ M`); the smallness `146 (c + ε) 𝒮 ≤ 1/2` and `2 g_1 C_K' x ≤ 1/2` of the carrier
strip; the terminal input at the real twists is a HYPOTHESIS. At the data of
`differentiableOn_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi` and a REAL twist `θ`:
`t ↦ ∑_i (-1)^{i+1} tr(X(t)^i)/i`,
`X(t) = D^tw(θ + π𝟙)⁻¹ (D(c_{θ+π} e^{i q t ĉ}, ψ_{θ+π} e^{i q τ_k(t ĉ)}) - D^tw(θ + π𝟙))`, is
analytic on the disc `|t| < r`: `analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_insertion`
with the fine invertibility and `‖X(t)‖ ≤ 2 g_1 C_K' ε ≤ 1/2` of
`isUnit_det_and_norm_twistCurveInsertion_le_of_strip` at `T = 1`. -/
theorem analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_probe {ρ : ℝ} (hρ : 0 < ρ)
    {L k N : ℕ} [NeZero L] [NeZero N] (hL : Odd L)
    {bl b μ h h' cs ε CF γF g₁ x q : ℝ} {P : Finset (Fin 3 → ZMod (L * N))}
    (hbl : 0 < bl) (hb : bl ≤ b) (hb1 : b ≤ 1) (hμ : 0 < μ) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
      ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ h)
    (hhop' : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
      ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
        (Fin.last 3) α α'‖ ≤ h')
    (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) (hcsμ : cs * (2 * √(h * h') + 6) ≤ μ / 2) (hε : 0 ≤ ε)
    (h4 : cs + ε ≤ 1 / 4) (hθh : Real.exp (cs + ε) * h ≤ 8) (hγF : 0 < γF) (hγF1 : γF ≤ 1)
    (h𝒮 : 1 ≤ responseScaleConst CF γF) (hsmall : 146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2)
    (hF₀ : ∀ θ : Fin 3 → ℝ, IsUnit (blockedOperatorC (ZMod.torusCast (L ^ k * (L * N)))
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N))
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * (L * N) : ℕ) : ℂ))
      (twistBlockPhase L k (L * N) fun ν ↦ (θ ν : ℂ))).det)
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm
      (expWeight (γF / 2) fun y y' : Fin 3 → ZMod (L * N) ↦ (ZMod.torusSupDist y y' : ℝ))
      (fun a : ((Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) (L * N) a.1.1) (fun a ↦ torusBlockIndex (L ^ k) (L * N) a.1.1)
      (blockedOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6]
        ρ (torusBlockIndex (L ^ k) (L * N)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * (L * N) : ℕ) : ℂ))
        (twistBlockPhase L k (L * N) fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ responseScaleConst CF γF)
    (hg₁ : b⁻¹ + 4 / μ ≤ g₁) (hεx : ε ≤ x)
    (hcond : 2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ) (θ : Fin 3 → ℝ) {r : ℝ}
    (hins : ∀ t ∈ Metric.ball (0 : ℂ) r,
      (∀ y, bondChargeC (ZMod.torusCast (L ^ k * (L * N)))
          (fun l ↦ Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) y
          (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) (L * N) y.1 ∈ P ∧
          torusBlockIndex (L ^ k) (L * N)
            (chamberNeighbor (ZMod.torusCast (L ^ k * (L * N))) y (Fin.last 3)).1 ∈ P) ∧
      (∀ y, ‖bondChargeC (ZMod.torusCast (L ^ k * (L * N)))
          (fun l ↦ Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) y
          (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε) ∧
      ∀ y, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
          (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1)‖ ≤
        3 / 2 * ε * (if torusBlockIndex (L ^ k) (L * N) y ∈ P then 1 else 0)) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)))⁻¹ *
          (coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (torusBlockIndex (L ^ k) (L * N)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦
                ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ) : Fin 3 → ℂ) ν /
                  ((L ^ k * (L * N) : ℕ) : ℂ)) l *
                Complex.exp (((1 : ℝ) : ℂ) *
                  (Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ)))))
              (twistBlockPhase L k (L * N)
                ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)) * fun y ↦
                Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * q *
                  nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
                    (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
                  (Complex.exp_ne_zero _)) -
            twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)))) ^ i).trace / i)
      (Metric.ball (0 : ℂ) r) := by
  obtain ⟨hw1, hwd, hwm, hwn⟩ := expWeight_torusSupDist_frame (J := L * N) hγF hγF1
  have hp : ∀ ν : Fin 3, ZMod.torusCast (L ^ k * (L * N)) (Pi.single ν 1) = Pi.single ν 1 :=
    fun ν ↦ ZMod.torusCast_single _ ν
  have hΓh : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hs : Fintype.card (Fin 2 ⊕ Fin 2) ≤ 4 := by simp
  have hg0 : 0 ≤ g₁ :=
    (add_pos (inv_pos.2 (hbl.trans_le hb)) (div_pos four_pos hμ)).le.trans hg₁
  have hC : 0 ≤ 2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) :=
    mul_nonneg (mul_nonneg zero_le_two hg0) (by positivity)
  have hθs : ∀ ν,
      |(((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ) : Fin 3 → ℂ) ν).im| ≤
      cs * ((L * N : ℕ) : ℝ) := fun ν ↦ by
    simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, add_zero, abs_zero]
    exact mul_nonneg hcs.le (Nat.cast_nonneg _)
  have key := fun (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) r) ↦
    isUnit_det_and_norm_twistCurveInsertion_le_of_strip
      (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b μ hΓh hρ.le
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard (hbl.trans_le hb) hb1
      hμ hL (nbr := fun z z' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
      (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
      card_filter_faceNeighbour_le' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
      h𝒮 hsmall hF₀ hS₀ ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)) hθs hg₁
      (hins t ht).1 (hins t ht).2.1
      (U := fun s y ↦ Units.mk0 (Complex.exp (s * (Complex.I * q *
        nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
          (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
        (Complex.exp_ne_zero _))
      (fun y ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k
        ZMod.torusLift (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))
      (fun _ _ ↦ rfl) (hins t ht).2.2 (T := 1) ⟨zero_le_one, le_rfl⟩
  have hV : ∀ y, AnalyticOnNhd ℂ (fun t : ℂ ↦ ((Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
        (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
      (Complex.exp_ne_zero _) : ℂˣ) : ℂ)) (Metric.ball (0 : ℂ) r) := fun y t _ ↦ by
    simp only [Units.val_mk0, nestedPhaseMap_mul_apply]
    have hd : Differentiable ℂ fun t : ℂ ↦ Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * q *
        (t * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
          (fun z ↦ (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1)))) := by
      fun_prop
    exact hd.analyticAt t
  exact analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_insertion
    (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    ((L ^ k : ℕ) : ℝ)⁻¹ b μ Metric.isOpen_ball
    ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ))
    (fun t l ↦ ((1 : ℝ) : ℂ) *
      (Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))))
    (fun t y ↦ Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
        (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
      (Complex.exp_ne_zero _))
    (fun l t _ ↦ by
      have hd : Differentiable ℂ fun t : ℂ ↦ ((1 : ℝ) : ℂ) *
          (Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) := by
        fun_prop
      exact hd.analyticAt t)
    hV (fun t ht ↦ (key t ht).2.1)
    (fun t ht ↦ ((key t ht).2.2.2.trans (mul_le_mul_of_nonneg_left hεx hC)).trans_lt
      (hcond.trans_lt (by norm_num)))

/-- **`g_D^θ` at the antiperiodic seam is analytic on the disc** (QED3.tex 31a47c5
eq:interacting-free-coarse-log l.18169–18172, proof l.18220–18229: "the series … converges, is
analytic"; `g_D^0` at `θ = 0`). NARROWER THAN THE PRINT, said first: as
`analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_probe` (the insertion data of
`t ĉ` hypotheses on the disc, the carrier strip's smallness, the terminal input at the real twists
a HYPOTHESIS); the twist `θ` is real. The base is `R = θ/(q T) + A_χ` with `α_χ = π/q` in every
direction (l.948–949, l.6428–6431), `T = L^k (L N)`, at every penalty `b` in `[b₋, 1]`. The series
at the seam equals the shifted pure-twist family at every `t`
(`tsum_trace_log_seam_probe_eq_twist_curve`), which is analytic on the disc. -/
theorem analyticOnNhd_tsum_trace_log_seam_probe {ρ : ℝ} (hρ : 0 < ρ)
    {L k N : ℕ} [NeZero L] [NeZero N] (hL : Odd L)
    {bl b μ h h' cs ε CF γF g₁ x q : ℝ} {P : Finset (Fin 3 → ZMod (L * N))}
    (hbl : 0 < bl) (hb : bl ≤ b) (hb1 : b ≤ 1) (hμ : 0 < μ) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
      ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ h)
    (hhop' : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
      ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
        (Fin.last 3) α α'‖ ≤ h')
    (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) (hcsμ : cs * (2 * √(h * h') + 6) ≤ μ / 2) (hε : 0 ≤ ε)
    (h4 : cs + ε ≤ 1 / 4) (hθh : Real.exp (cs + ε) * h ≤ 8) (hγF : 0 < γF) (hγF1 : γF ≤ 1)
    (h𝒮 : 1 ≤ responseScaleConst CF γF) (hsmall : 146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2)
    (hF₀ : ∀ θ : Fin 3 → ℝ, IsUnit (blockedOperatorC (ZMod.torusCast (L ^ k * (L * N)))
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N))
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * (L * N) : ℕ) : ℂ))
      (twistBlockPhase L k (L * N) fun ν ↦ (θ ν : ℂ))).det)
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm
      (expWeight (γF / 2) fun y y' : Fin 3 → ZMod (L * N) ↦ (ZMod.torusSupDist y y' : ℝ))
      (fun a : ((Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) (L * N) a.1.1) (fun a ↦ torusBlockIndex (L ^ k) (L * N) a.1.1)
      (blockedOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6]
        ρ (torusBlockIndex (L ^ k) (L * N)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * (L * N) : ℕ) : ℂ))
        (twistBlockPhase L k (L * N) fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ responseScaleConst CF γF)
    (hg₁ : b⁻¹ + 4 / μ ≤ g₁) (hεx : ε ≤ x)
    (hcond : 2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2)
    (hq : q ≠ 0) (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ)
    (θ : Fin 3 → ℝ) (R : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (hR : R = (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
        ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * (L * N)) (fun _ ↦ Real.pi / q)) {r : ℝ}
    (hins : ∀ t ∈ Metric.ball (0 : ℂ) r,
      (∀ y, bondChargeC (ZMod.torusCast (L ^ k * (L * N)))
          (fun l ↦ Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) y
          (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) (L * N) y.1 ∈ P ∧
          torusBlockIndex (L ^ k) (L * N)
            (chamberNeighbor (ZMod.torusCast (L ^ k * (L * N))) y (Fin.last 3)).1 ∈ P) ∧
      (∀ y, ‖bondChargeC (ZMod.torusCast (L ^ k * (L * N)))
          (fun l ↦ Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) y
          (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε) ∧
      ∀ y, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
          (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1)‖ ≤
        3 / 2 * ε * (if torusBlockIndex (L ^ k) (L * N) y ∈ P then 1 else 0)) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q R) (chamberSitePhase L k q R))⁻¹ *
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + R))
            (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + R)) -
          coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q R) (chamberSitePhase L k q R))) ^ i).trace / i)
      (Metric.ball (0 : ℂ) r) := by
  refine (analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_probe hρ hL hbl hb hb1
    hμ hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh hγF hγF1 h𝒮 hsmall hF₀ hS₀ hg₁ hεx hcond ĉ θ
    hins).congr Metric.isOpen_ball fun t _ ↦ ?_
  exact (tsum_trace_log_seam_probe_eq_twist_curve ρ L k N b μ hq ĉ θ R hR t).symm

/-- **eq:interacting-one-cell-error at the antiperiodic seam with the analyticity and the
insertion data discharged: a REDUCTION** (QED3.tex 31a47c5 prop:interacting-one-cell
l.18210–18216, proof l.18353–18408). PREMISES, named first: the normalized logarithm identity
`exp G = exp 𝔓 · f/f(0) · exp g_D^θ` on the disc (l.18396–18401), with `G`, `𝔓` analytic and `f`
continuous there and `G(0) = 𝔓(0) = 0`; the factor bound `|f - 1| ≤ δ/2`
(prop:interacting-factor l.18088–18091). The analyticity of `g_D^0` and the continuity of `g_D^θ`
on the disc (`analyticOnNhd_tsum_trace_log_seam_probe`) and the insertion data of `t ĉ` at every
`t` of the disc (`insertionData_chamberProbe_of_abs_le`) are DISCHARGED from `|ĉ| ≤ M`, the
support of `ĉ` in the blocks of `P` and `L^k |q| r M ≤ ε`, beside the smallness conditions of
`exists_oneCellError_analyticOnNhd_and_norm_le_of_seam`. WEAKER than the print, said first: a
reduction (the carrier's `𝒢` and `f_int` at `θ ≠ 0` are not formed); the strip is the open
carrier strip `|Im θ_μ| < c ℓ_*`, `ℓ_* = L N`, with `146 (c + ε) 𝒮 ≤ 1/2`, narrower than the
print's `τ_s = c_τ ℓ_*` (l.17676, l.18192); `𝒮 = C^F (24/γ^F)³` is the print's formula (l.17440)
at EXISTENTIAL `C^F ≥ 1`, `0 < γ^F ≤ 1`, chosen after `ρ` and `b₋` only, not the calibrated `C^F`
of l.17382–17384; `B_1 = 16 g_1 C_K' p x`, `C_K' = 1328 𝒮²`; one real twist `θ` against the zero
twist; the penalty is in `[b₋, 1]`, the mass in `(0, 1]`; the character is the antiperiodic one,
`α_χ = π/q` in every direction (l.948–949, l.6428–6431); `𝔓` is any analytic function vanishing
at zero (the print's `∑_X 𝔓_*(X, t ĉ_c)`, l.18197). The condition `52 B_1 e^{-c ℓ_*} ≤ δ` is the
print's fourth one-cell condition (l.18190) at the carrier's width. On `(ℤ/L^k (L N))³` with the
blocks of side `L^k`, mesh `L^{-k}`, at the chamber data: `G - (𝔓 + g_D^0)` is analytic on the
disc, vanishes at `0`, and has modulus at most `3 δ` there. -/
theorem exists_oneCellError_analyticOnNhd_and_norm_le_of_seam_probe {ρ : ℝ} (hρ : 0 < ρ) {bl : ℝ}
    (hbl : 0 < bl) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ {L k N : ℕ} [NeZero L] [NeZero N], Odd L →
      ∀ {b μ h h' cs ε : ℝ}, bl ≤ b → b ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ h → 0 ≤ h' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ h) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ h') →
      0 < cs → cs ≤ 1 / 8 → cs * (2 * √(h * h') + 6) ≤ μ / 2 → 0 ≤ ε → cs + ε ≤ 1 / 4 →
      Real.exp (cs + ε) * h ≤ 8 → 146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2 →
      ∀ {g₁ : ℝ}, b⁻¹ + 4 / μ ≤ g₁ →
      ∀ {P : Finset (Fin 3 → ZMod (L * N))} {p₀ x : ℝ}, (#P : ℝ) ≤ p₀ → ε ≤ x →
      2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 →
      1 ≤ cs * ((L * N : ℕ) : ℝ) →
      ∀ {q : ℝ}, q ≠ 0 →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ) {r : ℝ}, 0 < r →
      ∀ {M : ℝ}, (∀ l, |ĉ l| ≤ M) →
      (∀ (y : Fin 3 → ZMod (L ^ k * (L * N))) (ν : Fin 3), ĉ ⟨y, ν⟩ ≠ 0 →
        torusBlockIndex (L ^ k) (L * N) y ∈ P ∧
          torusBlockIndex (L ^ k) (L * N) (y + Pi.single ν 1) ∈ P) →
      (L : ℝ) ^ k * |q| * r * M ≤ ε →
      let gD : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) → ℂ → ℂ :=
        fun C₀ t ↦
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q C₀) (chamberSitePhase L k q C₀))⁻¹ *
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
              (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀)) -
            coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q C₀) (chamberSitePhase L k q C₀))) ^ i).trace / i
      ∀ (θ : Fin 3 → ℝ) {G 𝔓 f : ℂ → ℂ} {δ : ℝ}, δ ≤ 1 →
      52 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
          Real.exp (-(cs * ((L * N : ℕ) : ℝ))) ≤ δ →
      AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r) → AnalyticOnNhd ℂ 𝔓 (Metric.ball (0 : ℂ) r) →
      ContinuousOn f (Metric.ball (0 : ℂ) r) →
      (∀ t ∈ Metric.ball (0 : ℂ) r, ‖f t - 1‖ ≤ δ / 2) → G 0 = 0 → 𝔓 0 = 0 →
      (∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (G t) = Complex.exp (𝔓 t) * (f t / f 0) *
        Complex.exp (gD ((fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
          ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
          chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q) t)) →
      AnalyticOnNhd ℂ (fun t ↦ G t - (𝔓 t + gD (chamberSeamField (L ^ k * (L * N))
          fun _ ↦ Real.pi / q) t)) (Metric.ball (0 : ℂ) r) ∧
        G 0 - (𝔓 0 + gD (chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q) 0) = 0 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) r,
          ‖G t - (𝔓 t + gD (chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q) t)‖ ≤
            3 * δ := by
  have hΓh : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hΓγ : ∀ ν ξ, chamberGamma ν * chamberGamma ξ + chamberGamma ξ * chamberGamma ν =
      if ν = ξ then 2 else 0 :=
    Matrix.fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le hΓh hΓγ
      sum_smul_bondDirection_standard hρ standardWeights_pos (bl := bl) (bu := 1) hbl
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L k N _ _ hL b μ h h' cs ε hb hb1 hμ hμ1 hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
    hsmall g₁ hg₁ P p₀ x hP hεx hcond hτ q hq ĉ r hr M hM hĉP hrM gD θ G 𝔓 f δ hδ1 hcδ hGa h𝔓a
    hfc hf hG0 h𝔓0 hexp
  have hp : ∀ ν : Fin 3, ZMod.torusCast (L ^ k * (L * N)) (Pi.single ν 1) = Pi.single ν 1 :=
    fun ν ↦ ZMod.torusCast_single _ ν
  have hF₀ := fun θ' ↦
    (hT L k (L * N) (ZMod.torusCast (L ^ k * (L * N))) hp μ b hμ.le hμ1 hb hb1 θ').1
  have hS₀ := fun θ' ↦
    (hT L k (L * N) (ZMod.torusCast (L ^ k * (L * N))) hp μ b hμ.le hμ1 hb hb1 θ').2
  have hz : ∀ C₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ, gD C₀ 0 = 0 := by
    intro C₀
    have h0 : (fun l ↦ (0 : ℂ) * (ĉ l : ℂ)) + C₀ = C₀ := by
      funext l
      simp
    simp only [gD]
    rw [h0, sub_self, mul_zero]
    exact tsum_trace_log_zero
  have hR0 : chamberSeamField (L ^ k * (L * N)) (fun _ ↦ Real.pi / q) =
      (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
        (((0 : Fin 3 → ℝ) l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * (L * N)) (fun _ ↦ Real.pi / q) := by
    funext l
    simp
  have h00 : (fun i ↦ ((0 : Fin 3 → ℝ) i : ℂ)) = 0 := by
    funext i
    simp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, 0⟩)
  have hins := fun (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) r) ↦
    insertionData_chamberProbe_of_abs_le L hL k N q ĉ hĉP hM t
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 ht).le
        (by positivity)) hM0).trans hrM)
  have hg₀a : AnalyticOnNhd ℂ (gD (chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q))
      (Metric.ball (0 : ℂ) r) :=
    analyticOnNhd_tsum_trace_log_seam_probe hρ hL hbl hb hb1 hμ hh hh' hhop hhop' hcs hcs8 hcsμ
      hε h4 hθh hγF hγF1 h𝒮 hsmall hF₀ hS₀ hg₁ hεx hcond hq ĉ 0 _ hR0 hins
  have hgθ : ContinuousOn (gD ((fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
      ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q)) (Metric.ball (0 : ℂ) r) :=
    (analyticOnNhd_tsum_trace_log_seam_probe hρ hL hbl hb hb1 hμ hh hh' hhop hhop' hcs hcs8 hcsμ
      hε h4 hθh hγF hγF1 h𝒮 hsmall hF₀ hS₀ hg₁ hεx hcond hq ĉ θ _ rfl hins).continuousOn
  exact TerminalLog.analyticOnNhd_sub_and_norm_sub_le_of_polystrip (x₀ := (0 : ℂ)) (r := r)
    (G := G) (𝔓 := 𝔓) (f := f) (g₀ := gD (chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q))
    (g := fun w t ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (w + fun _ ↦ ((Real.pi : ℝ) : ℂ)))⁻¹ *
          (coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (torusBlockIndex (L ^ k) (L * N)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦
                (w + fun _ ↦ ((Real.pi : ℝ) : ℂ) : Fin 3 → ℂ) ν /
                  ((L ^ k * (L * N) : ℕ) : ℂ)) l *
                Complex.exp (((1 : ℝ) : ℂ) *
                  (Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ)))))
              (twistBlockPhase L k (L * N)
                (w + fun _ ↦ ((Real.pi : ℝ) : ℂ)) * fun y ↦
                Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * q *
                  nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
                    (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
                  (Complex.exp_ne_zero _)) -
            twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (w + fun _ ↦ ((Real.pi : ℝ) : ℂ)))) ^ i).trace / i)
    θ (τ := cs * ((L * N : ℕ) : ℝ))
    (B := 16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) (δ := δ) hr hτ hδ1 hGa h𝔓a
    hg₀a (hgθ.congr fun t _ ↦ (tsum_trace_log_seam_probe_eq_twist_curve ρ L k N b μ hq ĉ θ _ rfl
      t).symm) hfc hf hG0 h𝔓0
    (by
      rw [← tsum_trace_log_seam_probe_eq_twist_curve ρ L k N b μ hq ĉ θ _ rfl 0]
      exact hz _)
    (hz _)
    (fun t ht ↦ by
      rw [← tsum_trace_log_seam_probe_eq_twist_curve ρ L k N b μ hq ĉ θ _ rfl t]
      exact hexp t ht)
    (fun t _ ↦ (tsum_trace_log_seam_probe_eq_twist_curve ρ L k N b μ hq ĉ 0 _ hR0 t).trans
      (by rw [h00]))
    (fun t _ ν₀ w ↦ tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_add_two_pi ρ L k N b μ q ĉ
      t ν₀ w)
    (fun t ht ↦ differentiableOn_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi hρ hL hbl hb
      hb1 hμ hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh hγF hγF1 h𝒮 hsmall hF₀ hS₀ hg₁ hεx hcond ĉ
      t (hins t ht).1 (hins t ht).2.1 (hins t ht).2.2)
    (fun t ht w hw ↦ norm_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_le hρ hL hbl hb hb1
      hμ hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh hγF hγF1 h𝒮 hsmall hF₀ hS₀ hg₁ hεx hcond ĉ
      t (hins t ht).1 (hins t ht).2.1 (hins t ht).2.2 hP w hw)
    hcδ

end AbelianGauge
