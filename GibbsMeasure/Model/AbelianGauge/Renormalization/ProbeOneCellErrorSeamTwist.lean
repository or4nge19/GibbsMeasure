/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamTwistSeries
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistSuppression
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistSupply
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistPeriodic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTraceLog
public import GibbsMeasure.Model.AbelianGauge.TerminalLogarithmTwist

/-!
# The one-cell interacting error at the antiperiodic seam from the twist suppression

QED3.tex 31a47c5 prop:interacting-one-cell l.18210–18216: "`w_c(t) = 𝒢(t e_c; θ, A) - ℓ₀(t)` is
analytic, vanishes at zero, and obeys `|w_c(t)| ≤ 3 e_*^{1/4-9ε}`", proof l.18353–18408. Here the
reduction `AbelianGauge.TerminalLog.analyticOnNhd_sub_and_norm_sub_le_of_polystrip` is instantiated
at the carrier's objects: the zero-twist value is the coarse logarithm `g_D^0` of `ℓ₀` at the
antiperiodic seam (`α_χ = π/q` in every direction), the twisted value is the coarse logarithm
`g_D^θ` at the seam plus the real twist `θ/(q T)`, and the twist family is the pure-twist curve
series at `w + π𝟙` (`tsum_trace_log_coarseOperatorC_twist_add_seam_eq_curve`), holomorphic on the
carrier strip (`analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_of_strip`), bounded there
(`norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip`) and `2π`-periodic
(`tsum_trace_log_twistCoarseOperatorC_add_two_pi`), at the terminal input at the real twists of
`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`.

* `AbelianGauge.expWeight_torusSupDist_frame`: the weight `e^{(γ/2) d}` of the unit blocks.
* `AbelianGauge.tsum_trace_log_seam_probe_eq_twist_curve`: `g_D^θ` at the seam as the shifted
  pure-twist family at the probe `t ĉ`.
* `AbelianGauge.differentiableOn_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi`,
  `AbelianGauge.norm_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_le`,
  `AbelianGauge.tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_add_two_pi`: the shifted
  family on the carrier strip.
* `AbelianGauge.exists_oneCellError_analyticOnNhd_and_norm_le_of_seam`: the reduction.

## References

* QED3.tex 31a47c5: l.948–949, l.6428–6431, l.14732–14734, l.17440, l.17676, l.18088–18091,
  l.18168–18172, l.18190–18193, l.18210–18216, l.18353–18408.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The weight `e^{(γ/2) d}` of the unit blocks** (the weight of the terminal input,
QED3.tex 31a47c5 l.17440–17447): on `(ℤ/J)³` with the periodic sup distance `d`, for
`0 < γ ≤ 1`, the weight is at least one, at most one on the diagonal, submultiplicative, and at
most `e` between face neighbours. -/
theorem expWeight_torusSupDist_frame {J : ℕ} [NeZero J] {γF : ℝ} (hγF : 0 < γF)
    (hγF1 : γF ≤ 1) :
    (∀ y y' : Fin 3 → ZMod J,
      1 ≤ expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y') ∧
    (∀ y : Fin 3 → ZMod J,
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y ≤ 1) ∧
    (∀ i j l : Fin 3 → ZMod J,
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) i l ≤
        expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) i j *
          expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) j l) ∧
    ∀ z z' : Fin 3 → ZMod J, (∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1) →
      (expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) z z' : ℝ) ≤ Real.exp 1 := by
  refine ⟨fun y y' ↦ one_le_expWeight (by positivity) (Nat.cast_nonneg _), fun y ↦ ?_,
    expWeight_le_mul (by positivity) fun a a' a'' ↦ ?_, fun z z' hz ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_expWeight, ZMod.torusSupDist_self]
    simp
  · exact_mod_cast ZMod.torusSupDist_triangle a a' a''
  · rw [coe_expWeight]
    refine Real.exp_le_exp.2 ?_
    have h1 : (ZMod.torusSupDist z z' : ℝ) ≤ 1 := by
      exact_mod_cast torusSupDist_le_one_of_faceNeighbour hz
    have h0 : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
    nlinarith

/-- **`g_D^θ` at the antiperiodic seam is the shifted pure-twist family at the probe**
(QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18168–18172 at the real twist of
l.14732–14734, the seam l.6428–6431): `tsum_trace_log_coarseOperatorC_twist_add_seam_eq_curve` at
the inserted field `t ĉ` (`u = 1`), mesh `L^{-k}`, with the twist written `θ + π𝟙` as the sum of the
complex twist `θ` and the constant `π`. A FORM of the printed series, said first, as there: the
print's antiperiodic `D_*(c_θ)` is the carrier's coarse operator at `θ/(q T) + A_χ`, `α_χ = π/q`;
`θ` is real. -/
theorem tsum_trace_log_seam_probe_eq_twist_curve (ρ : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    (b μ : ℝ) {q : ℝ} (hq : q ≠ 0) (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ)
    (θ : Fin 3 → ℝ) (R : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (hR : R = (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
        ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * (L * N)) (fun _ ↦ Real.pi / q)) (t : ℂ) :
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
          ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q R) (chamberSitePhase L k q R))) ^ i).trace / i =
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
            ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)))) ^ i).trace / i := by
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k)).ne'
  have h1 : ((1 : ℝ) : ℂ) • (fun l ↦ t * (ĉ l : ℂ)) = fun l ↦ t * (ĉ l : ℂ) := by
    rw [Complex.ofReal_one, one_smul]
  have h2 : (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ)) =
      (fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ) := by
    funext ν
    simp
  have h := tsum_trace_log_coarseOperatorC_twist_add_seam_eq_curve ρ L k N
    ((L ^ k : ℕ) : ℝ)⁻¹ b μ hη hq θ R (fun l ↦ t * (ĉ l : ℂ)) hR ((1 : ℝ) : ℂ)
  rw [h1] at h
  exact h.trans (congrArg (fun θc : Fin 3 → ℂ ↦
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (θc))⁻¹ *
        (coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (torusBlockIndex (L ^ k) (L * N)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦
              (θc : Fin 3 → ℂ) ν /
                ((L ^ k * (L * N) : ℕ) : ℂ)) l *
              Complex.exp (((1 : ℝ) : ℂ) *
                (Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ)))))
            (twistBlockPhase L k (L * N)
              (θc) * fun y ↦
              Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * q *
                nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
                  (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
                (Complex.exp_ne_zero _)) -
          twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (θc))) ^ i).trace / i) h2)

open scoped Matrix.Norms.L2Operator in
/-- **The shifted pure-twist family is holomorphic on the carrier strip at the chamber data**
(QED3.tex 31a47c5 l.18369: "The function is holomorphic there"):
`analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_of_strip` at the chamber data, the face
neighbours of the unit blocks, the weight `e^{(γ/2) d}` and the probe curve `T = 1`,
`c = i q t ĉ`, `d = i q τ_k (t ĉ)`, composed with the real shift `w ↦ w + π𝟙` (which keeps the
imaginary parts). NARROWER THAN THE PRINT, said first: the open strip `|Im w_μ| < c ℓ_*`,
`ℓ_* = L N`, with `146 (c + ε) 𝒮 ≤ 1/2`; the terminal input at the real twists (`hF₀`, `hS₀`) is
a HYPOTHESIS. -/
theorem differentiableOn_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi {ρ : ℝ} (hρ : 0 < ρ)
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
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ) (t : ℂ)
    (hcP : ∀ y, bondChargeC (ZMod.torusCast (L ^ k * (L * N)))
        (fun l ↦ Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) y
        (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) (L * N) y.1 ∈ P ∧
        torusBlockIndex (L ^ k) (L * N)
          (chamberNeighbor (ZMod.torusCast (L ^ k * (L * N))) y (Fin.last 3)).1 ∈ P)
    (hcε : ∀ y, ‖bondChargeC (ZMod.torusCast (L ^ k * (L * N)))
        (fun l ↦ Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) y
        (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    (hdd : ∀ y, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k
        ZMod.torusLift (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1)‖ ≤
      3 / 2 * ε * (if torusBlockIndex (L ^ k) (L * N) y ∈ P then 1 else 0)) :
    DifferentiableOn ℂ (fun w : Fin 3 → ℂ ↦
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
      {w | ∀ ν, |(w ν).im| < cs * ((L * N : ℕ) : ℝ)} := by
  obtain ⟨hw1, hwd, hwm, hwn⟩ := expWeight_torusSupDist_frame (J := L * N) hγF hγF1
  have hp : ∀ ν : Fin 3, ZMod.torusCast (L ^ k * (L * N)) (Pi.single ν 1) = Pi.single ν 1 :=
    fun ν ↦ ZMod.torusCast_single _ ν
  have hΓh : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hs : Fintype.card (Fin 2 ⊕ Fin 2) ≤ 4 := by simp
  have H := analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_of_strip
      (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b μ hΓh hρ.le
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard (hbl.trans_le hb) hb1
      hμ hL (nbr := fun z z' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
      (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
      card_filter_faceNeighbour_le' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
      h𝒮 hsmall hF₀ hS₀ hg₁ hcP hcε
      (U := fun s y ↦ Units.mk0 (Complex.exp (s * (Complex.I * q *
        nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
          (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
        (Complex.exp_ne_zero _))
      (fun y ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k
        ZMod.torusLift (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))
      (fun _ _ ↦ rfl) hdd (T := 1) ⟨zero_le_one, le_rfl⟩ hεx hcond
  have hstrip : Set.MapsTo (fun w : Fin 3 → ℂ ↦ w + fun _ ↦ ((Real.pi : ℝ) : ℂ))
      {w | ∀ ν, |(w ν).im| < cs * ((L * N : ℕ) : ℝ)}
      {θ | ∀ ν, |(θ ν).im| < cs * ((L * N : ℕ) : ℝ)} := fun w hw ↦ by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    intro ν
    simpa using hw ν
  have htr : AnalyticOnNhd ℂ (fun w : Fin 3 → ℂ ↦ w + fun _ ↦ ((Real.pi : ℝ) : ℂ))
      {w | ∀ ν, |(w ν).im| < cs * ((L * N : ℕ) : ℝ)} :=
    fun _ _ ↦ analyticAt_id.add analyticAt_const
  exact (H.comp htr hstrip).differentiableOn

open scoped Matrix.Norms.L2Operator in
/-- **The shifted pure-twist family is bounded on the carrier strip at the chamber data**
(QED3.tex 31a47c5 l.18366–18368, `|g_D^θ| ≤ B_1`):
`norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip` at the data of
`differentiableOn_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi`, at the twist
`w + π𝟙`. NARROWER THAN THE PRINT, said first: the open strip `|Im w_μ| < c ℓ_*` (inside the closed
carrier strip of that statement), `B_1 = 16 g_1 C_K' p x`, `C_K' = 1328 𝒮²`; the terminal input at
the real twists is a HYPOTHESIS. -/
theorem norm_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_le {ρ : ℝ} (hρ : 0 < ρ)
    {L k N : ℕ} [NeZero L] [NeZero N] (hL : Odd L)
    {bl b μ h h' cs ε CF γF g₁ x q p₀ : ℝ} {P : Finset (Fin 3 → ZMod (L * N))}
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
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ) (t : ℂ)
    (hcP : ∀ y, bondChargeC (ZMod.torusCast (L ^ k * (L * N)))
        (fun l ↦ Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) y
        (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) (L * N) y.1 ∈ P ∧
        torusBlockIndex (L ^ k) (L * N)
          (chamberNeighbor (ZMod.torusCast (L ^ k * (L * N))) y (Fin.last 3)).1 ∈ P)
    (hcε : ∀ y, ‖bondChargeC (ZMod.torusCast (L ^ k * (L * N)))
        (fun l ↦ Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ))) y
        (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    (hdd : ∀ y, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k
        ZMod.torusLift (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1)‖ ≤
      3 / 2 * ε * (if torusBlockIndex (L ^ k) (L * N) y ∈ P then 1 else 0))
    (hP : (#P : ℝ) ≤ p₀) (w : Fin 3 → ℂ) (hw : ∀ ν, |(w ν).im| < cs * ((L * N : ℕ) : ℝ)) :
    ‖∑' i : ℕ, (-1) ^ (i + 1) *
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
            (w + fun _ ↦ ((Real.pi : ℝ) : ℂ)))) ^ i).trace / i‖ ≤
      16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x := by
  obtain ⟨hw1, hwd, hwm, hwn⟩ := expWeight_torusSupDist_frame (J := L * N) hγF hγF1
  have hp : ∀ ν : Fin 3, ZMod.torusCast (L ^ k * (L * N)) (Pi.single ν 1) = Pi.single ν 1 :=
    fun ν ↦ ZMod.torusCast_single _ ν
  have hΓh : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hs : Fintype.card (Fin 2 ⊕ Fin 2) ≤ 4 := by simp
  exact (norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip
      (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b μ hΓh hρ.le
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard (hbl.trans_le hb) hb1
      hμ hL (nbr := fun z z' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
      (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
      card_filter_faceNeighbour_le' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
      h𝒮 hsmall hF₀ hS₀ (w + fun _ ↦ ((Real.pi : ℝ) : ℂ))
      (fun ν ↦ by simpa using (hw ν).le) hg₁ hcP hcε
      (U := fun s y ↦ Units.mk0 (Complex.exp (s * (Complex.I * q *
        nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
          (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
        (Complex.exp_ne_zero _))
      (fun y ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k
        ZMod.torusLift (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))
      (fun _ _ ↦ rfl) hdd (T := 1) ⟨zero_le_one, le_rfl⟩ hP hεx hcond).1

/-- **The shifted pure-twist family is `2π`-periodic in each twist** (QED3.tex 31a47c5
l.18369–18374): `tsum_trace_log_twistCoarseOperatorC_add_two_pi` at the chamber data, mesh
`L^{-k}`, the probe curve `T = 1`, `c = i q t ĉ`, `d = i q τ_k (t ĉ)`, at the twist `w + π𝟙`. -/
theorem tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_add_two_pi (ρ : ℝ) (L : ℕ) [NeZero L]
    (k N : ℕ) [NeZero N] (b μ q : ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ) (t : ℂ) (ν₀ : Fin 3)
    (w : Fin 3 → ℂ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (w + Pi.single ν₀ (2 * Real.pi : ℂ) + fun _ ↦ ((Real.pi : ℝ) : ℂ)))⁻¹ *
        (coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (torusBlockIndex (L ^ k) (L * N)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦
              (w + Pi.single ν₀ (2 * Real.pi : ℂ) + fun _ ↦ ((Real.pi : ℝ) : ℂ) : Fin 3 → ℂ) ν /
                ((L ^ k * (L * N) : ℕ) : ℂ)) l *
              Complex.exp (((1 : ℝ) : ℂ) *
                (Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ)))))
            (twistBlockPhase L k (L * N)
              (w + Pi.single ν₀ (2 * Real.pi : ℂ) + fun _ ↦ ((Real.pi : ℝ) : ℂ)) * fun y ↦
              Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * q *
                nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
                  (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
                (Complex.exp_ne_zero _)) -
          twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (w + Pi.single ν₀ (2 * Real.pi : ℂ) + fun _ ↦ ((Real.pi : ℝ) : ℂ)))) ^ i).trace / i =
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
            (w + fun _ ↦ ((Real.pi : ℝ) : ℂ)))) ^ i).trace / i := by
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k)).ne'
  rw [add_right_comm w]
  exact tsum_trace_log_twistCoarseOperatorC_add_two_pi (ZMod.torusCast (L ^ k * (L * N)))
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
    sum_smul_bondDirection_standard hη (fun ν ↦ ZMod.torusCast_single _ ν)
    (w + fun _ ↦ ((Real.pi : ℝ) : ℂ)) ν₀
    (fun l ↦ Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ)))))
    (fun y ↦ Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
        (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
      (Complex.exp_ne_zero _))

/-- **eq:interacting-one-cell-error at the antiperiodic seam from the twist suppression: a
REDUCTION** (QED3.tex 31a47c5 prop:interacting-one-cell l.18210–18216, proof l.18353–18408).
PREMISES, named first: the normalized logarithm identity `exp G = exp 𝔓 · f/f(0) · exp g_D^θ` on
the disc (l.18396–18401), with `G`, `𝔓` analytic and `f` continuous there and `G(0) = 𝔓(0) = 0`;
the factor bound `|f - 1| ≤ δ/2` (prop:interacting-factor l.18088–18091); the analyticity of
`g_D^0` and the continuity of `g_D^θ` on the disc (supplied, from the fine invertibility and the
insertion bound, by `analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add`); the insertion data of
`t ĉ` at every `t` of the disc (the bond charges of `i q t ĉ` in the blocks of `P` and at most
`L^{-k} ε`, the block phase direction `i q τ_k(t ĉ)` at most `(3/2) ε` on the blocks of `P`).
WEAKER than the print, said first: a reduction (the carrier's `𝒢` and `f_int` at `θ ≠ 0` are not
formed); the strip is the open carrier strip `|Im θ_μ| < c ℓ_*`, `ℓ_* = L N`, with
`146 (c + ε) 𝒮 ≤ 1/2`, narrower than the print's `τ_s = c_τ ℓ_*` (l.17676, l.18192);
`𝒮 = C^F (24/γ^F)³` is the print's formula (l.17440) at EXISTENTIAL `C^F ≥ 1`, `0 < γ^F ≤ 1`,
chosen after `ρ` and `b₋` only, not the calibrated `C^F` of l.17382–17384; `B_1 = 16 g_1 C_K' p x`,
`C_K' = 1328 𝒮²`; one real twist `θ` against the zero twist; the penalty is in `[b₋, 1]`, the mass
in `(0, 1]`; the character is the antiperiodic one, `α_χ = π/q` in every direction (l.948–949,
l.6428–6431). The condition `52 B_1 e^{-c ℓ_*} ≤ δ` is the print's fourth one-cell condition
(l.18190) at the carrier's width. On `(ℤ/L^k (L N))³` with the blocks of side `L^k`, mesh `L^{-k}`,
at the chamber data: `G - (𝔓 + g_D^0)` is analytic on the disc, vanishes at `0`, and has modulus at
most `3 δ` there. -/
theorem exists_oneCellError_analyticOnNhd_and_norm_le_of_seam {ρ : ℝ} (hρ : 0 < ρ) {bl : ℝ}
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
      (∀ t ∈ Metric.ball (0 : ℂ) r,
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
          3 / 2 * ε * (if torusBlockIndex (L ^ k) (L * N) y ∈ P then 1 else 0)) →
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
      AnalyticOnNhd ℂ (gD (chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q))
        (Metric.ball (0 : ℂ) r) →
      ContinuousOn (gD ((fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
          ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
          chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q)) (Metric.ball (0 : ℂ) r) →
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
    hsmall g₁ hg₁ P p₀ x hP hεx hcond hτ q hq ĉ r hr hins gD θ G 𝔓 f δ hδ1 hcδ hGa h𝔓a hfc hf
    hG0 h𝔓0 hg₀a hgθ hexp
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
