/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorantDecay
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantConnection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv

/-!
# The terminal input at the real twists

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413), the entry `|S_*| ≤ C^F E`,
`E(y, y') = e^{-γ^F d(y, y')}`, at the real constant connections `c_θ` of
prop:term-block-twist (l.14731–14742; the print places `c_θ` in `𝒲`, l.14747–14748): the form of
the premise `hS` of `abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput` and
`abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput`.

ALTERNATIVE PROOF. The print derives the terminal input from the walk expansion of the global
propagator (prop:walk-propagator-bounds, eq:global-propagator-bounds at `y = ∞`, l.7375–7395)
and the calibration of `C^F` (l.17382–17408). At a constant connection the carrier has instead the
uniform weighted block-majorant bound of the block torus operator
(`exists_isUnit_blockedOperator_constant_and_blockMajorantNorm_inv_le`: every real holonomy,
level, coarse side and mass in `[0, 1]`, penalty in a fixed positive interval); one weighted row
of it gives the pointwise decay (`Matrix.blockMajorant_le_of_blockMajorantNorm_expWeight_le`) and
the sup distance is at most the `ℓ¹` distance.

* Weaker than the print, first: the constants `C^F ≥ 1`, `0 < γ^F ≤ 1` are existential (not the
  calibrated `C^F ≥ 608 e max(1, b) a'`, l.17382–17386); only the entry `|S_*|`, and only at the
  real constant connections.
* `constantLinkC_twist_eq_coe_constantLink`, `twistBlockPhase_ofReal`: at real `θ` the twisted
  link field and the nested block phases are the `U(1)` constant connection `θ / (J L^k)` and its
  nested contour phases.
* `exists_blockMajorant_inv_blockedOperatorC_twist_le`: the terminal input at every real twist.

## References

* QED3.tex 31a47c5 eq:interacting-terminal-input l.17409–17413, prop:walk-propagator-bounds
  l.7375–7395, prop:term-block-twist l.14731–14810.
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge ChamberDirac AbelianGauge
open scoped NNReal

namespace AffineSignedPerm

variable {n L k J : ℕ} [NeZero L] [NeZero J]

/-- At a real twist the constant complex link field `e^{i θ_ν / (L^k J)}` is the `U(1)` constant
connection `θ / J / L^k`. -/
theorem constantLinkC_twist_eq_coe_constantLink (θ : Fin (n + 1) → ℝ) :
    constantLinkC (X := Fin (n + 1) → ZMod (L ^ k * J))
        (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) =
      fun l ↦ ((constantLink (fun ν ↦ θ ν / J / (L ^ k : ℕ)) l : Circle) : ℂ) := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  have hL : ((L ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  rw [← constantLinkC_ofReal]
  congr 1
  funext ν
  push_cast
  field_simp

/-- At a real twist the nested block phases `twistBlockPhase` are the nested contour phases of
the constant connection `θ / J / L^k`. -/
theorem twistBlockPhase_ofReal (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J)))
    (θ : Fin (n + 1) → ℝ) :
    twistBlockPhase L k J (fun ν ↦ (θ ν : ℂ)) = fun x ↦ Circle.toUnits (Circle.exp
      (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
        (fun l ↦ θ l.dir / J / (L ^ k : ℕ)))) := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
  have hL : ((L ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  funext x
  refine Units.ext ?_
  rw [Abelian.nestedContourSumₗ_const p L k _ (fun ν ↦ θ ν / J / (L ^ k : ℕ))]
  simp only [twistBlockPhase, Units.val_mk0, Circle.toUnits_apply, Circle.coe_exp]
  congr 2
  push_cast
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  field_simp

/-- **eq:interacting-terminal-input at the real twists** (QED3.tex 31a47c5 l.17409–17413, the
entry `|S_*| ≤ C^F E` at the constant connections `c_θ` of prop:term-block-twist; ALTERNATIVE
PROOF through the block torus operator). Weaker than the print, first: `C^F ≥ 1` and
`0 < γ^F ≤ 1` are existential (not the calibrated `C^F`), and only the entry `|S_*|`. For
doubled Hermitian Clifford spins in dimension `n + 1 ≥ 2`, positive balanced weights, `ρ > 0` and
a penalty interval `0 < b_l ≤ b ≤ b_u`, there are such `C^F`, `γ^F` with
`𝒮 = C^F (24/γ^F)³ ≥ 1` such that for every `L`, level `k`, coarse side `J`, mass `0 ≤ μ ≤ 1`
and real twist `θ`, the physical blocked operator `F(c_θ)` at mesh `L⁻ᵏ` is invertible and
`|F(c_θ)⁻¹|(y, y') ≤ C^F e^{-γ^F d(y, y')}` (unit blocks, periodic sup distance). -/
theorem exists_blockMajorant_inv_blockedOperatorC_twist_le
    {s : Type*} [Fintype s] [DecidableEq s]
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hn : 1 ≤ n) (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L] (k J : ℕ) [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ bu → ∀ θ : Fin (n + 1) → ℝ,
      IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
          (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det ∧
      ∀ y y' : Fin (n + 1) → ZMod J, blockMajorant
        (fun a : ((Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1))) × s ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
          (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
        CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ))) := by
  obtain ⟨a, ha, K, hK, hbound⟩ :=
    exists_isUnit_blockedOperator_constant_and_blockMajorantNorm_inv_le hn hγ hγγ hw hρ hw0
      (bl := bl) (bu := bu) hbl
  have hγF : 0 < min a 1 := lt_min ha one_pos
  refine ⟨K, hK, min a 1, hγF, min_le_right _ _, ?_, ?_⟩
  · unfold responseScaleConst
    have h24 : 1 ≤ (24 / min a 1) ^ 3 :=
      one_le_pow₀ ((one_le_div hγF).2 ((min_le_right a 1).trans (by norm_num)))
    exact one_le_mul_of_one_le_of_one_le hK h24
  intro L _ k J _ p hp μ b hμ hμ1 hb hb' θ
  have hF := hbound L k J p hp (fun ν ↦ θ ν / J) μ b hμ hμ1 hb hb'
  dsimp only at hF
  have heq : blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)) =
      blockedOperator p γ w ρ (constantLink fun ν ↦ θ ν / J / (L ^ k : ℕ))
        (torusBlockIndex (L ^ k) J)
        (fun x ↦ Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ l.dir / J / (L ^ k : ℕ)))) (L ^ k : ℕ)⁻¹ b μ := by
    rw [constantLinkC_twist_eq_coe_constantLink, twistBlockPhase_ofReal p, blockedOperator]
  rw [heq]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).1 hF.1, fun y y' ↦ ?_⟩
  have h1 := blockMajorant_le_of_blockMajorantNorm_expWeight_le hF.2 y y'
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith))
  have hd := torusSupDist_le_torusDist y y'
  have hs0 : (0 : ℝ) ≤ ZMod.torusSupDist y y' := Nat.cast_nonneg _
  have hmul : min a 1 * (ZMod.torusSupDist y y' : ℝ) ≤ a * torusDist y y' :=
    mul_le_mul (min_le_left _ _) hd hs0 ha.le
  linarith

end AffineSignedPerm
