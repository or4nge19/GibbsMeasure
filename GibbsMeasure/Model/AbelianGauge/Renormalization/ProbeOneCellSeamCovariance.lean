/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamFineInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellPlacementTerminalInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SeamTerminalInputFormula
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCovariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistStrip
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseProbeInsertion
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.ChamberDirac.BlockedComplex
public import GibbsMeasure.Model.ChamberDirac.NestedPhase

/-!
# The coarse inverse at the complex reference at `g_1`, and the one-cell statement at `g_1`

QED3.tex 31a47c5 eq:interacting-complex-covariance (l.17807–17824) at the reference
`t ĉ + c_θ + A_χ` of prop:interacting-one-cell (l.18210–18216), as used in the proof of
prop:interacting-factor (l.18110–18112: "gives `K_C` with `‖K_C‖_op ≤ g_1`, because
`e_*|C|_∞ < e_*^{3ε} < μ_*/24`"), under eq:interacting-small-complex-mass (l.18085).

* `AbelianGauge.isUnit_det_and_l2_opNorm_inv_coarseOperatorC_twist_seam_probe_le`: the coarse
  operator at `t ĉ + θ/(qT) + A_χ` is invertible with `‖D_k⁻¹‖ ≤ b⁻¹ + 4/μ` (REDUCTION on the
  terminal input at the shifted seam).
* `AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_seam_smallComplexMass`: the one-frame
  statement with the print's first factor condition at `g_1` (REDUCTION on the remaining
  premises).

## References

* QED3.tex 31a47c5: l.17686–17696, l.17784, l.17807–17824, l.18077–18086, l.18110–18112,
  l.18184–18233.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **eq:interacting-complex-covariance at the reference `t ĉ + c_θ + A_χ`: a REDUCTION on the
terminal input at the shifted seam** (QED3.tex 31a47c5 l.17807–17824 at `A_r = c_θ + A_χ +
(Re t) ĉ`, `A_1 = i (Im t) ĉ`; l.18110–18112). PREMISE, named first: `‖F_k(A_{χ'})⁻¹‖ ≤ 𝒮` in
the block Schur norm of weight one at the seam of the character `χ'_ν = (θ_ν + π)/q`
(eq:interacting-terminal-input l.17409–17413), as in
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_probe_le`. WEAKER than the
print, said first: the smallness is asked as `12 𝔦 ≤ 1` and `24 𝔦 ≤ μ` with
`𝔦 = L^k |q| ‖t‖ M` (the print's `e_*|A_1|_∞ ≤ μ_*/24`, l.17810, with `μ_* ≤ 1`). At the chamber
data of the stop level (`0 ≤ ρ ≤ 1`, odd `L > 1`, `k ≥ 1`, `μ > 0`, `q ≠ 0`), a real twist `θ`, a
real bond field `ĉ` with `|ĉ| ≤ M` and `t` with those bounds and `146 𝔦 𝒮 ≤ 1/2`: the coarse
operator `D_k(t ĉ + θ/(qT) + A_χ)` is invertible and `‖D_k⁻¹‖ ≤ b⁻¹ + 4/μ` (`L²` operator norm),
which is at most the print's `g_1 = b_-⁻¹ + 4/μ_-` for `b ≥ b_-`, `μ ≥ μ_-`. Proof: the fine
block operator is invertible
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_probe_le`); the fine operators
at the link field and at the circle field of its real part differ by at most
`L^k (e^{|q| ‖t‖ M} - 1) · 3(ρ + 1) ≤ 12 𝔦 ≤ μ/2` (`l2_opNorm_fineOperatorC_sub_le`, the
external-hop phase difference of l.17811); the averaging phases have modulus at most `e^{3𝔦/2}`
with `e^{3𝔦} ≤ 2` (`norm_expPhaseC_nestedPhaseMap_le`); then
`inv_coarseOperatorC_and_l2_opNorm_le`. -/
theorem isUnit_det_and_l2_opNorm_inv_coarseOperatorC_twist_seam_probe_le {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) {q : ℝ}
    (hq : q ≠ 0) (θ : Fin 3 → ℝ) (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {M : ℝ} (hM : ∀ l, |ĉ l| ≤ M) (t : ℂ) (h𝔦 : 12 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) ≤ 1)
    (h𝔦μ : 24 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) ≤ μ) {𝒮 : ℝ} (h𝒮 : 0 ≤ 𝒮)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N')
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N')
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) * 𝒮 ≤ 1 / 2) :
    IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
        (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))).det ∧
      ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
        (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))))⁻¹‖ ≤
        (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / μ := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, 0⟩)
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * ‖t‖ * M := by positivity
  have hη0 : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1 hk
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k := hbm0.trans_le hbm
  obtain ⟨hF, -⟩ := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_probe_le hρ
    hρ1 L hLo hL k hk N' hμ hq θ ĉ hM t (by linarith) h𝒮 hS hsmall
  set B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ := (fun l ↦ t * (ĉ l : ℂ)) +
    ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q) with hB
  have him : ∀ l, |q * (B l).im| ≤ |q| * ‖t‖ * M := fun l ↦ by
    have e : (B l).im = t.im * ĉ l := by
      simp only [hB, Pi.add_apply, chamberSeamField, Complex.add_im, Complex.ofReal_im,
        add_zero, Complex.im_mul_ofReal]
    rw [e, abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Complex.abs_im_le_norm t) (hM l) (abs_nonneg _)
      (norm_nonneg _)) (abs_nonneg _)
  have hψ : ∀ x, ‖(chamberSitePhase L k q B x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) / 2) ∧
      ‖(((chamberSitePhase L k q B x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) / 2) := fun x ↦ by
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
      hLo h𝔦0 (fun b ↦ B (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him _).trans (le_of_eq ?_)
        field_simp) (x, 1)
    refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  let u : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → Circle :=
    fun l ↦ Circle.exp (q * (B (LatticeLink.equivCubicalCell.symm l)).re)
  have key : ∀ l, ‖linkPhaseC q B l - (u l : ℂ)‖ ≤ Real.exp (|q| * ‖t‖ * M) - 1 ∧
      ‖(linkPhaseC q B l)⁻¹ - (u l : ℂ)⁻¹‖ ≤ Real.exp (|q| * ‖t‖ * M) - 1 := fun l ↦ by
    have e1 : linkPhaseC q B l =
        Complex.exp (((q : ℂ) * B (LatticeLink.equivCubicalCell.symm l)) * Complex.I) := by
      change Complex.exp (Complex.I * q * B (LatticeLink.equivCubicalCell.symm l)) = _
      congr 1
      ring
    have e2 : (u l : ℂ) =
        Complex.exp ((((q : ℂ) * B (LatticeLink.equivCubicalCell.symm l)).re : ℂ) * Complex.I) := by
      rw [Complex.re_ofReal_mul]
      rfl
    have him' : Real.exp |((q : ℂ) * B (LatticeLink.equivCubicalCell.symm l)).im| - 1 ≤
        Real.exp (|q| * ‖t‖ * M) - 1 := by
      rw [Complex.im_ofReal_mul]
      exact sub_le_sub_right (Real.exp_le_exp.2 (him _)) _
    rw [e1, e2]
    exact ⟨(Complex.norm_exp_mul_I_sub_exp_re_mul_I_le _).trans him',
      (Complex.norm_inv_exp_mul_I_sub_inv_exp_re_mul_I_le _).trans him'⟩
  have hx0 : 0 ≤ |q| * ‖t‖ * M := by positivity
  have hε : 0 ≤ Real.exp (|q| * ‖t‖ * M) - 1 := sub_nonneg.2 (Real.one_le_exp hx0)
  have hz : ∀ x, ‖bondPhaseC (ZMod.torusCast (L ^ k * N')) (linkPhaseC q B) x (Fin.last 3) -
      bondPhaseC (ZMod.torusCast (L ^ k * N')) (fun l ↦ (u l : ℂ)) x (Fin.last 3)‖ ≤
        Real.exp (|q| * ‖t‖ * M) - 1 := fun x ↦
    norm_bondPhaseC_sub_le _ hε key x _
  have hz' : ∀ x, ‖bondPhaseC (ZMod.torusCast (L ^ k * N')) (linkPhaseC q B)⁻¹ x (Fin.last 3) -
      bondPhaseC (ZMod.torusCast (L ^ k * N')) (fun l ↦ (u l : ℂ))⁻¹ x (Fin.last 3)‖ ≤
        Real.exp (|q| * ‖t‖ * M) - 1 := fun x ↦
    norm_bondPhaseC_sub_le _ hε (fun l ↦ ⟨(key l).2, by
      simpa only [Pi.inv_apply, inv_inv] using (key l).1⟩) x _
  have hh : (0 : ℝ) ≤ 3 * (ρ + 1) := by linarith
  have hhop : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) α α'‖ ≤
        3 * (ρ + 1) := fun r α ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r α).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hhop' : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r
        (Fin.last 3) α α'‖ ≤ 3 * (ρ + 1) := fun r α ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := fun ν ↦ -(chamberGamma ν)ᵀ)
      (fun μ a ↦ (sum_norm_neg_transpose_fromBlocks_pauli_apply μ a).le) _ ρ r α).trans
      (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hx1 : |q| * ‖t‖ * M ≤ 1 := by
    have h1 : |q| * ‖t‖ * M ≤ (L : ℝ) ^ k * |q| * ‖t‖ * M :=
      calc |q| * ‖t‖ * M = 1 * (|q| * ‖t‖ * M) := (one_mul _).symm
        _ ≤ (L : ℝ) ^ k * (|q| * ‖t‖ * M) := mul_le_mul_of_nonneg_right hLk1 hx0
        _ = (L : ℝ) ^ k * |q| * ‖t‖ * M := by ring
    linarith
  have hε2 : Real.exp (|q| * ‖t‖ * M) - 1 ≤ 2 * (|q| * ‖t‖ * M) := by
    have h := Real.abs_exp_sub_one_le (x := |q| * ‖t‖ * M) (by rw [abs_of_nonneg hx0]; exact hx1)
    rw [abs_of_nonneg hx0] at h
    exact (le_abs_self _).trans h
  have hfin : ((L ^ k : ℕ) : ℝ)⁻¹⁻¹ * √((Real.exp (|q| * ‖t‖ * M) - 1) * (3 * (ρ + 1)) *
      ((Real.exp (|q| * ‖t‖ * M) - 1) * (3 * (ρ + 1)))) ≤ μ / 2 := by
    rw [Real.sqrt_mul_self (mul_nonneg hε hh), inv_inv]
    calc ((L ^ k : ℕ) : ℝ) * ((Real.exp (|q| * ‖t‖ * M) - 1) * (3 * (ρ + 1)))
        ≤ ((L ^ k : ℕ) : ℝ) * ((2 * (|q| * ‖t‖ * M)) * 6) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hε2 (by linarith) hh (by positivity))
            (Nat.cast_nonneg _)
      _ = 12 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) := by push_cast; ring
      _ ≤ μ / 2 := by linarith
  have hzu := (l2_opNorm_fineOperatorC_sub_le (ZMod.torusCast (L ^ k * N')) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ μ sum_smul_bondDirection_standard hη0 hε hε hh
    hh hz hz' hhop hhop').trans hfin
  have hN : ∀ e : Fin 3 → ZMod N',
      #{x : Fin 3 → ZMod (L ^ k * N') | torusBlockIndex (L ^ k) N' (siteCast rfl x) = e} =
        (L ^ k) ^ 3 := fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) rfl e
  obtain ⟨h1, -, h3⟩ := inv_coarseOperatorC_and_l2_opNorm_le (ZMod.torusCast (L ^ k * N'))
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ isHermitian_chamberGamma hρ
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hη0 hb hμ
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L))) hN (linkPhaseC q B) (chamberSitePhase L k q B)
    (Real.exp_pos _).le (Real.exp_pos _).le (fun x ↦ (hψ x).1) (fun x ↦ (hψ x).2) hF u hzu
  have hc : Real.exp (3 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) / 2) *
      Real.exp (3 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) / 2) ≤ 2 := by
    rw [← Real.exp_add]
    calc Real.exp (3 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) / 2 +
          3 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) / 2) ≤ Real.exp (1 / 4) :=
          Real.exp_le_exp.2 (by linarith)
      _ ≤ 4 / 3 := exp_one_div_four_le
      _ ≤ 2 := by norm_num
  refine ⟨h1, h3.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hμ.le))⟩
  linarith [hc]

/-- **prop:interacting-one-cell in one frame at the print's `g_1`: a REDUCTION** (QED3.tex 31a47c5
l.18184–18216, proof l.18220–18233; prop:interacting-factor l.18077–18086 with
eq:interacting-complex-covariance l.17807–17824 as used at l.18110–18112). WEAKER than the print,
said first: the enlarged inverse at the reference at weight one and at `2𝒮₀`, `𝒮₀` the existential
constant of `exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le` (not the
calibrated `𝒮 = C^F (24/γ^F)³` of l.17440), with the conditions on it (`146 ε_B 𝒮_r ≤ 1/2`,
`226 𝒮_r² ≤ C_r²`) asked at the one constant `𝒮 ≥ 2𝒮₀`; everything else said first in
`exists_oneCellFreeLog_and_oneCellError_of_seam_factor` except its coarse-inverse premise. AT THE
PRINT'S `g_1`: the coarse inverse at the complex reference is bounded by
`g_1 = (1 - L⁻¹)⁻¹ + 4/μ_-` (l.17784) and the first factor condition is the print's
`4 C_0 ℓ_*³ g_1 ≤ e_*^{-1/4+ε}` (l.18080), under the print's hypothesis `48 e_*^{2ε} ≤ μ_-`
(eq:interacting-small-complex-mass l.18085), added after the condition on `𝒮` of the data. THE
CONSTANTS, from the binders: `𝒮`, `M₀` and `a` are bound after `(ρ, L, ε, α_h)` only, `ē₀` after
the rate `κ`, all four before every datum. PREMISES, named first: those of
`exists_oneCellFreeLog_and_oneCellError_of_seam_factor` except the placement statement, (G), the
enlarged inverse at the reference with `1 ≤ 𝒮_r`, and the coarse inverse with `1 ≤ g_1'`: the
activity and mass bounds, the domain, the field rows, the bounds of `W` and of the phases along
the curve, the factor and stop conditions, and (iii). DISCHARGED: the placement statement
(`exists_chargeCeiling_oneCellFreeLog_cell_placement_eq_of_terminalInput`), (G)
(`blockedOperatorC_chamber_sub_gradient`, `Matrix.det_diagonal_inv_mul_mul_diagonal`), the enlarged
inverse (`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_probe_le`) and the
coarse inverse at `g_1` (`isUnit_det_and_l2_opNorm_inv_coarseOperatorC_twist_seam_probe_le` with
`L^k q_k ‖t‖ M ≤ q_k^{3ε} ≤ q_k^{2ε} ≤ μ_- / 48`). Conclusion: that of
`exists_oneCellFreeLog_and_oneCellError_of_seam_factor`. -/
theorem exists_oneCellFreeLog_and_oneCellError_of_seam_smallComplexMass {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      ∀ hlev : (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))),
      2 ≤ chamberFlowSide L m T K k →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ mbar : ℝ, 0 < mbar → (∀ j ≤ k, (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        (∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1) →
        αχ k = (fun _ ↦ Real.pi / q k) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e Cβ D : ℝ, 0 < h → 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      (η * ((L ^ k : ℕ) : ℝ) = h / L ∨ η * ((L ^ k : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ D →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
      48 * q k ^ (2 * ε) ≤ μm →
    let N₀ : (Fin 3 → ℕ) → ℂ → ℂ := fun c t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
                (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
                (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
                  (LatticeLink.congr (siteCast (pow_mul_chamberFlowSide_eq L m T K hlev
                    (Nat.zero_le k))) (Equiv.refl (Fin 3))
                    (LatticeLink.equivCubicalCell.symm b))) : ℝ) : ℂ))) *
              linkPhaseC (q 0)
                (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) b)
            i + (depthMass L mbar K : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (depthMass L mbar K : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) → ℂ := fun X ζ ↦
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    let tx : ℝ := q k ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (D / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q k ^ (2 * ε)
    (∀ c : Fin 3 → ℕ, AnalyticOnNhd ℂ (ℓ₀ (ĉ c)) (Metric.ball (0 : ℂ) tx)) ∧
      (∀ c : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, N₀ c t = Complex.exp (ℓ₀ (ĉ c) t)) ∧
      (∀ c c' : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
      (∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
        (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
        ∀ c c' : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t) ∧
      (∀ (c c' : Fin 3 → ℕ) (t : ℂ),
        ℓ₀ (ĉ (fun i ↦ 2 * c i)) t = ℓ₀ (ĉ (fun i ↦ 2 * c' i)) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ℓ₀ (ĉ c) (-t) = ℓ₀ (ĉ c) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℝ), starRingEnd ℂ (ℓ₀ (ĉ c) t) = ℓ₀ (ĉ c) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ * (√h * Cβ) < q k ^ (3 * ε) →
        ‖𝔓 (ĉ c) t‖ ≤ Cfr * q k ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ ≤ q k ^ (3 * ε) / (1 + √h * Cβ) →
        ‖ℓ₀ (ĉ c) t‖ ≤ Cfr * q k ^ (4 * ε) + Bwr + B₁) ∧
      ∀ {hop hop' cs : ℝ}, 0 ≤ hop → 0 ≤ hop' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ hop) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ hop') →
      0 < cs → cs ≤ 1 / 8 →
      cs * (2 * √(hop * hop') + 6) ≤ (L : ℝ) ^ k * depthMass L mbar K / 2 →
      cs + q k ^ (3 * ε) ≤ 1 / 4 → Real.exp (cs + q k ^ (3 * ε)) * hop ≤ 8 →
      146 * (cs + q k ^ (3 * ε)) * 𝒮 ≤ 1 / 2 →
      1 ≤ cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) →
      ∀ c : Fin 3 → ℕ,
    let gD : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ) → ℂ → ℂ := fun C₀ t ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc C₀)
            (chamberSitePhase L k qc C₀))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀)))
            -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc C₀)
              (chamberSitePhase L k qc C₀)))) ^ i).trace / i
    ∀ (θ : Fin 3 → ℝ) (sc : ℕ)
      [LinearOrder ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc
        (Fin 2 ⊕ Fin 2))]
      (cube : ChamberSite (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) →
        Fin 3 → ZMod (L * chamberFlowSide L m T K k))
      (α : ℝ) (εv mc : ℂ)
      (𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
      (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
      (A : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)
      (V : ℂ → ExteriorAlgebra.WeightedEven (Pi.basisFun ℂ
        (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)) 1),
    let Aθ : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ :=
      fun l ↦ A l + θ l.dir / (q k * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    let C₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ :=
      (fun l : LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) ↦
        ((θ l.dir / (q k * ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ)) :
          ℝ) : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
          fun _ ↦ Real.pi / q k
    let y : ℂ → ℂ := fun t ↦
      chamberTerminalDensity ρ μ L k (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α
        αc εv mc (connectedPolymers (L * chamberFlowSide L m T K k)) 𝔓X 𝓔 h𝓔 Aθ
        (fun l ↦ t * (ĉ c l : ℂ))
    let d : ℂ → ℂ := fun t ↦ (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))).det
    let d₀ : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC qc C₀)
      (chamberSitePhase L k qc C₀)).det
    let dA : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc
        (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))).det
    let 𝒜 := chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ
    let W : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ :=
      𝒜 - fun l ↦ ((θ l.dir / (q k * ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) :
        ℝ)) : ℝ) : ℂ)
    ∀ {wa : ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℝ} {κa : ℝ} {dist : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) → ℝ}
      {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℂ))}
      {Cr cκ cfl εB ϑ 𝔦 : ℝ}
      {Pc : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))}
      {wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
        ℝ} [Fact (∀ g, 0 < wt g)],
    activityNorm wa κa dist dom 𝓔 ≤ ENNReal.ofReal (q k ^ (1 / 4 - 7 * ε)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, (𝒜, fun l ↦ t * (ĉ c l : ℂ)) ∈ dom) →
    ‖mc‖ ≤ q k ^ (3 / 4 - 8 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))
      (chamberPairQuotient L k sc qc α (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)) i j‖ ≤ Cr) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))
      (chamberPairQuotient L k sc qc α (-(𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) i j‖ ≤ Cr) →
    0 ≤ εB → 0 ≤ ϑ → ϑ * hop ≤ 8 → 𝔦 ≤ 1 / 4 →
    (∀ x, bondChargeC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x.1) ∈ Pc ∧
        torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
          (siteCast rfl (chamberNeighbor
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) x
            (Fin.last 3)).1) ∈ Pc) →
    (∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * εB) →
    (∀ x, ‖Complex.I * qc * nestedPhaseMap
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * εB * (if torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
        (siteCast rfl x) ∈ Pc then 1 else 0)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      bondChargeC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        ‖bondPhaseC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (fun l ↦ linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) l *
            Complex.exp (s * (Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)))) x
          (Fin.last 3)‖ ≤ ϑ) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    146 * εB * 𝒮 ≤ 1 / 2 → 1 ≤ Cr → 226 * 𝒮 ^ 2 ≤ Cr ^ 2 → 0 ≤ cfl →
    4 * Cr * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 * g₁ ≤
      q k ^ (-(1 / 4) + ε) →
    4 * (2 * Cr + cκ + 5 * cfl + 6) * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 ≤
      q k ^ (-ε) →
    εB ≤ q k ^ (1 - ε) / 2 → (∀ g, q k ^ (-(1 / 4) + ε) ≤ wa g) → 0 ≤ cκ →
    (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K k) with y ∈ Z,
      Real.exp (-κa * dist Z) ≤ cκ) →
    (∀ g, wt g = Cr⁻¹ * q k ^ (-(1 / 4) + ε)) →
    (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μ L k
      (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α αc mc
      (connectedPolymers (L * chamberFlowSide L m T K k)) 𝓔
      (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ)
      (fun l ↦ t * (ĉ c l : ℂ))) →
    AnalyticOnNhd ℂ V (Metric.ball 0 tx) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, (blockedOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ +
        (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ +
          (fun l ↦ t * (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))).det ≠ 0) →
    q k ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
    52 * (16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q k ^ (2 * ε)) *
        Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))) ≤
      q k ^ (1 / 4 - 9 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∃ r₁ : ℂ,
      y t = Complex.exp (-(εv * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℂ) ^ 3) +
        𝔓 (ĉ c) t) * (d t / dA) * (1 + r₁) ∧ ‖r₁‖ ≤ 1 / 2 * q k ^ (1 / 4 - 9 * ε)) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) tx, Complex.exp (gD C₀ t) = d t / d₀) ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 tx) ∧ G 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ G) (fun t ↦ y t / y 0) (Metric.ball 0 tx) ∧
      (∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 tx) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 tx) → G' 0 = 0 →
          Set.EqOn G' G (Metric.ball 0 tx)) ∧
      AnalyticOnNhd ℂ (fun t ↦ G t - ℓ₀ (ĉ c) t) (Metric.ball (0 : ℂ) tx) ∧ G 0 - ℓ₀ (ĉ c) 0 = 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) tx, ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q k ^ (1 / 4 - 9 * ε) := by
  have hL1 : 1 < L := by omega
  obtain ⟨_ϑs, -, 𝒮₀, h𝒮₀, M₀s, Hs⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hL hL1
  obtain ⟨𝒮₁, h𝒮₁, M₀₁, a, ha, H1⟩ :=
    exists_oneCellFreeLog_and_oneCellError_of_seam_factor hρ hρ1 L hL hL5 hε hε2 hαh0 hαh1
      (exists_chargeCeiling_oneCellFreeLog_cell_placement_eq_of_terminalInput hρ hρ1 L hL hL5 hε
        hε2)
  obtain ⟨𝒮, h𝒮, h𝒮₁le, h𝒮₀le⟩ : ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ 𝒮₁ ≤ 𝒮 ∧ 2 * 𝒮₀ ≤ 𝒮 :=
    ⟨max 𝒮₁ (2 * 𝒮₀), h𝒮₁.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M₀, hM₀₁, hM₀s⟩ : ∃ M₀ : ℝ, M₀₁ ≤ M₀ ∧ M₀s ≤ M₀ :=
    ⟨max M₀₁ M₀s, le_max_left _ _, le_max_right _ _⟩
  refine ⟨𝒮, h𝒮, M₀, a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H1⟩ := H1 κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hodd h4 hthr hM₀ hk hlev hK2 hrs mbar
    hmbar hm1 q αχ hq0 hq hα hχ hanti hαk Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v
    hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond hμ48 ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hL0r : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hL0 k)
  have hqk0 : 0 < q k := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 (mul_pos hη hLk))
  have hbm : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r)
  have hgm0 : 0 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_nonneg (inv_nonneg.2 hbm.le) (div_nonneg (by norm_num) hμm0.le)
  have hx2 : 0 ≤ q k ^ (2 * ε) := Real.rpow_nonneg hqk0.le _
  have hcond₁ : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮₁ ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans h𝒮₁) h𝒮₁le 2) (by norm_num))
      (mul_nonneg zero_le_two hgm0)) hx2) hcond
  have H1' := H1 CF CPph γw hγw hCF m T K k hLM hodd h4 hthr (hM₀₁.trans hM₀) hk hlev hK2 hrs
    mbar hmbar hm1 q αχ hq0 hq hα hχ hanti hαk Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep
    p v hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond₁
  subst hCβ
  intro N₀ mj ej μ qc αc 𝔓X 𝔓 ℓ₀ tx g₁ pβ Cfr Bwr B₁
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := H1'
  set Cb : ℝ := 2 * √h * (1 + h + 3 * h ^ 2) * B
  have has0 : 0 < η * ((L ^ k : ℕ) : ℝ) := mul_pos hη hLk
  have hg₁0 : 0 ≤ g₁ := hgm0
  have hpβ0 : 0 ≤ pβ := pow_nonneg (add_nonneg (add_nonneg (div_nonneg
    (by linarith only [hD, hr]) has0.le)
    (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (by norm_num)) 3
  have hmono16 : 16 * g₁ * (1328 * 𝒮₁ ^ 2) * pβ * q k ^ (2 * ε) ≤ B₁ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h𝒮₁) h𝒮₁le 2)
        (by norm_num)) (mul_nonneg (by norm_num) hg₁0)) hpβ0) hx2
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, fun c t ht ↦ (c9 c t ht).trans
    (add_le_add le_rfl hmono16), ?_⟩
  intro hop hop' cs hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c gD θ sc _ _
    cube α εv mc 𝓔 h𝓔 A V Aθ C₀ y d d₀ dA 𝒜 W wa κa dist dom Cr cκ cfl εB ϑ 𝔦 Pc wt _
    hE hζ hm hH hHb hεB0 hϑ hϑh h𝔦 hcP hcε hd hz hψ hψ' hsmallB hCr hCK hcfl hg hs₂ hεB hwa
    hcκ0 hcκ hwt hVal hV hF hs₃ hcδ
  have hah : η * ((L ^ k : ℕ) : ℝ) ≤ h := by
    rcases hash with h1 | h1
    · rw [h1]
      exact div_le_self hh.le hL1r.le
    · rw [h1]
      exact div_le_self hh.le (one_le_pow₀ hL1r.le)
  have hm₀ : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
  have hμ0 : 0 < (L : ℝ) ^ k * depthMass L mbar K := mul_pos (pow_pos hL0r k) hm₀
  have hμ1 : (L : ℝ) ^ k * depthMass L mbar K ≤ 1 := hm1 k le_rfl
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hCb : 0 < Cb :=
    mul_pos (mul_pos (mul_pos two_pos hsh)
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) hB
  have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he
    (pow_pos hL0 k) hB hβ hβz hB₁ hB₂ hsep hah p v c (ĉ c) (hĉ c)).2.2.2
  have hMc : ∀ l, |ĉ c l| ≤ Cb / e / ((L ^ k : ℕ) : ℝ) := fun l ↦ by
    rw [le_div_iff₀ hLk, mul_comm]
    exact hcl l
  have hX : 0 < q k ^ (3 * ε) := Real.rpow_pos_of_pos hqk0 _
  have hLk' : ((L ^ k : ℕ) : ℝ) ≠ 0 := hLk.ne'
  have hqe : q k ≤ √h * e := by
    rw [hes, mul_comm e]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hah) he.le
  have hM1 : ((L ^ k : ℕ) : ℝ) * (Cb / e / ((L ^ k : ℕ) : ℝ)) = Cb / e := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hLk']
  have hrM1 : q k ^ (3 * ε) / (√h * Cb) * (Cb / e) = q k ^ (3 * ε) / (√h * e) := by
    have h1 : √h ≠ 0 := hsh.ne'
    have h2 : Cb ≠ 0 := hCb.ne'
    field_simp
  have hrM : (L : ℝ) ^ k * |q k| * tx * (Cb / e / ((L ^ k : ℕ) : ℝ)) ≤ q k ^ (3 * ε) := by
    rw [abs_of_pos hqk0]
    have e1 : (L : ℝ) ^ k * q k * tx * (Cb / e / ((L ^ k : ℕ) : ℝ)) =
        q k * (tx * (((L ^ k : ℕ) : ℝ) * (Cb / e / ((L ^ k : ℕ) : ℝ)))) := by
      rw [Nat.cast_pow]
      ring
    rw [e1, hM1]
    change q k * (q k ^ (3 * ε) / (√h * Cb) * (Cb / e)) ≤ q k ^ (3 * ε)
    rw [hrM1]
    calc q k * (q k ^ (3 * ε) / (√h * e)) = q k ^ (3 * ε) * (q k / (√h * e)) := by ring
      _ ≤ q k ^ (3 * ε) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (mul_pos hsh he)).2 hqe) hX.le
      _ = q k ^ (3 * ε) := mul_one _
  have h𝔦p : ∀ t ∈ Metric.ball (0 : ℂ) tx,
      (L : ℝ) ^ k * |q k| * ‖t‖ * (Cb / e / ((L ^ k : ℕ) : ℝ)) ≤ q k ^ (3 * ε) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht
    refine le_trans ?_ hrM
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le (by positivity))
      (div_nonneg (div_nonneg hCb.le he.le) hLk.le)
  have hcs0 : 0 ≤ cs + q k ^ (3 * ε) := add_nonneg hcs.le hX.le
  have h𝒮₀𝒮 : 𝒮₀ ≤ 𝒮 := by linarith only [h𝒮₀le, h𝒮₀]
  have hsm : ∀ t ∈ Metric.ball (0 : ℂ) tx,
      146 * ((L : ℝ) ^ k * |q k| * ‖t‖ * (Cb / e / ((L ^ k : ℕ) : ℝ))) * 𝒮₀ ≤ 1 / 2 := by
    intro t ht
    refine le_trans ?_ h146
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((h𝔦p t ht).trans
      (le_add_of_nonneg_left hcs.le)) (by norm_num)) h𝒮₀𝒮 (by linarith only [h𝒮₀])
      (mul_nonneg (by norm_num) hcs0)
  have hSeam := (Hs k hk (L ^ m) (chamberFlowSide L m T K k) hLM hodd h4 (hM₀s.trans hM₀) hK2
    _ hμ0 hμ1 (q k)
    (fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q k)).2.2
  have h2𝒮₀ : (1 : ℝ) ≤ 2 * 𝒮₀ := by linarith only [h𝒮₀]
  have h146₁ : 146 * (cs + q k ^ (3 * ε)) * 𝒮₁ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h𝒮₁le (mul_nonneg (by norm_num) hcs0)).trans h146
  have hcδ₁ : 52 * (16 * g₁ * (1328 * 𝒮₁ ^ 2) * pβ * q k ^ (2 * ε)) *
      Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))) ≤
      q k ^ (1 / 4 - 9 * ε) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono16 (by norm_num))
      (Real.exp_pos _).le) hcδ
  have hsmallB' : 146 * εB * (2 * 𝒮₀) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h𝒮₀le (mul_nonneg (by norm_num) hεB0)).trans hsmallB
  have hCK' : 226 * (2 * 𝒮₀) ^ 2 ≤ Cr ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [h𝒮₀]) h𝒮₀le 2)
      (by norm_num)) hCK
  have hg₁E : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / ((L : ℝ) ^ k * depthMass L mbar K) ≤ g₁ :=
    add_le_add (inv_anti₀ hbm (sub_le_blockPenaltyCoeff hL1r hk))
      (div_le_div_of_nonneg_left (by norm_num) hμm0 hμm)
  have hεx : q k ^ (3 * ε) ≤ q k ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hqk0 hqk1 (by linarith only [hε])
  have hg1 : 1 ≤ g₁ := by
    have h1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ :=
      (one_le_inv₀ hbm).2 (by linarith only [inv_pos.2 hL0r])
    have h2 : 0 ≤ 4 / μm := div_nonneg (by norm_num) hμm0.le
    change 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    linarith only [h1, h2]
  have hK := fun t (ht : t ∈ Metric.ball (0 : ℂ) tx) ↦
    ((isUnit_det_and_l2_opNorm_inv_coarseOperatorC_twist_seam_probe_le hρ.le hρ1 L hL hL1 k hk
      (L * (L ^ m * chamberFlowSide L m T K k)) hμ0 hqk0.ne' θ (ĉ c) hMc t
      (by linarith only [h𝔦p t ht, hεx, hμ48, hμm, hμ1])
      (by linarith only [h𝔦p t ht, hεx, hμ48, hμm, hμm0]) (by linarith only [h𝒮₀]) hSeam
      (hsm t ht)).2.trans hg₁E)
  exact c10 hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146₁ hτ c θ sc cube α εv mc 𝓔 h𝓔
    A V (fun Bc gw ↦ by
      rw [blockedOperatorC_chamber_sub_gradient L k (L * (L ^ m * chamberFlowSide L m T K k)) ρ
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ qc (inv_ne_zero hLk') Bc gw]
      exact Matrix.det_diagonal_inv_mul_mul_diagonal _ _)
    hE hζ hm hH hHb h2𝒮₀
    (fun t ht ↦ (isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_probe_le hρ.le
      hρ1 L hL hL1 k hk (L * (L ^ m * chamberFlowSide L m T K k)) hμ0 hqk0.ne' θ (ĉ c) hMc t
      ((h𝔦p t ht).trans (by linarith only [hcsε, hcs])) (by linarith only [h𝒮₀]) hSeam
      (hsm t ht)).2)
    hK hg1 hεB0 hϑ hϑh h𝔦 hcP hcε hd hz hψ hψ' hsmallB' hCr hCK' hcfl hg hs₂ hεB hwa hcκ0 hcκ
    hwt hVal hV hF hs₃ hcδ₁

end AbelianGauge
