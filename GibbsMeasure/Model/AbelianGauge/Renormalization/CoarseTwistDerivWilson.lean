/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv

/-!
# The coarse twist bound at every Wilson parameter

QED3.tex 31a47c5 `prop:term-block-twist` (l.14731–14794), the coarse bound
`|log (det D_k(c_θ) / det D_k(0))| ≤ C_D ℓ² e^{-c_τ ℓ}`, at the source's chamber data with the
Wilson parameter `ρ` a binder, `0 < ρ ≤ 1` (the RG sections have `0 < ρ < 1`, l.10244; the
continuum theorem fixes `ρ = 1/2`, l.949–950). The statement at `ρ = 1/2`
(`AffineSignedPerm.abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput`) uses the value `1/2`
only through the photon hop rows `(6/2)(|ρ| + 1) = 9/2`; at every `0 < ρ ≤ 1` they are at most
`6`, and the smallness conditions and `e^{c_τ} h ≤ 8` hold at `h = 6` with the printed `c_τ`
(l.17677). The constants `c_τ`, `C_K'`, `g₁`, `C_D` of the conclusion do not involve `ρ`: they are
those of the statement at `ρ = 1/2`, which is the instance `ρ = 1/2` (an example below).

* `AffineSignedPerm.abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput_wilson`.

## References

* QED3.tex 31a47c5: l.949–950, l.10244, l.14731–14794, l.17409–17413, l.17677–17678.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

section Source

variable {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J)))

/-- BASE POINT and WEAKER THAN THE PRINT, said first: as in
`abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput` but the restriction `ρ = 1/2` (the
periodic base point `0`, the print's `D_k` being antiperiodic; NOT the source statement: the
terminal input `hS`, eq:interacting-terminal-input with the calibration of `C^F`, `γ^F`, is a
hypothesis).
**`prop:term-block-twist`, the coarse twist bound, at the source's chamber data and every Wilson
parameter `0 < ρ ≤ 1`, as a reduction to the terminal input at the real twists** (QED3.tex
31a47c5 l.14742–14794; the RG sections have `0 < ρ < 1`, l.10244): Pauli spins doubled, the
standard weights `(6, 6√2, 6√2, 6)`, odd `L > 1`, `k ≥ 1`, the running penalty, mesh `L⁻ᵏ`,
`0 < μ₋ ≤ μ ≤ 1`, `0 < γ^F ≤ 1`, `𝒮 = C^F (24/γ^F)³ ≥ 1`, at the printed `c_τ`, `C_K'`, `g₁`, `C_D`
(l.17677–17678, l.14721–14725, l.14794), which do not involve `ρ`: if the physical fine propagator
satisfies eq:interacting-terminal-input at every real twist, then for real `θ`,
`|log (det D_k(c_θ) / det D_k(0))| ≤ C_D J² e^{-c_τ J}`. GENERALISATION: every `0 < ρ ≤ 1`; the
proof is that of the statement at `ρ = 1/2` with the photon hop rows `(6/2)(|ρ| + 1) ≤ 6` in place
of `9/2`: at `h = 6` the smallness conditions hold at the printed `c_τ`
(`c_τ (2·6 + 6) ≤ (18/48) μ₋ ≤ μ/2`) and `e^{c_τ} · 6 ≤ (1 + 2c_τ) · 6 ≤ 8`. -/
theorem abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput_wilson {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hL : 1 < L) (hLodd : Odd L)
    (hk : 1 ≤ k) (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ μm : ℝ} (hμm : 0 < μm)
    (hμmμ : μm ≤ μ) (hμ1 : μ ≤ 1) {CF γF : ℝ} (hγF : 0 < γF) (hγF1 : γF ≤ 1)
    (h𝒮 : 1 ≤ responseScaleConst CF γF)
    (hS : ∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod J), blockMajorant
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ (torusBlockIndex (L ^ k) J)
        ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
        CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ))))
    (θ : Fin 3 → ℝ) :
    |Real.log ((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ (fun i ↦ (θ i : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ 0).det.re)| ≤
      twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) (enlargedDerivConst (responseScaleConst CF γF))
        (enlargedRadiusConst μm (responseScaleConst CF γF)) * (J : ℝ) ^ 2 *
        Real.exp (-(enlargedRadiusConst μm (responseScaleConst CF γF) * J)) := by
  have h𝒮0 : 0 < responseScaleConst CF γF := by linarith
  obtain ⟨hcτ0, hcτ8, hcτμ, hcτ𝒮⟩ := enlargedRadiusConst_bounds hμm h𝒮0
  have hμ : 0 < μ := hμm.trans_le hμmμ
  have hCF : 0 ≤ CF := by
    have h24 : (0 : ℝ) < (24 / γF) ^ 3 := by positivity
    rw [responseScaleConst] at h𝒮0
    exact (pos_of_mul_pos_left h𝒮0 h24.le).le
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hinv : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hinv1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
  have hpow1 : ((L : ℝ)⁻¹) ^ k < 1 := pow_lt_one₀ hinv.le hinv1 (by omega)
  have hpow0 : 0 ≤ ((L : ℝ)⁻¹) ^ k := pow_nonneg hinv.le k
  have hpow : ((L : ℝ)⁻¹) ^ k ≤ (L : ℝ)⁻¹ := pow_le_of_le_one hinv.le hinv1.le (by omega)
  have hb0 : 0 ≤ (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) :=
    div_nonneg (by linarith) (by linarith)
  have hb1 : (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hbm : 1 - (L : ℝ)⁻¹ ≤ (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < L) k
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos (by omega : 0 < L) k).ne'
  have hΓh : ∀ ν, (fromBlocks (pauli ν) 0 0 (-pauli ν)).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have h6 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3)| = 6 := by
    norm_num [Fin.last]
  have hw3 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3)| / 2 * (|ρ| + 1) ≤ 6 := by
    rw [h6, abs_of_pos hρ]
    linarith
  have hhop : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) α α'‖ ≤ 6 :=
    fun r α ↦ (sum_norm_bondHopping_last_le_of_rows
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ _ r α).trans hw3
  have hhop' : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping (fun ν ↦ -(fromBlocks (pauli ν) 0 0 (-pauli ν))ᵀ)
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) α α'‖ ≤ 6 :=
    fun r α ↦ (sum_norm_bondHopping_last_le_of_rows
      (fun μ a ↦ (sum_norm_neg_transpose_fromBlocks_pauli_apply μ a).le) _ _ r α).trans hw3
  have hH : √((6 : ℝ) * 6) = 6 := Real.sqrt_mul_self (by norm_num)
  obtain ⟨hsR, hsm, hph⟩ := twistSmallness_of_le (M := ((L ^ k : ℕ) : ℝ))
    (H := √((6 : ℝ) * 6)) hLk1 hb0 hb1 (Real.sqrt_nonneg _) hμ hcτ0 hcτ8
    (by rw [hH]; nlinarith)
  have hg1 : ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k))⁻¹ + 4 / μ ≤
      (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_le_add (inv_anti₀ (by linarith) hbm) (div_le_div_of_nonneg_left (by norm_num) hμm hμmμ)
  have hexp8 : Real.exp (enlargedRadiusConst μm (responseScaleConst CF γF)) * 6 ≤ 8 := by
    have h := Real.abs_exp_sub_one_le (x := enlargedRadiusConst μm (responseScaleConst CF γF))
      (by rw [abs_of_pos hcτ0]; linarith)
    rw [abs_of_pos hcτ0] at h
    have h' := le_abs_self (Real.exp (enlargedRadiusConst μm (responseScaleConst CF γF)) - 1)
    nlinarith
  have hF₀ : ∀ θ' : Fin 3 → ℝ, IsUnit (blockedOperatorC p
      (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
      ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹
      ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
      (constantLinkC fun ν ↦ (θ' ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
      (twistBlockPhase L k J fun ν ↦ (θ' ν : ℂ))).det := fun θ' ↦
    isUnit_det_blockedOperatorC_twist p _ _ _ _ _ μ hΓh hρ.le
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard (inv_pos.2 hLk) hb0
      hLodd (θ := fun ν ↦ (θ' ν : ℂ)) (t := 0) (fun ν ↦ by simp) (by norm_num) (by norm_num)
      hhop hhop' (by simpa using hμ)
  have hS₀ : ∀ θ' : Fin 3 → ℝ, (blockMajorantNorm
      (expWeight (γF / 2) fun y y' : Fin 3 → ZMod J ↦ (ZMod.torusSupDist y y' : ℝ))
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ (torusBlockIndex (L ^ k) J)
        ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (constantLinkC fun ν ↦ (θ' ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ' ν : ℂ)))⁻¹ : ℝ) ≤ responseScaleConst CF γF :=
    fun θ' ↦ blockMajorantNorm_le_responseScaleConst hγF (by linarith) hCF (hS θ')
  have hw1 : ∀ y y' : Fin 3 → ZMod J,
      1 ≤ expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
    fun y y' ↦ one_le_expWeight (by positivity) (Nat.cast_nonneg _)
  have hwd : ∀ y : Fin 3 → ZMod J,
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, ZMod.torusSupDist_self]
    simp
  have hwm : ∀ i j l : Fin 3 → ZMod J,
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) i l ≤
        expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) i j *
          expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) j l :=
    expWeight_le_mul (by positivity) fun x y z ↦ by
      exact_mod_cast ZMod.torusSupDist_triangle x y z
  have hwn : ∀ z z' : Fin 3 → ZMod J, (∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1) →
      (expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) z z' : ℝ) ≤
        Real.exp 1 := fun z z' h ↦ by
    rw [coe_expWeight]
    refine Real.exp_le_exp.2 ?_
    have h1 : (ZMod.torusSupDist z z' : ℝ) ≤ 1 := by
      exact_mod_cast torusSupDist_le_one_of_faceNeighbour h
    have h0 : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
    nlinarith
  refine abs_log_det_twistCoarseOperatorC_div_le_twistDetConst p isHermitian_pauli
    pauli_mul_add_pauli_mul sum_smul_bondDirection_standard hρ standardWeights_pos hL
    hLodd hk hp hμ hμ1 (Fintype.card_fin 2) hcτ0 (by norm_num) (by norm_num) hhop hhop' hsR hsm
    hph hg1 (fun ν θ' hθ' ↦ ?_) θ
  exact norm_deriv_twistCoarseOperatorC_le p _ _ _ _ μ sum_smul_bondDirection_standard hb0 hb1
    hLodd (nbr := fun z z' ↦ ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1)
    (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
    card_filter_faceNeighbour_le' hw1 hwd hwm hwn (by norm_num) hhop hcτ0 (by linarith) hexp8 h𝒮
    hcτ𝒮 hF₀ hS₀ (by simp) ν fun μ' ↦ (hθ' μ').le

end Source

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement at every Wilson
-- parameter `0 < ρ ≤ 1`.
example : type_of% @abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput := by
  intro _ _ _ _ _ p hL hLodd hk hp _ _ hμm hμmμ hμ1 _ _ hγF hγF1 h𝒮 hS θ
  exact abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput_wilson p (by norm_num)
    (by norm_num) hL hLodd hk hp hμm hμmμ hμ1 hγF hγF1 h𝒮 hS θ

end AffineSignedPerm
