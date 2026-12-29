/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistSupply
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistBridge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OperatorSymmetry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepChangeOfVariables
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection

/-!
# The terminal input at the antiperiodic seam at the printed formula of `𝒮`

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413) at the zero connection of the
antiperiodic fermions (l.948–949), carried on the periodic torus by the seam `A_χ` with
`α_χ = π/q` in every direction (l.6428–6431), with `𝒮 = C^F (24/γ^F)³` (l.17440): the seam is the
constant twist `π𝟙` minus a gradient, the blocked operator is gauge covariant, and the weighted
block majorant of its inverse does not see a unitary diagonal.

* `Matrix.blockMajorant_diagonal_mul_mul_diagonal`: unit-modulus diagonals on both sides leave the
  block majorant unchanged.
* `Matrix.det_diagonal_inv_mul_mul_diagonal`,
  `Matrix.blockMajorantNorm_inv_diagonal_inv_mul_mul_diagonal`: the determinant and the weighted
  block majorant norm of the inverse under `diag(c)⁻¹ M diag(c)`.
* `AbelianGauge.blockedOperatorC_chamber_sub_gradient`: the gauge covariance of the blocked operator
  at the chamber data.
* `AbelianGauge.exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`: the
  terminal input at the antiperiodic seam at the printed formula of `𝒮`.

## References

* QED3.tex 31a47c5: l.948–949, l.6428–6431, l.14732–14734, l.17409–17413, l.17440.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace Matrix

section UnitaryDiagonal

variable {Y ι m n : Type*}

/-- **Unit-modulus diagonals on both sides leave the block majorant unchanged**: if `‖d a‖ = 1`
and `‖e b‖ = 1` for every index, then `|diag(d) A diag(e)|(y, y') = |A|(y, y')`. -/
theorem blockMajorant_diagonal_mul_mul_diagonal [Fintype m] [Fintype n] [DecidableEq Y]
    [DecidableEq m] [DecidableEq n] (p : m → Y) (q : n → Y) (A : Matrix m n ℂ) {d : m → ℂ}
    {e : n → ℂ} (hd : ∀ a, ‖d a‖ = 1) (he : ∀ b, ‖e b‖ = 1) :
    blockMajorant p q (diagonal d * A * diagonal e) = blockMajorant p q A := by
  have h : ∀ a b, ‖(diagonal d * A * diagonal e) a b‖₊ = ‖A a b‖₊ := fun a b ↦ by
    have hd' : ‖d a‖₊ = 1 := NNReal.coe_injective (by rw [coe_nnnorm, hd a, NNReal.coe_one])
    have he' : ‖e b‖₊ = 1 := NNReal.coe_injective (by rw [coe_nnnorm, he b, NNReal.coe_one])
    rw [mul_diagonal, diagonal_mul, nnnorm_mul, nnnorm_mul, hd', he', one_mul, mul_one]
  funext y y'
  simp only [blockMajorant, h]

/-- **The determinant of a diagonal conjugate**: `det (diag(c)⁻¹ M diag(c)) = det M`. -/
theorem det_diagonal_inv_mul_mul_diagonal [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (c : ι → ℂˣ) :
    (diagonal (fun i ↦ (((c i)⁻¹ : ℂˣ) : ℂ)) * M * diagonal (fun i ↦ (c i : ℂ))).det =
      M.det := by
  have hc : diagonal (fun i ↦ (((c i)⁻¹ : ℂˣ) : ℂ)) * diagonal (fun i ↦ (c i : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp
  rw [det_mul, det_mul, mul_comm (diagonal fun i ↦ (((c i)⁻¹ : ℂˣ) : ℂ)).det M.det, mul_assoc,
    ← det_mul, hc, det_one, mul_one]

/-- **The weighted block majorant norm of the inverse of a unitary diagonal conjugate**: for
`‖c i‖ = 1`, `‖(diag(c)⁻¹ M diag(c))⁻¹‖_w = ‖M⁻¹‖_w` (the same block map on both sides). -/
theorem blockMajorantNorm_inv_diagonal_inv_mul_mul_diagonal [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y] (w : Y → Y → ℝ≥0) (p : ι → Y) (M : Matrix ι ι ℂ) (c : ι → ℂˣ)
    (hc : ∀ i, ‖((c i : ℂˣ) : ℂ)‖ = 1) :
    blockMajorantNorm w p p
        (diagonal (fun i ↦ (((c i)⁻¹ : ℂˣ) : ℂ)) * M * diagonal (fun i ↦ (c i : ℂ)))⁻¹ =
      blockMajorantNorm w p p M⁻¹ := by
  have h1 : diagonal (fun i ↦ (((c i)⁻¹ : ℂˣ) : ℂ)) * diagonal (fun i ↦ (c i : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp
  have h2 : diagonal (fun i ↦ (c i : ℂ)) * diagonal (fun i ↦ (((c i)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp
  have hc' : ∀ i, ‖(((c i)⁻¹ : ℂˣ) : ℂ)‖ = 1 := fun i ↦ by
    rw [Units.val_inv_eq_inv_val, norm_inv, hc i, inv_one]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv h1, inv_eq_left_inv h2,
    ← Matrix.mul_assoc]
  unfold blockMajorantNorm
  rw [blockMajorant_diagonal_mul_mul_diagonal p p M⁻¹ hc' hc]

end UnitaryDiagonal

end Matrix

namespace AbelianGauge

/-- **The gauge covariance of the blocked operator at the chamber data** (QED3.tex 31a47c5
l.10788–10792, the transport identity intertwines the Dirac operator and every average): on
`(ℤ/L^k N)³` with the blocks of side `L^k`, at the doubled Pauli spins, the weights
`(6, 6√2, 6√2, 6)` and every `ρ`, mesh `η ≠ 0`, penalty `b` and mass `μ`, for every real gauge
`ω`: `F(B - ∇ω) = diag(c)⁻¹ F(B) diag(c)` with `c(x) = e^{-iqω(x)}` (`blockedOperatorC_gauge`,
`chamberSitePhase_sub_gradient_eq`, `bondPhaseC_linkPhaseC_sub_gradient`). -/
theorem blockedOperatorC_chamber_sub_gradient (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    (ρ η b μ q : ℝ) (hη : η ≠ 0) (B : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ)
    (ω : (Fin 3 → ZMod (L ^ k * N)) → ℝ) :
    blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) η b μ
        (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        (chamberSitePhase L k q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) =
      diagonal (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          (((Circle.toUnits (Circle.exp (-(q * ω a.1.1))))⁻¹ : ℂˣ) : ℂ)) *
        blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) η b μ (linkPhaseC q B)
          (chamberSitePhase L k q B) *
        diagonal (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          ((Circle.toUnits (Circle.exp (-(q * ω a.1.1))) : ℂˣ) : ℂ)) := by
  rw [chamberSitePhase_sub_gradient_eq L k N q B ω]
  exact blockedOperatorC_gauge (ZMod.torusCast (L ^ k * N)) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N) η b μ sum_smul_bondDirection_standard
    (linkPhaseC q B) (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
    (chamberSitePhase L k q B) (fun x ↦ Circle.toUnits (Circle.exp (-(q * ω x))))
    (fun z ↦ Circle.toUnits (Circle.exp (-(q * ω (ZMod.torusCast (L ^ k * N)
      (blockCenter (L ^ k) (ZMod.torusLift z))))))) hη
    (bondPhaseC_linkPhaseC_sub_gradient q B ω)

/-- **The terminal input at the antiperiodic seam at the printed formula of `𝒮`** (QED3.tex
31a47c5 eq:interacting-terminal-input l.17409–17413 at the zero connection of the antiperiodic
fermions, l.948–949, carried by the seam l.6428–6431; `𝒮 = C^F (24/γ^F)³`, l.17440). WEAKER THAN
THE PRINT, said first: `C^F ≥ 1` and `0 < γ^F ≤ 1` are EXISTENTIAL (those of
`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`), not the calibrated `C^F` of
l.17382–17384; the entry `S_*` only; the character is the antiperiodic one, `α_χ = π/q` in every
direction (the print's), not a general real character as in
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`; the weight is `e^{(γ^F/2) d}`
of the periodic SUP distance `d` of the unit blocks (that statement has the `ℓ¹` distance at its
own `ϑ`). STRONGER in the order of constants: `C^F`, `γ^F` are chosen after `ρ` only, before `L`.
For `ρ > 0`: there are such `C^F`, `γ^F` with `1 ≤ 𝒮` such that for every `L ≥ 2`, level `k ≥ 1`,
coarse side `J`, mass `0 ≤ μ ≤ 1` and charge `q ≠ 0`, the blocked operator `F_k(A_χ)` of
`(ℤ/L^k J)³` (mesh `L^{-k}`, penalty `b_k ∈ [1/2, 1]`) is invertible and
`‖F_k(A_χ)⁻¹‖_{γ^F/2} ≤ C^F (24/γ^F)³`. Proof: `A_χ = π/(q L^k J) - ∇ω`
(`linkField_twist_add_seam_eq_sub_gradient`), the gauge covariance
(`blockedOperatorC_chamber_sub_gradient`), the constant connection is the twist `π𝟙`
(`chamberSitePhase_const_eq_twistBlockPhase`), and the twist supply at `[b₋, b₊] = [1/2, 1]`. -/
theorem exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L], 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (J : ℕ) [NeZero J] (μ : ℝ), 0 ≤ μ →
      μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * J)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q))).det ∧
      (blockMajorantNorm (expWeight (γF / 2) fun y y' : Fin 3 → ZMod J ↦
          (ZMod.torusSupDist y y' : ℝ))
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * J)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q)))⁻¹ : ℝ) ≤
        responseScaleConst CF γF := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le (s := Fin 2 ⊕ Fin 2)
      isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul
      sum_smul_bondDirection_standard hρ standardWeights_pos (bl := 1 / 2) (bu := 1)
      (by norm_num)
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hL k hk J _ μ hμ hμ1 q hq ↦ ?_⟩
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_of_lt hL
  have hb1 : 1 / 2 ≤ blockPenaltyCoeff L k := by
    have h := sub_le_blockPenaltyCoeff hL1 hk
    have hinv : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL2
    rw [inv_eq_one_div] at h
    linarith
  have hT' := hT L k J (ZMod.torusCast (L ^ k * J)) (fun ν ↦ ZMod.torusCast_single _ ν) μ
    (blockPenaltyCoeff L k) hμ hμ1 hb1 (blockPenaltyCoeff_le_one hL1 hk) (fun _ ↦ Real.pi)
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have hseam : chamberSeamField (L ^ k * J) (fun _ ↦ Real.pi / q) =
      (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * J)) (Fin 3) ↦
        ((Real.pi / (q * ((L ^ k * J : ℕ) : ℝ)) : ℝ) : ℂ)) - fun l ↦
        (gradient (Pi.single · 1) (fun y : Fin 3 → ZMod (L ^ k * J) ↦
          Real.pi / q * ∑ μ, ((y μ).val : ℝ) / ((L ^ k * J : ℕ) : ℝ)) l : ℂ) := by
    have h := linkField_twist_add_seam_eq_sub_gradient (T := L ^ k * J) hq (fun _ ↦ 0)
    simp only [zero_div, zero_add] at h
    exact h
  have hz : linkPhaseC q (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * J)) (Fin 3) ↦
        ((Real.pi / (q * ((L ^ k * J : ℕ) : ℝ)) : ℝ) : ℂ)) =
      constantLinkC (X := Fin 3 → ZMod (L ^ k * J))
        fun _ ↦ ((Real.pi : ℝ) : ℂ) / ((L ^ k * J : ℕ) : ℂ) := by
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
    have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have hN' : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
    funext c
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective c
    rw [linkPhaseC_linkEquiv, constantLinkC_linkEquiv]
    congr 1
    push_cast
    field_simp
  have hph : chamberSitePhase L k q (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * J)) (Fin 3) ↦
        ((Real.pi / (q * ((L ^ k * J : ℕ) : ℝ)) : ℝ) : ℂ)) =
      twistBlockPhase L k J (fun _ ↦ ((Real.pi : ℝ) : ℂ)) :=
    chamberSitePhase_const_eq_twistBlockPhase L k J hq (fun _ ↦ Real.pi)
  rw [hseam, blockedOperatorC_chamber_sub_gradient L k J ρ _ _ μ q hη, hz, hph]
  refine ⟨?_, ?_⟩
  · rw [det_diagonal_inv_mul_mul_diagonal]
    exact hT'.1
  · rw [blockMajorantNorm_inv_diagonal_inv_mul_mul_diagonal]
    · exact hT'.2
    · intro i
      simp only [Circle.toUnits_apply, Units.val_mk0, Circle.norm_coe]

end AbelianGauge
