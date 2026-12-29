/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamCovariance
public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourLocality

/-!
# The enlarged and the coarse inverse at a complex reference of several marks

QED3.tex 31a47c5 eq:interacting-enlarged-inverse (l.17686–17696) and
eq:interacting-complex-covariance (l.17807–17824) at the reference `𝒞 + c_θ + A_χ` of
prop:interacting-factor (l.18077–18101, proof l.18110–18112), for a COMPLEX insertion `𝒞` with
`‖𝒞‖_∞ ≤ M`. The marked field `𝒞(t) = ∑_c t_c ĉ_c` of the polydisc (l.17926–17935) is of that
form; an insertion `t ĉ` with `ĉ` real and `|ĉ| ≤ M'` is the case `M = ‖t‖ M'`.

* `AbelianGauge.isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput`: `F_k(𝒞 + A_χ)`
  is invertible with `‖F⁻¹‖ ≤ 2𝒮` (REDUCTION on the terminal input at the seam).
* `AbelianGauge.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_insertion_le`:
  the same at `𝒞 + θ/(qT) + A_χ` from the terminal input at the shifted seam (REDUCTION).
* `AbelianGauge.isUnit_det_and_l2_opNorm_inv_coarseOperatorC_twist_seam_insertion_le`: the coarse
  operator there is invertible with `‖D_k⁻¹‖ ≤ b⁻¹ + 4/μ` (REDUCTION).

## References

* QED3.tex 31a47c5: l.17409–17413, l.17686–17699, l.17807–17824, l.17926–17935,
  l.18077–18112.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **The fine block operator stays invertible at a complex insertion: a REDUCTION on the
terminal input at the seam** (QED3.tex 31a47c5 eq:interacting-enlarged-inverse l.17687–17699 at
`A = A_χ`, `A_1 = 𝒞`). PREMISE, named first: `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of
weight one (eq:interacting-terminal-input l.17409–17413); the invertibility of `F_k(A_χ)` is
discharged (`isUnit_det_chamberOperators_of_im_eq_zero`). WEAKER than the print, said first: the
norm of weight one, not the weight `e^{γ^F d/2}` of l.17688; the base is the seam. At the chamber
data of the stop level (`0 ≤ ρ ≤ 1`, odd `L > 1`, `k ≥ 1`, `μ > 0`, any charge and real
character), for a COMPLEX bond field `𝒞` with `‖𝒞‖ ≤ M`, `𝔦 = L^k |q| M ≤ 1/4` and
`146 𝔦 𝒮 ≤ 1/2`: `F_k(𝒞 + A_χ)` is invertible and `‖F_k(𝒞 + A_χ)⁻¹‖ ≤ 2𝒮`. Proof: the Neumann
enlargement along `u ↦ u 𝒞 + A_χ`, `u ∈ [0, 1]`
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment`); the phase direction
`τ_k 𝒞` of a complex field is bounded by `(3/2) L^k M`
(`norm_complexExtend_nestedContourSumₗ_le_of_block`). -/
theorem isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N' : ℕ)
    [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {M : ℝ} (hM : ∀ l, ‖C l‖ ≤ M) (h𝔦 : (L : ℝ) ^ k * |q| * M ≤ 1 / 4) {𝒮 : ℝ}
    (h𝒮 : 0 ≤ 𝒮)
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
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮 ≤ 1 / 2) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (C + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (C + chamberSeamField (L ^ k * N') αχ))).det ∧
    (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (C + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (C + chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 2 * 𝒮 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1.le
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, 0⟩)
  have hε : 0 ≤ ((L : ℝ) ^ k * |q| * M) := by positivity
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hηε : ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M) = |q| * M := by
    push_cast
    field_simp
  have hqtM : |q| * M ≤ 1 / 4 :=
    calc |q| * M ≤ (L : ℝ) ^ k * (|q| * M) :=
          le_mul_of_one_le_left (by positivity) hLk1
      _ = ((L : ℝ) ^ k * |q| * M) := by ring
      _ ≤ 1 / 4 := h𝔦
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1 hk
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k := hbm0.trans_le hbm
  have hAim : ∀ l, (chamberSeamField (L ^ k * N') αχ l).im = 0 := fun l ↦ by
    simp only [chamberSeamField, Complex.ofReal_im]
  have hF := (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL k hk
    (N' := N') rfl hμ q _ hAim).1
  have him : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ l,
      |q * (((u : ℂ) • C + chamberSeamField (L ^ k * N') αχ) l).im| ≤ |q| * M := by
    intro u hu l
    have hA0 := hAim l
    have e : (((u : ℂ) • C + chamberSeamField (L ^ k * N') αχ) l).im = u * (C l).im := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, hA0, add_zero,
        Complex.im_ofReal_mul]
    rw [e, abs_mul, abs_mul, abs_of_nonneg hu.1]
    calc |q| * (u * |(C l).im|) ≤ |q| * (1 * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hu.2 ((Complex.abs_im_le_norm _).trans (hM l))
            (abs_nonneg _) zero_le_one) (abs_nonneg _)
      _ = |q| * M := by ring
  have hcb : ∀ b, ‖Complex.I * q * C (LatticeLink.equivCubicalCell.symm b)‖ ≤ |q| * M :=
    fun b ↦ by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  have hcε : ∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * N'))
      (fun b ↦ Complex.I * q * C (LatticeLink.equivCubicalCell.symm b)) x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M) := fun x ↦ by
    rw [hηε]
    unfold bondChargeC
    split_ifs with h1 h2
    · exact hcb _
    · rw [norm_neg]
      exact hcb _
    · exact absurd rfl h1
  have hhop : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a',
      ‖bondHopping chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) a a'‖ ≤
        3 * (ρ + 1) := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hθh : Real.exp (1 / 4) * (3 * (ρ + 1)) ≤ 8 := by
    have h43 := exp_one_div_four_le
    nlinarith [mul_nonneg (sub_nonneg.2 h43) (by linarith : (0 : ℝ) ≤ 3 * (ρ + 1))]
  have hψb : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖(chamberSitePhase L k q ((u : ℂ) • C + chamberSeamField (L ^ k * N') αχ) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) ∧
      ‖(((chamberSitePhase L k q ((u : ℂ) • C + chamberSeamField (L ^ k * N') αχ) x)⁻¹ : ℂˣ) :
          ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) := by
    intro u hu x
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        hLo hε
      (fun b ↦ ((u : ℂ) • C + chamberSeamField (L ^ k * N') αχ)
          (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him u hu _).trans (le_of_eq ?_)
        field_simp) (x, 1)
    refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  have hd : ∀ x : Fin 3 → ZMod (L ^ k * N'), ((L ^ k : ℕ) : ℝ)⁻¹ * ‖Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) := by
    intro x
    have key : ‖nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * ((L : ℝ) ^ k * M) := by
      rw [nestedPhaseMap_apply]
      refine (norm_complexExtend_nestedContourSumₗ_le_of_block (ZMod.torusCast (L ^ k * N'))
        hLo k (ZMod.torusLift x)
        (A := latticeLinkField fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) hM0
        fun z ν _ ↦ hM _).trans ?_
      rw [Fintype.card_fin]
      push_cast
      nlinarith
    have h1 : ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * ((L : ℝ) ^ k * |q| * M) := by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact (mul_le_mul_of_nonneg_left key (abs_nonneg _)).trans_eq (by ring)
    calc _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (3 / 2 * ((L : ℝ) ^ k * |q| * M)) :=
          mul_le_mul_of_nonneg_left h1 hη.le
      _ = 3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) := by ring
  have hsm' : 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) * 𝒮 ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsmall hη.le
    calc 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) * 𝒮 =
          ((L ^ k : ℕ) : ℝ)⁻¹ * (146 * ((L : ℝ) ^ k * |q| * M) * 𝒮) := by ring
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (1 / 2) := h1
      _ = ((L ^ k : ℕ) : ℝ)⁻¹ / 2 := by ring
  have key := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment
    (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μ sum_smul_bondDirection_standard hη hb.le hb1
    (nbr := fun z z' : Fin 3 → ZMod N' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le card_filter_faceNeighbour_le' (ω := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by rw [NNReal.coe_one]; exact Real.one_le_exp zero_le_one)
    (z := linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
    (c := fun b ↦ Complex.I * q * C (LatticeLink.equivCubicalCell.symm b))
    (εc := ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) (mul_nonneg hη.le hε)
    (Real.exp_pos _).le (by positivity) hθh h𝔦 hcε hhop
    (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ))
    (U := fun r x ↦ Units.mk0 (Complex.exp (r * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1)))) (Complex.exp_ne_zero _))
    (fun x ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1))
    (fun _ _ ↦ rfl) hd
    (fun u hu x _ ↦ by
      rw [← linkPhaseC_smul_add q C (chamberSeamField (L ^ k * N') αχ) (u : ℂ)]
      unfold bondPhaseC
      split_ifs
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqtM)).1
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqtM)).2
      · rw [norm_one]
        exact Real.one_le_exp (by norm_num))
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q C (chamberSeamField (L ^ k * N') αχ) (u : ℂ)]
      exact (hψb u hu x).1)
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q C (chamberSeamField (L ^ k * N') αχ) (u : ℂ)]
      exact (hψb u hu x).2)
    h𝒮 hF hS hsm' (T := 1) ⟨zero_le_one, le_rfl⟩
  have e1 :
      (fun l ↦ linkPhaseC q (chamberSeamField (L ^ k * N') αχ) l * Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * C (LatticeLink.equivCubicalCell.symm l)))) =
        linkPhaseC q (C + chamberSeamField (L ^ k * N') αχ) := by
    rw [Complex.ofReal_one, ← linkPhaseC_smul_add q C (chamberSeamField (L ^ k * N') αχ) 1,
      one_smul]
  have e2 :
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ) * fun x ↦ Units.mk0
      (Complex.exp
      (((1 : ℝ) : ℂ) *
      (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _)) = chamberSitePhase L k q
            (C + chamberSeamField (L ^ k * N') αχ) := by
    rw [Complex.ofReal_one, ← chamberSitePhase_smul_add L k q C
        (chamberSeamField (L ^ k * N') αχ) 1, one_smul]
  rw [e1, e2] at key
  exact key

/-- **eq:interacting-enlarged-inverse at a complex reference `𝒞 + c_θ + A_χ`: a REDUCTION on the
terminal input at the shifted seam** (QED3.tex 31a47c5 l.17686–17696 at `A = c_θ + A_χ`,
`A_1 = 𝒞`). PREMISE, named first: `‖F_k(A_{χ'})⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one at
the seam of the character `χ'_ν = (θ_ν + π)/q` (eq:interacting-terminal-input l.17409–17413; at
every real character by `exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`).
WEAKER than the print, said first: the norm of weight one, not the weight `e^{γ^F d/2}` of
l.17688; the bound `2𝒮` at the given `𝒮`. At the chamber data of the stop level, a real twist
`θ`, a COMPLEX bond field `𝒞` with `‖𝒞‖ ≤ M`, `𝔦 = L^k |q| M ≤ 1/4` and `146 𝔦 𝒮 ≤ 1/2`:
`F_k(𝒞 + θ/(qT) + A_χ)` at the antiperiodic seam `α_χ = π/q` is invertible and
`‖F_k(𝒞 + θ/(qT) + A_χ)⁻¹‖ ≤ 2𝒮`. Proof: the fine gauge `θ/(qT) + A_χ = A_{χ'} - ∇ω`
(`linkField_twist_add_chamberSeamField_eq_sub_gradient`), the enlargement at `A_{χ'}`
(`isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput`), the gauge covariance
(`blockedOperatorC_chamber_sub_gradient`) and the determinant and the norm of a unitary diagonal
conjugate. -/
theorem isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_insertion_le {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) {q : ℝ}
    (hq : q ≠ 0) (θ : Fin 3 → ℝ) (C : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {M : ℝ} (hM : ∀ l, ‖C l‖ ≤ M) (h𝔦 : (L : ℝ) ^ k * |q| * M ≤ 1 / 4) {𝒮 : ℝ}
    (h𝒮 : 0 ≤ 𝒮)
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
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮 ≤ 1 / 2) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (C +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
        (chamberSitePhase L k q (C +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))).det ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (C +
            ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
              chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
          (chamberSitePhase L k q (C +
            ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
              chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))))⁻¹ : ℝ) ≤ 2 * 𝒮 := by
  have hα : ∀ ν, (fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)
      (Set.powersetCard.ofCard (Finset.card_singleton ν)) = (θ ν + Real.pi) / q := fun ν ↦ by
    change (θ (Set.powersetCard.ofSingleton.symm (Set.powersetCard.ofSingleton ν)) +
      Real.pi) / q = _
    rw [Equiv.symm_apply_apply]
  have hA := linkField_twist_add_chamberSeamField_eq_sub_gradient (T := L ^ k * N')
    (α := fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q) hq θ hα
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_pos (NeZero.pos L) k).ne')
  obtain ⟨hU, hB⟩ := isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput hρ hρ1 L hLo
    hL k hk N' hμ q _ C hM h𝔦 h𝒮 hS hsmall
  have hc : ∀ (f : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) → ℝ)
      (a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)),
      ‖((Circle.toUnits (Circle.exp (f a)) : ℂˣ) : ℂ)‖ = 1 := fun f a ↦ by
    simp only [Circle.toUnits_apply, Units.val_mk0, Circle.norm_coe]
  rw [hA, ← add_sub_assoc]
  simp only [siteCast_rfl] at hU hB ⊢
  rw [blockedOperatorC_chamber_sub_gradient L k N' ρ ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
    μ q hη]
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_diagonal_inv_mul_mul_diagonal]
    exact hU
  · rw [Matrix.blockMajorantNorm_inv_diagonal_inv_mul_mul_diagonal _ _ _ _ (hc _)]
    exact hB

/-- **eq:interacting-complex-covariance at a complex reference `𝒞 + c_θ + A_χ`: a REDUCTION on
the terminal input at the shifted seam** (QED3.tex 31a47c5 l.17807–17824 at
`A_r = c_θ + A_χ + Re 𝒞`, `A_1 = i Im 𝒞`; l.18110–18112). PREMISE, named first:
`‖F_k(A_{χ'})⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one at the seam of the character
`χ'_ν = (θ_ν + π)/q` (eq:interacting-terminal-input l.17409–17413). WEAKER than the print, said
first: the smallness is asked as `12 𝔦 ≤ 1` and `24 𝔦 ≤ μ` with `𝔦 = L^k |q| M` (the print's
`e_*|A_1|_∞ ≤ μ_*/24`, l.17810, with `μ_* ≤ 1`). At the chamber data of the stop level, a real
twist `θ`, a COMPLEX bond field `𝒞` with `‖𝒞‖ ≤ M`, those bounds and `146 𝔦 𝒮 ≤ 1/2`: the coarse
operator `D_k(𝒞 + θ/(qT) + A_χ)` is invertible and `‖D_k⁻¹‖ ≤ b⁻¹ + 4/μ` (`L²` operator norm),
at most the print's `g_1 = b_-⁻¹ + 4/μ_-` for `b ≥ b_-`, `μ ≥ μ_-`. Proof: the fine block operator
is invertible (`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_insertion_le`);
the fine operators at the link field and at the circle field of its real part differ by at most
`L^k (e^{|q| M} - 1) · 3(ρ + 1) ≤ 12 𝔦 ≤ μ/2` (`l2_opNorm_fineOperatorC_sub_le`); the averaging
phases have modulus at most `e^{3𝔦/2}` with `e^{3𝔦} ≤ 2` (`norm_expPhaseC_nestedPhaseMap_le`); then
`inv_coarseOperatorC_and_l2_opNorm_le`. -/
theorem isUnit_det_and_l2_opNorm_inv_coarseOperatorC_twist_seam_insertion_le {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) {q : ℝ}
    (hq : q ≠ 0) (θ : Fin 3 → ℝ) (C : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {M : ℝ} (hM : ∀ l, ‖C l‖ ≤ M) (h𝔦 : 12 * ((L : ℝ) ^ k * |q| * M) ≤ 1)
    (h𝔦μ : 24 * ((L : ℝ) ^ k * |q| * M) ≤ μ) {𝒮 : ℝ} (h𝒮 : 0 ≤ 𝒮)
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
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮 ≤ 1 / 2) :
    IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (C +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
        (chamberSitePhase L k q (C +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))).det ∧
      ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (C +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
        (chamberSitePhase L k q (C +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))))⁻¹‖ ≤
        (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / μ := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1.le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, 0⟩)
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * M := by positivity
  have hη0 : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1 hk
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k := hbm0.trans_le hbm
  obtain ⟨hF, -⟩ := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_insertion_le
    hρ hρ1 L hLo hL k hk N' hμ hq θ C hM (by linarith) h𝒮 hS hsmall
  set B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ := C +
    ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q) with hB
  have him : ∀ l, |q * (B l).im| ≤ |q| * M := fun l ↦ by
    have e : (B l).im = (C l).im := by
      simp only [hB, Pi.add_apply, chamberSeamField, Complex.add_im, Complex.ofReal_im,
        add_zero]
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hM l)) (abs_nonneg _)
  have hψ : ∀ x, ‖(chamberSitePhase L k q B x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) ∧
      ‖(((chamberSitePhase L k q B x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) := fun x ↦ by
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
      hLo h𝔦0 (fun b ↦ B (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him _).trans (le_of_eq ?_)
        field_simp) (x, 1)
    refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  let u : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → Circle :=
    fun l ↦ Circle.exp (q * (B (LatticeLink.equivCubicalCell.symm l)).re)
  have key : ∀ l, ‖linkPhaseC q B l - (u l : ℂ)‖ ≤ Real.exp (|q| * M) - 1 ∧
      ‖(linkPhaseC q B l)⁻¹ - (u l : ℂ)⁻¹‖ ≤ Real.exp (|q| * M) - 1 := fun l ↦ by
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
        Real.exp (|q| * M) - 1 := by
      rw [Complex.im_ofReal_mul]
      exact sub_le_sub_right (Real.exp_le_exp.2 (him _)) _
    rw [e1, e2]
    exact ⟨(Complex.norm_exp_mul_I_sub_exp_re_mul_I_le _).trans him',
      (Complex.norm_inv_exp_mul_I_sub_inv_exp_re_mul_I_le _).trans him'⟩
  have hx0 : 0 ≤ |q| * M := by positivity
  have hε : 0 ≤ Real.exp (|q| * M) - 1 := sub_nonneg.2 (Real.one_le_exp hx0)
  have hz : ∀ x, ‖bondPhaseC (ZMod.torusCast (L ^ k * N')) (linkPhaseC q B) x (Fin.last 3) -
      bondPhaseC (ZMod.torusCast (L ^ k * N')) (fun l ↦ (u l : ℂ)) x (Fin.last 3)‖ ≤
        Real.exp (|q| * M) - 1 := fun x ↦
    norm_bondPhaseC_sub_le _ hε key x _
  have hz' : ∀ x, ‖bondPhaseC (ZMod.torusCast (L ^ k * N')) (linkPhaseC q B)⁻¹ x (Fin.last 3) -
      bondPhaseC (ZMod.torusCast (L ^ k * N')) (fun l ↦ (u l : ℂ))⁻¹ x (Fin.last 3)‖ ≤
        Real.exp (|q| * M) - 1 := fun x ↦
    norm_bondPhaseC_sub_le _ hε (fun l ↦ ⟨(key l).2, by
      simpa only [Pi.inv_apply, inv_inv] using (key l).1⟩) x _
  have hh : (0 : ℝ) ≤ 3 * (ρ + 1) := by linarith
  have hhop : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a',
      ‖bondHopping chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) a a'‖ ≤
        3 * (ρ + 1) := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hhop' : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a',
      ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r
        (Fin.last 3) a a'‖ ≤ 3 * (ρ + 1) := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := fun ν ↦ -(chamberGamma ν)ᵀ)
      (fun μ a ↦ (sum_norm_neg_transpose_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans
      (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hx1 : |q| * M ≤ 1 := by
    have h1 : |q| * M ≤ (L : ℝ) ^ k * |q| * M :=
      calc |q| * M = 1 * (|q| * M) := (one_mul _).symm
        _ ≤ (L : ℝ) ^ k * (|q| * M) := mul_le_mul_of_nonneg_right hLk1 hx0
        _ = (L : ℝ) ^ k * |q| * M := by ring
    linarith
  have hε2 : Real.exp (|q| * M) - 1 ≤ 2 * (|q| * M) := by
    have h := Real.abs_exp_sub_one_le (x := |q| * M) (by rw [abs_of_nonneg hx0]; exact hx1)
    rw [abs_of_nonneg hx0] at h
    exact (le_abs_self _).trans h
  have hfin : ((L ^ k : ℕ) : ℝ)⁻¹⁻¹ * √((Real.exp (|q| * M) - 1) * (3 * (ρ + 1)) *
      ((Real.exp (|q| * M) - 1) * (3 * (ρ + 1)))) ≤ μ / 2 := by
    rw [Real.sqrt_mul_self (mul_nonneg hε hh), inv_inv]
    calc ((L ^ k : ℕ) : ℝ) * ((Real.exp (|q| * M) - 1) * (3 * (ρ + 1)))
        ≤ ((L ^ k : ℕ) : ℝ) * ((2 * (|q| * M)) * 6) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hε2 (by linarith) hh (by positivity))
            (Nat.cast_nonneg _)
      _ = 12 * ((L : ℝ) ^ k * |q| * M) := by push_cast; ring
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
  have hc : Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) *
      Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) ≤ 2 := by
    rw [← Real.exp_add]
    calc Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2 +
          3 * ((L : ℝ) ^ k * |q| * M) / 2) ≤ Real.exp (1 / 4) :=
          Real.exp_le_exp.2 (by linarith)
      _ ≤ 4 / 3 := exp_one_div_four_le
      _ ≤ 2 := by norm_num
  refine ⟨h1, h3.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hμ.le))⟩
  linarith [hc]

end AbelianGauge
