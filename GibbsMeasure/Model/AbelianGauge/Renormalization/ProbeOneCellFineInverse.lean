/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellInsertion

/-!
# The fine block operator of the one-cell probe is invertible on the printed disc

The first premise of the one-cell free logarithm (QED3.tex 31a47c5 prop:interacting-one-cell,
proof l.18220–18222, "the real covariance"): along the probe `t ĉ_c` the fine block operator
`F_*(c_θ + t ĉ_c)` stays invertible, so that `D_*(c_θ + t ĉ_c)` and its entries are analytic
(l.17697–17699). The print gets it from the enlarged inverse (eq:interacting-enlarged-inverse,
l.17687–17699): along a segment from a real field the Neumann series in the majorant norm keeps
`‖S_*‖_{γ^F/2} ≤ 2𝒮`. Here it is
`AffineSignedPerm.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment` along
`u ↦ u t ĉ + A_χ`, with the data of `insertionBounds_chamberProbe_of_terminalInput`.

WEAKER than the print, said first: as `norm_insertion_chamberProbe_le_of_mem_ball` (the base is
the seam `A_χ`, `θ = 0`; `|q| ≤ e_*` and the probe bound `L^k |ĉ| ≤ C_β / e` are hypotheses; the
terminal input at the seam is a premise, or discharged with the existential `𝒮`, `M₀` of
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`); the disc form uses the
printed condition l.18190, of which only `𝔦 ≤ 1/4` and `146 𝔦 𝒮 ≤ 1/2` enter.

* `isUnit_det_blockedOperatorC_chamberProbe_of_terminalInput`: `F_k(t ĉ + A_χ)` is invertible with
  `‖F_k(t ĉ + A_χ)⁻¹‖ ≤ 2𝒮`, a REDUCTION on the terminal input at the seam.
* `chamberProbe_smallness_of_mem_ball`: on the printed disc the smallness hypotheses of the
  segment bounds hold.
* `det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball`: the premise `hF` of
  `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog` on the disc, a REDUCTION on the terminal
  input at the seam.
* `exists_det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball`: the same with the terminal
  input discharged.

## References

* QED3.tex 31a47c5: l.17253–17254, l.17351, l.17687–17699, l.17919–17934, l.18190,
  l.18220–18222.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The fine block operator stays invertible along the stop-level probe: a REDUCTION on the
terminal input at the seam** (QED3.tex 31a47c5 eq:interacting-enlarged-inverse l.17687–17699 at
`𝒞(t) = t ĉ` of l.17155–17158, the premise "the real covariance" of l.18221). PREMISE, named
first: the bound of the terminal input at the seam, `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm of
weight one (eq:interacting-terminal-input l.17409–17413); the invertibility of `F_k(A_χ)` is
discharged (`isUnit_det_chamberOperators_of_im_eq_zero`). WEAKER than the print: the terminal input
is a premise; the base is the seam. At the chamber data of the stop level (`0 ≤ ρ ≤ 1`, odd
`L > 1`, `k ≥ 1`, `μ > 0`, any charge and real character), for a REAL bond field `ĉ` with
`|ĉ| ≤ M`, and `t` with `𝔦 = L^k |q| ‖t‖ M ≤ 1/4` and `146 𝔦 𝒮 ≤ 1/2`: `F_k(t ĉ + A_χ)` is
invertible and `‖F_k(t ĉ + A_χ)⁻¹‖ ≤ 2𝒮`. -/
theorem isUnit_det_blockedOperatorC_chamberProbe_of_terminalInput {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N' : ℕ)
    [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {M : ℝ} (hM : ∀ l, |ĉ l| ≤ M) (t : ℂ) (h𝔦 : ((L : ℝ) ^ k * |q| * ‖t‖ * M) ≤ 1 / 4) {𝒮 : ℝ}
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
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) * 𝒮 ≤ 1 / 2) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))).det ∧
    (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ)))⁻¹ :
        ℝ) ≤ 2 * 𝒮 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1.le
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, 0⟩)
  have hε : 0 ≤ ((L : ℝ) ^ k * |q| * ‖t‖ * M) := by positivity
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hηε : ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * ‖t‖ * M) = |q| * ‖t‖ * M := by
    push_cast
    field_simp
  have hqtM : |q| * ‖t‖ * M ≤ 1 / 4 :=
    calc |q| * ‖t‖ * M ≤ (L : ℝ) ^ k * (|q| * ‖t‖ * M) :=
          le_mul_of_one_le_left (by positivity) hLk1
      _ = ((L : ℝ) ^ k * |q| * ‖t‖ * M) := by ring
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
      |q * (((u : ℂ) • (t • (fun l ↦ (ĉ l : ℂ))) + chamberSeamField (L ^ k * N') αχ) l).im| ≤
          |q| * ‖t‖ * M := by
    intro u hu l
    have hA0 := hAim l
    have e : (((u : ℂ) • (t • (fun l ↦ (ĉ l : ℂ))) + chamberSeamField (L ^ k * N') αχ) l).im = u
        * (t.im * ĉ l) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, hA0, add_zero,
        Complex.im_ofReal_mul, Complex.im_mul_ofReal]
    rw [e, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_left (by
      calc u * (|t.im| * |ĉ l|) ≤ 1 * (‖t‖ * M) :=
            mul_le_mul hu.2 (mul_le_mul (Complex.abs_im_le_norm t) (hM l) (abs_nonneg _)
              (norm_nonneg _)) (by positivity) zero_le_one
        _ = ‖t‖ * M := one_mul _) (abs_nonneg _) |>.trans_eq (by ring)
  have hcb : ∀ b, ‖Complex.I * q * (t • (fun l ↦ (ĉ l : ℂ)))
      (LatticeLink.equivCubicalCell.symm b)‖ ≤
      |q| * ‖t‖ * M := fun b ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul]
    calc |q| * (‖t‖ * |ĉ (LatticeLink.equivCubicalCell.symm b)|) ≤ |q| * (‖t‖ * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
            (abs_nonneg _)
      _ = |q| * ‖t‖ * M := by ring
  have hcε : ∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * N'))
      (fun b ↦ Complex.I * q * (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b))
      x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * ‖t‖ * M) := fun x ↦ by
    rw [hηε]
    unfold bondChargeC
    split_ifs with h1 h2
    · exact hcb _
    · rw [norm_neg]
      exact hcb _
    · exact absurd rfl h1
  have hhop : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) α α'‖ ≤
        3 * (ρ + 1) := fun r α ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r α).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hθh : Real.exp (1 / 4) * (3 * (ρ + 1)) ≤ 8 := by
    have h43 := exp_one_div_four_le
    nlinarith [mul_nonneg (sub_nonneg.2 h43) (by linarith : (0 : ℝ) ≤ 3 * (ρ + 1))]
  have hψb : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖(chamberSitePhase L k q
          ((u : ℂ) • (t • (fun l ↦ (ĉ l : ℂ))) + chamberSeamField (L ^ k * N') αχ) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) / 2) ∧
      ‖(((chamberSitePhase L k q
          ((u : ℂ) • (t • (fun l ↦ (ĉ l : ℂ))) + chamberSeamField (L ^ k * N') αχ) x)⁻¹ : ℂˣ) :
          ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) / 2) := by
    intro u hu x
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        hLo hε
      (fun b ↦ ((u : ℂ) • (t • (fun l ↦ (ĉ l : ℂ))) + chamberSeamField (L ^ k * N') αχ)
          (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him u hu _).trans (le_of_eq ?_)
        field_simp) (x, 1)
    refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  have hd : ∀ x : Fin 3 → ZMod (L ^ k * N'), ((L ^ k : ℕ) : ℝ)⁻¹ * ‖Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * ‖t‖ * M)) := by
    intro x
    have hBT : (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) =
        t • (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) := rfl
    have hsm : nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) (x, 1) =
        t * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
            (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) (x, 1) := by
      rw [hBT, map_smul, Pi.smul_apply, smul_eq_mul]
    have key : ‖nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ))
          (x, 1)‖ ≤ 3 / 2 * ((L : ℝ) ^ k * M) := by
      rw [nestedPhaseMap_ofReal, Complex.norm_real]
      refine (norm_nestedContourSumₗ_le_of_le_div_pow _ hLo k _ (ε := (L : ℝ) ^ k * M)
        (by positivity) fun l ↦ ?_).trans (le_of_eq ?_)
      · rw [Real.norm_eq_abs, mul_div_cancel_left₀ _ hLk.ne']
        exact hM _
      · rw [Fintype.card_fin]
        norm_num
    have h1 : ‖Complex.I * q * (t * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k
        ZMod.torusLift (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) (x, 1))‖ ≤
        3 / 2 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) :=
      calc ‖Complex.I * q * (t * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
            (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) (x, 1))‖ =
            |q| * ‖t‖ * ‖nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
              (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) (x, 1)‖ := by
            simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
            ring
        _ ≤ |q| * ‖t‖ * (3 / 2 * ((L : ℝ) ^ k * M)) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = 3 / 2 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) := by ring
    rw [hsm]
    calc _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (3 / 2 * ((L : ℝ) ^ k * |q| * ‖t‖ * M)) :=
          mul_le_mul_of_nonneg_left h1 hη.le
      _ = 3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * ‖t‖ * M)) := by ring
  have hsm' : 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * ‖t‖ * M)) * 𝒮 ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsmall hη.le
    calc 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * ‖t‖ * M)) * 𝒮 =
          ((L ^ k : ℕ) : ℝ)⁻¹ * (146 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) * 𝒮) := by ring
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
    (c := (fun b ↦ Complex.I * q * (t • (fun l ↦ (ĉ l : ℂ)))
        (LatticeLink.equivCubicalCell.symm b)))
    (εc := ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * ‖t‖ * M)) (mul_nonneg hη.le hε)
    (Real.exp_pos _).le (by positivity) hθh h𝔦 hcε hhop
    (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ))
    (U :=
      (fun r x ↦ Units.mk0
        (Complex.exp
        (r * (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _)))
    (fun x ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) (x, 1))
    (fun _ _ ↦ rfl) hd
    (fun u hu x _ ↦ by
      rw [← linkPhaseC_smul_add q (t • (fun l ↦ (ĉ l : ℂ))) (chamberSeamField (L ^ k * N') αχ)
          (u : ℂ)]
      unfold bondPhaseC
      split_ifs
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqtM)).1
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqtM)).2
      · rw [norm_one]
        exact Real.one_le_exp (by norm_num))
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q (t • (fun l ↦ (ĉ l : ℂ)))
          (chamberSeamField (L ^ k * N') αχ) (u : ℂ)]
      exact (hψb u hu x).1)
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q (t • (fun l ↦ (ĉ l : ℂ)))
          (chamberSeamField (L ^ k * N') αχ) (u : ℂ)]
      exact (hψb u hu x).2)
    h𝒮 hF hS hsm' (T := 1) ⟨zero_le_one, le_rfl⟩
  have e1 :
      (fun l ↦ linkPhaseC q (chamberSeamField (L ^ k * N') αχ) l * Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm l)))) =
        linkPhaseC q (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ) := by
    rw [Complex.ofReal_one, ← linkPhaseC_smul_add q (t • (fun l ↦ (ĉ l : ℂ)))
        (chamberSeamField (L ^ k * N') αχ) 1, one_smul]
  have e2 :
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ) * fun x ↦ Units.mk0
      (Complex.exp
      (((1 : ℝ) : ℂ) *
      (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _)) = chamberSitePhase L k q
            (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ) := by
    rw [Complex.ofReal_one, ← chamberSitePhase_smul_add L k q (t • (fun l ↦ (ĉ l : ℂ)))
        (chamberSeamField (L ^ k * N') αχ) 1, one_smul]
  rw [e1, e2] at key
  exact key

/-- **The smallness of the segment bounds on the printed disc** (QED3.tex 31a47c5 l.17931–17934
and eq:interacting-one-cell-conditions l.18190): for `|q| ≤ e_*`, the probe bound
`L^k |ĉ| ≤ C_β / e` (l.17253–17254), `e_* ≤ e √h`, `0 < e_* ≤ 1`, `𝒮 ≥ 1` and the printed
condition `2 g_1 C_K' e_*^{2ε} ≤ 1/2` (`g_1 = (1 - L⁻¹)⁻¹ + 4/μ₋`, `C_K' = 1328 𝒮²`), every `t`
of the disc `|t| < e_*^{3ε}/(√h C_β)` has, at `M = C_β / e / L^k`: `|ĉ| ≤ M`,
`𝔦 = L^k |q| ‖t‖ M ≤ 1/4` and `146 𝔦 𝒮 ≤ 1/2`. -/
theorem chamberProbe_smallness_of_mem_ball {X : Type*} (L k : ℕ) [NeZero L] (hL : 1 < L)
    {μm : ℝ} (hμm0 : 0 < μm) (q : ℝ) (ĉ : X → ℝ) {e es h Cβ ε 𝒮 : ℝ} (hes0 : 0 < es)
    (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ) (hesh : es ≤ e * √h) (hε : 0 ≤ ε)
    (hq : |q| ≤ es) (hĉ : ∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) (h𝒮 : 1 ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ))) :
    (∀ l, |ĉ l| ≤ Cβ / e / (L : ℝ) ^ k) ∧
      (L : ℝ) ^ k * |q| * ‖t‖ * (Cβ / e / (L : ℝ) ^ k) ≤ 1 / 4 ∧
      146 * ((L : ℝ) ^ k * |q| * ‖t‖ * (Cβ / e / (L : ℝ) ^ k)) * 𝒮 ≤ 1 / 2 := by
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
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * ‖t‖ * (Cβ / e / (L : ℝ) ^ k) :=
    mul_nonneg (by positivity) (div_nonneg (div_pos hCβ he).le hLk.le)
  obtain ⟨h𝔦, hsmall⟩ :=
    le_one_div_four_and_mul_le_of_insertion_condition hg1 h𝒮 h𝔦0 (h𝔦3.trans h32) hcond
  exact ⟨hM, h𝔦, hsmall⟩

/-- **The fine block operator of the one-cell probe is invertible on the printed disc: a
REDUCTION on the terminal input at the seam** (QED3.tex 31a47c5 prop:interacting-one-cell, proof
l.18220–18222, "the real covariance", with eq:interacting-enlarged-inverse l.17687–17699, on
`|t| < t_x^+`, l.17923, under l.18190). PREMISE, named first: the terminal input at the seam
`‖F_k(A_χ)⁻¹‖ ≤ 𝒮` (weight one; eq:interacting-terminal-input l.17409–17413). WEAKER than the
print, said first: as `norm_insertion_chamberProbe_le_of_mem_ball` (the base is the seam;
`|q| ≤ e_*` and the probe bound are hypotheses; `k ≥ 1`, `ρ ≤ 1`, `0 < μ₋ ≤ μ`). Conclusion: the
premise `hF` of `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog` at the chamber data,
`det F_k(t ĉ + A_χ) ≠ 0` for every `t` of the printed disc. -/
theorem det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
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
    (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))).det ≠
      0 := by
  obtain ⟨hM, h𝔦, hsmall⟩ := chamberProbe_smallness_of_mem_ball L k hL hμm0 q ĉ hes0 hes1 hh hCβ
    hesh hε hq hĉ h𝒮 hcond ht
  have key := (isUnit_det_blockedOperatorC_chamberProbe_of_terminalInput hρ hρ1 L hLo hL k hk N'
    (hμm0.trans_le hμm) q αχ ĉ hM t h𝔦 (zero_le_one.trans h𝒮) hS hsmall).1
  have e1 : (t • fun l ↦ (ĉ l : ℂ)) = fun l ↦ t * (ĉ l : ℂ) := rfl
  rw [e1] at key
  exact key.ne_zero

/-- **The fine block operator of the one-cell probe is invertible on the printed disc, the
terminal input discharged** (QED3.tex 31a47c5 prop:interacting-one-cell, proof l.18220–18222, on
`|t| < t_x^+`, l.17923, under l.18190). WEAKER than the print, said first: as
`exists_norm_insertion_chamberProbe_le_of_mem_ball` (`𝒮` and `M₀` existential, chosen before the
level, the sides, the mass, the charge, the character and the probe; the base is the seam;
`|q| ≤ e_*` and the probe bound are hypotheses). On the torus `(ℤ/(L^k L M K'))³`:
`det F_k(t ĉ + A_χ) ≠ 0` for every `t` of the printed disc. -/
theorem exists_det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) :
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
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * (L * (M * K'))) αχ))
        (chamberSitePhase L k q
          ((fun l ↦ t * (ĉ l : ℂ)) + chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det ≠ 0 := by
  obtain ⟨_ϑ, -, 𝒮, h𝒮, M₀, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hLo hL
  refine ⟨𝒮, h𝒮, M₀, fun k hk M K' _ _ hLM hodd h4 hM₀ hK' μ μm hμm0 hμm hμ1 q αχ ĉ e es h Cβ ε
    hes0 hes1 hh hCβ hesh hε hq hĉ hcond t ht ↦ ?_⟩
  exact det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball hρ.le hρ1 L hLo hL k hk
    (L * (M * K')) hμm0 hμm q αχ ĉ hes0 hes1 hh hCβ hesh hε hq hĉ h𝒮
    (H k hk M K' hLM hodd h4 hM₀ hK' μ (hμm0.trans_le hμm) hμ1 q αχ).2.2 hcond ht

end AbelianGauge
