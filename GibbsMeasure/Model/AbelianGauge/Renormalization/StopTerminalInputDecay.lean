/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeSeveralMarksFineInverse
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorantDecay

/-!
# The enlarged inverse at its own weight and the decay of `S_*` and `H_*` along the marks

QED3.tex 31a47c5 eq:interacting-enlarged-inverse (l.17686–17699), `‖S_*(A + A_1)‖_{γ^F/2} ≤ 2𝒮`,
at the weight `e^{(γ^F/2) d}` of the periodic sup distance of the unit blocks, along the marked
field `𝒞(t) = ∑_c t_c ĉ_c` (eq:interacting-marked-connections l.17155–17158) on the polydisc
`𝔻(t_x^+)` (l.17919–17935), with the base `‖S_*(A_χ)‖_{γ^F/2} ≤ 𝒮` of the terminal input at the
antiperiodic seam (`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`,
eq:interacting-terminal-input l.17409–17413, `𝒮 = C^F (24/γ^F)³`, l.17440), and the entrywise
decay of the propagator `S_*` and of the field map `H_* = b S_* J Q^T(-A)` that it gives: the
inputs `|S_*|, |H_*| ≤ C E` of prop:interacting-local-insertions (l.17467–17508) at the marked
connections, at `E = e^{-(γ^F/2) d}` and `C = 3𝒮`.

* `isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_chamberInsertion_le_of_weight`: the
  enlargement at a complex insertion for every weight with the unit-block properties (REDUCTION on
  the base at the seam in that weight); its case of weight one is
  `isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput`.
* `isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_add_le_of_weight`,
  `terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base`: the enlargement and the decays at
  every REAL base `A₀` of `𝒲` (RV260 U6.3), REDUCTIONS on the base bound at `A₀`; the seam
  statements below are their instances at `A₀ = A_χ`.
* `exists_isUnit_det_and_expWeight_inv_blockedOperatorC_chamberInsertion_le`: the enlargement at
  the print's weight `e^{(γ^F/2) d}`, the base discharged.
* `blockMajorant_inv_blockedOperatorC_le_and_meanFieldC_le`: entrywise decay of `S_*` and `H_*`
  from the weighted norm of `S_*` and the phases of the reverse average.
* `exists_terminalInput_expWeight_sum_mark_of_mem_polydisc`: the display and the two decays on
  `𝔻(t_x^+)` of several marks.
* `exists_terminalInput_expWeight_sum_mark_witness`: the hypotheses together at a nonzero probe
  field, with the conclusion there.

## References

* QED3.tex 31a47c5: l.17155–17158, l.17251–17255, l.17409–17413, l.17440, l.17467–17508,
  l.17686–17699, l.17919–17935, l.18190.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Matrix.Norms.L2Operator

universe u

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **eq:interacting-enlarged-inverse at a complex insertion in every unit-block weight, at every
real base: a REDUCTION on the base in that weight** (QED3.tex 31a47c5 l.17686–17699 at a real
`A = A₀`, `A_1 = 𝒞`; the base `A₀` of `𝒲`, l.17416–17422, with `Im A₀ = 0`). PREMISE, named
first: `‖F_k(A₀)⁻¹‖_ω ≤ 𝒮` (eq:interacting-terminal-input l.17409–17413 at `A₀` in the weight
`ω`); the invertibility of `F_k(A₀)` is discharged (`isUnit_det_chamberOperators_of_im_eq_zero`).
For every weight `ω` on the unit blocks with `ω ≥ 1`, `ω(y, y) ≤ 1`,
`ω(x, z) ≤ ω(x, y) ω(y, z)` and `ω ≤ e` across a face, at the chamber data of the stop level
(`0 ≤ ρ ≤ 1`, odd `L > 1`, `k ≥ 1`, `μ > 0`, any charge), every real base field `A₀` and a
COMPLEX bond field `𝒞` with `‖𝒞‖ ≤ M`, `𝔦 = L^k |q| M ≤ 1/4` and `146 𝔦 𝒮 ≤ 1/2`: `F_k(𝒞 + A₀)`
is invertible and `‖F_k(𝒞 + A₀)⁻¹‖_ω ≤ 2𝒮`. Proof: the Neumann enlargement along
`u ↦ u 𝒞 + A₀`, `u ∈ [0, 1]`
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment`);
the phase direction `τ_k 𝒞` of a complex field is bounded by `(3/2) L^k M`
(`norm_complexExtend_nestedContourSumₗ_le_of_block`); a real base has unimodular phases. -/
theorem isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_add_le_of_weight
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ)
    [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (A₀ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (hA₀ : ∀ l, (A₀ l).im = 0)
    (C : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {M : ℝ} (hM : ∀ l, ‖C l‖ ≤ M) (h𝔦 : (L : ℝ) ^ k * |q| * M ≤ 1 / 4)
    {ω : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ x y z, ω x z ≤ ω x y * ω y z)
    (hwn : ∀ z z', (∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1) →
      (ω z z' : ℝ) ≤ Real.exp 1) {𝒮 : ℝ}
    (h𝒮 : 0 ≤ 𝒮)
    (hS : (blockMajorantNorm ω
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (A₀))
      (chamberSitePhase L k q (A₀)))⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮 ≤ 1 / 2) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (C + A₀))
      (chamberSitePhase L k q (C + A₀))).det ∧
    (blockMajorantNorm ω
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (C + A₀))
      (chamberSitePhase L k q (C + A₀)))⁻¹ : ℝ) ≤ 2 * 𝒮 := by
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
  have hAim : ∀ l, (A₀ l).im = 0 := hA₀
  have hF := (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL k hk
    (N' := N') rfl hμ q _ hAim).1
  have him : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ l,
      |q * (((u : ℂ) • C + A₀) l).im| ≤ |q| * M := by
    intro u hu l
    have hA0 := hAim l
    have e : (((u : ℂ) • C + A₀) l).im = u * (C l).im := by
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
      ‖(chamberSitePhase L k q ((u : ℂ) • C + A₀) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) ∧
      ‖(((chamberSitePhase L k q ((u : ℂ) • C + A₀) x)⁻¹ : ℂˣ) :
          ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) := by
    intro u hu x
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        hLo hε
      (fun b ↦ ((u : ℂ) • C + A₀)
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
    card_filter_faceNeighbour_le card_filter_faceNeighbour_le' (ω := ω) hw1 hwd hwm hwn
    (z := linkPhaseC q (A₀))
    (c := fun b ↦ Complex.I * q * C (LatticeLink.equivCubicalCell.symm b))
    (εc := ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) (mul_nonneg hη.le hε)
    (Real.exp_pos _).le (by positivity) hθh h𝔦 hcε hhop
    (chamberSitePhase L k q (A₀))
    (U := fun r x ↦ Units.mk0 (Complex.exp (r * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1)))) (Complex.exp_ne_zero _))
    (fun x ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1))
    (fun _ _ ↦ rfl) hd
    (fun u hu x _ ↦ by
      rw [← linkPhaseC_smul_add q C (A₀) (u : ℂ)]
      unfold bondPhaseC
      split_ifs
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqtM)).1
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqtM)).2
      · rw [norm_one]
        exact Real.one_le_exp (by norm_num))
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q C (A₀) (u : ℂ)]
      exact (hψb u hu x).1)
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q C (A₀) (u : ℂ)]
      exact (hψb u hu x).2)
    h𝒮 hF hS hsm' (T := 1) ⟨zero_le_one, le_rfl⟩
  have e1 :
      (fun l ↦ linkPhaseC q (A₀) l * Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * C (LatticeLink.equivCubicalCell.symm l)))) =
        linkPhaseC q (C + A₀) := by
    rw [Complex.ofReal_one, ← linkPhaseC_smul_add q C (A₀) 1,
      one_smul]
  have e2 :
      (chamberSitePhase L k q (A₀) * fun x ↦ Units.mk0
      (Complex.exp
      (((1 : ℝ) : ℂ) *
      (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _)) = chamberSitePhase L k q
            (C + A₀) := by
    rw [Complex.ofReal_one, ← chamberSitePhase_smul_add L k q C
        (A₀) 1, one_smul]
  rw [e1, e2] at key
  exact key

/-- **eq:interacting-enlarged-inverse at a complex insertion in every unit-block weight: a
REDUCTION on the base at the seam in that weight** (QED3.tex 31a47c5 l.17686–17699 at `A = A_χ`,
`A_1 = 𝒞`). PREMISE, named first: `‖F_k(A_χ)⁻¹‖_ω ≤ 𝒮` (eq:interacting-terminal-input
l.17409–17413 in the weight `ω`); the invertibility of `F_k(A_χ)` is discharged
(`isUnit_det_chamberOperators_of_im_eq_zero`). For every weight `ω` on the unit blocks with
`ω ≥ 1`, `ω(y, y) ≤ 1`, `ω(x, z) ≤ ω(x, y) ω(y, z)` and `ω ≤ e` across a face (at the weight
`e^{(γ^F/2) d}` of l.17688 these hold for `γ^F ≤ 2`), at the chamber data of the stop level
(`0 ≤ ρ ≤ 1`, odd `L > 1`, `k ≥ 1`, `μ > 0`, any charge and real character), for a COMPLEX bond
field `𝒞` with `‖𝒞‖ ≤ M`, `𝔦 = L^k |q| M ≤ 1/4` and `146 𝔦 𝒮 ≤ 1/2`: `F_k(𝒞 + A_χ)` is
invertible and `‖F_k(𝒞 + A_χ)⁻¹‖_ω ≤ 2𝒮`. The weight-one case is
`isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput`, whose proof this is with the
weight left free. Proof:
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_add_le_of_weight` at the seam
 `A₀ = A_χ` (a real field). -/
theorem isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_chamberInsertion_le_of_weight
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ)
    [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {M : ℝ} (hM : ∀ l, ‖C l‖ ≤ M) (h𝔦 : (L : ℝ) ^ k * |q| * M ≤ 1 / 4)
    {ω : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ x y z, ω x z ≤ ω x y * ω y z)
    (hwn : ∀ z z', (∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1) →
      (ω z z' : ℝ) ≤ Real.exp 1) {𝒮 : ℝ}
    (h𝒮 : 0 ≤ 𝒮)
    (hS : (blockMajorantNorm ω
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
    (blockMajorantNorm ω
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (C + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (C + chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 2 * 𝒮 :=
  isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_add_le_of_weight hρ hρ1 L hLo hL k hk N'
    hμ q (chamberSeamField (L ^ k * N') αχ)
    (fun l ↦ by simp only [chamberSeamField, Complex.ofReal_im]) C hM h𝔦 hw1 hwd hwm hwn h𝒮 hS
    hsmall

/-- **eq:interacting-enlarged-inverse at the print's weight, the base at the seam discharged**
(QED3.tex 31a47c5 l.17686–17699 at `A = A_χ`, `A_1 = 𝒞`, the norm `‖·‖_{γ^F/2}` of the weight
`e^{(γ^F/2) d}`, `d` the periodic sup distance of the unit blocks, l.17406, l.17688; the base
eq:interacting-terminal-input l.17409–17413 at the antiperiodic seam `α_χ = π/q`, l.948–949,
l.6428–6431). WEAKER THAN THE PRINT, said first: `C^F ≥ 1` and `0 < γ^F ≤ 1` are EXISTENTIAL
(those of `exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`), not the
calibrated constants of l.17382–17384; the base is the seam, not every point of `𝒲`. STRONGER in
the order of constants: `C^F`, `γ^F` are chosen after `ρ` only. For `0 < ρ ≤ 1` there are such
`C^F`, `γ^F` with `1 ≤ 𝒮 = C^F (24/γ^F)³` such that for every odd `L > 1`, `k ≥ 1`, coarse side
`N'`, mass `0 < μ ≤ 1`, charge `q ≠ 0` and COMPLEX bond field `𝒞` with `‖𝒞‖ ≤ M`,
`L^k |q| M ≤ 1/4` and `146 L^k |q| M 𝒮 ≤ 1/2`: `F_k(𝒞 + A_χ)` is invertible and
`‖F_k(𝒞 + A_χ)⁻¹‖_{γ^F/2} ≤ 2𝒮`. -/
theorem exists_isUnit_det_and_expWeight_inv_blockedOperatorC_chamberInsertion_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N']
        [NeZero (L ^ k * N')] (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ (C : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (M : ℝ), (∀ l, ‖C l‖ ≤ M) →
        (L : ℝ) ^ k * |q| * M ≤ 1 / 4 →
        146 * ((L : ℝ) ^ k * |q| * M) * responseScaleConst CF γF ≤ 1 / 2 →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (C + chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q (C + chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))).det ∧
      (blockMajorantNorm (expWeight (γF / 2) fun y y' : Fin 3 → ZMod N' ↦
          (ZMod.torusSupDist y y' : ℝ))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (C + chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
          (chamberSitePhase L k q (C + chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))⁻¹ :
          ℝ) ≤ 2 * responseScaleConst CF γF := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hLo hL k hk N' _ _ μ hμ hμ1 q hq C M hM h𝔦
    hsmall ↦ ?_⟩
  have hS := (hT L hL k hk N' μ hμ.le hμ1 q hq).2
  have hw1 : ∀ y y' : Fin 3 → ZMod N',
      1 ≤ expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
    fun y y' ↦ one_le_expWeight (by positivity) (Nat.cast_nonneg _)
  have hwd : ∀ y : Fin 3 → ZMod N',
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, ZMod.torusSupDist_self]
    simp
  have hwm : ∀ x y z : Fin 3 → ZMod N',
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) x z ≤
        expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) x y *
          expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y z :=
    expWeight_le_mul (by positivity) fun x y z ↦ by
      exact_mod_cast ZMod.torusSupDist_triangle x y z
  have hwn : ∀ z z' : Fin 3 → ZMod N', (∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1) →
      (expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) z z' : ℝ) ≤
        Real.exp 1 := fun z z' h ↦ by
    rw [coe_expWeight]
    refine Real.exp_le_exp.2 ?_
    have h1 : (ZMod.torusSupDist z z' : ℝ) ≤ 1 := by
      exact_mod_cast torusSupDist_le_one_of_faceNeighbour h
    have h0 : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
    nlinarith
  exact isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_chamberInsertion_le_of_weight
    hρ.le hρ1 L hLo hL k hk N' hμ q (fun _ ↦ Real.pi / q) C hM h𝔦 hw1 hwd hwm hwn
    (zero_le_one.trans h𝒮) (by simpa only [siteCast_rfl] using hS) hsmall

/-- **Entrywise decay of the fine propagator and of the field map from the weighted norm**
(QED3.tex 31a47c5: the conversion `𝒩_{e^{a d}} ≤ K ⇒ |·|(y, y') ≤ K e^{-a d(y, y')}`, one entry of
one weighted row, l.17359–17363; the field map `H_* = b S_* J Q_*^T(-A)` of l.17391–17395, whose
block lift "contributes only its phase bound"). At chamber data with a complex connection `z`,
phases `ψ`, `0 ≤ b ≤ 1`, inverse phases `|ψ⁻¹| ≤ c`: if `‖F⁻¹‖_{e^{a d}} ≤ K` for the physical
blocked operator `F`, then `|F⁻¹|(y, y') ≤ K e^{-a d(y, y')}` and the mean field
`H = meanFieldC` has `|H|(y, y') ≤ c K e^{-a d(y, y')}`. -/
theorem blockMajorant_inv_blockedOperatorC_le_and_meanFieldC_le {n : ℕ} {X : Type*}
    [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    {B : Type*} [DecidableEq B] [Fintype B] (β : X → B) (η : ℝ) {b : ℝ} (μ : ℝ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) {a K c : ℝ} {d : B → B → ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) (hψ : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c)
    (hS : (blockMajorantNorm (expWeight a d)
      (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1) (fun a' ↦ β a'.1.1)
      (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ : ℝ) ≤ K) :
    (∀ y y', blockMajorant (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1)
      (fun a' ↦ β a'.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ y y' ≤
        K * Real.exp (-(a * d y y'))) ∧
    ∀ y y', blockMajorant (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1) Prod.fst
      (meanFieldC p γ w ρ β η b μ z ψ) y y' ≤ c * K * Real.exp (-(a * d y y')) := by
  have h1 : ∀ y y', blockMajorant (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1)
      (fun a' ↦ β a'.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ y y' ≤
        K * Real.exp (-(a * d y y')) := fun y y' ↦
    blockMajorant_le_of_blockMajorantNorm_expWeight_le hS y y'
  have hK : 0 ≤ K := (NNReal.coe_nonneg _).trans hS
  refine ⟨h1, fun y y' ↦ ?_⟩
  have hbn : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hb0]
    exact hb1
  have hQ' : ∀ y'' y''' : B,
      blockMajorant (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1) Prod.fst
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) y'' y''' ≤ c * (if y'' = y''' then 1 else 0) := fun y'' y''' ↦
    blockMajorant_blockLiftUnits_le (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1) hc (fun v ↦ hψ v.1) y'' y'''
  have hmul := blockMajorant_mul_le (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1)
    (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1) Prod.fst
    (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹
    (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))
    y y'
  have hsum : ∑ y'', blockMajorant (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1)
        (fun a' ↦ β a'.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ y y'' *
      blockMajorant (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1) Prod.fst
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) y'' y' ≤ c * K * Real.exp (-(a * d y y')) := by
    calc _ ≤ ∑ y'', K * Real.exp (-(a * d y y'')) * (c * (if y'' = y' then 1 else 0)) :=
          Finset.sum_le_sum fun y'' _ ↦ mul_le_mul (h1 y y'') (hQ' y'' y')
            (blockMajorant_nonneg _ _ _ _ _) (mul_nonneg hK (Real.exp_pos _).le)
      _ = c * K * Real.exp (-(a * d y y')) := by
          rw [Finset.sum_eq_single y' (fun y'' _ h ↦ by rw [ite_eq_right h]; ring)
            (fun h ↦ absurd (Finset.mem_univ y') h), ite_eq_left (rfl : y' = y')]
          ring
  have e : meanFieldC p γ w ρ β η b μ z ψ = (b : ℂ) •
      ((blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) := rfl
  rw [e]
  refine (blockMajorant_smul_le _ _ (b : ℂ) _ y y').trans ?_
  calc ‖(b : ℂ)‖ * blockMajorant (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1)
        Prod.fst ((blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ ψ v.1)) y y' ≤ 1 * (c * K * Real.exp (-(a * d y y'))) :=
        mul_le_mul hbn (hmul.trans hsum) (blockMajorant_nonneg _ _ _ _ _) zero_le_one
    _ = c * K * Real.exp (-(a * d y y')) := one_mul _

/-- **The enlarged inverse at its own weight and the decay of `S_*` and `H_*` on the polydisc of
several marks at every real base: a REDUCTION on the base** (QED3.tex 31a47c5
eq:interacting-enlarged-inverse l.17686–17699 at a real `A = A₀` of `𝒲`, l.17416–17422,
`A_1 = 𝒞(t) = ∑_c t_c ĉ_c`, l.17155–17158, on `𝔻(t_x^+)`, l.17919–17935, under l.18190; the inputs
`|S_*|, |H_*| ≤ C E` of prop:interacting-local-insertions, l.17467–17508). PREMISE, named first:
`‖F_k(A₀)⁻¹‖_a ≤ 𝒮` in the weight `e^{a d}`, `d` the periodic sup distance of the unit blocks,
`0 ≤ a ≤ 1` (eq:interacting-terminal-input l.17409–17413 at the real base `A₀`; at the seam it is
`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`, at the twist of
the step data `exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le` in the `ℓ¹` weight).
Under the stop clause and the printed condition `2 g_1 C_K' e_*^{2ε} ≤ 1/2`, for every `t` with
`|t_c| < t_x^+`: `F_k(𝒞(t) + A₀)` is invertible, `‖F_k(𝒞(t) + A₀)⁻¹‖_a ≤ 2𝒮`,
`|S_*|(y, y') ≤ 2𝒮 e^{-a d(y, y')}` and `|H_*|(y, y') ≤ 3𝒮 e^{-a d(y, y')}`. Proof: as
`exists_terminalInput_expWeight_sum_mark_of_mem_polydisc` with
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_add_le_of_weight` at `A₀`. -/
theorem terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N' : ℕ)
    [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm) (hμm : μm ≤ μ) (q : ℝ)
    (A₀ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (hA₀ : ∀ l, (A₀ l).im = 0)
    {σ : Type*} [Fintype σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {e es h Cβ ε a 𝒮 : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ)
    (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (hqe : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (expWeight a fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q A₀)
        (chamberSitePhase L k q A₀))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    (t : σ → ℂ) (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ))) :
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
        A₀))
      (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
        A₀))).det ∧
    (blockMajorantNorm (expWeight (a) fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          A₀))
        (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          A₀)))⁻¹ : ℝ) ≤
      2 * 𝒮 ∧
    (∀ y y', blockMajorant
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          A₀))
        (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          A₀)))⁻¹ y y' ≤
      2 * 𝒮 * Real.exp (-(a * (ZMod.torusSupDist y y' : ℝ)))) ∧
    ∀ y y', blockMajorant
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1)) Prod.fst
      (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          A₀))
        (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          A₀))) y y' ≤
      3 * 𝒮 * Real.exp (-(a * (ZMod.torusSupDist y y' : ℝ))) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have hr : 0 < es ^ (3 * ε) / (√h * Cβ) :=
    div_pos (Real.rpow_pos_of_pos hes0 _) (mul_pos hs hCβ)
  have htn : ‖t‖ < es ^ (3 * ε) / (√h * Cβ) :=
    (pi_norm_lt_iff hr).2 fun c ↦ mem_ball_zero_iff.1 (Set.mem_univ_pi.1 ht c)
  have ht' : ((‖t‖ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)]
    exact htn
  have hy := abs_mul_norm_mul_div_le_rpow_of_mem_ball hes0 hh hCβ hesh hqe ht'
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)] at hy
  have h32 : es ^ (3 * ε) ≤ es ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith)
  have hb0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hg1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm := by
    have h1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ := (one_le_inv₀ hb0).2 (by linarith [inv_pos.2 hL0])
    have h2 : 0 < 4 / μm := div_pos (by norm_num) hμm0
    linarith
  have hy0 : 0 ≤ |q| * ‖t‖ * (Cβ / e) := by positivity
  obtain ⟨h𝔦, hsmall⟩ :=
    le_one_div_four_and_mul_le_of_insertion_condition hg1 h𝒮 hy0 (hy.trans h32) hcond
  have hyM : (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) = |q| * ‖t‖ * (Cβ / e) :=
    calc (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) =
          |q| * ‖t‖ * (Cβ / e) * ((L : ℝ) ^ k / (L : ℝ) ^ k) := by ring
      _ = |q| * ‖t‖ * (Cβ / e) := by rw [div_self hLk.ne', mul_one]
  have hM : ∀ l, ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e) / (L : ℝ) ^ k := by
    intro l
    rw [le_div_iff₀ hLk, mul_comm _ ((L : ℝ) ^ k)]
    have h1 := hĉ t l
    rw [Nat.cast_pow] at h1
    exact h1
  have h𝔦t : (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) ≤ 1 / 4 := hyM.trans_le h𝔦
  have hw1 : ∀ y y' : Fin 3 → ZMod N',
      1 ≤ expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
    fun y y' ↦ one_le_expWeight ha (Nat.cast_nonneg _)
  have hwd : ∀ y : Fin 3 → ZMod N',
      expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, ZMod.torusSupDist_self]
    simp
  have hwm : ∀ x y z : Fin 3 → ZMod N',
      expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) x z ≤
        expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) x y *
          expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y z :=
    expWeight_le_mul ha fun x y z ↦ by
      exact_mod_cast ZMod.torusSupDist_triangle x y z
  have hwn : ∀ z z' : Fin 3 → ZMod N', (∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1) →
      (expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) z z' : ℝ) ≤
        Real.exp 1 := fun z z' h ↦ by
    rw [coe_expWeight]
    refine Real.exp_le_exp.2 ?_
    have h1 : (ZMod.torusSupDist z z' : ℝ) ≤ 1 := by
      exact_mod_cast torusSupDist_le_one_of_faceNeighbour h
    have h0 : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
    nlinarith
  have key := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_add_le_of_weight hρ hρ1 L hLo
    hL k hk N' (hμm0.trans_le hμm) q A₀ hA₀ _ hM h𝔦t hw1 hwd hwm hwn (zero_le_one.trans h𝒮) hS
    (by rw [hyM]; exact hsmall)
  have hM0 : 0 ≤ ‖t‖ * (Cβ / e) / (L : ℝ) ^ k := (norm_nonneg _).trans (hM ⟨0, 0⟩)
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) := by positivity
  have him : ∀ l, |q * ((∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
      A₀) l).im| ≤
        |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) := by
    intro l
    have hA0 : (A₀ l).im = 0 := hA₀ l
    rw [Pi.add_apply, Complex.add_im, hA0, add_zero, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hM l)) (abs_nonneg _)
  have hph : ∀ x, ‖(((chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
      A₀) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 := by
    intro x
    have hP := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        hLo h𝔦0
      (fun b ↦ (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          A₀)
        (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him _).trans (le_of_eq ?_)
        rw [eq_div_iff hLk.ne']
        ring) (x, 1)
    have hP2 := hP.2
    refine (hP2.trans_eq ?_).trans (exp_three_mul_div_two_le h𝔦t)
    congr 1
    push_cast
    ring
  have hbk1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1 hk
  have hdec := blockMajorant_inv_blockedOperatorC_le_and_meanFieldC_le (n := 2)
    (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ μ
    (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
      A₀))
    (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
      A₀))
    (hb0.le.trans hbm) hbk1 (by norm_num) hph key.2
  refine ⟨key.1, key.2, hdec.1, fun y y' ↦ (hdec.2 y y').trans (le_of_eq ?_)⟩
  ring

/-- **The enlarged inverse at its own weight and the decay of `S_*` and `H_*` on the polydisc of
several marks, the base at the seam discharged** (QED3.tex 31a47c5 eq:interacting-enlarged-inverse
l.17686–17699 at `A = A_χ`, `A_1 = 𝒞(t)`, `𝒞(t) = ∑_c t_c ĉ_c`, l.17155–17158, on `𝔻(t_x^+)`,
l.17919–17935, under l.18190; the inputs `|S_*|, |H_*| ≤ C E` of
prop:interacting-local-insertions, l.17467–17508). WEAKER THAN THE PRINT, said first: as
`exists_isUnit_det_and_expWeight_inv_blockedOperatorC_chamberInsertion_le` (existential `C^F`,
`γ^F`; the base is the seam); the entrywise decay is at the rate `γ^F/2` of the enlarged norm with
the constants `2𝒮` and `3𝒮`, not at `γ^F` with `C^F` as in eq:interacting-terminal-input
(l.17409–17413), which the print states on `𝒲` from eq:global-propagator-bounds; the stop clause
`L^k |𝒞(t)|_∞ ≤ C_β |t|_∞ / e` (l.17251–17255) is a hypothesis
(`norm_sum_mark_periodizedSource_le_pi_norm` at the stop copies). For `0 < ρ ≤ 1` there are
`C^F ≥ 1`, `0 < γ^F ≤ 1` with `1 ≤ 𝒮 = C^F (24/γ^F)³` such that, at odd `L > 1`, `k ≥ 1`,
`0 < μ₋ ≤ μ ≤ 1`, `q ≠ 0`, real copies `ĉ_c`, `|q| ≤ e_*`, `0 < e_* ≤ e √h`, `e_* ≤ 1`,
`C_β > 0`, `ε ≥ 0`, the stop clause and the printed condition `2 g_1 C_K' e_*^{2ε} ≤ 1/2`
(`g_1 = (1 - L⁻¹)⁻¹ + 4/μ₋`, `C_K' = 1328 𝒮²`), for every `t` with `|t_c| < t_x^+` for every
mark: `F_k(𝒞(t) + A_χ)` is invertible, `‖F_k(𝒞(t) + A_χ)⁻¹‖_{γ^F/2} ≤ 2𝒮`,
`|S_*|(y, y') ≤ 2𝒮 e^{-(γ^F/2) d(y, y')}` and the field map `H_* = meanFieldC` has
`|H_*|(y, y') ≤ 3𝒮 e^{-(γ^F/2) d(y, y')}`, `d` the periodic sup distance of the unit blocks. -/
theorem exists_terminalInput_expWeight_sum_mark_of_mem_polydisc {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N']
        [NeZero (L ^ k * N')] (μ μm : ℝ), 0 < μm → μm ≤ μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ (σ : Type u) [Fintype σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
        (e es h Cβ ε : ℝ), 0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))).det ∧
      (blockMajorantNorm (expWeight (γF / 2) fun y y' : Fin 3 → ZMod N' ↦
          (ZMod.torusSupDist y y' : ℝ))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
          (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))⁻¹ : ℝ) ≤
        2 * responseScaleConst CF γF ∧
      (∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
          (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))⁻¹ y y' ≤
        2 * responseScaleConst CF γF * Real.exp (-(γF / 2 * (ZMod.torusSupDist y y' : ℝ)))) ∧
      ∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1)) Prod.fst
        (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
          (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))) y y' ≤
        3 * responseScaleConst CF γF * Real.exp (-(γF / 2 * (ZMod.torusSupDist y y' : ℝ))) := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hLo hL k hk N' _ _ μ μm hμm0 hμm hμ1 q hq σ _ ĉ
    e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond t ht ↦ ?_⟩
  have hS := (hT L hL k hk N' μ (hμm0.trans_le hμm).le hμ1 q hq).2
  exact terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base hρ.le hρ1 L hLo hL k hk N' hμm0
    hμm q _ (fun l ↦ by simp only [chamberSeamField, Complex.ofReal_im]) ĉ hes0 hes1 hh hCβ hesh hε
    hqe hĉ (by linarith) (by linarith) h𝒮 (by simpa only [siteCast_rfl] using hS) hcond t ht

/-- **Witness at a nonzero probe field** for
`exists_terminalInput_expWeight_sum_mark_of_mem_polydisc`: at `ρ = 1`, `L = 3`, `k = 1`, every
side `N'`, `μ = μ₋ = 1`, one mark with the copy `ĉ = 1` on every link, `e = h = 1`, `C_β = 3`,
`ε = 1/2` and `q = e_* = (4 g_1 · 1328 𝒮²)⁻¹` (`sum_mark_polydisc_hypotheses_witness`), every
hypothesis holds, and the field map `H_*(𝒞(t) + A_χ)` of the marked connection decays,
`|H_*|(y, y') ≤ 3𝒮 e^{-(γ^F/2) d(y, y')}`, at every `t` of a polydisc of positive radius (the
field `𝒞(t) = t ĉ` is nonzero for `t ≠ 0`). -/
theorem exists_terminalInput_expWeight_sum_mark_witness (N' : ℕ) [NeZero N']
    [NeZero (3 ^ 1 * N')] :
    ∃ 𝒮 ≥ (1 : ℝ), ∃ γF > (0 : ℝ), ∃ q : ℝ, q ≠ 0 ∧ ∃ r > (0 : ℝ), ∀ t : Fin 1 → ℂ, ‖t‖ < r →
      ∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (3 ^ 1 * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (3 ^ 1) N' (siteCast rfl a.1.1)) Prod.fst
        (meanFieldC (n := 2) (ZMod.torusCast (3 ^ 1 * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N' (siteCast rfl x))
          ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
          (linkPhaseC q (∑ c, t c •
              (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
            chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q))
          (chamberSitePhase 3 1 q (∑ c, t c •
              (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
            chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q))) y y' ≤
        3 * 𝒮 * Real.exp (-(γF / 2 * (ZMod.torusSupDist y y' : ℝ))) := by
  obtain ⟨CF, -, γF, hγF, -, h𝒮, H⟩ :=
    exists_terminalInput_expWeight_sum_mark_of_mem_polydisc.{0} (ρ := 1) one_pos le_rfl
  obtain ⟨es, hes0, hes1, hesh, hqe, hcond, -, hĉ⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 N' (by norm_num) (μm := 1) one_pos h𝒮
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  refine ⟨responseScaleConst CF γF, h𝒮, γF, hγF, es, hes0.ne',
    es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)), by positivity, fun t ht y y' ↦ ?_⟩
  have htm : t ∈ Set.univ.pi fun _ : Fin 1 ↦
      Metric.ball (0 : ℂ) (es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ))) :=
    Set.mem_univ_pi.2 fun c ↦ mem_ball_zero_iff.2 ((norm_le_pi_norm t c).trans_lt ht)
  exact (H 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl N' 1 1 one_pos le_rfl le_rfl es hes0.ne'
    (Fin 1) (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh
    (by norm_num) hqe hĉ hcond t htm).2.2.2 y y'

end AbelianGauge

/-- info:
'AbelianGauge.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_chamberInsertion_le_of_weight'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_chamberInsertion_le_of_weight

/-- info:
'AbelianGauge.exists_isUnit_det_and_expWeight_inv_blockedOperatorC_chamberInsertion_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_isUnit_det_and_expWeight_inv_blockedOperatorC_chamberInsertion_le

/-- info:
'AbelianGauge.blockMajorant_inv_blockedOperatorC_le_and_meanFieldC_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockMajorant_inv_blockedOperatorC_le_and_meanFieldC_le

/-- info:
'AbelianGauge.exists_terminalInput_expWeight_sum_mark_of_mem_polydisc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_terminalInput_expWeight_sum_mark_of_mem_polydisc

/-- info:
'AbelianGauge.exists_terminalInput_expWeight_sum_mark_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_terminalInput_expWeight_sum_mark_witness

/-- info:
'AbelianGauge.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_add_le_of_weight'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_add_le_of_weight

/-- info:
'AbelianGauge.terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base
