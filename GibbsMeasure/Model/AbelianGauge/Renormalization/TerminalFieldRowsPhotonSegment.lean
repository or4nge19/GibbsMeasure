/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsPhotonInsertion

/-!
# The field rows on `𝒲` with the real part along the segment

QED3.tex 31a47c5 eq:interacting-global-field-rows (l.17424–17431) at a point
`B = W + 𝒞 + c_θ + A_χ` of the domain `𝒲` (l.17416–17423) whose real part `W` is reached along
the segment of lem:terminal-common-perturbation (l.14879–14882): the inverse at `B` from the
reference `𝒞 + c_θ + A_χ` by the Neumann enlargement along the real field, so that the transport
bound and the phases see the imaginary part `Im 𝒞` alone, as on `𝒲` (`𝔦 = e_* |Im A|_∞ < 1/16`,
`3 M 𝔦 < 1/4`, l.17422–17423).

* `AbelianGauge.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_real_add_le`: the
  enlargement along a real field from an invertible complex reference.
* `AbelianGauge.sum_norm_evalMatrix_chamberPairQuotient_twist_seam_real_add_le_of_short`: the
  column sums of both substitution matrices at `B`, a REDUCTION on the short Hölder rows.
* `AbelianGauge.exists_sum_norm_evalMatrix_chamberPairQuotient_photon_segment_le`: the same at
  the photon point `B = H_k^ph A + 𝒞 + A_χ`, a REDUCTION on the gradient form of
  `W = H_k^ph A - c_θ` and the terminal input at two seams.

## References

* QED3.tex 31a47c5: l.8422–8424, l.14871–14882, l.17394–17431, l.17686–17696, l.18077–18130.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Kronecker

namespace AbelianGauge

/-- **The Neumann enlargement along a real field at the chamber data: a REDUCTION on the
reference inverse** (QED3.tex 31a47c5 eq:interacting-enlarged-inverse l.17686–17696 along the
segment `s 𝒜⁰ + c_θ + 𝒞` of l.14879–14882). PREMISE, named first: at a complex reference `R`
the fine block operator `F_k(R)` is invertible with `‖F_k(R)⁻¹‖ ≤ 𝒮` in the block Schur norm of
weight one. WEAKER than the print, said first: the norm of weight one, not the weight
`e^{γ^F d/2}` of l.17688; the bound `2𝒮` at the given `𝒮`; the segment smallness
`146 L^k |q| M_W 𝒮 ≤ 1/2` at a sup bound `M_W` of the real field (the print bounds the photon
norms of `𝒜⁰`, l.14876–14877). At the chamber data of the stop level (`0 ≤ ρ ≤ 1`, odd
`L > 1`, `k ≥ 1`, any mass and charge), for a field `W` with `Im W = 0` and `‖W‖ ≤ M_W`, and a
reference with `|Im R| ≤ θ₁` and `L^k |q| θ₁ ≤ 1/4`: `F_k(W + R)` is invertible and
`‖F_k(W + R)⁻¹‖ ≤ 2𝒮`. Along the curve `u ↦ u W + R` the bond and site phases see `Im R` only
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment`). -/
theorem isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_real_add_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N' : ℕ)
    [NeZero N'] [NeZero (L ^ k * N')] (μ q : ℝ)
    (W R : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (hW : ∀ l, (W l).im = 0)
    {Mw : ℝ} (hMw : ∀ l, ‖W l‖ ≤ Mw) {θ₁ : ℝ} (hR : ∀ l, |(R l).im| ≤ θ₁)
    (hθ₁ : (L : ℝ) ^ k * |q| * θ₁ ≤ 1 / 4) {𝒮 : ℝ} (h𝒮 : 0 ≤ 𝒮)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q R)
      (chamberSitePhase L k q R)).det)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q R)
          (chamberSitePhase L k q R))⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * Mw) * 𝒮 ≤ 1 / 2) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (W + R))
      (chamberSitePhase L k q (W + R))).det ∧
    (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (W + R))
          (chamberSitePhase L k q (W + R)))⁻¹ : ℝ) ≤ 2 * 𝒮 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1.le
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw ⟨0, 0⟩)
  have hθ0 : 0 ≤ θ₁ := (abs_nonneg _).trans (hR ⟨0, 0⟩)
  have hε : 0 ≤ (L : ℝ) ^ k * |q| * Mw := by positivity
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * θ₁ := by positivity
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hηε : ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mw) = |q| * Mw := by
    push_cast
    field_simp
  have hqθ : |q| * θ₁ ≤ 1 / 4 :=
    calc |q| * θ₁ ≤ (L : ℝ) ^ k * (|q| * θ₁) :=
          le_mul_of_one_le_left (by positivity) hLk1
      _ = (L : ℝ) ^ k * |q| * θ₁ := by ring
      _ ≤ 1 / 4 := hθ₁
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1 hk
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k := hbm0.trans_le hbm
  have him : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ l,
      |q * (((u : ℂ) • W + R) l).im| ≤ |q| * θ₁ := by
    intro u _ l
    have e : (((u : ℂ) • W + R) l).im = (R l).im := by
      simp [hW]
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left (hR l) (abs_nonneg _)
  have hcb : ∀ b, ‖Complex.I * q * W (LatticeLink.equivCubicalCell.symm b)‖ ≤ |q| * Mw :=
    fun b ↦ by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact mul_le_mul_of_nonneg_left (hMw _) (abs_nonneg _)
  have hcε : ∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * N'))
      (fun b ↦ Complex.I * q * W (LatticeLink.equivCubicalCell.symm b)) x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mw) := fun x ↦ by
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
      ‖(chamberSitePhase L k q ((u : ℂ) • W + R) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ∧
      ‖(((chamberSitePhase L k q ((u : ℂ) • W + R) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) := by
    intro u hu x
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        hLo h𝔦0
      (fun b ↦ ((u : ℂ) • W + R) (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him u hu _).trans (le_of_eq ?_)
        field_simp) (x, 1)
    refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  have hd : ∀ x : Fin 3 → ZMod (L ^ k * N'), ((L ^ k : ℕ) : ℝ)⁻¹ * ‖Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mw)) := by
    intro x
    have key : ‖nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * ((L : ℝ) ^ k * Mw) := by
      rw [nestedPhaseMap_apply]
      refine (norm_complexExtend_nestedContourSumₗ_le_of_block (ZMod.torusCast (L ^ k * N'))
        hLo k (ZMod.torusLift x)
        (A := latticeLinkField fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) hMw0
        fun z ν _ ↦ hMw _).trans ?_
      rw [Fintype.card_fin]
      push_cast
      nlinarith
    have h1 : ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * ((L : ℝ) ^ k * |q| * Mw) := by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact (mul_le_mul_of_nonneg_left key (abs_nonneg _)).trans_eq (by ring)
    calc _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (3 / 2 * ((L : ℝ) ^ k * |q| * Mw)) :=
          mul_le_mul_of_nonneg_left h1 hη.le
      _ = 3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mw)) := by ring
  have hsm' : 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mw)) * 𝒮 ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsmall hη.le
    calc 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mw)) * 𝒮 =
          ((L ^ k : ℕ) : ℝ)⁻¹ * (146 * ((L : ℝ) ^ k * |q| * Mw) * 𝒮) := by ring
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
    (z := linkPhaseC q R)
    (c := fun b ↦ Complex.I * q * W (LatticeLink.equivCubicalCell.symm b))
    (εc := ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mw)) (mul_nonneg hη.le hε)
    (Real.exp_pos _).le (by positivity) hθh hθ₁ hcε hhop
    (chamberSitePhase L k q R)
    (U := fun r x ↦ Units.mk0 (Complex.exp (r * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)))) (Complex.exp_ne_zero _))
    (fun x ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1))
    (fun _ _ ↦ rfl) hd
    (fun u hu x _ ↦ by
      rw [← linkPhaseC_smul_add q W R (u : ℂ)]
      unfold bondPhaseC
      split_ifs
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqθ)).1
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqθ)).2
      · rw [norm_one]
        exact Real.one_le_exp (by norm_num))
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q W R (u : ℂ)]
      exact (hψb u hu x).1)
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q W R (u : ℂ)]
      exact (hψb u hu x).2)
    h𝒮 hF hS hsm' (T := 1) ⟨zero_le_one, le_rfl⟩
  have e1 : (fun l ↦ linkPhaseC q R l * Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * W (LatticeLink.equivCubicalCell.symm l)))) = linkPhaseC q (W + R) := by
    rw [Complex.ofReal_one, ← linkPhaseC_smul_add q W R 1, one_smul]
  have e2 : (chamberSitePhase L k q R * fun x ↦ Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)))) (Complex.exp_ne_zero _)) =
      chamberSitePhase L k q (W + R) := by
    rw [Complex.ofReal_one, ← chamberSitePhase_smul_add L k q W R 1, one_smul]
  rw [e1, e2] at key
  exact key

/-- **eq:interacting-global-field-rows at `B = W + 𝒞 + c_θ + A_χ` with the real part along the
segment: a REDUCTION on the short Hölder rows** (QED3.tex 31a47c5 l.17424–17431 on `𝒲`,
l.17416–17423; the entries `H_*`, `δ_{α,A} H_*` (short) of eq:interacting-terminal-input
l.17394–17414; the segment of l.14879–14882). PREMISES, named first: the short Hölder rows
`δ_{α,±B} H_k(±B)` on the pairs with `d_X^α < 1`, at most `C`; the terminal input at the two
seams of the characters `±(θ_ν + π)/q`, `‖F_k⁻¹‖ ≤ 𝒮₀` in the norm of weight one
(l.17409–17413). WEAKER than the print, said first: the norm of weight one and the constant
`4 C` with `C ≥ 2𝒮 e^{3𝔦/2}`, `𝔦 = L^k |q| θ₁`, for `C^F`; the reference smallness
`L^k |q| M ≤ 1/4`, `146 L^k |q| M 𝒮₀ ≤ 1/2` at the sup bound `M` of the complex part `𝒞` (the
print: `𝒞 ∈ 𝔛_*`, l.8422–8424); the segment smallness `146 L^k |q| M_W 𝒮 ≤ 1/2`, `2𝒮₀ ≤ 𝒮` at a
sup bound `M_W` of the real part `W`; the antiperiodic seam `α_χ = π/q`. The transport bound and
the phases see the imaginary part alone: `|Im 𝒞| ≤ θ₁`, `L^k |q| θ₁ ≤ 1/4`, `|q| 3 sc θ₁ ≤ 1`
(the print's `3 M 𝔦 < 1/4` on `𝒲`, l.17423, at `sc = L^k M`). Conclusion: every column of both
substitution matrices at `B` has sum at most `4 C`. DISCHARGED: the inverse at `B` from the
reference (`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_insertion_le`) along
`W` (`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_real_add_le`); the inverse at `-B` by
the fine gauge `-B = -W + (-𝒞 + A_{-χ'}) - ∇(-ω)`, the reference at `-𝒞 + A_{-χ'}`
(`isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput`), the segment along `-W` and the
gauge covariance; the rows of `H_k(B)`, `H̄_k(B)` and the column form
(`sum_norm_evalMatrix_chamberPairQuotient_le_of_short` at `θ₁`). -/
theorem sum_norm_evalMatrix_chamberPairQuotient_twist_seam_real_add_le_of_short {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) {q : ℝ}
    (hq : q ≠ 0) (θ : Fin 3 → ℝ) (sc : ℕ) (α : ℝ)
    (W C B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hB : B = W + (C + ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
    (hW : ∀ l, (W l).im = 0) {Mw : ℝ} (hMw : ∀ l, ‖W l‖ ≤ Mw)
    {M : ℝ} (hM : ∀ l, ‖C l‖ ≤ M) (h𝔦 : (L : ℝ) ^ k * |q| * M ≤ 1 / 4)
    {θ₁ : ℝ} (hCim : ∀ l, |(C l).im| ≤ θ₁) (hθ₁ : (L : ℝ) ^ k * |q| * θ₁ ≤ 1 / 4)
    {𝒮₀ : ℝ} (h𝒮₀ : 0 ≤ 𝒮₀)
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
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮₀)
    (hS' : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N')
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N')
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤ 𝒮₀)
    (hsm₀ : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮₀ ≤ 1 / 2) {𝒮 : ℝ} (h2𝒮 : 2 * 𝒮₀ ≤ 𝒮)
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * Mw) * 𝒮 ≤ 1 / 2) (htr : |q| * (3 * sc * θ₁) ≤ 1)
    {Cr : ℝ} (hC : 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ≤ Cr)
    (hshort : ∀ x : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2),
      ¬ 1 ≤ (max (ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α →
      ∑ j, ‖(chamberPairQuotient L k sc q α B * meanFieldC (n := 2)
        (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)) x j‖ ≤ Cr ∧
      ∑ j, ‖(chamberPairQuotient L k sc q α (-B) * barMeanFieldC (n := 2)
        (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)) x j‖ ≤ Cr) :
    (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (chamberPairQuotient L k sc q α B) i j‖ ≤ 4 * Cr) ∧
    (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (chamberPairQuotient L k sc q α (-B)) i j‖ ≤ 4 * Cr) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hθ0 : 0 ≤ θ₁ := (abs_nonneg _).trans (hCim ⟨0, 0⟩)
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * θ₁ := by positivity
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hb0 : 0 ≤ blockPenaltyCoeff (L : ℝ) k :=
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1.le)).trans (sub_le_blockPenaltyCoeff hL1 hk)
  have h𝒮 : 0 ≤ 𝒮 := by linarith
  obtain ⟨hFr, hSr⟩ :=
    isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_insertion_le hρ hρ1 L hLo
      hL k hk N' hμ hq θ C hM h𝔦 h𝒮₀ hS hsm₀
  obtain ⟨R0, hR0⟩ : ∃ R0 : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      R0 = C + ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
        chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q) := ⟨_, rfl⟩
  rw [← hR0] at hFr hSr
  have hRim : ∀ l, |(R0 l).im| ≤ θ₁ := fun l ↦ by
    have e : (R0 l).im = (C l).im := by
      rw [hR0]
      simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, chamberSeamField, add_zero]
    rw [e]
    exact hCim l
  obtain ⟨-, hSB⟩ := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_real_add_le hρ hρ1
    L hLo hL k hk N' μ q W R0 hW hMw hRim hθ₁ h𝒮 hFr (hSr.trans h2𝒮) hsmall
  rw [hR0, ← hB] at hSB
  have hα : ∀ ν, (fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)
      (Set.powersetCard.ofCard (Finset.card_singleton ν)) = (θ ν + Real.pi) / q := fun ν ↦ by
    change (θ (Set.powersetCard.ofSingleton.symm (Set.powersetCard.ofSingleton ν)) +
      Real.pi) / q = _
    rw [Equiv.symm_apply_apply]
  have hA := linkField_twist_add_chamberSeamField_eq_sub_gradient (T := L ^ k * N')
    (α := fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q) hq θ hα
  have eNeg : -B = (-W + (-C + chamberSeamField (L ^ k * N')
      (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))) -
      fun l ↦ (gradient (Pi.single · 1) (-fun y : Fin 3 → ZMod (L ^ k * N') ↦
        -∑ i, θ i / (q * ((L ^ k * N' : ℕ) : ℝ)) * ((y i).val : ℝ)) l : ℂ) := by
    rw [hB, hA]
    funext l
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, chamberSeamField, map_neg,
      Complex.ofReal_neg]
    ring
  have hCn : ∀ l, ‖(-C) l‖ ≤ M := fun l ↦ by
    rw [Pi.neg_apply, norm_neg]
    exact hM l
  obtain ⟨hFn, hSn⟩ := isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput hρ hρ1 L
    hLo hL k hk N' hμ q (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q) (-C)
    hCn h𝔦 h𝒮₀ hS' hsm₀
  have hRn : ∀ l, |((-C + chamberSeamField (L ^ k * N')
      (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)) l).im| ≤ θ₁ :=
    fun l ↦ by
      have e : ((-C + chamberSeamField (L ^ k * N')
          (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)) l).im =
          -(C l).im := by
        simp only [Pi.add_apply, Pi.neg_apply, Complex.add_im, Complex.neg_im,
          chamberSeamField, Complex.ofReal_im, add_zero]
      rw [e, abs_neg]
      exact hCim l
  have hWn : ∀ l, ((-W) l).im = 0 := fun l ↦ by
    rw [Pi.neg_apply, Complex.neg_im, hW l, neg_zero]
  have hMwn : ∀ l, ‖(-W) l‖ ≤ Mw := fun l ↦ by
    rw [Pi.neg_apply, norm_neg]
    exact hMw l
  obtain ⟨-, hSN⟩ := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_real_add_le hρ hρ1
    L hLo hL k hk N' μ q (-W) _ hWn hMwn hRn hθ₁ h𝒮 hFn (hSn.trans h2𝒮) hsmall
  have hc : ∀ (f : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) → ℝ)
      (a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)),
      ‖((Circle.toUnits (Circle.exp (f a)) : ℂˣ) : ℂ)‖ = 1 := fun f a ↦ by
    simp only [Circle.toUnits_apply, Units.val_mk0, Circle.norm_coe]
  have hSnegB : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (-B))
        (chamberSitePhase L k q (-B)))⁻¹ : ℝ) ≤ 2 * 𝒮 := by
    rw [eNeg]
    simp only [siteCast_rfl] at hSN ⊢
    rw [blockedOperatorC_chamber_sub_gradient L k N' ρ ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
      μ q hη.ne', Matrix.blockMajorantNorm_inv_diagonal_inv_mul_mul_diagonal _ _ _ _ (hc _)]
    exact hSN
  rw [linkPhaseC_neg, chamberSitePhase_neg] at hSnegB
  have hBim : ∀ l, |(B l).im| ≤ θ₁ := fun l ↦ by
    have e : (B l).im = (C l).im := by
      rw [hB]
      simp only [Pi.add_apply, Complex.add_im, hW l, Complex.ofReal_im, chamberSeamField,
        add_zero, zero_add]
    rw [e]
    exact hCim l
  have hψ : ∀ x, ‖(chamberSitePhase L k q B x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ∧
      ‖(((chamberSitePhase L k q B x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) := fun x ↦ by
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
      hLo h𝔦0 (fun b ↦ B (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul_of_nonneg_left (hBim _) (abs_nonneg q)).trans (le_of_eq ?_)
        field_simp) (x, 1)
    refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  have hbC : blockPenaltyCoeff (L : ℝ) k * (2 * 𝒮) *
      Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ≤ Cr :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hb1)
      (Real.exp_pos _).le).trans hC
  have hrow := fun a ↦ (sum_norm_meanFieldC_le_of_blockMajorantNorm_inv
    (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) μ (linkPhaseC q B)
    (chamberSitePhase L k q B) sum_smul_bondDirection_standard hη hb0 (Real.exp_pos _).le
    (fun x ↦ (hψ x).2) hSB a).trans hbC
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, -⟩ := chamberChargeConj_spec
  have h2' : -(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) = 1 := by
    rw [neg_mul, h2, neg_neg]
  have hI : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
  have hV : ∀ i, ∑ j, ‖(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) i j‖ ≤ 1 := fun i ↦
    (sum_norm_fromBlocks_smul_pauli_one_apply Complex.norm_I hI i).le
  have hV' : ∀ i, ∑ j, ‖(-(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) i j‖ ≤ 1 := fun i ↦ by
    simpa only [Matrix.neg_apply, norm_neg] using hV i
  have hbar := fun a ↦ (sum_norm_barMeanFieldC_le_of_blockMajorantNorm_inv
    (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) μ (linkPhaseC q B)
    (chamberSitePhase L k q B) sum_smul_bondDirection_standard hη hb0 h1 h2' (fun ν ↦ h3 ν) hV
    hV' (Real.exp_pos _).le (fun x ↦ (hψ x).1) hSnegB a).trans hbC
  exact sum_norm_evalMatrix_chamberPairQuotient_le_of_short ρ μ L k N' rfl sc q α B hθ0 hBim htr
    hrow hbar hshort

/-- **eq:interacting-global-field-rows at the photon point with the real part along the segment
and the imaginary part alone in the transport: a REDUCTION** (QED3.tex 31a47c5 l.17424–17431 at
`B = H_k^ph A + 𝒞 + A_χ`, the point of prop:interacting-factor l.18110–18120, on `𝒲`,
l.17416–17423; the segment of l.14879–14882). PREMISES, named first: the gradient form of
`W = H_k^ph A - c_θ` on the cube neighbourhoods, `q W` within `δ ≤ c_δ L^{-k}` of `d g_j` (the
real part in `R̃_*`, l.17416–17418); the terminal input at the two seams of the characters
`±(θ_ν + π)/q`, `‖F_k⁻¹‖ ≤ 𝒮₀` in the norm of weight one (l.17409–17413; at every real character
by `exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`). WEAKER than the print,
said first: the norm of weight one; the existential constants `𝒮_H`, `M₀`, `c_δ` of
`exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_add_le` (not the calibrated `C^F`,
l.17382–17386) and the constant `4 C` with `C ≥ 𝒮_H`, `C ≥ 2𝒮 e^{3𝔦/2}`, `𝔦 = L^k |q| θ₁`; the
smallness `|q| M L^k ≤ c_δ`, `L^k |q| M ≤ 1/4`, `146 L^k |q| M 𝒮₀ ≤ 1/2` at the sup bound `M` of
`𝒞` (the print: `𝒞 ∈ 𝔛_*`, l.8422–8424); the photon-bond charges of `i q W` at most
`L^{-k} ε_B` with `146 ε_B 𝒮 ≤ 1/2` and `2𝒮₀ ≤ 𝒮`, the segment smallness of
`exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion`; `ρ > 0`, the reference
mass `0 < μ ≤ 1`; the antiperiodic seam `α_χ = π/q`. The transport bound and the phases see the
imaginary part alone: `|Im 𝒞| ≤ θ₁`, `L^k |q| θ₁ ≤ 1/4`, `|q| 3 sc θ₁ ≤ 1`; at `sc = L^k M` the
last reads `3 M 𝔦 ≤ 1`, which the print's `3 M 𝔦 < 1/4` on `𝒲` (l.17423) gives with room `4`.
Conclusion: verbatim the premises `hH`, `hHb` of
`exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion` at `C₀ = 4 C`. The
constants are chosen before `L`, `k`, `N`, the mass, the window, the charge, the twist and the
fields. -/
theorem exists_sum_norm_evalMatrix_chamberPairQuotient_photon_segment_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮H : ℝ, 1 ≤ 𝒮H ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N] {T : ℕ}
      [NeZero T] (hT : T = L ^ k * N), ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ θ : Fin 3 → ℝ,
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
        (W : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ),
      (∀ l, (W l : ℂ) = chamberPhotonField L k N hT A l - ((θ l.dir / (q * T) : ℝ) : ℂ)) →
      ∀ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * W ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) →
      ∀ (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (M : ℝ), (∀ l, ‖C l‖ ≤ M) →
      |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      ∀ εB : ℝ, (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
        (chamberPhotonField L k N hT A - fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
          ((θ l'.dir / (q * T) : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) →
      ∀ 𝒮₀ : ℝ, 0 ≤ 𝒮₀ →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮₀ →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))
          (chamberSitePhase L k q (chamberSeamField T
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤ 𝒮₀ →
      (L : ℝ) ^ k * |q| * M ≤ 1 / 4 → 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮₀ ≤ 1 / 2 →
      ∀ 𝒮 : ℝ, 2 * 𝒮₀ ≤ 𝒮 → 146 * εB * 𝒮 ≤ 1 / 2 →
      ∀ θ₁ : ℝ, (∀ l, |(C l).im| ≤ θ₁) → (L : ℝ) ^ k * |q| * θ₁ ≤ 1 / 4 →
      |q| * (3 * sc * θ₁) ≤ 1 →
      ∀ Cr : ℝ, 𝒮H ≤ Cr → 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ≤ Cr →
      (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q (chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q)))
        (chamberPairQuotient L k sc q α (chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q)) i j‖ ≤ 4 * Cr) ∧
      (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q (chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q)))
        (chamberPairQuotient L k sc q α (-(chamberPhotonField L k N hT A + C +
          chamberSeamField T fun _ ↦ Real.pi / q))) i j‖ ≤ 4 * Cr) := by
  obtain ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, H⟩ :=
    exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_add_le hρ hα0 hα1
  refine ⟨𝒮H, h𝒮H, M₀, cδ, hcδ, fun L _ hLo hL k hk N _ T _ hT μ hμ hμ1 q hq θ sc K' _ hNK
    hdvd hodd hN3 h4 hMsc A W hWdef g δ hδ hδℓ hW C M hM h𝔦' εB hcε 𝒮₀ h𝒮₀ hS hS' h𝔦 hsm₀
    𝒮 h2𝒮 hsmall θ₁ hCim hθ₁ htr Cr hCH hCr ↦ ?_⟩
  subst hT
  have hRl : ∀ (y : Fin 3 → ZMod (L ^ k * N)) (ν : Fin 3),
      LatticeLink.equivCubicalCell.symm (linkEquiv (y, ν)) =
        (⟨y, ν⟩ : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3)) := fun y ν ↦ by
    simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      LatticeLink.equivProd_symm_apply]
  have hWb : ∀ l, |q| * ‖(W l : ℂ)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB := fun l ↦ by
    have h := norm_le_of_forall_norm_bondChargeC_le (ZMod.torusCast (L ^ k * N)) hcε l.site
      l.dir
    rw [hRl, Pi.sub_apply, ← hWdef, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real q, Real.norm_eq_abs] at h
    exact h
  have hq0 : 0 < |q| := abs_pos.2 hq
  have hMw : ∀ l, ‖(W l : ℂ)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB / |q| := fun l ↦ by
    rw [le_div_iff₀ hq0, mul_comm ‖(W l : ℂ)‖ |q|]
    exact hWb l
  have hεw : (L : ℝ) ^ k * |q| * (((L ^ k : ℕ) : ℝ)⁻¹ * εB / |q|) = εB := by
    have hLk0 : (L : ℝ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
    rw [Nat.cast_pow]
    calc (L : ℝ) ^ k * |q| * (((L : ℝ) ^ k)⁻¹ * εB / |q|) =
        ((L : ℝ) ^ k * ((L : ℝ) ^ k)⁻¹) * (|q| * |q|⁻¹) * εB := by ring
      _ = εB := by rw [mul_inv_cancel₀ hLk0, mul_inv_cancel₀ hq0.ne', one_mul, one_mul]
  have hBe : chamberPhotonField L k N rfl A + C +
      chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / q) =
      (fun l ↦ (W l : ℂ)) + (C + ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) : ℝ) : ℂ)) +
        chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q)) := by
    funext l
    simp only [Pi.add_apply, hWdef]
    ring
  have hBe2 : (fun l ↦ ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) + W l +
      CubicalCochain.seam (n := fun _ ↦ L ^ k * N) (fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) + C l) =
      chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q := by
    rw [hBe]
    funext l
    simp only [Pi.add_apply, chamberSeamField]
    push_cast
    ring
  refine sum_norm_evalMatrix_chamberPairQuotient_twist_seam_real_add_le_of_short hρ.le hρ1 L
    hLo hL k hk N hμ hq θ sc α (fun l ↦ (W l : ℂ)) C _ hBe (fun l ↦ Complex.ofReal_im _) hMw
    hM h𝔦 hCim hθ₁ h𝒮₀ hS hS' hsm₀ h2𝒮 (by rw [hεw]; exact hsmall) htr hCr fun x hx ↦ ?_
  have h := H L hLo hL k hk N rfl μ hμ.le hμ1 sc K' hNK hdvd hodd hN3 h4 hMsc q
    (fun ν ↦ θ ν / (q * ((L ^ k * N : ℕ) : ℝ))) (fun _ ↦ Real.pi / q) W
    (fun l ↦ θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) + W l +
      CubicalCochain.seam (n := fun _ ↦ L ^ k * N) (fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell l)) (fun l ↦ rfl) g δ hδ hδℓ hW C M hM h𝔦' x hx
  rw [hBe2] at h
  exact ⟨h.1.trans hCH, h.2.trans hCH⟩

end AbelianGauge
