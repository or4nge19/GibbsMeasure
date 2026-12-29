/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalSeamInsertionInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsBar

/-!
# The field rows at a complex point of the domain

QED3.tex 31a47c5 eq:interacting-global-field-rows (l.17424–17431) at a complex point
`B = 𝒳 + c_θ + A_χ` of the domain `𝒲` (l.17416–17423), with the entry `H_*` of
eq:interacting-terminal-input (l.17394–17396) at `B` and at `-B` from the enlarged inverse at a
complex insertion.

* `AbelianGauge.sum_norm_evalMatrix_chamberPairQuotient_twist_seam_insertion_le_of_short`: the
  rows of both substitution matrices at `B`, a REDUCTION on the short Hölder rows at `±B`.

## References

* QED3.tex 31a47c5: l.17394–17414, l.17416–17431, l.17686–17696.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Kronecker

namespace AbelianGauge

/-- **eq:interacting-global-field-rows at a complex point `B = 𝒳 + c_θ + A_χ`: a REDUCTION on the
short Hölder rows** (QED3.tex 31a47c5 l.17424–17431 on `𝒲`, l.17416–17423; the entries `H_*` and
`δ_{α,A} H_*` (short) of eq:interacting-terminal-input l.17394–17414). PREMISES, named first: the
short Hölder rows `δ_{α,±B} H_k(±B)` on the pairs with `d_X^α < 1`, at most `C` (the entry
`δ_{α,A} H_*` (short), l.17397, at the complex point; the carrier has it at real points near a
gradient, `exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_le`); the terminal input at
the two seams of the characters `±(θ_ν + π)/q`, `‖F_k⁻¹‖ ≤ 𝒮` in the norm of weight one
(l.17409–17413; at every real character by
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`). WEAKER than the print, said
first: the norm of weight one and the constant `4 C` with `C ≥ 2𝒮 e^{3𝔦/2}`, `𝔦 = L^k |q| M`,
for `C^F`; the transport bound `|q| 3 sc M ≤ 1` (the print's `3 M 𝔦 < 1/4` on `𝒲`, l.17423) and
`𝔦 ≤ 1/4`, `146 𝔦 𝒮 ≤ 1/2` are hypotheses; the antiperiodic seam `α_χ = π/q`. At the chamber
data of the stop level, a real twist `θ` and a COMPLEX insertion `𝒳` with `‖𝒳‖ ≤ M`: every column
of both substitution matrices at `B` has sum at most `4 C` (the premises `hH`, `hHb` of
`exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion` at `𝒳 = W + 𝒞`, whose
`B` this is). DISCHARGED: the rows of `H_k(B)` (`sum_norm_meanFieldC_le_of_blockMajorantNorm_inv`
with `‖F_k(B)⁻¹‖ ≤ 2𝒮`,
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_insertion_le`, and the phase
bound `e^{3𝔦/2}`), the rows of `H̄_k(B)` (`sum_norm_barMeanFieldC_le_of_blockMajorantNorm_inv` with
`‖F_k(-B)⁻¹‖ ≤ 2𝒮`: `-B = -𝒳 + A_{-χ'} - ∇(-ω)` by the fine gauge, the enlargement
`isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput` at the seam of `-χ'` and the gauge
covariance), the long pairs and the column form
(`sum_norm_evalMatrix_chamberPairQuotient_le_of_short` at `θ₁ = M`). -/
theorem sum_norm_evalMatrix_chamberPairQuotient_twist_seam_insertion_le_of_short {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) {q : ℝ}
    (hq : q ≠ 0) (θ : Fin 3 → ℝ) (sc : ℕ) (α : ℝ)
    (X B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hB : B = X + ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
    {M : ℝ} (hM : ∀ l, ‖X l‖ ≤ M) (h𝔦 : (L : ℝ) ^ k * |q| * M ≤ 1 / 4) {𝒮 : ℝ} (h𝒮 : 0 ≤ 𝒮)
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
            (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))))⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮 ≤ 1 / 2) (htr : |q| * (3 * sc * M) ≤ 1)
    {C : ℝ} (hC : 2 * 𝒮 * Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) ≤ C)
    (hshort : ∀ x : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2),
      ¬ 1 ≤ (max (ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α →
      ∑ j, ‖(chamberPairQuotient L k sc q α B * meanFieldC (n := 2)
        (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)) x j‖ ≤ C ∧
      ∑ j, ‖(chamberPairQuotient L k sc q α (-B) * barMeanFieldC (n := 2)
        (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)) x j‖ ≤ C) :
    (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (chamberPairQuotient L k sc q α B) i j‖ ≤ 4 * C) ∧
    (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (chamberPairQuotient L k sc q α (-B)) i j‖ ≤ 4 * C) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, 0⟩)
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * M := by positivity
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hb0 : 0 ≤ blockPenaltyCoeff (L : ℝ) k :=
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1.le)).trans (sub_le_blockPenaltyCoeff hL1 hk)
  obtain ⟨-, hSB⟩ := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_insertion_le
    hρ hρ1 L hLo hL k hk N' hμ hq θ X hM h𝔦 h𝒮 hS hsmall
  rw [← hB] at hSB
  have hα : ∀ ν, (fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)
      (Set.powersetCard.ofCard (Finset.card_singleton ν)) = (θ ν + Real.pi) / q := fun ν ↦ by
    change (θ (Set.powersetCard.ofSingleton.symm (Set.powersetCard.ofSingleton ν)) +
      Real.pi) / q = _
    rw [Equiv.symm_apply_apply]
  have hA := linkField_twist_add_chamberSeamField_eq_sub_gradient (T := L ^ k * N')
    (α := fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q) hq θ hα
  have eNeg : -B = (-X + chamberSeamField (L ^ k * N')
      (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)) -
      fun l ↦ (gradient (Pi.single · 1) (-fun y : Fin 3 → ZMod (L ^ k * N') ↦
        -∑ i, θ i / (q * ((L ^ k * N' : ℕ) : ℝ)) * ((y i).val : ℝ)) l : ℂ) := by
    rw [hB, hA]
    funext l
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, chamberSeamField, map_neg,
      Complex.ofReal_neg]
    ring
  obtain ⟨-, hSN⟩ := isUnit_det_blockedOperatorC_chamberInsertion_of_terminalInput hρ hρ1 L hLo hL
    k hk N' hμ q (-fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q) (-X)
    (fun l ↦ by rw [Pi.neg_apply, norm_neg]; exact hM l) h𝔦 h𝒮 hS' hsmall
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
  have hBim : ∀ l, |(B l).im| ≤ M := fun l ↦ by
    have e : (B l).im = (X l).im := by
      rw [hB]
      simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, chamberSeamField, add_zero]
    rw [e]
    exact (Complex.abs_im_le_norm _).trans (hM l)
  have hψ : ∀ x, ‖(chamberSitePhase L k q B x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) ∧
      ‖(((chamberSitePhase L k q B x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) := fun x ↦ by
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
      hLo h𝔦0 (fun b ↦ B (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul_of_nonneg_left (hBim _) (abs_nonneg q)).trans (le_of_eq ?_)
        field_simp) (x, 1)
    refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  have hbC : blockPenaltyCoeff (L : ℝ) k * (2 * 𝒮) *
      Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) ≤ C :=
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
  exact sum_norm_evalMatrix_chamberPairQuotient_le_of_short ρ μ L k N' rfl sc q α B hM0 hBim htr
    hrow hbar hshort

end AbelianGauge
