/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsHolder
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPerturbationInteraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairWindow
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberPhotonDomainFlat

/-!
# The evaluated interaction at a constant photon field

At zero running mass, the interaction is the substituted polymer sum. This file bounds
its coefficient norm by the norm of the actual pair activity, with exactly one factor
`K_pol` per cube, as in QED3_supplement.tex Step 9, l.4596–4600. Both substitution rows,
the domain admission and the polymer count are discharged. The geometric window is
explicit; the constants are the carrier's field-row constants, before the block factor.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm ZMod

namespace AbelianGauge

open Extraction Polymer

/-- At every constant real photon field, the zero-mass interaction of any pair activity
has norm at most `‖E‖ K_pol (N/M)³`, at weight `C₀⁻¹ q^(-1/4+ε)`. The constants
`C₀ ≥ 1` and `M₀` depend only on `ρ > 0` and `0 ≤ α < 1`. The geometric window and
`M₀ ≤ M` are explicit. No bound on the activity and no domain or row premise is assumed. -/
theorem exists_weightedCoeffNorm_chamberStepInteraction_dirConst_le {ρ α : ℝ}
    (hρ : 0 < ρ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ M₀ : ℝ,
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L →
      ∀ (k N M K' : ℕ) [NeZero N] [NeZero M] [NeZero K'], 1 ≤ k →
      M * K' = N → Odd M → 4 < M → 3 * M + 1 ≤ N →
      13 * ((2 * L + 1) * M) ≤ 3 * N → M₀ ≤ M →
      ∀ (μ q ε κ : ℝ), 0 ≤ μ → μ ≤ 1 → ∀ hq : 0 < q, q ≤ 1 → 0 ≤ ε → decay₀ ≤ κ →
      ∀ [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ k * N) (L ^ k * M) (Fin 2 ⊕ Fin 2))],
      haveI := fact_activityLegWeight_pos
        (N := L ^ k * N) (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (ε := ε) hq
      ∀ (E : chamberRealActivitySpace (L ^ k) N M K' q ε α κ ((L : ℝ) * M))
        (f : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (fun _ ↦ C₀⁻¹ * q ^ (-1 / 4 + ε))
        (chamberStepInteraction ρ μ L k N (L ^ k * M) rfl
          (fun x ↦ cubeIndex (L ^ k * M) K' x.1) q α αχ 0 (connectedPolymers K')
          (extendFamily _ E.1.1) (chamberPhotonField L k N rfl (fun l ↦ f l.dir)) 0) ≤
        ‖E‖ * (count₀ * (K' : ℝ) ^ 3) := by
  obtain ⟨S, hS, M₀, cδ, hcδ, H⟩ :=
    exists_sum_norm_evalMatrix_chamberPairQuotient_stepData_le hρ hα0 hα1
  refine ⟨4 * S, by linarith, M₀, ?_⟩
  intro L _ hLo hL k N M K' _ _ _ hk hNK hMo hM4 hN3 hN13 hM₀ μ q ε κ hμ hμ1 hq hq1
    hε hκ _ _
  have := fact_activityLegWeight_pos
    (N := L ^ k * N) (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (ε := ε) hq
  intro E f αχ
  let bE := stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) L)
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hLkr : (0 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hC : 0 < 4 * S := by linarith
  have hsc : (L ^ k * M) * K' = L ^ k * N := by rw [mul_assoc, hNK]
  have hodd : Odd (L ^ k * M / L ^ k) := by
    rw [Nat.mul_div_cancel_left M hLk]
    exact hMo
  have h3 : 3 * (L ^ k * M) + L ^ k ≤ L ^ k * N := by nlinarith
  have h4 : 4 * L ^ k < L ^ k * M := by nlinarith
  have hMrow : M₀ * ((L ^ k : ℕ) : ℝ) ≤ ((L ^ k * M : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hM₀ hLkr
  have hB : chamberPhotonField L k N rfl (fun l ↦ f l.dir) + 0 +
      chamberSeamField (L ^ k * N) αχ = fun l ↦
        ((((L : ℝ) ^ k)⁻¹ * f l.dir +
          CubicalCochain.seam (n := fun _ ↦ L ^ k * N) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := by
    have hz : chamberPhotonField L k N rfl 0 = 0 := by
      funext l
      simp [chamberPhotonField]
    rw [show (fun l ↦ f l.dir) = (0 : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) +
        fun l ↦ f l.dir by simp, chamberPhotonField_add_dirConst, hz]
    funext l
    simp [chamberSeamField]
  have hrows := H L hLo hL k hk N rfl μ hμ hμ1 (L ^ k * M) K' hsc
    (dvd_mul_right _ _) hodd h3 h4 hMrow q (fun ν ↦ ((L : ℝ) ^ k)⁻¹ * f ν) αχ 0
    (fun l ↦ ((L : ℝ) ^ k)⁻¹ * f l.dir + CubicalCochain.seam
      (n := fun _ ↦ L ^ k * N) αχ (LatticeLink.equivCubicalCell l))
    (fun l ↦ by simp) (fun _ _ ↦ 0) 0 le_rfl (by simp; exact hcδ.le) (by simp)
  have hA := mem_chamberPhotonDomain_of_curl_eq_zero hα0 hα1 L hLo bE k N M (NeZero.pos M)
    hN13 hq ε (fun l ↦ f l.dir) (curl_dirConst _ f)
  have hζ := prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain L k N M hq
    (Real.rpow_pos_of_pos hq (-1 + 2 * ε)) (Real.rpow_pos_of_pos hq (-1 + 3 * ε)) hA
  have hn := chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le hq E le_rfl
  have hn' : activityNorm
      (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
      κ (size K')
      (connectionDomain (ι := Fin 3) (L ^ k) N M ((L : ℝ) * M) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
        (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)))
      (extendFamily _ E.1.1) ≤ ENNReal.ofReal ‖E‖ := by
    rw [← activityNorm_restrictFamily, restrictFamily_extendFamily]
    exact hn
  have hw : ∀ g : ActivityLeg (L ^ k * N) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      4 * S * ((4 * S)⁻¹ * q ^ (-1 / 4 + ε)) ≤
        activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1 := by
    intro g
    rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
    rcases (ofLex g).1 with ξ | ζ
    · exact Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith)
    · exact le_rfl
  have hne : ∀ Z ∈ connectedPolymers K', Z.Nonempty := by
    intro Z hZ
    obtain ⟨⟨x, hx⟩⟩ := (mem_connectedPolymers.1 hZ).nonempty
    exact ⟨x, hx⟩
  have hcount : ∀ c, ∑ Z ∈ connectedPolymers K' with c ∈ Z,
      Real.exp (-κ * size K' Z) ≤ count₀ := by
    intro c
    exact sum_exp_neg_mul_size_le c _ (fun Z hZ ↦
      ⟨(mem_filter.1 hZ).2, mem_connectedPolymers.1 (mem_filter.1 hZ).1⟩) hκ
  have hI := weightedCoeffNorm_chamberStepInteraction_le ρ μ L k N (L ^ k * M) rfl
    (fun x ↦ cubeIndex (L ^ k * M) K' x.1) q α αχ 0 (connectedPolymers K')
    (extendFamily _ E.1.1) (chamberPhotonField L k N rfl (fun l ↦ f l.dir)) 0 hn' hζ
    (M₀ := 0) (by simp) (norm_nonneg E)
    (mul_nonneg (inv_nonneg.2 hC.le) (Real.rpow_pos_of_pos hq _).le) hC.le
    (by rw [hB]; exact hrows.1) (by rw [hB]; exact hrows.2) hw hne hcount
  simpa only [mul_zero, zero_mul, zero_add, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow] using hI

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.exists_weightedCoeffNorm_chamberStepInteraction_dirConst_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_weightedCoeffNorm_chamberStepInteraction_dirConst_le
