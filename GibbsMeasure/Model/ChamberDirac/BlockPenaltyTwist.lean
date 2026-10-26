/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockOperator
public import GibbsMeasure.Model.ChamberDirac.BlockTwist
public import GibbsMeasure.Model.ChamberDirac.FreePressureError

/-!
# Twist dependence of the coarse block determinant

Blocking changes a fine determinant ratio by the inverse ratio of the penalized determinants.
The block maps may vary with the connection. On a torus, the exact mesh rescaling identifies
that correction with the block Bloch determinant already controlled by `BlockTwist`.

For doubled Hermitian Clifford spins in dimensions two and three, the coarse real log-ratio
is bounded by `C * -log (1 - exp (-κ μ J)) + K * J^(d-4) * exp (-g J)`, uniformly in the
fine-cell side `ℓ`, both offsets, `0 < μ ≤ 1`, and a fixed positive penalty interval. The proof
uses the existing `blockPenaltyDirac`, including its actual phase-dependent averaging maps.
-/

@[expose] public section

noncomputable section

open Matrix Finset Real
open scoped ComplexOrder

namespace AffineSignedPerm

section General

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {s B : Type*} [DecidableEq s] [Fintype s] [DecidableEq B] [Fintype B]
  (p : (Fin (n + 1) → ℤ) →+ X) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- The chamber coarse operator is the native terminal Schur complement with its actual
block average and reverse map. -/
theorem blockPenaltyDirac_eq_terminalCoarseMaps
    (β : X × SignedPerm (Fin (n + 1)) → B) (φ : X × SignedPerm (Fin (n + 1)) → Circle)
    (γ : Fin (n + 1) → Matrix s s ℂ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (b : ℝ) :
    blockPenaltyDirac p w ρ M β φ γ u b = ChamberDirac.terminalCoarseMaps
      (chamberDirac p γ w ρ M u) (blockAverage β φ) (blockLift β φ) b := by
  rw [ChamberDirac.terminalCoarseMaps_eq, ChamberDirac.terminalFineMaps,
    blockLift_mul_blockAverage]
  rfl

/-- The log-norm determinant correction for two connections and two averaging maps. -/
theorem log_norm_det_blockPenaltyDirac_div
    (β β₀ : X × SignedPerm (Fin (n + 1)) → B)
    (φ φ₀ : X × SignedPerm (Fin (n + 1)) → Circle)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < M - ρ / 2 * ∑ i, w i)
    {b : ℝ} (hb : 0 < b) (u u₀ : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    Real.log ‖(blockPenaltyDirac p w ρ M β φ γ u b).det /
      (blockPenaltyDirac p w ρ M β₀ φ₀ γ u₀ b).det‖ =
      Real.log ‖(chamberDirac p γ w ρ M u).det / (chamberDirac p γ w ρ M u₀).det‖ -
        Real.log ‖(chamberDirac p γ w ρ M u + (b : ℂ) • blockMean β φ).det /
          (chamberDirac p γ w ρ M u₀ + (b : ℂ) • blockMean β₀ φ₀).det‖ := by
  have hR (u) := (isUnit_iff_isUnit_det _).mp (isUnit_chamberDirac p w ρ M hγ hρ hw hm u)
  have hF (β : X × SignedPerm (Fin (n + 1)) → B) (φ) (u) :=
    (isUnit_iff_isUnit_det _).mp
      (isUnit_chamberDirac_add_smul_blockMean p w ρ M β φ hγ hρ hw hm hb.le u)
  have hF' (β : X × SignedPerm (Fin (n + 1)) → B) (φ) (u) :
      IsUnit (ChamberDirac.terminalFineMaps (chamberDirac p γ w ρ M u)
        (blockAverage β φ) (blockLift β φ) b).det := by
    simpa only [ChamberDirac.terminalFineMaps, blockLift_mul_blockAverage] using hF β φ u
  simpa only [← blockPenaltyDirac_eq_terminalCoarseMaps,
    ChamberDirac.terminalFineMaps, blockLift_mul_blockAverage] using
    ChamberDirac.log_norm_det_terminalCoarseMaps_div hb.ne' (hR u) (hR u₀)
      (hF' β φ u) (hF' β₀ φ₀ u₀)

end General

section Torus

variable {n ℓ J : ℕ} [NeZero ℓ] [NeZero J] {s : Type*} [Fintype s] [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)

omit [Fintype s] in
/-- The periodic block operator equals the chamber matrix with mesh-scaled weights and its
actual phase-dependent block mean. -/
theorem blockTorusOperator_eq_chamberDirac_add_blockMean (θ : Fin (n + 1) → ℝ) :
    let e := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
    blockTorusOperator p γ w ρ μ b θ =
      chamberDirac p γ ((ℓ : ℝ) • w) ρ ((ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ)
        (constantLink fun ν ↦ θ ν / ℓ) + (b : ℂ) •
          blockMean (fun v ↦ (e v).1) (fun v ↦ cellPhaseCircle ℓ θ (e v).2) := by
  rw [chamberDirac_smul_weights_add_mass]
  simp only [blockTorusOperator, cellPhase_ofReal, blockMean, Complex.ofReal_natCast]

/-- The common mesh factor cancels from ratios of fine determinants. -/
theorem det_chamberDirac_mesh_div (θ θ' : Fin (n + 1) → ℝ) :
    (chamberDirac p γ ((ℓ : ℝ) • w) ρ ((ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ)
      (constantLink fun ν ↦ θ ν / ℓ)).det /
      (chamberDirac p γ ((ℓ : ℝ) • w) ρ ((ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ)
        (constantLink fun ν ↦ θ' ν / ℓ)).det =
      (chamberDirac p γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
        (constantLink fun ν ↦ θ ν / ℓ)).det /
        (chamberDirac p γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
          (constantLink fun ν ↦ θ' ν / ℓ)).det := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have heq : (ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ =
      (ℓ : ℝ) * (μ / ℓ + ρ / 2 * ∑ i, w i) + 0 := by field_simp; ring
  rw [heq, chamberDirac_smul_weights_add_mass, chamberDirac_smul_weights_add_mass]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, det_smul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hℓ))

/-- The exact coarse twist correction, with all block phases and mesh factors accounted for. -/
theorem log_norm_det_blockPenaltyDirac_torus_div
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hμ : 0 < μ) (hb : 0 < b) (θ θ' : Fin (n + 1) → ℝ) :
    let e := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
    let C := fun θ ↦ blockPenaltyDirac p ((ℓ : ℝ) • w) ρ
      ((ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ) (fun v ↦ (e v).1)
      (fun v ↦ cellPhaseCircle ℓ θ (e v).2) γ (constantLink fun ν ↦ θ ν / ℓ) b
    Real.log ‖(C θ).det / (C θ').det‖ =
      Real.log ‖(chamberDirac p γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
        (constantLink fun ν ↦ θ ν / ℓ)).det /
        (chamberDirac p γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
          (constantLink fun ν ↦ θ' ν / ℓ)).det‖ -
        Real.log ‖(blockTorusOperator p γ w ρ μ b θ).det /
          (blockTorusOperator p γ w ρ μ b θ').det‖ := by
  have hw' (i) : 0 ≤ ((ℓ : ℝ) • w) i := mul_nonneg (Nat.cast_nonneg _) (hw i)
  have hm : 0 < (ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ -
      ρ / 2 * ∑ i, ((ℓ : ℝ) • w) i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    nlinarith
  dsimp only
  rw [log_norm_det_blockPenaltyDirac_div p _ ρ _ _ _ _ _ hγ hρ hw' hm hb,
    ← blockTorusOperator_eq_chamberDirac_add_blockMean,
    ← blockTorusOperator_eq_chamberDirac_add_blockMean,
    det_chamberDirac_mesh_div]

/-- For doubled Hermitian spins, the coarse real log-ratio is the fine real log-ratio minus
the block penalty real log-ratio. All three determinants are positive at positive mass. -/
theorem log_det_blockPenaltyDirac_torus_div
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ ν, (σ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hμ : 0 < μ) (hb : 0 < b)
    (θ θ' : Fin (n + 1) → ℝ) :
    let Γ := fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)
    let e := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
    let C := fun θ ↦ blockPenaltyDirac p ((ℓ : ℝ) • w) ρ
      ((ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ) (fun v ↦ (e v).1)
      (fun v ↦ cellPhaseCircle ℓ θ (e v).2) Γ (constantLink fun ν ↦ θ ν / ℓ) b
    Real.log ((C θ).det.re / (C θ').det.re) =
      Real.log ((chamberDirac p Γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
        (constantLink fun ν ↦ θ ν / ℓ)).det.re /
        (chamberDirac p Γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
          (constantLink fun ν ↦ θ' ν / ℓ)).det.re) -
        Real.log ((blockTorusOperator p Γ w ρ μ b θ).det.re /
          (blockTorusOperator p Γ w ρ μ b θ').det.re) := by
  let Γ := fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)
  let e := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
  let C := fun θ ↦ blockPenaltyDirac p ((ℓ : ℝ) • w) ρ
    ((ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ) (fun v ↦ (e v).1)
    (fun v ↦ cellPhaseCircle ℓ θ (e v).2) Γ (constantLink fun ν ↦ θ ν / ℓ) b
  have hw' (i) : 0 ≤ ((ℓ : ℝ) • w) i := mul_nonneg (Nat.cast_nonneg _) (hw i)
  have hm : 0 < (ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ -
      ρ / 2 * ∑ i, ((ℓ : ℝ) • w) i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    nlinarith
  have hC (θ) : 0 < (C θ).det :=
    det_blockPenaltyDirac_pos p _ ρ _ _ _ hσ hρ hw' hm hb _
  have hR (θ : Fin (n + 1) → ℝ) : 0 < (chamberDirac p Γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
      (constantLink fun ν ↦ θ ν / ℓ)).det :=
    det_chamberDirac_fromBlocks_neg_pos p w ρ _ hσ hρ hw
      (by simpa using div_pos hμ (Nat.cast_pos.mpr (NeZero.pos ℓ))) _
  have hF (θ) : 0 < (blockTorusOperator p Γ w ρ μ b θ).det := by
    rw [blockTorusOperator_eq_chamberDirac_add_blockMean]
    exact det_chamberDirac_add_smul_blockMean_pos p _ ρ _ _ _ hσ hρ hw' hm hb.le _
  have hCn (θ) : ‖(C θ).det‖ = (C θ).det.re := (Complex.re_eq_norm.mpr (hC θ).le).symm
  dsimp only [C, e] at hCn
  simpa only [norm_div, hCn, ← Complex.re_eq_norm.mpr (hR θ).le,
    ← Complex.re_eq_norm.mpr (hR θ').le, ← Complex.re_eq_norm.mpr (hF θ).le,
    ← Complex.re_eq_norm.mpr (hF θ').le] using
    log_norm_det_blockPenaltyDirac_torus_div p Γ w ρ μ b
      (isHermitian_fromBlocks_neg hσ) hρ hw hμ hb θ θ'

end Torus

section Bounds

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- The correction to the fine determinant ratio caused by blocking is exponentially small in
the coarse torus side, uniformly in the mesh and both connections. -/
theorem exists_abs_log_det_blockPenaltyDirac_torus_sub_le
    {σ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hσ : ∀ ν, (σ ν).IsHermitian)
    (hσσ : ∀ ν ξ, σ ν * σ ξ + σ ξ * σ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) → ∀ (μ b : ℝ),
      0 < μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (θ θ' : Fin (n + 1) → ℝ),
      let Γ := fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)
      let e := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
      let C := fun θ ↦ blockPenaltyDirac p ((ℓ : ℝ) • w) ρ
        ((ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ) (fun v ↦ (e v).1)
        (fun v ↦ cellPhaseCircle ℓ θ (e v).2) Γ (constantLink fun ν ↦ θ ν / ℓ) b
      |Real.log ((C θ).det.re / (C θ').det.re) -
        Real.log ((chamberDirac p Γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
          (constantLink fun ν ↦ θ ν / ℓ)).det.re /
          (chamberDirac p Γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
            (constantLink fun ν ↦ θ' ν / ℓ)).det.re)| ≤
        2 * (∑' l : Fin (n + 1) → ℤ, ‖l‖ ^ (-4 : ℝ)) * K *
          (J : ℝ) ^ ((n + 1 : ℕ) - (4 : ℝ)) * exp (-(g * J)) := by
  obtain ⟨K, hK, g, hg, hg1, hbound⟩ := exists_abs_log_det_blockTorusOperator_ratio_le
    (bu := bu) hσ hσσ hw hρ hw0 hn hbl muMax
  refine ⟨K, hK, g, hg, hg1, ?_⟩
  intro ℓ J _ _ p hp μ b hμ hμ' hb hb' θ θ'
  dsimp only
  rw [log_det_blockPenaltyDirac_torus_div p w ρ μ b hσ hρ.le
    (fun i ↦ (hw0 i).le) hμ (hbl.trans_le hb) θ θ']
  simpa only [sub_sub_cancel_left, abs_neg] using
    hbound ℓ J p hp μ b hμ.le hμ' hb hb' θ θ'

/-- The coarse determinant ratio is bounded by the free pressure error at `μ J` plus the
block correction at `J`. Neither term depends on the number of fine sites per cell. -/
theorem exists_abs_log_det_blockPenaltyDirac_torus_div_le
    {σ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hσ : ∀ ν, (σ ν).IsHermitian)
    (hσσ : ∀ ν ξ, σ ν * σ ξ + σ ξ * σ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : 1 ≤ n) (hn' : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ κ > 0, ∃ C ≥ 0, ∃ K > 0, ∃ g > 0, g ≤ 1 ∧
      ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) → ∀ (μ b : ℝ),
      0 < μ → μ ≤ 1 → bl ≤ b → b ≤ bu → ∀ (θ θ' : Fin (n + 1) → ℝ),
      let Γ := fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)
      let e := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
      let D := fun θ ↦ blockPenaltyDirac p ((ℓ : ℝ) • w) ρ
        ((ℓ : ℝ) * (ρ / 2 * ∑ i, w i) + μ) (fun v ↦ (e v).1)
        (fun v ↦ cellPhaseCircle ℓ θ (e v).2) Γ (constantLink fun ν ↦ θ ν / ℓ) b
      |Real.log ((D θ).det.re / (D θ').det.re)| ≤
        C * -Real.log (1 - exp (-(κ * μ * J))) +
          2 * (∑' l : Fin (n + 1) → ℤ, ‖l‖ ^ (-4 : ℝ)) * K *
            (J : ℝ) ^ ((n + 1 : ℕ) - (4 : ℝ)) * exp (-(g * J)) := by
  obtain ⟨κ, hκ, C, hC, hfree⟩ := exists_abs_log_det_chamberDirac_div_le
    hn hσ hσσ hw hρ hw0
  obtain ⟨K, hK, g, hg, hg1, hcorr⟩ := exists_abs_log_det_blockPenaltyDirac_torus_sub_le
    (bu := bu) hσ hσσ hw hρ hw0 hn' hbl 1
  refine ⟨κ, hκ, C, hC, K, hK, g, hg, hg1, ?_⟩
  intro ℓ J _ _ p hp μ b hμ hμ1 hb hb' θ θ'
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hmass : μ / ℓ ≤ 1 := (div_le_one hℓ).mpr
    (hμ1.trans (by exact_mod_cast (NeZero.one_le : 1 ≤ ℓ)))
  have hf := hfree (μ / ℓ) (div_pos hμ hℓ) hmass (ℓ * J) p hp
    (fun ν ↦ θ ν / ℓ) (fun ν ↦ θ' ν / ℓ)
  have hscale : κ * (μ / ℓ) * (ℓ * J : ℕ) = κ * μ * J := by
    push_cast
    field_simp
  rw [hscale] at hf
  have hc := hcorr ℓ J p hp μ b hμ hμ1 hb hb' θ θ'
  dsimp only at hc ⊢
  refine (le_trans ?_ (add_le_add hc hf)).trans_eq (add_comm _ _)
  simpa only [sub_zero] using abs_sub_le _ _ (0 : ℝ)

end Bounds

end AffineSignedPerm
