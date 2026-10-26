/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockDeterminant
public import GibbsMeasure.Model.ChamberDirac.BlockInverse
public import GibbsMeasure.Model.ChamberDirac.CellSampling

/-!
# Uniform twist dependence of the block torus determinant

The exact Bloch factorization identifies the lattice log-norm determinant with a shifted grid
sum of `cellLogNormDet`. The cell Fourier estimate therefore gives `J^(d-4) exp (-g J)` decay
of the difference between any two twists in dimension `d ≤ 3`, uniformly in the mesh.
For doubled Hermitian Clifford spins the determinant is positive, and the same estimate holds
for the real logarithm of its ratio at two twists, including at zero mass.
-/

@[expose] public section

noncomputable section

open Function Matrix Finset Real
open scoped ComplexOrder

namespace AffineSignedPerm

variable {n ℓ J : ℕ} [NeZero ℓ] [NeZero J] {s : Type*} [Fintype s] [DecidableEq s]

/-- The determinant for doubled Hermitian Clifford spins is positive, including at zero mass. -/
theorem det_blockTorusOperator_fromBlocks_neg_pos
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    {σ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ μ b : ℝ}
    (hσ : ∀ ν, (σ ν).IsHermitian)
    (hσσ : ∀ ν ξ, σ ν * σ ξ + σ ξ * σ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hμ : 0 ≤ μ) (hb : 0 < b) (θ : Fin (n + 1) → ℝ) :
    0 < (blockTorusOperator p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ μ b θ).det := by
  rw [det_blockTorusOperator_fromBlocks_neg_eq_normSq p w ρ μ b θ hσ,
    Complex.zero_lt_real]
  exact Complex.normSq_pos.mpr ((isUnit_iff_isUnit_det _).mp
    (isUnit_blockTorusOperator p hp hσ hσσ hw hρ hw0 hμ hb θ)).ne_zero

/-- The finite lattice log-norm determinant is the shifted grid sum of the cell log-norm
function on the unit momentum torus. -/
theorem log_norm_det_blockTorusOperator_eq_sum_cellLogNormDet
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) (hu : IsUnit (blockTorusOperator p γ w ρ μ b θ)) :
    let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
      (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
    Real.log ‖(blockTorusOperator p γ w ρ μ b θ).det‖ =
      ∑ k : Fin (n + 1) → ZMod J, cellLogNormDet (q.comp p) γ w ρ μ b
        (ZMod.toUnitAddTorus k + fun ν ↦ ((θ ν / (2 * π) : ℝ) : UnitAddCircle)) := by
  let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
    (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
  have hq : ∀ ν, (q.comp p) (Pi.single ν 1) = Pi.single ν 1 := by
    intro ν
    ext ξ
    by_cases h : ξ = ν <;> simp [AddMonoidHom.comp_apply, hp, q, h]
  rw [log_norm_det_blockTorusOperator_eq_sum p hp γ w ρ μ b θ hu]
  apply sum_congr rfl
  intro k _
  have heq : ZMod.toUnitAddTorus k + (fun ν ↦ ((θ ν / (2 * π) : ℝ) : UnitAddCircle)) =
      fun ν ↦ (((k ν).val / J + θ ν / (2 * π) : ℝ) : UnitAddCircle) := by
    ext ν
    simp only [Pi.add_apply, ZMod.toUnitAddTorus_apply, ZMod.toAddCircle_apply,
      AddCircle.coe_add]
  rw [heq, cellLogNormDet_coe (q.comp p) γ w ρ μ b hq]
  congr 4
  funext ν
  congr 1
  field_simp
  ring

omit [NeZero ℓ] [NeZero J] in
/-- Uniform twist dependence of the finite torus determinant, with no volume normalization.
For three dimensions the bound is a constant times `J⁻¹ exp (-g J)`. -/
theorem exists_abs_log_norm_det_blockTorusOperator_sub_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) → ∀ (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (θ θ' : Fin (n + 1) → ℝ),
      |Real.log ‖(blockTorusOperator p γ w ρ μ b θ).det‖ -
        Real.log ‖(blockTorusOperator p γ w ρ μ b θ').det‖| ≤
        2 * (∑' l : Fin (n + 1) → ℤ, ‖l‖ ^ (-4 : ℝ)) * K *
          (J : ℝ) ^ ((n + 1 : ℕ) - (4 : ℝ)) * exp (-(g * J)) := by
  obtain ⟨K, hK, g, hg, hg1, hbound⟩ := exists_abs_sum_cellLogNormDet_sub_sum_le
    (bu := bu) hγ hγγ hw hρ hw0 hn hbl muMax
  refine ⟨K, hK, g, hg, hg1, ?_⟩
  intro ℓ J _ _ p hp μ b hμ hμ' hb hb' θ θ'
  let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
    (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
  have hq : ∀ ν, (q.comp p) (Pi.single ν 1) = Pi.single ν 1 := by
    intro ν
    ext ξ
    by_cases h : ξ = ν <;> simp [AddMonoidHom.comp_apply, hp, q, h]
  have hu (θ : Fin (n + 1) → ℝ) :=
    isUnit_blockTorusOperator p hp hγ hγγ hw hρ hw0 hμ (hbl.trans_le hb) θ
  rw [log_norm_det_blockTorusOperator_eq_sum_cellLogNormDet p hp γ w ρ μ b θ (hu θ),
    log_norm_det_blockTorusOperator_eq_sum_cellLogNormDet p hp γ w ρ μ b θ' (hu θ')]
  exact hbound ℓ J (q.comp p) hq μ b hμ hμ' hb hb' _ _

omit [NeZero ℓ] [NeZero J] in
/-- The real logarithm of the positive doubled-spin determinant ratio has exponentially small
twist dependence, uniformly in the fine mesh, mass interval, and both twists. -/
theorem exists_abs_log_det_blockTorusOperator_ratio_le
    {σ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hσ : ∀ ν, (σ ν).IsHermitian)
    (hσσ : ∀ ν ξ, σ ν * σ ξ + σ ξ * σ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) → ∀ (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (θ θ' : Fin (n + 1) → ℝ),
      |Real.log
        ((blockTorusOperator p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ μ b θ).det.re /
          (blockTorusOperator p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ μ b θ').det.re)| ≤
        2 * (∑' l : Fin (n + 1) → ℤ, ‖l‖ ^ (-4 : ℝ)) * K *
          (J : ℝ) ^ ((n + 1 : ℕ) - (4 : ℝ)) * exp (-(g * J)) := by
  obtain ⟨K, hK, g, hg, hg1, hbound⟩ := exists_abs_log_norm_det_blockTorusOperator_sub_le
    (bu := bu) hσ hσσ hw hρ hw0 hn hbl muMax
  refine ⟨2 * K, mul_pos (by norm_num) hK, g, hg, hg1, ?_⟩
  intro ℓ J _ _ p hp μ b hμ hμ' hb hb' θ θ'
  have hpos (θ : Fin (n + 1) → ℝ) := Complex.pos_iff.mp
    (det_blockTorusOperator_fromBlocks_neg_pos p hp hσ hσσ hw hρ hw0 hμ
      (hbl.trans_le hb) θ) |>.1
  rw [Real.log_div (hpos θ).ne' (hpos θ').ne',
    log_re_det_blockTorusOperator_fromBlocks_neg p w ρ μ b θ hσ,
    log_re_det_blockTorusOperator_fromBlocks_neg p w ρ μ b θ' hσ,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (2 * (∑' l : Fin (n + 1) → ℤ, ‖l‖ ^ (-4 : ℝ)) * K *
        (J : ℝ) ^ ((n + 1 : ℕ) - (4 : ℝ)) * exp (-(g * J))) :=
      mul_le_mul_of_nonneg_left (hbound ℓ J p hp μ b hμ hμ' hb hb' θ θ') (by norm_num)
    _ = _ := by ring

end AffineSignedPerm
