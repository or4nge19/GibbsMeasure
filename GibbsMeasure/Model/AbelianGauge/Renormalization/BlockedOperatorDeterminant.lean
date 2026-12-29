/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.ChamberDirac.BlockPenalty
public import GibbsMeasure.Model.ChamberDirac.ComplexLinkField

/-!
# The blocked determinant of the doubled spins is positive

For the doubled spins `γ_μ = diag(σ_μ, -σ_μ)` the chamber blocked operator
`η⁻¹ ∑ᵢ Δᵢ(u) + μ + b Q♯Q` splits into a block and its adjoint, so its determinant is a squared
modulus (QED3_supplement.tex l.4562–4568, `det B = |det B⁺|²`); at a positive mass the block is
invertible and the determinant is a positive real number. This file owns:

* `AffineSignedPerm.det_blockedOperatorC_one_pos`: at the trivial link field and phases;
* `AffineSignedPerm.det_blockedOperatorC_pos_of_circle`: at a `U(1)` link field and averaging
  phases of modulus one.
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AffineSignedPerm

section Determinant

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) {B : Type*} [DecidableEq B]
  [Fintype B]

/-- **The free blocked determinant of the doubled spins is positive** (QED3_supplement.tex
l.4562–4568, `det B = |det B⁺|² ≥ 0`, at the trivial link field and phases): for
`γ_μ = diag(σ_μ, -σ_μ)` with Hermitian `σ`, nonnegative balanced weights, `ρ ≥ 0`, a positive
mesh, a nonnegative penalty and a positive mass, `det (η⁻¹ ∑ᵢ Δᵢ(1) + μ + b Q♯Q) > 0`. -/
theorem det_blockedOperatorC_one_pos {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (β : X → B)
    {η b μ : ℝ} (hη : 0 < η) (hb : 0 ≤ b) (hμ : 0 < μ) :
    0 < (blockedOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ β η b μ (fun _ ↦ 1)
      (fun _ ↦ 1)).det := by
  have h1 : (fun _ : CubicalCell X (Fin (n + 1)) 1 ↦ (1 : ℂ)) =
      fun c ↦ (((1 : CubicalCell X (Fin (n + 1)) 1 → Circle) c : Circle) : ℂ) := by
    funext c
    simp
  have hmean : blockLiftUnits (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun _ ↦ (1 : ℂˣ)) *
      blockAverageUnits (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun _ ↦ (1 : ℂˣ)) =
      blockMean (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 :=
    (blockLiftUnits_mul_blockAverageUnits _ _).trans (blockMean_one _).symm
  have hm : 0 < ρ / 2 * ∑ i, w i + η * μ - ρ / 2 * ∑ i, w i := by
    rw [add_sub_cancel_left]
    exact mul_pos hη hμ
  have hpos := det_chamberDirac_add_smul_blockMean_pos p w ρ (ρ / 2 * ∑ i, w i + η * μ)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 hσ hρ hw0 hm (mul_nonneg hη.le hb) 1
  have hη' : (0 : ℂ) < (η : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_lt_real.2 (inv_pos.2 hη)
  rw [blockedOperatorC_eq_smul_terminalFineMaps p _ w ρ β η b μ _ _ hwb hη.ne',
    ChamberDirac.terminalFineMaps, hmean, h1, chamberDiracC_coe, Matrix.det_smul]
  exact mul_pos (pow_pos hη' _) hpos

/-- **The blocked determinant of the doubled spins at a `U(1)` link field is positive**
(QED3_supplement.tex l.4562–4568, `det B = |det B⁺|² ≥ 0`, with `B⁺` invertible for a positive
mass): for `γ_μ = diag(σ_μ, -σ_μ)` with Hermitian `σ`, nonnegative balanced weights, `ρ ≥ 0`, a
positive mesh, a nonnegative penalty, a positive mass, a `U(1)` link field `u` and averaging
phases of modulus one, `det (η⁻¹ ∑ᵢ Δᵢ(u) + μ + b Q♯Q) > 0`. -/
theorem det_blockedOperatorC_pos_of_circle {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (β : X → B)
    {η b μ : ℝ} (hη : 0 < η) (hb : 0 ≤ b) (hμ : 0 < μ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ψ : X → ℂˣ)
    (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) :
    0 < (blockedOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ β η b μ
      (fun l ↦ (u l : ℂ)) ψ).det := by
  obtain ⟨φ, rfl⟩ : ∃ φ : X → Circle, ψ = fun x ↦ Circle.toUnits (φ x) :=
    ⟨fun x ↦ ⟨(ψ x : ℂ), mem_sphere_zero_iff_norm.2 (hψ x)⟩,
      funext fun x ↦ Units.ext (coe_toUnits
        (⟨(ψ x : ℂ), mem_sphere_zero_iff_norm.2 (hψ x)⟩ : Circle)).symm⟩
  have hmean : blockLiftUnits (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ Circle.toUnits (φ v.1)) *
      blockAverageUnits (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ Circle.toUnits (φ v.1)) =
      blockMean (s := s ⊕ s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ φ v.1) :=
    blockLiftUnits_mul_blockAverageUnits _ _
  have hm : 0 < ρ / 2 * ∑ i, w i + η * μ - ρ / 2 * ∑ i, w i := by
    rw [add_sub_cancel_left]
    exact mul_pos hη hμ
  have hpos := det_chamberDirac_add_smul_blockMean_pos p w ρ (ρ / 2 * ∑ i, w i + η * μ)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) hσ hρ hw0 hm
    (mul_nonneg hη.le hb) u
  have hη' : (0 : ℂ) < (η : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_lt_real.2 (inv_pos.2 hη)
  rw [blockedOperatorC_eq_smul_terminalFineMaps p _ w ρ β η b μ _ _ hwb hη.ne',
    ChamberDirac.terminalFineMaps, hmean, chamberDiracC_coe, Matrix.det_smul]
  exact mul_pos (pow_pos hη' _) hpos

end Determinant

end AffineSignedPerm
