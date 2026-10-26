/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellOperator
public import GibbsMeasure.Model.ChamberDirac.ComplexGauge
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Torus
public import GibbsMeasure.Mathlib.Analysis.Calculus.LogDeriv

/-!
# Momentum periodicity of the unit-cell determinant

An integer momentum shift `p ↦ p + 2πk` is a gauge transformation by the torus character
`x ↦ exp (2πi k · x / N)`. Both the hopping operator and the block mean transform by the same
diagonal conjugation. Consequently the determinant and all derivatives of its logarithmic
derivative are periodic, including at complex momenta.
-/

@[expose] public section

open Finset Function Matrix CubicalCell

namespace AffineSignedPerm

variable {n N : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- Momentum addition multiplies the cell phases. -/
theorem cellPhase_add (p q : Fin (n + 1) → ℂ) :
    cellPhase N (p + q) = cellPhase N p * cellPhase N q := by
  funext x
  apply Units.ext
  simp only [Pi.mul_apply, Units.val_mul, coe_cellPhase, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, add_div, Complex.exp_add]

variable [NeZero N]

/-- An integer momentum shift gives the corresponding torus character. -/
theorem coe_cellPhase_two_pi_mul (k : Fin (n + 1) → ℤ)
    (x : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) :
    (cellPhase N (fun ν ↦ 2 * Real.pi * (k ν : ℂ)) x : ℂ) =
      ZMod.torusChar N (fun ν ↦ (k ν : ZMod N)) x.1 := by
  rw [coe_cellPhase, ZMod.torusChar_intCast]

variable (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
  (hp : ∀ ν, pN (Pi.single ν 1) = Pi.single ν 1)
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)

include hp

/-- Integer momentum shifts conjugate the full unit-cell operator by a diagonal character. -/
theorem cellOperator_add_two_pi_mul (p : Fin (n + 1) → ℂ) (k : Fin (n + 1) → ℤ) :
    cellOperator pN γ w ρ μ b (p + fun ν ↦ 2 * Real.pi * (k ν : ℂ)) =
      diagonal (fun a ↦ (((cellPhase N (fun ν ↦ 2 * Real.pi * (k ν : ℂ)) a.1)⁻¹ : ℂˣ) : ℂ)) *
        cellOperator pN γ w ρ μ b p *
          diagonal (fun a ↦ (cellPhase N (fun ν ↦ 2 * Real.pi * (k ν : ℂ)) a.1 : ℂ)) := by
  let g : (Fin (n + 1) → ZMod N) → Circle :=
    fun x ↦ ∏ ν, AddChar.zmod N (k ν) (x ν)
  have hg (x) : (g x : ℂ) = ZMod.torusChar N (fun ν ↦ (k ν : ZMod N)) x := by
    exact map_prod Circle.coeHom _ _
  have hχ (x : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) :
      cellPhase N (fun ν ↦ 2 * Real.pi * (k ν : ℂ)) x = Circle.toUnits (g x.1) := by
    apply Units.ext
    simpa only [coe_toUnits, hg] using coe_cellPhase_two_pi_mul k x
  have hz : constantLinkC (X := Fin (n + 1) → ZMod N)
      (fun ν ↦ (p ν + 2 * Real.pi * (k ν : ℂ)) / N) =
      constantLinkC (fun ν ↦ p ν / N) * fun l ↦ (gaugeLinkField pN g l : ℂ) := by
    funext l
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
    have hx : ZMod.torusChar N (fun ν ↦ (k ν : ZMod N)) x ≠ 0 := by
      intro h
      have := ZMod.norm_torusChar (fun ν ↦ (k ν : ZMod N)) x
      simp [h] at this
    have hc : ((AddChar.zmod N (k ν) 1 : Circle) : ℂ) =
        Complex.exp (2 * Real.pi * (k ν : ℂ) / N * Complex.I) := by
      rw [show (1 : ZMod N) = ((1 : ℤ) : ZMod N) from by simp,
        AddChar.zmod_intCast, Circle.coe_exp]
      congr 1
      push_cast
      ring
    rw [Pi.mul_apply, constantLinkC_linkEquiv, constantLinkC_linkEquiv,
      gaugeLinkField_linkEquiv, hp, Circle.coe_mul, Circle.coe_inv, hg, hg,
      ZMod.torusChar_add_single, inv_mul_cancel_left₀ hx, hc, ← Complex.exp_add]
    congr 1
    ring
  have hD := chamberDiracC_eq_diagonal_mul_mul_diagonal pN γ w ρ (ρ / 2 * ∑ i, w i)
    (z := constantLinkC (fun ν ↦ p ν / N))
    (z' := constantLinkC (fun ν ↦ (p ν + 2 * Real.pi * (k ν : ℂ)) / N))
    (fun x ↦ Circle.toUnits (g x)) (fun x i ↦ by
      rw [hz]
      exact bondPhaseC_mul_gaugeLinkField pN _ g x i)
  simp only [cellOperator, Pi.add_apply, cellPhase_add, Pi.mul_def,
    blockMeanUnits_mul_right, hχ]
  rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, diagonal_mul_diagonal]
  have hdiag : diagonal (fun a :
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      (((Circle.toUnits (g a.1.1))⁻¹ : ℂˣ) : ℂ) * Circle.toUnits (g a.1.1)) = 1 := by
    simp
  rw [hdiag]

/-- The unit-cell determinant is invariant under every integer momentum shift. -/
theorem det_cellOperator_add_two_pi_mul (p : Fin (n + 1) → ℂ) (k : Fin (n + 1) → ℤ) :
    (cellOperator pN γ w ρ μ b (p + fun ν ↦ 2 * Real.pi * (k ν : ℂ))).det =
      (cellOperator pN γ w ρ μ b p).det := by
  rw [cellOperator_add_two_pi_mul pN hp, det_mul_comm, ← Matrix.mul_assoc,
    diagonal_mul_diagonal_inv, Matrix.one_mul]

/-- Each complex coordinate of the unit-cell determinant has period `2π`. -/
theorem periodic_det_cellOperator_update (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) :
    Periodic (fun z ↦ (cellOperator pN γ w ρ μ b (update p ν z)).det) (2 * Real.pi) := by
  intro z
  have h : update p ν z + (fun j ↦ 2 * Real.pi * (((Pi.single ν 1 : Fin (n + 1) → ℤ) j : ℤ) : ℂ)) =
      update p ν (z + 2 * Real.pi) := by
    funext j
    by_cases hj : j = ν <;> simp [hj, Pi.single_apply]
  simpa only [h] using det_cellOperator_add_two_pi_mul pN hp γ w ρ μ b
    (update p ν z) (Pi.single ν 1)

/-- All derivatives of the coordinate logarithmic derivative have period `2π`. -/
theorem periodic_iteratedDeriv_logDeriv_det_cellOperator (p : Fin (n + 1) → ℂ)
    (ν : Fin (n + 1)) (j : ℕ) :
    Periodic (iteratedDeriv j
      (logDeriv fun z ↦ (cellOperator pN γ w ρ μ b (update p ν z)).det)) (2 * Real.pi) :=
  (periodic_det_cellOperator_update pN hp γ w ρ μ b p ν).logDeriv.iteratedDeriv j

end AffineSignedPerm
