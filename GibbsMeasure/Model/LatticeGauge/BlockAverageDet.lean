/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DetExp
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Determinants of the double-contour block average

Clearing the denominators of the loop weights makes a power of the coarse determinant
depend only on the fine determinants. This identity holds even when a loop has eigenvalue
`-1`. Its argument is continuous on its own finite spectrum, and no continuity in the
background is required.
-/

@[expose] public section

open Complex Finset
open scoped Matrix.Norms.L2Operator

/-- The trace of the principal argument recovers the determinant, including at the cut. -/
theorem Matrix.exp_I_mul_trace_argSelfAdjoint {n : Type*} [Fintype n] [DecidableEq n]
    (u : unitary (Matrix n n ℂ)) :
    Complex.exp (I * (Unitary.argSelfAdjoint u : Matrix n n ℂ).trace) =
      (u : Matrix n n ℂ).det := by
  have hc := (Matrix.finite_spectrum (u : Matrix n n ℂ)).continuousOn Complex.log
  have he : NormedSpace.exp (cfc Complex.log (u : Matrix n n ℂ)) = (u : Matrix n n ℂ) := by
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ (u : Matrix n n ℂ)]
    congr! 1 with z hz
    have hz₁ := spectrum.norm_eq_one_of_unitary u.2 hz
    simpa [← Complex.exp_eq_exp_ℂ] using Complex.exp_log (by aesop : z ≠ 0)
  rw [← smul_eq_mul, ← Matrix.trace_smul, ← LatticeGauge.cfc_log_coe_unitary,
    ← Matrix.det_exp_l2Op, he]

namespace LatticeGauge

/-- A common denominator for all loop weights of one block, independent of the field. -/
theorem exists_nat_mul_loopWeight (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ t ∈ loopIndex (ι := ι) L, ∃ k : ℕ, (d : ℝ) * loopWeight L t = k := by
  let m := fun t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool) ↦
    L ^ Fintype.card ι * (contourFamily t.1).card * (contourFamily t.1).card
  let d := ∏ t ∈ loopIndex L, max 1 (m t)
  refine ⟨d, prod_pos fun _ _ ↦ by omega, fun t ht ↦ ?_⟩
  have hw : loopWeight L t = (m t : ℝ)⁻¹ := by
    simp [m, loopWeight]
    ring
  rw [hw]
  by_cases hm : m t = 0
  · exact ⟨0, by simp [hm]⟩
  have hd : m t ∣ d := by
    simpa only [max_eq_right (Nat.one_le_iff_ne_zero.mpr hm)] using
      dvd_prod_of_mem (fun s ↦ max 1 (m s)) ht
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  rw [hk, Nat.cast_mul, mul_comm, inv_mul_cancel_left₀ (by exact_mod_cast hm)]

variable {X ι n : Type*} [AddGroup X] [Fintype n] [DecidableEq n]

/-- Linkwise equality of determinants is preserved by transport along any word. -/
theorem det_pathHolonomy_eq_of_det {R : Type*} [CommRing R] [StarRing R] (e : ι → X)
    {U V : LatticeLink X ι → unitary (Matrix n n R)}
    (h : ∀ l, (U l : Matrix n n R).det = (V l : Matrix n n R).det)
    (y : X) (w : List (ι × Bool)) :
    ((pathHolonomy e U y w : unitary (Matrix n n R)) : Matrix n n R).det =
      ((pathHolonomy e V y w : unitary (Matrix n n R)) : Matrix n n R).det := by
  let φ := (Units.map (Matrix.detMonoidHom : Matrix n n R →* R)).comp Unitary.toUnits
  have he : φ ∘ U = φ ∘ V := funext fun l ↦ Units.ext (h l)
  have hu := map_pathHolonomy (e := e) U φ y w
  have hv := map_pathHolonomy (e := e) V φ y w
  exact congrArg Units.val ((hu.trans (congrArg (fun W ↦ pathHolonomy e W y w) he)).trans hv.symm)

variable [Fintype ι] [DecidableEq ι]

/-- A fixed power of the coarse determinant depends only on the fine determinants. -/
theorem exists_pow_det_blockAverage_eq_of_det (e : ι → X) (L : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ U V : LatticeLink X ι → unitary (Matrix n n ℂ),
      (∀ l, (U l : Matrix n n ℂ).det = (V l : Matrix n n ℂ).det) → ∀ y μ,
      (blockAverage e L U y μ : Matrix n n ℂ).det ^ d =
        (blockAverage e L V y μ : Matrix n n ℂ).det ^ d := by
  obtain ⟨d, hd, hw⟩ := exists_nat_mul_loopWeight ι L
  refine ⟨d, hd, fun U V h y μ ↦ ?_⟩
  have hp := det_pathHolonomy_eq_of_det e h y
  simp only [blockAverage, Submonoid.coe_mul, selfAdjoint.expUnitary_coe, Matrix.det_mul,
    Matrix.det_exp_l2Op, hp, mul_pow]
  apply congrArg (· * _)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  simp only [Matrix.trace_smul, smul_eq_mul, blockAverageGenerator_eq_sum,
    Matrix.trace_sum, Finset.mul_sum, Complex.exp_sum]
  refine prod_congr rfl fun t ht ↦ ?_
  obtain ⟨k, hk⟩ := hw t ht
  have hdk : (d : ℂ) * (loopWeight L t : ℂ) = k := by exact_mod_cast hk
  have hterm (z : ℂ) : (d : ℂ) * (I * (loopWeight L t • z)) = k * (I * z) := by
    rw [Complex.real_smul, ← hdk]
    ring
  rw [hterm, hterm, Complex.exp_nat_mul, Complex.exp_nat_mul,
    Matrix.exp_I_mul_trace_argSelfAdjoint, Matrix.exp_I_mul_trace_argSelfAdjoint, hp]

end LatticeGauge
