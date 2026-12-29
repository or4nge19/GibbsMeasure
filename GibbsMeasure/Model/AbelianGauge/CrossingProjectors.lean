/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Reflection

/-!
# The spectral form of the crossing hopping blocks

For a unit vector `d` and a Clifford family `γ`, the spin matrix `γ_d` is a Hermitian involution,
with spectral projectors `P^± = (1 ± γ_d)/2`. The hopping block of a bond with direction `d` is

  `w(x, x') = (w/2)(ρ - γ_d) = (w/2)((1 + ρ) P^- - (1 - ρ) P^+)`

([LP1, eq:reg-crossing-projectors]); for a bond crossing a mirror `d` is the upward normal and the
reversed bond has `-d`, which exchanges `P^±`. The coefficients `(w/2)(1 ± ρ)` are the weights `ω`
of the crossing modes of [LP1, eq:reg-crossing-modes], positive for `w > 0`, `|ρ| < 1`.

## Main results

* `spinProj_add`, `spinProj_sub`, `spinProj_mul_self`, `spinProj_mul_spinProj_neg`,
  `spinProj_isHermitian`, `spinProj_neg_dir`: `P^±` are complementary orthogonal projectors with
  `P^+ - P^- = γ_d`, exchanged by `d ↦ -d`.
* `bondHopping_eq_spinProj` ([LP1, eq:reg-crossing-projectors]).
* `crossingWeight_pos`: the crossing weights `(w/2)(1 ± ρ)` are positive.

The Grassmann crossing expansion `-S^×_Π(J) = ∑ᵢ ωᵢ uᵢ Θ_Π(ζᵢ) ζᵢ` with the modes of
[LP1, eq:reg-crossing-modes] ([LP1, prop:reg-crossing-expansion]) is
`ExteriorAlgebra.crossingAction_eq_sum` (`Model/AbelianGauge/CrossingExpansion`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.2.
-/

@[expose] public section

open Matrix

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ}

/-- The **spectral projector** `P^ε = (1 + ε γ_d)/2` of the spin matrix of `d`. -/
noncomputable def spinProj (γ : Fin (n + 1) → Matrix s s ℂ) (d : Fin (n + 1) → ℝ) (ε : ℤˣ) :
    Matrix s s ℂ :=
  (1 / 2 : ℂ) • (1 + ((ε : ℤ) : ℂ) • spinMatrix γ d)

omit [Fintype s] in
theorem spinProj_add (d : Fin (n + 1) → ℝ) : spinProj γ d 1 + spinProj γ d (-1) = 1 := by
  simp only [spinProj, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul,
    neg_smul, ← smul_add]
  rw [show (1 + spinMatrix γ d + (1 + -spinMatrix γ d) : Matrix s s ℂ) = (2 : ℂ) • 1 by
    rw [two_smul]; abel, smul_smul]
  norm_num

omit [Fintype s] in
theorem spinProj_sub (d : Fin (n + 1) → ℝ) :
    spinProj γ d 1 - spinProj γ d (-1) = spinMatrix γ d := by
  simp only [spinProj, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_smul,
    neg_smul, ← smul_sub]
  rw [show (1 + spinMatrix γ d - (1 + -spinMatrix γ d) : Matrix s s ℂ) =
    (2 : ℂ) • spinMatrix γ d by rw [two_smul]; abel, smul_smul]
  norm_num

omit [Fintype s] in
/-- Reversing the direction exchanges the projectors. -/
theorem spinProj_neg_dir (d : Fin (n + 1) → ℝ) (ε : ℤˣ) :
    spinProj γ (-d) ε = spinProj γ d (-ε) := by
  simp [spinProj, spinMatrix_neg]

omit [Fintype s] in
theorem spinProj_isHermitian (hγ : ∀ μ, (γ μ).IsHermitian) (d : Fin (n + 1) → ℝ) (ε : ℤˣ) :
    (spinProj γ d ε).IsHermitian := by
  have h := spinMatrix_isHermitian hγ d
  simp only [IsHermitian, spinProj, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
    h.eq, Complex.star_def, map_div₀, map_one, map_ofNat, map_intCast]

variable (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
include hγγ

/-- The projectors are idempotent for a unit vector. -/
theorem spinProj_mul_self {d : Fin (n + 1) → ℝ} (hd : d ⬝ᵥ d = 1) (ε : ℤˣ) :
    spinProj γ d ε * spinProj γ d ε = spinProj γ d ε := by
  have h2 := spinMatrix_mul_self_of_dotProduct hγγ hd
  have hε : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  simp only [spinProj, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm,
    h2, hε, one_smul]
  rw [show (1 + ((ε : ℤ) : ℂ) • spinMatrix γ d + (((ε : ℤ) : ℂ) • spinMatrix γ d + 1) :
    Matrix s s ℂ) = (2 : ℂ) • (1 + ((ε : ℤ) : ℂ) • spinMatrix γ d) by rw [two_smul]; abel,
    smul_smul]
  norm_num

/-- The projectors are orthogonal for a unit vector. -/
theorem spinProj_mul_spinProj_neg {d : Fin (n + 1) → ℝ} (hd : d ⬝ᵥ d = 1) (ε : ℤˣ) :
    spinProj γ d ε * spinProj γ d (-ε) = 0 := by
  have h2 := spinMatrix_mul_self_of_dotProduct hγγ hd
  have hε : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  simp only [spinProj, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, Units.val_neg,
    Int.cast_neg, neg_smul, mul_neg, smul_mul_smul_comm, h2, hε, one_smul]
  convert smul_zero _ using 2
  abel

omit hγγ [Fintype s] in
/-- **[LP1, eq:reg-crossing-projectors]**: the hopping block of a bond with direction `d` is
`(w/2)((1 + ρ) P^- - (1 - ρ) P^+)`, `P^± = (1 ± γ_d)/2`. -/
theorem bondHopping_eq_spinProj (w : Fin (n + 2) → ℝ) (ρ : ℝ) (r : SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    bondHopping γ w ρ r i = ((w i / 2 : ℝ) : ℂ) •
      (((1 + ρ : ℝ) : ℂ) • spinProj γ (bondDirection r i) (-1) -
        ((1 - ρ : ℝ) : ℂ) • spinProj γ (bondDirection r i) 1) := by
  rw [bondHopping_eq_spinMatrix]
  congr 1
  simp only [spinProj, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  push_cast
  module

omit hγγ [Fintype s] [DecidableEq s] in
/-- **The crossing weights are positive** ([LP1, eq:reg-crossing-modes]): `(w/2)(1 ± ρ) > 0` for
`w > 0` and `|ρ| < 1`. -/
theorem crossingWeight_pos {w ρ : ℝ} (hw : 0 < w) (hρ : |ρ| < 1) :
    0 < w / 2 * (1 + ρ) ∧ 0 < w / 2 * (1 - ρ) := by
  rw [abs_lt] at hρ
  constructor <;> apply mul_pos (by positivity) <;> linarith

end AffineSignedPerm
