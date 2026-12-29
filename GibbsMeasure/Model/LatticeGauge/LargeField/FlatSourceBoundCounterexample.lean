/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BasicEstimate
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# CMP 99a (1.55) at the printed constants fails: nested setting, corner bond, large field

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
SCOPE: in the nested setting (`Ω₀` the lattice, (1.41) at both layers), at a corner bond of the
domain `Ω₁`, AT A LARGE FIELD (`α₂ = 7`, above `2π`; the field is not the principal logarithm of
the configuration). The small-field regime of Proposition 3 (`α₂` bounded by a constant of `d`
and `L`) is not decided here.
T. Bałaban, CMP 99 (1985), 75 (CMP 99a), PDF pp. 77, 84, 86 (the extract lines cited):
(1.55), C.md:157, "`|J| ≤ (2α₀ + 36dα₂(L^jη)²|V_{U_0}^η A| + 50dα₂³ + 10dα₀α₂)(L^jη)^{-3}`" for
`J = D*DA` on `Ω_j`, derived (C.md:145–153) from (1.40) (`𝔘_k`, A.md:41–53:
`|U(∂p) − 1| < α₀L^{-2j}`
on the plaquettes of `Ω_j`, `|D*∂U(b)| < α₀L^{-2j}(L^jη)^{-1}` on the bonds of `Ω_j`) and (1.41)
(C.md:61, `|A| < α₂(L^jη)^{-1}` on `Ω_j`), a set of sites read as the bonds meeting it (A.md:27).

* `not_forall_norm_curlAdjointCurl_le_printed_of_meets`: for every `L ≥ 2000`, on `ℤ²` with
  `Ω₁ = {y : 1 ≤ y₁, 0 ≤ y₂}` and `Ω₀ = ℤ²` (unit spacing; a bond has the scale `L` of `Ω₁`
  when one of its end-points lies in `Ω₁`, the print's convention A.md:27), the bound (1.55) at
  the printed
  constants fails at the bond `⟨(0, 0), e₁⟩`, which meets `Ω₁` at `(1, 0)` only, even when every
  plaquette holonomy and every `D*∂U` is within `α₀ L^{-2}`, `α₀ L^{-3}` of `1`, `0`, the field
  is bounded by `α₂ L^{-1}` on the bonds meeting `Ω₁` and by `α₂` on all bonds, and `|V A|` is
  replaced by the largest gradient `G` of the whole lattice.

The datum: `U₁ = e^{iA} = 1` and `A = 2π` times the oriented boundary of the plaquette at
`(-1, -1)`, whose bonds do not meet `Ω₁`; one of them, `⟨(0, -1), e₂⟩`, lies on the plaquette at
`(0, -1)` under the bond `⟨(0, 0), e₁⟩`, where `D*DA = 2π`. NOT SHOWN: the small-field regime of
Proposition 3 (`α₂` bounded by a constant of `d` and `L`; here `α₂ = 7 > 2π`, `A` is not the
principal logarithm of `U₁`); `d > 2`; (1.42). The corrected (1.55) with `36dL³`, `50dL³` at the
scale of the lower site of the link (`norm_curlAdjointCurl_le_of_twistField_layer`) is not
contradicted.
-/

@[expose] public section

open Complex

namespace LatticeGauge

/-- The unit steps `(1, 0)`, `(0, 1)` of the square lattice `ℤ × ℤ`. -/
local notation "e₂" => (![(1, 0), (0, 1)] : Fin 2 → ℤ × ℤ)

/-- **CMP 99a (1.55) at the printed constants fails in the nested setting at a corner bond of the
domain `Ω₁`, AT A LARGE FIELD (`α₂ = 7`, above `2π`; the field is not the principal logarithm of the
configuration); the small-field regime of Proposition 3 is not decided** (C.md:157, with (1.40),
A.md:41–53, and (1.41), C.md:61, the sets read through the bonds meeting them, A.md:27; the
extract). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed. Here a bond carries the scale `L` of `Ω₁` when one of its end-points lies in `Ω₁` (the print's
convention, A.md:27), not the scale of its base point. For every `L ≥ 2000`, `d = 2`, `Ω₁ = {y : 1 ≤
y₁ ∧ 0 ≤ y₂}`, `Ω₀ = ℤ²`: it is NOT true that every field `Y` with `|U(∂p) − 1| < α₀ L^{-2}` on
every plaquette, `|D*∂U(l)| < α₀ L^{-3}` on every bond (`U = e^{iY}`, stronger than (1.40) at both
layers), `|Y(l)| < α₂ L^{-1}` on the bonds meeting `Ω₁` and `|Y(l)| < α₂` on all bonds ((1.41) at
both layers) and every gradient `|∇Y| ≤ G` has `|D*DY(l)| ≤ (2α₀ + 36 d α₂ L² G + 50 d α₂³ + 10 d α₀
α₂) L^{-3}` on the bonds `l` meeting `Ω₁` ((1.55) at the scale `L` of `Ω₁`, with `|V A|` replaced by
the largest gradient). Witness: `Y = 2π` on `⟨(-1, -1), e₁⟩`, `⟨(0, -1), e₂⟩`, `−2π` on `⟨(-1, 0),
e₁⟩`, `⟨(-1, -1), e₂⟩`, `0` elsewhere, `α₀ = 1`, `α₂ = 7`, `G = 13`, `l = ⟨(0, 0), e₁⟩`: `U = 1`,
`D*DY(l) = 2π`, and the right side is `(6552 L² + 34442) L^{-3} < 6`. NOT SHOWN: the small-field
regime (`α₂ = 7 > 2π`; `Y` is not the principal logarithm of `U = 1`); `d > 2`; (1.42). LABEL
RV134-f (verbatim): "At the flat background (U₀ = 1). A NEGATION, certified on its statement (the
proof read to the instantiation of the datum). The statement has no smallness of `α₂`: it negates
the bound of (1.55) at the constants `36d`, `50d`, `10d` for ALL Hermitian one-component fields on
`ℤ²` with the bounds of (1.7), (1.9) at the scale `L` on every plaquette and bond, `|Y| < α₂ L⁻¹` on
the bonds meeting `Ω₁ = {1 ≤ y₁, 0 ≤ y₂}`, `|Y| < α₂` on all bonds and every gradient at most `G`.
The datum, in the proof and in the docstring, is at `α₂ = 7 > 2π` with `e^{iY} = 1`, and the bond is
the corner bond `⟨(0, 0), e₁⟩`. THE TITLE SCOPE IS CONFIRMED: the nested setting, a corner bond, a
large field. It bears on the display (1.55) read with (1.40), (1.41) and the convention of CMP 99a
PDF p. 77 (a bond of `Ω` has at least one end-point in `Ω`) and with no smallness of `α₂`; the
derivation (PDF p. 84) reads the twist at the scale of `Ω_j` on all four bonds of a plaquette of a
bond of `Ω_j`, and at the corner bond one of them has no end-point in `Ω₁`. BY HAND, not compiled:
the rescaling from the spacing `η`; the geometric condition (1.4) for the quarter plane; (1.42) for
the datum. NOT SHOWN: anything for `α₂` bounded by a constant of `d` and `L`, the regime of
Proposition 3, where (1.54) and (1.55) at the printed constants stay NOT DECIDED; `d > 2`; a
torus." -/
theorem not_forall_norm_curlAdjointCurl_le_printed_of_meets (L : ℝ) (hL : 2000 ≤ L) :
    ¬ ∀ (Y : LatticeLink (ℤ × ℤ) (Fin 2) → selfAdjoint ℂ) (α₀ α₂ G : ℝ), 0 < α₀ →
      (∀ p : LatticePlaquette (ℤ × ℤ) (Fin 2),
        ‖((plaquetteHolonomy e₂ (twistField 1 Y) p : unitary ℂ) : ℂ) - 1‖ < α₀ * (L ^ 2)⁻¹) →
      (∀ l : LatticeLink (ℤ × ℤ) (Fin 2),
        ‖plaquetteDivergence e₂ 1 (twistField 1 Y) l‖ < α₀ * (L ^ 3)⁻¹) →
      (∀ l : LatticeLink (ℤ × ℤ) (Fin 2), l.Meets e₂ {y | 1 ≤ y.1 ∧ 0 ≤ y.2} →
        ‖(Y l : ℂ)‖ < α₂ * L⁻¹) →
      (∀ l : LatticeLink (ℤ × ℤ) (Fin 2), ‖(Y l : ℂ)‖ < α₂) →
      (∀ (ν : Fin 2) (l : LatticeLink (ℤ × ℤ) (Fin 2)),
        ‖covariantGrad e₂ 1 (1 : LatticeLink (ℤ × ℤ) (Fin 2) → unitary ℂ)
          (fun l ↦ (Y l : ℂ)) ν l‖ ≤ G) →
      ∀ l : LatticeLink (ℤ × ℤ) (Fin 2), l.Meets e₂ {y | 1 ≤ y.1 ∧ 0 ≤ y.2} →
        ‖curlAdjointCurl e₂ (1 : LatticeLink (ℤ × ℤ) (Fin 2) → unitary ℂ) 1
          (fun l ↦ (Y l : ℂ)) l‖ ≤
          (2 * α₀ + 36 * (Fintype.card (Fin 2) : ℝ) * α₂ * L ^ 2 * G +
            50 * (Fintype.card (Fin 2) : ℝ) * α₂ ^ 3 +
            10 * (Fintype.card (Fin 2) : ℝ) * α₀ * α₂) / L ^ 3 := by
  intro h
  have hL0 : 0 < L := by linarith
  let s : LatticeLink (ℤ × ℤ) (Fin 2) → ℤ := fun l ↦
    if l = ⟨(-1, -1), 0⟩ ∨ l = ⟨(0, -1), 1⟩ then 1
    else if l = ⟨(-1, 0), 0⟩ ∨ l = ⟨(-1, -1), 1⟩ then -1 else 0
  let Y : LatticeLink (ℤ × ℤ) (Fin 2) → selfAdjoint ℂ :=
    fun l ↦ (2 * Real.pi * (s l : ℝ)) • (1 : selfAdjoint ℂ)
  have hY (l : LatticeLink (ℤ × ℤ) (Fin 2)) :
      ((Y l : selfAdjoint ℂ) : ℂ) = ((2 * Real.pi * (s l : ℝ) : ℝ) : ℂ) := by
    simp only [Y, selfAdjoint.val_smul, selfAdjoint.val_one, Complex.real_smul, mul_one]
  have hs (l : LatticeLink (ℤ × ℤ) (Fin 2)) : |(s l : ℝ)| ≤ 1 := by
    simp only [s]
    split_ifs <;> norm_num
  have hnY (l : LatticeLink (ℤ × ℤ) (Fin 2)) : ‖((Y l : selfAdjoint ℂ) : ℂ)‖ ≤ 2 * Real.pi := by
    rw [hY, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [hs l, Real.pi_pos]
  have hU1 (l : LatticeLink (ℤ × ℤ) (Fin 2)) : selfAdjoint.expUnitary (Y l) = 1 := by
    ext
    rw [selfAdjoint.expUnitary_coe, ← Complex.exp_eq_exp_ℂ, hY, OneMemClass.coe_one]
    have e : I • ((2 * Real.pi * (s l : ℝ) : ℝ) : ℂ) = (s l : ℂ) * (2 * Real.pi * I) := by
      rw [smul_eq_mul]
      push_cast
      ring
    rw [e, Complex.exp_int_mul_two_pi_mul_I]
  have hU : twistField (1 : LatticeLink (ℤ × ℤ) (Fin 2) → unitary ℂ) Y = 1 := by
    funext l
    simp only [twistField, hU1, Pi.one_apply, mul_one]
  have hhol (p : LatticePlaquette (ℤ × ℤ) (Fin 2)) :
      ((plaquetteHolonomy e₂ (1 : LatticeLink (ℤ × ℤ) (Fin 2) → unitary ℂ) p : unitary ℂ) : ℂ) =
        1 := by
    simp [plaquetteHolonomy, squareHolonomy]
  have hdiv (l : LatticeLink (ℤ × ℤ) (Fin 2)) :
      plaquetteDivergence e₂ 1 (1 : LatticeLink (ℤ × ℤ) (Fin 2) → unitary ℂ) l = 0 := by
    simp [plaquetteDivergence_apply, squareHolonomy]
  have hmeet (l : LatticeLink (ℤ × ℤ) (Fin 2)) (hl : l.Meets e₂ {y | 1 ≤ y.1 ∧ 0 ≤ y.2}) :
      s l = 0 := by
    simp only [s]
    split_ifs with h1 h2
    · exfalso
      rcases h1 with rfl | rfl <;> rcases hl with h' | h' <;> simp at h'
    · exfalso
      rcases h2 with rfl | rfl <;> rcases hl with h' | h' <;> simp at h'
    · rfl
  have hC : curlAdjointCurl e₂ (1 : LatticeLink (ℤ × ℤ) (Fin 2) → unitary ℂ) 1
      (fun l ↦ (Y l : ℂ)) ⟨(0, 0), 0⟩ = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [curlAdjointCurl_eq, Fin.sum_univ_two]
    simp only [covariantSquareCurl_apply, hY]
    simp [s, unitaryConj_apply]
  have key := h Y 1 7 13 one_pos
    (fun p ↦ by
      rw [hU, hhol, sub_self, norm_zero]
      positivity)
    (fun l ↦ by
      rw [hU, hdiv, norm_zero]
      positivity)
    (fun l hl ↦ by
      rw [hY, hmeet l hl]
      simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, norm_zero]
      positivity)
    (fun l ↦ (hnY l).trans_lt (by nlinarith [Real.pi_lt_d2]))
    (fun ν l ↦ by
      rw [covariantGrad_one, latticeGrad_apply, inv_one, one_smul]
      refine (norm_sub_le _ _).trans ?_
      nlinarith [hnY ⟨l.site + e₂ ν, l.dir⟩, hnY l, Real.pi_lt_d2])
    ⟨(0, 0), 0⟩ (Or.inr (by simp))
  rw [hC, Complex.norm_real, Real.norm_of_nonneg (by positivity), Fintype.card_fin,
    le_div_iff₀ (by positivity)] at key
  have hπ := Real.pi_gt_three
  have hL2 : (4000000 : ℝ) ≤ L ^ 2 := by nlinarith
  have h6 : (5448 : ℝ) ≤ 6 * L - 6552 := by linarith
  have hprod : (4000000 : ℝ) * 5448 ≤ L ^ 2 * (6 * L - 6552) :=
    mul_le_mul hL2 h6 (by norm_num) (by positivity)
  have hL3 : 0 < L ^ 3 := by positivity
  have hpi3 : 6 * L ^ 3 < 2 * Real.pi * L ^ 3 := by nlinarith
  norm_num at key
  have hexp : L ^ 2 * (6 * L - 6552) = 6 * L ^ 3 - 6552 * L ^ 2 := by ring
  linarith

end LatticeGauge
