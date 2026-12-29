/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BasicEstimate
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The literal on-`Ω_j` reading of the basic estimate (1.54) is false

T. Bałaban, CMP 99 (1985), 75 (CMP 99a; local `reference_docs/10.1007@BF01466594`, §C, C.md:145,
journal p. 85) prints the basic estimate (1.54) "on `Ω_j`" under the twist bound (1.41)
`|A| < α₂ (L^j η)⁻¹` "on `Ω_j`" (C.md:61) and the background bound (0.1) (C.md:147: "it was
derived under the assumption (0.1) for `U₀` and (1.41) for `U₁`"). CMP 99a §A (A.md:27) reads a
domain through the bonds meeting it (`LatticeLink.Meets`). Read this way, (1.54) is false at the
boundary of `Ω_j`: the plaquette through a boundary link `l` has its opposite link `c` outside the
bonds meeting `Ω_j`, and (1.41) does not control the twist there (Divergences CMP99a-1.54; Codex
research note rs28 `l7.md`, (L7.2)). SCOPE: nothing is assumed off the links meeting `Ω`: the
print's situation at the lowest domain when `Ω₀ ≠ T_η` (A.md:19, :39); under (1.41) at every layer
the links off `Ω_j` carry the bound of the layer below and no counterexample is compiled there.

* `not_forall_norm_plaquetteDivergence_twistField_sub_sub_le_of_meets`: the negated sentence, the
  estimate of `norm_plaquetteDivergence_twistField_sub_sub_le` at the printed constants `36 d`,
  `50 d`, `10 d` with the twist bound only on the links meeting `Ω` (the gradient and background
  bounds on every link and plaquette: a stronger negation), at `d = 2`, `A = ℂ` (`U(1)`).

The corrected local form (the bounds on the complete stencil of the link) is
`norm_plaquetteDivergence_twistField_sub_sub_le` (BasicEstimate).
-/

@[expose] public section

open Complex

namespace LatticeGauge

/-- The unit steps `(1, 0)`, `(0, 1)` of the square lattice `ℤ × ℤ`. -/
local notation "e₂" => (![(1, 0), (0, 1)] : Fin 2 → ℤ × ℤ)

/-- **The literal on-`Ω_j` reading of the basic estimate (1.54) is false** (T. Bałaban, CMP 99
(1985), 75, (1.54), C.md:145, journal p. 85, with (1.41) "on `Ω_j`", C.md:61; Divergences
CMP99a-1.54; rs28 `l7.md` (L7.2)). The estimate of `norm_plaquetteDivergence_twistField_sub_sub_le`,
`‖D⋆∂U(l) - D⋆∂W(l) - i ξ² D⋆_W D_W Y(l)‖ ≤ ξ⁻¹ d (36 r γ + 50 r³ + 10 r ε)` for `U = e^{i Y} W`,
fails for a link `l` meeting `Ω` when the twist bound `‖Y‖ ≤ r` holds only on the links meeting
`Ω`, even with the gradient bound `γ` on every link and the background plaquettes within `ε` of
`1` everywhere. Witness: `d = 2` on `ℤ × ℤ`, `A = ℂ`, `W = 1`, `ξ = 1`, `Ω = {x | x.2 < 0}`,
`l = ⟨(0, -1), 0⟩`, `Y = 1` on the opposite link `c = ⟨(0, 0), 0⟩` of the plaquette of `l` along
`+e₁` (`c` does not meet `Ω`) and `0` elsewhere, `r = 1/1000`, `γ = 2`, `ε = 0`. Then
`D⋆∂U(l) = e^{-i} - 1`, `D⋆_W D_W Y(l) = -1`, the remainder `e^{-i} - 1 + i` has norm at least
`1 - cos 1 ≥ 4/9`, and the right side is `2 (0.072 + 5·10⁻⁸) < 1/6`. -/
theorem not_forall_norm_plaquetteDivergence_twistField_sub_sub_le_of_meets :
    ¬ ∀ (W : LatticeLink (ℤ × ℤ) (Fin 2) → unitary ℂ)
        (Y : LatticeLink (ℤ × ℤ) (Fin 2) → selfAdjoint ℂ) (ξ : ℝ), 0 < ξ →
      ∀ (Ω : Set (ℤ × ℤ)) (l : LatticeLink (ℤ × ℤ) (Fin 2)), l.Meets e₂ Ω →
      ∀ r γ ε : ℝ, 0 ≤ ε →
      (∀ l' : LatticeLink (ℤ × ℤ) (Fin 2), l'.Meets e₂ Ω → ‖(Y l' : ℂ)‖ ≤ r) →
      (∀ (ν : Fin 2) (l' : LatticeLink (ℤ × ℤ) (Fin 2)),
        |ξ| * ‖covariantGrad e₂ ξ W (fun l ↦ (Y l : ℂ)) ν l'‖ ≤ γ) →
      (∀ p : LatticePlaquette (ℤ × ℤ) (Fin 2),
        ‖((plaquetteHolonomy e₂ W p : unitary ℂ) : ℂ) - 1‖ ≤ ε) →
      ‖plaquetteDivergence e₂ ξ (twistField W Y) l - plaquetteDivergence e₂ ξ W l -
          I • ((ξ ^ 2) • curlAdjointCurl e₂ W ξ (fun l ↦ (Y l : ℂ)) l)‖ ≤
        ξ⁻¹ * (Fintype.card (Fin 2) * (36 * r * γ + 50 * r ^ 3 + 10 * r * ε)) := by
  intro h
  let c : LatticeLink (ℤ × ℤ) (Fin 2) := ⟨(0, 0), 0⟩
  let Y : LatticeLink (ℤ × ℤ) (Fin 2) → selfAdjoint ℂ := fun l' ↦ if l' = c then 1 else 0
  have hY (l' : LatticeLink (ℤ × ℤ) (Fin 2)) :
      ((Y l' : selfAdjoint ℂ) : ℂ) = if l' = c then 1 else 0 := by
    simp only [Y]
    split_ifs <;> rfl
  have hU (l' : LatticeLink (ℤ × ℤ) (Fin 2)) :
      twistField 1 Y l' = if l' = c then selfAdjoint.expUnitary 1 else 1 := by
    simp only [twistField, Y, Pi.one_apply, mul_one]
    split_ifs <;> simp
  have key := h 1 Y 1 one_pos {x | x.2 < 0} ⟨(0, -1), 0⟩ (Or.inl (by simp)) (1 / 1000) 2 0
    le_rfl ?_ ?_ ?_
  · have hD : plaquetteDivergence e₂ 1 (twistField 1 Y) ⟨(0, -1), 0⟩ =
        starRingEnd ℂ (cexp I) - 1 := by
      rw [plaquetteDivergence_apply, Fin.sum_univ_two]
      simp only [squareHolonomy, hU]
      have hinv : (((selfAdjoint.expUnitary (1 : selfAdjoint ℂ))⁻¹ : unitary ℂ) : ℂ) =
          starRingEnd ℂ (cexp I) := by
        rw [← Unitary.star_eq_inv, Unitary.coe_star, selfAdjoint.expUnitary_coe,
          ← Complex.exp_eq_exp_ℂ, Complex.star_def]
        simp
      simp [c, hinv]
    have hD0 : plaquetteDivergence e₂ 1 (1 : LatticeLink (ℤ × ℤ) (Fin 2) → unitary ℂ)
        ⟨(0, -1), 0⟩ = 0 := by
      simp [plaquetteDivergence_apply, squareHolonomy]
    have hC : curlAdjointCurl e₂ (1 : LatticeLink (ℤ × ℤ) (Fin 2) → unitary ℂ) 1
        (fun l ↦ (Y l : ℂ)) ⟨(0, -1), 0⟩ = -1 := by
      rw [curlAdjointCurl_eq, Fin.sum_univ_two]
      simp only [covariantSquareCurl_apply, hY]
      simp [c, unitaryConj_apply]
    rw [hD, hD0, hC] at key
    have hre : (starRingEnd ℂ (cexp I) - 1 - 0 - I • (1 : ℝ) ^ 2 • (-1 : ℂ)).re =
        Real.cos 1 - 1 := by
      simp [Complex.exp_re]
    have h1 := Complex.abs_re_le_norm
      (starRingEnd ℂ (cexp I) - 1 - 0 - I • (1 : ℝ) ^ 2 • (-1 : ℂ))
    rw [hre, abs_of_nonpos (by linarith [Real.cos_one_le])] at h1
    norm_num at key h1
    linarith [Real.cos_one_le]
  · intro l' hl'
    rw [hY]
    split_ifs with hc
    · subst hc
      exfalso
      rcases hl' with h' | h' <;> simp [c] at h'
    · simp
  · intro ν l'
    rw [covariantGrad_one, latticeGrad_apply, abs_one, one_mul, inv_one, one_smul, hY, hY]
    refine (norm_sub_le _ _).trans ?_
    have h1 (p : Prop) [Decidable p] : ‖(if p then (1 : ℂ) else 0)‖ ≤ 1 := by
      split_ifs <;> simp
    linarith [h1 ((⟨l'.site + e₂ ν, l'.dir⟩ : LatticeLink (ℤ × ℤ) (Fin 2)) = c), h1 (l' = c)]
  · intro p
    simp [plaquetteHolonomy, squareHolonomy]

end LatticeGauge
