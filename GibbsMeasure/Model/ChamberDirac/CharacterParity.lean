/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.SeamLeading

/-!
# The level-zero determinant is not even at a non-real boundary character

QED3 (`QED3/QED3.tex` 31a47c5 l.6428–6431) runs FBM1's chamber analysis on the torus with any
unitary character `f(c + R e_μ, g) = -e^{iθ_μ} f(c, g)`, and prop:local-determinant-expansion
(l.8279–8296) asserts at fixed character `δZ_θ(A) / δZ_θ(0) = exp (∑_X E^det(X, A))` with
`E^d(X, ·)` the four-term average of `Ẽ(X, ·)` over `A ↦ -A`, `A ↦ Ā` (l.8268–8272), which is
even in `A`. This file proves a **cornered obstruction, NOT the source-object negation**
(Divergences QED3-CHAR-EVENNESS, Codex rs97 §3.2 and RV23, the exact route (G-a)–(G-e), no
numerics). Its blocks are the carrier's cornered level-zero blocks `⌊x / L⌋` with their phases,
not the source's centred `L`-blocks `|c - L z|_∞ < L/2` (l.6884–6889, phases l.7096–7125) with
`δZ_0 = det F₀` (l.7730–7735). The named negation on the centred source objects is
`exists_not_fixedCharacter_quotient_centred` (CentredCharacterParity), which transports this
obstruction by the half-block translation.

Let the character have `χ₁ = χ₂ = 1` and add the constant field `a₀` along `0` with total phases
`e^{i e (α {0} ± N a₀)} = ±1` (at `θ = (π/2, π, π)`, `a₀ = π / (2 e N)`: `exp_seam_pi_div_two`).
Then `δZ_m(± A + A_χ) = det (m + K_{±1})`, `K_z` the zero-field operator twisted by `z` across the
seam (`det_levelZero_const_add_seam_eq_twist`). The principal-minor sums `e_{2N'}(K_{±1})` differ
by `2 (e_{2N'}(K⁻) + e_{2N'}(K⁺)) = -8 N'^2 q^{N'} (-3)^{N'} ((ρ - 1)^{N'} + (ρ + 1)^{N'}) ≠ 0`
(`sum_det_submatrix_levelZero_twist_ne`), so the two determinants agree for only finitely many
masses (`finite_setOf_det_levelZero_const_add_seam_eq`); outside them the fixed-character
quotient on the cornered `δZ` fails at `A` or at `-A` for every family of local terms
(`exists_finite_not_fixedCharacter_quotient`).

Scope: the cornered level-zero objects of the carrier's finals (`L ≥ 3`, `N' ≥ 2` blocks per
direction, chamber spinors, FBM1's weights, `b_L = L⁻¹`, any `ρ > 0`, any charge). The fields
`±A` satisfy the carrier's CLOSED cornered predicate `IsLocallyGaugeBounded` at every bound
`t ≥ 0` (`isLocallyGaugeBounded_const`, `IsLocallyGaugeBounded.neg`); this is not the source's
STRICT centred domain `G̃₀` (l.7215–7219). The restatement on the source's centred objects with
strict centred membership is not in this file: it is `exists_not_fixedCharacter_quotient_centred`
(CentredCharacterParity; Divergences QED3-CHAR-EVENNESS).

Scope of the defect: l.6428–6431 is a sentence of the propagator subsection; the false step is
carrying it into the fixed-character quotient l.8291–8292 and the determinant evenness
l.8384–8385. FBM1 (`QED3/OLD/Submanuscripts`) l.333–341 and l.1943–1944 fix antiperiodic
fermions for integration; neither they nor QED3 thm:main are refuted here.

## Main results

* `torusCoarse_levelZero_add_single`, with `torusCoarse_levelZero_apply`,
  `card_filter_torusCoarse_levelZero`, `card_filter_torusCoarse_levelZero_mod`,
  `card_filter_torusCoarse_levelZero_fst` (in `ChamberDirac/LevelZeroSmallFieldGain`): the counting
  facts of the carrier's cornered level-zero blocks `⌊x / L⌋`; the source's centred partition
  (l.6884–6889) only after transport (CentredCharacterParity). `torusCoarse_levelZero_add_single`
  stays here: it uses `ZMod.val_add_one_add_ite` (`AbelianGauge/QuasiPeriodic`), which
  `LevelZeroSmallFieldGain` does not import.
* `pow_sub_one_add_pow_add_one_pos`, `trace_pow_crossing_add`; at their homes
  `Matrix.finite_setOf_det_smul_one_add_eq` (`Mathlib/LinearAlgebra/Matrix/Charpoly/SquareZero`),
  `not_div_eq_exp_symmetrizedTerm_of_ne` (`ChamberDirac/SymmetrizedDeterminant`),
  `chamberDiracC_add_mass` (`ChamberDirac/ComplexLinkField`).
* `sum_det_submatrix_levelZero_twist_sub`, `sum_det_submatrix_levelZero_twist_sub_five` (rs97
  (3.6): `8 N'^2 (3^{N'} - 1) / 100^{N'}` at `L = 5`, `ρ = 1/2`, odd `N'`, with `κ = 8` from
  `card_filter_signedPerm_right_left_eq_eight` in `Mathlib/GroupTheory/SignedPerm/Basic`).
* `sum_det_submatrix_levelZero_twist_ne`, `det_levelZero_const_add_seam_eq_twist`,
  `finite_setOf_det_levelZero_const_add_seam_eq`, `exists_finite_not_fixedCharacter_quotient`,
  `exp_seam_pi_div_two`, `isLocallyGaugeBounded_const`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain ZMod Polynomial EuclideanSpace
open LatticeGauge LatticeGauge.Abelian

namespace AffineSignedPerm

section Blocks

variable {L N' : ℕ} [NeZero L] [NeZero N'] {ι : Type*}

/-- **Stepping out of the last layer of a level-zero block enters the next block.** -/
theorem torusCoarse_levelZero_add_single [DecidableEq ι] (x : ι → ZMod (L ^ 0 * (L * N')))
    (μ₀ : ι) (h : (x μ₀).val % L = L - 1) :
    torusCoarse L N' (torusCoarse (L ^ 0) (L * N') (x + Pi.single μ₀ 1)) =
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) + Pi.single μ₀ 1 := by
  have hL : 0 < L := NeZero.pos L
  funext ν
  rw [Pi.add_apply, torusCoarse_levelZero_apply, torusCoarse_levelZero_apply]
  by_cases hν : ν = μ₀
  · subst hν
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same]
    have hv := val_add_one_add_ite (x ν)
    by_cases h1 : x ν = -1
    · have hN : (x ν).val = L * N' - 1 := by rw [h1, val_neg_one_eq, pow_zero, one_mul]
      have hN' : 1 ≤ N' := NeZero.one_le
      have hLN : L ≤ L * N' := Nat.le_mul_of_pos_right L hN'
      have hdm : (x ν).val / L = N' - 1 :=
        ((Nat.div_mod_unique (a := (x ν).val) (b := L) (c := L - 1) (d := N' - 1) hL).2
          ⟨by rw [hN, Nat.mul_sub_one]; omega, by omega⟩).1
      rw [h1, neg_add_cancel, ZMod.val_zero, Nat.zero_div, ← h1, hdm, Nat.cast_sub hN',
        Nat.cast_one, sub_add_cancel, ZMod.natCast_self, Nat.cast_zero]
    · rw [ite_eq_right h1, add_zero] at hv
      have h2 : (x ν + 1).val = (x ν).val + 1 := by omega
      have hmd := Nat.mod_add_div (x ν).val L
      have hdm : ((x ν).val + 1) / L = (x ν).val / L + 1 :=
        ((Nat.div_mod_unique (a := (x ν).val + 1) (b := L) (c := 0) (d := (x ν).val / L + 1)
          hL).2 ⟨by rw [mul_add, mul_one]; omega, hL⟩).1
      rw [h2, hdm, Nat.cast_add, Nat.cast_one]
  · rw [Pi.add_apply, Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν, add_zero, add_zero]

end Blocks

section Determinant

end Determinant

section Parity

/-- **A positive Wilson parameter keeps `(ρ - 1)^k + (ρ + 1)^k` positive.** -/
theorem pow_sub_one_add_pow_add_one_pos {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    0 < (ρ - 1) ^ k + (ρ + 1) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have h1 : |ρ - 1| < ρ + 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have h2 : |ρ - 1| ^ k < (ρ + 1) ^ k := pow_lt_pow_left₀ h1 (abs_nonneg _) hk.ne'
    have h3 : -|ρ - 1| ^ k ≤ (ρ - 1) ^ k := by rw [← abs_pow]; exact neg_abs_le _
    linarith

/-- **The traces of the crossing blocks** of the chamber spinors (`γ_μ = diag(σ_μ, -σ_μ)`,
weight `w_{n+1} = 6`): `tr E₊^k + tr E₋^k = 4 (-3)^k ((ρ - 1)^k + (ρ + 1)^k)` for
`E₊ = -3 (ρ - γ_μ)`, `E₋ = -3 (ρ + γ_μᵀ)`. -/
theorem trace_pow_crossing_add (ρ : ℝ) (μ : Fin 3) (k : ℕ) :
    trace ((-((6 / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - fromBlocks (pauli μ) 0 0 (-pauli μ))) ^ k) +
      trace ((-((6 / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 + (fromBlocks (pauli μ) 0 0 (-pauli μ))ᵀ)) ^ k) =
      4 * (-3 : ℂ) ^ k * (((ρ : ℂ) - 1) ^ k + ((ρ : ℂ) + 1) ^ k) := by
  set G : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks (pauli μ) 0 0 (-pauli μ)
  have hG : G * G = 1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp [pauli_mul_self]
  have hGt : Gᵀ * Gᵀ = 1 := by rw [← transpose_mul, hG, transpose_one]
  have htr : trace G = 0 := by
    simp only [G, Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₂₂, Matrix.neg_apply, Finset.sum_neg_distrib, add_neg_cancel]
  have htrt : trace Gᵀ = 0 := by rw [trace_transpose, htr]
  have h1 : trace (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = 4 := by
    rw [trace_one]
    simp
  have e1 : -((6 / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - G) = (-(3 * ρ) : ℂ) • 1 + (3 : ℂ) • G := by
    rw [smul_sub, smul_smul]
    push_cast
    module
  have e2 : -((6 / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 + Gᵀ) = (-(3 * ρ) : ℂ) • 1 + (-3 : ℂ) • Gᵀ := by
    rw [smul_add, smul_smul]
    push_cast
    module
  rw [e1, e2, trace_pow_smul_one_add_smul hG, trace_pow_smul_one_add_smul hGt, htr, htrt, h1]
  rw [show -(3 * (ρ : ℂ)) + 3 = -3 * ((ρ : ℂ) - 1) by ring,
    show -(3 * (ρ : ℂ)) - 3 = -3 * ((ρ : ℂ) + 1) by ring,
    show -(3 * (ρ : ℂ)) + -3 = -3 * ((ρ : ℂ) + 1) by ring,
    show -(3 * (ρ : ℂ)) - -3 = -3 * ((ρ : ℂ) - 1) by ring, mul_pow, mul_pow]
  ring

end Parity

section Assembly

variable {L N' : ℕ} [NeZero L] [NeZero N']

/-- **The leading-minor difference of the twisted level-zero operators** (`L ≥ 3`, `N' ≥ 2`, any
`ρ`, the chamber spinors, FBM1's weights, `b_L = L⁻¹`, any mass; Codex rs97 (3.6) before its
specialisation): `e_{2N'}(K_1) - e_{2N'}(K_{-1}) = 2 (e_{2N'}(K⁻) + e_{2N'}(K⁺))
= -8 N'^2 q^{N'} (-3)^{N'} ((ρ - 1)^{N'} + (ρ + 1)^{N'})` along the coordinate `0`, with
`q = κ L² b_L / (L³ · 48)` and `κ = #{r | r.right 0 = 0, r.left 0 = 1}` (`= 8`,
`card_filter_signedPerm_right_left_eq_eight`) (`Matrix.sum_det_submatrix_twist_of_mul_eq`,
`sum_det_submatrix_penalty_add_crossing`, `sum_det_submatrix_ite_blockHeight_eq_neg`,
`trace_pow_crossing_add`). -/
theorem sum_det_submatrix_levelZero_twist_sub (hL : 3 ≤ L) (hN' : 2 ≤ N') (ρ M : ℝ) :
    ∑ S ∈ univ.powersetCard (2 * N'),
      ((of fun a b : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        (1 : ℂ) ^ seamWind (a.1.1 0) (b.1.1 0) *
        (chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ M (fun _ ↦ 1) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1)) 1 :
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ)
          a b).submatrix
        (Subtype.val : S → _) Subtype.val).det -
    ∑ S ∈ univ.powersetCard (2 * N'),
      ((of fun a b : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        (-1 : ℂ) ^ seamWind (a.1.1 0) (b.1.1 0) *
        (chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ M (fun _ ↦ 1) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1)) 1 :
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ)
          a b).submatrix
        (Subtype.val : S → _) Subtype.val).det =
      -8 * (N' : ℂ) ^ 2 * (((#{r : SignedPerm (Fin 3) | r.right 0 = 0 ∧ r.left 0 = 1} * L ^ 2 : ℕ) :
        ℂ) * ((((L : ℝ)⁻¹ : ℝ) : ℂ) /
          ((L ^ (2 + 1) * Fintype.card (SignedPerm (Fin 3)) : ℕ) : ℂ))) ^ N' * (-3 : ℂ) ^ N' *
        (((ρ : ℂ) - 1) ^ N' + ((ρ : ℂ) + 1) ^ N') := by
  have hNL : L * N' = L ^ 0 * (L * N') := by rw [pow_zero, one_mul]
  have hβ := isTorusBlocks_levelZero (L := L) (N' := N') (ι := Fin 3)
  have hNG : 0 < 2 * N' * (L - 1) := Nat.mul_pos (by omega) (by omega)
  have hj : (L - 1) * (2 * N') = 2 * N' * (L - 1) := by ring
  have hA := fun a b h ↦ abs_blockHeight_sub_le (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
    ![6, 6 * √2, 6 * √2, 6] ρ M (by omega) hN' hNL hβ 0 (((L : ℝ)⁻¹ : ℝ) : ℂ) a b h
  generalize hK : (chamberDiracC (torusCast (L ^ 0 * (L * N')))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ M (fun _ ↦ 1) +
      (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1)) 1 :
      Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ) = K at hA ⊢
  rw [sum_det_submatrix_twist_of_mul_eq K (fun a ↦ blockHeight L (a.1.1 0))
      (fun a b ↦ seamWind (a.1.1 0) (b.1.1 0)) hNG hA hj (one_ne_zero : (1 : ℂ) ≠ 0),
    sum_det_submatrix_twist_of_mul_eq K (fun a ↦ blockHeight L (a.1.1 0))
      (fun a b ↦ seamWind (a.1.1 0) (b.1.1 0)) hNG hA hj (neg_ne_zero.2 one_ne_zero : (-1 : ℂ) ≠ 0)]
  subst hK
  have hshift := fun x h ↦ torusCoarse_levelZero_add_single (L := L) (N' := N') x (0 : Fin 3) h
  have hlayer := fun e ↦ card_filter_torusCoarse_levelZero_mod (L := L) (N' := N') (n := 2) e 0
    (t := L - 1) (by omega)
  have hblock := card_filter_torusCoarse_levelZero_fst (L := L) (N' := N') (n := 2)
  rw [sum_det_submatrix_ite_blockHeight_eq_neg (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      ![6, 6 * √2, 6 * √2, 6] ρ M hL hN' hNL hβ 0 hshift hlayer hblock,
    sum_det_submatrix_penalty_add_crossing (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      ![6, 6 * √2, 6 * √2, 6] ρ M hL hN' hNL hβ 0 hshift hlayer hblock]
  have hw : (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last (2 + 1)) = 6 := rfl
  rw [hw]
  have hsum := trace_pow_crossing_add ρ 0 N'
  linear_combination (2 * (-((N' : ℂ) ^ 2) *
    (((#{r : SignedPerm (Fin 3) | r.right 0 = 0 ∧ r.left 0 = 1} * L ^ 2 : ℕ) : ℂ) *
      ((((L : ℝ)⁻¹ : ℝ) : ℂ) / ((L ^ (2 + 1) * Fintype.card (SignedPerm (Fin 3)) : ℕ) : ℂ))) ^ N'))
    * hsum

/-- **The twisted level-zero operators at the characters `±1` have different leading minors**
(`L ≥ 3` odd or even, `N' ≥ 2`, `ρ > 0`, the chamber spinors, FBM1's weights, `b_L = L⁻¹`, any
mass): `e_{2N'}(K_1) - e_{2N'}(K_{-1}) = 2 (e_{2N'}(K⁻) + e_{2N'}(K⁺))
= -8 N'^2 q^{N'} (-3)^{N'} ((ρ - 1)^{N'} + (ρ + 1)^{N'}) ≠ 0` along the coordinate `0`
(`sum_det_submatrix_levelZero_twist_sub`, `Matrix.sum_det_submatrix_twist_of_mul_eq`,
`sum_det_submatrix_penalty_add_crossing`, `sum_det_submatrix_ite_blockHeight_eq_neg`,
`trace_pow_crossing_add`). -/
theorem sum_det_submatrix_levelZero_twist_ne (hL : 3 ≤ L) (hN' : 2 ≤ N') {ρ : ℝ} (hρ : 0 < ρ)
    (M : ℝ) :
    ∑ S ∈ univ.powersetCard (2 * N'),
      ((of fun a b : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        (1 : ℂ) ^ seamWind (a.1.1 0) (b.1.1 0) *
        (chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ M (fun _ ↦ 1) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1)) 1 :
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ)
          a b).submatrix
        (Subtype.val : S → _) Subtype.val).det ≠
    ∑ S ∈ univ.powersetCard (2 * N'),
      ((of fun a b : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        (-1 : ℂ) ^ seamWind (a.1.1 0) (b.1.1 0) *
        (chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ M (fun _ ↦ 1) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1)) 1 :
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ)
          a b).submatrix
        (Subtype.val : S → _) Subtype.val).det := by
  rw [← sub_ne_zero, sum_det_submatrix_levelZero_twist_sub hL hN' ρ M]
  set q : ℂ := ((#{r : SignedPerm (Fin 3) | r.right 0 = 0 ∧ r.left 0 = 1} * L ^ 2 : ℕ) : ℂ) *
    ((((L : ℝ)⁻¹ : ℝ) : ℂ) / ((L ^ (2 + 1) * Fintype.card (SignedPerm (Fin 3)) : ℕ) : ℂ))
  have hκ : 0 < #{r : SignedPerm (Fin 3) | r.right 0 = 0 ∧ r.left 0 = 1} :=
    Finset.card_pos.2 ⟨1, by simp⟩
  have hq : q ≠ 0 := by
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    refine mul_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_ne_zero hκ.ne' (pow_ne_zero _ (NeZero.ne L))))
      (div_ne_zero ?_ (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne L))
        Fintype.card_ne_zero)))
    push_cast
    exact inv_ne_zero hL0
  have hpos := pow_sub_one_add_pow_add_one_pos hρ N'
  have hρne : ((ρ : ℂ) - 1) ^ N' + ((ρ : ℂ) + 1) ^ N' ≠ 0 := by
    have : (((ρ - 1) ^ N' + (ρ + 1) ^ N' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    push_cast at this
    exact this
  have hN'0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N')
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ hN'0)) (pow_ne_zero _ hq)) (pow_ne_zero _ (by norm_num))) hρne

/-- **Codex rs97 (3.6)**: at the source's `L = 5`, `ρ = 1/2` (QED3.tex 31a47c5 l.6878, l.6426)
and odd `N'` (the source's `B = R / L = 13 M`, `M = 5^j`), the leading-minor difference of the
twisted level-zero operators is `e_{2N'}(K_1) - e_{2N'}(K_{-1}) = 8 N'^2 (3^{N'} - 1) / 100^{N'}`
(`sum_det_submatrix_levelZero_twist_sub` at `κ = 8`, `#SignedPerm (Fin 3) = 48`, `q = 1/150`).
The nonvanishing used by `finite_setOf_det_levelZero_const_add_seam_eq` needs only `κ > 0`. -/
theorem sum_det_submatrix_levelZero_twist_sub_five (hL5 : L = 5) (hN' : 2 ≤ N') (hodd : Odd N')
    {ρ : ℝ} (hρ : ρ = 1 / 2) (M : ℝ) :
    ∑ S ∈ univ.powersetCard (2 * N'),
      ((of fun a b : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        (1 : ℂ) ^ seamWind (a.1.1 0) (b.1.1 0) *
        (chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ M (fun _ ↦ 1) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1)) 1 :
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ)
          a b).submatrix
        (Subtype.val : S → _) Subtype.val).det -
    ∑ S ∈ univ.powersetCard (2 * N'),
      ((of fun a b : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        (-1 : ℂ) ^ seamWind (a.1.1 0) (b.1.1 0) *
        (chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ M (fun _ ↦ 1) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1)) 1 :
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ)
          a b).submatrix
        (Subtype.val : S → _) Subtype.val).det =
      8 * (N' : ℂ) ^ 2 * (3 ^ N' - 1) / 100 ^ N' := by
  subst hL5 hρ
  rw [sum_det_submatrix_levelZero_twist_sub (by norm_num) hN' (1 / 2) M,
    card_filter_signedPerm_right_left_eq_eight,
    show Fintype.card (SignedPerm (Fin 3)) = 48 by decide]
  have hq : (((8 * 5 ^ 2 : ℕ) : ℂ) * (((((5 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) /
      ((5 ^ (2 + 1) * 48 : ℕ) : ℂ))) = 1 / 150 := by push_cast; norm_num
  have h1 : (((1 / 2 : ℝ) : ℂ) - 1) = -(1 / 2) := by push_cast; norm_num
  have h2 : (((1 / 2 : ℝ) : ℂ) + 1) = 3 / 2 := by push_cast; norm_num
  have h150 : (150 : ℂ) ^ N' = 3 ^ N' * 100 ^ N' / 2 ^ N' := by
    rw [← mul_pow, ← div_pow]; norm_num
  rw [hq, h1, h2, hodd.neg_pow, hodd.neg_pow, div_pow, div_pow, div_pow, h150]
  have ha : (3 : ℂ) ^ N' ≠ 0 := pow_ne_zero _ (by norm_num)
  have hb : (2 : ℂ) ^ N' ≠ 0 := pow_ne_zero _ (by norm_num)
  have hc : (100 : ℂ) ^ N' ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

/-- `δZ` of the cornered level-zero operator at a constant field along `0` plus a seam character
with `χ₁ = χ₂ = 1` is `det (m + K_z)`, `K_z` the zero-field operator twisted by
`z = e^{i e (α {0} + N a₀)}` (`det_levelZero_const_add_seam`,
`chamberDiracC_add_blockMeanUnits_seam_eq_twist`). -/
theorem det_levelZero_const_add_seam_eq_twist (hL : 3 ≤ L) (hN' : 2 ≤ N') (ρ m e a₀ : ℝ)
    (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (hα : ∀ ν, ν ≠ 0 → Complex.exp (Complex.I * e * α (Set.powersetCard.ofSingleton ν)) = 1) :
    (chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (expLinkC e ((fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))) +
      (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
        (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
          ((fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0) +
            fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)))).det =
      det ((m : ℂ) • 1 + of fun a b ↦
        Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
          (L ^ 0 * (L * N') : ℕ) * a₀)) ^ seamWind (a.1.1 0) (b.1.1 0) *
        (chamberDiracC (torusCast (L ^ 0 * (L * N')))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fun _ ↦ 1) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1)) 1 :
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ)
          a b) := by
  have hNL : L ^ 0 * (L * N') = L * N' := by rw [pow_zero, one_mul]
  have h2L : 2 * L ≤ L * N' := by
    have := Nat.mul_le_mul_left L hN'
    omega
  have hN : 2 < L ^ 0 * (L * N') := by omega
  set α' : Set.powersetCard (Fin 3) 1 → ℝ := fun I ↦ α I +
    if (0 : Fin 3) ∈ (I : Finset (Fin 3)) then ((L ^ 0 * (L * N') : ℕ) : ℝ) * a₀ else 0 with hα'
  have h0 : α' (Set.powersetCard.ofSingleton 0) =
      α (Set.powersetCard.ofSingleton 0) + (L ^ 0 * (L * N') : ℕ) * a₀ := by
    have hm : (0 : Fin 3) ∈ ((Set.powersetCard.ofSingleton (0 : Fin 3) :
        Set.powersetCard (Fin 3) 1) : Finset (Fin 3)) := Finset.mem_singleton_self 0
    simp only [hα', ite_eq_left hm]
  have hν (ν : Fin 3) (h : ν ≠ 0) : α' (Set.powersetCard.ofSingleton ν) =
      α (Set.powersetCard.ofSingleton ν) := by
    have hm : (0 : Fin 3) ∉ ((Set.powersetCard.ofSingleton ν :
        Set.powersetCard (Fin 3) 1) : Finset (Fin 3)) := Finset.notMem_singleton.2 (Ne.symm h)
    simp only [hα', ite_eq_right hm, add_zero]
  have hβ : ∀ x y : Fin 3 → ZMod (L ^ 0 * (L * N')),
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) =
        torusCoarse L N' (torusCoarse (L ^ 0) (L * N') y) → x 0 = -1 → y 0 ≠ 0 := by
    intro x y hxy hx hy
    have h := (isTorusBlocks_levelZero.2 x y).1 hxy 0
    rw [hx, hy, val_neg_one_eq, ZMod.val_zero, Nat.zero_div, Nat.div_eq_zero_iff] at h
    omega
  rw [det_levelZero_const_add_seam (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      ![6, 6 * √2, 6 * √2, 6] ρ _ L N' 0 e a₀ α α' h0 hν,
    chamberDiracC_add_mass, add_assoc,
    chamberDiracC_add_blockMeanUnits_seam_eq_twist _ _ _ _ hN e α'
      (fun ν h ↦ by rw [hν ν h]; exact hα ν h) _ hβ, h0]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- **The cornered level-zero determinant at a non-real character is not even in the constant
field** (Divergences QED3-CHAR-EVENNESS; cornered obstruction, NOT the source-object negation
`exists_not_fixedCharacter_quotient_centred` of QED3.tex 31a47c5 l.6428–6431 carried into
l.8291–8292: the blocks are cornered `⌊x / L⌋`, not the centred blocks of l.6884–6889, and `δZ` is
not the source's `det F₀` of l.7730–7735): on the
carrier's cornered level-zero torus `(ℤ/N)^3`, `N = L N'`, `L ≥ 3`,
`N' ≥ 2`, the chamber spinors, FBM1's weights `(6, 6√2, 6√2, 6)`, `b_L = L⁻¹`, any `ρ > 0` and
charge `e`, a seam character with `χ₁ = χ₂ = 1` and a constant field `a₀` along `0` such that the
total phases are `e^{i e (α {0} ± N a₀)} = ±1`, the determinants `δZ_m(± A + A_χ)` agree for
only finitely many masses `m > 0`. -/
theorem finite_setOf_det_levelZero_const_add_seam_eq (hL : 3 ≤ L) (hN' : 2 ≤ N') {ρ : ℝ}
    (hρ : 0 < ρ) (e a₀ : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (hα : ∀ ν, ν ≠ 0 → Complex.exp (Complex.I * e * α (Set.powersetCard.ofSingleton ν)) = 1)
    (hp : Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
      (L ^ 0 * (L * N') : ℕ) * a₀)) = 1)
    (hm' : Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
      (L ^ 0 * (L * N') : ℕ) * -a₀)) = -1) :
    {m : ℝ | 0 < m ∧
      (chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e ((fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0) +
            fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))) +
        (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
            ((fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0) +
              fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)))).det =
      (chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e (-(fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0) +
            fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))) +
        (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
            (-(fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0) +
              fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)))).det}.Finite := by
  have hfin := Matrix.finite_setOf_det_smul_one_add_eq
    (sum_det_submatrix_levelZero_twist_ne hL hN' hρ
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
  refine (hfin.preimage Complex.ofReal_injective.injOn).subset fun m hm ↦
    ⟨Complex.ofReal_ne_zero.2 hm.1.ne', ?_⟩
  have hneg : -(fun b : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 ↦
      if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0) =
      fun b ↦ if (linkEquiv.symm b).2 = 0 then ((-a₀ : ℝ) : ℂ) else 0 := by
    funext b
    simp only [Pi.neg_apply]
    split_ifs <;> simp
  have h2 := hm.2
  rw [hneg, det_levelZero_const_add_seam_eq_twist hL hN' _ _ _ _ α hα,
    det_levelZero_const_add_seam_eq_twist hL hN' _ _ _ _ α hα,
    hp, Complex.ofReal_neg, hm'] at h2
  exact h2

/-- **The fixed-character quotient fails on the cornered level-zero objects** (Divergences
QED3-CHAR-EVENNESS; cornered obstruction, NOT the source-object negation, which is
`exists_not_fixedCharacter_quotient_centred` (CentredCharacterParity): `δZ` below uses the
cornered blocks `⌊x / L⌋` and their phases, not the centred `L`-blocks of l.6884–6889, 7096–7125
and `det F₀` of l.7730–7735; QED3.tex 31a47c5 l.6428–6431 extend the propagator analysis to any
unitary character, and
prop:local-determinant-expansion l.8279–8296 asserts at fixed character
`δZ_θ(A) / δZ_θ(0) = exp (∑_X E^det(X, A))` with `E^d` the four-term average of `Ẽ` over
`A ↦ -A`, `A ↦ Ā`, l.8268–8272): at the data of `finite_setOf_det_levelZero_const_add_seam_eq`,
outside a finite set of masses `m > 0`, no family `Ẽ` of local terms over any finite set of
polymers satisfies the fixed-character quotient of this cornered `δZ` at both `A` and `-A` (the
character is the seam connection `A_χ`, so `δZ_θ(B) = δZ(B + A_χ)` and
`Ẽ_θ(X, B) = Ẽ(X, B + A_χ)`). -/
theorem exists_finite_not_fixedCharacter_quotient (hL : 3 ≤ L) (hN' : 2 ≤ N') {ρ : ℝ}
    (hρ : 0 < ρ) (e a₀ : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (hα : ∀ ν, ν ≠ 0 → Complex.exp (Complex.I * e * α (Set.powersetCard.ofSingleton ν)) = 1)
    (hp : Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
      (L ^ 0 * (L * N') : ℕ) * a₀)) = 1)
    (hm' : Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
      (L ^ 0 * (L * N') : ℕ) * -a₀)) = -1) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ m : ℝ, 0 < m → m ∉ S → ∀ {ι : Type} (P : Finset ι)
      (Et : ι → (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ),
      let Aχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
        fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
      let A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
        fun b ↦ if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0
      let δZ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun B ↦
        (chamberDiracC (torusCast (L ^ 0 * (L * N')))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e B) +
          (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) B)).det
      ¬(δZ (A + Aχ) / δZ Aχ = Complex.exp (∑ X ∈ P,
          (symmetrizedTerm (fun B ↦ Et X (B + Aχ)) A - symmetrizedTerm (fun B ↦ Et X (B + Aχ)) 0)) ∧
        δZ (-A + Aχ) / δZ Aχ = Complex.exp (∑ X ∈ P,
          (symmetrizedTerm (fun B ↦ Et X (B + Aχ)) (-A) -
            symmetrizedTerm (fun B ↦ Et X (B + Aχ)) 0))) := by
  refine ⟨_, finite_setOf_det_levelZero_const_add_seam_eq hL hN' hρ e a₀ α hα hp hm',
    fun m hm hS ι P Et ↦ ?_⟩
  intro Aχ A δZ
  exact not_div_eq_exp_symmetrizedTerm_of_ne P Et δZ fun h ↦ hS ⟨hm, h⟩

/-- **The source's admissible character and field** (Codex rs97 §3.2): `θ = (π/2, π, π)`, i.e. the
seam coefficients `α {0} = (π/2 + π)/e`, `α {ν} = (π + π)/e` (`χ_ν = -e^{iθ_ν}`), and the
constant field `a₀ = π / (2 e N)` along `0` give total phases `+1` at `A` and `-1` at `-A`, the
hypotheses of `exists_finite_not_fixedCharacter_quotient`. -/
theorem exp_seam_pi_div_two {N : ℕ} (hN : N ≠ 0) {e : ℝ} (he : e ≠ 0) :
    let α : Set.powersetCard (Fin 3) 1 → ℝ := fun I ↦
      if (0 : Fin 3) ∈ (I : Finset (Fin 3)) then (Real.pi / 2 + Real.pi) / e
      else (Real.pi + Real.pi) / e
    (∀ ν, ν ≠ 0 → Complex.exp (Complex.I * e * α (Set.powersetCard.ofSingleton ν)) = 1) ∧
      Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
        (N : ℕ) * (Real.pi / (2 * e * N) : ℝ))) = 1 ∧
      Complex.exp (Complex.I * e * (α (Set.powersetCard.ofSingleton 0) +
        (N : ℕ) * -(Real.pi / (2 * e * N) : ℝ))) = -1 := by
  intro α
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h0 : (0 : Fin 3) ∈ ((Set.powersetCard.ofSingleton (0 : Fin 3) :
      Set.powersetCard (Fin 3) 1) : Finset (Fin 3)) := Finset.mem_singleton_self 0
  refine ⟨fun ν hν ↦ ?_, ?_, ?_⟩
  · have hm : (0 : Fin 3) ∉ ((Set.powersetCard.ofSingleton ν :
        Set.powersetCard (Fin 3) 1) : Finset (Fin 3)) := Finset.notMem_singleton.2 (Ne.symm hν)
    simp only [α, ite_eq_right hm]
    rw [show Complex.I * e * (((Real.pi + Real.pi) / e : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
      push_cast; field_simp; ring]
    exact Complex.exp_two_pi_mul_I
  · simp only [α, ite_eq_left h0]
    rw [show Complex.I * e * ((((Real.pi / 2 + Real.pi) / e : ℝ) : ℂ) +
        (N : ℂ) * ((Real.pi / (2 * e * N) : ℝ) : ℂ)) = 2 * Real.pi * Complex.I by
      push_cast; field_simp; ring]
    exact Complex.exp_two_pi_mul_I
  · simp only [α, ite_eq_left h0]
    rw [show Complex.I * e * ((((Real.pi / 2 + Real.pi) / e : ℝ) : ℂ) +
        (N : ℂ) * -((Real.pi / (2 * e * N) : ℝ) : ℂ)) = Real.pi * Complex.I by
      push_cast; field_simp; ring]
    exact Complex.exp_pi_mul_I

/-- **A constant real field along `0` satisfies the closed cornered predicate
`IsLocallyGaugeBounded`** at QED3's torus size (`ℓ / (L M) ≥ 13`, `M ≥ 2`, QED3.tex 31a47c5
l.7206–7214) for every bound `t ≥ 0`. This is the carrier's CLOSED cornered predicate, not the
source's STRICT centred domain `G̃₀` (l.7215–7219); in particular its `t = 0` case is not the
source domain, whose bound `e^{-1+ε}` is positive. It is the real
gradient `d λ`, `λ(x) = a₀ x₀`, plus the seam connection of `α {0} = N a₀`
(`IsLocallyGaugeBounded.add_seam_of_thirteen_le`); `-A` follows by
`IsLocallyGaugeBounded.neg`. -/
theorem isLocallyGaugeBounded_const {L N' sc : ℕ} [NeZero L] [NeZero N'] {t : ℝ} (ht : 0 ≤ t)
    (hsc : 2 ≤ sc) (hdvd : L * sc ∣ L * N') (h13 : 13 ≤ L * N' / (L * sc)) (a₀ : ℝ) :
    IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) t
      (fun l ↦ (fun b : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 ↦
        if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0) (LatticeLink.equivCubicalCell l)) := by
  set lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ := fun x ↦ a₀ * ((x 0).val : ℝ) with hlam
  set β₀ : Set.powersetCard (Fin 3) 1 → ℝ := fun I ↦
    if (0 : Fin 3) ∈ (I : Finset (Fin 3)) then ((L ^ 0 * (L * N') : ℕ) : ℝ) * a₀ else 0 with hβ₀
  have hg : IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) t
      (fun l ↦ ((gradient (Pi.single · 1) lam l : ℝ) : ℂ)) :=
    ⟨_, 0, (add_zero _).symm, fun l ↦ Complex.ofReal_im _, fun l ↦ by simp [ht],
      fun z₀ ↦ ⟨lam, fun y _ μ _ ↦ by simp [ht]⟩⟩
  have h := hg.add_seam_of_thirteen_le hsc hdvd h13 β₀
  convert h using 1
  funext l
  obtain ⟨y, μ⟩ := l
  simp only [Pi.add_apply, LatticeLink.equivCubicalCell_apply, Equiv.symm_apply_apply,
    seam_linkEquiv, gradient_apply, LatticeLink.target]
  by_cases hμ : μ = 0
  · subst hμ
    have h0 : (0 : Fin 3) ∈ ((Set.powersetCard.ofSingleton (0 : Fin 3) :
        Set.powersetCard (Fin 3) 1) : Finset (Fin 3)) := Finset.mem_singleton_self 0
    have hv := congrArg (fun z : ℤ ↦ (z : ℂ)) (ZMod.val_add_one_add_ite (y 0))
    simp only [hlam, hβ₀, ite_eq_left h0, Pi.add_apply, Pi.single_eq_same, ite_true]
    by_cases hy : y 0 = -1
    · simp only [ite_eq_left hy] at hv ⊢
      push_cast at hv ⊢
      linear_combination (-(a₀ : ℂ)) * hv
    · simp only [ite_eq_right hy, add_zero] at hv ⊢
      push_cast at hv ⊢
      linear_combination (-(a₀ : ℂ)) * hv
  · have hm : (0 : Fin 3) ∉ ((Set.powersetCard.ofSingleton μ :
        Set.powersetCard (Fin 3) 1) : Finset (Fin 3)) := Finset.notMem_singleton.2 (Ne.symm hμ)
    simp only [hlam, hβ₀, ite_eq_right hm, ite_eq_right hμ, Pi.add_apply,
      Pi.single_eq_of_ne (Ne.symm hμ), add_zero, sub_self, ite_self]
    simp

end Assembly

end AffineSignedPerm
