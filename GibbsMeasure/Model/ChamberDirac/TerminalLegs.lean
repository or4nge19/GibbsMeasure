/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalMixed
public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderQuotient

/-!
# The Hölder legs of the terminal field

[TP1] Proposition 7.1 (`prop:interacting-local-insertions`), the legs (interacting-leg-first) on
short pairs. The fine spinors are `V × s` (sites and spin components) with unit blocks
`πV : V → Y`; a short pair `q` has its leg at the block of its first point. The Hölder leg of the
blocked field `H` is the row of `δ_U H`, `δ_U` the Hölder quotient with scales `D` and phases `U`
(`Matrix.holderQuotient`).

* `hasDerivAt_holderQuotient`: along a curve of phases, `∂ δ_U = δ_{∂U} - δ_0`, the evaluation at
  the second point weighted by `∂U/D`.
* `blockMajorant_holderQuotient_terminalFieldDeriv_le` ([TP1] (interacting-leg-first), short
  pairs): the derivative `(δ_{∂U} - δ_0) H + δ_U ∂_B H` of a Hölder leg, with
  `∂_B H = -S F_B H + b S ∂_B Q'`, has block majorant at most
  `C_H ε ∑_{z ∈ P_B⁺} E(y, z) E(z, y')`, `C_H = 203 M C²`, when `|δ_U S|, |H| ≤ C E`, the
  insertions are as in `ChamberDirac.blockMajorant_terminalFieldDeriv_le`, the second point of a
  pair is in the block of the first or a neighbouring one, and `|∂U| ≤ 4 ε D` on the pairs whose
  first block is in `P_B⁺ ⊇ P_B` (zero elsewhere): `149 C² + 4 e C ≤ 203 M C²`
  (`ChamberDirac.terminalLegDerivativeShortConstant_le`).

A Hölder row is at most the rows at its two points, and the phase derivative only sees the second
(`sum_norm_holderQuotient_mul_apply_le`, `sum_norm_holderQuotient_sub_mul_apply_le`). On a **long
pair** (`D ≥ 1`, `‖U‖ ≤ 4/3`) the positions of a leg are the blocks of both points:

* `sum_norm_holderQuotient_mul_apply_le_of_long` ([TP1] (interacting-leg-first), first line):
  `∑_{e ∈ y'} |δ_U H|(r, e) ≤ 3 C (E(fst, y') + E(snd, y'))`;
* `sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_long` ([TP1] (interacting-leg-first),
  long pairs): the derivative of the leg is at most `C_H ε ∑_{w ∈ pos} ∑_{z ∈ P⁺} E(w, z) E(z, y')`
  when `|∂U| ≤ 4 M ε D` vanishes unless the second block lies in `P⁺`
  (`ChamberDirac.terminalLegDerivativeLongConstant_le`).

The **mixed legs** ([TP1] (interacting-leg-mixed)), for separated directions (vanishing second
phase derivative), through the mixed field derivative with an arbitrary first factor
(`ChamberDirac.blockMajorant_terminalFieldMixedDeriv_le`):

* `blockMajorant_holderQuotient_terminalFieldMixedDeriv_le` (short pairs): at most
  `C_H² ε ε' ∑_{z ∈ P_B⁺, z' ∈ P_{B'}⁺} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`
  (`ChamberDirac.terminalLegMixedShortConstant_le`);
* `sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_long` (long pairs): the same chains
  from both points (`ChamberDirac.terminalLegMixedLongConstant_le`).

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §7.1, Proposition 7.1 and its proof.

## Old forms

Statements whose premises are jointly unsatisfiable at the stop (FINDING 1, ruling 446; FINDING 2,
ruling 451; final twins named after ruling 472), each with the twin to use:

* `blockMajorant_holderQuotient_terminalFieldDeriv_le`:
  `blockMajorant_holderQuotient_terminalFieldDeriv_le_nearSnd`.
* `blockMajorant_holderQuotient_terminalFieldMixedDeriv_le`:
  `blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_nearSnd`.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace ChamberDirac

variable {Y V s κ Q : Type*} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype s]
  [DecidableEq s] [Fintype κ] [Fintype Q]

omit [Fintype Y] [DecidableEq Y] [Fintype V] [Fintype s] [Fintype κ] [Fintype Q] in
/-- **The derivative of the Hölder quotient along a curve of phases**: `∂ δ_U = δ_{∂U} - δ_0`. -/
theorem hasDerivAt_holderQuotient [Finite V] [Finite s] (fst snd : Q → V) (D : Q → ℝ)
    {U : ℂ → Q → ℂ} {U₁ : Q → ℂ}
    {t : ℂ} (hU : ∀ q, HasDerivAt (fun t ↦ U t q) (U₁ q) t) :
    HasDerivAt (fun t ↦ holderQuotient (s := s) fst snd D (U t))
      (holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) t := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite s
  refine hasDerivAt_pi.2 fun r ↦ hasDerivAt_pi.2 fun b ↦ ?_
  by_cases h1 : b = (snd r.1, r.2)
  · have hd := ((hU r.1).sub_const (if b = (fst r.1, r.2) then (1 : ℂ) else 0)).div_const
      (RCLike.ofReal (D r.1) : ℂ)
    convert hd using 1
    · funext t
      simp only [holderQuotient_apply_of_scalar, h1, ite_true]
    · simp only [holderQuotient_apply_of_scalar, Matrix.sub_apply, h1, ite_true, Pi.zero_apply,
        sub_div]
      ring
  · convert hasDerivAt_const t
      (-(if b = (fst r.1, r.2) then (1 : ℂ) else 0) / (RCLike.ofReal (D r.1) : ℂ)) using 1
    · funext t
      simp only [holderQuotient_apply_of_scalar, h1, ite_false, zero_sub]
    · simp only [holderQuotient_apply_of_scalar, Matrix.sub_apply, h1, ite_false, zero_sub,
        sub_self]

/-- **[TP1] (interacting-leg-first), short pairs, the second point of a short pair through its block
distance**: for the derivative of a Hölder leg, `(δ_{∂U} - δ_0) H + δ_U (-S F_B H + b S ∂_B Q')`,
with `|δ_U S|, |H| ≤ C E`, the insertion `F_B` on `P ⊆ P⁺` (at most six neighbours,
`E(z', y') ≤ e E(z, y')` across one), `|∂_B Q'| ≤ (9/4) ε` on the diagonal of `P`, the decay from
the block of a second point at most `e` times that from the block of the first, and `|∂U| ≤ 4 ε D`
on the pairs whose first block lies in `P⁺` (zero elsewhere), the block majorant from the first
points is at most `203 M C² ε ∑_{z ∈ P⁺} E(y, z) E(z, y')`. The second point of a pair is read
through the decay only: `E(w', y') ≤ e E(w, y')` for the blocks `w`, `w'` of its first and second
points (as for a pair across diagonally adjacent blocks at the sup distance, which is not a
neighbour of the six-neighbour relation of the insertion);
`blockMajorant_holderQuotient_terminalFieldDeriv_le` takes the second block equal to the first or a
neighbour and is its corollary. -/
theorem blockMajorant_holderQuotient_terminalFieldDeriv_le_nearSnd (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) {D : Q → ℝ} (hD : ∀ q, 0 < D q) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) y y' ≤ C * E y y')
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hsnd : ∀ q y', E (πV (snd q)) y' ≤ Real.exp 1 * E (πV (fst q)) y')
    (hU₁ : ∀ q, ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0)) (y y' : Y) :
    blockMajorant (fun r : Q × s ↦ πV (fst r.1)) π'
      ((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) * H +
        holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) y y' ≤
      203 * M * C ^ 2 * ε * ∑ z ∈ P', E y z * E z y' := by
  set SP := ∑ z ∈ P', E y z * E z y' with hSP
  have hSP0 : 0 ≤ SP := sum_nonneg fun z _ ↦ mul_nonneg (hE0 _ _) (hE0 _ _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  -- the quotient of the field derivative: the field lemma with the first factor `δ_U S`
  have e2 : holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B)) =
      -((holderQuotient (s := s) fst snd D U * S) * FB * H) +
        (b : ℂ) • ((holderQuotient (s := s) fst snd D U * S) * Q'B) := by
    simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc]
  have h2 := blockMajorant_terminalFieldDeriv_le (fun a : V × s ↦ πV a.1) π'
    (fun r : Q × s ↦ πV (fst r.1)) hE0 hEd hnbr hEn hε hC hb0 hb1 hS hH hFB hQ'B y y'
  rw [← e2] at h2
  have hPsum : ∑ z ∈ P, E y z * E z y' ≤ SP :=
    sum_le_sum_of_subset_of_nonneg hPP fun z _ _ ↦ mul_nonneg (hE0 _ _) (hE0 _ _)
  -- the derivative of the phases
  have h1 : blockMajorant (fun r : Q × s ↦ πV (fst r.1)) π'
      ((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H) y y' ≤
        4 * Real.exp 1 * C * ε * SP := by
    refine blockMajorant_le (by positivity) fun r hr ↦ ?_
    have hrow : ∀ b, ‖((holderQuotient (s := s) fst snd D U₁ -
        holderQuotient (s := s) fst snd D (0 : Q → ℂ)) * H) r b‖ ≤
          4 * ε * (if πV (fst r.1) ∈ P' then 1 else 0) * ‖H (snd r.1, r.2) b‖ := fun b ↦ by
      rw [holderQuotient_sub_holderQuotient_mul_apply, Pi.zero_apply, sub_zero, norm_div,
        norm_mul, RCLike.norm_ofReal, abs_of_pos (hD r.1), div_le_iff₀ (hD r.1)]
      calc ‖U₁ r.1‖ * ‖H (snd r.1, r.2) b‖
          ≤ 4 * ε * D r.1 * (if πV (fst r.1) ∈ P' then 1 else 0) * ‖H (snd r.1, r.2) b‖ :=
            mul_le_mul_of_nonneg_right (hU₁ r.1) (norm_nonneg _)
        _ = _ := by ring
    calc ∑ b ∈ univ.filter (fun b ↦ π' b = y'), ‖((holderQuotient (s := s) fst snd D U₁ -
          holderQuotient (s := s) fst snd D (0 : Q → ℂ)) * H) r b‖
        ≤ ∑ b ∈ univ.filter (fun b ↦ π' b = y'),
            4 * ε * (if πV (fst r.1) ∈ P' then 1 else 0) * ‖H (snd r.1, r.2) b‖ :=
          sum_le_sum fun b _ ↦ hrow b
      _ = 4 * ε * (if πV (fst r.1) ∈ P' then 1 else 0) *
            ∑ b ∈ univ.filter (fun b ↦ π' b = y'), ‖H (snd r.1, r.2) b‖ := by rw [mul_sum]
      _ ≤ 4 * ε * (if πV (fst r.1) ∈ P' then 1 else 0) * (C * E (πV (snd r.1)) y') := by
          refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> positivity)
          exact (sum_norm_le_blockMajorant (fun a : V × s ↦ πV a.1) π' H rfl y').trans (hH _ _)
      _ ≤ 4 * ε * (if πV (fst r.1) ∈ P' then 1 else 0) * (C * (Real.exp 1 * E y y')) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC0)
            (by split_ifs <;> positivity)
          rw [← hr]
          exact hsnd r.1 y'
      _ ≤ 4 * Real.exp 1 * C * ε * SP := by
          rw [← hr]
          by_cases hy : πV (fst r.1) ∈ P'
          · rw [ite_eq_left hy, mul_one]
            have h := single_le_sum (f := fun z ↦ E (πV (fst r.1)) z * E z y')
              (fun z _ ↦ mul_nonneg (hE0 _ _) (hE0 _ _)) hy
            rw [hEd, one_mul] at h
            rw [hr] at h ⊢
            calc 4 * ε * (C * (Real.exp 1 * E y y')) = 4 * Real.exp 1 * C * ε * E y y' := by
                  ring
              _ ≤ 4 * Real.exp 1 * C * ε * SP := by
                  gcongr
          · rw [ite_eq_right hy, mul_zero, zero_mul]
            positivity
  calc blockMajorant (fun r : Q × s ↦ πV (fst r.1)) π'
        ((holderQuotient (s := s) fst snd D U₁ -
          holderQuotient (s := s) fst snd D (0 : Q → ℂ)) * H +
          holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) y y'
      ≤ 4 * Real.exp 1 * C * ε * SP + 149 * C ^ 2 * ε * SP :=
        (blockMajorant_add_le _ _ _ _ _ _).trans (add_le_add h1 (h2.trans (by gcongr)))
    _ = (149 * C ^ 2 + 4 * Real.exp 1 * C) * ε * SP := by ring
    _ ≤ (149 * C ^ 2 + 11 * C) * ε * SP := by
        gcongr
        nlinarith [Real.exp_one_lt_d9]
    _ ≤ 203 * M * C ^ 2 * ε * SP := by
        gcongr
        exact terminalLegDerivativeShortConstant_le hM hC

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`blockMajorant_holderQuotient_terminalFieldDeriv_le_nearSnd`.
**[TP1] (interacting-leg-first), short pairs**: for the derivative of a Hölder leg,
`(δ_{∂U} - δ_0) H + δ_U (-S F_B H + b S ∂_B Q')`, with `|δ_U S|, |H| ≤ C E`, the insertion `F_B`
on `P ⊆ P⁺` (at most six neighbours, `E(z', y') ≤ e E(z, y')` across one), `|∂_B Q'| ≤ (9/4) ε`
on the diagonal of `P`, second points in the block of the first or a neighbouring one, and
`|∂U| ≤ 4 ε D` on the pairs whose first block lies in `P⁺` (zero elsewhere), the block majorant
from the first points is at most `203 M C² ε ∑_{z ∈ P⁺} E(y, z) E(z, y')`. A corollary of
`blockMajorant_holderQuotient_terminalFieldDeriv_le_nearSnd`, which reads the second point of a
short pair through its block only. -/
theorem blockMajorant_holderQuotient_terminalFieldDeriv_le (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) {D : Q → ℝ} (hD : ∀ q, 0 < D q) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) y y' ≤ C * E y y')
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hsnd : ∀ q, πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hU₁ : ∀ q, ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0)) (y y' : Y) :
    blockMajorant (fun r : Q × s ↦ πV (fst r.1)) π'
      ((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) * H +
        holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) y y' ≤
      203 * M * C ^ 2 * ε * ∑ z ∈ P', E y z * E z y' := by
  have hsnd' : ∀ q y', E (πV (snd q)) y' ≤ Real.exp 1 * E (πV (fst q)) y' := fun q y' ↦ by
    rcases hsnd q with h | h
    · rw [h]
      exact le_mul_of_one_le_left (hE0 _ _) (Real.one_le_exp zero_le_one)
    · exact hEn _ _ _ h
  exact blockMajorant_holderQuotient_terminalFieldDeriv_le_nearSnd πV π' fst snd hD hE0 hEd hnbr hEn
    hPP hε hC hM hb0 hb1 hS hH hFB hQ'B hsnd' hU₁ y y'

/-! ### The rows of a Hölder quotient -/

omit [Fintype Y] [Fintype Q] in
/-- **A Hölder row** is at most the rows at its two points:
`∑_{e ∈ y'} ‖(δ_U A)(r, e)‖ ≤ (‖U‖ |A|(snd, y') + |A|(fst, y')) / D`. -/
theorem sum_norm_holderQuotient_mul_apply_le (πV : V → Y) (π' : κ → Y) (fst snd : Q → V)
    {D : Q → ℝ} (U : Q → ℂ) (A : Matrix (V × s) κ ℂ) (r : Q × s) (hD : 0 < D r.1) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'), ‖(holderQuotient (s := s) fst snd D U * A) r e‖ ≤
      (‖U r.1‖ * blockMajorant (fun a : V × s ↦ πV a.1) π' A (πV (snd r.1)) y' +
        blockMajorant (fun a : V × s ↦ πV a.1) π' A (πV (fst r.1)) y') / D r.1 := by
  rw [le_div_iff₀ hD, sum_mul]
  calc ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
        ‖(holderQuotient (s := s) fst snd D U * A) r e‖ * D r.1
      = ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
          ‖U r.1 * A (snd r.1, r.2) e - A (fst r.1, r.2) e‖ := sum_congr rfl fun e _ ↦ by
        rw [holderQuotient_mul_apply, norm_div, RCLike.norm_ofReal, abs_of_pos hD,
          div_mul_cancel₀ _ hD.ne']
    _ ≤ ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
          (‖U r.1‖ * ‖A (snd r.1, r.2) e‖ + ‖A (fst r.1, r.2) e‖) :=
        sum_le_sum fun e _ ↦ (norm_sub_le _ _).trans (by rw [norm_mul])
    _ = ‖U r.1‖ * ∑ e ∈ univ.filter (fun e ↦ π' e = y'), ‖A (snd r.1, r.2) e‖ +
          ∑ e ∈ univ.filter (fun e ↦ π' e = y'), ‖A (fst r.1, r.2) e‖ := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
        (sum_norm_le_blockMajorant (fun a : V × s ↦ πV a.1) π' A rfl y') (norm_nonneg _))
        (sum_norm_le_blockMajorant (fun a : V × s ↦ πV a.1) π' A rfl y')

omit [Fintype Y] [Fintype Q] in
/-- **The phase derivative of a Hölder row** only sees the second point:
`∑_{e ∈ y'} ‖((δ_{U₁} - δ_0) A)(r, e)‖ ≤ ‖U₁‖ / D |A|(snd, y')`. -/
theorem sum_norm_holderQuotient_sub_mul_apply_le (πV : V → Y) (π' : κ → Y) (fst snd : Q → V)
    {D : Q → ℝ} (U₁ : Q → ℂ) (A : Matrix (V × s) κ ℂ) (r : Q × s) (hD : 0 < D r.1) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'), ‖((holderQuotient (s := s) fst snd D U₁ -
        holderQuotient (s := s) fst snd D (0 : Q → ℂ)) * A) r e‖ ≤
      ‖U₁ r.1‖ / D r.1 * blockMajorant (fun a : V × s ↦ πV a.1) π' A (πV (snd r.1)) y' := by
  calc ∑ e ∈ univ.filter (fun e ↦ π' e = y'), ‖((holderQuotient (s := s) fst snd D U₁ -
        holderQuotient (s := s) fst snd D (0 : Q → ℂ)) * A) r e‖
      = ‖U₁ r.1‖ / D r.1 * ∑ e ∈ univ.filter (fun e ↦ π' e = y'), ‖A (snd r.1, r.2) e‖ := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ ↦ ?_
        rw [holderQuotient_sub_holderQuotient_mul_apply, Pi.zero_apply, sub_zero, norm_div,
          norm_mul, RCLike.norm_ofReal, abs_of_pos hD]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_norm_le_blockMajorant (fun a : V × s ↦ πV a.1) π' A rfl y')
        (div_nonneg (norm_nonneg _) hD.le)

/-! ### Long pairs -/

omit [Fintype Y] [Fintype Q] in
/-- **[TP1] (interacting-leg-first), the leg on a long pair**: for a pair with `D ≥ 1` and
`‖U‖ ≤ 4/3`, and `|H| ≤ C E`, the leg row `δ_U H` has
`∑_{e ∈ y'} ‖(δ_U H)(r, e)‖ ≤ 3 C (E(fst, y') + E(snd, y'))`, its positions being the blocks of
both points. -/
theorem sum_norm_holderQuotient_mul_apply_le_of_long (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) {D : Q → ℝ} {U : Q → ℂ} {E : Y → Y → ℝ} {C : ℝ} {H : Matrix (V × s) κ ℂ}
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤ C * E y y')
    (r : Q × s) (hD : 1 ≤ D r.1) (hU : ‖U r.1‖ ≤ 4 / 3) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'), ‖(holderQuotient (s := s) fst snd D U * H) r e‖ ≤
      3 * C * (E (πV (fst r.1)) y' + E (πV (snd r.1)) y') := by
  have hD0 : 0 < D r.1 := zero_lt_one.trans_le hD
  have h1 := hH (πV (snd r.1)) y'
  have h2 := hH (πV (fst r.1)) y'
  have h10 := (blockMajorant_nonneg _ _ H (πV (snd r.1)) y').trans h1
  have h20 := (blockMajorant_nonneg _ _ H (πV (fst r.1)) y').trans h2
  refine (sum_norm_holderQuotient_mul_apply_le πV π' fst snd U H r hD0 y').trans ?_
  rw [div_le_iff₀ hD0]
  calc ‖U r.1‖ * blockMajorant (fun a : V × s ↦ πV a.1) π' H (πV (snd r.1)) y' +
        blockMajorant (fun a : V × s ↦ πV a.1) π' H (πV (fst r.1)) y'
      ≤ 4 / 3 * (C * E (πV (snd r.1)) y') + C * E (πV (fst r.1)) y' :=
        add_le_add (mul_le_mul hU h1 (blockMajorant_nonneg _ _ _ _ _) (by norm_num)) h2
    _ ≤ 3 * C * (E (πV (fst r.1)) y' + E (πV (snd r.1)) y') * 1 := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by nlinarith)

omit [Fintype Q] in
/-- **[TP1] (interacting-leg-first), long pairs**: for the derivative of a Hölder leg,
`(δ_{∂U} - δ_0) H + δ_U (-S F_B H + b S ∂_B Q')`, on a pair with `D ≥ 1` and `‖U‖ ≤ 4/3`, with
`|S|, |H| ≤ C E`, the insertion `F_B` on `P ⊆ P⁺`, `|∂_B Q'| ≤ (9/4) ε` on the diagonal of `P`,
and `|∂U| ≤ 4 M ε D` when the block of the second point lies in `P⁺` (zero otherwise), the leg
row is at most `203 M C² ε (∑_{z ∈ P⁺} E(fst, z) E(z, y') + ∑_{z ∈ P⁺} E(snd, z) E(z, y'))`:
`4/3 · 149 C² + 4 M C ≤ C_H` (`ChamberDirac.terminalLegDerivativeLongConstant_le`). -/
theorem sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_long (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) {D : Q → ℝ} {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * E y y')
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (r : Q × s) (hD : 1 ≤ D r.1) (hU : ‖U r.1‖ ≤ 4 / 3)
    (hU₁ : ‖U₁ r.1‖ ≤ 4 * M * ε * D r.1 * (if πV (snd r.1) ∈ P' then 1 else 0)) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ ≤
      203 * M * C ^ 2 * ε * (∑ z ∈ P', E (πV (fst r.1)) z * E z y' +
        ∑ z ∈ P', E (πV (snd r.1)) z * E z y') := by
  have hD0 : 0 < D r.1 := zero_lt_one.trans_le hD
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set w₁ := πV (fst r.1) with hw₁
  set w₂ := πV (snd r.1) with hw₂
  set S₁ := ∑ z ∈ P', E w₁ z * E z y' with hS₁
  set S₂ := ∑ z ∈ P', E w₂ z * E z y' with hS₂
  have hS₁0 : 0 ≤ S₁ := sum_nonneg fun z _ ↦ mul_nonneg (hE0 _ _) (hE0 _ _)
  have hS₂0 : 0 ≤ S₂ := sum_nonneg fun z _ ↦ mul_nonneg (hE0 _ _) (hE0 _ _)
  -- the field derivative at the two points
  have hHB : ∀ w, blockMajorant (fun a : V × s ↦ πV a.1) π'
      (-(S * FB * H) + (b : ℂ) • (S * Q'B)) w y' ≤ 149 * C ^ 2 * ε *
        ∑ z ∈ P', E w z * E z y' := fun w ↦
    (blockMajorant_terminalFieldDeriv_le (fun a : V × s ↦ πV a.1) π' (fun a : V × s ↦ πV a.1)
      hE0 hEd hnbr hEn hε hC hb0 hb1 hS hH hFB hQ'B w y').trans (by
        gcongr
        exact fun z _ _ ↦ mul_nonneg (hE0 _ _) (hE0 _ _))
  -- the phase derivative
  have h1 := sum_norm_holderQuotient_sub_mul_apply_le πV π' fst snd U₁ H r hD0 y'
  have h1' : ‖U₁ r.1‖ / D r.1 * blockMajorant (fun a : V × s ↦ πV a.1) π' H w₂ y' ≤
      4 * M * C * ε * S₂ := by
    have hq : ‖U₁ r.1‖ / D r.1 ≤ 4 * M * ε * (if w₂ ∈ P' then 1 else 0) := by
      rw [div_le_iff₀ hD0]
      linarith [hU₁]
    by_cases hw : w₂ ∈ P'
    · rw [ite_eq_left hw, mul_one] at hq
      calc ‖U₁ r.1‖ / D r.1 * blockMajorant (fun a : V × s ↦ πV a.1) π' H w₂ y'
          ≤ 4 * M * ε * (C * E w₂ y') :=
            mul_le_mul hq (hH _ _) (blockMajorant_nonneg _ _ _ _ _) (by positivity)
        _ ≤ 4 * M * ε * (C * S₂) := by
            gcongr
            exact le_sum_mul_of_mem_left hE0 hEd hw
        _ = 4 * M * C * ε * S₂ := by ring
    · rw [ite_eq_right hw, mul_zero] at hq
      have : ‖U₁ r.1‖ / D r.1 = 0 :=
        le_antisymm hq (div_nonneg (norm_nonneg _) hD0.le)
      rw [this, zero_mul]
      positivity
  have h2 := sum_norm_holderQuotient_mul_apply_le πV π' fst snd U
    (-(S * FB * H) + (b : ℂ) • (S * Q'B)) r hD0 y'
  have h2' : (‖U r.1‖ * blockMajorant (fun a : V × s ↦ πV a.1) π'
        (-(S * FB * H) + (b : ℂ) • (S * Q'B)) w₂ y' +
      blockMajorant (fun a : V × s ↦ πV a.1) π' (-(S * FB * H) + (b : ℂ) • (S * Q'B)) w₁ y') /
        D r.1 ≤ 4 / 3 * (149 * C ^ 2 * ε * S₂) + 149 * C ^ 2 * ε * S₁ := by
    rw [div_le_iff₀ hD0]
    have hA := hHB w₂
    have hB := hHB w₁
    calc ‖U r.1‖ * blockMajorant (fun a : V × s ↦ πV a.1) π'
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) w₂ y' +
        blockMajorant (fun a : V × s ↦ πV a.1) π' (-(S * FB * H) + (b : ℂ) • (S * Q'B)) w₁ y'
        ≤ 4 / 3 * (149 * C ^ 2 * ε * S₂) + 149 * C ^ 2 * ε * S₁ :=
          add_le_add (mul_le_mul hU hA (blockMajorant_nonneg _ _ _ _ _) (by norm_num)) hB
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hD
  calc ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
        ‖((holderQuotient (s := s) fst snd D U₁ -
          holderQuotient (s := s) fst snd D (0 : Q → ℂ)) * H +
          holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖
      ≤ ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
          (‖((holderQuotient (s := s) fst snd D U₁ -
            holderQuotient (s := s) fst snd D (0 : Q → ℂ)) * H) r e‖ +
          ‖(holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖) :=
        sum_le_sum fun e _ ↦ by rw [Matrix.add_apply]; exact norm_add_le _ _
    _ ≤ 4 * M * C * ε * S₂ + (4 / 3 * (149 * C ^ 2 * ε * S₂) + 149 * C ^ 2 * ε * S₁) := by
        rw [sum_add_distrib]
        exact add_le_add (h1.trans h1') (h2.trans h2')
    _ = (4 / 3 * (149 * C ^ 2) + 4 * M * C) * ε * S₂ + 149 * C ^ 2 * ε * S₁ := by ring
    _ ≤ 203 * M * C ^ 2 * ε * S₂ + 203 * M * C ^ 2 * ε * S₁ := by
        gcongr
        · exact terminalLegDerivativeLongConstant_le hM hC
        · nlinarith [mul_nonneg (sub_nonneg.2 hM) (sq_nonneg C)]
    _ = 203 * M * C ^ 2 * ε * (S₁ + S₂) := by ring

/-! ### Mixed legs -/

omit [Fintype Y] [DecidableEq Y] in
/-- Enlarging the sites of a two-link chain. -/
theorem sum_sum_chain_le_of_subset {P P' Pb Pb' : Finset Y} (hP : P ⊆ Pb) (hP' : P' ⊆ Pb')
    (f : Y → Y → ℝ) (hf : ∀ z z', 0 ≤ f z z') :
    ∑ z ∈ P, ∑ z' ∈ P', f z z' ≤ ∑ z ∈ Pb, ∑ z' ∈ Pb', f z z' :=
  (sum_le_sum fun z _ ↦ sum_le_sum_of_subset_of_nonneg hP' fun z' _ _ ↦ hf z z').trans
    (sum_le_sum_of_subset_of_nonneg hP fun z _ _ ↦ sum_nonneg fun z' _ ↦ hf z z')

/-- **[TP1] (interacting-leg-mixed), short pairs, the second point of a pair through the decay from
its block**: for the mixed derivative of a Hölder leg, `(δ_{∂_B U} - δ_0) ∂_{B'} H + (δ_{∂_{B'} U} -
δ_0) ∂_B H + δ_U ∂_B ∂_{B'} H` (the second phase derivative vanishes for separated directions), with
`|δ_U S|, |S|, |H| ≤ C E`, the insertions on `P ⊆ Pb`, `P' ⊆ Pb'` as in
`blockMajorant_terminalFieldMixedDeriv_le`, the decay from the block of a second point at most `e`
times that from the block of the first, and `|∂_B U| ≤ 4 ε D`, `|∂_{B'} U| ≤ 4 ε' D` on the pairs
whose first block lies in `Pb`, `Pb'` (zero elsewhere), the block majorant from the first points is
at most `C_H² ε ε' ∑_{z ∈ Pb, z' ∈ Pb'} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`:
each ordered chain has coefficient `4 e 149 C² + 21645 C³ ≤ C_H²`
(`ChamberDirac.terminalLegMixedShortConstant_le`). The second point of a pair is read through the
decay only: `E(w', y') ≤ e E(w, y')` for the blocks `w`, `w'` of its first and second points (as for
a pair across diagonally adjacent blocks at the sup distance, which is not a neighbour of the
six-neighbour relation of the insertion); `blockMajorant_holderQuotient_terminalFieldMixedDeriv_le`
takes the second block equal to the first or a neighbour and is its corollary. -/
theorem blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_nearSnd (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) {D : Q → ℝ} (hD : ∀ q, 0 < D q) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' Pb Pb' : Finset Y}
    (hP : P ⊆ Pb) (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b M : ℝ}
    (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
    {S FB FB' : Matrix (V × s) (V × s) ℂ} {H Q'B Q'B' : Matrix (V × s) κ ℂ}
    (hS₀ : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) y y' ≤ C * E y y')
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * E y y')
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B' z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (hsnd : ∀ q y', E (πV (snd q)) y' ≤ Real.exp 1 * E (πV (fst q)) y')
    (hUB : ∀ q, ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pb then 1 else 0))
    (hUB' : ∀ q, ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pb' then 1 else 0)) (y y' : Y) :
    blockMajorant (fun r : Q × s ↦ πV (fst r.1)) π'
      ((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) y y' ≤
      (203 * M * C ^ 2) ^ 2 * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb',
        (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set c₁ := ∑ z ∈ Pb, ∑ z' ∈ Pb', E y z * E z z' * E z' y' with hc₁
  set c₂ := ∑ z ∈ Pb, ∑ z' ∈ Pb', E y z' * E z' z * E z y' with hc₂
  have hf₁ : ∀ z z', 0 ≤ E y z * E z z' * E z' y' := fun z z' ↦
    mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _)
  have hf₂ : ∀ z z', 0 ≤ E y z' * E z' z * E z y' := fun z z' ↦
    mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _)
  have hc₁0 : 0 ≤ c₁ := sum_nonneg fun z _ ↦ sum_nonneg fun z' _ ↦ hf₁ z z'
  have hc₂0 : 0 ≤ c₂ := sum_nonneg fun z _ ↦ sum_nonneg fun z' _ ↦ hf₂ z z'
  -- the second points are one neighbour away
  have hshift : ∀ (q : Q) (R : Finset Y), ∑ z ∈ R, E (πV (snd q)) z * E z y' ≤
      Real.exp 1 * ∑ z ∈ R, E (πV (fst q)) z * E z y' := fun q R ↦ by
    rw [mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    exact (mul_le_mul_of_nonneg_right (hsnd q z) (hE0 z y')).trans_eq (mul_assoc _ _ _)
  -- the phase-derivative terms
  have t1 : blockMajorant (fun r : Q × s ↦ πV (fst r.1)) π'
      ((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        (-(S * FB' * H) + (b : ℂ) • (S * Q'B'))) y y' ≤
      4 * Real.exp 1 * (149 * C ^ 2) * ε * ε' * c₁ := by
    refine blockMajorant_le (by positivity) fun r hr ↦ ?_
    refine (sum_norm_holderQuotient_sub_mul_apply_le πV π' fst snd UB _ r (hD r.1) y').trans ?_
    have hq : ‖UB r.1‖ / D r.1 ≤ 4 * ε * (if πV (fst r.1) ∈ Pb then 1 else 0) := by
      rw [div_le_iff₀ (hD r.1)]
      linarith [hUB r.1]
    by_cases hw : πV (fst r.1) ∈ Pb
    · rw [ite_eq_left hw, mul_one] at hq
      have hHB := blockMajorant_terminalFieldDeriv_le (fun a : V × s ↦ πV a.1) π'
        (fun a : V × s ↦ πV a.1) hE0 hEd hnbr hEn hε' hC hb0 hb1 hS hH hFB' hQ'B'
        (πV (snd r.1)) y'
      have hch : ∑ z' ∈ P', E (πV (fst r.1)) z' * E z' y' ≤ c₁ := by
        refine (sum_le_sum_of_subset_of_nonneg hP' fun z' _ _ ↦
          mul_nonneg (hE0 _ _) (hE0 _ _)).trans ?_
        have := sum_mul_le_sum_sum_of_mem_left hE0 hEd (P' := Pb') hw y'
        rwa [hr] at this ⊢
      calc ‖UB r.1‖ / D r.1 * blockMajorant (fun a : V × s ↦ πV a.1) π'
            (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) (πV (snd r.1)) y'
          ≤ 4 * ε * (149 * C ^ 2 * ε' * (Real.exp 1 *
              ∑ z' ∈ P', E (πV (fst r.1)) z' * E z' y')) :=
            mul_le_mul hq (hHB.trans (mul_le_mul_of_nonneg_left (hshift r.1 P')
              (by positivity))) (blockMajorant_nonneg _ _ _ _ _) (by positivity)
        _ ≤ 4 * ε * (149 * C ^ 2 * ε' * (Real.exp 1 * c₁)) := by gcongr
        _ = 4 * Real.exp 1 * (149 * C ^ 2) * ε * ε' * c₁ := by ring
    · rw [ite_eq_right hw, mul_zero] at hq
      rw [le_antisymm hq (div_nonneg (norm_nonneg _) (hD r.1).le), zero_mul]
      positivity
  have t2 : blockMajorant (fun r : Q × s ↦ πV (fst r.1)) π'
      ((holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        (-(S * FB * H) + (b : ℂ) • (S * Q'B))) y y' ≤
      4 * Real.exp 1 * (149 * C ^ 2) * ε * ε' * c₂ := by
    refine blockMajorant_le (by positivity) fun r hr ↦ ?_
    refine (sum_norm_holderQuotient_sub_mul_apply_le πV π' fst snd UB' _ r (hD r.1) y').trans ?_
    have hq : ‖UB' r.1‖ / D r.1 ≤ 4 * ε' * (if πV (fst r.1) ∈ Pb' then 1 else 0) := by
      rw [div_le_iff₀ (hD r.1)]
      linarith [hUB' r.1]
    by_cases hw : πV (fst r.1) ∈ Pb'
    · rw [ite_eq_left hw, mul_one] at hq
      have hHB := blockMajorant_terminalFieldDeriv_le (fun a : V × s ↦ πV a.1) π'
        (fun a : V × s ↦ πV a.1) hE0 hEd hnbr hEn hε hC hb0 hb1 hS hH hFB hQ'B
        (πV (snd r.1)) y'
      have hch : ∑ z ∈ P, E (πV (fst r.1)) z * E z y' ≤ c₂ := by
        refine (sum_le_sum_of_subset_of_nonneg hP fun z _ _ ↦
          mul_nonneg (hE0 _ _) (hE0 _ _)).trans ?_
        have := sum_mul_le_sum_sum_of_mem_right hE0 hEd (P := Pb) hw y'
        rwa [hr] at this ⊢
      calc ‖UB' r.1‖ / D r.1 * blockMajorant (fun a : V × s ↦ πV a.1) π'
            (-(S * FB * H) + (b : ℂ) • (S * Q'B)) (πV (snd r.1)) y'
          ≤ 4 * ε' * (149 * C ^ 2 * ε * (Real.exp 1 *
              ∑ z ∈ P, E (πV (fst r.1)) z * E z y')) :=
            mul_le_mul hq (hHB.trans (mul_le_mul_of_nonneg_left (hshift r.1 P)
              (by positivity))) (blockMajorant_nonneg _ _ _ _ _) (by positivity)
        _ ≤ 4 * ε' * (149 * C ^ 2 * ε * (Real.exp 1 * c₂)) := by gcongr
        _ = 4 * Real.exp 1 * (149 * C ^ 2) * ε * ε' * c₂ := by ring
    · rw [ite_eq_right hw, mul_zero] at hq
      rw [le_antisymm hq (div_nonneg (norm_nonneg _) (hD r.1).le), zero_mul]
      positivity
  -- the mixed field derivative, with the first factor `δ_U S`
  have e3 : holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
        (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B)) =
      (holderQuotient (s := s) fst snd D U * S) * FB * S * FB' * H +
        (holderQuotient (s := s) fst snd D U * S) * FB' * S * FB * H -
        (b : ℂ) • ((holderQuotient (s := s) fst snd D U * S) * FB * S * Q'B') -
        (b : ℂ) • ((holderQuotient (s := s) fst snd D U * S) * FB' * S * Q'B) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
  have t3 := blockMajorant_terminalFieldMixedDeriv_le (fun a : V × s ↦ πV a.1) π'
    (fun r : Q × s ↦ πV (fst r.1)) hE0 hEd hnbr hEn hε hε' hC hb0 hb1 hS₀ hS hH hFB hFB' hQ'B
    hQ'B' y y'
  rw [← e3] at t3
  have hen : ∑ z ∈ P, ∑ z' ∈ P', (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') ≤
      c₁ + c₂ := by
    have h := sum_sum_chain_le_of_subset hP hP'
      (fun z z' ↦ E y z * E z z' * E z' y' + E y z' * E z' z * E z y')
      (fun z z' ↦ add_nonneg (hf₁ z z') (hf₂ z z'))
    refine h.trans (le_of_eq ?_)
    rw [hc₁, hc₂, ← sum_add_distrib]
    exact sum_congr rfl fun z _ ↦ by rw [sum_add_distrib]
  have hsplit : ∑ z ∈ Pb, ∑ z' ∈ Pb', (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') =
      c₁ + c₂ := by
    rw [hc₁, hc₂, ← sum_add_distrib]
    exact sum_congr rfl fun z _ ↦ by rw [sum_add_distrib]
  rw [hsplit]
  have hεε : 0 ≤ ε * ε' := mul_nonneg hε hε'
  have h4e : 4 * Real.exp 1 * 149 ≤ 1639 := by nlinarith [Real.exp_one_lt_d9]
  calc blockMajorant (fun r : Q × s ↦ πV (fst r.1)) π'
          ((holderQuotient (s := s) fst snd D UB -
              holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
          (holderQuotient (s := s) fst snd D UB' -
              holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
            (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
          holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
            (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) y y'
      ≤ 4 * Real.exp 1 * (149 * C ^ 2) * ε * ε' * c₁ +
          4 * Real.exp 1 * (149 * C ^ 2) * ε * ε' * c₂ +
          21645 * C ^ 3 * ε * ε' * (c₁ + c₂) :=
        (blockMajorant_add_le _ _ _ _ _ _).trans (add_le_add
          ((blockMajorant_add_le _ _ _ _ _ _).trans (add_le_add t1 t2))
          (t3.trans (mul_le_mul_of_nonneg_left hen (by positivity))))
    _ = (4 * Real.exp 1 * 149 * C ^ 2 + 21645 * C ^ 3) * (ε * ε') * (c₁ + c₂) := by ring
    _ ≤ (1639 * C ^ 2 + 21645 * C ^ 3) * (ε * ε') * (c₁ + c₂) := by
        gcongr
    _ ≤ (203 * M * C ^ 2) ^ 2 * (ε * ε') * (c₁ + c₂) := by
        gcongr
        exact terminalLegMixedShortConstant_le hM hC
    _ = (203 * M * C ^ 2) ^ 2 * ε * ε' * (c₁ + c₂) := by ring

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_nearSnd`.
**[TP1] (interacting-leg-mixed), short pairs**: for the mixed derivative of a Hölder leg,
`(δ_{∂_B U} - δ_0) ∂_{B'} H + (δ_{∂_{B'} U} - δ_0) ∂_B H + δ_U ∂_B ∂_{B'} H` (the second phase
derivative vanishes for separated directions), with `|δ_U S|, |S|, |H| ≤ C E`, the insertions on
`P ⊆ Pb`, `P' ⊆ Pb'` as in `blockMajorant_terminalFieldMixedDeriv_le`, second points in the block
of the first or a neighbouring one, and `|∂_B U| ≤ 4 ε D`, `|∂_{B'} U| ≤ 4 ε' D` on the pairs whose
first block lies in `Pb`, `Pb'` (zero elsewhere), the block majorant from the first points is at
most `C_H² ε ε' ∑_{z ∈ Pb, z' ∈ Pb'} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`:
each ordered chain has coefficient `4 e 149 C² + 21645 C³ ≤ C_H²`
(`ChamberDirac.terminalLegMixedShortConstant_le`). A corollary of
`blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_nearSnd`, which reads the second point of a
short pair through the decay from its block only. -/
theorem blockMajorant_holderQuotient_terminalFieldMixedDeriv_le (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) {D : Q → ℝ} (hD : ∀ q, 0 < D q) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' Pb Pb' : Finset Y}
    (hP : P ⊆ Pb) (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b M : ℝ}
    (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
    {S FB FB' : Matrix (V × s) (V × s) ℂ} {H Q'B Q'B' : Matrix (V × s) κ ℂ}
    (hS₀ : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) y y' ≤ C * E y y')
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * E y y')
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B' z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (hsnd : ∀ q, πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hUB : ∀ q, ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pb then 1 else 0))
    (hUB' : ∀ q, ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pb' then 1 else 0)) (y y' : Y) :
    blockMajorant (fun r : Q × s ↦ πV (fst r.1)) π'
      ((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) y y' ≤
      (203 * M * C ^ 2) ^ 2 * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb',
        (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') := by
  have hsnd' : ∀ q y', E (πV (snd q)) y' ≤ Real.exp 1 * E (πV (fst q)) y' := fun q y' ↦ by
    rcases hsnd q with h | h
    · rw [h]
      exact le_mul_of_one_le_left (hE0 _ _) (Real.one_le_exp zero_le_one)
    · exact hEn _ _ _ h
  exact blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_nearSnd πV π' fst snd hD hE0 hEd
    hnbr hEn hP hP' hε hε' hC hM hb0 hb1 hS₀ hS hH hFB hFB' hQ'B hQ'B' hsnd' hUB hUB' y y'

omit [Fintype Q] in
/-- **[TP1] (interacting-leg-mixed), long pairs**: for the mixed derivative of a Hölder leg on a
pair with `D ≥ 1` and `‖U‖ ≤ 4/3`, with `|S|, |H| ≤ C E`, the insertions on `P ⊆ Pb`,
`P' ⊆ Pb'` as in `blockMajorant_terminalFieldMixedDeriv_le`, and `|∂_B U| ≤ 4 M ε D`,
`|∂_{B'} U| ≤ 4 M ε' D` when the block of the second point lies in `Pb`, `Pb'` (zero otherwise),
the leg row is at most `C_H² ε ε'` times the two-link chains from both points, through `Pb` and
`Pb'`: the second point has coefficient `596 M C² + 28860 C³ ≤ C_H²`
(`ChamberDirac.terminalLegMixedLongConstant_le`), the first `21645 C³`. -/
theorem sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_long (πV : V → Y)
    (π' : κ → Y) (fst snd : Q → V) {D : Q → ℝ} {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' Pb Pb' : Finset Y}
    (hP : P ⊆ Pb) (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b M : ℝ}
    (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
    {S FB FB' : Matrix (V × s) (V × s) ℂ} {H Q'B Q'B' : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * E y y')
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B' z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0))
    (r : Q × s) (hD : 1 ≤ D r.1) (hU : ‖U r.1‖ ≤ 4 / 3)
    (hUB : ‖UB r.1‖ ≤ 4 * M * ε * D r.1 * (if πV (snd r.1) ∈ Pb then 1 else 0))
    (hUB' : ‖UB' r.1‖ ≤ 4 * M * ε' * D r.1 * (if πV (snd r.1) ∈ Pb' then 1 else 0)) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖ ≤
      (203 * M * C ^ 2) ^ 2 * ε * ε' *
        (∑ z ∈ Pb, ∑ z' ∈ Pb', (E (πV (fst r.1)) z * E z z' * E z' y' +
            E (πV (fst r.1)) z' * E z' z * E z y') +
          ∑ z ∈ Pb, ∑ z' ∈ Pb', (E (πV (snd r.1)) z * E z z' * E z' y' +
            E (πV (snd r.1)) z' * E z' z * E z y')) := by
  have hD0 : 0 < D r.1 := zero_lt_one.trans_le hD
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hεε : 0 ≤ ε * ε' := mul_nonneg hε hε'
  set w₁ := πV (fst r.1) with hw₁
  set w₂ := πV (snd r.1) with hw₂
  set ch : Y → ℝ := fun w ↦ ∑ z ∈ Pb, ∑ z' ∈ Pb', (E w z * E z z' * E z' y' +
    E w z' * E z' z * E z y') with hch
  have hch0 : ∀ w, 0 ≤ ch w := fun w ↦ sum_nonneg fun z _ ↦ sum_nonneg fun z' _ ↦ add_nonneg
    (mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _))
    (mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _))
  have hsplit : ∀ w, ch w = ∑ z ∈ Pb, ∑ z' ∈ Pb', E w z * E z z' * E z' y' +
      ∑ z ∈ Pb, ∑ z' ∈ Pb', E w z' * E z' z * E z y' := fun w ↦ by
    rw [hch]
    dsimp only
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ ↦ by rw [sum_add_distrib]
  -- the mixed field derivative at the two points
  have hHBB : ∀ w, blockMajorant (fun a : V × s ↦ πV a.1) π'
      (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B)) w y' ≤
      21645 * C ^ 3 * ε * ε' * ch w := fun w ↦
    (blockMajorant_terminalFieldMixedDeriv_le (fun a : V × s ↦ πV a.1) π'
      (fun a : V × s ↦ πV a.1) hE0 hEd hnbr hEn hε hε' hC hb0 hb1 hS hS hH hFB hFB' hQ'B hQ'B'
      w y').trans (mul_le_mul_of_nonneg_left (sum_sum_chain_le_of_subset hP hP' _
        fun z z' ↦ add_nonneg (mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _))
          (mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _))) (by positivity))
  -- the phase-derivative terms at the second point
  have t1 : ‖UB r.1‖ / D r.1 * blockMajorant (fun a : V × s ↦ πV a.1) π'
      (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) w₂ y' ≤
      4 * M * (149 * C ^ 2) * ε * ε' *
        ∑ z ∈ Pb, ∑ z' ∈ Pb', E w₂ z * E z z' * E z' y' := by
    have hq : ‖UB r.1‖ / D r.1 ≤ 4 * M * ε * (if w₂ ∈ Pb then 1 else 0) := by
      rw [div_le_iff₀ hD0]
      linarith [hUB]
    by_cases hw : w₂ ∈ Pb
    · rw [ite_eq_left hw, mul_one] at hq
      have hHB := blockMajorant_terminalFieldDeriv_le (fun a : V × s ↦ πV a.1) π'
        (fun a : V × s ↦ πV a.1) hE0 hEd hnbr hEn hε' hC hb0 hb1 hS hH hFB' hQ'B' w₂ y'
      have hc : ∑ z' ∈ P', E w₂ z' * E z' y' ≤
          ∑ z ∈ Pb, ∑ z' ∈ Pb', E w₂ z * E z z' * E z' y' :=
        (sum_le_sum_of_subset_of_nonneg hP' fun z' _ _ ↦
          mul_nonneg (hE0 _ _) (hE0 _ _)).trans
            (sum_mul_le_sum_sum_of_mem_left hE0 hEd (P' := Pb') hw y')
      calc ‖UB r.1‖ / D r.1 * blockMajorant (fun a : V × s ↦ πV a.1) π'
            (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) w₂ y'
          ≤ 4 * M * ε * (149 * C ^ 2 * ε' *
              ∑ z ∈ Pb, ∑ z' ∈ Pb', E w₂ z * E z z' * E z' y') :=
            mul_le_mul hq (hHB.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
              (blockMajorant_nonneg _ _ _ _ _) (by positivity)
        _ = 4 * M * (149 * C ^ 2) * ε * ε' *
              ∑ z ∈ Pb, ∑ z' ∈ Pb', E w₂ z * E z z' * E z' y' := by ring
    · rw [ite_eq_right hw, mul_zero] at hq
      rw [le_antisymm hq (div_nonneg (norm_nonneg _) hD0.le), zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun z _ ↦ sum_nonneg fun z' _ ↦
        mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _))
  have t2 : ‖UB' r.1‖ / D r.1 * blockMajorant (fun a : V × s ↦ πV a.1) π'
      (-(S * FB * H) + (b : ℂ) • (S * Q'B)) w₂ y' ≤
      4 * M * (149 * C ^ 2) * ε * ε' *
        ∑ z ∈ Pb, ∑ z' ∈ Pb', E w₂ z' * E z' z * E z y' := by
    have hq : ‖UB' r.1‖ / D r.1 ≤ 4 * M * ε' * (if w₂ ∈ Pb' then 1 else 0) := by
      rw [div_le_iff₀ hD0]
      linarith [hUB']
    by_cases hw : w₂ ∈ Pb'
    · rw [ite_eq_left hw, mul_one] at hq
      have hHB := blockMajorant_terminalFieldDeriv_le (fun a : V × s ↦ πV a.1) π'
        (fun a : V × s ↦ πV a.1) hE0 hEd hnbr hEn hε hC hb0 hb1 hS hH hFB hQ'B w₂ y'
      have hc : ∑ z ∈ P, E w₂ z * E z y' ≤
          ∑ z ∈ Pb, ∑ z' ∈ Pb', E w₂ z' * E z' z * E z y' :=
        (sum_le_sum_of_subset_of_nonneg hP fun z _ _ ↦
          mul_nonneg (hE0 _ _) (hE0 _ _)).trans
            (sum_mul_le_sum_sum_of_mem_right hE0 hEd (P := Pb) hw y')
      calc ‖UB' r.1‖ / D r.1 * blockMajorant (fun a : V × s ↦ πV a.1) π'
            (-(S * FB * H) + (b : ℂ) • (S * Q'B)) w₂ y'
          ≤ 4 * M * ε' * (149 * C ^ 2 * ε *
              ∑ z ∈ Pb, ∑ z' ∈ Pb', E w₂ z' * E z' z * E z y') :=
            mul_le_mul hq (hHB.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
              (blockMajorant_nonneg _ _ _ _ _) (by positivity)
        _ = 4 * M * (149 * C ^ 2) * ε * ε' *
              ∑ z ∈ Pb, ∑ z' ∈ Pb', E w₂ z' * E z' z * E z y' := by ring
    · rw [ite_eq_right hw, mul_zero] at hq
      rw [le_antisymm hq (div_nonneg (norm_nonneg _) hD0.le), zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun z _ ↦ sum_nonneg fun z' _ ↦
        mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _))
  -- the quotient of the mixed field derivative
  have t3 := sum_norm_holderQuotient_mul_apply_le πV π' fst snd U
    (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B)) r hD0 y'
  have t3' : (‖U r.1‖ * blockMajorant (fun a : V × s ↦ πV a.1) π'
      (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B)) w₂ y' +
      blockMajorant (fun a : V × s ↦ πV a.1) π' (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B)) w₁ y') / D r.1 ≤
      4 / 3 * (21645 * C ^ 3 * ε * ε' * ch w₂) + 21645 * C ^ 3 * ε * ε' * ch w₁ := by
    rw [div_le_iff₀ hD0]
    refine (add_le_add (mul_le_mul hU (hHBB w₂) (blockMajorant_nonneg _ _ _ _ _) (by norm_num))
      (hHBB w₁)).trans (le_mul_of_one_le_right ?_ hD)
    have := hch0 w₁
    have := hch0 w₂
    positivity
  have hshort := terminalLegMixedShortConstant_le hM hC
  have hlong := terminalLegMixedLongConstant_le hM hC
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  calc ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
        ‖((holderQuotient (s := s) fst snd D UB -
            holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
              (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
          (holderQuotient (s := s) fst snd D UB' -
            holderQuotient (s := s) fst snd D (0 : Q → ℂ)) * (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
          holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖
      ≤ ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
          (‖((holderQuotient (s := s) fst snd D UB -
            holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
              (-(S * FB' * H) + (b : ℂ) • (S * Q'B'))) r e‖ +
          ‖((holderQuotient (s := s) fst snd D UB' -
            holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
              (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ +
          ‖(holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖) :=
        sum_le_sum fun e _ ↦ by
          rw [Matrix.add_apply, Matrix.add_apply]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 4 * M * (149 * C ^ 2) * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb', E w₂ z * E z z' * E z' y' +
          4 * M * (149 * C ^ 2) * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb', E w₂ z' * E z' z * E z y' +
          (4 / 3 * (21645 * C ^ 3 * ε * ε' * ch w₂) + 21645 * C ^ 3 * ε * ε' * ch w₁) := by
        rw [sum_add_distrib, sum_add_distrib]
        exact add_le_add (add_le_add
          ((sum_norm_holderQuotient_sub_mul_apply_le πV π' fst snd UB _ r hD0 y').trans t1)
          ((sum_norm_holderQuotient_sub_mul_apply_le πV π' fst snd UB' _ r hD0 y').trans t2))
          (t3.trans t3')
    _ = (596 * M * C ^ 2 + 28860 * C ^ 3) * (ε * ε') * ch w₂ +
          21645 * C ^ 3 * (ε * ε') * ch w₁ := by
        rw [hsplit w₂]
        ring
    _ ≤ (203 * M * C ^ 2) ^ 2 * (ε * ε') * ch w₂ + (203 * M * C ^ 2) ^ 2 * (ε * ε') * ch w₁ := by
        have h1 := hch0 w₁
        have h2 := hch0 w₂
        gcongr
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1639 by norm_num) hC2]
    _ = _ := by
        simp only [hch]
        ring

end ChamberDirac

/-- info:
'ChamberDirac.blockMajorant_holderQuotient_terminalFieldDeriv_le_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.blockMajorant_holderQuotient_terminalFieldDeriv_le_nearSnd

/-- info:
'ChamberDirac.blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_nearSnd
