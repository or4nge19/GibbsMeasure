/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalInsertion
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

The leg bounds on long pairs and the mixed leg bounds are not proved here.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §7.1, Proposition 7.1 and its proof.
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
      simp only [holderQuotient, of_apply, h1, ite_true]
    · simp only [holderQuotient, of_apply, Matrix.sub_apply, h1, ite_true, Pi.zero_apply,
        sub_div]
      ring
  · convert hasDerivAt_const t
      (-(if b = (fst r.1, r.2) then (1 : ℂ) else 0) / (RCLike.ofReal (D r.1) : ℂ)) using 1
    · funext t
      simp only [holderQuotient, of_apply, h1, ite_false, zero_sub]
    · simp only [holderQuotient, of_apply, Matrix.sub_apply, h1, ite_false, zero_sub, sub_self]

/-- **[TP1] (interacting-leg-first), short pairs**: for the derivative of a Hölder leg,
`(δ_{∂U} - δ_0) H + δ_U (-S F_B H + b S ∂_B Q')`, with `|δ_U S|, |H| ≤ C E`, the insertion `F_B`
on `P ⊆ P⁺` (at most six neighbours, `E(z', y') ≤ e E(z, y')` across one), `|∂_B Q'| ≤ (9/4) ε`
on the diagonal of `P`, second points in the block of the first or a neighbouring one, and
`|∂U| ≤ 4 ε D` on the pairs whose first block lies in `P⁺` (zero elsewhere), the block majorant
from the first points is at most `203 M C² ε ∑_{z ∈ P⁺} E(y, z) E(z, y')`. -/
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
          rcases hsnd r.1 with h | h
          · rw [h]
            exact le_mul_of_one_le_left (hE0 _ _) (Real.one_le_exp zero_le_one)
          · exact hEn _ _ _ h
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

end ChamberDirac
