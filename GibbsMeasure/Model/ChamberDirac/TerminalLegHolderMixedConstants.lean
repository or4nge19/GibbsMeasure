/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalLegMixedRows

/-!
# The mixed Hölder legs at the print's chain coefficients

QED3.tex 31a47c5, proof of prop:interacting-local-insertions (l.17646-17660): for the mixed
derivative of a Hölder leg, on short pairs each ordered chain has coefficient at most
`1639 (C^F)² + 21645 (C^F)³`; on long pairs the coefficient at the second endpoint is at most
`596 M (C^F)² + 28860 (C^F)³` and the first endpoint has the smaller coefficient `21645 (C^F)³`.
These are the bounds before the print passes to `C_H²`, alongside the `C_H²` forms
`ChamberDirac.blockMajorant_holderQuotient_terminalFieldMixedDeriv_le`,
`ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short`,
`ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_long` and
`ChamberDirac.sum_norm_terminalLegMixedDeriv_apply_le_of_dist`.

* `ChamberDirac.blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant`: the
  block majorant on short pairs.
* `ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant`:
  a short row on a pair type that also has long pairs.
* `ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_long_longConstant`:
  a long row.
* `ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist`: the short and
  the long rows at `E = e^{-γ d}`.

## Old forms

Statements whose premises are jointly unsatisfiable at the stop (FINDING 1, ruling 446; FINDING 2,
ruling 451; final twins named after ruling 472), each with the twin to use:

* `sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant`:
  `sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_nearSnd_shortConstant`.
* `sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist`:
  `sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs_nearSnd`.
* `blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant`:
  `blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant_nearSnd`.
* `sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant_shortPairs`:
  `sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_nearSnd_shortConstant`.
* `sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs`:
  `sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs_nearSnd`.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace ChamberDirac

variable {Y V s κ Q : Type*} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype s]
  [DecidableEq s] [Fintype κ] [Fintype Q]

/-- **The mixed Hölder leg on short pairs at the print's chain coefficient, the second point of a
pair through the decay from its block** (QED3.tex 31a47c5 prop:interacting-local-insertions,
eq:interacting-leg-mixed, l.17498-17503; proof l.17646-17655): for the mixed derivative `(δ_{∂_B U}
- δ_0) ∂_{B'} H + (δ_{∂_{B'} U} - δ_0) ∂_B H + δ_U ∂_B ∂_{B'} H` of a Hölder leg, with the premises
of `ChamberDirac.blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_nearSnd` except `1 ≤ M`,
the block majorant from the first points is at most `(1639 C² + 21645 C³) ε ε'` times the ordered
two-link chains `∑_{z ∈ Pb, z' ∈ Pb'} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`.
The second point of a pair is read through the decay only: `E(w', y') ≤ e E(w, y')` for the blocks
`w`, `w'` of its first and second points (as for a pair across diagonally adjacent blocks at the sup
distance, which is not a neighbour of the six-neighbour relation of the insertion);
`blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant` takes the second block equal
to the first or a neighbour and is its corollary. -/
theorem blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant_nearSnd (πV : V → Y)
    (π' : κ → Y) (fst snd : Q → V) {D : Q → ℝ} (hD : ∀ q, 0 < D q) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' Pb Pb' : Finset Y}
    (hP : P ⊆ Pb) (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b : ℝ}
    (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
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
      (1639 * C ^ 2 + 21645 * C ^ 3) * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb',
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
    _ = (1639 * C ^ 2 + 21645 * C ^ 3) * ε * ε' * (c₁ + c₂) := by ring

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant_nearSnd`.
**The mixed Hölder leg on short pairs at the print's chain coefficient** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-mixed, l.17498-17503; proof l.17646-17655):
for the mixed derivative
`(δ_{∂_B U} - δ_0) ∂_{B'} H + (δ_{∂_{B'} U} - δ_0) ∂_B H + δ_U ∂_B ∂_{B'} H` of a Hölder leg,
with the premises of
`ChamberDirac.blockMajorant_holderQuotient_terminalFieldMixedDeriv_le` except `1 ≤ M`, the block
majorant from the first points is at most `(1639 C² + 21645 C³) ε ε'` times the ordered two-link
chains `∑_{z ∈ Pb, z' ∈ Pb'} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`. A corollary
of `blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant_nearSnd`, which reads the
second point of a short pair through the decay from its block only. -/
theorem blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant (πV : V → Y)
    (π' : κ → Y) (fst snd : Q → V) {D : Q → ℝ} (hD : ∀ q, 0 < D q) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' Pb Pb' : Finset Y}
    (hP : P ⊆ Pb) (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b : ℝ}
    (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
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
      (1639 * C ^ 2 + 21645 * C ^ 3) * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb',
        (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') := by
  have hsnd' : ∀ q y', E (πV (snd q)) y' ≤ Real.exp 1 * E (πV (fst q)) y' := fun q y' ↦ by
    rcases hsnd q with h | h
    · rw [h]
      exact le_mul_of_one_le_left (hE0 _ _) (Real.one_le_exp zero_le_one)
    · exact hEn _ _ _ h
  exact blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant_nearSnd πV π' fst snd
    hD hE0 hEd hnbr hEn hP hP' hε hε' hC hb0 hb1 hS₀ hS hH hFB hFB' hQ'B hQ'B' hsnd' hUB hUB' y y'

omit [Fintype Q] in
/-- **A short row of the mixed Hölder leg at the print's chain coefficient, with `δ_U S` on the
short pairs, the second point of a pair through the decay from its block** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-mixed, l.17498-17503; proof l.17646-17655), on
a pair type that also has long pairs: with the premises of
`ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortPairs_nearSnd`
except `1 ≤ M`, the row of a short pair summed over a coarse block `y'` is at most
`(1639 C² + 21645 C³) ε ε'` times the ordered chains from the block `w` of its first point, `∑_{z ∈
P_b, z' ∈ P_b'} (E(w, z) E(z, z') E(z', y') + E(w, z') E(z', z) E(z, y'))`. The premise on `δ_U S`
is read on the short pairs only (the pair bounds of eq:interacting-terminal-input concern `d_X < 1`,
QED3.tex 31a47c5 l.17413): the row of each short pair, summed over the fine sites of a unit block
`y'`, decays from the block of its first point;
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant` takes the block
majorant over all pairs and is its corollary. The second point of a pair is read through the decay
only: `E(w', y') ≤ e E(w, y')` for the blocks `w`, `w'` of its first and second points (as for a
pair across diagonally adjacent blocks at the sup distance, which is not a neighbour of the
six-neighbour relation of the insertion);
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant_shortPairs` takes
the second block equal to the first or a neighbour and is its corollary. -/
theorem sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_nearSnd_shortConstant
    [Finite Q] (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (sh : Q → Prop) {D : Q → ℝ}
    (hD : ∀ q, sh q → 0 < D q)
    {E : Y → Y → ℝ} (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop}
    [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' Pb Pb' : Finset Y}
    (hP : P ⊆ Pb) (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b : ℝ}
    (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
    {S FB FB' : Matrix (V × s) (V × s) ℂ} {H Q'B Q'B' : Matrix (V × s) κ ℂ}
    (hS₀ : ∀ r : Q × s, sh r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ C * E (πV (fst r.1)) y')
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
    (hsnd : ∀ q, sh q → ∀ y', E (πV (snd q)) y' ≤ Real.exp 1 * E (πV (fst q)) y')
    (hUB : ∀ q, sh q → ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pb then 1 else 0))
    (hUB' : ∀ q, sh q → ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pb' then 1 else 0))
    (r : Q × s) (hr : sh r.1) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖ ≤
      (1639 * C ^ 2 + 21645 * C ^ 3) * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb',
        (E (πV (fst r.1)) z * E z z' * E z' y' + E (πV (fst r.1)) z' * E z' z * E z y') := by
  classical
  have := Fintype.ofFinite Q
  have hS' : ∀ y y', blockMajorant (fun r : {q // sh q} × s ↦ πV (fst r.1.1))
      (fun a : V × s ↦ πV a.1) (holderQuotient (s := s) (fun q : {q // sh q} ↦ fst q.1)
        (fun q ↦ snd q.1) (fun q ↦ D q.1) (fun q ↦ U q.1) * S) y y' ≤ C * E y y' := by
    intro y y'
    refine blockMajorant_le (mul_nonneg (zero_le_one.trans hC) (hE0 y y')) fun a ha ↦ ?_
    subst ha
    exact hS₀ (a.1.1, a.2) a.1.2 y'
  have h := blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant_nearSnd πV π'
    (fun q : {q // sh q} ↦ fst q.1) (fun q ↦ snd q.1) (D := fun q ↦ D q.1)
    (fun q ↦ hD q.1 q.2) hE0 hEd hnbr hEn hP hP' hε hε' hC hb0 hb1 (U := fun q ↦ U q.1)
    (UB := fun q ↦ UB q.1) (UB' := fun q ↦ UB' q.1) hS' hS hH hFB hFB' hQ'B hQ'B'
    (fun q ↦ hsnd q.1 q.2) (fun q ↦ hUB q.1 q.2) (fun q ↦ hUB' q.1 q.2) (πV (fst r.1)) y'
  exact (sum_norm_le_blockMajorant (fun r : {q // sh q} × s ↦ πV (fst r.1.1)) π' _
    (a := (⟨r.1, hr⟩, r.2)) rfl y').trans h

omit [Fintype Q] in
/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_nearSnd_shortConstant`.
**A short row of the mixed Hölder leg at the print's chain coefficient, with `δ_U S` on the
short pairs** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-mixed,
l.17498-17503; proof l.17646-17655), on a pair type that also has long pairs: with the premises of
`ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortPairs` except
`1 ≤ M`, the row of a short pair summed over a coarse block `y'` is at most
`(1639 C² + 21645 C³) ε ε'` times the ordered chains from the block `w` of its first point, `∑_{z ∈
P_b, z' ∈ P_b'} (E(w, z) E(z, z') E(z', y') + E(w, z') E(z', z) E(z, y'))`. The premise on `δ_U S`
is read on the short pairs only (the pair bounds of eq:interacting-terminal-input concern `d_X < 1`,
QED3.tex 31a47c5 l.17413): the row of each short pair, summed over the fine sites of a unit block
`y'`, decays from the block of its first point;
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant` takes the block
majorant over all pairs and is its corollary. A corollary of
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_nearSnd_shortConstant`, which reads the
second point of a short pair through the decay from its block only. -/
theorem sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant_shortPairs
    [Finite Q] (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (sh : Q → Prop) {D : Q → ℝ}
    (hD : ∀ q, sh q → 0 < D q)
    {E : Y → Y → ℝ} (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop}
    [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' Pb Pb' : Finset Y}
    (hP : P ⊆ Pb) (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b : ℝ}
    (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
    {S FB FB' : Matrix (V × s) (V × s) ℂ} {H Q'B Q'B' : Matrix (V × s) κ ℂ}
    (hS₀ : ∀ r : Q × s, sh r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ C * E (πV (fst r.1)) y')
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
    (hsnd : ∀ q, sh q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hUB : ∀ q, sh q → ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pb then 1 else 0))
    (hUB' : ∀ q, sh q → ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pb' then 1 else 0))
    (r : Q × s) (hr : sh r.1) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖ ≤
      (1639 * C ^ 2 + 21645 * C ^ 3) * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb',
        (E (πV (fst r.1)) z * E z z' * E z' y' + E (πV (fst r.1)) z' * E z' z * E z y') := by
  have hsnd' : ∀ q, sh q → ∀ y', E (πV (snd q)) y' ≤ Real.exp 1 * E (πV (fst q)) y' :=
    fun q hq y' ↦ by
      rcases hsnd q hq with h | h
      · rw [h]
        exact le_mul_of_one_le_left (hE0 _ _) (Real.one_le_exp zero_le_one)
      · exact hEn _ _ _ h
  exact sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_nearSnd_shortConstant πV π' fst
    snd sh hD hE0 hEd hnbr hEn hP hP' hε hε' hC hb0 hb1 hS₀ hS hH hFB hFB' hQ'B hQ'B' hsnd' hUB hUB'
    r hr y'

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 1, ruling 446): use
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_nearSnd_shortConstant`
(the satisfiable twin;
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant_shortPairs`
is itself FINDING-2-marked, ruling 472).
**A short row of the mixed Hölder leg at the print's chain coefficient** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-mixed, l.17498-17503; proof l.17646-17655),
on a pair type that also has long pairs: with the premises of
`ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short` except `1 ≤ M`,
the row of a short pair summed over a coarse block `y'` is at most `(1639 C² + 21645 C³) ε ε'`
times the ordered chains from the block `w` of its first point,
`∑_{z ∈ P_b, z' ∈ P_b'} (E(w, z) E(z, z') E(z', y') + E(w, z') E(z', z) E(z, y'))`. A corollary of
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant_shortPairs`, which
reads `δ_U S` on the short pairs only (the proof never reads a long row of `δ_U S`). -/
theorem sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (sh : Q → Prop) {D : Q → ℝ}
    (hD : ∀ q, sh q → 0 < D q)
    {E : Y → Y → ℝ} (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop}
    [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' Pb Pb' : Finset Y}
    (hP : P ⊆ Pb) (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b : ℝ}
    (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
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
    (hsnd : ∀ q, sh q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hUB : ∀ q, sh q → ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pb then 1 else 0))
    (hUB' : ∀ q, sh q → ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pb' then 1 else 0))
    (r : Q × s) (hr : sh r.1) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖ ≤
      (1639 * C ^ 2 + 21645 * C ^ 3) * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb',
        (E (πV (fst r.1)) z * E z z' * E z' y' + E (πV (fst r.1)) z' * E z' z * E z y') := by
  exact sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant_shortPairs
    πV π' fst snd sh hD hE0 hEd hnbr hEn hP hP' hε hε' hC hb0 hb1
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) (a := r) rfl y').trans (hS₀ _ y'))
    hS hH hFB hFB' hQ'B hQ'B' hsnd hUB hUB' r hr y'

omit [Fintype Q] in
/-- **A long row of the mixed Hölder leg at the print's coefficients** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-mixed, l.17498-17503; proof l.17646-17660):
with the premises of
`ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_long`, the row of a long
pair summed over a coarse block `y'` is at most `(596 M C² + 28860 C³) ε ε'`
times the ordered chains from the block of its second point plus `21645 C³ ε ε'` times those from
the block of its first point, the chains through `Pb` and `Pb'`. -/
theorem sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_long_longConstant
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) {D : Q → ℝ} {E : Y → Y → ℝ}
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
      (596 * M * C ^ 2 + 28860 * C ^ 3) * ε * ε' *
          (∑ z ∈ Pb, ∑ z' ∈ Pb', (E (πV (snd r.1)) z * E z z' * E z' y' +
            E (πV (snd r.1)) z' * E z' z * E z y')) +
        21645 * C ^ 3 * ε * ε' *
          (∑ z ∈ Pb, ∑ z' ∈ Pb', (E (πV (fst r.1)) z * E z z' * E z' y' +
            E (πV (fst r.1)) z' * E z' z * E z y')) := by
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
    _ = _ := by
        simp only [hch]
        ring

omit [Fintype Q] in
/-- **The rows of the mixed Hölder legs at the print's coefficients, with `δ_U S` on the short
pairs, the second point of a short pair through its block distance** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-mixed, l.17498-17503, at
`E(y, y') = e^{-γ d(y, y')}`; proof l.17646-17660). PREMISES, named first: those of
`ChamberDirac.sum_norm_terminalLegMixedDeriv_apply_le_of_dist_shortPairs_nearSnd`. CONCLUSION, with
`X_w(y') = ∑_{z ∈ P_b, z' ∈ P_b'} (e^{-γ d(w, z)} e^{-γ d(z, z')} e^{-γ d(z', y')} + e^{-γ d(w, z')}
e^{-γ d(z', z)} e^{-γ d(z, y')})`: a short row of the mixed Hölder leg summed over a coarse block
`y'` is at most `(1639 C² + 21645 C³) ε ε' X_w(y')`, `w` the block of its first point; a long row at
most `(596 M C² + 28860 C³) ε ε' X_{w₂}(y') + 21645 C³ ε ε' X_{w₁}(y')`, `w₁`, `w₂` the blocks of
its first and second points. The premise on `δ_U S` is read on the short pairs only (the pair bounds
of eq:interacting-terminal-input concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short
pair, summed over the fine sites of a unit block `y'`, decays from the block of its first point;
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist` takes the block majorant over all
pairs and is its corollary. The second point of a short pair is read through the distance of the
blocks only: `d(w, w') ≤ 1` for the blocks `w`, `w'` of its two points (the short pairs at the sup
distance include pairs across diagonally adjacent blocks, which are not neighbours of the
six-neighbour relation of the insertion);
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs` takes the second block
equal to the first or a neighbour and is its corollary. -/
theorem sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs_nearSnd
    [Finite Q]
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) {D : Q → ℝ} (dY : Y → Y → ℝ) {γ : ℝ}
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1) {P P' Pb Pb' : Finset Y} (hP : P ⊆ Pb)
    (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b M : ℝ} (hC : 1 ≤ C)
    (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
    {S FB FB' : Matrix (V × s) (V × s) ℂ} {H Q'B Q'B' : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ C * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      C * Real.exp (-(γ * dY y y')))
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
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → dY (πV (fst q)) (πV (snd q)) ≤ 1)
    (hUBs : ∀ q, ¬ lg q → ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pb then 1 else 0))
    (hUB's : ∀ q, ¬ lg q → ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pb' then 1 else 0))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hUBl : ∀ q, lg q → ‖UB q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pb then 1 else 0))
    (hUB'l : ∀ q, lg q → ‖UB' q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pb' then 1 else 0)) :
    (∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖ ≤
        (1639 * C ^ 2 + 21645 * C ^ 3) * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb',
          (Real.exp (-(γ * dY (πV (fst r.1)) z)) * Real.exp (-(γ * dY z z')) *
              Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (πV (fst r.1)) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y')))) ∧
    (∀ r : Q × s, lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖ ≤
        (596 * M * C ^ 2 + 28860 * C ^ 3) * ε * ε' *
            (∑ z ∈ Pb, ∑ z' ∈ Pb', (Real.exp (-(γ * dY (πV (snd r.1)) z)) *
              Real.exp (-(γ * dY z z')) * Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (πV (snd r.1)) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y')))) +
          21645 * C ^ 3 * ε * ε' *
            (∑ z ∈ Pb, ∑ z' ∈ Pb', (Real.exp (-(γ * dY (πV (fst r.1)) z)) *
              Real.exp (-(γ * dY z z')) * Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (πV (fst r.1)) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y'))))) := by
  have hE0 : ∀ y y', 0 ≤ Real.exp (-(γ * dY y y')) := fun _ _ ↦ (Real.exp_pos _).le
  have hEd : ∀ y, Real.exp (-(γ * dY y y)) = 1 := fun y ↦ by
    rw [hd0, mul_zero, neg_zero, Real.exp_zero]
  have hEn : ∀ z z' y', nbr z z' →
      Real.exp (-(γ * dY z' y')) ≤ Real.exp 1 * Real.exp (-(γ * dY z y')) := by
    intro z z' y' h
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : dY z y' ≤ 1 + dY z' y' := by
      have h3 := hdYtri z z' y'
      have h4 := hnbrd z z' h
      linarith
    have h2 : γ * dY z y' ≤ γ * 1 + γ * dY z' y' := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h1 hγ
    linarith
  have hsndE : ∀ q, ¬ lg q → ∀ y', Real.exp (-(γ * dY (πV (snd q)) y')) ≤
      Real.exp 1 * Real.exp (-(γ * dY (πV (fst q)) y')) := by
    intro q hq y'
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := hdYtri (πV (fst q)) (πV (snd q)) y'
    have h2 := hsnd q hq
    have h3 : γ * dY (πV (fst q)) y' ≤ γ * 1 + γ * dY (πV (snd q)) y' := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hγ
    linarith
  refine ⟨fun r hr y' ↦ ?_, fun r hr y' ↦ ?_⟩
  · exact
      sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_nearSnd_shortConstant πV
      π' fst snd (fun q ↦ ¬ lg q) (E := fun y y' ↦ Real.exp (-(γ * dY y y'))) hDs hE0 hEd hnbr hEn
      hP hP' hε hε' hC hb0 hb1 hδS hS hH hFB hFB' hQ'B hQ'B' hsndE hUBs hUB's r hr y'
  · exact sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_long_longConstant πV π'
      fst snd (E := fun y y' ↦ Real.exp (-(γ * dY y y'))) hE0 hEd hnbr hEn hP hP' hε hε' hC hM
      hb0 hb1 hS hH hFB hFB' hQ'B hQ'B' r (hDl r.1 hr) (hUl r.1 hr) (hUBl r.1 hr) (hUB'l r.1 hr)
      y'

omit [Fintype Q] in
/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs_nearSnd`.
**The rows of the mixed Hölder legs at the print's coefficients, with `δ_U S` on the short
pairs** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-mixed,
l.17498-17503, at `E(y, y') = e^{-γ d(y, y')}`; proof l.17646-17660). PREMISES, named first: those
of `ChamberDirac.sum_norm_terminalLegMixedDeriv_apply_le_of_dist_shortPairs`. CONCLUSION, with
`X_w(y') = ∑_{z ∈ P_b, z' ∈ P_b'} (e^{-γ d(w, z)} e^{-γ d(z, z')} e^{-γ d(z', y')} + e^{-γ d(w, z')}
e^{-γ d(z', z)} e^{-γ d(z, y')})`: a short row of the mixed Hölder leg summed over a coarse block
`y'` is at most `(1639 C² + 21645 C³) ε ε' X_w(y')`, `w` the block of its first point; a long row at
most `(596 M C² + 28860 C³) ε ε' X_{w₂}(y') + 21645 C³ ε ε' X_{w₁}(y')`, `w₁`, `w₂` the blocks of
its first and second points. The premise on `δ_U S` is read on the short pairs only (the pair bounds
of eq:interacting-terminal-input concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short
pair, summed over the fine sites of a unit block `y'`, decays from the block of its first point;
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist` takes the block majorant over all
pairs and is its corollary. A corollary of
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs_nearSnd`, which reads
the second point of a short pair through its block distance only. -/
theorem sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs [Finite Q]
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) {D : Q → ℝ} (dY : Y → Y → ℝ) {γ : ℝ}
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1) {P P' Pb Pb' : Finset Y} (hP : P ⊆ Pb)
    (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b M : ℝ} (hC : 1 ≤ C)
    (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
    {S FB FB' : Matrix (V × s) (V × s) ℂ} {H Q'B Q'B' : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ C * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      C * Real.exp (-(γ * dY y y')))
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
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hUBs : ∀ q, ¬ lg q → ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pb then 1 else 0))
    (hUB's : ∀ q, ¬ lg q → ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pb' then 1 else 0))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hUBl : ∀ q, lg q → ‖UB q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pb then 1 else 0))
    (hUB'l : ∀ q, lg q → ‖UB' q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pb' then 1 else 0)) :
    (∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖ ≤
        (1639 * C ^ 2 + 21645 * C ^ 3) * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb',
          (Real.exp (-(γ * dY (πV (fst r.1)) z)) * Real.exp (-(γ * dY z z')) *
              Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (πV (fst r.1)) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y')))) ∧
    (∀ r : Q × s, lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖ ≤
        (596 * M * C ^ 2 + 28860 * C ^ 3) * ε * ε' *
            (∑ z ∈ Pb, ∑ z' ∈ Pb', (Real.exp (-(γ * dY (πV (snd r.1)) z)) *
              Real.exp (-(γ * dY z z')) * Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (πV (snd r.1)) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y')))) +
          21645 * C ^ 3 * ε * ε' *
            (∑ z ∈ Pb, ∑ z' ∈ Pb', (Real.exp (-(γ * dY (πV (fst r.1)) z)) *
              Real.exp (-(γ * dY z z')) * Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (πV (fst r.1)) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y'))))) := by
  have hsnd' : ∀ q, ¬ lg q → dY (πV (fst q)) (πV (snd q)) ≤ 1 := fun q hq ↦ by
    rcases hsnd q hq with h | h
    · rw [h, hd0]
      exact zero_le_one
    · exact hnbrd _ _ h
  exact sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs_nearSnd πV π'
    fst snd lg dY hd0 hdYtri hγ hγ1 hnbr hnbrd hP hP' hε hε' hC hM hb0 hb1 hS hδS hH hFB hFB' hQ'B
    hQ'B' hDs hsnd' hUBs hUB's hDl hUl hUBl hUB'l

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 1, ruling 446): use
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs_nearSnd`
(the satisfiable twin; `sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs`
is itself FINDING-2-marked, ruling 472).
**The rows of the mixed Hölder legs at the print's coefficients** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-mixed, l.17498-17503, at
`E(y, y') = e^{-γ d(y, y')}`; proof l.17646-17660). PREMISES, named first: those of
`ChamberDirac.sum_norm_terminalLegMixedDeriv_apply_le_of_dist`. CONCLUSION, with
`X_w(y') = ∑_{z ∈ P_b, z' ∈ P_b'} (e^{-γ d(w, z)} e^{-γ d(z, z')} e^{-γ d(z', y')} +
e^{-γ d(w, z')} e^{-γ d(z', z)} e^{-γ d(z, y')})`: a short row of the mixed Hölder leg summed over a
coarse block `y'` is at most `(1639 C² + 21645 C³) ε ε' X_w(y')`, `w` the block of its first
point; a long row at most `(596 M C² + 28860 C³) ε ε' X_{w₂}(y') + 21645 C³ ε ε' X_{w₁}(y')`,
`w₁`, `w₂` the blocks of its first and second points. A corollary of
`sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs`, which reads `δ_U S`
on the short pairs only (the proof never reads a long row of `δ_U S`). -/
theorem sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist (πV : V → Y)
    (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) {D : Q → ℝ} (dY : Y → Y → ℝ) {γ : ℝ}
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1) {P P' Pb Pb' : Finset Y} (hP : P ⊆ Pb)
    (hP' : P' ⊆ Pb') {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b M : ℝ} (hC : 1 ≤ C)
    (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {U UB UB' : Q → ℂ}
    {S FB FB' : Matrix (V × s) (V × s) ℂ} {H Q'B Q'B' : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hδS : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) y y' ≤ C * Real.exp (-(γ * dY y y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      C * Real.exp (-(γ * dY y y')))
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
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hUBs : ∀ q, ¬ lg q → ‖UB q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ Pb then 1 else 0))
    (hUB's : ∀ q, ¬ lg q → ‖UB' q‖ ≤ 4 * ε' * D q * (if πV (fst q) ∈ Pb' then 1 else 0))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hUBl : ∀ q, lg q → ‖UB q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ Pb then 1 else 0))
    (hUB'l : ∀ q, lg q → ‖UB' q‖ ≤ 4 * M * ε' * D q * (if πV (snd q) ∈ Pb' then 1 else 0)) :
    (∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖ ≤
        (1639 * C ^ 2 + 21645 * C ^ 3) * ε * ε' * ∑ z ∈ Pb, ∑ z' ∈ Pb',
          (Real.exp (-(γ * dY (πV (fst r.1)) z)) * Real.exp (-(γ * dY z z')) *
              Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (πV (fst r.1)) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y')))) ∧
    (∀ r : Q × s, lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D UB - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB' * H) + (b : ℂ) • (S * Q'B')) +
        (holderQuotient (s := s) fst snd D UB' - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          (-(S * FB * H) + (b : ℂ) • (S * Q'B)) +
        holderQuotient (s := s) fst snd D U * (S * FB * S * FB' * H + S * FB' * S * FB * H -
          (b : ℂ) • (S * FB * S * Q'B') - (b : ℂ) • (S * FB' * S * Q'B))) r e‖ ≤
        (596 * M * C ^ 2 + 28860 * C ^ 3) * ε * ε' *
            (∑ z ∈ Pb, ∑ z' ∈ Pb', (Real.exp (-(γ * dY (πV (snd r.1)) z)) *
              Real.exp (-(γ * dY z z')) * Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (πV (snd r.1)) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y')))) +
          21645 * C ^ 3 * ε * ε' *
            (∑ z ∈ Pb, ∑ z' ∈ Pb', (Real.exp (-(γ * dY (πV (fst r.1)) z)) *
              Real.exp (-(γ * dY z z')) * Real.exp (-(γ * dY z' y')) +
            Real.exp (-(γ * dY (πV (fst r.1)) z')) * Real.exp (-(γ * dY z' z)) *
              Real.exp (-(γ * dY z y'))))) := by
  exact sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs πV π' fst snd lg
    dY hd0 hdYtri hγ hγ1 hnbr hnbrd hP hP' hε hε' hC hM hb0 hb1 hS
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) (a := r) rfl y').trans (hδS _ y'))
    hH hFB hFB' hQ'B hQ'B' hDs hsnd hUBs hUB's hDl hUl hUBl hUB'l

end ChamberDirac

/-- info:
'ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_short_shortConstant

/-- info:
'ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs

/-- info:
'ChamberDirac.blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  ChamberDirac.blockMajorant_holderQuotient_terminalFieldMixedDeriv_le_shortConstant_nearSnd

/-- info:
'ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_nearSnd_shortConstant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_nearSnd_shortConstant

/-- info:
'ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  ChamberDirac.sum_norm_holderQuotient_terminalFieldMixedDeriv_apply_le_of_dist_shortPairs_nearSnd
