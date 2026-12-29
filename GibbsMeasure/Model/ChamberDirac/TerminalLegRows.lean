/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalLegs
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The rows of the differentiated legs at the exponential majorant

QED3.tex 31a47c5, prop:interacting-local-insertions, eq:interacting-leg-first (l.17494-17496),
and its proof (l.17610-17618): a leg is a component row of `H_*` or of `δ_{α,A} H_*`; for a short
pair its position is its first unit block, for a long pair its position set contains both
endpoint blocks. Here the pairs of one pair type are split into short and long ones, and every
row of the differentiated legs is bounded by the chains through `P_B⁺` at `E = e^{-γ d}`.

* `ChamberDirac.sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short`: a short row of the
  differentiated Hölder leg inside a pair type that has long pairs, from
  `ChamberDirac.blockMajorant_holderQuotient_terminalFieldDeriv_le` on the short pairs.
* `ChamberDirac.sum_norm_terminalLegDeriv_apply_le_of_dist`: the spinor rows, the short rows and
  the long rows of the differentiated legs at `E = e^{-γ d}`.
* `ChamberDirac.sum_norm_fromRows_terminalLegDeriv_apply_le`: the same rows as one matrix with the
  two positions of each row, `C_H ε ∑_{k} ∑_{z ∈ P⁺} e^{-γ d(w_k, z)} e^{-γ d(z, y')}`.

## Old forms

Statements whose premises are jointly unsatisfiable at the stop (FINDING 1, ruling 446; FINDING 2,
ruling 451; final twins named after ruling 472), each with the twin to use:

* `sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short`:
  `sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs_nearSnd`.
* `sum_norm_terminalLegDeriv_apply_le_of_dist`:
  `sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd`.
* `sum_norm_fromRows_terminalLegDeriv_apply_le`:
  `sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd`.
* `sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs`:
  `sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs_nearSnd`.
* `sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs`:
  `sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd`.
* `sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs`:
  `sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd`.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace ChamberDirac

variable {Y V s κ Q : Type*} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype s]
  [DecidableEq s] [Fintype κ] [Fintype Q]

omit [Fintype Q] in
/-- **A short row of the differentiated Hölder leg, with `δ_U S` on the short pairs, the second
point of a short pair through its block distance** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-first, l.17494-17496; proof l.17614-17618:
"for short pairs use the Hölder input directly"), on a pair type that also has long pairs. For the
derivative `(δ_{∂U} - δ_0) H + δ_U (-S F_B H + b S ∂_B Q')` of a Hölder leg, with `|H| ≤ C E`, the
rows of `δ_U S` at the short pairs at most `C E` from the block of their first point and the
insertions `F_B` on `P ⊆ P⁺`, `∂_B Q'` on the diagonal of `P` as in
`ChamberDirac.blockMajorant_holderQuotient_terminalFieldDeriv_le_nearSnd`, and on the short pairs
(`sh q`) `D > 0`, the decay from the block of the second point at most `e` times that from the
block of the first and
`|∂U| ≤ 4 ε D` when the first block lies in `P⁺` (zero otherwise): the row of a short pair summed
over a coarse block `y'` is at most `203 M C² ε ∑_{z ∈ P⁺} E(w, z) E(z, y')`, `w` the block of its
first point. The premise on `δ_U S` is read on the short pairs only (the pair bounds of
eq:interacting-terminal-input concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short
pair, summed over the fine sites of a unit block `y'`, decays from the block of its first point;
`sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short` takes the block majorant over all
pairs and is its corollary. The second point of a pair is read through the decay only:
`E(w', y') ≤ e E(w, y')` for the blocks `w`, `w'` of its first and second points (as for a pair
across diagonally adjacent blocks at the sup distance, which is not a neighbour of the six-neighbour
relation of the insertion);
`sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs` takes the second block
equal to the first or a neighbour and is its corollary. -/
theorem sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs_nearSnd [Finite Q]
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (sh : Q → Prop) {D : Q → ℝ}
    (hD : ∀ q, sh q → 0 < D q) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ r : Q × s, sh r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ C * E (πV (fst r.1)) y')
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hsnd : ∀ q, sh q → ∀ y', E (πV (snd q)) y' ≤ Real.exp 1 * E (πV (fst q)) y')
    (hU₁ : ∀ q, sh q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (r : Q × s) (hr : sh r.1) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ ≤
      203 * M * C ^ 2 * ε * ∑ z ∈ P', E (πV (fst r.1)) z * E z y' := by
  classical
  have := Fintype.ofFinite Q
  have hS' : ∀ y y', blockMajorant (fun r : {q // sh q} × s ↦ πV (fst r.1.1))
      (fun a : V × s ↦ πV a.1) (holderQuotient (s := s) (fun q : {q // sh q} ↦ fst q.1)
        (fun q ↦ snd q.1) (fun q ↦ D q.1) (fun q ↦ U q.1) * S) y y' ≤ C * E y y' := by
    intro y y'
    refine blockMajorant_le (mul_nonneg (zero_le_one.trans hC) (hE0 y y')) fun a ha ↦ ?_
    subst ha
    exact hS (a.1.1, a.2) a.1.2 y'
  have h := blockMajorant_holderQuotient_terminalFieldDeriv_le_nearSnd πV π'
    (fun q : {q // sh q} ↦ fst q.1) (fun q ↦ snd q.1) (D := fun q ↦ D q.1)
    (fun q ↦ hD q.1 q.2) hE0 hEd hnbr hEn hPP hε hC hM hb0 hb1 (U := fun q ↦ U q.1)
    (U₁ := fun q ↦ U₁ q.1) hS' hH hFB hQ'B (fun q ↦ hsnd q.1 q.2) (fun q ↦ hU₁ q.1 q.2)
    (πV (fst r.1)) y'
  exact (sum_norm_le_blockMajorant (fun r : {q // sh q} × s ↦ πV (fst r.1.1)) π' _
    (a := (⟨r.1, hr⟩, r.2)) rfl y').trans h

omit [Fintype Q] in
/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs_nearSnd`.
**A short row of the differentiated Hölder leg, with `δ_U S` on the short pairs** (QED3.tex
31a47c5 prop:interacting-local-insertions, eq:interacting-leg-first, l.17494-17496; proof
l.17614-17618: "for short pairs use the Hölder input directly"), on a pair type that also has long
pairs. For the derivative `(δ_{∂U} - δ_0) H + δ_U (-S F_B H + b S ∂_B Q')` of a Hölder leg, with
`|H| ≤ C E`, the rows of `δ_U S` at the short pairs at most `C E` from the block of their first
point and the insertions `F_B` on `P ⊆ P⁺`, `∂_B Q'` on the diagonal of `P` as in
`ChamberDirac.blockMajorant_holderQuotient_terminalFieldDeriv_le`, and on the short pairs (`sh q`)
`D > 0`, the second point in the block of the first or a neighbouring one and `|∂U| ≤ 4 ε D` when
the first block lies in `P⁺` (zero otherwise): the row of a short pair summed over a coarse block
`y'` is at most `203 M C² ε ∑_{z ∈ P⁺} E(w, z) E(z, y')`, `w` the block of its first point. The
premise on `δ_U S` is read on the short pairs only (the pair bounds of eq:interacting-terminal-input
concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short pair, summed over the fine sites
of a unit block `y'`, decays from the block of its first point;
`sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short` takes the block majorant over all
pairs and is its corollary. A corollary of
`sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs_nearSnd`, which reads the
second point of a short pair through its block only. -/
theorem sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs [Finite Q]
    (πV : V → Y) (π' : κ → Y) (fst snd : Q → V) (sh : Q → Prop) {D : Q → ℝ}
    (hD : ∀ q, sh q → 0 < D q) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ r : Q × s, sh r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ C * E (πV (fst r.1)) y')
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hsnd : ∀ q, sh q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hU₁ : ∀ q, sh q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (r : Q × s) (hr : sh r.1) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ ≤
      203 * M * C ^ 2 * ε * ∑ z ∈ P', E (πV (fst r.1)) z * E z y' := by
  have hsnd' : ∀ q, sh q → ∀ y', E (πV (snd q)) y' ≤ Real.exp 1 * E (πV (fst q)) y' :=
    fun q hq y' ↦ by
      rcases hsnd q hq with h | h
      · rw [h]
        exact le_mul_of_one_le_left (hE0 _ _) (Real.one_le_exp zero_le_one)
      · exact hEn _ _ _ h
  exact sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs_nearSnd πV π' fst
    snd sh hD hE0 hEd hnbr hEn hPP hε hC hM hb0 hb1 hS hH hFB hQ'B hsnd' hU₁ r hr y'

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 1, ruling 446): use
`sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs_nearSnd`
(the satisfiable twin; `sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs`
is itself FINDING-2-marked, ruling 472).
**A short row of the differentiated Hölder leg** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-first, l.17494-17496; proof l.17614-17618:
"for short pairs use the Hölder input directly"), on a pair type that also has long pairs. For
the derivative `(δ_{∂U} - δ_0) H + δ_U (-S F_B H + b S ∂_B Q')` of a Hölder leg, with
`|δ_U S|, |H| ≤ C E` and the insertions `F_B` on `P ⊆ P⁺`, `∂_B Q'` on the diagonal of `P` as in
`ChamberDirac.blockMajorant_holderQuotient_terminalFieldDeriv_le`, and on the short pairs
(`sh q`) `D > 0`, the second point in the block of the first or a neighbouring one and
`|∂U| ≤ 4 ε D` when the first block lies in `P⁺` (zero otherwise): the row of a short pair summed
over a coarse block `y'` is at most `203 M C² ε ∑_{z ∈ P⁺} E(w, z) E(z, y')`, `w` the block of
its first point. A corollary of
`sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs`, which reads `δ_U S` on
the short pairs only (the proof never reads a long row of `δ_U S`). -/
theorem sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) (sh : Q → Prop) {D : Q → ℝ}
    (hD : ∀ q, sh q → 0 < D q) {E : Y → Y → ℝ}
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
    (hsnd : ∀ q, sh q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hU₁ : ∀ q, sh q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (r : Q × s) (hr : sh r.1) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ ≤
      203 * M * C ^ 2 * ε * ∑ z ∈ P', E (πV (fst r.1)) z * E z y' := by
  exact sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs πV π' fst snd sh hD
    hE0 hEd hnbr hEn hPP hε hC hM hb0 hb1
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) (a := r) rfl y').trans (hS _ y'))
    hH hFB hQ'B hsnd hU₁ r hr y'

omit [Fintype Q] in
/-- **The rows of the differentiated legs at the exponential majorant, with `δ_U S` on the short
pairs, the second point of a short pair through its block distance** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-first, l.17494-17496, at
`E(y, y') = e^{-γ d(y, y')}`, l.17406; proof l.17610-17618). PREMISES, named first: a distance `d`
on the unit blocks with `d(y, y) = 0`, the triangle inequality and `d(z, z') ≤ 1` for neighbours,
`0 ≤ γ ≤ 1`; `|S|, |H| ≤ C E`, the rows of `δ_U S` at the short pairs at most `C E` from the block
of their first point; the insertions `F_B` on `P ⊆ P⁺` and `∂_B Q'` on the diagonal of `P`; on the
short pairs (`¬ lg q`) `D > 0`, the second point in a block at distance at most one from that of the
first and `|∂U| ≤ 4 ε D` when the first block lies in `P⁺` (zero otherwise); on the long pairs
`D ≥ 1`, `|U| ≤ 4/3` and `|∂U| ≤ 4 M ε D` when the second block lies in `P⁺` (zero otherwise).
CONCLUSION, with `C_H = 203 M C²`: a row of `∂_B H = -S F_B H + b S ∂_B Q'` summed over a coarse
block `y'` is at most `C_H ε ∑_{z ∈ P⁺} e^{-γ d(w, z)} e^{-γ d(z, y')}`, `w` its block; a short row
of the differentiated Hölder leg the same with `w` the block of its first point; a long row at most
the sum of the two chains from the blocks of its two points. The premise on `δ_U S` is read on the
short pairs only (the pair bounds of eq:interacting-terminal-input concern `d_X < 1`, QED3.tex
31a47c5 l.17413): the row of each short pair, summed over the fine sites of a unit block `y'`,
decays from the block of its first point; `sum_norm_terminalLegDeriv_apply_le_of_dist` takes the
block majorant over all pairs and is its corollary. The second point of a short pair is read through
the distance of the blocks only: `d(w, w') ≤ 1` for the blocks `w`, `w'` of its two points (the
short pairs at the sup distance include pairs across diagonally adjacent blocks, which are not
neighbours of the six-neighbour relation of the insertion);
`sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs` takes the second block equal to the first or
a neighbour and is its corollary. -/
theorem sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd [Finite Q] (πV : V → Y)
    (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) {D : Q → ℝ} (dY : Y → Y → ℝ) {γ : ℝ}
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1) {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ C * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → dY (πV (fst q)) (πV (snd q)) ≤ 1)
    (hU₁s : ∀ q, ¬ lg q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hU₁l : ∀ q, lg q → ‖U₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0)) :
    (∀ (a : V × s) (y' : Y), ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖(-(S * FB * H) + (b : ℂ) • (S * Q'B)) a e‖ ≤
        203 * M * C ^ 2 * ε * ∑ z ∈ P',
          Real.exp (-(γ * dY (πV a.1) z)) * Real.exp (-(γ * dY z y'))) ∧
    (∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ ≤
        203 * M * C ^ 2 * ε * ∑ z ∈ P',
          Real.exp (-(γ * dY (πV (fst r.1)) z)) * Real.exp (-(γ * dY z y'))) ∧
    (∀ r : Q × s, lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ ≤
        203 * M * C ^ 2 * ε * (∑ z ∈ P',
          Real.exp (-(γ * dY (πV (fst r.1)) z)) * Real.exp (-(γ * dY z y')) +
          ∑ z ∈ P', Real.exp (-(γ * dY (πV (snd r.1)) z)) * Real.exp (-(γ * dY z y')))) := by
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
  refine ⟨fun a y' ↦ ?_, fun r hr y' ↦ ?_, fun r hr y' ↦ ?_⟩
  · have h := blockMajorant_terminalFieldDeriv_le (fun a : V × s ↦ πV a.1) π'
      (fun a : V × s ↦ πV a.1) (E := fun y y' ↦ Real.exp (-(γ * dY y y'))) hE0 hEd hnbr hEn hε
      hC hb0 hb1 hS hH hFB hQ'B (πV a.1) y'
    have h2 := sum_norm_le_blockMajorant (fun a : V × s ↦ πV a.1) π'
      (-(S * FB * H) + (b : ℂ) • (S * Q'B)) (a := a) rfl y'
    have hX0 : 0 ≤ ∑ z ∈ P, Real.exp (-(γ * dY (πV a.1) z)) * Real.exp (-(γ * dY z y')) :=
      sum_nonneg fun z _ ↦ mul_nonneg (hE0 _ _) (hE0 _ _)
    have hXX : ∑ z ∈ P, Real.exp (-(γ * dY (πV a.1) z)) * Real.exp (-(γ * dY z y')) ≤
        ∑ z ∈ P', Real.exp (-(γ * dY (πV a.1) z)) * Real.exp (-(γ * dY z y')) :=
      sum_le_sum_of_subset_of_nonneg hPP fun z _ _ ↦ mul_nonneg (hE0 _ _) (hE0 _ _)
    have hk : 149 * C ^ 2 * ε ≤ 203 * M * C ^ 2 * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg C)) hε
    refine h2.trans (h.trans ?_)
    exact mul_le_mul hk hXX hX0 (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg C)) hε)
  · exact sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs_nearSnd πV π' fst
      snd (fun q ↦ ¬ lg q) (E := fun y y' ↦ Real.exp (-(γ * dY y y'))) hDs hE0 hEd hnbr hEn hPP hε
      hC hM hb0 hb1 hδS hH hFB hQ'B hsndE hU₁s r hr y'
  · exact sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_long πV π' fst snd
      (E := fun y y' ↦ Real.exp (-(γ * dY y y'))) hE0 hEd hnbr hEn hPP hε hC hM hb0 hb1 hS hH
      hFB hQ'B r (hDl r.1 hr) (hUl r.1 hr) (hU₁l r.1 hr) y'

omit [Fintype Q] in
/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd`.
**The rows of the differentiated legs at the exponential majorant, with `δ_U S` on the short
pairs** (QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-first,
l.17494-17496, at `E(y, y') = e^{-γ d(y, y')}`, l.17406; proof l.17610-17618). PREMISES, named
first: a distance `d` on the unit blocks with `d(y, y) = 0`, the triangle inequality and
`d(z, z') ≤ 1` for neighbours, `0 ≤ γ ≤ 1`; `|S|, |H| ≤ C E`, the rows of `δ_U S` at the short pairs
at most `C E` from the block of their first point; the insertions `F_B` on `P ⊆ P⁺` and `∂_B Q'` on
the diagonal of `P`; on the short pairs (`¬ lg q`) `D > 0`, the second point in the block of the
first or a neighbouring one and `|∂U| ≤ 4 ε D` when the first block lies in `P⁺` (zero otherwise);
on the long pairs `D ≥ 1`, `|U| ≤ 4/3` and `|∂U| ≤ 4 M ε D` when the second block lies in `P⁺` (zero
otherwise). CONCLUSION, with `C_H = 203 M C²`: a row of `∂_B H = -S F_B H + b S ∂_B Q'` summed over
a coarse block `y'` is at most `C_H ε ∑_{z ∈ P⁺} e^{-γ d(w, z)} e^{-γ d(z, y')}`, `w` its block; a
short row of the differentiated Hölder leg the same with `w` the block of its first point; a long
row at most the sum of the two chains from the blocks of its two points. The premise on `δ_U S` is
read on the short pairs only (the pair bounds of eq:interacting-terminal-input concern `d_X < 1`,
QED3.tex 31a47c5 l.17413): the row of each short pair, summed over the fine sites of a unit block
`y'`, decays from the block of its first point; `sum_norm_terminalLegDeriv_apply_le_of_dist` takes
the block majorant over all pairs and is its corollary. A corollary of
`sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd`, which reads the second point of a
short pair through its block only. -/
theorem sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs [Finite Q] (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) (lg : Q → Prop) {D : Q → ℝ} (dY : Y → Y → ℝ) {γ : ℝ}
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1) {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ C * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hU₁s : ∀ q, ¬ lg q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hU₁l : ∀ q, lg q → ‖U₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0)) :
    (∀ (a : V × s) (y' : Y), ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖(-(S * FB * H) + (b : ℂ) • (S * Q'B)) a e‖ ≤
        203 * M * C ^ 2 * ε * ∑ z ∈ P',
          Real.exp (-(γ * dY (πV a.1) z)) * Real.exp (-(γ * dY z y'))) ∧
    (∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ ≤
        203 * M * C ^ 2 * ε * ∑ z ∈ P',
          Real.exp (-(γ * dY (πV (fst r.1)) z)) * Real.exp (-(γ * dY z y'))) ∧
    (∀ r : Q × s, lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ ≤
        203 * M * C ^ 2 * ε * (∑ z ∈ P',
          Real.exp (-(γ * dY (πV (fst r.1)) z)) * Real.exp (-(γ * dY z y')) +
          ∑ z ∈ P', Real.exp (-(γ * dY (πV (snd r.1)) z)) * Real.exp (-(γ * dY z y')))) := by
  have hsnd' : ∀ q, ¬ lg q → dY (πV (fst q)) (πV (snd q)) ≤ 1 := fun q hq ↦ by
    rcases hsnd q hq with h | h
    · rw [h, hd0]
      exact zero_le_one
    · exact hnbrd _ _ h
  exact sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd πV π' fst snd lg dY hd0 hdYtri
    hγ hγ1 hnbr hnbrd hPP hε hC hM hb0 hb1 hS hδS hH hFB hQ'B hDs hsnd' hU₁s hDl hUl hU₁l

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 1, ruling 446): use
`sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd`
(the satisfiable twin; `sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs`
is itself FINDING-2-marked, ruling 472).
**The rows of the differentiated legs at the exponential majorant** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-first, l.17494-17496, at
`E(y, y') = e^{-γ d(y, y')}`, l.17406; proof l.17610-17618). PREMISES, named first: a
distance `d` on the unit blocks with `d(y, y) = 0`, the triangle inequality and `d(z, z') ≤ 1`
for neighbours, `0 ≤ γ ≤ 1`; `|S|, |δ_U S|, |H| ≤ C E`; the insertions `F_B` on `P ⊆ P⁺` and
`∂_B Q'` on the diagonal of `P`; on the short pairs (`¬ lg q`) `D > 0`, the second point in the
block of the first or a neighbouring one and `|∂U| ≤ 4 ε D` when the first block lies in `P⁺`
(zero otherwise); on the long pairs `D ≥ 1`, `|U| ≤ 4/3` and `|∂U| ≤ 4 M ε D` when the second
block lies in `P⁺` (zero otherwise). CONCLUSION, with `C_H = 203 M C²`: a row of
`∂_B H = -S F_B H + b S ∂_B Q'` summed over a coarse block `y'` is at most
`C_H ε ∑_{z ∈ P⁺} e^{-γ d(w, z)} e^{-γ d(z, y')}`, `w` its block; a short row of the
differentiated Hölder leg the same with `w` the block of its first point; a long row at most the
sum of the two chains from the blocks of its two points. A corollary of
`sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs`, which reads `δ_U S` on the short pairs only
(the proof never reads a long row of `δ_U S`). -/
theorem sum_norm_terminalLegDeriv_apply_le_of_dist (πV : V → Y) (π' : κ → Y) (fst snd : Q → V)
    (lg : Q → Prop) {D : Q → ℝ} (dY : Y → Y → ℝ) {γ : ℝ}
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1) {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hδS : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) y y' ≤ C * Real.exp (-(γ * dY y y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hU₁s : ∀ q, ¬ lg q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hU₁l : ∀ q, lg q → ‖U₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0)) :
    (∀ (a : V × s) (y' : Y), ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖(-(S * FB * H) + (b : ℂ) • (S * Q'B)) a e‖ ≤
        203 * M * C ^ 2 * ε * ∑ z ∈ P',
          Real.exp (-(γ * dY (πV a.1) z)) * Real.exp (-(γ * dY z y'))) ∧
    (∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ ≤
        203 * M * C ^ 2 * ε * ∑ z ∈ P',
          Real.exp (-(γ * dY (πV (fst r.1)) z)) * Real.exp (-(γ * dY z y'))) ∧
    (∀ r : Q × s, lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
        H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) r e‖ ≤
        203 * M * C ^ 2 * ε * (∑ z ∈ P',
          Real.exp (-(γ * dY (πV (fst r.1)) z)) * Real.exp (-(γ * dY z y')) +
          ∑ z ∈ P', Real.exp (-(γ * dY (πV (snd r.1)) z)) * Real.exp (-(γ * dY z y')))) := by
  exact sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs πV π' fst snd lg dY hd0 hdYtri hγ hγ1
    hnbr hnbrd hPP hε hC hM hb0 hb1 hS
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) (a := r) rfl y').trans (hδS _ y'))
    hH hFB hQ'B hDs hsnd hU₁s hDl hUl hU₁l

omit [Fintype Q] in
/-- **The rows of the differentiated legs at their two positions, with `δ_U S` on the short pairs,
the second point of a short pair through its block distance** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-first, l.17494-17496; the position sets
l.17457-17459 and l.17610-17614), the rows of `∂_B H_*` (spinor legs) and of the differentiated
Hölder legs as one matrix `fromRows`. PREMISES, named first: those of
`ChamberDirac.sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd`; the two positions of a
row: both the block of the site for a spinor row, both the block of the first point for a short
pair, the blocks of the first and of the second point for a long pair. CONCLUSION: every row summed
over a coarse block `y'` is at most `203 M C² ε ∑_k ∑_{z ∈ P⁺} e^{-γ d(w_k, z)} e^{-γ d(z, y')}`.
The premise on `δ_U S` is read on the short pairs only (the pair bounds of
eq:interacting-terminal-input concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short
pair, summed over the fine sites of a unit block `y'`, decays from the block of its first point;
`sum_norm_fromRows_terminalLegDeriv_apply_le` takes the block majorant over all pairs and is its
corollary. The second point of a short pair is read through the distance of the blocks only:
`d(w, w') ≤ 1` for the blocks `w`, `w'` of its two points (the short pairs at the sup distance
include pairs across diagonally adjacent blocks, which are not neighbours of the six-neighbour
relation of the insertion); `sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs` takes the
second block equal to the first or a neighbour and is its corollary. -/
theorem sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd [Finite Q] (πV : V → Y)
    (π' : κ → Y) (fst snd : Q → V) (lg : Q → Prop) {D : Q → ℝ} (dY : Y → Y → ℝ) {γ : ℝ}
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1) {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ C * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → dY (πV (fst q)) (πV (snd q)) ≤ 1)
    (hU₁s : ∀ q, ¬ lg q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hU₁l : ∀ q, lg q → ‖U₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0))
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (u : (V × s) ⊕ (Q × s)) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖fromRows (-(S * FB * H) + (b : ℂ) • (S * Q'B))
        ((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) u e‖ ≤
      203 * M * C ^ 2 * ε * ∑ k, ∑ z ∈ P',
        Real.exp (-(γ * dY (pos u k) z)) * Real.exp (-(γ * dY z y')) := by
  obtain ⟨h₁, h₂, h₃⟩ := sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd πV π' fst
    snd lg dY
    hd0 hdYtri hγ hγ1 hnbr hnbrd hPP hε hC hM hb0 hb1 hS hδS hH hFB hQ'B hDs hsnd hU₁s hDl hUl hU₁l
  have hK0 : 0 ≤ 203 * M * C ^ 2 * ε := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg C)) hε
  have hX0 : ∀ w, 0 ≤ ∑ z ∈ P', Real.exp (-(γ * dY w z)) * Real.exp (-(γ * dY z y')) :=
    fun w ↦ sum_nonneg fun z _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rcases u with a | r
  · simp only [fromRows_apply_inl, Fin.sum_univ_two, hpos₁]
    refine (h₁ a y').trans (mul_le_mul_of_nonneg_left ?_ hK0)
    linarith [hX0 (πV a.1)]
  · simp only [fromRows_apply_inr, Fin.sum_univ_two]
    by_cases hr : lg r.1
    · rw [(hposl r hr).1, (hposl r hr).2]
      exact h₃ r hr y'
    · rw [hposs r hr 0, hposs r hr 1]
      refine (h₂ r hr y').trans (mul_le_mul_of_nonneg_left ?_ hK0)
      linarith [hX0 (πV (fst r.1))]

omit [Fintype Q] in
/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 2, ruling 451): use
`sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd`.
**The rows of the differentiated legs at their two positions, with `δ_U S` on the short pairs**
(QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-leg-first, l.17494-17496; the
position sets l.17457-17459 and l.17610-17614), the rows of `∂_B H_*` (spinor legs) and of the
differentiated Hölder legs as one matrix `fromRows`. PREMISES, named first: those of
`ChamberDirac.sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs`; the two positions of a row:
both the block of the site for a spinor row, both the block of the first point for a short pair, the
blocks of the first and of the second point for a long pair. CONCLUSION: every row summed over a
coarse block `y'` is at most `203 M C² ε ∑_k ∑_{z ∈ P⁺} e^{-γ d(w_k, z)} e^{-γ d(z, y')}`. The
premise on `δ_U S` is read on the short pairs only (the pair bounds of eq:interacting-terminal-input
concern `d_X < 1`, QED3.tex 31a47c5 l.17413): the row of each short pair, summed over the fine sites
of a unit block `y'`, decays from the block of its first point;
`sum_norm_fromRows_terminalLegDeriv_apply_le` takes the block majorant over all pairs and is its
corollary. A corollary of `sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd`, which
reads the second point of a short pair through its block only. -/
theorem sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs [Finite Q] (πV : V → Y) (π' : κ → Y)
    (fst snd : Q → V) (lg : Q → Prop) {D : Q → ℝ} (dY : Y → Y → ℝ) {γ : ℝ}
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1) {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hδS : ∀ r : Q × s, ¬ lg r.1 → ∀ y', ∑ e ∈ univ.filter (fun e : V × s ↦ πV e.1 = y'),
      ‖(holderQuotient (s := s) fst snd D U * S) r e‖ ≤ C * Real.exp (-(γ * dY (πV (fst r.1)) y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hU₁s : ∀ q, ¬ lg q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hU₁l : ∀ q, lg q → ‖U₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0))
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (u : (V × s) ⊕ (Q × s)) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖fromRows (-(S * FB * H) + (b : ℂ) • (S * Q'B))
        ((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) u e‖ ≤
      203 * M * C ^ 2 * ε * ∑ k, ∑ z ∈ P',
        Real.exp (-(γ * dY (pos u k) z)) * Real.exp (-(γ * dY z y')) := by
  have hsnd' : ∀ q, ¬ lg q → dY (πV (fst q)) (πV (snd q)) ≤ 1 := fun q hq ↦ by
    rcases hsnd q hq with h | h
    · rw [h, hd0]
      exact zero_le_one
    · exact hnbrd _ _ h
  exact sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd πV π' fst snd lg dY hd0
    hdYtri hγ hγ1 hnbr hnbrd hPP hε hC hM hb0 hb1 hS hδS hH hFB hQ'B hDs hsnd' hU₁s hDl hUl hU₁l pos
    hpos₁ hposs hposl u y'

/-- PREMISES JOINTLY UNSATISFIABLE AT THE STOP (FINDING 1, ruling 446): use
`sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd`
(the satisfiable twin; `sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs`
is itself FINDING-2-marked, ruling 472).
**The rows of the differentiated legs at their two positions** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-leg-first, l.17494-17496; the position sets
l.17457-17459 and l.17610-17614), the rows of `∂_B H_*` (spinor legs) and of the differentiated
Hölder legs as one matrix `fromRows`. PREMISES, named first: those of
`ChamberDirac.sum_norm_terminalLegDeriv_apply_le_of_dist`; the two positions of a row: both the
block of the site for a spinor row, both the block of the first point for a short pair, the
blocks of the first and of the second point for a long pair. CONCLUSION: every row summed over
a coarse block `y'` is at most `203 M C² ε ∑_k ∑_{z ∈ P⁺} e^{-γ d(w_k, z)} e^{-γ d(z, y')}`. A
corollary of `sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs`, which reads `δ_U S` on the
short pairs only (the proof never reads a long row of `δ_U S`). -/
theorem sum_norm_fromRows_terminalLegDeriv_apply_le (πV : V → Y) (π' : κ → Y) (fst snd : Q → V)
    (lg : Q → Prop) {D : Q → ℝ} (dY : Y → Y → ℝ) {γ : ℝ}
    (hd0 : ∀ y, dY y y = 0) (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1) {P P' : Finset Y} (hPP : P ⊆ P')
    {ε : ℝ} (hε : 0 ≤ ε) {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {U U₁ : Q → ℂ} {S FB : Matrix (V × s) (V × s) ℂ} {H Q'B : Matrix (V × s) κ ℂ}
    (hS : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) S y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hδS : ∀ y y', blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) y y' ≤ C * Real.exp (-(γ * dY y y')))
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤
      C * Real.exp (-(γ * dY y y')))
    (hFB : ∀ z z', blockMajorant (fun a : V × s ↦ πV a.1) (fun a : V × s ↦ πV a.1) FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant (fun a : V × s ↦ πV a.1) π' Q'B z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hDs : ∀ q, ¬ lg q → 0 < D q)
    (hsnd : ∀ q, ¬ lg q → πV (snd q) = πV (fst q) ∨ nbr (πV (fst q)) (πV (snd q)))
    (hU₁s : ∀ q, ¬ lg q → ‖U₁ q‖ ≤ 4 * ε * D q * (if πV (fst q) ∈ P' then 1 else 0))
    (hDl : ∀ q, lg q → 1 ≤ D q) (hUl : ∀ q, lg q → ‖U q‖ ≤ 4 / 3)
    (hU₁l : ∀ q, lg q → ‖U₁ q‖ ≤ 4 * M * ε * D q * (if πV (snd q) ∈ P' then 1 else 0))
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) (hpos₁ : ∀ a k, pos (Sum.inl a) k = πV a.1)
    (hposs : ∀ r, ¬ lg r.1 → ∀ k, pos (Sum.inr r) k = πV (fst r.1))
    (hposl : ∀ r, lg r.1 → pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (u : (V × s) ⊕ (Q × s)) (y' : Y) :
    ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖fromRows (-(S * FB * H) + (b : ℂ) • (S * Q'B))
        ((holderQuotient (s := s) fst snd D U₁ - holderQuotient (s := s) fst snd D (0 : Q → ℂ)) *
          H + holderQuotient (s := s) fst snd D U * (-(S * FB * H) + (b : ℂ) • (S * Q'B))) u e‖ ≤
      203 * M * C ^ 2 * ε * ∑ k, ∑ z ∈ P',
        Real.exp (-(γ * dY (pos u k) z)) * Real.exp (-(γ * dY z y')) := by
  exact sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs πV π' fst snd lg dY hd0 hdYtri hγ hγ1
    hnbr hnbrd hPP hε hC hM hb0 hb1 hS
    (fun r _ y' ↦ (sum_norm_le_blockMajorant (fun r : Q × s ↦ πV (fst r.1)) (fun a : V × s ↦ πV a.1)
      (holderQuotient (s := s) fst snd D U * S) (a := r) rfl y').trans (hδS _ y'))
    hH hFB hQ'B hDs hsnd hU₁s hDl hUl hU₁l pos hpos₁ hposs hposl u y'

end ChamberDirac

/-- info:
'ChamberDirac.sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs

/-- info:
'ChamberDirac.sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs

/-- info:
'ChamberDirac.sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs

/-- info:
'ChamberDirac.sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  ChamberDirac.sum_norm_holderQuotient_terminalFieldDeriv_apply_le_of_short_shortPairs_nearSnd

/-- info:
'ChamberDirac.sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.sum_norm_terminalLegDeriv_apply_le_of_dist_shortPairs_nearSnd

/-- info:
'ChamberDirac.sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.sum_norm_fromRows_terminalLegDeriv_apply_le_shortPairs_nearSnd
