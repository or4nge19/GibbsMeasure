/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockOperator
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant
public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetHessian

/-!
# Local insertions in the terminal block operators

[TP1] Proposition 7.1 (`prop:interacting-local-insertions`), the first-derivative lines, as
estimates of block majorants (`Matrix.blockMajorant`). The fine spinors `ι` and the coarse spinors
`κ` are grouped by unit sites `Y` (`π`, `π'`); `E(y, y')` is the decay profile of the terminal
inputs (`E = e^{-γ^F d}` in [TP1]), with `E(y, y) = 1`, and a direction `B` of size
`ε = e_* |B|_∞` lives on the unit sites `P_B`.

* `sum_mul_blockMajorant_mul_le` ([TP1] (interacting-insertion-chain)): if the derivative of the
  fine operator `F_B` has block majorant at most `ε (15 [z = z'] + 8 [z ~ z'])` on `P_B`, with at
  most six neighbours and `E(z', y') ≤ e E(z, y')` across a neighbour, then
  `∑_{z, z'} E(y, z) |F_B|(z, z') E(z', y') ≤ 146 ε ∑_{z ∈ P_B} E(y, z) E(z, y')`
  (`ChamberDirac.terminalInsertionConstant_le`).
* `blockMajorant_terminalFieldDeriv_le` ([TP1] (interacting-H-first)): the derivative
  `∂_B H = -S F_B H + b S ∂_B Q'` of the blocked field `H = b S Q'` satisfies
  `|∂_B H|(y, y') ≤ 149 C² ε ∑_{z ∈ P_B} E(y, z) E(z, y')` when `|S|, |H| ≤ C E` and the
  reverse average changes by `|∂_B Q'| ≤ (9/4) ε` on the diagonal of `P_B`
  (`ChamberDirac.terminalFieldDerivativeConstant_le`).
* `blockMajorant_terminalCoarseDeriv_le` ([TP1] (interacting-coarse-first), first line): the
  derivative `∂_B D = -b (∂_B Q H + Q ∂_B H)` of the coarse operator `D = b - b Q H` satisfies
  `|∂_B D|(y, y') ≤ 226 C² ε ∑_{z ∈ P_B} E(y, z) E(z, y')` when moreover `|Q| ≤ 3/2` and
  `|∂_B Q| ≤ (9/4) ε` on the diagonal of `P_B` (`ChamberDirac.terminalCoarseDerivativeConstant_le`).

The forward and reverse block maps `Q`, `Q'` are independent, as in the complex-connection terminal
maps (`ChamberDirac.terminalFieldMaps`, `ChamberDirac.terminalCoarseMaps`); the estimates use only
their block majorants.

**Along a curve.** For a curve `s ↦ (R, Q, Q')` of fine operators and block maps (a complex
direction `B`, `s ↦ A + s B`), the terminal maps are differentiable where `det F` is a unit, with
`∂_B F = R_B + b (Q'_B Q + Q' Q_B)`, `∂_B S = -S F_B S`, `∂_B H = -S F_B H + b S ∂_B Q'` and
`∂_B D = -b (∂_B Q H + Q ∂_B H)` (the closed formulas `terminalFineMapsDeriv`,
`terminalFieldMapsDeriv`, `terminalCoarseMapsDeriv`; `hasDerivAt_terminalFineMaps`,
`hasDerivAt_terminalPropagatorMaps`, `hasDerivAt_terminalFieldMaps`,
`hasDerivAt_terminalCoarseMaps`; `HasDerivAt.matrix_mul`, `HasDerivAt.matrix_inv`). Hence
* `blockMajorant_deriv_terminalCoarseMaps_le`: `|∂_B D|(y, y') ≤ 226 C² ε ∑_{z ∈ P_B} E E`;
* `weightedSchurNorm_deriv_terminalCoarseMaps_le` ([TP1] (interacting-coarse-first), the norms):
  for `E = e^{-γ d}` and `∑_{y'} e^{-(γ/2) d(y, y')} ≤ κ`, `‖∂_B D‖_{γ/2} ≤ 226 C² κ² ε` and
  `∑_{y, y'} |∂_B D|(y, y') ≤ 226 C² κ² ε |P_B|`; [TP1]'s `C_K = 226 𝒮²`, `𝒮 = C (24/γ)³`, is
  this constant for `κ ≤ (24/γ)³`.

The inputs `|S|, |H| ≤ C E` are hypotheses on the curve's value at `t` (they are [TP1]
(interacting-terminal-input)); a weighted row norm bound on `S`, such as those of
`Model/ChamberDirac/BlockedParametrix` for the blocked chamber operator, gives block decay through
`Matrix.blockMajorant_le_of_weightedRowNorm_expWeight_le`. The mixed second
derivatives are `Model/ChamberDirac/TerminalMixed`, the leg bounds `C_H` are
`Model/ChamberDirac/TerminalLegs`, and the enlarged neighbourhood `C_K'` is
`Model/ChamberDirac/TerminalEnlarged`.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §7.1, Proposition 7.1 and its proof.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace ChamberDirac

variable {Y ι κ : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι] [Fintype κ]
  (π : ι → Y) (π' : κ → Y)

/-- **The insertion chain** ([TP1] (interacting-insertion-chain)). -/
theorem sum_mul_blockMajorant_mul_le {E : Y → Y → ℝ} (hE0 : ∀ y y', 0 ≤ E y y')
    {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P : Finset Y} {ε : ℝ}
    (hε : 0 ≤ ε) {FB : Matrix ι ι ℂ}
    (hFB : ∀ z z', blockMajorant π π FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0)) (y y' : Y) :
    ∑ z, ∑ z', E y z * blockMajorant π π FB z z' * E z' y' ≤
      146 * ε * ∑ z ∈ P, E y z * E z y' := by
  have hrow : ∀ z, ∑ z', blockMajorant π π FB z z' * E z' y' ≤
      146 * ε * (if z ∈ P then E z y' else 0) := by
    intro z
    by_cases hz : z ∈ P
    · rw [ite_eq_left hz]
      calc ∑ z', blockMajorant π π FB z z' * E z' y'
          ≤ ∑ z', ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) * E z' y' :=
            sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_right ((hFB z z').trans (by
              split_ifs <;> simp_all)) (hE0 _ _)
        _ = ε * (15 * E z y' + ∑ z' ∈ univ.filter (nbr z), 8 * E z' y') := by
            have h1 : ∑ z', ε * ((if z = z' then (15 : ℝ) else 0) +
                (if nbr z z' then 8 else 0)) * E z' y' =
                ∑ z', ε * ((if z = z' then (15 : ℝ) else 0) * E z' y') +
                  ∑ z', ε * ((if nbr z z' then (8 : ℝ) else 0) * E z' y') := by
              rw [← sum_add_distrib]
              exact sum_congr rfl fun z' _ ↦ by ring
            rw [h1, ← mul_sum, ← mul_sum, ← mul_add]
            congr 1
            congr 1
            · simp [ite_mul]
            · rw [sum_filter]
              exact sum_congr rfl fun z' _ ↦ by split_ifs <;> simp
        _ ≤ ε * (15 * E z y' + ∑ _z' ∈ univ.filter (nbr z), 8 * (Real.exp 1 * E z y')) := by
            gcongr with z' hz'
            exact hEn z z' y' (mem_filter.1 hz').2
        _ ≤ ε * (15 * E z y' + 6 * (8 * (Real.exp 1 * E z y'))) := by
            gcongr
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnbr z)
              (by have := hE0 z y'; positivity)
        _ = ε * ((15 + 8 * 6 * Real.exp 1) * E z y') := by ring
        _ ≤ ε * (146 * E z y') := by
            gcongr
            · exact hE0 z y'
            · exact terminalInsertionConstant_le
        _ = 146 * ε * E z y' := by ring
    · rw [ite_eq_right hz, mul_zero]
      refine (sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_right (hFB z z')
        (hE0 _ _)).trans (le_of_eq ?_)
      exact sum_eq_zero fun z' _ ↦ by simp [hz]
  calc ∑ z, ∑ z', E y z * blockMajorant π π FB z z' * E z' y'
      = ∑ z, E y z * ∑ z', blockMajorant π π FB z z' * E z' y' :=
        sum_congr rfl fun z _ ↦ by rw [mul_sum]; exact sum_congr rfl fun z' _ ↦ by ring
    _ ≤ ∑ z, E y z * (146 * ε * (if z ∈ P then E z y' else 0)) :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hrow z) (hE0 _ _)
    _ = 146 * ε * ∑ z ∈ P, E y z * E z y' := by
        rw [mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ P)]
        simp only [mul_ite, mul_zero]
        rw [sum_congr rfl fun z hz ↦ ite_eq_left (mem_filter.1 hz).2,
          sum_eq_zero fun z hz ↦ ite_eq_right (mem_filter.1 hz).2, add_zero, filter_mem_eq_inter,
          univ_inter]
        exact sum_congr rfl fun z _ ↦ by ring

omit [Fintype Y] [DecidableEq Y] in
/-- A diagonal term of the chain sum: `E(y, y') ≤ ∑_{z ∈ P} E(y, z) E(z, y')` for `y' ∈ P`,
when `E(z, z) = 1`. -/
theorem le_sum_mul_of_mem_right {E : Y → Y → ℝ} (hE0 : ∀ y y', 0 ≤ E y y')
    (hEd : ∀ y, E y y = 1) {P : Finset Y} {y y' : Y} (hy' : y' ∈ P) :
    E y y' ≤ ∑ z ∈ P, E y z * E z y' := by
  have h := single_le_sum (f := fun z ↦ E y z * E z y') (fun z _ ↦ mul_nonneg (hE0 _ _)
    (hE0 _ _)) hy'
  simpa [hEd] using h

omit [Fintype Y] [DecidableEq Y] in
/-- A diagonal term of the chain sum: `E(y, y') ≤ ∑_{z ∈ P} E(y, z) E(z, y')` for `y ∈ P`,
when `E(z, z) = 1`. -/
theorem le_sum_mul_of_mem_left {E : Y → Y → ℝ} (hE0 : ∀ y y', 0 ≤ E y y')
    (hEd : ∀ y, E y y = 1) {P : Finset Y} {y y' : Y} (hy : y ∈ P) :
    E y y' ≤ ∑ z ∈ P, E y z * E z y' := by
  have h := single_le_sum (f := fun z ↦ E y z * E z y') (fun z _ ↦ mul_nonneg (hE0 _ _)
    (hE0 _ _)) hy
  simpa [hEd] using h

/-- **The derivative of the blocked field** ([TP1] (interacting-H-first)): for the derivative
`∂_B H = -S F_B H + b S ∂_B Q'` of `H = b S Q'`, with `|S|, |H| ≤ C E`, the insertion `F_B` as in
`sum_mul_blockMajorant_mul_le`, `|∂_B Q'| ≤ (9/4) ε` on the diagonal of `P_B`, `0 ≤ b ≤ 1` and
`C ≥ 1`: `|∂_B H|(y, y') ≤ 149 C² ε ∑_{z ∈ P_B} E(y, z) E(z, y')`. The first factor `S` may have
rows of any type with their own blocks `π₀` ([TP1]: the Hölder quotient `δ S` of a leg). -/
theorem blockMajorant_terminalFieldDeriv_le {ι₀ : Type*} [Fintype ι₀] (π₀ : ι₀ → Y)
    {E : Y → Y → ℝ} (hE0 : ∀ y y', 0 ≤ E y y')
    (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P : Finset Y} {ε : ℝ}
    (hε : 0 ≤ ε) {C b : ℝ} (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {S : Matrix ι₀ ι ℂ} {FB : Matrix ι ι ℂ} {H Q'B : Matrix ι κ ℂ}
    (hS : ∀ y y', blockMajorant π₀ π S y y' ≤ C * E y y')
    (hH : ∀ y y', blockMajorant π π' H y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant π π FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant π π' Q'B z y' ≤ 9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (y y' : Y) :
    blockMajorant π₀ π' (-(S * FB * H) + (b : ℂ) • (S * Q'B)) y y' ≤
      149 * C ^ 2 * ε * ∑ z ∈ P, E y z * E z y' := by
  set SP := ∑ z ∈ P, E y z * E z y' with hSP
  have hSP0 : 0 ≤ SP := sum_nonneg fun z _ ↦ mul_nonneg (hE0 _ _) (hE0 _ _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  -- the propagator insertion
  have h1 : blockMajorant π₀ π' (S * FB * H) y y' ≤ C ^ 2 * (146 * ε * SP) := by
    calc blockMajorant π₀ π' (S * FB * H) y y'
        ≤ ∑ z', blockMajorant π₀ π (S * FB) y z' * blockMajorant π π' H z' y' :=
          blockMajorant_mul_le π₀ π π' _ _ y y'
      _ ≤ ∑ z', (∑ z, blockMajorant π₀ π S y z * blockMajorant π π FB z z') * (C * E z' y') :=
          sum_le_sum fun z' _ ↦ mul_le_mul (blockMajorant_mul_le π₀ π π _ _ y z') (hH z' y')
            (blockMajorant_nonneg _ _ _ _ _) (sum_nonneg fun z _ ↦ mul_nonneg
              (blockMajorant_nonneg _ _ _ _ _) (blockMajorant_nonneg _ _ _ _ _))
      _ ≤ ∑ z', (∑ z, C * E y z * blockMajorant π π FB z z') * (C * E z' y') :=
          sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_right (sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_right (hS y z) (blockMajorant_nonneg _ _ _ _ _))
            (mul_nonneg hC0 (hE0 _ _))
      _ = C ^ 2 * ∑ z, ∑ z', E y z * blockMajorant π π FB z z' * E z' y' := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun z _ ↦ ?_
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun z' _ ↦ ?_
          ring
      _ ≤ C ^ 2 * (146 * ε * SP) := mul_le_mul_of_nonneg_left
          (sum_mul_blockMajorant_mul_le π hE0 hnbr hEn hε hFB y y') (sq_nonneg C)
  -- the differentiated reverse average
  have h2 : blockMajorant π₀ π' (S * Q'B) y y' ≤ C * (9 / 4 * ε * SP) := by
    calc blockMajorant π₀ π' (S * Q'B) y y'
        ≤ ∑ z, blockMajorant π₀ π S y z * blockMajorant π π' Q'B z y' :=
          blockMajorant_mul_le π₀ π π' _ _ y y'
      _ ≤ ∑ z, C * E y z * (9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0)) :=
          sum_le_sum fun z _ ↦ mul_le_mul (hS y z) (hQ'B z y') (blockMajorant_nonneg _ _ _ _ _)
            (mul_nonneg hC0 (hE0 _ _))
      _ = C * (9 / 4 * ε) * (if y' ∈ P then E y y' else 0) := by
          rw [Finset.sum_eq_single y']
          · by_cases hy' : y' ∈ P <;> simp [hy']; ring
          · intro z _ hz
            simp [hz]
          · simp
      _ ≤ C * (9 / 4 * ε) * SP := by
          gcongr
          split_ifs with hy'
          · exact le_sum_mul_of_mem_right hE0 hEd hy'
          · exact hSP0
      _ = C * (9 / 4 * ε * SP) := by ring
  calc blockMajorant π₀ π' (-(S * FB * H) + (b : ℂ) • (S * Q'B)) y y'
      ≤ blockMajorant π₀ π' (S * FB * H) y y' + ‖(b : ℂ)‖ * blockMajorant π₀ π' (S * Q'B) y y' :=
        (blockMajorant_add_le _ _ _ _ _ _).trans (by
          rw [blockMajorant_neg]
          exact add_le_add le_rfl (blockMajorant_smul_le _ _ _ _ _ _))
    _ ≤ C ^ 2 * (146 * ε * SP) + b * (C * (9 / 4 * ε * SP)) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hb0)
    _ ≤ C ^ 2 * (146 * ε * SP) + 1 * (C * (9 / 4 * ε * SP)) := by
        gcongr
    _ = (146 * C ^ 2 + 9 / 4 * C) * ε * SP := by ring
    _ ≤ (146 * C ^ 2 + 3 * C) * ε * SP := by gcongr; linarith
    _ ≤ 149 * C ^ 2 * ε * SP := by
        gcongr
        exact terminalFieldDerivativeConstant_le hC

omit [Fintype Y] in
/-- **The derivative of the coarse operator** ([TP1] (interacting-coarse-first), first line): for
the derivative `∂_B D = -b (∂_B Q H + Q ∂_B H)` of `D = b - b Q H`, with `|H| ≤ C E`,
`|∂_B H| ≤ 149 C² ε ∑_{z ∈ P_B} E E` (`blockMajorant_terminalFieldDeriv_le`), `|Q| ≤ 3/2` and
`|∂_B Q| ≤ (9/4) ε` on the diagonal of `P_B`:
`|∂_B D|(y, y') ≤ 226 C² ε ∑_{z ∈ P_B} E(y, z) E(z, y')`. -/
theorem blockMajorant_terminalCoarseDeriv_le [Finite Y] {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y')
    (hEd : ∀ y, E y y = 1) {P : Finset Y} {ε : ℝ} (hε : 0 ≤ ε) {C b : ℝ} (hC : 1 ≤ C)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {H H' : Matrix ι κ ℂ} {Q QB : Matrix κ ι ℂ}
    (hH : ∀ y y', blockMajorant π π' H y y' ≤ C * E y y')
    (hH' : ∀ y y', blockMajorant π π' H' y y' ≤ 149 * C ^ 2 * ε * ∑ z ∈ P, E y z * E z y')
    (hQ : ∀ y z, blockMajorant π' π Q y z ≤ 3 / 2 * (if y = z then 1 else 0))
    (hQB : ∀ y z, blockMajorant π' π QB y z ≤ 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0))
    (y y' : Y) :
    blockMajorant π' π' (-((b : ℂ) • (QB * H + Q * H'))) y y' ≤
      226 * C ^ 2 * ε * ∑ z ∈ P, E y z * E z y' := by
  have := Fintype.ofFinite Y
  set SP := ∑ z ∈ P, E y z * E z y' with hSP
  have hSP0 : 0 ≤ SP := sum_nonneg fun z _ ↦ mul_nonneg (hE0 _ _) (hE0 _ _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have h1 : blockMajorant π' π' (QB * H) y y' ≤ 9 / 4 * ε * C * SP := by
    calc blockMajorant π' π' (QB * H) y y'
        ≤ ∑ z, blockMajorant π' π QB y z * blockMajorant π π' H z y' :=
          blockMajorant_mul_le π' π π' _ _ y y'
      _ ≤ ∑ z, 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0) * (C * E z y') :=
          sum_le_sum fun z _ ↦ mul_le_mul (hQB y z) (hH z y') (blockMajorant_nonneg _ _ _ _ _)
            (by positivity)
      _ = 9 / 4 * ε * C * (if y ∈ P then E y y' else 0) := by
          rw [Finset.sum_eq_single y]
          · by_cases hy : y ∈ P <;> simp [hy]; ring
          · intro z _ hz
            simp [Ne.symm hz]
          · simp
      _ ≤ 9 / 4 * ε * C * SP := by
          gcongr
          split_ifs with hy
          · exact le_sum_mul_of_mem_left hE0 hEd hy
          · exact hSP0
  have h2 : blockMajorant π' π' (Q * H') y y' ≤ 3 / 2 * (149 * C ^ 2 * ε * SP) := by
    calc blockMajorant π' π' (Q * H') y y'
        ≤ ∑ z, blockMajorant π' π Q y z * blockMajorant π π' H' z y' :=
          blockMajorant_mul_le π' π π' _ _ y y'
      _ ≤ ∑ z, 3 / 2 * (if y = z then 1 else 0) * blockMajorant π π' H' z y' :=
          sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hQ y z)
            (blockMajorant_nonneg _ _ _ _ _)
      _ = 3 / 2 * blockMajorant π π' H' y y' := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro z _ hz
            simp [Ne.symm hz]
          · simp
      _ ≤ 3 / 2 * (149 * C ^ 2 * ε * SP) := mul_le_mul_of_nonneg_left (hH' y y') (by norm_num)
  calc blockMajorant π' π' (-((b : ℂ) • (QB * H + Q * H'))) y y'
      ≤ ‖(b : ℂ)‖ * (blockMajorant π' π' (QB * H) y y' + blockMajorant π' π' (Q * H') y y') := by
        rw [blockMajorant_neg]
        exact (blockMajorant_smul_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
          (blockMajorant_add_le _ _ _ _ _ _) (norm_nonneg _))
    _ ≤ b * (9 / 4 * ε * C * SP + 3 / 2 * (149 * C ^ 2 * ε * SP)) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hb0
    _ ≤ 1 * (9 / 4 * ε * C * SP + 3 / 2 * (149 * C ^ 2 * ε * SP)) := by
        gcongr
    _ = (9 / 4 * C + 3 / 2 * (149 * C ^ 2)) * ε * SP := by ring
    _ ≤ 226 * C ^ 2 * ε * SP := by
        gcongr
        exact terminalCoarseDerivativeConstant_le hC

/-! ### Derivatives of the terminal maps along a curve -/

section Deriv

variable [DecidableEq ι] [DecidableEq κ] {R : ℂ → Matrix ι ι ℂ} {Q : ℂ → Matrix κ ι ℂ}
  {Q' : ℂ → Matrix ι κ ℂ} {R₁ : Matrix ι ι ℂ} {Q₁ : Matrix κ ι ℂ} {Q'₁ : Matrix ι κ ℂ} {t : ℂ}
  {b : ℝ}

omit [Fintype Y] [DecidableEq Y] [DecidableEq ι] [DecidableEq κ] in
variable (b) in
/-- The derivative `F_B = R_B + b (Q'_B Q + Q' Q_B)` of the fine operator `F = R + b Q' Q` in the
direction `(R_B, Q_B, Q'_B)`. -/
def terminalFineMapsDeriv (Q : Matrix κ ι ℂ) (Q' : Matrix ι κ ℂ) (R₁ : Matrix ι ι ℂ)
    (Q₁ : Matrix κ ι ℂ) (Q'₁ : Matrix ι κ ℂ) : Matrix ι ι ℂ :=
  R₁ + (b : ℂ) • (Q'₁ * Q + Q' * Q₁)

omit [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- A factor in the penalty can instead scale both averaging derivatives. The free derivative
is unchanged, so bond and averaging variations can retain their different scales. -/
theorem terminalFineMapsDeriv_mul (Q : Matrix κ ι ℂ) (Q' : Matrix ι κ ℂ)
    (R₁ : Matrix ι ι ℂ) (Q₁ : Matrix κ ι ℂ) (Q'₁ : Matrix ι κ ℂ) (b c : ℝ) :
    terminalFineMapsDeriv (c * b) Q Q' R₁ Q₁ Q'₁ =
      terminalFineMapsDeriv b Q Q' R₁ ((c : ℂ) • Q₁) ((c : ℂ) • Q'₁) := by
  simp only [terminalFineMapsDeriv, Complex.ofReal_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_add, smul_smul, mul_comm (c : ℂ)]

omit [Fintype Y] [DecidableEq Y] [DecidableEq κ] in
variable (b) in
/-- The derivative `∂_B H = -S F_B H + b S ∂_B Q'` of the blocked field `H = b S Q'`. -/
def terminalFieldMapsDeriv (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (Q' : Matrix ι κ ℂ)
    (R₁ : Matrix ι ι ℂ) (Q₁ : Matrix κ ι ℂ) (Q'₁ : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  -(terminalPropagatorMaps R Q Q' b * terminalFineMapsDeriv b Q Q' R₁ Q₁ Q'₁ *
      terminalFieldMaps R Q Q' b) + (b : ℂ) • (terminalPropagatorMaps R Q Q' b * Q'₁)

omit [Fintype Y] [DecidableEq Y] [DecidableEq κ] in
variable (b) in
/-- The derivative `∂_B D = -b (∂_B Q H + Q ∂_B H)` of the coarse operator `D = b - b Q H`. -/
def terminalCoarseMapsDeriv (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (Q' : Matrix ι κ ℂ)
    (R₁ : Matrix ι ι ℂ) (Q₁ : Matrix κ ι ℂ) (Q'₁ : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  -((b : ℂ) • (Q₁ * terminalFieldMaps R Q Q' b + Q * terminalFieldMapsDeriv b R Q Q' R₁ Q₁ Q'₁))

omit [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- The derivative of the fine operator `F = R + b Q' Q` along a curve:
`F_B = R_B + b (Q'_B Q + Q' Q_B)`. -/
theorem hasDerivAt_terminalFineMaps [Finite ι] (hR : HasDerivAt R R₁ t) (hQ : HasDerivAt Q Q₁ t)
    (hQ' : HasDerivAt Q' Q'₁ t) :
    HasDerivAt (fun s ↦ terminalFineMaps (R s) (Q s) (Q' s) b)
      (terminalFineMapsDeriv b (Q t) (Q' t) R₁ Q₁ Q'₁) t := by
  have := Fintype.ofFinite ι
  open scoped Matrix.Norms.Elementwise in
  exact hR.add ((hQ'.matrix_mul hQ).const_smul (b : ℂ))

omit [Fintype Y] [DecidableEq Y] [DecidableEq κ] in
/-- The derivative of the propagator `S = F⁻¹` along a curve: `∂_B S = -S F_B S`. -/
theorem hasDerivAt_terminalPropagatorMaps (hR : HasDerivAt R R₁ t) (hQ : HasDerivAt Q Q₁ t)
    (hQ' : HasDerivAt Q' Q'₁ t) (hF : IsUnit (terminalFineMaps (R t) (Q t) (Q' t) b).det) :
    HasDerivAt (fun s ↦ terminalPropagatorMaps (R s) (Q s) (Q' s) b)
      (-(terminalPropagatorMaps (R t) (Q t) (Q' t) b *
        terminalFineMapsDeriv b (Q t) (Q' t) R₁ Q₁ Q'₁ *
          terminalPropagatorMaps (R t) (Q t) (Q' t) b)) t :=
  (hasDerivAt_terminalFineMaps hR hQ hQ').matrix_inv hF

omit [Fintype Y] [DecidableEq Y] [DecidableEq κ] in
/-- **The derivative of the blocked field** `H = b S Q'` along a curve ([TP1] §7.1):
`∂_B H = -S F_B H + b S ∂_B Q'` (`terminalFieldMapsDeriv`). -/
theorem hasDerivAt_terminalFieldMaps (hR : HasDerivAt R R₁ t) (hQ : HasDerivAt Q Q₁ t)
    (hQ' : HasDerivAt Q' Q'₁ t) (hF : IsUnit (terminalFineMaps (R t) (Q t) (Q' t) b).det) :
    HasDerivAt (fun s ↦ terminalFieldMaps (R s) (Q s) (Q' s) b)
      (terminalFieldMapsDeriv b (R t) (Q t) (Q' t) R₁ Q₁ Q'₁) t := by
  have e : terminalFieldMapsDeriv b (R t) (Q t) (Q' t) R₁ Q₁ Q'₁ =
      (b : ℂ) • (-(terminalPropagatorMaps (R t) (Q t) (Q' t) b *
        terminalFineMapsDeriv b (Q t) (Q' t) R₁ Q₁ Q'₁ *
          terminalPropagatorMaps (R t) (Q t) (Q' t) b) * Q' t +
        terminalPropagatorMaps (R t) (Q t) (Q' t) b * Q'₁) := by
    simp only [terminalFieldMapsDeriv, terminalFieldMaps, Matrix.mul_smul, smul_add,
      Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
  rw [e]
  open scoped Matrix.Norms.Elementwise in
  exact ((hasDerivAt_terminalPropagatorMaps hR hQ hQ' hF).matrix_mul hQ').const_smul (b : ℂ)

omit [Fintype Y] [DecidableEq Y] in
/-- **The derivative of the coarse operator** `D = b - b Q H` along a curve ([TP1] §7.1):
`∂_B D = -b (∂_B Q H + Q ∂_B H)` (`terminalCoarseMapsDeriv`). -/
theorem hasDerivAt_terminalCoarseMaps (hR : HasDerivAt R R₁ t) (hQ : HasDerivAt Q Q₁ t)
    (hQ' : HasDerivAt Q' Q'₁ t) (hF : IsUnit (terminalFineMaps (R t) (Q t) (Q' t) b).det) :
    HasDerivAt (fun s ↦ terminalCoarseMaps (R s) (Q s) (Q' s) b)
      (terminalCoarseMapsDeriv b (R t) (Q t) (Q' t) R₁ Q₁ Q'₁) t := by
  open scoped Matrix.Norms.Elementwise in
  exact ((hQ.matrix_mul (hasDerivAt_terminalFieldMaps hR hQ hQ' hF)).const_smul
    (b : ℂ)).const_sub ((b : ℂ) • (1 : Matrix κ κ ℂ))

/-- **[TP1] Proposition 7.1, the first coarse derivative**: along a curve `s ↦ (R, Q, Q')` of
fine operators and block maps with derivatives `(R_B, Q_B, Q'_B)` at `t` and `det F(t)` a unit,
if the terminal inputs satisfy `|S|, |H| ≤ C E` at `t`, the derivative
`F_B = R_B + b (Q'_B Q + Q' Q_B)` of the fine operator has majorant at most
`ε (15 [z = z'] + 8 [z ~ z'])` on `P_B` (at most six neighbours, `E(z', y') ≤ e E(z, y')`), and
`|Q| ≤ 3/2`, `|Q_B|, |Q'_B| ≤ (9/4) ε` on the diagonal of `P_B`, then the derivative of the coarse
operator satisfies `|∂_B D|(y, y') ≤ 226 C² ε ∑_{z ∈ P_B} E(y, z) E(z, y')`. -/
theorem blockMajorant_deriv_terminalCoarseMaps_le (hR : HasDerivAt R R₁ t)
    (hQ : HasDerivAt Q Q₁ t) (hQ' : HasDerivAt Q' Q'₁ t)
    (hF : IsUnit (terminalFineMaps (R t) (Q t) (Q' t) b).det) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P : Finset Y} {ε : ℝ}
    (hε : 0 ≤ ε) {C : ℝ} (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hS : ∀ y y', blockMajorant π π (terminalPropagatorMaps (R t) (Q t) (Q' t) b) y y' ≤
      C * E y y')
    (hH : ∀ y y', blockMajorant π π' (terminalFieldMaps (R t) (Q t) (Q' t) b) y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant π π (terminalFineMapsDeriv b (Q t) (Q' t) R₁ Q₁ Q'₁) z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQt : ∀ y z, blockMajorant π' π (Q t) y z ≤ 3 / 2 * (if y = z then 1 else 0))
    (hQ₁ : ∀ y z, blockMajorant π' π Q₁ y z ≤ 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0))
    (hQ'₁ : ∀ z y', blockMajorant π π' Q'₁ z y' ≤ 9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (y y' : Y) :
    blockMajorant π' π' (deriv (fun s ↦ terminalCoarseMaps (R s) (Q s) (Q' s) b) t) y y' ≤
      226 * C ^ 2 * ε * ∑ z ∈ P, E y z * E z y' := by
  have hd : deriv (fun s ↦ terminalCoarseMaps (R s) (Q s) (Q' s) b) t =
      terminalCoarseMapsDeriv b (R t) (Q t) (Q' t) R₁ Q₁ Q'₁ := by
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivAt_terminalCoarseMaps hR hQ hQ' hF).deriv
  rw [hd]
  exact blockMajorant_terminalCoarseDeriv_le π π' hE0 hEd hε hC hb0 hb1 hH
    (blockMajorant_terminalFieldDeriv_le π π' π hE0 hEd hnbr hEn hε hC hb0 hb1 hS hH hFB hQ'₁) hQt
    hQ₁ y y'

/-- **[TP1] (interacting-coarse-first), the norms**: in the setting of
`blockMajorant_deriv_terminalCoarseMaps_le` with `E = e^{-γ d}`, `d ≥ 0` symmetric with the
triangle inequality and `∑_{y'} e^{-(γ/2) d(y, y')} ≤ κ`, the derivative of the coarse operator
has `‖∂_B D‖_{γ/2} ≤ 226 C² κ² ε` (the block majorant in the Schur norm weighted by `e^{(γ/2) d}`)
and `∑_{y, y'} |∂_B D|(y, y') ≤ 226 C² κ² ε |P_B|`. In [TP1], `κ ≤ (24/γ)³` and
`226 C² κ² ≤ C_K = 226 𝒮²`, `𝒮 = C (24/γ)³`. -/
theorem weightedSchurNorm_deriv_terminalCoarseMaps_le (hR : HasDerivAt R R₁ t)
    (hQ : HasDerivAt Q Q₁ t) (hQ' : HasDerivAt Q' Q'₁ t)
    (hF : IsUnit (terminalFineMaps (R t) (Q t) (Q' t) b).det) {d : Y → Y → ℝ}
    (hd0 : ∀ y y', 0 ≤ d y y') (hdd : ∀ y, d y y = 0) (hsymm : ∀ y y', d y y' = d y' y)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {γ κ : ℝ} (hγ : 0 ≤ γ)
    (hκ : ∀ y, ∑ y', Real.exp (-(γ / 2 * d y y')) ≤ κ) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → Real.exp (-(γ * d z' y')) ≤ Real.exp 1 * Real.exp (-(γ * d z y')))
    {P : Finset Y} {ε : ℝ} (hε : 0 ≤ ε) {C : ℝ} (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hS : ∀ y y', blockMajorant π π (terminalPropagatorMaps (R t) (Q t) (Q' t) b) y y' ≤
      C * Real.exp (-(γ * d y y')))
    (hH : ∀ y y', blockMajorant π π' (terminalFieldMaps (R t) (Q t) (Q' t) b) y y' ≤
      C * Real.exp (-(γ * d y y')))
    (hFB : ∀ z z', blockMajorant π π (terminalFineMapsDeriv b (Q t) (Q' t) R₁ Q₁ Q'₁) z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQt : ∀ y z, blockMajorant π' π (Q t) y z ≤ 3 / 2 * (if y = z then 1 else 0))
    (hQ₁ : ∀ y z, blockMajorant π' π Q₁ y z ≤ 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0))
    (hQ'₁ : ∀ z y', blockMajorant π π' Q'₁ z y' ≤ 9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0)) :
    (weightedSchurNorm (expWeight (γ / 2) d)
        (of (blockMajorant π' π' (deriv (fun s ↦ terminalCoarseMaps (R s) (Q s) (Q' s) b) t))) :
          ℝ) ≤ 226 * C ^ 2 * κ ^ 2 * ε ∧
      ∑ y, ∑ y', blockMajorant π' π' (deriv (fun s ↦ terminalCoarseMaps (R s) (Q s) (Q' s) b) t)
        y y' ≤ 226 * C ^ 2 * κ ^ 2 * ε * #P := by
  have hpt := blockMajorant_deriv_terminalCoarseMaps_le π π' hR hQ hQ' hF
    (E := fun y y' ↦ Real.exp (-(γ * d y y'))) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun y ↦ by simp [hdd]) hnbr hEn hε hC hb0 hb1 hS hH hFB hQt hQ₁ hQ'₁
  have hK : 0 ≤ 226 * C ^ 2 * ε := by positivity
  have hκ' : ∀ y', ∑ y, Real.exp (-(γ / 2 * d y y')) ≤ κ := fun y' ↦ by
    simpa only [hsymm _ y'] using hκ y'
  constructor
  · have h := weightedSchurNorm_expWeight_le_of_le_chain
      (O := of (blockMajorant π' π' (deriv (fun s ↦ terminalCoarseMaps (R s) (Q s) (Q' s) b) t)))
      hsymm htri hγ hK hκ (fun y y' ↦ blockMajorant_nonneg _ _ _ _ _) (fun y y' ↦ hpt y y')
    linarith
  · have h := sum_sum_le_of_le_chain hd0 hγ hK hκ hκ' (fun y y' ↦ hpt y y')
    linarith

end Deriv

end ChamberDirac
