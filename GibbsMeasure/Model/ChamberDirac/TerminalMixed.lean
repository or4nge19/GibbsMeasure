/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalInsertion

/-!
# Mixed local insertions in the terminal block operators

[TP1] Proposition 7.1 (`prop:interacting-local-insertions`), the mixed lines, as estimates of
block majorants (`Matrix.blockMajorant`), in the setting of
`Model/ChamberDirac/TerminalInsertion`: two directions `B`, `B'` of sizes `ε`, `ε'` living on the
unit sites `P`, `P'`. The exponential chains are the products `E 1_P E 1_{P'} E` of the real
matrices `E` and `1_P = diag(z ∈ P)` (`chain_apply`, `chain₂_apply`).

* `mul_blockMajorant_mul_apply_le`, `mul_blockMajorant_mul_blockMajorant_mul_apply_le`: the
  insertion chains `E |F_B| E ≤ 146 ε E 1_P E` and
  `E |F_B| E |F_{B'}| E ≤ 146² ε ε' E 1_P E 1_{P'} E` entrywise
  (`ChamberDirac.sum_mul_blockMajorant_mul_le`).
* `blockMajorant_terminalFieldMixedDeriv_le`: the expression
  `S F_B S F_{B'} H + S F_{B'} S F_B H - b S F_B S ∂_{B'}Q' - b S F_{B'} S ∂_B Q'` has block
  majorant at most
  `21645 C³ ε ε' ∑_{z ∈ P, z' ∈ P'} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`.
* `blockMajorant_terminalCoarseMixedDeriv_le`: the expression
  `-b (∂_B Q ∂_{B'} H + ∂_{B'} Q ∂_B H + Q ∂_B ∂_{B'} H)` has block majorant at most `C_H² ε ε'`
  times the same chains, `C_H = 203 M C²` (`ChamberDirac.terminalCoarseMixedConstant_le`).

**Two-parameter families.** For `(s, s') ↦ (R, Q, Q')` with first derivatives `(R_B, Q_B, Q'_B)`
in `s` at `s = 0` for every `s'`, derivatives `(R_{B'}, Q_{B'}, Q'_{B'})` in `s'` at `0`, and
derivatives in `s'` of `F_B` and `Q'_B`, the mixed derivatives of the blocked field and of the
coarse operator are computed (`hasDerivAt_deriv_terminalFieldMaps`,
`hasDerivAt_deriv_terminalCoarseMaps`; invertibility persists near the point,
`eventually_isUnit_det_terminalFineMaps`). When the mixed derivatives of `F` and of the block maps
vanish ([TP1]: for directions separated by `M + 2` every entry is the exponential of a phase
supported in a unit block, an external bond or a box of diameter `M`), these are the expressions
above, so

* `blockMajorant_deriv_deriv_terminalFieldMaps_le`: `|∂_{B'} ∂_B H| ≤ 21645 C³ ε ε' ∑ (⋯)`;
* `blockMajorant_deriv_deriv_terminalCoarseMaps_le` ([TP1] (interacting-coarse-mixed)):
  `|∂_{B'} ∂_B D| ≤ C_H² ε ε' ∑ (⋯)`.

The vanishing of the mixed derivatives is a hypothesis on the family. The first factor `S` of the
mixed field derivative may be any `S₀` with `|S₀| ≤ C E` (the Hölder quotient `δ_U S`); the leg
bounds are in `Model/ChamberDirac/TerminalLegs`.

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

/-! ### Exponential chains as matrix products -/

section Chain

variable {E : Y → Y → ℝ}

/-- The indicator `1_P` of a set of unit sites as a diagonal matrix. -/
def siteIndicator (P : Finset Y) : Matrix Y Y ℝ :=
  diagonal fun z ↦ if z ∈ P then 1 else 0

omit [Fintype Y] in
theorem siteIndicator_nonneg (P : Finset Y) (y y' : Y) : 0 ≤ siteIndicator P y y' := by
  rw [siteIndicator, diagonal_apply]
  split_ifs <;> norm_num

theorem mul_siteIndicator_apply {Z : Type*} (X : Matrix Z Y ℝ) (P : Finset Y) (y : Z)
    (y' : Y) : (X * siteIndicator P) y y' = X y y' * if y' ∈ P then 1 else 0 := by
  rw [siteIndicator, mul_diagonal]

omit [Fintype Y] in
theorem siteIndicator_apply (P : Finset Y) (z y' : Y) :
    siteIndicator P z y' = if z = y' ∧ y' ∈ P then 1 else 0 := by
  rw [siteIndicator, diagonal_apply]
  by_cases h : z = y'
  · subst h
    simp
  · simp [h]

/-- `X 1_P ≤ X 1_P E` entrywise for `X ≥ 0`, `E ≥ 0` and `E(z, z) = 1`. -/
theorem mul_siteIndicator_apply_le_mul_apply (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1)
    {X : Matrix Y Y ℝ} (hX : ∀ i j, 0 ≤ X i j) (P : Finset Y) (y y' : Y) :
    (X * siteIndicator P) y y' ≤ (X * siteIndicator P * of E) y y' := by
  have h := single_le_sum (f := fun j ↦ (X * siteIndicator P) y j * (of E : Matrix Y Y ℝ) j y')
    (fun j _ ↦ mul_nonneg (mul_apply_nonneg hX (siteIndicator_nonneg P) y j) (hE0 _ _))
    (mem_univ y')
  rw [of_apply, hEd, mul_one] at h
  rwa [Matrix.mul_apply]

/-- `(E 1_P E)(y, y') = ∑_{z ∈ P} E(y, z) E(z, y')`. -/
theorem chain_apply (P : Finset Y) (y y' : Y) :
    (of E * siteIndicator P * of E) y y' = ∑ z ∈ P, E y z * E z y' := by
  rw [Matrix.mul_apply]
  simp only [siteIndicator, mul_diagonal, of_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- `(E 1_P E 1_{P'} E)(y, y') = ∑_{z ∈ P, z' ∈ P'} E(y, z) E(z, z') E(z', y')`. -/
theorem chain₂_apply (P P' : Finset Y) (y y' : Y) :
    (of E * siteIndicator P * of E * siteIndicator P' * of E) y y' =
      ∑ z ∈ P, ∑ z' ∈ P', E y z * E z z' * E z' y' := by
  rw [Matrix.mul_apply]
  calc ∑ j, (of E * siteIndicator P * of E * siteIndicator P') y j * of E j y'
      = ∑ j, (∑ z ∈ P, E y z * E z j) * (if j ∈ P' then 1 else 0) * E j y' :=
        sum_congr rfl fun j _ ↦ by rw [mul_siteIndicator_apply, chain_apply, of_apply]
    _ = ∑ z' ∈ P', ∑ z ∈ P, E y z * E z z' * E z' y' := by
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        simp only [sum_mul]
    _ = _ := sum_comm

end Chain

/-! ### The mixed bounds -/

section Mixed

variable {E : Y → Y → ℝ}

/-- **The insertion chain as a matrix inequality**: `E |F_B| E ≤ 146 ε E 1_P E` entrywise. -/
theorem mul_blockMajorant_mul_apply_le (hE0 : ∀ y y', 0 ≤ E y y')
    {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P : Finset Y} {ε : ℝ}
    (hε : 0 ≤ ε) {FB : Matrix ι ι ℂ}
    (hFB : ∀ z z', blockMajorant π π FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0)) (y y' : Y) :
    (of E * of (blockMajorant π π FB) * of E) y y' ≤
      146 * ε * (of E * siteIndicator P * of E) y y' := by
  rw [chain_apply]
  refine le_of_eq_of_le ?_ (sum_mul_blockMajorant_mul_le π hE0 hnbr hEn hε hFB y y')
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, of_apply, sum_mul]
  exact sum_comm


/-- **The double insertion chain**:
`E |F_B| E |F_{B'}| E ≤ 146 ε · 146 ε' E 1_P E 1_{P'} E` entrywise. -/
theorem mul_blockMajorant_mul_blockMajorant_mul_apply_le (hE0 : ∀ y y', 0 ≤ E y y')
    {nbr : Y → Y → Prop} [DecidableRel nbr] (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' : Finset Y} {ε ε' : ℝ}
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {FB FB' : Matrix ι ι ℂ}
    (hFB : ∀ z z', blockMajorant π π FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant π π FB' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0)) (y y' : Y) :
    (of E * of (blockMajorant π π FB) * of E * of (blockMajorant π π FB') * of E) y y' ≤
      146 * ε * (146 * ε') *
        (of E * siteIndicator P * of E * siteIndicator P' * of E) y y' := by
  have hM0 : ∀ (A : Matrix ι ι ℂ) i j, 0 ≤ (of (blockMajorant π π A) : Matrix Y Y ℝ) i j :=
    fun A i j ↦ blockMajorant_nonneg _ _ _ _ _
  have hI0 := siteIndicator_nonneg (Y := Y)
  have hEI0 : ∀ (Q : Finset Y) i j, 0 ≤ (of E * siteIndicator Q * of E) i j := fun Q ↦
    mul_apply_nonneg (mul_apply_nonneg hE0 (hI0 Q)) hE0
  have h1 : ∀ i j, (of E * of (blockMajorant π π FB) * of E) i j ≤
      ((146 * ε) • (of E * siteIndicator P * of E)) i j := fun i j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_blockMajorant_mul_apply_le π hE0 hnbr hEn hε hFB i j
  have h1' : ∀ i j, (of E * of (blockMajorant π π FB') * of E) i j ≤
      ((146 * ε') • (of E * siteIndicator P' * of E)) i j := fun i j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_blockMajorant_mul_apply_le π hE0 hnbr hEn hε' hFB' i j
  have hc0 : 0 ≤ 146 * ε := by positivity
  have hc0' : 0 ≤ 146 * ε' := by positivity
  have h2 := mul_apply_le_mul_apply (mul_apply_le_mul_apply h1 (fun _ _ ↦ le_rfl) (hM0 FB')
    (fun i j ↦ by rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hc0 (hEI0 P i j)))
    (fun _ _ ↦ le_rfl) hE0 (mul_apply_nonneg (fun i j ↦ by
      rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hc0 (hEI0 P i j)) (hM0 FB')) y y'
  have h3 := mul_apply_le_mul_apply (A := of E * siteIndicator P)
    (A' := of E * siteIndicator P) (fun _ _ ↦ le_rfl) h1'
    (fun i j ↦ mul_apply_nonneg (mul_apply_nonneg hE0 (hM0 FB')) hE0 i j)
    (mul_apply_nonneg hE0 (hI0 P)) y y'
  refine h2.trans ?_
  calc (((146 * ε) • (of E * siteIndicator P * of E)) * of (blockMajorant π π FB') * of E) y y'
      = (146 * ε) * (of E * siteIndicator P * (of E * of (blockMajorant π π FB') * of E)) y y' := by
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        simp only [Matrix.mul_assoc]
    _ ≤ (146 * ε) *
          (of E * siteIndicator P * ((146 * ε') • (of E * siteIndicator P' * of E))) y y' :=
        mul_le_mul_of_nonneg_left h3 hc0
    _ = _ := by
        rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        simp only [Matrix.mul_assoc]
        ring

/-- **The mixed derivative of the blocked field** ([TP1] proof of Proposition 7.1): when the mixed
derivatives of the fine operator and of the reverse average vanish,
`∂_B ∂_{B'} H = S F_B S F_{B'} H + S F_{B'} S F_B H - b S F_B S ∂_{B'} Q' - b S F_{B'} S ∂_B Q'`;
with `|S|, |H| ≤ C E` and the first factor `S` replaced by any `S₀` with `|S₀| ≤ C E` from rows
grouped by `π₀` (the Hölder quotient `δ_U S` on short pairs), the insertions `F_B`, `F_{B'}` as in
`sum_mul_blockMajorant_mul_le` on `P`, `P'`, `|∂_B Q'| ≤ (9/4) ε`, `|∂_{B'} Q'| ≤ (9/4) ε'` on the
diagonals of `P`, `P'`, `0 ≤ b ≤ 1` and `C ≥ 1`, its block majorant is at most
`21645 C³ ε ε' ∑_{z ∈ P, z' ∈ P'} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`. -/
theorem blockMajorant_terminalFieldMixedDeriv_le {ι₀ : Type*} [Fintype ι₀] (π₀ : ι₀ → Y)
    (hE0 : ∀ y y', 0 ≤ E y y')
    (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' : Finset Y} {ε ε' : ℝ}
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C b : ℝ} (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {S₀ : Matrix ι₀ ι ℂ} {S FB FB' : Matrix ι ι ℂ} {H Q'B Q'B' : Matrix ι κ ℂ}
    (hS₀ : ∀ y y', blockMajorant π₀ π S₀ y y' ≤ C * E y y')
    (hS : ∀ y y', blockMajorant π π S y y' ≤ C * E y y')
    (hH : ∀ y y', blockMajorant π π' H y y' ≤ C * E y y')
    (hFB : ∀ z z', blockMajorant π π FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant π π FB' z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant π π' Q'B z y' ≤ 9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant π π' Q'B' z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0)) (y y' : Y) :
    blockMajorant π₀ π' (S₀ * FB * S * FB' * H + S₀ * FB' * S * FB * H -
        (b : ℂ) • (S₀ * FB * S * Q'B') - (b : ℂ) • (S₀ * FB' * S * Q'B)) y y' ≤
      21645 * C ^ 3 * ε * ε' * ∑ z ∈ P, ∑ z' ∈ P',
        (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hM0 : ∀ (A : Matrix ι ι ℂ) i j, 0 ≤ (of (blockMajorant π π A) : Matrix Y Y ℝ) i j :=
    fun A i j ↦ blockMajorant_nonneg _ _ _ _ _
  have hCE0 : ∀ i j, 0 ≤ (C • (of E : Matrix Y Y ℝ)) i j := fun i j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, of_apply]; exact mul_nonneg hC0 (hE0 i j)
  have hS' : ∀ i j, blockMajorant π π S i j ≤ (C • (of E : Matrix Y Y ℝ)) i j := fun i j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, of_apply]; exact hS i j
  have hS₀' : ∀ i j, blockMajorant π₀ π S₀ i j ≤ (C • (of E : Matrix Y Y ℝ)) i j := fun i j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, of_apply]; exact hS₀ i j
  have hH' : ∀ i j, blockMajorant π π' H i j ≤ (C • (of E : Matrix Y Y ℝ)) i j := fun i j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, of_apply]; exact hH i j
  have hrefl : ∀ (A : Matrix ι ι ℂ) i j, blockMajorant π π A i j ≤
      (of (blockMajorant π π A) : Matrix Y Y ℝ) i j := fun _ _ _ ↦ le_rfl
  set c₁ := (of E * siteIndicator P * of E * siteIndicator P' * of E) y y' with hc₁
  set c₂ := (of E * siteIndicator P' * of E * siteIndicator P * of E) y y' with hc₂
  have hc₁0 : 0 ≤ c₁ := mul_apply_nonneg (mul_apply_nonneg (mul_apply_nonneg (mul_apply_nonneg
    hE0 (siteIndicator_nonneg P)) hE0) (siteIndicator_nonneg P'))
    hE0 y y'
  have hc₂0 : 0 ≤ c₂ := mul_apply_nonneg (mul_apply_nonneg (mul_apply_nonneg (mul_apply_nonneg
    hE0 (siteIndicator_nonneg P')) hE0) (siteIndicator_nonneg P))
    hE0 y y'
  -- the doubly inserted terms
  have key : ∀ (F₁ F₂ : Matrix ι ι ℂ) (Q₁ Q₂ : Finset Y) (e₁ e₂ : ℝ), 0 ≤ e₁ → 0 ≤ e₂ →
      (∀ z z', blockMajorant π π F₁ z z' ≤
        e₁ * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ Q₁ ∧ z' ∈ Q₁ then 1 else 0)) →
      (∀ z z', blockMajorant π π F₂ z z' ≤
        e₂ * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ Q₂ ∧ z' ∈ Q₂ then 1 else 0)) →
      blockMajorant π₀ π' (S₀ * F₁ * S * F₂ * H) y y' ≤
        C ^ 3 * (146 * e₁ * (146 * e₂) *
          (of E * siteIndicator Q₁ * of E * siteIndicator Q₂ * of E) y y') := by
    intro F₁ F₂ Q₁ Q₂ e₁ e₂ he₁ he₂ hF₁ hF₂
    have ha := blockMajorant_mul_le_of_le π₀ π π hS₀' (hrefl F₁) hCE0
    have hb := blockMajorant_mul_le_of_le π₀ π π ha hS' (mul_apply_nonneg hCE0 (hM0 F₁))
    have hc := blockMajorant_mul_le_of_le π₀ π π hb (hrefl F₂)
      (mul_apply_nonneg (mul_apply_nonneg hCE0 (hM0 F₁)) hCE0)
    have hd := blockMajorant_mul_le_of_le π₀ π π' hc hH'
      (mul_apply_nonneg (mul_apply_nonneg (mul_apply_nonneg hCE0 (hM0 F₁)) hCE0) (hM0 F₂)) y y'
    refine hd.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
      (mul_blockMajorant_mul_blockMajorant_mul_apply_le π hE0 hnbr hEn he₁ he₂ hF₁ hF₂ y y')
      (by positivity)))
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  -- the terms with one differentiated reverse average
  have key₃ : ∀ (F₁ : Matrix ι ι ℂ) (Q'₂ : Matrix ι κ ℂ) (Q₁ Q₂ : Finset Y) (e₁ e₂ : ℝ),
      0 ≤ e₁ → 0 ≤ e₂ →
      (∀ z z', blockMajorant π π F₁ z z' ≤
        e₁ * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ Q₁ ∧ z' ∈ Q₁ then 1 else 0)) →
      (∀ z y', blockMajorant π π' Q'₂ z y' ≤ 9 / 4 * e₂ * (if z = y' ∧ y' ∈ Q₂ then 1 else 0)) →
      blockMajorant π₀ π' (S₀ * F₁ * S * Q'₂) y y' ≤
        C ^ 2 * (146 * e₁ * (9 / 4 * e₂)) *
          (of E * siteIndicator Q₁ * of E * siteIndicator Q₂ * of E) y y' := by
    intro F₁ Q'₂ Q₁ Q₂ e₁ e₂ he₁ he₂ hF₁ hQ₂
    have hQ₂' : ∀ i j, blockMajorant π π' Q'₂ i j ≤ ((9 / 4 * e₂) • siteIndicator Q₂) i j :=
      fun i j ↦ by rw [Matrix.smul_apply, smul_eq_mul, siteIndicator_apply]; exact hQ₂ i j
    have ha := blockMajorant_mul_le_of_le π₀ π π hS₀' (hrefl F₁) hCE0
    have hb := blockMajorant_mul_le_of_le π₀ π π ha hS' (mul_apply_nonneg hCE0 (hM0 F₁))
    have hd := blockMajorant_mul_le_of_le π₀ π π' hb hQ₂'
      (mul_apply_nonneg (mul_apply_nonneg hCE0 (hM0 F₁)) hCE0) y y'
    have he : (C • (of E : Matrix Y Y ℝ) * of (blockMajorant π π F₁) * C • of E *
        (9 / 4 * e₂) • siteIndicator Q₂) y y' =
        C ^ 2 * (9 / 4 * e₂) *
          (of E * of (blockMajorant π π F₁) * of E * siteIndicator Q₂) y y' := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]
      ring
    have h1 : ∀ i j, (of E * of (blockMajorant π π F₁) * of E) i j ≤
        ((146 * e₁) • (of E * siteIndicator Q₁ * of E)) i j := fun i j ↦ by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_blockMajorant_mul_apply_le π hE0 hnbr hEn he₁ hF₁ i j
    have h2 := mul_apply_le_mul_apply h1 (fun _ _ ↦ le_rfl) (siteIndicator_nonneg Q₂)
      (fun i j ↦ by
        rw [Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg (by positivity) (mul_apply_nonneg (mul_apply_nonneg hE0
          (siteIndicator_nonneg Q₁)) hE0 i j)) y y'
    have h3 := mul_siteIndicator_apply_le_mul_apply hE0 hEd
      (X := of E * siteIndicator Q₁ * of E) (mul_apply_nonneg (mul_apply_nonneg hE0
        (siteIndicator_nonneg Q₁)) hE0) Q₂ y y'
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h2
    calc blockMajorant π₀ π' (S₀ * F₁ * S * Q'₂) y y'
        ≤ C ^ 2 * (9 / 4 * e₂) *
            (of E * of (blockMajorant π π F₁) * of E * siteIndicator Q₂) y y' := hd.trans he.le
      _ ≤ C ^ 2 * (9 / 4 * e₂) *
            (146 * e₁ * (of E * siteIndicator Q₁ * of E * siteIndicator Q₂ * of E) y y') :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
            (by positivity)
      _ = _ := by ring
  have h1 := key FB FB' P P' ε ε' hε hε' hFB hFB'
  have h2 := key FB' FB P' P ε' ε hε' hε hFB' hFB
  have h3 := key₃ FB Q'B' P P' ε ε' hε hε' hFB hQ'B'
  have h4 := key₃ FB' Q'B P' P ε' ε hε' hε hFB' hQ'B
  have hsum : ∑ z ∈ P, ∑ z' ∈ P', (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') =
      c₁ + c₂ := by
    rw [hc₁, hc₂, chain₂_apply, chain₂_apply, sum_comm (s := P') (t := P), ← sum_add_distrib]
    exact sum_congr rfl fun z _ ↦ by rw [← sum_add_distrib]
  rw [hsum]
  have hbn : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
  have hT3 := (blockMajorant_smul_le π₀ π' (b : ℂ) (S₀ * FB * S * Q'B') y y').trans
    (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  have hT4 := (blockMajorant_smul_le π₀ π' (b : ℂ) (S₀ * FB' * S * Q'B) y y').trans
    (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
  rw [hbn] at hT3 hT4
  have hsub := (blockMajorant_sub_le π₀ π' (S₀ * FB * S * FB' * H + S₀ * FB' * S * FB * H -
      (b : ℂ) • (S₀ * FB * S * Q'B')) ((b : ℂ) • (S₀ * FB' * S * Q'B)) y y').trans
    (add_le_add ((blockMajorant_sub_le π₀ π' (S₀ * FB * S * FB' * H + S₀ * FB' * S * FB * H)
      ((b : ℂ) • (S₀ * FB * S * Q'B')) y y').trans (add_le_add
        (blockMajorant_add_le π₀ π' (S₀ * FB * S * FB' * H) (S₀ * FB' * S * FB * H) y y') le_rfl))
      le_rfl)
  refine hsub.trans ?_
  rw [← hc₁] at h1 h3 hT3
  rw [← hc₂] at h2 h4 hT4
  clear_value c₁ c₂
  clear hsub hsum key key₃
  have hCC : C ^ 2 ≤ C ^ 3 := by
    calc C ^ 2 = C ^ 2 * 1 := by ring
      _ ≤ C ^ 2 * C := mul_le_mul_of_nonneg_left hC (sq_nonneg C)
      _ = C ^ 3 := by ring
  have hεε : 0 ≤ ε * ε' := mul_nonneg hε hε'
  have hb3 : b * (C ^ 2 * (146 * ε * (9 / 4 * ε')) * c₁) ≤ 657 / 2 * C ^ 3 * (ε * ε') * c₁ := by
    have : C ^ 2 * (146 * ε * (9 / 4 * ε')) * c₁ ≤ 657 / 2 * C ^ 3 * (ε * ε') * c₁ := by
      have e : C ^ 2 * (146 * ε * (9 / 4 * ε')) * c₁ = 657 / 2 * C ^ 2 * (ε * ε') * c₁ := by ring
      rw [e]
      gcongr
    calc b * (C ^ 2 * (146 * ε * (9 / 4 * ε')) * c₁)
        ≤ 1 * (C ^ 2 * (146 * ε * (9 / 4 * ε')) * c₁) :=
          mul_le_mul_of_nonneg_right hb1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact this
  have hb4 : b * (C ^ 2 * (146 * ε' * (9 / 4 * ε)) * c₂) ≤ 657 / 2 * C ^ 3 * (ε * ε') * c₂ := by
    have : C ^ 2 * (146 * ε' * (9 / 4 * ε)) * c₂ ≤ 657 / 2 * C ^ 3 * (ε * ε') * c₂ := by
      have e : C ^ 2 * (146 * ε' * (9 / 4 * ε)) * c₂ = 657 / 2 * C ^ 2 * (ε * ε') * c₂ := by ring
      rw [e]
      gcongr
    calc b * (C ^ 2 * (146 * ε' * (9 / 4 * ε)) * c₂)
        ≤ 1 * (C ^ 2 * (146 * ε' * (9 / 4 * ε)) * c₂) :=
          mul_le_mul_of_nonneg_right hb1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact this
  have e1 : C ^ 3 * (146 * ε * (146 * ε') * c₁) = 21316 * C ^ 3 * (ε * ε') * c₁ := by ring
  have e2 : C ^ 3 * (146 * ε' * (146 * ε) * c₂) = 21316 * C ^ 3 * (ε * ε') * c₂ := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hC3 : 0 ≤ C ^ 3 := by positivity
  nlinarith [mul_nonneg (mul_nonneg hC3 hεε) hc₁0, mul_nonneg (mul_nonneg hC3 hεε) hc₂0]

omit [Fintype Y] [DecidableEq Y] in
/-- A one-link chain from a site of `P` is a term of the two-link chains through `P`, `P'`. -/
theorem sum_mul_le_sum_sum_of_mem_left (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1)
    {P P' : Finset Y} {y : Y} (hy : y ∈ P) (y' : Y) :
    ∑ z' ∈ P', E y z' * E z' y' ≤ ∑ z ∈ P, ∑ z' ∈ P', E y z * E z z' * E z' y' := by
  have h := single_le_sum (f := fun z ↦ ∑ z' ∈ P', E y z * E z z' * E z' y')
    (fun z _ ↦ sum_nonneg fun z' _ ↦ mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _)) hy
  refine le_trans (le_of_eq (sum_congr rfl fun z' _ ↦ ?_)) h
  rw [hEd, one_mul]

omit [Fintype Y] [DecidableEq Y] in
/-- A one-link chain from a site of `P'` is a term of the reversed two-link chains. -/
theorem sum_mul_le_sum_sum_of_mem_right (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1)
    {P P' : Finset Y} {y : Y} (hy : y ∈ P') (y' : Y) :
    ∑ z ∈ P, E y z * E z y' ≤ ∑ z ∈ P, ∑ z' ∈ P', E y z' * E z' z * E z y' := by
  refine sum_le_sum fun z _ ↦ ?_
  have h := single_le_sum (f := fun z' ↦ E y z' * E z' z * E z y')
    (fun z' _ ↦ mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _)) hy
  refine le_trans (le_of_eq ?_) h
  rw [hEd, one_mul]

omit [Fintype Y] in
/-- **[TP1] (interacting-coarse-mixed)**: when the mixed derivative of the forward average
vanishes, `∂_B ∂_{B'} D = -b (∂_B Q ∂_{B'} H + ∂_{B'} Q ∂_B H + Q ∂_B ∂_{B'} H)`; with
`|Q| ≤ 3/2`, `|∂_B Q| ≤ (9/4) ε`, `|∂_{B'} Q| ≤ (9/4) ε'` on the diagonals of `P`, `P'`, the
first derivatives `|∂_B H| ≤ 149 C² ε ∑_{z ∈ P} E E` (`blockMajorant_terminalFieldDeriv_le`), the
mixed one `|∂_B ∂_{B'} H| ≤ 21645 C³ ε ε' ∑ (E E E + E E E)`
(`blockMajorant_terminalFieldMixedDeriv_le`), `0 ≤ b ≤ 1`, `C, M ≥ 1`, its block majorant is at
most `C_H² ε ε' ∑_{z ∈ P, z' ∈ P'} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`,
`C_H = 203 M C²`. -/
theorem blockMajorant_terminalCoarseMixedDeriv_le [Finite Y] (hE0 : ∀ y y', 0 ≤ E y y')
    (hEd : ∀ y, E y y = 1) {P P' : Finset Y} {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    {C b M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {HB HB' HBB' : Matrix ι κ ℂ} {Q QB QB' : Matrix κ ι ℂ}
    (hHB : ∀ y y', blockMajorant π π' HB y y' ≤ 149 * C ^ 2 * ε * ∑ z ∈ P, E y z * E z y')
    (hHB' : ∀ y y', blockMajorant π π' HB' y y' ≤ 149 * C ^ 2 * ε' * ∑ z ∈ P', E y z * E z y')
    (hHBB' : ∀ y y', blockMajorant π π' HBB' y y' ≤ 21645 * C ^ 3 * ε * ε' *
      ∑ z ∈ P, ∑ z' ∈ P', (E y z * E z z' * E z' y' + E y z' * E z' z * E z y'))
    (hQ : ∀ y z, blockMajorant π' π Q y z ≤ 3 / 2 * (if y = z then 1 else 0))
    (hQB : ∀ y z, blockMajorant π' π QB y z ≤ 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0))
    (hQB' : ∀ y z, blockMajorant π' π QB' y z ≤ 9 / 4 * ε' * (if y = z ∧ y ∈ P' then 1 else 0))
    (y y' : Y) :
    blockMajorant π' π' (-((b : ℂ) • (QB * HB' + QB' * HB + Q * HBB'))) y y' ≤
      (203 * M * C ^ 2) ^ 2 * ε * ε' *
        ∑ z ∈ P, ∑ z' ∈ P', (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') := by
  have := Fintype.ofFinite Y
  have hsplit : ∑ z ∈ P, ∑ z' ∈ P', (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') =
      ∑ z ∈ P, ∑ z' ∈ P', E y z * E z z' * E z' y' +
        ∑ z ∈ P, ∑ z' ∈ P', E y z' * E z' z * E z y' := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ ↦ sum_add_distrib
  have hHBB'' := hHBB' y y'
  rw [hsplit] at hHBB''
  rw [hsplit]
  set c₁ := ∑ z ∈ P, ∑ z' ∈ P', E y z * E z z' * E z' y' with hc₁
  set c₂ := ∑ z ∈ P, ∑ z' ∈ P', E y z' * E z' z * E z y' with hc₂
  have hc₁0 : 0 ≤ c₁ := sum_nonneg fun z _ ↦ sum_nonneg fun z' _ ↦
    mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _)
  have hc₂0 : 0 ≤ c₂ := sum_nonneg fun z _ ↦ sum_nonneg fun z' _ ↦
    mul_nonneg (mul_nonneg (hE0 _ _) (hE0 _ _)) (hE0 _ _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hεε : 0 ≤ ε * ε' := mul_nonneg hε hε'
  have hk : 0 ≤ 9 / 4 * (149 * C ^ 2) * (ε * ε') := by positivity
  -- a diagonal factor on the left
  have hdiag : ∀ (A : Matrix κ ι ℂ) (X : Matrix ι κ ℂ) (k : ℝ) (R : Finset Y),
      (∀ y z, blockMajorant π' π A y z ≤ k * (if y = z ∧ y ∈ R then 1 else 0)) →
      blockMajorant π' π' (A * X) y y' ≤ k * (if y ∈ R then 1 else 0) *
        blockMajorant π π' X y y' := fun A X k R hA ↦ by
    calc blockMajorant π' π' (A * X) y y'
        ≤ ∑ z, blockMajorant π' π A y z * blockMajorant π π' X z y' :=
          blockMajorant_mul_le π' π π' _ _ y y'
      _ ≤ ∑ z, k * (if y = z ∧ y ∈ R then 1 else 0) * blockMajorant π π' X z y' :=
          sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hA y z)
            (blockMajorant_nonneg _ _ _ _ _)
      _ = k * (if y ∈ R then 1 else 0) * blockMajorant π π' X y y' := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro z _ hz
            simp [Ne.symm hz]
          · simp
  have h1 : blockMajorant π' π' (QB * HB') y y' ≤ 9 / 4 * (149 * C ^ 2) * (ε * ε') * c₁ := by
    refine (hdiag QB HB' (9 / 4 * ε) P hQB).trans ?_
    by_cases hy : y ∈ P
    · rw [ite_eq_left hy, mul_one]
      calc 9 / 4 * ε * blockMajorant π π' HB' y y'
          ≤ 9 / 4 * ε * (149 * C ^ 2 * ε' * ∑ z ∈ P', E y z * E z y') :=
            mul_le_mul_of_nonneg_left (hHB' y y') (by positivity)
        _ ≤ 9 / 4 * ε * (149 * C ^ 2 * ε' * c₁) := by
            gcongr
            exact sum_mul_le_sum_sum_of_mem_left hE0 hEd hy y'
        _ = _ := by ring
    · rw [ite_eq_right hy, mul_zero, zero_mul]
      exact mul_nonneg hk hc₁0
  have h2 : blockMajorant π' π' (QB' * HB) y y' ≤ 9 / 4 * (149 * C ^ 2) * (ε * ε') * c₂ := by
    refine (hdiag QB' HB (9 / 4 * ε') P' hQB').trans ?_
    by_cases hy : y ∈ P'
    · rw [ite_eq_left hy, mul_one]
      calc 9 / 4 * ε' * blockMajorant π π' HB y y'
          ≤ 9 / 4 * ε' * (149 * C ^ 2 * ε * ∑ z ∈ P, E y z * E z y') :=
            mul_le_mul_of_nonneg_left (hHB y y') (by positivity)
        _ ≤ 9 / 4 * ε' * (149 * C ^ 2 * ε * c₂) := by
            gcongr
            exact sum_mul_le_sum_sum_of_mem_right hE0 hEd hy y'
        _ = _ := by ring
    · rw [ite_eq_right hy, mul_zero, zero_mul]
      exact mul_nonneg hk hc₂0
  have h3 : blockMajorant π' π' (Q * HBB') y y' ≤
      3 / 2 * (21645 * C ^ 3) * (ε * ε') * (c₁ + c₂) := by
    calc blockMajorant π' π' (Q * HBB') y y'
        ≤ ∑ z, blockMajorant π' π Q y z * blockMajorant π π' HBB' z y' :=
          blockMajorant_mul_le π' π π' _ _ y y'
      _ ≤ ∑ z, 3 / 2 * (if y = z then 1 else 0) * blockMajorant π π' HBB' z y' :=
          sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hQ y z)
            (blockMajorant_nonneg _ _ _ _ _)
      _ = 3 / 2 * blockMajorant π π' HBB' y y' := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro z _ hz
            simp [Ne.symm hz]
          · simp
      _ ≤ 3 / 2 * (21645 * C ^ 3 * ε * ε' * (c₁ + c₂)) :=
          mul_le_mul_of_nonneg_left hHBB'' (by norm_num)
      _ = _ := by ring
  have hc12 : 0 ≤ (1341 / 4 * C ^ 2 + 64935 / 2 * C ^ 3) * (ε * ε') * (c₁ + c₂) := by
    have := add_nonneg hc₁0 hc₂0
    positivity
  calc blockMajorant π' π' (-((b : ℂ) • (QB * HB' + QB' * HB + Q * HBB'))) y y'
      ≤ ‖(b : ℂ)‖ * (blockMajorant π' π' (QB * HB') y y' + blockMajorant π' π' (QB' * HB) y y' +
          blockMajorant π' π' (Q * HBB') y y') := by
        rw [blockMajorant_neg]
        refine (blockMajorant_smul_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_
          (norm_nonneg _))
        exact (blockMajorant_add_le _ _ _ _ _ _).trans (add_le_add
          (blockMajorant_add_le _ _ _ _ _ _) le_rfl)
    _ ≤ 1 * ((1341 / 4 * C ^ 2 + 64935 / 2 * C ^ 3) * (ε * ε') * (c₁ + c₂)) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
        refine mul_le_mul hb1 ?_ (add_nonneg (add_nonneg (blockMajorant_nonneg _ _ _ _ _)
          (blockMajorant_nonneg _ _ _ _ _)) (blockMajorant_nonneg _ _ _ _ _)) zero_le_one
        refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
        ring
    _ ≤ (203 * M * C ^ 2) ^ 2 * (ε * ε') * (c₁ + c₂) := by
        rw [one_mul]
        have := add_nonneg hc₁0 hc₂0
        gcongr
        exact terminalCoarseMixedConstant_le hM hC
    _ = _ := by ring

end Mixed

/-! ### Mixed derivatives of two-parameter families -/

section Families

open Filter Topology

variable [DecidableEq ι] [DecidableEq κ] {R : ℂ → ℂ → Matrix ι ι ℂ} {Q : ℂ → ℂ → Matrix κ ι ℂ}
  {Q' : ℂ → ℂ → Matrix ι κ ℂ} {R₁ : ℂ → Matrix ι ι ℂ} {Q₁ : ℂ → Matrix κ ι ℂ}
  {Q'₁ : ℂ → Matrix ι κ ℂ} {R₂ : Matrix ι ι ℂ} {Q₂ : Matrix κ ι ℂ} {Q'₂ : Matrix ι κ ℂ}
  {F₁₂ : Matrix ι ι ℂ} {Q₁₂ : Matrix κ ι ℂ} {Q'₁₂ : Matrix ι κ ℂ} {b : ℝ}

omit [Fintype Y] [DecidableEq Y] [DecidableEq κ] in
/-- Invertibility of the fine operator persists near a point of a differentiable family. -/
theorem eventually_isUnit_det_terminalFineMaps (h2R : HasDerivAt (R 0) R₂ 0)
    (h2Q : HasDerivAt (Q 0) Q₂ 0) (h2Q' : HasDerivAt (Q' 0) Q'₂ 0)
    (hF : IsUnit (terminalFineMaps (R 0 0) (Q 0 0) (Q' 0 0) b).det) :
    ∀ᶠ s' in 𝓝 (0 : ℂ), IsUnit (terminalFineMaps (R 0 s') (Q 0 s') (Q' 0 s') b).det := by
  have h := ((hasDerivAt_terminalFineMaps (b := b) h2R h2Q h2Q').matrix_det).continuousAt
  filter_upwards [h.eventually_ne (isUnit_iff_ne_zero.1 hF)] with s' hs'
  exact isUnit_iff_ne_zero.2 hs'

omit [Fintype Y] [DecidableEq Y] [DecidableEq κ] in
/-- **The derivative of the first field derivative along the second parameter** (the product
rule): with `S = F⁻¹`, `F_B`, `F_{B'}` the two derivatives of the fine operator and `F_{BB'}`
the derivative of `F_B`, the second parameter derivative of `∂_B H = -S F_B H + b S ∂_B Q'` is
`-((-S F_{B'} S) F_B + S F_{BB'}) H + S F_B ∂_{B'} H) + b ((-S F_{B'} S) ∂_B Q' + S ∂_{B'}∂_B Q')`.
-/
theorem hasDerivAt_terminalFieldMapsDeriv (h2R : HasDerivAt (R 0) R₂ 0)
    (h2Q : HasDerivAt (Q 0) Q₂ 0) (h2Q' : HasDerivAt (Q' 0) Q'₂ 0)
    (h12F : HasDerivAt (fun s' ↦ terminalFineMapsDeriv b (Q 0 s') (Q' 0 s') (R₁ s') (Q₁ s')
      (Q'₁ s')) F₁₂ 0) (h12Q' : HasDerivAt Q'₁ Q'₁₂ 0)
    (hF : IsUnit (terminalFineMaps (R 0 0) (Q 0 0) (Q' 0 0) b).det) :
    HasDerivAt (fun s' ↦ terminalFieldMapsDeriv b (R 0 s') (Q 0 s') (Q' 0 s') (R₁ s') (Q₁ s')
        (Q'₁ s'))
      (-((-(terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b *
            terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂ *
              terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b) *
            terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) (R₁ 0) (Q₁ 0) (Q'₁ 0) +
          terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b * F₁₂) *
            terminalFieldMaps (R 0 0) (Q 0 0) (Q' 0 0) b +
          terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b *
            terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) (R₁ 0) (Q₁ 0) (Q'₁ 0) *
              terminalFieldMapsDeriv b (R 0 0) (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂) +
        (b : ℂ) • (-(terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b *
            terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂ *
              terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b) * Q'₁ 0 +
          terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b * Q'₁₂)) 0 := by
  have hS := hasDerivAt_terminalPropagatorMaps (b := b) h2R h2Q h2Q' hF
  have hH := hasDerivAt_terminalFieldMaps (b := b) h2R h2Q h2Q' hF
  open scoped Matrix.Norms.Elementwise in
  exact (((hS.matrix_mul h12F).matrix_mul hH).neg).add ((hS.matrix_mul h12Q').const_smul (b : ℂ))

omit [Fintype Y] [DecidableEq Y] [DecidableEq κ] in
/-- **The mixed derivative of the blocked field** of a two-parameter family: the derivative in
the second parameter of `∂_s H(s, s')|_{s = 0}` is the product-rule expression of
`hasDerivAt_terminalFieldMapsDeriv`. -/
theorem hasDerivAt_deriv_terminalFieldMaps
    (h1R : ∀ s', HasDerivAt (fun s ↦ R s s') (R₁ s') 0)
    (h1Q : ∀ s', HasDerivAt (fun s ↦ Q s s') (Q₁ s') 0)
    (h1Q' : ∀ s', HasDerivAt (fun s ↦ Q' s s') (Q'₁ s') 0) (h2R : HasDerivAt (R 0) R₂ 0)
    (h2Q : HasDerivAt (Q 0) Q₂ 0) (h2Q' : HasDerivAt (Q' 0) Q'₂ 0)
    (h12F : HasDerivAt (fun s' ↦ terminalFineMapsDeriv b (Q 0 s') (Q' 0 s') (R₁ s') (Q₁ s')
      (Q'₁ s')) F₁₂ 0) (h12Q' : HasDerivAt Q'₁ Q'₁₂ 0)
    (hF : IsUnit (terminalFineMaps (R 0 0) (Q 0 0) (Q' 0 0) b).det) :
    HasDerivAt (fun s' ↦ deriv (fun s ↦ terminalFieldMaps (R s s') (Q s s') (Q' s s') b) 0)
      (-((-(terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b *
            terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂ *
              terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b) *
            terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) (R₁ 0) (Q₁ 0) (Q'₁ 0) +
          terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b * F₁₂) *
            terminalFieldMaps (R 0 0) (Q 0 0) (Q' 0 0) b +
          terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b *
            terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) (R₁ 0) (Q₁ 0) (Q'₁ 0) *
              terminalFieldMapsDeriv b (R 0 0) (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂) +
        (b : ℂ) • (-(terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b *
            terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂ *
              terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b) * Q'₁ 0 +
          terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b * Q'₁₂)) 0 := by
  have heq : (fun s' ↦ deriv (fun s ↦ terminalFieldMaps (R s s') (Q s s') (Q' s s') b) 0) =ᶠ[𝓝 0]
      fun s' ↦ terminalFieldMapsDeriv b (R 0 s') (Q 0 s') (Q' 0 s') (R₁ s') (Q₁ s') (Q'₁ s') := by
    filter_upwards [eventually_isUnit_det_terminalFineMaps h2R h2Q h2Q' hF] with s' hs'
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivAt_terminalFieldMaps (h1R s') (h1Q s') (h1Q' s') hs').deriv
  open scoped Matrix.Norms.Elementwise in
  exact (hasDerivAt_terminalFieldMapsDeriv h2R h2Q h2Q' h12F h12Q' hF).congr_of_eventuallyEq heq

omit [Fintype Y] [DecidableEq Y] [DecidableEq κ] in
/-- **The derivative of the first coarse derivative along the second parameter**: if `∂_B H`
has second parameter derivative `∂_{B'} ∂_B H`, then that of
`∂_B D = -b (∂_B Q H + Q ∂_B H)` is
`-b ((∂_{B'} ∂_B Q) H + ∂_B Q ∂_{B'} H + ∂_{B'} Q ∂_B H + Q ∂_{B'} ∂_B H)`. -/
theorem hasDerivAt_terminalCoarseMapsDeriv {H₁₂ : Matrix ι κ ℂ} (h2R : HasDerivAt (R 0) R₂ 0)
    (h2Q : HasDerivAt (Q 0) Q₂ 0) (h2Q' : HasDerivAt (Q' 0) Q'₂ 0)
    (h12Q : HasDerivAt Q₁ Q₁₂ 0)
    (hH₁₂ : HasDerivAt (fun s' ↦ terminalFieldMapsDeriv b (R 0 s') (Q 0 s') (Q' 0 s') (R₁ s')
      (Q₁ s') (Q'₁ s')) H₁₂ 0)
    (hF : IsUnit (terminalFineMaps (R 0 0) (Q 0 0) (Q' 0 0) b).det) :
    HasDerivAt (fun s' ↦ terminalCoarseMapsDeriv b (R 0 s') (Q 0 s') (Q' 0 s') (R₁ s') (Q₁ s')
        (Q'₁ s'))
      (-((b : ℂ) • ((Q₁₂ * terminalFieldMaps (R 0 0) (Q 0 0) (Q' 0 0) b +
          Q₁ 0 * terminalFieldMapsDeriv b (R 0 0) (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂) +
        (Q₂ * terminalFieldMapsDeriv b (R 0 0) (Q 0 0) (Q' 0 0) (R₁ 0) (Q₁ 0) (Q'₁ 0) +
          Q 0 0 * H₁₂)))) 0 := by
  have hH := hasDerivAt_terminalFieldMaps (b := b) h2R h2Q h2Q' hF
  open scoped Matrix.Norms.Elementwise in
  exact (((h12Q.matrix_mul hH).add (h2Q.matrix_mul hH₁₂)).const_smul (b : ℂ)).neg

omit [Fintype Y] [DecidableEq Y] in
/-- **The mixed derivative of the coarse operator** of a two-parameter family: the derivative in
the second parameter of `∂_s D(s, s')|_{s = 0}` is the expression of
`hasDerivAt_terminalCoarseMapsDeriv`. -/
theorem hasDerivAt_deriv_terminalCoarseMaps {H₁₂ : Matrix ι κ ℂ}
    (h1R : ∀ s', HasDerivAt (fun s ↦ R s s') (R₁ s') 0)
    (h1Q : ∀ s', HasDerivAt (fun s ↦ Q s s') (Q₁ s') 0)
    (h1Q' : ∀ s', HasDerivAt (fun s ↦ Q' s s') (Q'₁ s') 0) (h2R : HasDerivAt (R 0) R₂ 0)
    (h2Q : HasDerivAt (Q 0) Q₂ 0) (h2Q' : HasDerivAt (Q' 0) Q'₂ 0)
    (h12Q : HasDerivAt Q₁ Q₁₂ 0)
    (hH₁₂ : HasDerivAt (fun s' ↦ terminalFieldMapsDeriv b (R 0 s') (Q 0 s') (Q' 0 s') (R₁ s')
      (Q₁ s') (Q'₁ s')) H₁₂ 0)
    (hF : IsUnit (terminalFineMaps (R 0 0) (Q 0 0) (Q' 0 0) b).det) :
    HasDerivAt (fun s' ↦ deriv (fun s ↦ terminalCoarseMaps (R s s') (Q s s') (Q' s s') b) 0)
      (-((b : ℂ) • ((Q₁₂ * terminalFieldMaps (R 0 0) (Q 0 0) (Q' 0 0) b +
          Q₁ 0 * terminalFieldMapsDeriv b (R 0 0) (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂) +
        (Q₂ * terminalFieldMapsDeriv b (R 0 0) (Q 0 0) (Q' 0 0) (R₁ 0) (Q₁ 0) (Q'₁ 0) +
          Q 0 0 * H₁₂)))) 0 := by
  have heq : (fun s' ↦ deriv (fun s ↦ terminalCoarseMaps (R s s') (Q s s') (Q' s s') b) 0)
      =ᶠ[𝓝 0] fun s' ↦ terminalCoarseMapsDeriv b (R 0 s') (Q 0 s') (Q' 0 s') (R₁ s') (Q₁ s')
        (Q'₁ s') := by
    filter_upwards [eventually_isUnit_det_terminalFineMaps h2R h2Q h2Q' hF] with s' hs'
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivAt_terminalCoarseMaps (h1R s') (h1Q s') (h1Q' s') hs').deriv
  open scoped Matrix.Norms.Elementwise in
  exact (hasDerivAt_terminalCoarseMapsDeriv h2R h2Q h2Q' h12Q hH₁₂ hF).congr_of_eventuallyEq heq

omit [DecidableEq κ] in
/-- **[TP1] Proposition 7.1, the mixed derivative of the blocked field** for a two-parameter
family whose fine operator and reverse average have vanishing mixed derivatives
(`∂_{B'} F_B = 0`, `∂_{B'} ∂_B Q' = 0`): under the hypotheses of
`blockMajorant_terminalFieldMixedDeriv_le` at the point, `|∂_{B'} ∂_B H|(y, y') ≤
21645 C³ ε ε' ∑_{z ∈ P, z' ∈ P'} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`. -/
theorem blockMajorant_deriv_deriv_terminalFieldMaps_le
    (h1R : ∀ s', HasDerivAt (fun s ↦ R s s') (R₁ s') 0)
    (h1Q : ∀ s', HasDerivAt (fun s ↦ Q s s') (Q₁ s') 0)
    (h1Q' : ∀ s', HasDerivAt (fun s ↦ Q' s s') (Q'₁ s') 0) (h2R : HasDerivAt (R 0) R₂ 0)
    (h2Q : HasDerivAt (Q 0) Q₂ 0) (h2Q' : HasDerivAt (Q' 0) Q'₂ 0)
    (h12F : HasDerivAt (fun s' ↦ terminalFineMapsDeriv b (Q 0 s') (Q' 0 s') (R₁ s') (Q₁ s')
      (Q'₁ s')) 0 0) (h12Q' : HasDerivAt Q'₁ 0 0)
    (hF : IsUnit (terminalFineMaps (R 0 0) (Q 0 0) (Q' 0 0) b).det) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' : Finset Y} {ε ε' : ℝ}
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C : ℝ} (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hS : ∀ y y', blockMajorant π π (terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b) y y' ≤
      C * E y y')
    (hH : ∀ y y', blockMajorant π π' (terminalFieldMaps (R 0 0) (Q 0 0) (Q' 0 0) b) y y' ≤
      C * E y y')
    (hFB : ∀ z z', blockMajorant π π
      (terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) (R₁ 0) (Q₁ 0) (Q'₁ 0)) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant π π (terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂) z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant π π' (Q'₁ 0) z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant π π' Q'₂ z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0)) (y y' : Y) :
    blockMajorant π π'
      (deriv (fun s' ↦ deriv (fun s ↦ terminalFieldMaps (R s s') (Q s s') (Q' s s') b) 0) 0)
        y y' ≤
      21645 * C ^ 3 * ε * ε' * ∑ z ∈ P, ∑ z' ∈ P',
        (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') := by
  open scoped Matrix.Norms.Elementwise in
  erw [(hasDerivAt_deriv_terminalFieldMaps h1R h1Q h1Q' h2R h2Q h2Q' h12F h12Q' hF).deriv]
  convert blockMajorant_terminalFieldMixedDeriv_le π π' π hE0 hEd hnbr hEn hε hε' hC hb0 hb1 hS hS
    hH hFB hFB' hQ'B hQ'B' y y' using 2
  simp only [terminalFieldMapsDeriv, Matrix.mul_zero, add_zero, Matrix.mul_add, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_assoc, neg_neg, smul_neg, neg_add_rev]
  abel

omit [DecidableEq κ] in
/-- The mixed derivative bound of `blockMajorant_deriv_deriv_terminalFieldMaps_le`, for the
second parameter derivative of the first field derivative `∂_B H` itself. -/
theorem blockMajorant_deriv_terminalFieldMapsDeriv_le (h2R : HasDerivAt (R 0) R₂ 0)
    (h2Q : HasDerivAt (Q 0) Q₂ 0) (h2Q' : HasDerivAt (Q' 0) Q'₂ 0)
    (h12F : HasDerivAt (fun s' ↦ terminalFineMapsDeriv b (Q 0 s') (Q' 0 s') (R₁ s') (Q₁ s')
      (Q'₁ s')) 0 0) (h12Q' : HasDerivAt Q'₁ 0 0)
    (hF : IsUnit (terminalFineMaps (R 0 0) (Q 0 0) (Q' 0 0) b).det) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' : Finset Y} {ε ε' : ℝ}
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C : ℝ} (hC : 1 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hS : ∀ y y', blockMajorant π π (terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b) y y' ≤
      C * E y y')
    (hH : ∀ y y', blockMajorant π π' (terminalFieldMaps (R 0 0) (Q 0 0) (Q' 0 0) b) y y' ≤
      C * E y y')
    (hFB : ∀ z z', blockMajorant π π
      (terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) (R₁ 0) (Q₁ 0) (Q'₁ 0)) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant π π (terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂) z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant π π' (Q'₁ 0) z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant π π' Q'₂ z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0)) (y y' : Y) :
    blockMajorant π π' (deriv (fun s' ↦ terminalFieldMapsDeriv b (R 0 s') (Q 0 s') (Q' 0 s')
        (R₁ s') (Q₁ s') (Q'₁ s')) 0) y y' ≤
      21645 * C ^ 3 * ε * ε' * ∑ z ∈ P, ∑ z' ∈ P',
        (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') := by
  open scoped Matrix.Norms.Elementwise in
  erw [(hasDerivAt_terminalFieldMapsDeriv h2R h2Q h2Q' h12F h12Q' hF).deriv]
  convert blockMajorant_terminalFieldMixedDeriv_le π π' π hE0 hEd hnbr hEn hε hε' hC hb0 hb1 hS hS
    hH hFB hFB' hQ'B hQ'B' y y' using 2
  simp only [terminalFieldMapsDeriv, Matrix.mul_zero, add_zero, Matrix.mul_add, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_assoc, neg_neg, smul_neg, neg_add_rev]
  abel

/-- **[TP1] (interacting-coarse-mixed)** for a two-parameter family whose fine operator and block
maps have vanishing mixed derivatives (`∂_{B'} F_B = 0`, `∂_{B'} ∂_B Q = 0`,
`∂_{B'} ∂_B Q' = 0`): with `|S|, |H| ≤ C E`, the insertions `F_B`, `F_{B'}` on `P`, `P'`,
`|Q| ≤ 3/2`, `|∂_B Q|, |∂_B Q'| ≤ (9/4) ε` on the diagonal of `P` and
`|∂_{B'} Q|, |∂_{B'} Q'| ≤ (9/4) ε'` on that of `P'`, `0 ≤ b ≤ 1`, `C, M ≥ 1`:
`|∂_{B'} ∂_B D|(y, y') ≤ C_H² ε ε' ∑_{z ∈ P, z' ∈ P'} (E(y, z) E(z, z') E(z', y') +
E(y, z') E(z', z) E(z, y'))`, `C_H = 203 M C²`. -/
theorem blockMajorant_deriv_deriv_terminalCoarseMaps_le
    (h1R : ∀ s', HasDerivAt (fun s ↦ R s s') (R₁ s') 0)
    (h1Q : ∀ s', HasDerivAt (fun s ↦ Q s s') (Q₁ s') 0)
    (h1Q' : ∀ s', HasDerivAt (fun s ↦ Q' s s') (Q'₁ s') 0) (h2R : HasDerivAt (R 0) R₂ 0)
    (h2Q : HasDerivAt (Q 0) Q₂ 0) (h2Q' : HasDerivAt (Q' 0) Q'₂ 0)
    (h12F : HasDerivAt (fun s' ↦ terminalFineMapsDeriv b (Q 0 s') (Q' 0 s') (R₁ s') (Q₁ s')
      (Q'₁ s')) 0 0) (h12Q : HasDerivAt Q₁ 0 0) (h12Q' : HasDerivAt Q'₁ 0 0)
    (hF : IsUnit (terminalFineMaps (R 0 0) (Q 0 0) (Q' 0 0) b).det) {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {P P' : Finset Y} {ε ε' : ℝ}
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {C M : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hS : ∀ y y', blockMajorant π π (terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b) y y' ≤
      C * E y y')
    (hH : ∀ y y', blockMajorant π π' (terminalFieldMaps (R 0 0) (Q 0 0) (Q' 0 0) b) y y' ≤
      C * E y y')
    (hFB : ∀ z z', blockMajorant π π
      (terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) (R₁ 0) (Q₁ 0) (Q'₁ 0)) z z' ≤
        ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
          (if z ∈ P ∧ z' ∈ P then 1 else 0))
    (hFB' : ∀ z z', blockMajorant π π (terminalFineMapsDeriv b (Q 0 0) (Q' 0 0) R₂ Q₂ Q'₂) z z' ≤
      ε' * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P' ∧ z' ∈ P' then 1 else 0))
    (hQt : ∀ y z, blockMajorant π' π (Q 0 0) y z ≤ 3 / 2 * (if y = z then 1 else 0))
    (hQB : ∀ y z, blockMajorant π' π (Q₁ 0) y z ≤ 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0))
    (hQB' : ∀ y z, blockMajorant π' π Q₂ y z ≤ 9 / 4 * ε' * (if y = z ∧ y ∈ P' then 1 else 0))
    (hQ'B : ∀ z y', blockMajorant π π' (Q'₁ 0) z y' ≤
      9 / 4 * ε * (if z = y' ∧ y' ∈ P then 1 else 0))
    (hQ'B' : ∀ z y', blockMajorant π π' Q'₂ z y' ≤
      9 / 4 * ε' * (if z = y' ∧ y' ∈ P' then 1 else 0)) (y y' : Y) :
    blockMajorant π' π'
      (deriv (fun s' ↦ deriv (fun s ↦ terminalCoarseMaps (R s s') (Q s s') (Q' s s') b) 0) 0)
        y y' ≤
      (203 * M * C ^ 2) ^ 2 * ε * ε' * ∑ z ∈ P, ∑ z' ∈ P',
        (E y z * E z z' * E z' y' + E y z' * E z' z * E z y') := by
  have hH₁₂ : HasDerivAt (fun s' ↦ terminalFieldMapsDeriv b (R 0 s') (Q 0 s') (Q' 0 s') (R₁ s')
      (Q₁ s') (Q'₁ s')) (deriv (fun s' ↦ terminalFieldMapsDeriv b (R 0 s') (Q 0 s') (Q' 0 s')
        (R₁ s') (Q₁ s') (Q'₁ s')) 0) 0 := by
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivAt_terminalFieldMapsDeriv h2R h2Q h2Q' h12F h12Q' hF).differentiableAt
      |>.hasDerivAt
  open scoped Matrix.Norms.Elementwise in
  erw [(hasDerivAt_deriv_terminalCoarseMaps h1R h1Q h1Q' h2R h2Q h2Q' h12Q hH₁₂ hF).deriv]
  have hHB := blockMajorant_terminalFieldDeriv_le π π' π hE0 hEd hnbr hEn hε hC hb0 hb1 hS hH hFB
    hQ'B
  have hHB' := blockMajorant_terminalFieldDeriv_le π π' π hE0 hEd hnbr hEn hε' hC hb0 hb1 hS hH
    hFB' hQ'B'
  have hHBB' := blockMajorant_deriv_terminalFieldMapsDeriv_le π π' h2R h2Q h2Q' h12F h12Q' hF hE0
    hEd hnbr hEn hε hε' hC hb0 hb1 hS hH hFB hFB' hQ'B hQ'B'
  convert blockMajorant_terminalCoarseMixedDeriv_le π π' hE0 hEd hε hε' hC hM hb0 hb1 hHB hHB'
    hHBB' hQt hQB hQB' y y' using 2
  simp only [Matrix.zero_mul, zero_add, add_assoc]
  rfl

end Families

end ChamberDirac
