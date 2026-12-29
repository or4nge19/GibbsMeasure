/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageSecondInequality
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistLayerWitness
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPremiseWitness
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepBackgroundLocality

/-!
# A witness of the one-row bound at `M₂(ℂ)` with the curvature on the links the row reads

RV152-b. A witness in the form that names the constants by choice (of the one-row statement and
of (3.79)), with the ten hypotheses as conjuncts and a positive left side. The row reads the
curved link, but the size τ of the curvature is chosen below half the flat left side divided by
the (3.79) constant: the left side is positive by its flat value and is not shown to differ from
it. The twisted field is a pure gauge of 1. Not a witness of the bound at a curved twisted field.

Said first, what this does NOT show: that the left side differs from its value at the flat
background (the curvature is treated as a perturbation, bounded by CMP 99b (3.79) in the form
`exists_norm_stepBlockSumAverage_sub_le_sum`, so the left side is shown positive, not computed);
that the twisted field is curved (it is a pure gauge of `1`: the twist removes the curvature);
more than one datum (`d = 2` with `Fin 2`, `L = 2`, `N = 56`, depth `K = 2`, level `1`, the colour
algebra of the complex `2 × 2` matrices with the `L²` operator norm); the size of the left side
against the right side; the region form under (3.35), (3.37) of CMP 99b (PDF p. 396); the complex
form.

What it shows, for the one-row statement
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality` of
`LF/StepChartAtNewAverageSecondInequality`, at its own constants `ε`, `c₀`, `C` and at the
constants `r`, `C₇₉` of `exists_norm_stepBlockSumAverage_sub_le_sum` (all named by their defining
equations): at a background `U` equal to `exp (i τ T)` on the fine link `⟨0, 0⟩` and to `1`
elsewhere, whose plaquette `exp (i τ T)` is not `1` and does not commute with `X`, the curved link
lies in the two blocks of the row (the row READS it), the twisted field is a pure gauge of `1` and
is not a gauge transform of `U`, every hypothesis of the theorem holds at the displayed datum (as
a conjunct), the conclusion holds, and the left side, hence the right side, is POSITIVE. The size
`τ` of the curvature is displayed by an equation that names the left side `ν` at the flat
background and the constants of (3.79).

* `coe_expUnitary_diagonal_mul_ne_mul`: `exp (i diag (a, -a))` does not commute with a matrix whose
  entry `(0, 1)` is `1`, for `0 < a < π`;
* `norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_read_witness`
-/

@[expose] public section

open Finset Complex Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- Said first: a fact of the complex `2 × 2` matrices; no printed counterpart.

**`exp (i diag (a, -a))` does not commute with a matrix whose entry `(0, 1)` is `1`**, for
`0 < a < π`: the entries `(0, 1)` of the two products are `e^{-i a}` and `e^{i a}`, whose
imaginary parts differ. -/
theorem coe_expUnitary_diagonal_mul_ne_mul {a : ℝ} (ha : 0 < a) (haπ : a < Real.pi)
    (S X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
    (hS : (S : Matrix (Fin 2) (Fin 2) ℂ) = diagonal (fun k ↦ ((![a, -a] k : ℝ) : ℂ)))
    (hX01 : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1) :
    ((selfAdjoint.expUnitary S : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) ≠
      (X : Matrix (Fin 2) (Fin 2) ℂ) *
        ((selfAdjoint.expUnitary S : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  intro hgx
  have hgd : ((selfAdjoint.expUnitary S : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal (fun k ↦ Complex.exp (I * ((![a, -a] k : ℝ) : ℂ))) := by
    rw [selfAdjoint.expUnitary_coe, hS]
    exact exp_I_smul_diagonal_ofReal ![a, -a]
  have h01 : (((selfAdjoint.expUnitary S : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 =
      ((X : Matrix (Fin 2) (Fin 2) ℂ) *
        ((selfAdjoint.expUnitary S : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ)) 0 1 := by
    rw [hgx]
  rw [hgd, diagonal_mul, mul_diagonal, hX01, mul_one, one_mul] at h01
  have e0 : (Complex.exp (I * ((![a, -a] 0 : ℝ) : ℂ))).im = Real.sin a := by
    change (Complex.exp (I * ((a : ℝ) : ℂ))).im = Real.sin a
    rw [mul_comm]
    exact exp_ofReal_mul_I_im a
  have e1 : (Complex.exp (I * ((![a, -a] 1 : ℝ) : ℂ))).im = Real.sin (-a) := by
    change (Complex.exp (I * ((-a : ℝ) : ℂ))).im = Real.sin (-a)
    rw [mul_comm]
    exact exp_ofReal_mul_I_im (-a)
  have hsin : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha haπ
  have him := congrArg Complex.im h01
  rw [e0, e1, Real.sin_neg] at him
  linarith

/-- RV152-b. A witness in the form that names the constants by choice (of the one-row statement and
of (3.79)), with the ten hypotheses as conjuncts and a positive left side. The row reads the
curved link, but the size τ of the curvature is chosen below half the flat left side divided by
the (3.79) constant: the left side is positive by its flat value and is not shown to differ from
it. The twisted field is a pure gauge of 1. Not a witness of the bound at a curved twisted field.

Said first, what it does NOT show: that the left side differs from its value at the flat
background (the curvature enters the left side through `P_1(U)`, on links the row reads, but is
only bounded there by CMP 99b (3.79), `exists_norm_stepBlockSumAverage_sub_le_sum`); a curved
twisted field (the twist removes the curvature: `exp (i Y) U` is the gauge transform of `1` by
`exp (i φ)`); more than one datum; the size of the left side against the right side; the region
form under (3.35), (3.37) of CMP 99b (PDF p. 396); the complex form.

**A witness, in the form that names the constants and shows every hypothesis, of the one-row
bound under both inequalities at a background CURVED ON THE LINKS THE ROW READS, with a POSITIVE
left side**: with `ε`, `c₀`, `C` the constants of
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality` and `r`, `C₇₉`
the constants of `exists_norm_stepBlockSumAverage_sub_le_sum` at `L = 2` (their own choices, named
by the equations `hε`, `hc₀`, `hC`, `hr`, `hC₇₉`), at `ι = Fin 2`, `L = 2`,
`A = Matrix (Fin 2) (Fin 2) ℂ` (the `L²` operator norm), `N = 56`, `K = 2`, level `1`, and the
datum displayed by the equations `hc`, `ht`, `hT`, `hX`, `hφ`, `hν`, `hτ`, `hU`, `he`, `hY`, `hZ`:
the row `c = ⟨towerIndex 0, 0⟩` of level `1`, `y = 0`; `t = min (min ε c₀) 1 / 64`;
`T = diag (t, -t)`, `X = !![0, 1; 1, 0]`; `φ` equal to `0` at the embedded site of `c₋` and to
`T` elsewhere; `ν = ‖Q^B_1(exp (i φ) · 1) X (c) - Q^B_1(1) X (c)‖`; `τ = min (min r 1)
(ν / (C₇₉ (#links) ‖X‖ + 1) / 2)`; `U` equal to `exp (i τ T)` on the link `⟨0, 0⟩` and to `1`
elsewhere; `e = 16 t`; the twist `Y(l) = φ(l₋) - φ(l₊) - B(l)`, `B` equal to `τ T` on `⟨0, 0⟩`
and to `0` elsewhere; `Z = X`. Shown: `0 < τ`; the plaquette of `U` at `0` in the directions
`0 < 1` is `exp (i τ T)`, not `1`, not commuting with `X`; both ends of `⟨0, 0⟩` lie in the two
blocks of `c`; `exp (i Y) U` is the gauge transform of `1` by `exp (i φ)` and is not a gauge
transform of `U`; the three volume conditions, `1 ≤ 2`, `towerIndex y = c₋`, (52) at `ε` on the
ball of radius `ρ 2`, `0 ≤ e`, the first and the second inequality on the links within `ρ 2 + 1`
of `y`, `e 2 ≤ c₀`; the left side of the conclusion is positive, its right side is positive, and
the conclusion holds at `Z`. -/
theorem norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_read_witness
    (ε c₀ C : ℝ)
    (hε : ε = (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl).choose)
    (hc₀ : c₀ = (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl).choose_spec.2.choose)
    (hC : C = (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2)
        le_rfl).choose_spec.2.choose_spec.2.choose)
    (r C₇₉ : ℝ)
    (hr : r = (exists_norm_stepBlockSumAverage_sub_le_sum (ι := Fin 2)
      (A := Matrix (Fin 2) (Fin 2) ℂ) 2).choose)
    (hC₇₉ : C₇₉ = (exists_norm_stepBlockSumAverage_sub_le_sum (ι := Fin 2)
      (A := Matrix (Fin 2) (Fin 2) ℂ) 2).choose_spec.choose)
    (c : LatticeLink (Fin 2 → ZMod (towerSize 2 56 1)) (Fin 2))
    (hc : c = ⟨towerIndex 2 56 2 1 0, 0⟩)
    (t : ℝ) (ht : t = min (min ε c₀) 1 / 64) (T X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
    (hT : (T : Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun k ↦ ((![t, -t] k : ℝ) : ℂ))
    (hX : (X : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0])
    (φ : (Fin 2 → ZMod (towerSize 2 56 2)) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
    (hφ : φ = fun x : Fin 2 → ZMod (towerSize 2 56 2) ↦
      if x = levelEmbedN 2 56 2 1 c.site then 0 else T)
    (ν : ℝ)
    (hν : ν = ‖(towerBlockSumAverage contourFamily
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun x ↦ selfAdjoint.expUnitary (φ x))
          (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
            unitary (Matrix (Fin 2) (Fin 2) ℂ))) 1 (fun _ ↦ X) c : Matrix (Fin 2) (Fin 2) ℂ) -
      towerBlockSumAverage contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) 1 (fun _ ↦ X) c‖)
    (τ : ℝ)
    (hτ : τ = min (min r 1) (ν / (C₇₉ * ((Fintype.card
      (LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)) : ℝ) * ‖X‖) + 1) / 2))
    (U : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hU : U = fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
      if l = ⟨0, 0⟩ then selfAdjoint.expUnitary (τ • T) else 1)
    (e : ℝ) (he : e = 16 * t) (Y Z : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 56 2)
    (hY : Y = fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
      φ l.site - φ (l.site + (Pi.single l.dir 1 : Fin 2 → ZMod (towerSize 2 56 2))) -
        if l = ⟨0, 0⟩ then τ • T else 0)
    (hZ : Z = fun _ ↦ X) :
    (diagonal fun k ↦ ((![t, -t] k : ℝ) : ℂ)) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (T : Matrix (Fin 2) (Fin 2) ℂ) * X ≠ X * T ∧ 0 < τ ∧
    plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ =
      selfAdjoint.expUnitary (τ • T) ∧
    selfAdjoint.expUnitary (τ • T) ≠ 1 ∧
    ((selfAdjoint.expUnitary (τ • T) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) ≠
      (X : Matrix (Fin 2) (Fin 2) ℂ) *
        ((selfAdjoint.expUnitary (τ • T) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) ∧
    towerIndex 2 56 2 1 (0 : Fin 2 → ZMod (towerSize 2 56 2)) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (Fin 2 → ZMod (towerSize 2 56 1))) ∧
    towerIndex 2 56 2 1 ((0 : Fin 2 → ZMod (towerSize 2 56 2)) + Pi.single 0 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (Fin 2 → ZMod (towerSize 2 56 1))) ∧
    twistField U Y = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (fun x ↦ selfAdjoint.expUnitary (φ x))
      (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ w : (Fin 2 → ZMod (towerSize 2 56 2)) → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      twistField U Y ≠
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U) ∧
    2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 56 ∧
    12 * Fintype.card (Fin 2) ^ 2 + 2 * Fintype.card (Fin 2) + 4 ≤ 56 ∧
    2 * ((2 * Fintype.card (Fin 2) + 3) * 2 + 1) ≤ 2 * 56 ∧ 1 ≤ 2 ∧
    towerIndex 2 56 2 1 (0 : Fin 2 → ZMod (towerSize 2 56 2)) = c.site ∧
    (∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      torusDist p.site (0 : Fin 2 → ZMod (towerSize 2 56 2)) ≤
        (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 + (10 * Fintype.card (Fin 2) + 10) * ((2 : ℕ) : ℝ) +
          2 * Fintype.card (Fin 2) + 7) * ((2 : ℕ) : ℝ) ^ (2 - 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2) ∧
    0 ≤ e ∧
    (∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      torusDist l.site (0 : Fin 2 → ZMod (towerSize 2 56 2)) ≤
        (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 + (10 * Fintype.card (Fin 2) + 10) * ((2 : ℕ) : ℝ) +
          2 * Fintype.card (Fin 2) + 7) * ((2 : ℕ) : ℝ) ^ (2 - 1) + 1 →
      ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ e) ∧
    (∀ (ν' : Fin 2) (l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)),
      torusDist l.site (0 : Fin 2 → ZMod (towerSize 2 56 2)) ≤
        (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 + (10 * Fintype.card (Fin 2) + 10) * ((2 : ℕ) : ℝ) +
          2 * Fintype.card (Fin 2) + 7) * ((2 : ℕ) : ℝ) ^ (2 - 1) + 1 →
      ‖covariantGrad (Pi.single · 1) 1 U (fun l ↦ (Y l : Matrix (Fin 2) (Fin 2) ℂ)) ν' l‖ ≤
        e * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹) ∧
    e * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ ∧
    0 < ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) 1 Z c :
        Matrix (Fin 2) (Fin 2) ℂ) - towerBlockSumAverageNormalized contourFamily U 1 Z c‖ ∧
    0 < C * (e * ((2 : ℕ) : ℝ) ^ (2 - 1)) *
        ((((2 : ℕ) : ℝ) ^ (Fintype.card (Fin 2) * (2 - 1)))⁻¹ *
          blockPairSum (towerIndex 2 56 2 1) (fun l ↦ ‖Z l‖) c) ∧
    ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) 1 Z c :
        Matrix (Fin 2) (Fin 2) ℂ) - towerBlockSumAverageNormalized contourFamily U 1 Z c‖ ≤
      C * (e * ((2 : ℕ) : ℝ) ^ (2 - 1)) *
        ((((2 : ℕ) : ℝ) ^ (Fintype.card (Fin 2) * (2 - 1)))⁻¹ *
          blockPairSum (towerIndex 2 56 2 1) (fun l ↦ ‖Z l‖) c) := by
  -- the constants of the one-row statement
  have H0 := (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
    (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2)
      le_rfl).choose_spec.2.choose_spec.2.choose_spec
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl).choose_spec.2.choose_spec.1
  have hε0 : 0 < ε := by
    rw [hε]
    exact (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl).choose_spec.1
  rw [← hC, ← hc₀, ← hε] at H0
  clear hC hc₀ hε
  obtain ⟨-, H⟩ := H0
  -- the constants of (3.79)
  have G0 := (exists_norm_stepBlockSumAverage_sub_le_sum (ι := Fin 2)
    (A := Matrix (Fin 2) (Fin 2) ℂ) 2).choose_spec.choose_spec
  rw [← hC₇₉, ← hr] at G0
  clear hC₇₉ hr
  obtain ⟨hr0, hC₇₉0, G⟩ := G0
  subst hZ
  -- the numbers
  have ht0 : 0 < t := by
    rw [ht]
    exact div_pos (lt_min (lt_min hε0 hc₀0) one_pos) (by norm_num)
  have htε : t ≤ ε / 64 := by
    rw [ht]
    have h₁ := min_le_left (min ε c₀) 1
    have h₂ := min_le_left ε c₀
    linarith
  have htc : t ≤ c₀ / 64 := by
    rw [ht]
    have h₁ := min_le_left (min ε c₀) 1
    have h₂ := min_le_right ε c₀
    linarith
  have ht1 : t ≤ 1 / 64 := by
    rw [ht]
    have h₁ := min_le_right (min ε c₀) 1
    linarith
  have he0 : 0 < e := by
    rw [he]
    linarith
  have e3 : ((2 : ℕ) : ℝ) ^ (2 - 1) = 2 := by norm_num
  have h2i : (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ = 1 / 2 := by norm_num
  have e2 : (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 = 1 / 4 := by norm_num
  have hec : e * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ := by
    rw [e3, he]
    linarith
  -- the generator `T = diag (t, -t)` and `X = !![0, 1; 1, 0]`
  have hDsa : (diagonal fun k ↦ ((![t, -t] k : ℝ) : ℂ)) ∈
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext k
    simp
  have hXsa : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hX01 : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := by
    simp [hX]
  have hTX : (T : Matrix (Fin 2) (Fin 2) ℂ) * X ≠ X * T := by
    intro h
    have h01 : ((T : Matrix (Fin 2) (Fin 2) ℂ) * X) 0 1 =
        ((X : Matrix (Fin 2) (Fin 2) ℂ) * T) 0 1 := by
      rw [h]
    rw [hT, diagonal_mul, mul_diagonal, hX01, mul_one, one_mul] at h01
    have h' : t = -t := Complex.ofReal_injective h01
    linarith
  have hTn : ‖(T : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 * t := by
    have h1 := sq_l2_opNorm_le_re_trace_star_mul_self
      (diagonal fun k ↦ ((![t, -t] k : ℝ) : ℂ))
    rw [re_trace_star_mul_self_eq_sum] at h1
    have h2 : ∑ j, ∑ i, ‖(diagonal fun k ↦ ((![t, -t] k : ℝ) : ℂ)) i j‖ ^ 2 = 2 * t ^ 2 := by
      simp [Fin.sum_univ_two, diagonal_apply]
      ring
    rw [h2] at h1
    rw [hT]
    have h3 : ‖(diagonal fun k ↦ ((![t, -t] k : ℝ) : ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 ≤
        (2 * t) ^ 2 := by
      linarith [sq_nonneg t]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h3
  have hπ : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hgX := coe_expUnitary_diagonal_mul_ne_mul ht0 (by linarith) T X hT hX01
  have hXg : (((selfAdjoint.expUnitary T)⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) *
      star (((selfAdjoint.expUnitary T)⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) ≠ X := by
    intro hcj
    have hgi : (((selfAdjoint.expUnitary T)⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) =
        star ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [hgi, star_star] at hcj
    apply hgX
    calc ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) =
        ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) *
          (star ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) *
            ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
              Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [hcj]
      _ = (((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) *
          star ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ)) * (X : Matrix (Fin 2) (Fin 2) ℂ) *
          ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) := by
          simp only [mul_assoc]
      _ = (X : Matrix (Fin 2) (Fin 2) ℂ) *
          ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [Unitary.mul_star_self_of_mem (selfAdjoint.expUnitary T).2, one_mul]
  -- the field `φ` and the gauge `u = exp (i φ)`, `1` at the embedded site of `c₋`
  have hφ0 : φ (levelEmbedN 2 56 2 1 c.site) = 0 := by
    rw [hφ]
    simp
  have hφa : ∀ x, x ≠ levelEmbedN 2 56 2 1 c.site → φ x = T := fun x hx ↦ by
    rw [hφ]
    simp [hx]
  have hφ' : ∀ x, φ x = 0 ∨ φ x = T := fun x ↦ by
    by_cases hx : x = levelEmbedN 2 56 2 1 c.site
    · left
      rw [hx, hφ0]
    · right
      exact hφa x hx
  have hcomm : ∀ x y, Commute (φ x : Matrix (Fin 2) (Fin 2) ℂ) (φ y) := fun x y ↦ by
    rcases hφ' x with h₁ | h₁ <;> rcases hφ' y with h₂ | h₂ <;> rw [h₁, h₂] <;>
      first | exact Commute.refl _ | simp
  have hφn : ∀ x y, ‖(φ x : Matrix (Fin 2) (Fin 2) ℂ) - φ y‖ ≤ 2 * t := fun x y ↦ by
    rcases hφ' x with h₁ | h₁ <;> rcases hφ' y with h₂ | h₂ <;> rw [h₁, h₂] <;>
      simp only [ZeroMemClass.coe_zero, sub_self, sub_zero, zero_sub, norm_neg, norm_zero] <;>
      linarith [hTn, norm_nonneg (T : Matrix (Fin 2) (Fin 2) ℂ)]
  set u : (Fin 2 → ZMod (towerSize 2 56 2)) → unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun x ↦ selfAdjoint.expUnitary (φ x) with hudef
  have hu : u (levelEmbedN 2 56 2 1 c.site) = 1 := by
    change selfAdjoint.expUnitary (φ (levelEmbedN 2 56 2 1 c.site)) = 1
    rw [hφ0, selfAdjoint.expUnitary_zero]
  have hug : ∀ x, x ≠ levelEmbedN 2 56 2 1 c.site →
      u x = selfAdjoint.expUnitary T := fun x hx ↦ by
    change selfAdjoint.expUnitary (φ x) = selfAdjoint.expUnitary T
    rw [hφa x hx]
  -- the left side at the flat background, `ν > 0`
  have h1 : (1 : ZMod (towerSize 2 56 2)) ≠ 0 := by decide
  have hcore := coe_towerBlockSumAverage_gaugeTransform_one_ne (ι := Fin 2)
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl (N := 56) (K := 2) (i := 1) (by norm_num) h1
    c u (selfAdjoint.expUnitary T) hu hug X hXg
  have hν0 : 0 < ν := by
    rw [hν]
    exact norm_pos_iff.2 (sub_ne_zero.2 hcore)
  -- the size `τ` of the curvature
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = (Fintype.card (LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)) : ℝ) * ‖X‖ :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hCS : 0 ≤ C₇₉ * S := mul_nonneg hC₇₉0 hS0
  have hτ0 : 0 < τ := by
    rw [hτ, ← hSdef]
    exact lt_min (lt_min hr0 one_pos) (div_pos (div_pos hν0 (by linarith)) two_pos)
  have hτr : τ ≤ r := by
    rw [hτ]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := by
    rw [hτ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hτν : τ ≤ ν / (C₇₉ * S + 1) / 2 := by
    rw [hτ, ← hSdef]
    exact min_le_right _ _
  have hgap : C₇₉ * τ * S < ν := by
    have h3 : C₇₉ * τ * S ≤ C₇₉ * S * (ν / (C₇₉ * S + 1) / 2) := by
      have := mul_le_mul_of_nonneg_left hτν hCS
      linarith [this, show C₇₉ * τ * S = C₇₉ * S * τ by ring]
    have h5 : C₇₉ * S / (C₇₉ * S + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h4 : C₇₉ * S * (ν / (C₇₉ * S + 1) / 2) = ν * (C₇₉ * S / (C₇₉ * S + 1)) / 2 := by ring
    have h6 : ν * (C₇₉ * S / (C₇₉ * S + 1)) ≤ ν := mul_le_of_le_one_right hν0.le h5
    linarith
  -- the curved generator `τ T = diag (τ t, -(τ t))`
  have hτT : ((τ • T : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal (fun k ↦ ((![τ * t, -(τ * t)] k : ℝ) : ℂ)) := by
    rw [selfAdjoint.val_smul, hT]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hτTn : ‖((τ • T : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
      τ * (2 * t) := by
    rw [selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg hτ0.le]
    exact mul_le_mul_of_nonneg_left hTn hτ0.le
  have hτt : τ * (2 * t) ≤ 2 * t := mul_le_of_le_one_left (by linarith) hτ1
  have hτtπ : τ * t < Real.pi := by
    have := mul_le_mul hτ1 ht1 ht0.le zero_le_one
    linarith
  have hwX := coe_expUnitary_diagonal_mul_ne_mul (mul_pos hτ0 ht0) hτtπ (τ • T) X hτT hX01
  have hw1 : selfAdjoint.expUnitary (τ • T) ≠ 1 := by
    intro hg1
    apply hwX
    rw [hg1, OneMemClass.coe_one, one_mul, mul_one]
  -- the values of `U` and `Y`
  have hUs : U ⟨0, 0⟩ = selfAdjoint.expUnitary (τ • T) := by
    rw [hU]
    simp
  have hUo : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      l ≠ ⟨0, 0⟩ → U l = 1 := fun l hl ↦ by
    rw [hU]
    simp [hl]
  -- the curvature field `B` (`τ T` on `⟨0, 0⟩`, `0` elsewhere): `U = exp (i B)`, `Y = dφ - B`
  obtain ⟨B, hB⟩ : ∃ B : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ), B = fun l ↦ if l = ⟨0, 0⟩ then τ • T else 0 :=
    ⟨_, rfl⟩
  have hBl : ∀ l, B l = τ • T ∨ B l = 0 := fun l ↦ by
    rw [hB]
    by_cases hl : l = ⟨0, 0⟩
    · left
      simp [hl]
    · right
      simp [hl]
  have hBn : ∀ l, ‖B l‖ ≤ τ * (2 * t) := fun l ↦ by
    rcases hBl l with h | h <;> rw [h]
    · exact hτTn
    · rw [norm_zero]
      exact mul_nonneg hτ0.le (by linarith)
  have hUB : ∀ l, U l = selfAdjoint.expUnitary (B l) := fun l ↦ by
    by_cases hl : l = ⟨0, 0⟩
    · rw [hl, hUs, hB]
      simp
    · rw [hUo l hl, hB]
      simp [hl, selfAdjoint.expUnitary_zero]
  have hYB : ∀ l, Y l = φ l.site - φ (l.site + Pi.single l.dir 1) - B l := fun l ↦ by
    simp only [hY, hB]
  have hUl : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((U l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        τ * (2 * t) := fun l ↦ by
    rw [hUB l]
    exact (Unitary.norm_expUnitary_sub_one_le _).trans (hBn l)
  -- the curved link lies in the two blocks of `c`
  have hin0 : towerIndex 2 56 2 1 (0 : Fin 2 → ZMod (towerSize 2 56 2)) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (Fin 2 → ZMod (towerSize 2 56 1))) := by
    subst hc
    decide +kernel
  have hin1 : towerIndex 2 56 2 1 ((0 : Fin 2 → ZMod (towerSize 2 56 2)) + Pi.single 0 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (Fin 2 → ZMod (towerSize 2 56 1))) := by
    subst hc
    decide +kernel
  -- the twisted field is the gauge transform of `1` by `u`: it is flat
  have hφT : ∀ x, Commute (φ x : Matrix (Fin 2) (Fin 2) ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun x ↦ by
      rcases hφ' x with h | h
      · rw [h]
        simp
      · rw [h]
  have hBc : ∀ l, Commute (((φ l.site - φ (l.site + Pi.single l.dir 1) - B l :
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))) : Matrix (Fin 2) (Fin 2) ℂ)
      ((B l : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := fun l ↦ by
    have hBT : ∀ x, Commute (φ x : Matrix (Fin 2) (Fin 2) ℂ)
        ((B l : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := fun x ↦ by
      rcases hBl l with h | h <;> rw [h]
      · rw [selfAdjoint.val_smul]
        exact (hφT x).smul_right τ
      · simp
    rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub]
    exact ((hBT _).sub_left (hBT _)).sub_left (Commute.refl _)
  have hgrad1 : ∀ x y, selfAdjoint.expUnitary (φ x - φ y) = u x * (u y)⁻¹ := fun x y ↦ by
    change selfAdjoint.expUnitary (φ x - φ y) =
      selfAdjoint.expUnitary (φ x) * (selfAdjoint.expUnitary (φ y))⁻¹
    have hcm : Commute ((φ x - φ y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) (φ y) := by
      rw [AddSubgroupClass.coe_sub]
      exact (hcomm x y).sub_left (Commute.refl _)
    rw [eq_mul_inv_iff_mul_eq, ← Commute.expUnitary_add hcm, sub_add_cancel]
  have hTV : twistField U Y = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u
      (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext l
    rw [gaugeTransform_apply]
    simp only [twistField, Pi.one_apply, mul_one]
    rw [hYB l, hUB l, ← Commute.expUnitary_add (hBc l), sub_add_cancel]
    exact hgrad1 _ _
  have hp1 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) p = 1 := fun p ↦ by
    simp [plaquetteHolonomy, squareHolonomy]
  have hflat : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      plaquetteHolonomy (Pi.single · 1) (twistField U Y) p = 1 := fun p ↦ by
    rw [hTV, plaquetteHolonomy_gaugeTransform, hp1, mul_one, mul_inv_cancel]
  -- the plaquette of `U` at `0` is `exp (i τ T)`
  have hcurvU : plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ =
      selfAdjoint.expUnitary (τ • T) := by
    rw [hU]
    exact plaquetteHolonomy_single_link_eq h1 _
  -- the twisted field is not a gauge transform of `U`
  have hnpg : ∀ v : (Fin 2 → ZMod (towerSize 2 56 2)) → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      twistField U Y ≠
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v U := by
    intro v hv
    have h := norm_plaquetteHolonomy_gaugeTransform_sub_one (e := (Pi.single · 1)) v U
      ⟨0, 0, 1, Fin.zero_lt_one⟩
    rw [← hv, hflat, OneMemClass.coe_one, sub_self, norm_zero, hcurvU] at h
    exact hw1 (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h.symm)))
  -- the hypotheses of the one-row statement at the datum
  have hconj : ∀ (v : unitary (Matrix (Fin 2) (Fin 2) ℂ)) (a : Matrix (Fin 2) (Fin 2) ℂ),
      ‖(v : Matrix (Fin 2) (Fin 2) ℂ) * a * star (v : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ‖a‖ :=
    fun v a ↦ by
      calc ‖(v : Matrix (Fin 2) (Fin 2) ℂ) * a * star (v : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
            ‖(v : Matrix (Fin 2) (Fin 2) ℂ) * a‖ * ‖star (v : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
            norm_mul_le _ _
        _ ≤ ‖(v : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖a‖ * ‖star (v : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
            gcongr
            exact norm_mul_le _ _
        _ = ‖a‖ := by
            rw [norm_star, CStarRing.norm_coe_unitary, one_mul, mul_one]
  have h52 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 := by
    intro p
    refine (norm_plaquetteHolonomy_sub_one_le_four_mul (Pi.single · 1) U hUl p).trans ?_
    rw [e2]
    linarith
  have hYn2 : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 4 * t := fun l ↦ by
    rw [hYB l, AddSubgroupClass.coe_sub]
    have h₁ := hφn l.site (l.site + Pi.single l.dir 1)
    have h₂ : ‖((B l : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
        2 * t := (hBn l).trans hτt
    refine (norm_sub_le _ _).trans ?_
    rw [AddSubgroupClass.coe_sub]
    linarith
  have hYn : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ e := fun l ↦ by
    have := hYn2 l
    rw [he]
    linarith
  have hgrad : ∀ (ν' : Fin 2) (l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)),
      ‖covariantGrad (Pi.single · 1) 1 U (fun l ↦ (Y l : Matrix (Fin 2) (Fin 2) ℂ)) ν' l‖ ≤
        e * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ := by
    intro ν' l
    rw [covariantGrad_apply, inv_one, one_smul, h2i, he]
    refine (norm_sub_le _ _).trans
      ((add_le_add ((hconj _ _).trans (hYn2 _)) (hYn2 l)).trans ?_)
    linarith
  have hv1 : 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 56 := by
    norm_num [coarsePlaquetteRadius]
  have hv2 : 12 * Fintype.card (Fin 2) ^ 2 + 2 * Fintype.card (Fin 2) + 4 ≤ 56 := by
    norm_num
  have hv3 : 2 * ((2 * Fintype.card (Fin 2) + 3) * 2 + 1) ≤ 2 * 56 := by
    norm_num
  have hy : towerIndex 2 56 2 1 (0 : Fin 2 → ZMod (towerSize 2 56 2)) = c.site := by
    subst hc
    rfl
  have hconcl := H 56 2 hv1 hv2 hv3 U 1 (by norm_num) c 0 hy (fun p _ ↦ h52 p) Y e he0.le
    (fun l _ ↦ hYn l) (fun ν' l _ ↦ hgrad ν' l) hec (fun _ ↦ X)
  -- (3.79) between `U` and `1` at the row: the curvature moves the row by at most `C₇₉ τ S`
  have hsum : ∀ s : Finset (LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)),
      ∑ _l ∈ s, ‖X‖ ≤ S := fun s ↦ by
    calc ∑ _l ∈ s, ‖X‖ ≤ ∑ _l, ‖X‖ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _
      _ = S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hSdef]
  have hcmp := G (towerSize 2 56 1) 1 U c hτ0.le hτr
    (fun _ _ ↦ by
      rw [pathHolonomy_one]
      simp [hr0.le])
    (fun l _ _ ↦ by
      have := (hUl l).trans (mul_le_of_le_one_right hτ0.le (by linarith))
      simpa using this) (fun _ ↦ X)
  have hcmp' := hcmp.trans (mul_le_mul_of_nonneg_left (hsum _) (mul_nonneg hC₇₉0 hτ0.le))
  -- the left side is positive
  have key : ∀ a b z : Matrix (Fin 2) (Fin 2) ℂ, ‖a - z‖ = ν → ‖b - z‖ ≤ C₇₉ * τ * S →
      0 < ‖a - b‖ := fun a b z ha hb ↦ by
    have h := norm_sub_norm_le (a - z) (b - z)
    have e' : (a - z) - (b - z) = a - b := by abel
    rw [e'] at h
    linarith
  have hcmpT : ‖(towerBlockSumAverage contourFamily U 1 (fun _ ↦ X) c :
      Matrix (Fin 2) (Fin 2) ℂ) - towerBlockSumAverage contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) 1 (fun _ ↦ X) c‖ ≤ C₇₉ * τ * S := by
    rw [towerBlockSumAverage_apply_eq_stepBlockSumAverage_of_succ (L := 2) (N := 56) (i := 1)
        contourFamily U (fun _ ↦ X) c,
      towerBlockSumAverage_apply_eq_stepBlockSumAverage_of_succ (L := 2) (N := 56) (i := 1)
        contourFamily 1 (fun _ ↦ X) c]
    exact hcmp'
  have hpos : 0 < ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) 1
      (fun _ ↦ X) c : Matrix (Fin 2) (Fin 2) ℂ) -
      towerBlockSumAverageNormalized contourFamily U 1 (fun _ ↦ X) c‖ := by
    rw [hTV, coe_towerBlockSumAverageNormalized_apply, coe_towerBlockSumAverageNormalized_apply,
      ← smul_sub, norm_smul]
    exact mul_pos (norm_pos_iff.2 (by positivity)) (key _ _ _ hν.symm hcmpT)
  exact ⟨hDsa, hXsa, hTX, hτ0, hcurvU, hw1, hwX, hin0, hin1, hTV, hnpg, hv1, hv2, hv3,
    by norm_num, hy, fun p _ ↦ h52 p, he0.le, fun l _ ↦ hYn l, fun ν' l _ ↦ hgrad ν' l, hec, hpos,
    lt_of_lt_of_le hpos hconcl, hconcl⟩

end LatticeGauge
