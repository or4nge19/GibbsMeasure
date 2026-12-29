/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageSecondInequality
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationCounterexample
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistLayerWitness
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepBackgroundLocality

/-!
# A witness of the one-row bound under both inequalities at a curved background, at `M₂(ℂ)`

RV152-a. A witness in the form that names the constants by choice, with the ten hypotheses of
the one-row statement as conjuncts and a positive left side. The background is curved inside the
ball of the hypotheses and is 1 on the links the row reads; the twisted field is a pure gauge of
1. The left side is the left side at the background 1 with a pure-gauge twist (a conjunct): the
conclusion does not read the curvature. This is a witness that the hypotheses hold at a curved
background, not a witness of the bound at a curved background or at a curved twisted field.

Said first: THE CURVATURE IS A SPECTATOR. The background has a plaquette that is not `1` and not
central, and the twist is not a pure gauge of the background, but the row does not read the
curvature: the curved link lies outside the two blocks of the row, and at depth one the row reads
the background only on the links of these blocks
(`towerBlockSumAverage_apply_congr_background_of_succ`). So the row of the block-sum average at the
background equals the row at the background `1` (a conjunct below), and the left side is the left
side at the background `1` with the pure-gauge twist of
`norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_matrix_witness`. The
curvature is seen by the hypotheses (52) and the second inequality on the ball, not by the left
side of the conclusion. Not shown either: more than one datum (`d = 2` with `Fin 2`, `L = 2`,
`N = 56`, depth `K = 2`, level `1`, the colour algebra of the complex `2 × 2` matrices with the
`L²` operator norm); the size of the left side against the right side (both are shown positive,
nothing more); the region form under (3.35), (3.37) of CMP 99b (PDF p. 396); the complex form.

What it shows, for the one-row statement
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality` of
`LF/StepChartAtNewAverageSecondInequality`, at its own constants `ε`, `c₀`, `C` (named by their
defining equations, the choices of its own proof): at a background `U` equal to `exp (i T)` on one
fine link and to `1` elsewhere, with the plaquette `exp (i T)` that does not commute with `X`, and
a twist `Y` whose twisted field is FLAT (a pure gauge of `1`), so that `exp (i Y) U` is not a gauge
transform of `U`: every hypothesis of the theorem at the displayed datum, as a conjunct, the
conclusion, and that its left side, hence its right side, is POSITIVE.

* `norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_curved_witness`
-/

@[expose] public section

open Finset Complex Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- RV152-a. A witness in the form that names the constants by choice, with the ten hypotheses of
the one-row statement as conjuncts and a positive left side. The background is curved inside the
ball of the hypotheses and is 1 on the links the row reads; the twisted field is a pure gauge of
1. The left side is the left side at the background 1 with a pure-gauge twist (a conjunct): the
conclusion does not read the curvature. This is a witness that the hypotheses hold at a curved
background, not a witness of the bound at a curved background or at a curved twisted field.

Said first: THE CURVATURE IS A SPECTATOR. The curved link `⟨(0, 8), 0⟩` lies outside the two
blocks of the row `c`, which are the only links the row reads at depth one; so the row at `U`
equals the row at `1` (a conjunct) and the left side is the one at the background `1` with a
pure-gauge twist. Also not shown: more than one datum; the size of the left side against the
right side (both are only shown positive); the region form under (3.35), (3.37) of CMP 99b (PDF
p. 396); the complex form.

**A witness, in the form that names the constants and shows every hypothesis, of the one-row
bound under both inequalities at a CURVED background, with a POSITIVE left side**: with `ε`, `c₀`,
`C` the constants of
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality` (its own
choices, named by the equations `hε`, `hc₀`, `hC`), at `ι = Fin 2`, `L = 2`,
`A = Matrix (Fin 2) (Fin 2) ℂ` (the `L²` operator norm), `N = 56`, `K = 2`, level `1`, and the
datum displayed by the equations `hc`, `hs`, `hT`, `hX`, `hU`, `hφ`, `he`, `hY`, `hZ`: the row
`c = ⟨towerIndex 0, 0⟩` of level `1` and the fine site `y = 0`; `s = min (min ε c₀) 1 / 64`;
`T = diag (s, -s)` and `X = !![0, 1; 1, 0]`, both shown self-adjoint, with `T X ≠ X T`; the
background `U = exp (i B T)`, `B` the indicator of the fine link `⟨(0, 8), 0⟩`; `φ` equal to `0`
at the embedded site of `c₋` and to `T` elsewhere; the twist `Y` equal to `-T` on the link
`⟨(0, 8), 0⟩` and to `φ(l₋) - φ(l₊)` elsewhere; `e = 8 s`; the constant field `Z = X`. Shown:
the plaquette of `U` at `(0, 8)` in the directions `0 < 1` is not `1` and does not commute with
`X`; the curved link is outside the two blocks of `c`; `exp (i Y) U` is the gauge transform of `1`
by `exp (i φ)` and is not a gauge transform of `U`; the row `c` of the normalised block-sum
average at `U` equals the row at `1`; the three volume conditions, `1 ≤ 2`, `towerIndex y = c₋`,
the plaquette bound (52) at `ε` on the ball of radius `ρ 2`, `0 ≤ e`, the first and the second
inequality on the links within `ρ 2 + 1` of `y`, and `e 2 ≤ c₀`; the left side of the conclusion
is positive, its right side is positive, and the conclusion holds at `Z`. -/
theorem norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_curved_witness
    (ε c₀ C : ℝ)
    (hε : ε = (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl).choose)
    (hc₀ : c₀ = (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl).choose_spec.2.choose)
    (hC : C = (exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2)
        le_rfl).choose_spec.2.choose_spec.2.choose)
    (c : LatticeLink (Fin 2 → ZMod (towerSize 2 56 1)) (Fin 2))
    (hc : c = ⟨towerIndex 2 56 2 1 0, 0⟩)
    (s : ℝ) (hs : s = min (min ε c₀) 1 / 64) (T X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
    (hT : (T : Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun k ↦ ((![s, -s] k : ℝ) : ℂ))
    (hX : (X : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0])
    (U : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hU : U = lineField T fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
      if l = ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0⟩ then (1 : ℝ) else 0)
    (φ : (Fin 2 → ZMod (towerSize 2 56 2)) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
    (hφ : φ = fun x : Fin 2 → ZMod (towerSize 2 56 2) ↦
      if x = levelEmbedN 2 56 2 1 c.site then 0 else T)
    (e : ℝ) (he : e = 8 * s) (Y Z : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 56 2)
    (hY : Y = fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
      if l = ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0⟩ then -T else
        φ l.site - φ (l.site + (Pi.single l.dir 1 : Fin 2 → ZMod (towerSize 2 56 2))))
    (hZ : Z = fun _ ↦ X) :
    (diagonal fun k ↦ ((![s, -s] k : ℝ) : ℂ)) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (T : Matrix (Fin 2) (Fin 2) ℂ) * X ≠ X * T ∧
    plaquetteHolonomy (Pi.single · 1) U
      ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
    ((plaquetteHolonomy (Pi.single · 1) U
      ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0, 1, Fin.zero_lt_one⟩ :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        (X : Matrix (Fin 2) (Fin 2) ℂ) ≠
      (X : Matrix (Fin 2) (Fin 2) ℂ) * ((plaquetteHolonomy (Pi.single · 1) U
        ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0, 1, Fin.zero_lt_one⟩ :
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ∧
    towerIndex 2 56 2 1 (Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)) ∉
      ({c.site, c.site + Pi.single c.dir 1} : Finset (Fin 2 → ZMod (towerSize 2 56 1))) ∧
    twistField U Y = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (fun x ↦ selfAdjoint.expUnitary (φ x))
      (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ w : (Fin 2 → ZMod (towerSize 2 56 2)) → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      twistField U Y ≠
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U) ∧
    towerBlockSumAverageNormalized contourFamily U 1 Z c =
      towerBlockSumAverageNormalized contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) 1 Z c ∧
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
    (∀ (ν : Fin 2) (l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)),
      torusDist l.site (0 : Fin 2 → ZMod (towerSize 2 56 2)) ≤
        (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 + (10 * Fintype.card (Fin 2) + 10) * ((2 : ℕ) : ℝ) +
          2 * Fintype.card (Fin 2) + 7) * ((2 : ℕ) : ℝ) ^ (2 - 1) + 1 →
      ‖covariantGrad (Pi.single · 1) 1 U (fun l ↦ (Y l : Matrix (Fin 2) (Fin 2) ℂ)) ν l‖ ≤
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
  subst hZ
  -- the numbers
  have hs0 : 0 < s := by
    rw [hs]
    exact div_pos (lt_min (lt_min hε0 hc₀0) one_pos) (by norm_num)
  have hsε : s ≤ ε / 64 := by
    rw [hs]
    have h₁ := min_le_left (min ε c₀) 1
    have h₂ := min_le_left ε c₀
    linarith
  have hsc : s ≤ c₀ / 64 := by
    rw [hs]
    have h₁ := min_le_left (min ε c₀) 1
    have h₂ := min_le_right ε c₀
    linarith
  have hs1 : s ≤ 1 / 64 := by
    rw [hs]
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
  -- the generator `T = diag (s, -s)` and `X = !![0, 1; 1, 0]`
  set w : Fin 2 → ℝ := ![s, -s] with hw
  set D : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun k ↦ (w k : ℂ) with hD
  have hDsa : D ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, hD, diagonal_conjTranspose]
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
    rw [hT, hD, diagonal_mul, mul_diagonal, hX01, mul_one, one_mul] at h01
    have h' : s = -s := Complex.ofReal_injective h01
    linarith
  have hTn : ‖(T : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 * s := by
    have h1 := sq_l2_opNorm_le_re_trace_star_mul_self D
    rw [re_trace_star_mul_self_eq_sum] at h1
    have h2 : ∑ j, ∑ i, ‖D i j‖ ^ 2 = 2 * s ^ 2 := by
      simp [hD, hw, Fin.sum_univ_two, diagonal_apply]
      ring
    rw [h2] at h1
    rw [hT]
    nlinarith [norm_nonneg D, sq_nonneg s]
  have hTn' : ‖T‖ ≤ 2 * s := hTn
  -- `g = exp (i T)` does not commute with `X`: the entries `(0, 1)` are `e^{i s}`, `e^{-i s}`
  set d : Fin 2 → ℂ := fun k ↦ Complex.exp (I * (w k : ℂ))
  have hgd : ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = diagonal d := by
    rw [selfAdjoint.expUnitary_coe, hT]
    exact exp_I_smul_diagonal_ofReal w
  have hgX : ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) ≠
      (X : Matrix (Fin 2) (Fin 2) ℂ) *
        ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
    intro hgx
    have h01 : (((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 =
        ((X : Matrix (Fin 2) (Fin 2) ℂ) *
          ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ)) 0 1 := by
      rw [hgx]
    rw [hgd, diagonal_mul, mul_diagonal, hX01, mul_one, one_mul] at h01
    have e0 : (d 0).im = Real.sin s := by
      change (Complex.exp (I * ((s : ℝ) : ℂ))).im = Real.sin s
      rw [mul_comm]
      exact exp_ofReal_mul_I_im s
    have e1 : (d 1).im = Real.sin (-s) := by
      change (Complex.exp (I * ((-s : ℝ) : ℂ))).im = Real.sin (-s)
      rw [mul_comm]
      exact exp_ofReal_mul_I_im (-s)
    have hsin : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
    have him := congrArg Complex.im h01
    rw [e0, e1, Real.sin_neg] at him
    linarith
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
  -- the field `φ`, the gauge `u = exp (i φ)`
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
  have hφn : ∀ x y, ‖(φ x : Matrix (Fin 2) (Fin 2) ℂ) - φ y‖ ≤ 2 * s := fun x y ↦ by
    rcases hφ' x with h₁ | h₁ <;> rcases hφ' y with h₂ | h₂ <;> rw [h₁, h₂] <;>
      simp only [ZeroMemClass.coe_zero, sub_self, sub_zero, zero_sub, norm_neg, norm_zero] <;>
      linarith [hTn, norm_nonneg (T : Matrix (Fin 2) (Fin 2) ℂ)]
  set u : (Fin 2 → ZMod (towerSize 2 56 2)) → unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun x ↦ selfAdjoint.expUnitary (φ x) with hudef
  have hu : u (levelEmbedN 2 56 2 1 c.site) = 1 := by
    change selfAdjoint.expUnitary (φ (levelEmbedN 2 56 2 1 c.site)) = 1
    rw [hφ0, selfAdjoint.expUnitary_zero]
  have hug : ∀ x, x ≠ levelEmbedN 2 56 2 1 c.site → u x = selfAdjoint.expUnitary T :=
    fun x hx ↦ by
      change selfAdjoint.expUnitary (φ x) = selfAdjoint.expUnitary T
      rw [hφa x hx]
  -- the curved link `⟨(0, 8), 0⟩` lies outside the two blocks of `c`
  have h1 : (1 : ZMod (towerSize 2 56 2)) ≠ 0 := by decide
  have hS : towerIndex 2 56 2 1 (Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)) ∉
      ({c.site, c.site + Pi.single c.dir 1} : Finset (Fin 2 → ZMod (towerSize 2 56 1))) := by
    subst hc
    decide +kernel
  have hS' : towerIndex 2 56 2 1 ((Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)) +
      Pi.single 0 1) ∉
      ({c.site, c.site + Pi.single c.dir 1} : Finset (Fin 2 → ZMod (towerSize 2 56 1))) := by
    subst hc
    decide +kernel
  have hx0 : towerIndex 2 56 2 1 (levelEmbedN 2 56 2 1 c.site) = c.site :=
    towerIndex_levelEmbedN (by norm_num) c.site
  have hfar : ∀ x : Fin 2 → ZMod (towerSize 2 56 2),
      towerIndex 2 56 2 1 x ∉
        ({c.site, c.site + Pi.single c.dir 1} : Finset (Fin 2 → ZMod (towerSize 2 56 1))) →
      x ≠ levelEmbedN 2 56 2 1 c.site := fun x hx hxe ↦
    hx (by rw [hxe, hx0]; exact mem_insert_self _ _)
  -- the values of `U` and `Y`
  have hUs : U ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0⟩ =
      selfAdjoint.expUnitary T := by
    rw [hU]
    simp [lineField]
  have hUo : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      l ≠ ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0⟩ → U l = 1 := fun l hl ↦ by
    rw [hU]
    simp [lineField, hl, selfAdjoint.expUnitary_zero]
  have hYs : Y ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0⟩ = -T := by
    rw [hY]
    simp
  have hYo : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      l ≠ ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0⟩ →
      Y l = φ l.site - φ (l.site + Pi.single l.dir 1) := fun l hl ↦ by
    rw [hY]
    simp [hl]
  -- the twisted field is the gauge transform of `1` by `u`: it is flat
  have hTV : twistField U Y = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u
      (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext l
    rw [gaugeTransform_apply]
    simp only [twistField, Pi.one_apply, mul_one]
    by_cases hl : l = ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0⟩
    · subst hl
      rw [hYs, hUs, ← expUnitary_inv, inv_mul_cancel]
      change (1 : unitary (Matrix (Fin 2) (Fin 2) ℂ)) =
        u (Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)) *
          (u ((Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)) + Pi.single 0 1))⁻¹
      rw [hug _ (hfar _ hS), hug _ (hfar _ hS'), mul_inv_cancel]
    · rw [hUo l hl, mul_one]
      change selfAdjoint.expUnitary (Y l) = selfAdjoint.expUnitary (φ l.site) *
        (selfAdjoint.expUnitary (φ (l.site + Pi.single l.dir 1)))⁻¹
      have hcm : Commute ((φ l.site - φ (l.site + Pi.single l.dir 1) :
          selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
          (φ (l.site + Pi.single l.dir 1)) := by
        rw [AddSubgroupClass.coe_sub]
        exact (hcomm l.site (l.site + Pi.single l.dir 1)).sub_left (Commute.refl _)
      rw [hYo l hl, eq_mul_inv_iff_mul_eq, ← Commute.expUnitary_add hcm, sub_add_cancel]
  have hp1 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) p = 1 := fun p ↦ by
    simp [plaquetteHolonomy, squareHolonomy]
  have hflat : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      plaquetteHolonomy (Pi.single · 1) (twistField U Y) p = 1 := fun p ↦ by
    rw [hTV, plaquetteHolonomy_gaugeTransform, hp1, mul_one, mul_inv_cancel]
  -- the plaquette of `U` at `(0, 8)` is `exp (i T)`
  have hcurl : Abelian.curl (Pi.single · 1)
      (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
        if l = ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0⟩ then (1 : ℝ) else 0)
      ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0, 1, Fin.zero_lt_one⟩ = 1 := by
    rw [Abelian.curl_apply]
    simp [h1]
  have hcurvU : plaquetteHolonomy (Pi.single · 1) U
      ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0, 1, Fin.zero_lt_one⟩ =
        selfAdjoint.expUnitary T := by
    rw [hU, plaquetteHolonomy_lineField, hcurl, one_smul]
  have hpne : plaquetteHolonomy (Pi.single · 1) U
      ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
    rw [hcurvU]
    intro hg1
    apply hgX
    rw [hg1, OneMemClass.coe_one, one_mul, mul_one]
  -- the twisted field is not a gauge transform of `U`
  have hnpg : ∀ v : (Fin 2 → ZMod (towerSize 2 56 2)) → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      twistField U Y ≠
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v U := by
    intro v hv
    have h := norm_plaquetteHolonomy_gaugeTransform_sub_one (e := (Pi.single · 1)) v U
      ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0, 1, Fin.zero_lt_one⟩
    rw [← hv, hflat, OneMemClass.coe_one, sub_self, norm_zero] at h
    exact hpne (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h.symm)))
  -- the row does not read the curvature
  have hloc : towerBlockSumAverageNormalized contourFamily U 1 (fun _ ↦ X) c =
      towerBlockSumAverageNormalized contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) 1 (fun _ ↦ X) c := by
    rw [towerBlockSumAverageNormalized_eq_smul, towerBlockSumAverageNormalized_eq_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply]
    congr 1
    refine towerBlockSumAverage_apply_congr_background_of_succ (i := 1)
      isContourChoice_contourFamily c (fun l h₁ _ ↦ hUo l fun hl ↦ hS ?_) _
    subst hl
    exact h₁
  -- the core: the row at the pure gauge of `1` moves `X`
  have hcore := coe_towerBlockSumAverage_gaugeTransform_one_ne (ι := Fin 2)
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl (N := 56) (K := 2) (i := 1) (by norm_num) h1
    c u (selfAdjoint.expUnitary T) hu hug X hXg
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
  have hlf : ∀ (θ : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) → ℝ),
      (∀ l, |θ l| ≤ 1) → ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) (lineField T θ) p :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 4 * ‖T‖ := by
    intro θ hθ p
    rw [plaquetteHolonomy_lineField]
    refine (Unitary.norm_expUnitary_sub_one_le _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, Abelian.curl_apply]
    have key : ∀ a b c d : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 →
        |a + b - c - d| ≤ 4 := by
      intro a b c d ha hb hc hd
      obtain ⟨ha1, ha2⟩ := abs_le.1 ha
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
      obtain ⟨hc1, hc2⟩ := abs_le.1 hc
      obtain ⟨hd1, hd2⟩ := abs_le.1 hd
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right (key _ _ _ _ (hθ _) (hθ _) (hθ _) (hθ _)) (norm_nonneg _)
  have h52 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 := by
    intro p
    have hθ : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
        |(fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
          if l = ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0⟩ then (1 : ℝ) else 0)
            l| ≤ 1 := fun l ↦ by
      dsimp only
      split_ifs <;> norm_num
    rw [hU]
    refine (hlf _ hθ p).trans ?_
    rw [e2]
    linarith
  have hYn2 : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 * s := fun l ↦ by
    by_cases hl : l = ⟨(Pi.single 1 8 : Fin 2 → ZMod (towerSize 2 56 2)), 0⟩
    · rw [hl, hYs]
      change ‖-(T : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 * s
      rw [norm_neg]
      exact hTn
    · rw [hYo l hl, AddSubgroupClass.coe_sub]
      exact hφn _ _
  have hYn : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ e := fun l ↦ by
    have := hYn2 l
    rw [he]
    linarith
  have hgrad : ∀ (ν : Fin 2) (l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)),
      ‖covariantGrad (Pi.single · 1) 1 U (fun l ↦ (Y l : Matrix (Fin 2) (Fin 2) ℂ)) ν l‖ ≤
        e * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ := by
    intro ν l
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
    (fun l _ ↦ hYn l) (fun ν l _ ↦ hgrad ν l) hec (fun _ ↦ X)
  -- the left side is positive
  have hpos : 0 < ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) 1
      (fun _ ↦ X) c : Matrix (Fin 2) (Fin 2) ℂ) -
      towerBlockSumAverageNormalized contourFamily U 1 (fun _ ↦ X) c‖ := by
    rw [hTV, hloc, coe_towerBlockSumAverageNormalized_apply,
      coe_towerBlockSumAverageNormalized_apply, ← smul_sub, norm_smul]
    exact mul_pos (norm_pos_iff.2 (by positivity)) (norm_pos_iff.2 (sub_ne_zero.2 hcore))
  refine ⟨hDsa, hXsa, hTX, hpne, ?_, hS, hTV, hnpg, hloc, hv1, hv2, hv3, by norm_num, hy,
    fun p _ ↦ h52 p, he0.le, fun l _ ↦ hYn l, fun ν l _ ↦ hgrad ν l, hec, hpos,
    lt_of_lt_of_le hpos hconcl, hconcl⟩
  rw [hcurvU]
  exact hgX

end LatticeGauge
