/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageSecondInequality
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistLayerWitness

/-!
# A witness of the one-row bound under both inequalities, with a positive left side, at `M₂(ℂ)`

Said first, what this does NOT show: a background with curvature (the background is `1`, so
every plaquette is `1`, and the twisted field is the gauge transform of `1` by `exp (i φ)`, which
the proof uses and the statement does not display); more than one datum (`d = 2` with `Fin 2`,
`L = 2`, `N = 56`, depth `K = 2`, level `1`, the colour algebra of the complex `2 × 2` matrices
with the `L²` operator norm); the size of the left side against the right side (both are shown
positive, nothing more); the region form under (3.35), (3.37) of CMP 99b (PDF p. 396); the
complex form.

What it shows, for the one-row statement
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality` of
`LF/StepChartAtNewAverageSecondInequality`, at its own constants `ε`, `c₀`, `C` (named by their
defining equations, the choices of its own proof), at a NON-COMMUTATIVE finite-dimensional colour
algebra: every hypothesis of the theorem at the displayed datum, as a conjunct (the three volume
conditions, `1 ≤ 2`, `towerIndex y = c₋`, the plaquette bound (52) on the ball, `0 ≤ e`, the first
and the second inequality on the ball `+ 1`, `e 2 ≤ c₀`), the conclusion, and that its left side,
hence its right side, is POSITIVE. At the commutative algebra `ℂ` the left side is `0` in this
regime (by hand, not compiled: the conjugations inside the block-sum averages are trivial there).

* `norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_matrix_witness`
-/

@[expose] public section

open Complex Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- Said first, what it does NOT show: a background with curvature (`U = 1`; the twisted field
is a pure gauge of `1`, used in the proof, not displayed); one datum; the size of the left side
against the right side (both are only shown positive); the region form under (3.35), (3.37) of
CMP 99b (PDF p. 396); the complex form.

**A witness, in the form that names the constants and shows every hypothesis, of the one-row
bound under both inequalities, with a POSITIVE left side at a non-commutative algebra**: with
`ε`, `c₀`, `C` the constants of
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality` (its own
choices, named by the equations `hε`, `hc₀`, `hC`), at `ι = Fin 2`, `L = 2`,
`A = Matrix (Fin 2) (Fin 2) ℂ` (the `L²` operator norm), `N = 56`, `K = 2`, level `1`, and the
datum displayed by the equations `hc`, `hU`, `ht`, `hT`, `hX`, `hφ`, `he`, `hY`, `hZ`: the row
`c = ⟨towerIndex 0, 0⟩` of level `1` and the fine site `y = 0`; the background `U = 1`;
`t = min c₀ 1 / 16`; `T = diag (t, -t)` and `X = !![0, 1; 1, 0]`, both shown self-adjoint, with
`T X ≠ X T`; `φ` equal to `0` at the embedded site of `c₋` and to `T` elsewhere; the twist
`Y(l) = φ(l₋) - φ(l₊)`; `e = 8 t`; the constant field `Z = X`. The three volume conditions,
`1 ≤ 2`, `towerIndex y = c₋`, the plaquette bound (52) at `ε` on the ball of radius `ρ 2`,
`0 ≤ e`, the first and the second inequality on the links within `ρ 2 + 1` of `y`, and
`e 2 ≤ c₀` hold; the left side of the conclusion is positive, its right side is positive, and the
conclusion holds at `Z`. -/
theorem norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_matrix_witness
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
    (U : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) (hU : U = 1)
    (t : ℝ) (ht : t = min c₀ 1 / 16) (T X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
    (hT : (T : Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun k ↦ ((![t, -t] k : ℝ) : ℂ))
    (hX : (X : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0])
    (φ : (Fin 2 → ZMod (towerSize 2 56 2)) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
    (hφ : φ = fun x : Fin 2 → ZMod (towerSize 2 56 2) ↦
      if x = levelEmbedN 2 56 2 1 c.site then 0 else T)
    (e : ℝ) (he : e = 8 * t) (Y Z : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 56 2)
    (hY : Y = fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) ↦
      φ l.site - φ (l.site + (Pi.single l.dir 1 : Fin 2 → ZMod (towerSize 2 56 2))))
    (hZ : Z = fun _ ↦ X) :
    (diagonal fun k ↦ ((![t, -t] k : ℝ) : ℂ)) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (T : Matrix (Fin 2) (Fin 2) ℂ) * X ≠ X * T ∧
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
  subst hU hZ
  -- the numbers
  have ht0 : 0 < t := by
    rw [ht]
    exact div_pos (lt_min hc₀0 one_pos) (by norm_num)
  have ht1 : t ≤ 1 / 16 := by
    rw [ht]
    have := min_le_right c₀ 1
    linarith
  have he0 : 0 < e := by
    rw [he]
    linarith
  have e3 : ((2 : ℕ) : ℝ) ^ (2 - 1) = 2 := by norm_num
  have h2i : (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ = 1 / 2 := by norm_num
  have hec : e * ((2 : ℕ) : ℝ) ^ (2 - 1) ≤ c₀ := by
    rw [e3, he, ht]
    have := min_le_left c₀ 1
    linarith
  -- the generator `T = diag (t, -t)` and `X = !![0, 1; 1, 0]`
  set w : Fin 2 → ℝ := ![t, -t] with hw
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
    have h' : t = -t := Complex.ofReal_injective h01
    linarith
  have hTn : ‖(T : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 * t := by
    have h1 := sq_l2_opNorm_le_re_trace_star_mul_self D
    rw [re_trace_star_mul_self_eq_sum] at h1
    have h2 : ∑ j, ∑ i, ‖D i j‖ ^ 2 = 2 * t ^ 2 := by
      simp [hD, hw, Fin.sum_univ_two, diagonal_apply]
      ring
    rw [h2] at h1
    rw [hT]
    nlinarith [norm_nonneg D, sq_nonneg t]
  -- the field `φ`, the gauge `u = exp (i φ)` and the twist, its lattice gradient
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
    fun x ↦ selfAdjoint.expUnitary (φ x)
  have hu : u (levelEmbedN 2 56 2 1 c.site) = 1 := by
    change selfAdjoint.expUnitary (φ (levelEmbedN 2 56 2 1 c.site)) = 1
    rw [hφ0, selfAdjoint.expUnitary_zero]
  have hug : ∀ x, x ≠ levelEmbedN 2 56 2 1 c.site → u x = selfAdjoint.expUnitary T :=
    fun x hx ↦ by
      change selfAdjoint.expUnitary (φ x) = selfAdjoint.expUnitary T
      rw [hφa x hx]
  have hY' : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      Y l = φ l.site - φ (l.site + Pi.single l.dir 1) := fun l ↦ by
    rw [hY]
  have hYn2 : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 * t := fun l ↦ by
    rw [hY' l, AddSubgroupClass.coe_sub]
    exact hφn _ _
  have hYn : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖(Y l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ e := fun l ↦ by
    have := hYn2 l
    rw [he]
    linarith
  have hTV : twistField (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) Y =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 := by
    funext l
    rw [gaugeTransform_apply]
    simp only [twistField, Pi.one_apply, mul_one]
    change selfAdjoint.expUnitary (Y l) = selfAdjoint.expUnitary (φ l.site) *
      (selfAdjoint.expUnitary (φ (l.site + Pi.single l.dir 1)))⁻¹
    have hcm : Commute ((φ l.site - φ (l.site + Pi.single l.dir 1) :
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
        (φ (l.site + Pi.single l.dir 1)) := by
      rw [AddSubgroupClass.coe_sub]
      exact (hcomm l.site (l.site + Pi.single l.dir 1)).sub_left (Commute.refl _)
    rw [hY', eq_mul_inv_iff_mul_eq, ← Commute.expUnitary_add hcm, sub_add_cancel]
  -- `exp (i T)` does not fix `X`: the entries `(0, 1)` of `X g` and `g X` are `e^{-i t}`, `e^{i t}`
  set d : Fin 2 → ℂ := fun k ↦ Complex.exp (I * (w k : ℂ))
  have hgd : ((selfAdjoint.expUnitary T : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = diagonal d := by
    rw [selfAdjoint.expUnitary_coe, hT]
    exact exp_I_smul_diagonal_ofReal w
  have hXg : (((selfAdjoint.expUnitary T)⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) *
      star (((selfAdjoint.expUnitary T)⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) ≠ X := by
    intro hcj
    set g : unitary (Matrix (Fin 2) (Fin 2) ℂ) := selfAdjoint.expUnitary T
    have hgi : ((g⁻¹ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        star (g : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [hgi, star_star] at hcj
    have hXc : (X : Matrix (Fin 2) (Fin 2) ℂ) * g = g * X := by
      calc (X : Matrix (Fin 2) (Fin 2) ℂ) * g =
            ((g : Matrix (Fin 2) (Fin 2) ℂ) * star (g : Matrix (Fin 2) (Fin 2) ℂ)) * X * g := by
            rw [Unitary.mul_star_self_of_mem g.2, one_mul]
        _ = g * (star (g : Matrix (Fin 2) (Fin 2) ℂ) * X * g) := by
            simp only [mul_assoc]
        _ = g * X := by rw [hcj]
    have h01 : ((X : Matrix (Fin 2) (Fin 2) ℂ) * g) 0 1 =
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * X) 0 1 := by
      rw [hXc]
    rw [hgd, mul_diagonal, diagonal_mul, hX01, one_mul, mul_one] at h01
    have e0 : (d 0).im = Real.sin t := by
      change (Complex.exp (I * ((t : ℝ) : ℂ))).im = Real.sin t
      rw [mul_comm]
      exact exp_ofReal_mul_I_im t
    have e1 : (d 1).im = Real.sin (-t) := by
      change (Complex.exp (I * ((-t : ℝ) : ℂ))).im = Real.sin (-t)
      rw [mul_comm]
      exact exp_ofReal_mul_I_im (-t)
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])
    have him := congrArg Complex.im h01
    rw [e0, e1, Real.sin_neg] at him
    linarith
  have h1 : (1 : ZMod (towerSize 2 56 2)) ≠ 0 := by decide
  have hcore := coe_towerBlockSumAverage_gaugeTransform_one_ne (ι := Fin 2)
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl (N := 56) (K := 2) (i := 1) (by norm_num) h1
    c u (selfAdjoint.expUnitary T) hu hug X hXg
  -- the hypotheses of the one-row statement at the datum
  have h52 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ ^ 2 := fun p ↦
    (norm_plaquetteHolonomy_one_sub_one_le _ p).trans (mul_nonneg hε0.le (by positivity))
  have hgrad : ∀ (ν : Fin 2) (l : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2)),
      ‖covariantGrad (Pi.single · 1) 1
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ))
        (fun l ↦ (Y l : Matrix (Fin 2) (Fin 2) ℂ)) ν l‖ ≤ e * (((2 : ℕ) : ℝ) ^ (2 - 1))⁻¹ := by
    intro ν l
    rw [covariantGrad_one, latticeGrad_apply, inv_one, one_smul, h2i, he]
    refine (norm_sub_le _ _).trans ((add_le_add (hYn2 _) (hYn2 _)).trans ?_)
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
  have hconcl := H 56 2 hv1 hv2 hv3
    (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) 1 (by norm_num) c 0 hy (fun p _ ↦ h52 p) Y e he0.le
    (fun l _ ↦ hYn l) (fun ν l _ ↦ hgrad ν l) hec (fun _ ↦ X)
  -- the left side is positive
  have hpos : 0 < ‖(towerBlockSumAverageNormalized contourFamily (twistField
      (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) Y) 1 (fun _ ↦ X) c : Matrix (Fin 2) (Fin 2) ℂ) -
      towerBlockSumAverageNormalized contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 56 2)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) 1 (fun _ ↦ X) c‖ := by
    rw [hTV, coe_towerBlockSumAverageNormalized_apply, coe_towerBlockSumAverageNormalized_apply,
      ← smul_sub, norm_smul]
    exact mul_pos (norm_pos_iff.2 (by positivity)) (norm_pos_iff.2 (sub_ne_zero.2 hcore))
  exact ⟨hDsa, hXsa, hTX, hv1, hv2, hv3, by norm_num, hy, fun p _ ↦ h52 p, he0.le,
    fun l _ ↦ hYn l, fun ν l _ ↦ hgrad ν l, hec, hpos, lt_of_lt_of_le hpos hconcl, hconcl⟩

end LatticeGauge
