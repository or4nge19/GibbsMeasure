/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChainOfClasses

/-!
# Data for the chain of classes

Displayed data at which every hypothesis of `AbelianGauge.le_sub_of_chainOfClasses` and of
`AbelianGauge.half_le_and_le_two_of_chainOfClasses` holds, with the function
`φ(m) = m + m²/100`, which is not affine:

* `AbelianGauge.le_sub_of_chainOfClasses_datum`: the points `top_j = 4^{-j}`, `j ≤ 2`;
* `AbelianGauge.half_le_and_le_two_of_chainOfClasses_datum`: `L = 4`, `h = 1`, `mbar = 1`,
  `J = 2`, the anchor at `m_♭ = 1/16`.
* `AbelianGauge.half_le_of_chainOfClasses_ceiling_datum`: `L = 4`, `ε = 1/20`, `ē = 48^{-20}`,
  `e = ē/10`, `mbar = 1`, `φ(m) = m + m²/1000`, every hypothesis of
  `AbelianGauge.half_le_of_chainOfClasses_ceiling` proved.
-/

@[expose] public section

namespace AbelianGauge

/-- **The hypotheses of the chain of classes hold together at a displayed datum**
(QED3_supplement.tex 4c4750b, proof of Theorem 6.1, Step 2): `J = 2`, `top_j = 4^{-j}`,
`κ_j = 1/48`, `ω_j = 4^{-(j+1)}/384` and `φ(m) = m + m²/100` satisfy every hypothesis of
`le_sub_of_chainOfClasses` (the conjuncts, in order), and the right side of its conclusion is
`φ(1) - φ(1/16) = 4851/5120 ≠ 0`. -/
theorem le_sub_of_chainOfClasses_datum :
    (∀ j < 2, ((4 : ℝ) ^ (j + 1))⁻¹ < ((4 : ℝ) ^ j)⁻¹) ∧ (∀ j < 2, (0 : ℝ) ≤ 1 / 48) ∧
      (∀ j < 2, (1 / 48 : ℝ) ≤ 1) ∧ (∀ j < 2, (0 : ℝ) < ((4 : ℝ) ^ (j + 1))⁻¹ / 384) ∧
      (∀ j < 2, ∀ m' m'' : ℝ, ((4 : ℝ) ^ (j + 1))⁻¹ < m' → m' < m'' → m'' ≤ ((4 : ℝ) ^ j)⁻¹ →
        |m'' + m'' ^ 2 / 100 - (m' + m' ^ 2 / 100) - (m'' - m')| ≤
          1 / 48 * ((m'' - m') + ((4 : ℝ) ^ (j + 1))⁻¹ / 384)) ∧
      (∀ j < 2, ∀ m : ℝ, ((4 : ℝ) ^ (j + 1))⁻¹ < m → m ≤ ((4 : ℝ) ^ j)⁻¹ →
        m - ((4 : ℝ) ^ (j + 1))⁻¹ ≤ ((4 : ℝ) ^ (j + 1))⁻¹ / 384 / 2 →
        -(((4 : ℝ) ^ (j + 1))⁻¹ / 384 / 6) ≤
          m + m ^ 2 / 100 - (((4 : ℝ) ^ (j + 1))⁻¹ + ((4 : ℝ) ^ (j + 1))⁻¹ ^ 2 / 100)) ∧
      ((4 : ℝ) ^ 0)⁻¹ + ((4 : ℝ) ^ 0)⁻¹ ^ 2 / 100 -
        (((4 : ℝ) ^ 2)⁻¹ + ((4 : ℝ) ^ 2)⁻¹ ^ 2 / 100) = 4851 / 5120 := by
  refine ⟨fun j _ ↦ ?_, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun j _ ↦ by positivity, ?_, ?_, by norm_num⟩
  · refine inv_strictAnti₀ (by positivity) ?_
    rw [pow_succ]
    have : (0 : ℝ) < 4 ^ j := by positivity
    linarith
  · intro j _ m' m'' h1 h2 h3
    have hc : (0 : ℝ) < ((4 : ℝ) ^ (j + 1))⁻¹ := by positivity
    have hle : ((4 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hω : (0 : ℝ) < ((4 : ℝ) ^ (j + 1))⁻¹ / 384 := by positivity
    have hp1 : 0 ≤ (m'' - m') * (m'' + m') := mul_nonneg (by linarith) (by linarith)
    have hp2 := mul_le_mul_of_nonneg_left (show m'' + m' ≤ 2 by linarith)
      (show 0 ≤ m'' - m' by linarith)
    rw [abs_le]
    constructor <;> linarith
  · intro j _ m h1 _ _
    have hc : (0 : ℝ) < ((4 : ℝ) ^ (j + 1))⁻¹ := by positivity
    have hω : (0 : ℝ) < ((4 : ℝ) ^ (j + 1))⁻¹ / 384 := by positivity
    have hp : 0 ≤ (m - ((4 : ℝ) ^ (j + 1))⁻¹) * (m + ((4 : ℝ) ^ (j + 1))⁻¹) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- **The hypotheses of the two-sided bound hold together at a displayed datum**
(QED3_supplement.tex 4c4750b, Theorem 6.1 (a)): `L = 4`, `h = 1`, `mbar = 1`, `g = 1`,
`x = 1/48`, `A = 0`, `B = 1/16`, `u = 1/100`, `J = 2`, `κ_j = 1/48`,
`ω_j = (1/48)/(8 · 4^{j+1})` and `φ(m) = m + m²/100` satisfy every hypothesis of
`half_le_and_le_two_of_chainOfClasses` (the conjuncts, in order); both sides of its conclusion
are non-zero: `φ(1) = 101/100`. -/
theorem half_le_and_le_two_of_chainOfClasses_datum :
    (4 : ℝ) ≤ 4 ∧ (0 : ℝ) < 1 ∧ ((4 : ℝ) * 1)⁻¹ < 1 ∧ (1 : ℝ) ≤ (1 : ℝ)⁻¹ ∧ (1 : ℝ) ≤ 1 ∧
      2 * (1 : ℝ) ≤ 4 ∧ (0 : ℝ) ≤ 1 / 48 ∧ (∀ j ≤ 2, (0 : ℝ) ≤ 1 / 48) ∧
      (∀ j ≤ 2, (1 / 48 : ℝ) ≤ 1 / 48) ∧ (∀ j < 2, (1 / 48 : ℝ) ≤ 1 ^ j * (1 / 48)) ∧
      (∀ j ≤ 2, (0 : ℝ) < 1 / 48 / (8 * ((4 : ℝ) ^ (j + 1) * 1))) ∧
      (∀ j ≤ 2, 1 / 48 / (8 * ((4 : ℝ) ^ (j + 1) * 1)) ≤ 1 / 48 / (8 * ((4 : ℝ) ^ (j + 1) * 1))) ∧
      (∀ j ≤ 2, ∀ m' m'' : ℝ, ((4 : ℝ) ^ (j + 1) * 1)⁻¹ < m' → m' < m'' →
        m'' ≤ ((4 : ℝ) ^ j * 1)⁻¹ →
        |m'' + m'' ^ 2 / 100 - (m' + m' ^ 2 / 100) - (m'' - m')| ≤
          1 / 48 * ((m'' - m') + 1 / 48 / (8 * ((4 : ℝ) ^ (j + 1) * 1)))) ∧
      (∀ j < 2, ∀ m : ℝ, ((4 : ℝ) ^ (j + 1) * 1)⁻¹ < m → m ≤ ((4 : ℝ) ^ j * 1)⁻¹ →
        m - ((4 : ℝ) ^ (j + 1) * 1)⁻¹ ≤ 1 / 48 / (8 * ((4 : ℝ) ^ (j + 1) * 1)) / 2 →
        -(1 / 48 / (8 * ((4 : ℝ) ^ (j + 1) * 1)) / 6) ≤
          m + m ^ 2 / 100 - (((4 : ℝ) ^ (j + 1) * 1)⁻¹ + ((4 : ℝ) ^ (j + 1) * 1)⁻¹ ^ 2 / 100)) ∧
      -(0 : ℝ) ≤ ((4 : ℝ) ^ 2 * 1)⁻¹ + ((4 : ℝ) ^ 2 * 1)⁻¹ ^ 2 / 100 ∧
      ((4 : ℝ) ^ 2 * 1)⁻¹ ≤ 1 / 16 ∧ (0 : ℝ) + 3 * (1 / 16) ≤ 1 / 4 ∧
      (1 : ℝ) + 1 ^ 2 / 100 ≤ 1 * (1 + 1 / 100) ∧ (1 / 100 : ℝ) ≤ 1 ∧
      (1 : ℝ) + 1 ^ 2 / 100 = 101 / 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num,
    fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp, fun _ _ ↦ by positivity,
    fun _ _ ↦ le_rfl, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  · intro j _ m' m'' h1 h2 h3
    have hc : (0 : ℝ) < ((4 : ℝ) ^ (j + 1) * 1)⁻¹ := by positivity
    have hle : ((4 : ℝ) ^ j * 1)⁻¹ ≤ 1 := by
      rw [mul_one]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hω : (0 : ℝ) < 1 / 48 / (8 * ((4 : ℝ) ^ (j + 1) * 1)) := by positivity
    have hp1 : 0 ≤ (m'' - m') * (m'' + m') := mul_nonneg (by linarith) (by linarith)
    have hp2 := mul_le_mul_of_nonneg_left (show m'' + m' ≤ 2 by linarith)
      (show 0 ≤ m'' - m' by linarith)
    rw [abs_le]
    constructor <;> linarith
  · intro j _ m h1 _ _
    have hc : (0 : ℝ) < ((4 : ℝ) ^ (j + 1) * 1)⁻¹ := by positivity
    have hω : (0 : ℝ) < 1 / 48 / (8 * ((4 : ℝ) ^ (j + 1) * 1)) := by positivity
    have hp : 0 ≤ (m - ((4 : ℝ) ^ (j + 1) * 1)⁻¹) * (m + ((4 : ℝ) ^ (j + 1) * 1)⁻¹) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- **The hypotheses of the chain below a ceiling hold together at a displayed datum**
(QED3_supplement.tex 4c4750b, proof of Theorem 6.1): `L = 4`, `ε = 1/20`, `ē = 48^{-20}`,
`e = ē/10`, `m̄ = 1`, `C_W = 0`, the class constants `e_i = e 2^i` and
`ω_i = e_i^{3/4-9ε}/(8 · 4^{i+1})` and `φ(m) = m + m²/1000`, which is not affine: the term below
applies `half_le_of_chainOfClasses_ceiling` with every hypothesis proved at this datum (the
classes `i ≤ 3` lie below the ceiling, so (M), (J) and the anchor are exercised). -/
theorem half_le_of_chainOfClasses_ceiling_datum :
    (1 : ℝ) / 2 ≤ 1 + 1 ^ 2 / 1000 := by
  have hē : (0 : ℝ) < (1 / 48) ^ 20 := by positivity
  have he : (0 : ℝ) < (1 / 48) ^ 20 / 10 := by positivity
  have h4 : ∀ i : ℕ, (1 : ℝ) ≤ Real.sqrt (((4 : ℕ) : ℝ) ^ i) := fun i ↦
    Real.le_sqrt_of_sq_le (by rw [one_pow]; exact one_le_pow₀ (by norm_num))
  have hκ : ∀ i : ℕ, (1 / 500 : ℝ) ≤
      ((1 / 48 : ℝ) ^ 20 / 10 * Real.sqrt (((4 : ℕ) : ℝ) ^ i)) ^ (1 / 20 : ℝ) := by
    intro i
    have h1 : ((1 : ℝ) / 500) ^ 20 ≤ (1 / 48 : ℝ) ^ 20 / 10 * Real.sqrt (((4 : ℕ) : ℝ) ^ i) :=
      calc ((1 : ℝ) / 500) ^ 20 ≤ (1 / 48 : ℝ) ^ 20 / 10 := by norm_num
        _ ≤ _ := le_mul_of_one_le_right he.le (h4 i)
    calc (1 / 500 : ℝ) = (((1 : ℝ) / 500) ^ 20) ^ ((20 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ ((1 / 48 : ℝ) ^ 20 / 10 * Real.sqrt (((4 : ℕ) : ℝ) ^ i)) ^ ((20 : ℕ) : ℝ)⁻¹ :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = _ := by
          congr 1
          norm_num
  refine half_le_of_chainOfClasses_ceiling (φ := fun m ↦ m + m ^ 2 / 1000)
    (es := fun i ↦ (1 / 48 : ℝ) ^ 20 / 10 * Real.sqrt (((4 : ℕ) : ℝ) ^ i))
    (ω := fun i ↦ ((1 / 48 : ℝ) ^ 20 / 10 * Real.sqrt (((4 : ℕ) : ℝ) ^ i)) ^
      (3 / 4 - 9 * (1 / 20) : ℝ) / (8 * ((4 : ℕ) : ℝ) ^ (i + 1)))
    (L := 4) (mbar := 1) (e := (1 / 48) ^ 20 / 10) (ε := 1 / 20) (CW := 0) (ē := (1 / 48) ^ 20)
    le_rfl (by norm_num) (by norm_num) he hē one_pos le_rfl le_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    refine ⟨by positivity, le_rfl, ?_⟩
    calc ((1 / 48 : ℝ) ^ 20 / 10 * Real.sqrt (((4 : ℕ) : ℝ) ^ i)) ^ (1 / 20 : ℝ) ≤
          ((1 / 48 : ℝ) ^ 20) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hi (by norm_num)
      _ = ((1 / 48 : ℝ) ^ 20) ^ ((20 : ℕ) : ℝ)⁻¹ := by
          congr 1
          norm_num
      _ = 1 / 48 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  · intro i _
    exact ⟨by positivity, le_rfl⟩
  · intro i _ m' m'' h1 h2 h3
    have hm'0 : 0 < m' := lt_trans (by positivity) h1
    have hm''1 : m'' ≤ 1 := h3.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have hω0 : 0 ≤ ((1 / 48 : ℝ) ^ 20 / 10 * Real.sqrt (((4 : ℕ) : ℝ) ^ i)) ^
        (3 / 4 - 9 * (1 / 20) : ℝ) / (8 * ((4 : ℕ) : ℝ) ^ (i + 1)) := by positivity
    have hκ0 := hκ i
    have hp1 : 0 ≤ (m'' - m') * (m'' + m') := mul_nonneg (by linarith) (by linarith)
    have hp2 := mul_le_mul_of_nonneg_left (show m'' + m' ≤ 2 by linarith)
      (show 0 ≤ m'' - m' by linarith)
    have hp3 := mul_le_mul_of_nonneg_right hκ0 (show 0 ≤ m'' - m' by linarith)
    have hp4 := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 500).trans hκ0) hω0
    rw [abs_le]
    constructor <;> nlinarith
  · intro i _ x h1 _ _
    have hb : (0 : ℝ) < (((4 : ℕ) : ℝ) ^ (i + 1))⁻¹ := by positivity
    have hω0 : 0 ≤ ((1 / 48 : ℝ) ^ 20 / 10 * Real.sqrt (((4 : ℕ) : ℝ) ^ i)) ^
        (3 / 4 - 9 * (1 / 20) : ℝ) / (8 * ((4 : ℕ) : ℝ) ^ (i + 1)) := by positivity
    have hp : 0 ≤ (x - (((4 : ℕ) : ℝ) ^ (i + 1))⁻¹) * (x + (((4 : ℕ) : ℝ) ^ (i + 1))⁻¹) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · intro i _ _
    rw [zero_mul, neg_zero]
    positivity
  · refine Real.le_sqrt_of_sq_le ?_
    norm_num

end AbelianGauge

/-- info: 'AbelianGauge.half_le_of_chainOfClasses_ceiling_datum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.half_le_of_chainOfClasses_ceiling_datum
