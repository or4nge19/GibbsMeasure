/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants

/-!
# Terminal charge and Grassmann weights

Write the charge as `exp (-v)`. A single threshold on `v` absorbs the field and Hölder
constants, polynomial stopping volume and inverse mass. It gives the complex contour disc,
the covariance weight, and a small interaction with the terminal mass and activity weights.
The threshold is independent of mesh, volume, connection and pair indices.
-/

@[expose] public section

namespace AbelianGauge

/-- The stopping volume and inverse-mass bounds imply all numerical premises of the contour
interaction estimate, uniformly below one charge ceiling. `D` absorbs the field and Hölder
constants; `d` is the spin count and `P` the polymer counting constant. -/
theorem exists_terminalInteractionThreshold
    {ε L M K C D d bl P : ℝ} (hε : 0 < ε) (hεmax : ε ≤ orderedEpsilon)
    (hL : 0 < L) (hM : 0 < M) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hD : 1 ≤ D) (hKD : 3 * K ≤ D) (hCD : C ≤ D)
    (hd : 0 ≤ d) (hbl : 0 < bl) (hP : 0 ≤ P) :
    ∃ V > 0, ∀ v ≥ V, ∀ J b μ : ℝ,
      0 ≤ J → J ≤ L * M * v ^ 2 → bl ≤ b → b ≤ 1 →
      0 < μ → μ⁻¹ ≤ L * (L * M * v ^ 2) →
      let δ := (1 / 2 : ℝ) * Real.exp (-(1 - ε) * v)
      let a := D⁻¹ * Real.exp ((1 / 4 - ε) * v)
      1 ≤ a ∧
      3 * b * K * a ≤ Real.exp (v / 4) ∧
      b * C * a ≤ Real.exp ((1 / 4 - ε) * v) ∧
      2 * Real.exp ((3 / 4 - 4 * ε) * v) < (292 * δ * K)⁻¹ ∧
      d * J ^ 3 * (b⁻¹ + μ⁻¹) ≤ a ∧
      ∀ m B y t : ℝ, 0 ≤ m → m ≤ Real.exp (-(3 / 4 - 8 * ε) * v) →
        0 ≤ B → B ≤ Real.exp (-(1 / 4 - 7 * ε) * v) →
        0 ≤ y → y ≤ J ^ 3 → 0 ≤ t → t ≤ 1 →
        let R := 584 * (d * J ^ 3) * a ^ 2 * (b + 9 / 2 * b ^ 2 * K) * δ * K * t +
          d * J ^ 3 * m * (3 * b * K * a) ^ 2 + B * P * y
        R ≤ Real.exp (-(1 / 4 - 9 * ε) * v) / 4 ∧ R ≤ 1 / 32 := by
  have hε' : ε ≤ 1 / 200 := hεmax
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  let A : Fin 8 → ℝ := ![D, 292 * K, d * D * (L * M) ^ 3 * bl⁻¹,
    d * D * (L * M) ^ 3 * L ^ 2 * M,
    292 * d * (L * M) ^ 3 * (1 + 9 / 2 * K) * K,
    d * (L * M) ^ 3, P * (L * M) ^ 3, 1]
  let powers : Fin 8 → ℝ := ![0, 0, 6, 8, 6, 6, 6, 0]
  let rates : Fin 8 → ℝ := ![1 / 4 - ε, 1 / 4 + 3 * ε, 1 / 4 - ε,
    1 / 4 - ε, 1 / 4 + 10 * ε, 3 * ε, 2 * ε, 1 / 4 - 9 * ε]
  let budgets : Fin 8 → ℝ := ![1, 1 / 2, 1 / 2, 1 / 2, 1 / 12, 1 / 12, 1 / 12, 1 / 8]
  obtain ⟨V, hV, htail⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le
    A powers rates budgets (by intro i; fin_cases i <;> dsimp [rates] <;> linarith only [hε, hε'])
    (by intro i; fin_cases i <;> norm_num [budgets])
  refine ⟨V, hV, ?_⟩
  intro v hv J b μ hJ hJv hb hb1 hμ hμv δ a
  have hv0 : 0 ≤ v := (hV.trans_le hv).le
  have hb0 : 0 ≤ b := (hbl.trans_le hb).le
  have htails := htail v hv
  have h0 := htails 0
  have h1 := htails 1
  have h2 := htails 2
  have h3 := htails 3
  have h4 := htails 4
  have h5 := htails 5
  have h6 := htails 6
  have h7 := htails 7
  dsimp [A, powers, rates, budgets] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Real.rpow_ofNat, Real.rpow_zero, mul_one, one_mul] at h0 h1 h2 h3 h4 h5 h6 h7
  have hexp (x y : ℝ) : Real.exp (x * v) * Real.exp (y * v) =
      Real.exp ((x + y) * v) := by rw [← Real.exp_add]; congr 1; ring
  have hweight : D ≤ Real.exp ((1 / 4 - ε) * v) := by
    have hh := mul_le_mul_of_nonneg_right h0 (Real.exp_pos ((1 / 4 - ε) * v)).le
    simpa only [mul_assoc, hexp, neg_add_cancel, zero_mul, Real.exp_zero, mul_one,
      one_mul] using hh
  have ha1 : 1 ≤ a := by
    dsimp [a]
    calc
      1 = D⁻¹ * D := (inv_mul_cancel₀ hD0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hweight (inv_nonneg.mpr hD0.le)
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  have haexp : a ≤ Real.exp ((1 / 4 - ε) * v) := by
    exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hD)
  have hfield : 3 * b * K * a ≤ Real.exp ((1 / 4 - ε) * v) := by
    calc
      _ ≤ D * a := mul_le_mul_of_nonneg_right
        ((by nlinarith only [hb1, hK0] : 3 * b * K ≤ 3 * K).trans hKD) ha0
      _ = _ := by dsimp [a]; rw [← mul_assoc, mul_inv_cancel₀ hD0.ne', one_mul]
  have hholder : b * C * a ≤ Real.exp ((1 / 4 - ε) * v) := by
    calc
      _ ≤ D * a := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left hC hb1).trans hCD) ha0
      _ = _ := by dsimp [a]; rw [← mul_assoc, mul_inv_cancel₀ hD0.ne', one_mul]
  have hdisc : 2 * Real.exp ((3 / 4 - 4 * ε) * v) < (292 * δ * K)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ (by dsimp [δ]; positivity)]
    calc
      _ = 292 * K * Real.exp (-(1 / 4 + 3 * ε) * v) := by
        dsimp [δ]
        rw [show 2 * Real.exp ((3 / 4 - 4 * ε) * v) *
            (292 * (1 / 2 * Real.exp (-(1 - ε) * v)) * K) =
            292 * K * (Real.exp ((3 / 4 - 4 * ε) * v) *
              Real.exp (-(1 - ε) * v)) by ring, hexp]
        congr 2; ring
      _ ≤ 1 / 2 := h1
      _ < 1 := by norm_num
  have hcov : d * J ^ 3 * (b⁻¹ + μ⁻¹) ≤ a := by
    have hh := add_le_add h2 h3
    have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos ((1 / 4 - ε) * v)).le
    have hpoly : D * (d * (L * M * v ^ 2) ^ 3 * (bl⁻¹ + L * (L * M * v ^ 2))) ≤
        Real.exp ((1 / 4 - ε) * v) := by
      convert hh' using 1 <;>
        simp only [add_mul, mul_assoc, hexp, neg_add_cancel, zero_mul, Real.exp_zero,
          mul_one] <;> ring
    calc
      _ ≤ d * (L * M * v ^ 2) ^ 3 * (bl⁻¹ + L * (L * M * v ^ 2)) := by
        gcongr
      _ = D⁻¹ * (D * (d * (L * M * v ^ 2) ^ 3 *
          (bl⁻¹ + L * (L * M * v ^ 2)))) := by rw [inv_mul_cancel_left₀ hD0.ne']
      _ ≤ a := mul_le_mul_of_nonneg_left hpoly (inv_nonneg.mpr hD0.le)
  refine ⟨ha1, hfield.trans (Real.exp_le_exp.mpr
    (by nlinarith only [mul_nonneg hε.le hv0])), hholder, hdisc, hcov, ?_⟩
  intro m B y t hm hmv hB hBv hy hyJ ht ht1 R
  let q := Real.exp (-(1 / 4 - 9 * ε) * v)
  have hq : q ≤ 1 / 8 := h7
  have hb2 : b ^ 2 ≤ 1 := pow_le_one₀ hb0 hb1
  have hhopping : b + 9 / 2 * b ^ 2 * K ≤ 1 + 9 / 2 * K := by
    nlinarith only [hb1, mul_le_mul_of_nonneg_right hb2 hK0]
  have hquad : 584 * (d * J ^ 3) * a ^ 2 * (b + 9 / 2 * b ^ 2 * K) * δ * K * t ≤
      q / 12 := by
    have hh := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(1 / 4 - 9 * ε) * v)).le
    calc
      _ ≤ 584 * (d * (L * M * v ^ 2) ^ 3) *
          (Real.exp ((1 / 4 - ε) * v)) ^ 2 * (1 + 9 / 2 * K) * δ * K * 1 := by
        gcongr
      _ = (292 * d * (L * M) ^ 3 * (1 + 9 / 2 * K) * K * v ^ 6 *
          Real.exp (-(1 / 4 + 10 * ε) * v)) * q := by
        have he : Real.exp ((1 / 4 - ε) * v) ^ 2 * Real.exp (-(1 - ε) * v) =
            Real.exp (-(1 / 4 + 10 * ε) * v) * q := by
          dsimp [q]
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        dsimp [δ]
        linear_combination 292 * d * (L * M) ^ 3 * v ^ 6 * (1 + 9 / 2 * K) * K * he
      _ ≤ q / 12 := by convert hh using 1; dsimp [q]; ring
  have hmass : d * J ^ 3 * m * (3 * b * K * a) ^ 2 ≤ q / 12 := by
    have hh := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(1 / 4 - 9 * ε) * v)).le
    calc
      _ ≤ d * (L * M * v ^ 2) ^ 3 * Real.exp (-(3 / 4 - 8 * ε) * v) *
          (Real.exp ((1 / 4 - ε) * v)) ^ 2 := by gcongr
      _ = (d * (L * M) ^ 3 * v ^ 6 * Real.exp (-(3 * ε) * v)) * q := by
        have he : Real.exp (-(3 / 4 - 8 * ε) * v) *
            Real.exp ((1 / 4 - ε) * v) ^ 2 = Real.exp (-(3 * ε) * v) * q := by
          dsimp [q]
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linear_combination d * (L * M) ^ 3 * v ^ 6 * he
      _ ≤ q / 12 := by convert hh using 1; dsimp [q]; ring
  have hactivity : B * P * y ≤ q / 12 := by
    have hh := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-(1 / 4 - 9 * ε) * v)).le
    calc
      _ ≤ Real.exp (-(1 / 4 - 7 * ε) * v) * P * (L * M * v ^ 2) ^ 3 := by
        gcongr
        exact hyJ.trans (pow_le_pow_left₀ hJ hJv 3)
      _ = (P * (L * M) ^ 3 * v ^ 6 * Real.exp (-(2 * ε) * v)) * q := by
        have he : Real.exp (-(1 / 4 - 7 * ε) * v) =
            Real.exp (-(2 * ε) * v) * q := by
          dsimp [q]
          rw [← Real.exp_add]
          congr 1
          ring
        linear_combination P * (L * M) ^ 3 * v ^ 6 * he
      _ ≤ q / 12 := by convert hh using 1; dsimp [q]; ring
  constructor <;> dsimp [R] <;> linarith only [hquad, hmass, hactivity, hq]

end AbelianGauge
