/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeContourRowWitness

/-!
# A joint witness of Lemma 5.2 (i) at a twisted field on the backward cone of a link

At a curved background, a gauge function that is not covariantly constant and a nonzero constant
twist `A₁ = ε 𝟙` (so that `e^{i A₁} U ≠ U`), all premises of
`LatticeGauge.exists_towerNormalizerQuotient_twistField_eq_exp_and_norm_sub_le_of_cone_of_ball`
hold together.

Host: no new object.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **A joint witness of
`exists_towerNormalizerQuotient_twistField_eq_exp_and_norm_sub_le_of_cone_of_ball`** at its
constants, on every torus and depth: for directions `μ < ν` there are a unitary background with
the plaquette `⟨0, μ, ν⟩` different from `1` and `ε > 0` such that `ω = ε 𝟙_{x = 0}` is not
covariantly constant, the twist `A₁ = ε 𝟙` moves the background, and for every link `c₀` at the
origin all premises hold together at `e = α = ε`, `s = 2 ε`, `p = κ ε`,
`B = 2 C κ (q + 2 κ) ε² / (L² - 1)`, `κ = d L · 2 Γ · 2`; the conclusion follows there.
Exercises: (iii) non-degeneracy: a plaquette in the ball is not `1`, `D(U) ω ≠ 0` and
`e^{i A₁} U ≠ U`, so the relative contour variables of the new averages are read at `W ≠ U`. -/
theorem exists_towerNormalizerQuotient_twistField_eq_exp_of_cone_of_ball_curved
    [FiniteDimensional ℂ A] [Nontrivial A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ α₀ > (0 : ℝ), ∃ C₁' ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ),
      ∃ a₀ > (0 : ℝ), ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ →
      ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (μ ν : ι) (hμν : μ < ν), ∃ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ, ν, hμν⟩ ≠ 1 ∧ ∃ ε > 0,
        gaugeDirection (Pi.single · 1) U
          (fun x ↦ if x = 0 then ε • (1 : selfAdjoint A) else 0) ≠ 0 ∧
        twistField U (fun _ ↦ ε • (1 : selfAdjoint A)) ≠ U ∧
        ∀ (j : ℕ) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι), j ≤ K → c₀.site = 0 →
        ∀ i, j ≤ i → i ≤ K → ∀ z : ι → ZMod (towerSize L N i),
          towerIndex L N i j z ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
          ∃ μ' : A, (towerNormalizerQuotient contourFamily U (fun x ↦ selfAdjoint.expUnitary
              (-(if x = 0 then ε • (1 : selfAdjoint A) else 0)))
              (twistField U (fun _ ↦ ε • (1 : selfAdjoint A))) i z : A) = exp (-(I • μ')) ∧
            ‖μ' - (towerGaugeAverage contourFamily U i
                (fun x ↦ if x = 0 then ε • (1 : selfAdjoint A) else 0) z : A)‖ ≤
              2 * C * (Fintype.card ι * L *
                (2 * Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * 2)) *
                (q + 2 * (Fintype.card ι * L *
                  (2 * Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * 2))) *
                  ε ^ 2 / ((L : ℝ) ^ 2 - 1) * (((L : ℝ) ^ (K - i)) ^ 2 - 1) := by
  obtain ⟨r, hr, C, hC, α₀, hα₀, C₁', hC₁', q, hq, a₀, ha₀, δ, hδ, HE⟩ :=
    exists_towerNormalizerQuotient_twistField_eq_exp_and_norm_sub_le_of_cone_of_ball
      (ι := ι) A hL
  refine ⟨r, hr, C, hC, α₀, hα₀, C₁', hC₁', q, hq, a₀, ha₀,
    fun M₀ hM₀ hM₀4 N K _ hN μ ν hμν ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hη0 : 0 < ((L : ℝ) ^ K)⁻¹ := inv_pos.2 (pow_pos hL0 K)
  have hη1 : ((L : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hq0 : 0 < min a₀ 1 * (((L : ℝ) ^ K)⁻¹) ^ 2 :=
    mul_pos (lt_min ha₀ one_pos) (pow_pos hη0 2)
  have hq1 : min a₀ 1 * (((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 1 :=
    (mul_le_mul (min_le_right _ _) (pow_le_one₀ hη0.le hη1) (pow_nonneg hη0.le 2)
      zero_le_one).trans_eq (one_mul 1)
  have hM2 : 2 ≤ towerSize L N K := by
    have h := Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K)
    rw [towerSize_eq]
    exact le_trans (by omega : 2 ≤ N) h
  obtain ⟨U, hne, hplaq⟩ :=
    exists_plaquetteHolonomy_ne_one_and_norm_sub_one_le (A := A) hM2 hμν hq0 hq1
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨μ⟩)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Fintype.card ι * L *
      (2 * Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact mul_pos (mul_pos hd hL0) (mul_pos (mul_pos two_pos (Real.exp_pos _)) two_pos)
  have hL2' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 - 1 := by nlinarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * C * κ * (q + 2 * κ) / ((L : ℝ) ^ 2 - 1) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC) hκ0.le)
      (by linarith)) hL2.le
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (L : ℝ) ^ K := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hpick : ∀ c T : ℝ, 0 ≤ c → ∀ e : ℝ, 0 ≤ e → e ≤ T / (c + 1) → c * e ≤ T :=
    fun c T hc e he hle ↦ by
      have h := (le_div_iff₀ (by linarith)).1 hle
      linarith
  have hc1 : 0 ≤ 2 * κ * Λ := mul_nonneg (mul_nonneg zero_le_two hκ0.le) hΛ0
  have hc2 : 0 ≤ 2 * β * Λ := mul_nonneg (mul_nonneg zero_le_two hβ0) hΛ0
  have hc3 : 0 ≤ β * Λ ^ 2 := mul_nonneg hβ0 (sq_nonneg Λ)
  have hc4 : 0 ≤ q * Λ := mul_nonneg hq hΛ0
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (1 / 8) (min (r / (2 * κ * Λ + 1))
      (min (κ / (2 * β * Λ + 1)) (min ((1 / 8) / (β * Λ ^ 2 + 1))
      (min (r / (q * Λ + 1)) (δ / (Λ + 1)))))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by norm_num) (lt_min (div_pos hr (by linarith)) (lt_min
      (div_pos hκ0 (by linarith)) (lt_min (div_pos (by norm_num) (by linarith))
      (lt_min (div_pos hr (by linarith)) (div_pos hδ (by linarith))))))
  have hε8 : ε ≤ 1 / 8 := by rw [hε]; exact min_le_left _ _
  have ha : 2 * κ * Λ * ε ≤ r := hpick _ _ hc1 ε hε0.le (by
    rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hb : 2 * β * Λ * ε ≤ κ := hpick _ _ hc2 ε hε0.le (by
    rw [hε]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc : β * Λ ^ 2 * ε ≤ 1 / 8 := hpick _ _ hc3 ε hε0.le (by
    rw [hε]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))
  have hqΛ : q * Λ * ε ≤ r := hpick _ _ hc4 ε hε0.le (by
    rw [hε]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hΛδ : Λ * ε ≤ δ := by
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < Λ + 1)).1 (show ε ≤ δ / (Λ + 1) by
      rw [hε]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
    linarith [hε0.le]
  -- the gauge function and the twist
  have hω : ∀ x : ι → ZMod (towerSize L N K),
      ‖((if x = 0 then ε • (1 : selfAdjoint A) else 0 : selfAdjoint A) : A)‖ ≤ ε := fun x ↦ by
    split_ifs
    · rw [selfAdjoint.val_smul, selfAdjoint.val_one, norm_smul, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_pos hε0]
    · simp [hε0.le]
  have hA₁ : ‖((ε • (1 : selfAdjoint A) : selfAdjoint A) : A)‖ ≤ ε := by
    rw [selfAdjoint.val_smul, selfAdjoint.val_one, norm_smul, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_pos hε0]
  have hD : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖(gaugeDirection (Pi.single · 1) U
        (fun x ↦ if x = 0 then ε • (1 : selfAdjoint A) else 0) l : A)‖ ≤ 2 * ε := fun l ↦ by
    rw [coe_gaugeDirection_apply]
    have h1 := norm_unitaryConj_apply (U l)
      ((if l.target (Pi.single · 1) = 0 then ε • (1 : selfAdjoint A) else 0 : selfAdjoint A) : A)
    rw [unitaryConj_apply] at h1
    have h2 := norm_sub_le
      ((if l.site = 0 then ε • (1 : selfAdjoint A) else 0 : selfAdjoint A) : A)
      ((U l : A) * ((if l.target (Pi.single · 1) = 0 then ε • (1 : selfAdjoint A) else 0 :
        selfAdjoint A) : A) * star (U l : A))
    linarith [hω l.site, hω (l.target (Pi.single · 1))]
  have hDne : gaugeDirection (Pi.single · 1) U
      (fun x ↦ if x = 0 then ε • (1 : selfAdjoint A) else 0) ≠ 0 := by
    intro h
    have h0 := congrArg (fun f ↦ ((f ⟨0, μ⟩ : selfAdjoint A) : A)) h
    have hne1 : (1 : ZMod (towerSize L N K)) ≠ 0 := by
      have : Fact (1 < towerSize L N K) := ⟨by omega⟩
      exact one_ne_zero
    simp [coe_gaugeDirection_apply, LatticeLink.target, hne1, hε0.ne'] at h0
  have hW : twistField U (fun _ ↦ ε • (1 : selfAdjoint A)) ≠ U := fun h ↦ by
    have h1 := congrFun h ⟨0, μ⟩
    simp only [twistField] at h1
    exact selfAdjoint.expUnitary_smul_one_ne_one hε0.ne'
      (by rw [abs_of_pos hε0]; linarith [Real.pi_gt_three])
      (mul_right_cancel (h1.trans (one_mul _).symm))
  refine ⟨U, hne, ε, hε0, hDne, hW, fun j c₀ hjK hc₀ i hji hiK z hz ↦ ?_⟩
  have hLn : (L : ℝ) ^ (K - (j + 1)) ≤ Λ := by
    rw [hΛ]; exact pow_le_pow_right₀ hL1 (by omega)
  have hLj : (L : ℝ) ^ (K - j) ≤ Λ := by
    rw [hΛ]; exact pow_le_pow_right₀ hL1 (by omega)
  have hX : (L : ℝ) ^ (K - j) * ε ≤ δ := by
    have := mul_le_mul_of_nonneg_right hLj hε0.le
    linarith
  have hBε : 2 * C * κ * (q + 2 * κ) * ε ^ 2 / ((L : ℝ) ^ 2 - 1) = β * ε ^ 2 := by
    rw [hβ]; ring
  have hB0 : 0 ≤ β * ε ^ 2 := mul_nonneg hβ0 (sq_nonneg ε)
  have hβL : β * ((L : ℝ) ^ 2 - 1) = 2 * C * κ * (q + 2 * κ) := by
    rw [hβ]
    exact div_mul_cancel₀ _ hL2.ne'
  have hqr : q * ε * (L : ℝ) ^ (K - (j + 1)) ≤ r := by
    have := mul_le_mul_of_nonneg_left hLn (mul_nonneg hq hε0.le)
    linarith
  have hpr : 2 * (κ * ε) * (L : ℝ) ^ (K - (j + 1)) ≤ r := by
    have := mul_le_mul_of_nonneg_left hLn (mul_nonneg zero_le_two (mul_nonneg hκ0.le hε0.le))
    linarith
  have hBp : 2 * (β * ε ^ 2) * (L : ℝ) ^ (K - (j + 1)) ≤ κ * ε := by
    have h1 := mul_le_mul_of_nonneg_left hLn (mul_nonneg zero_le_two hB0)
    have h2 := mul_le_mul_of_nonneg_left hb hε0.le
    linarith
  have hα : ε + β * ε ^ 2 * ((L : ℝ) ^ (K - j)) ^ 2 ≤ 1 / 4 := by
    have h1 : ((L : ℝ) ^ (K - j)) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (by positivity) hLj 2
    have h2 := mul_le_mul_of_nonneg_left h1 hB0
    have h3 := mul_le_mul_of_nonneg_left hc hε0.le
    linarith
  have key := HE M₀ hM₀ hM₀4 N K hN U j c₀ (min a₀ 1) 1 (lt_min ha₀ one_pos).le
    (min_le_left _ _) one_pos (one_le_pow₀ hL1)
    (fun p _ ↦ (hplaq p).trans (by rw [one_mul]))
    (fun _ ↦ ε • (1 : selfAdjoint A)) ε hε0.le (fun _ _ _ ↦ hA₁) hX
    (fun x ↦ if x = 0 then ε • (1 : selfAdjoint A) else 0) ε (2 * ε) (κ * ε) (β * ε ^ 2)
    (by linarith) hB0 hω (fun l _ _ ↦ hD l) (le_of_eq (by rw [hκ]; ring))
    (by linear_combination ε ^ 2 * hβL) hqr hpr hBp hα i hji hiK z hz
  rw [← hκ, hBε]
  exact key

end LatticeGauge

/-- info:
'LatticeGauge.exists_towerNormalizerQuotient_twistField_eq_exp_of_cone_of_ball_curved' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerNormalizerQuotient_twistField_eq_exp_of_cone_of_ball_curved
