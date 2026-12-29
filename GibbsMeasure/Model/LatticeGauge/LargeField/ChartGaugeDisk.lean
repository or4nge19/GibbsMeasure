/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugePairTower
public import GibbsMeasure.Mathlib.Analysis.Complex.Polydisc

/-!
# A uniform disk estimate for the normaliser remainder

The radius of the disk in the affine parameter is inversely proportional to
the distance between its endpoints. Schwarz's lemma then costs one power of
the field size. The loss is independent of the number of averaging steps.
-/

@[expose] public section

open Finset Complex Metric NormedSpace Filter Topology

namespace LatticeGauge

/-- A geometric envelope for the errors of the pair recursion. Here `x` is the
relative spacing of the finer block and `y` that of its parent. -/
theorem exists_pairTower_error_envelope {C K r η : ℝ} (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hr : 0 < r) (hη : 0 < η) :
    ∃ a > 0, ∃ b ≥ 0, b ≤ η * a ∧ 4 * a + b < r ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 2 * x ≤ y →
        let p := 4 * K * a * x
        p ≤ r ∧ p + 2 * (b * x) ≤ r ∧
        b * x + C * (p + (p + 2 * (b * x))) * (p + 2 * (b * x)) ≤ b * y := by
  let k := 4 * K
  let d := 6 * C * k ^ 2
  have hk : 0 < k := by unfold k; linarith
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨a, ha, h₁, h₂, h₃, h₄⟩ : ∃ a : ℝ, 0 < a ∧ d * a < η ∧ 2 * (d * a) < k ∧
      4 * a + d * a * a < r ∧ 2 * (k * a) < r := by
    have small (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : f 0 = 0) (y : ℝ) (hy : 0 < y) :
        ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < y :=
      (hf.continuousWithinAt : ContinuousWithinAt f (Set.Ioi 0) 0).eventually
        (gt_mem_nhds (hf₀.trans_lt hy))
    refine Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin, small (fun a ↦ d * a) (by fun_prop) (by simp) η hη,
      small (fun a ↦ 2 * (d * a)) (by fun_prop) (by simp) k hk,
      small (fun a ↦ 4 * a + d * a * a) (by fun_prop) (by simp) r hr,
      small (fun a ↦ 2 * (k * a)) (by fun_prop) (by simp) r hr] with a ha h₁ h₂ h₃ h₄
    exact ⟨ha, h₁, h₂, h₃, h₄⟩
  let b := d * a * a
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : 2 * b ≤ k * a := by
    unfold b
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂.le ha.le
  refine ⟨a, ha, b, hb, mul_le_mul_of_nonneg_right h₁.le ha.le, h₃, ?_⟩
  intro x y hx hx₁ hy p
  have hp : 0 ≤ p := mul_nonneg (mul_nonneg hk.le ha.le) hx
  have hpx : p ≤ k * a := mul_le_of_le_one_right (by positivity) hx₁
  have hh : p + 2 * (b * x) ≤ 2 * p := by
    rw [← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right hb' hx, show p = k * a * x from rfl]
  refine ⟨by linarith, by linarith, ?_⟩
  calc
    _ ≤ b * x + C * (3 * p) * (2 * p) := by
      have hp₃ : p + (p + 2 * (b * x)) ≤ 3 * p := by linarith
      gcongr
    _ = b * x + b * x * x := by unfold b d p k; ring
    _ ≤ b * x + b * x := add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hx₁)
    _ = b * (2 * x) := by ring
    _ ≤ b * y := mul_le_mul_of_nonneg_left hy hb

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The two-point estimate on one cone. The base gauge has size at most `a`,
the increment has size at most `d`. Both sizes control the corresponding
transport oscillations. Only the relative contours of the untransformed field
are needed. -/
theorem exists_norm_localLog_towerNormalizerQuotient_sub_le_of_cone
    (A : Type*) [CStarAlgebra A] {H δ η : ℝ} (hH : 1 ≤ H) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ a > 0, ∀ {L N K : ℕ} [NeZero L] [NeZero N] {F : (ι → ℤ) → Finset (List (ι × Bool))},
    2 ≤ L → IsContourChoice F →
    ∀ (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
      (y : ι → ZMod (towerSize L N j)) (ω θ : (ι → ZMod (towerSize L N K)) → selfAdjoint A)
      (d : ℝ), j ≤ K → 0 < d → d ≤ 2 * a → (∀ x, ‖(ω x : A)‖ ≤ a) →
      (∀ x, ‖(θ x : A)‖ ≤ d) →
    (∀ i, j ≤ i → i < K → ∀ z, towerIndex L N i j z = y →
      let c := torusBlockCenter L (towerSize L N i) z
      let g := pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1)) c
      let v := (L : ℝ) ^ (K - (i + 1)) / (L : ℝ) ^ (K - j)
      ∀ n ∈ blockOffsets L, ∀ γ ∈ F n,
        (∃ u : A, ((pathHolonomy (Pi.single · 1) (towerNewAverage F U W (i + 1)) c γ *
          (g γ)⁻¹ : unitary A) : A) = exp u ∧ ‖u‖ ≤ H * a * v) ∧
        let O := fun s ↦
          let T := towerGaugeAverage F U (i + 1) s
          ‖unitaryConj (g γ) (T (pathEnd (Pi.single · 1) c γ)) - (T c : A)‖
        O ω ≤ H * a * v ∧ O θ ≤ H * d * v) →
    let T := fun s : (ι → ZMod (towerSize L N K)) → selfAdjoint A ↦
      towerNormalizerQuotient F U (fun x ↦ selfAdjoint.expUnitary (-s x)) W j y
    let r := fun s ↦ I • localLog ℂ A (T s : A)
    ‖(T ω : A) - 1‖ < δ ∧
      ‖r (ω + θ) - r ω - (towerGaugeAverage F U j θ y : A)‖ ≤ η * d := by
  obtain ⟨r, hr, C, hC, tower⟩ :=
    exists_analyticOnNhd_log_towerNormalizerQuotient (ι := ι) (E := ℂ) A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hc : Continuous fun x : A ↦ ‖exp x - 1‖ := by fun_prop
  obtain ⟨ρ, hρ, hlog⟩ := eventually_nhds_iff_ball.mp
    (((hc.continuousAt (x := 0)).eventually (gt_mem_nhds (show ‖exp (0 : A) - 1‖ < δ by
      simpa using hδ))).and (localLog_spec ℂ A).2.2.2.1)
  obtain ⟨a, ha, b, hb, hba, hs, hstep⟩ :=
    exists_pairTower_error_envelope hC hH (lt_min hr hρ) hη
  refine ⟨a, ha, ?_⟩
  intro L N K _ _ F hL hF U W j y ω θ d hj hd hd' hω hθ hin T R
  have hL₂ : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₁ : (1 : ℝ) ≤ L := by linarith
  have hl : 0 < (L : ℝ) := by linarith
  have hH₀ : 0 ≤ H := by linarith
  let v := fun i : ℕ ↦ (L : ℝ) ^ (K - i) / (L : ℝ) ^ (K - j)
  have hv (i) (hi : j ≤ i) : v i ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hL₁ (by omega))
  have hv₀ (i) : 0 ≤ v i := by unfold v; positivity
  have hvj : v j = 1 := div_self (by positivity)
  let D := ball (0 : ℂ) (3 * a / d)
  let Q := fun i z (x : ℂ) ↦ (-I) • ((towerGaugeAverage F U i ω z : A) +
    x • (towerGaugeAverage F U i θ z : A))
  have han (i z) : AnalyticOnNhd ℂ (Q i z) D := fun _ _ ↦
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).fun_const_smul
  have hxd (x) (hx : x ∈ D) : ‖x‖ * d ≤ 3 * a :=
    ((lt_div_iff₀ hd).mp (mem_ball_zero_iff.mp hx)).le
  have hQ (i) (hi : i ≤ K) (z) (x) (hx : x ∈ D) : ‖Q i z x‖ ≤ 4 * a := by
    unfold Q
    rw [norm_smul, norm_neg, norm_I, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    exact (add_le_add (norm_towerGaugeAverage_le hF U hω hi z)
      ((mul_le_mul_of_nonneg_left (norm_towerGaugeAverage_le hF U hθ hi z)
        (norm_nonneg _)).trans (hxd x hx))).trans_eq (by ring)
  let p := fun i ↦ 4 * H * a * v (i + 1)
  have hrec (i) (hji : j ≤ i) (hi : i < K) :
      p i ≤ r ∧ p i + 2 * (b * v (i + 1)) ≤ r ∧
      b * v (i + 1) + C * (p i + (p i + 2 * (b * v (i + 1)))) *
        (p i + 2 * (b * v (i + 1))) ≤ b * v i := by
    have hh : 2 * v (i + 1) ≤ v i := by
      refine (mul_le_mul_of_nonneg_right hL₂ (hv₀ _)).trans_eq ?_
      unfold v
      rw [show K - i = K - (i + 1) + 1 by omega, pow_succ]
      ring
    obtain ⟨h₁, h₂, h₃⟩ := hstep (v (i + 1)) (v i) (hv₀ _)
      (hv (i + 1) (by omega)) hh
    exact ⟨h₁.trans (min_le_left _ _), h₂.trans (min_le_left _ _), h₃⟩
  have hsm (i) (hji : j < i) (hi : i ≤ K) (z) (_ : towerIndex L N i j z ∈ ({y} : Finset _))
      (x) (hx : x ∈ D) : ‖Q i z x‖ + b * v i ≤ r :=
    (add_le_add (hQ i hi z x hx) (mul_le_of_le_one_right hb (hv i hji.le))).trans
      (hs.le.trans (min_le_left _ _))
  have ht := tower hF U W j {y} D Q p p (fun i ↦ b * v i) hrec
    (mul_nonneg hb (hv₀ K)) (han K) hsm
  have aux : ∃ f : ℂ → A, AnalyticOnNhd ℂ f D ∧ ∀ x ∈ D, ‖f x - Q j y x‖ ≤ b * v j ∧
      ∀ w : (ι → ZMod (towerSize L N K)) → unitary A, (∀ z, (w z : A) = exp (Q K z x)) →
        exp (f x) = (towerNormalizerQuotient F U w W j y : A) := by
    refine ht ?_ j le_rfl hj y (by rw [towerIndex_self]; exact mem_singleton_self _)
    intro i hji hi z hz c g e
    have hh := hin i hji hi z (mem_singleton.mp hz)
    constructor
    · intro n hn γ hγ
      obtain ⟨u, hu, hu'⟩ := (hh n hn γ hγ).1
      refine ⟨u, hu, hu'.trans ?_⟩
      have := hv₀ (i + 1)
      unfold p
      nlinarith only [show 0 ≤ H * a * v (i + 1) by positivity]
    intro x hx
    constructor
    · have hmean (s) : (towerGaugeAverage F U i s z : A) =
          contourAverage F L (fun _ γ ↦ unitaryConj (g γ)
            (towerGaugeAverage F U (i + 1) s (e γ))) := by
        rw [towerGaugeAverage_apply_of_lt F U hi]
        rfl
      unfold Q
      rw [hmean ω, hmean θ]
      simp only [unitaryConj_smul_complex, map_add, contourAverage_smul_complex,
        contourAverage_add]
    intro n hn γ hγ
    obtain ⟨h₁, h₂⟩ := (hh n hn γ hγ).2
    unfold Q
    rw [unitaryConj_smul_complex, ← smul_sub, norm_smul, norm_neg, norm_I, one_mul, map_add,
      unitaryConj_smul_complex, add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg x))).trans ?_
    calc
      _ = H * a * v (i + 1) + H * (‖x‖ * d) * v (i + 1) := by unfold v; ring
      _ ≤ H * a * v (i + 1) + H * (3 * a) * v (i + 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hxd x hx) hH₀) (hv₀ _))
      _ = p i := by unfold p; ring
  obtain ⟨f, hf, he⟩ := aux
  rw [hvj, mul_one] at he
  have hR : 1 < 3 * a / d := (lt_div_iff₀ hd).mpr (by linarith)
  have h₀ : (0 : ℂ) ∈ D := mem_ball_self (by linarith)
  have h₁ : (1 : ℂ) ∈ D := mem_ball_zero_iff.mpr (by rwa [norm_one])
  have hf' (x) (hx : x ∈ D) : ‖exp (f x) - 1‖ < δ ∧ localLog ℂ A (exp (f x)) = f x := by
    refine hlog _ (mem_ball_zero_iff.mpr ?_)
    exact (norm_le_norm_sub_add _ (Q j y x)).trans_lt
      ((add_le_add (he _ hx).1 (hQ j hj y x hx)).trans_lt
        ((add_comm _ _).trans_lt (hs.trans_le (min_le_right _ _))))
  have e₀ : exp (f 0) = (T ω : A) := by
    refine (he 0 h₀).2 _ fun z ↦ ?_
    simp [Q, towerGaugeAverage_self, selfAdjoint.expUnitary_coe]
  have e₁ : exp (f 1) = (T (ω + θ) : A) := by
    refine (he 1 h₁).2 _ fun z ↦ ?_
    simp [Q, towerGaugeAverage_self, selfAdjoint.expUnitary_coe, add_comm]
  have hb' := norm_sub_le_mul_two_div_of_ball (g := fun x ↦ f x - Q j y x) hR
    (fun x hx ↦ ((hf _ hx).sub (han j y _ hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (he x hx).1)
  refine ⟨by rw [← e₀]; exact (hf' 0 h₀).1, ?_⟩
  unfold R
  rw [← e₁, ← e₀, (hf' 1 h₁).2, (hf' 0 h₀).2]
  have eq : I • f 1 - I • f 0 - (towerGaugeAverage F U j θ y : A) =
      I • ((f 1 - Q j y 1) - (f 0 - Q j y 0)) := by
    simp only [Q, neg_smul, zero_smul, one_smul, smul_sub, smul_neg, smul_smul, I_mul_I]
    abel
  rw [eq, norm_smul, norm_I, one_mul]
  calc
    _ ≤ b * (2 / (3 * a / d)) := hb'
    _ ≤ η * a * (2 / (3 * a / d)) := by gcongr
    _ = 2 / 3 * (η * d) := by field_simp
    _ ≤ η * d := mul_le_of_le_one_left (by positivity) (by norm_num)

end LatticeGauge
