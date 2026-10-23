/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Moments.JointCumulant

/-!
# Scaled Hermite polynomials and exponential moments

This file defines the variance-scaled Hermite polynomial by its finite Leibniz expansion and
proves its exponential generating identity. It also commutes this polynomial insertion with a
bounded moment-generating integral and proves the finite product identity for distinct sources.
-/

@[expose] public noncomputable section

open MeasureTheory Finset

namespace ProbabilityTheory

/-- The variance-scaled Hermite polynomial `Hₙ(x; v)`, normalized by
`∂ₜⁿ exp (t x - v t² / 2)|ₜ₌₀ = Hₙ(x; v)`. The finite sum makes its polynomial
dependence on `x` manifest without choosing a separate polynomial carrier. -/
def scaledHermite (n : ℕ) (v x : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
    iteratedDeriv i (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0 * x ^ (n - i)

/-- The defining exponential generating identity for the variance-scaled Hermite polynomial. -/
theorem scaledHermite_eq_iteratedDeriv (n : ℕ) (v x : ℝ) :
    scaledHermite n v x =
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (t * x - v * t ^ 2 / 2)) 0 := by
  let q : ℝ → ℝ := fun t ↦ Real.exp (-v * t ^ 2 / 2)
  let e : ℝ → ℝ := fun t ↦ Real.exp (x * t)
  have hq : ContDiffAt ℝ n q 0 := by fun_prop
  have he : ContDiffAt ℝ n e 0 := by fun_prop
  rw [show (fun t : ℝ ↦ Real.exp (t * x - v * t ^ 2 / 2)) = q * e by
    funext t
    simp only [Pi.mul_apply, q, e, ← Real.exp_add]
    congr 1
    ring]
  rw [iteratedDeriv_mul hq he]
  simp only [scaledHermite, q, e, iteratedDeriv_exp_const_mul, mul_zero, Real.exp_zero, mul_one]

/-- The scaled Hermite polynomial is continuous in its field variable. -/
theorem continuous_scaledHermite (n : ℕ) (v : ℝ) : Continuous (scaledHermite n v) := by
  unfold scaledHermite
  fun_prop

/-- An explicit uniform bound for the scaled Hermite polynomial on a bounded interval. -/
theorem norm_scaledHermite_le (n : ℕ) (v x C : ℝ) (hx : |x| ≤ C) :
    ‖scaledHermite n v x‖ ≤
      ∑ i ∈ range (n + 1), ‖(n.choose i : ℝ) *
        iteratedDeriv i (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0‖ * |C| ^ (n - i) := by
  unfold scaledHermite
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (hx.trans (le_abs_self C)) _) (abs_nonneg _)

/-- A scaled Hermite polynomial of a bounded measurable random variable is integrable on a
finite measure space. -/
theorem integrable_scaledHermite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {C : ℝ} (hX : AEStronglyMeasurable X μ)
    (hC : ∀ ω, |X ω| ≤ C) (n : ℕ) (v : ℝ) :
    Integrable (fun ω ↦ scaledHermite n v (X ω)) μ := by
  unfold scaledHermite
  refine integrable_finsetSum _ fun i _ ↦ ?_
  apply Integrable.const_mul
  refine Integrable.of_bound (hX.pow (n - i)) (|C| ^ (n - i))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hC ω).trans (le_abs_self C)) _

/-- **Hermite insertion by differentiation under the integral.** For bounded measurable `X` and
`G` on a finite measure space, inserting `Hₙ(X; v)` is the `n`-th derivative at zero of the
quadratically compensated moment-generating integral. -/
theorem integral_scaledHermite_mul_eq_iteratedDeriv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X G : Ω → ℝ} {C K : ℝ}
    (hX : AEStronglyMeasurable X μ) (hC : ∀ ω, |X ω| ≤ C)
    (hG : AEStronglyMeasurable G μ) (hK : ∀ ω, ‖G ω‖ ≤ K) (n : ℕ) (v : ℝ) :
    ∫ ω, scaledHermite n v (X ω) * G ω ∂μ =
      iteratedDeriv n (fun t : ℝ ↦
        Real.exp (-v * t ^ 2 / 2) * ∫ ω, Real.exp (t * X ω) * G ω ∂μ) 0 := by
  let L : Ω → ℝ →L[ℝ] ℝ := fun ω ↦ X ω • ContinuousLinearMap.id ℝ ℝ
  have hLm : AEStronglyMeasurable L μ := hX.smul_const _
  have hLC (ω : Ω) : ‖L ω‖ ≤ C := by
    refine (norm_smul_le (X ω) (ContinuousLinearMap.id ℝ ℝ)).trans ?_
    rw [Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC ω)
  let M : ℝ → ℝ := fun t ↦ ∫ ω, Real.exp (L ω t) * G ω ∂μ
  have hM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M :=
    contDiff_integral_exp_mul hLm hLC hG hK
  have hMeq : M = fun t ↦ ∫ ω, Real.exp (t * X ω) * G ω ∂μ := by
    funext t
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [L, mul_comm]
  have hderiv (k : ℕ) : iteratedDeriv k M 0 = ∫ ω, X ω ^ k * G ω ∂μ := by
    have h := iteratedFDeriv_integral_exp_mul (ν := μ) (φ := L) (C := C)
      hLm hLC k (G := G) hG (K := K) hK 0 (fun _ ↦ (1 : ℝ))
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ k (fun t ↦ ∫ ω, Real.exp (L ω t) * G ω ∂μ) 0
      (fun _ ↦ (1 : ℝ)) = _
    rw [h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [L]
  have hq : ContDiffAt ℝ n (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0 := by fun_prop
  have hint (k : ℕ) : Integrable (fun ω ↦ X ω ^ k * G ω) μ := by
    refine Integrable.of_bound ((hX.pow k).mul hG) (|C| ^ k * |K|)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hXC : ‖X ω‖ ≤ |C| := by
      rw [Real.norm_eq_abs]
      exact (hC ω).trans (le_abs_self C)
    have hGK : ‖G ω‖ ≤ |K| := (hK ω).trans (le_abs_self K)
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hXC k) hGK (norm_nonneg _)
      (pow_nonneg (abs_nonneg C) k)
  have hrewrite : (fun ω ↦ scaledHermite n v (X ω) * G ω) = fun ω ↦
      ∑ i ∈ range (n + 1), ((n.choose i : ℝ) *
        iteratedDeriv i (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0) *
          (X ω ^ (n - i) * G ω) := by
    funext ω
    simp only [scaledHermite, sum_mul]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hrewrite, integral_finsetSum _ fun i _ ↦ (hint (n - i)).const_mul _]
  simp_rw [integral_const_mul]
  have houter : (fun t : ℝ ↦
      Real.exp (-v * t ^ 2 / 2) * ∫ ω, Real.exp (t * X ω) * G ω ∂μ) =
      fun t ↦ Real.exp (-v * t ^ 2 / 2) * M t := by
    funext t
    rw [hMeq]
  rw [houter]
  change _ = iteratedDeriv n ((fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) * M) 0
  rw [iteratedDeriv_mul hq (hM.contDiffAt.of_le (by simp))]
  apply sum_congr rfl
  intro i hi
  rw [hderiv]

/-- **One-source Wick identity.** Under a probability law, if `Φ` is the quadratically
compensated moment-generating function, then the expectation of the scaled and centred Hermite
observable is the corresponding centred derivative of `Φ` at zero. -/
theorem integral_inv_pow_mul_scaledHermite_sub_eq_iteratedDeriv
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {C : ℝ} (hX : AEStronglyMeasurable X μ) (hC : ∀ ω, |X ω| ≤ C)
    (n : ℕ) (v e c : ℝ) (Φ : ℝ → ℝ)
    (hΦ : (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2) *
      ∫ ω, Real.exp (t * X ω) ∂μ) = Φ) :
    ∫ ω, e⁻¹ ^ n * scaledHermite n v (X ω) - c ∂μ =
      e⁻¹ ^ n * iteratedDeriv n Φ 0 - c := by
  have hH := integrable_scaledHermite hX hC n v
  have hcore := integral_scaledHermite_mul_eq_iteratedDeriv hX hC
    (G := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (K := 1) (fun _ ↦ by simp) n v
  have hcore' : (∫ ω, scaledHermite n v (X ω) ∂μ) =
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2) *
        ∫ ω, Real.exp (t * X ω) ∂μ) 0 := by
    simpa using hcore
  rw [integral_sub (hH.const_mul _) (integrable_const c), integral_const, probReal_univ,
    one_smul, integral_const_mul, hcore', hΦ]

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]

/-- Repeatedly apply `D_i^m - c` to a multivariable function and evaluate every source at zero.
The list records the source coordinates and their differentiation order. -/
def centeredMixedDeriv (m : ℕ) (c : ℝ) :
    List ι → (((ι → ℝ) → ℝ) → ℝ)
  | [], Φ => Φ 0
  | i :: l, Φ =>
      iteratedDeriv m (fun t =>
        centeredMixedDeriv m c l (fun z => Φ (Function.update z i t))) 0 -
        c * centeredMixedDeriv m c l (fun z => Φ (Function.update z i 0))

/-- Simultaneously scaling the variance and field scales the Hermite polynomial homogeneously. -/
theorem scaledHermite_mul (n : ℕ) (v q x : ℝ) :
    scaledHermite n (q ^ 2 * v) (q * x) = q ^ n * scaledHermite n v x := by
  rw [scaledHermite_eq_iteratedDeriv, scaledHermite_eq_iteratedDeriv]
  let F : ℝ → ℝ := fun t => Real.exp (t * x - v * t ^ 2 / 2)
  have hF : ContDiff ℝ n F := by fun_prop
  have hfun : (fun t : ℝ => Real.exp (t * (q * x) - q ^ 2 * v * t ^ 2 / 2)) =
      fun t => F (q * t) := by
    funext t
    simp only [F]
    congr 1
    ring
  rw [hfun]
  simpa only [mul_zero] using congrFun (iteratedDeriv_comp_const_mul hF q) 0

/-- A scalar source rescaling can be placed either on a Hermite insertion or on its compensated
moment-generating function. -/
theorem integral_pow_mul_scaledHermite_mul_eq_iteratedDeriv
    {μ : Measure Ω} [IsFiniteMeasure μ] {X G : Ω → ℝ} {C K : ℝ}
    (hX : AEStronglyMeasurable X μ) (hC : ∀ ω, |X ω| ≤ C)
    (hG : AEStronglyMeasurable G μ) (hK : ∀ ω, ‖G ω‖ ≤ K)
    (n : ℕ) (v q : ℝ) :
    ∫ ω, q ^ n * scaledHermite n v (X ω) * G ω ∂μ =
      iteratedDeriv n (fun t : ℝ ↦
        Real.exp (-v * (q * t) ^ 2 / 2) *
          ∫ ω, Real.exp (q * t * X ω) * G ω ∂μ) 0 := by
  have hqX : AEStronglyMeasurable (fun ω => q * X ω) μ := hX.const_mul q
  have hqC (ω : Ω) : |q * X ω| ≤ |q| * |C| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hC ω).trans (le_abs_self C)) (abs_nonneg q)
  have hcore := integral_scaledHermite_mul_eq_iteratedDeriv hqX hqC hG hK n (q ^ 2 * v)
  rw [show (fun t : ℝ => Real.exp (-(q ^ 2 * v) * t ^ 2 / 2) *
      ∫ ω, Real.exp (t * (q * X ω)) * G ω ∂μ) = fun t =>
        Real.exp (-v * (q * t) ^ 2 / 2) *
          ∫ ω, Real.exp (q * t * X ω) * G ω ∂μ by
    funext t
    have hint : (∫ ω, Real.exp (t * (q * X ω)) * G ω ∂μ) =
        ∫ ω, Real.exp (q * t * X ω) * G ω ∂μ := by
      refine integral_congr_ae (μ := μ) (Filter.Eventually.of_forall fun ω : Ω => ?_)
      refine congrArg (fun u : ℝ => Real.exp u * G ω) ?_
      ring
    rw [hint]
    rw [show -(q ^ 2 * v) * t ^ 2 / 2 = -v * (q * t) ^ 2 / 2 by ring]] at hcore
  rw [← hcore]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  change q ^ n * scaledHermite n v (X ω) * G ω =
    scaledHermite n (q ^ 2 * v) (q * X ω) * G ω
  rw [scaledHermite_mul n v q (X ω)]

/-- **Finite-cell Wick product identity** ([RRM1, Proposition 3.2,
`eq:external-Wick-product`, lines 1472--1517]). For distinct bounded sources, the integral of a
product of centred scaled-Hermite insertions is the corresponding mixed centred derivative of
the jointly compensated moment-generating function. -/
theorem integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ} {C : ι → ℝ}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (hC : ∀ i ω, |X i ω| ≤ C i)
    (m : ℕ) (v q c : ℝ) {G : Ω → ℝ} (hG : AEStronglyMeasurable G μ) {K : ℝ}
    (hK : ∀ ω, ‖G ω‖ ≤ K) (l : List ι) (hl : l.Nodup) :
    ∫ ω, (∏ i ∈ l.toFinset, (q ^ m * scaledHermite m v (X i ω) - c)) * G ω ∂μ =
      centeredMixedDeriv m c l (fun z =>
        Real.exp (-v * (∑ i ∈ l.toFinset, (q * z i) ^ 2) / 2) *
          ∫ ω, Real.exp (∑ i ∈ l.toFinset, q * z i * X i ω) * G ω ∂μ) := by
  let D : ι → ℝ := fun i => |q| ^ m *
    (∑ j ∈ range (m + 1), ‖(m.choose j : ℝ) *
      iteratedDeriv j (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0‖ * |C i| ^ (m - j)) + |c|
  have hD (i : ι) (ω : Ω) :
      ‖q ^ m * scaledHermite m v (X i ω) - c‖ ≤ D i := by
    dsimp only [D]
    calc
      ‖q ^ m * scaledHermite m v (X i ω) - c‖ ≤
          ‖q ^ m * scaledHermite m v (X i ω)‖ + ‖c‖ := norm_sub_le _ _
      _ = |q| ^ m * ‖scaledHermite m v (X i ω)‖ + |c| := by
        rw [norm_mul, norm_pow]
        simp only [Real.norm_eq_abs]
      _ ≤ |q| ^ m * (∑ j ∈ range (m + 1), ‖(m.choose j : ℝ) *
          iteratedDeriv j (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0‖ *
            |C i| ^ (m - j)) + |c| := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (norm_scaledHermite_le m v (X i ω) (C i) (hC i ω))
          (pow_nonneg (abs_nonneg q) m)) le_rfl
  induction l generalizing G K with
  | nil => simp [centeredMixedDeriv]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hil : i ∉ l.toFinset := by simpa using hl.1
    let Y : Ω → ℝ := fun ω =>
      (∏ j ∈ l.toFinset, (q ^ m * scaledHermite m v (X j ω) - c)) * G ω
    have hYm : AEStronglyMeasurable Y μ :=
      (Finset.aestronglyMeasurable_fun_prod l.toFinset fun j _ =>
        (((continuous_scaledHermite m v).comp_aestronglyMeasurable (hX j)).const_mul _).sub
          aestronglyMeasurable_const).mul hG
    let B : ℝ := ∏ j ∈ l.toFinset, D j
    have hYB (ω : Ω) : ‖Y ω‖ ≤ B * K := by
      dsimp only [Y]
      rw [norm_mul]
      have hprod : ‖∏ j ∈ l.toFinset,
          (q ^ m * scaledHermite m v (X j ω) - c)‖ ≤ B := by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hD j ω
      have hB : 0 ≤ B := Finset.prod_nonneg fun j _ =>
        (norm_nonneg _).trans (hD j ω)
      exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hK ω) hB)
    have hinner : (fun t => centeredMixedDeriv m c l (fun z =>
        Real.exp (-v * (∑ j ∈ (i :: l).toFinset, (q * Function.update z i t j) ^ 2) / 2) *
          ∫ ω, Real.exp (∑ j ∈ (i :: l).toFinset,
            q * Function.update z i t j * X j ω) * G ω ∂μ)) =
        fun t => ∫ ω, Real.exp (-v * (q * t) ^ 2 / 2) *
          Real.exp (q * t * X i ω) * Y ω ∂μ := by
      funext t
      let Gt : Ω → ℝ := fun ω =>
        (Real.exp (-v * (q * t) ^ 2 / 2) * Real.exp (q * t * X i ω)) * G ω
      have hGtm : AEStronglyMeasurable Gt μ := by
        exact ((Real.continuous_exp.comp_aestronglyMeasurable
          ((hX i).const_mul (q * t))).const_mul
            (Real.exp (-v * (q * t) ^ 2 / 2))).mul hG
      let Kt : ℝ := Real.exp (|v| * (q * t) ^ 2 / 2) *
        Real.exp (|q * t| * |C i|) * K
      have hGtK (ω : Ω) : ‖Gt ω‖ ≤ Kt := by
        dsimp only [Gt, Kt]
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have hv : Real.exp (-v * (q * t) ^ 2 / 2) ≤
            Real.exp (|v| * (q * t) ^ 2 / 2) := by
          apply Real.exp_le_exp.2
          nlinarith [sq_nonneg (q * t), neg_abs_le v]
        have hx : Real.exp (q * t * X i ω) ≤
            Real.exp (|q * t| * |C i|) := by
          apply Real.exp_le_exp.2
          calc
            q * t * X i ω ≤ |q * t * X i ω| := le_abs_self _
            _ = |q * t| * |X i ω| := abs_mul _ _
            _ ≤ |q * t| * |C i| := mul_le_mul_of_nonneg_left
              ((hC i ω).trans (le_abs_self (C i))) (abs_nonneg (q * t))
        calc
          Real.exp (-v * (q * t) ^ 2 / 2) * Real.exp (q * t * X i ω) * ‖G ω‖ ≤
              Real.exp (|v| * (q * t) ^ 2 / 2) *
                Real.exp (|q * t| * |C i|) * ‖G ω‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hv hx (Real.exp_pos _).le (Real.exp_pos _).le) (norm_nonneg _)
          _ ≤ Real.exp (|v| * (q * t) ^ 2 / 2) *
              Real.exp (|q * t| * |C i|) * K :=
            mul_le_mul_of_nonneg_left (hK ω)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      calc
        centeredMixedDeriv m c l (fun z =>
            Real.exp (-v * (∑ j ∈ (i :: l).toFinset,
              (q * Function.update z i t j) ^ 2) / 2) *
              ∫ ω, Real.exp (∑ j ∈ (i :: l).toFinset,
                q * Function.update z i t j * X j ω) * G ω ∂μ) =
            centeredMixedDeriv m c l (fun z =>
              Real.exp (-v * (∑ j ∈ l.toFinset, (q * z j) ^ 2) / 2) *
                ∫ ω, Real.exp (∑ j ∈ l.toFinset, q * z j * X j ω) * Gt ω ∂μ) := by
                  congr 1
                  funext z
                  have hsum_sq : ∑ j ∈ (i :: l).toFinset,
                      (q * Function.update z i t j) ^ 2 =
                      (q * t) ^ 2 + ∑ j ∈ l.toFinset, (q * z j) ^ 2 := by
                    simp only [List.toFinset_cons, sum_insert hil, Function.update_self]
                    congr 1
                    refine Finset.sum_congr rfl fun j hj => ?_
                    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hil)]
                  have hsum_X (ω : Ω) : ∑ j ∈ (i :: l).toFinset,
                      q * Function.update z i t j * X j ω =
                      q * t * X i ω + ∑ j ∈ l.toFinset, q * z j * X j ω := by
                    simp only [List.toFinset_cons, sum_insert hil, Function.update_self]
                    congr 1
                    refine Finset.sum_congr rfl fun j hj => ?_
                    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hil)]
                  rw [hsum_sq]
                  dsimp only [Gt]
                  rw [← integral_const_mul, ← integral_const_mul]
                  refine integral_congr_ae (μ := μ)
                    (Filter.Eventually.of_forall fun ω : Ω => ?_)
                  change Real.exp (-v * ((q * t) ^ 2 +
                      ∑ j ∈ l.toFinset, (q * z j) ^ 2) / 2) *
                      (Real.exp (∑ j ∈ (i :: l).toFinset,
                        q * Function.update z i t j * X j ω) * G ω) = _
                  rw [hsum_X ω, Real.exp_add]
                  have hvsplit : -v * ((q * t) ^ 2 +
                      ∑ j ∈ l.toFinset, (q * z j) ^ 2) / 2 =
                      -v * (q * t) ^ 2 / 2 +
                        -v * (∑ j ∈ l.toFinset, (q * z j) ^ 2) / 2 := by
                    ring
                  rw [hvsplit, Real.exp_add]
                  ring
        _ = ∫ ω, (∏ j ∈ l.toFinset,
              (q ^ m * scaledHermite m v (X j ω) - c)) * Gt ω ∂μ :=
            (ih hGtm hGtK hl.2).symm
        _ = ∫ ω, Real.exp (-v * (q * t) ^ 2 / 2) *
              Real.exp (q * t * X i ω) * Y ω ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω : Ω => ?_)
            simp only [Gt, Y]
            ring
    simp only [centeredMixedDeriv]
    rw [hinner]
    have hzero : centeredMixedDeriv m c l (fun z =>
        Real.exp (-v * (∑ j ∈ (i :: l).toFinset,
          (q * Function.update z i 0 j) ^ 2) / 2) *
          ∫ ω, Real.exp (∑ j ∈ (i :: l).toFinset,
            q * Function.update z i 0 j * X j ω) * G ω ∂μ) =
        ∫ ω, Y ω ∂μ := by
      simpa using congrFun hinner 0
    rw [hzero]
    have hscaled := integral_pow_mul_scaledHermite_mul_eq_iteratedDeriv
      (hX i) (hC i) hYm hYB m v q
    have heq : (fun t => ∫ ω,
        Real.exp (-v * (q * t) ^ 2 / 2) * Real.exp (q * t * X i ω) * Y ω ∂μ) =
        fun t => Real.exp (-v * (q * t) ^ 2 / 2) *
          ∫ ω, Real.exp (q * t * X i ω) * Y ω ∂μ := by
      funext t
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      ring
    rw [heq, ← hscaled]
    rw [← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [List.toFinset_cons, prod_insert hil, Y]
      ring
    · exact ((integrable_scaledHermite (hX i) (hC i) m v).const_mul
        (q ^ m)).mul_bdd hYm (Filter.Eventually.of_forall hYB)
    · exact (Integrable.of_bound hYm (B * K) (Filter.Eventually.of_forall hYB)).const_mul c


end ProbabilityTheory
