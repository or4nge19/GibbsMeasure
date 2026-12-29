/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.TorusHeatKernelNorm
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# The truncated heat kernel of the torus away from its pole (rs17 §30.1)

On the unit torus `(ℤ/n)^ι`, `d = |ι|`, `K_t = torusHeatKernel n t` is the kernel of
`e^{-t Δ_1}`, `(e^{-t Δ_1} δ_z)(x) = K_t(z - x)`
(`LatticeResolvent.exp_neg_smul_latticeLaplacianCLM_single_apply`). For a scale `1 ≤ m ≤ n` let
`K_{2,m} = truncatedHeatKernel n (m²)` and `K_{1,m}` its difference in a direction `μ`. With the
periodic `ℓ¹` distance `torusDist`, the second line of rs17 (30.1):

* `truncatedHeatKernel_far_l2_le`: `∑_{|z - x| ≥ m/2} K_{2,m}(z - x)² ≤ d! 160^d m⁴ / m^d`;
* `truncatedHeatKernel_sub_far_l2_le`:
  `∑_{|z - x| ≥ m/2} (K_{2,m}(z - x - e_μ) - K_{2,m}(z - x))² ≤ 444 (d+2)! 320^d m⁴ / m^{d+2}`,

i.e. `‖1_{far} K_{p,m}‖₂ ≤ H_d m^{p - d/2}` for `p = 2, 1`. Both follow, by Minkowski in the heat
time (`sum_sq_intervalIntegral_le`), from the same bounds for `K_t`, `0 ≤ t ≤ m²`, uniform in `t`.
Their operator bounds hold for arbitrary real Banach coefficients.

With `r = (t + 1)^{-1/2}`, `∑_far K_t² ≤ sup K_t · ∑_far K_t`, where `sup K_t ≤ (5 r)^d`
(`torusHeatKernel_le_pow`: the periodised sup bound) and
`∑_far K_t ≤ e^{-r m/2} ∑_z K_t(z - x) e^{r |z - x|} ≤ e^{-r m/2} 16^d` (the exponential moment
from the kernel identity at `u = e^r`); for the difference, `sup ≤ 3 r (10 r)^d`
(`abs_torusHeatKernel_sub_le_pow`) and the exponential moment gains `37 r`
(`sum_abs_torusHeatKernel_sub_mul_exp_le`). Finally `y^k e^{-y} ≤ k!` at `y = r m/2`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

omit [DecidableEq ι] [NeZero n] in
/-- The periodic distance from `x` to `x + w` is the length of `w`. -/
theorem torusDist_self_add (x w : ι → ZMod n) :
    torusDist x (x + w) = ∑ ν, |((w ν).valMinAbs : ℝ)| := by
  simp only [torusDist, Pi.add_apply, sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg,
    Nat.cast_natAbs, Int.cast_abs]

/-- **Far sums by an exponential weight**: for `f ≥ 0` and `s ≥ 0`,
`∑_{torusDist x z ≥ R} f(z) ≤ e^{-s R} ∑_z f(z) e^{s torusDist x z}`. -/
theorem sum_filter_le_torusDist_le {f : (ι → ZMod n) → ℝ} (hf : ∀ z, 0 ≤ f z) {s : ℝ}
    (hs : 0 ≤ s) (x : ι → ZMod n) (R : ℝ) :
    ∑ z ∈ univ.filter (fun z ↦ R ≤ torusDist x z), f z ≤
      Real.exp (-(s * R)) * ∑ z, f z * Real.exp (s * torusDist x z) := by
  rw [mul_sum]
  refine (sum_le_sum fun z hz ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun z _ _ ↦ by have := hf z; positivity)
  have hR : R ≤ torusDist x z := (mem_filter.1 hz).2
  calc f z ≤ f z * Real.exp (-(s * R) + s * torusDist x z) :=
        le_mul_of_one_le_right (hf z) (Real.one_le_exp (by nlinarith))
    _ = Real.exp (-(s * R)) * (f z * Real.exp (s * torusDist x z)) := by
        rw [Real.exp_add]; ring

/-- **The exponential moment of the torus kernel in `torusDist`** (`sum_torusHeatKernel_mul_exp_le`
centred at `x`). -/
theorem sum_torusHeatKernel_mul_exp_torusDist_le {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (x : ι → ZMod n) :
    ∑ z, torusHeatKernel n τ (z - x) * Real.exp (s * torusDist x z) ≤
      (2 * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2))) ^ Fintype.card ι := by
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  simpa [torusDist_self_add] using sum_torusHeatKernel_mul_exp_le (n := n) (ι := ι) hτ hs

/-- **The exponential moment of the differenced torus kernel in `torusDist`**
(`sum_abs_torusHeatKernel_sub_mul_exp_le` centred at `x`). -/
theorem sum_abs_torusHeatKernel_sub_mul_exp_torusDist_le {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (x : ι → ZMod n) (μ : ι) :
    ∑ z, |torusHeatKernel n τ (z - x - Pi.single μ 1) - torusHeatKernel n τ (z - x)| *
        Real.exp (s * torusDist x z) ≤
      ((Real.exp s - Real.exp (-s)) * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2)) +
        2 * latticeHeatKernel τ 0) *
        (2 * Real.exp (τ * (Real.exp s + Real.exp (-s) - 2))) ^ (Fintype.card ι - 1) := by
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  simpa [torusDist_self_add] using sum_abs_torusHeatKernel_sub_mul_exp_le (n := n) hτ hs μ

/-- On the time scale `r = (t + 1)^{-1/2}`, `t ≥ 0`: `exp (t (e^r + e^{-r} - 2)) ≤ 8`. -/
theorem exp_mul_exp_add_exp_neg_sub_two_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * (Real.exp (√(t + 1))⁻¹ + Real.exp (-(√(t + 1))⁻¹) - 2)) ≤ 8 := by
  set r := (√(t + 1))⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = (t + 1)⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt (by linarith)]
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
  have h := Real.exp_add_exp_neg_le_two_add_two_mul_sq (x := r) (by rwa [abs_of_nonneg hr0])
  have htr : t * r ^ 2 ≤ 1 := by
    rw [hr2, ← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  have h8 : Real.exp 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  refine (Real.exp_le_exp.2 ?_).trans h8
  nlinarith

/-- **The torus kernel away from its pole, at one time**: for `0 ≤ t ≤ m²`, `1 ≤ m ≤ n`,
`∑_{torusDist x z ≥ m/2} K_t(z - x)² ≤ d! 160^d / m^d`. -/
theorem sum_filter_torusHeatKernel_sq_le {t m : ℝ} (ht : 0 ≤ t) (htm : t ≤ m ^ 2) (hm : 1 ≤ m)
    (hmn : m ≤ n) (x : ι → ZMod n) :
    ∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z), torusHeatKernel n t (z - x) ^ 2 ≤
      (Fintype.card ι)! * 160 ^ Fintype.card ι / m ^ Fintype.card ι := by
  set d := Fintype.card ι
  set r := (√(t + 1))⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have htn : t ≤ (n : ℝ) ^ 2 := htm.trans (pow_le_pow_left₀ (by linarith) hmn 2)
  have hK0 := torusHeatKernel_nonneg (n := n) (ι := ι) ht
  have hsup := torusHeatKernel_le_pow (n := n) (ι := ι) ht htn
  have hE := exp_mul_exp_add_exp_neg_sub_two_le ht
  have hmom := sum_torusHeatKernel_mul_exp_torusDist_le (n := n) ht hr0.le x
  rw [← hr] at hE
  have htail := sum_filter_le_torusDist_le (fun z ↦ hK0 (z - x)) hr0.le x (m / 2)
  have hy := Real.pow_mul_exp_neg_le_factorial (y := r * (m / 2)) (by positivity) d
  have h16 : (2 * Real.exp (t * (Real.exp r + Real.exp (-r) - 2))) ^ d ≤ 16 ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  calc ∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z), torusHeatKernel n t (z - x) ^ 2
      ≤ ∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z),
          (5 * r) ^ d * torusHeatKernel n t (z - x) :=
        sum_le_sum fun z _ ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (hsup _) (hK0 _)
    _ ≤ (5 * r) ^ d * (Real.exp (-(r * (m / 2))) * 16 ^ d) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (htail.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hmom.trans h16) (Real.exp_pos _).le
    _ = (5 * r) ^ d * 16 ^ d * Real.exp (-(r * (m / 2))) := by ring
    _ = 160 ^ d * ((r * (m / 2)) ^ d * Real.exp (-(r * (m / 2)))) / m ^ d := by
        rw [← mul_pow, show 5 * r * 16 = 160 * (r * (m / 2)) / m by field_simp; ring, div_pow,
          mul_pow]
        ring
    _ ≤ 160 ^ d * d ! / m ^ d := by gcongr
    _ = d ! * 160 ^ d / m ^ d := by ring

/-- **The differenced torus kernel away from its pole, at one time**: for `0 ≤ t ≤ m²`,
`1 ≤ m ≤ n`, `∑_{torusDist x z ≥ m/2} (K_t(z - x - e_μ) - K_t(z - x))² ≤
444 (d+2)! 320^d / m^{d+2}`. -/
theorem sum_filter_torusHeatKernel_sub_sq_le {t m : ℝ} (ht : 0 ≤ t) (htm : t ≤ m ^ 2)
    (hm : 1 ≤ m) (hmn : m ≤ n) (x : ι → ZMod n) (μ : ι) :
    ∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z),
        (torusHeatKernel n t (z - x - Pi.single μ 1) - torusHeatKernel n t (z - x)) ^ 2 ≤
      444 * (Fintype.card ι + 2)! * 320 ^ Fintype.card ι / m ^ (Fintype.card ι + 2) := by
  set d := Fintype.card ι
  set r := (√(t + 1))⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
  have htn : t ≤ (n : ℝ) ^ 2 := htm.trans (pow_le_pow_left₀ (by linarith) hmn 2)
  set g : (ι → ZMod n) → ℝ := fun z ↦
    |torusHeatKernel n t (z - x - Pi.single μ 1) - torusHeatKernel n t (z - x)| with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ abs_nonneg _
  have hsup : ∀ z, g z ≤ 3 * r * (10 * r) ^ d := fun z ↦
    abs_torusHeatKernel_sub_le_pow ht htn (z - x) μ
  have hE := exp_mul_exp_add_exp_neg_sub_two_le ht
  have hmom := sum_abs_torusHeatKernel_sub_mul_exp_torusDist_le (n := n) ht hr0.le x μ
  rw [← hr] at hE
  have hsinh := Real.exp_sub_exp_neg_le_four_mul hr0.le hr1
  have hp : 2 * latticeHeatKernel t 0 ≤ 5 * r := by
    have := inv_natCast_add_two_mul_latticeHeatKernel_zero_le (n := n) ht htn
    have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    linarith
  have hW : ((Real.exp r - Real.exp (-r)) * Real.exp (t * (Real.exp r + Real.exp (-r) - 2)) +
      2 * latticeHeatKernel t 0) ≤ 37 * r := by
    nlinarith [Real.exp_pos (t * (Real.exp r + Real.exp (-r) - 2))]
  have h16 : (2 * Real.exp (t * (Real.exp r + Real.exp (-r) - 2))) ^ (d - 1) ≤ 16 ^ d :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1))
  have hmom' : ∑ z, g z * Real.exp (r * torusDist x z) ≤ 37 * r * 16 ^ d :=
    hmom.trans (mul_le_mul hW h16 (by positivity) (by positivity))
  have htail := sum_filter_le_torusDist_le hg0 hr0.le x (m / 2)
  have hy := Real.pow_mul_exp_neg_le_factorial (y := r * (m / 2)) (by positivity) (d + 2)
  calc ∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z),
        (torusHeatKernel n t (z - x - Pi.single μ 1) - torusHeatKernel n t (z - x)) ^ 2
      = ∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z), g z * g z :=
        sum_congr rfl fun z _ ↦ by rw [hg, ← sq, sq_abs]
    _ ≤ ∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z), 3 * r * (10 * r) ^ d * g z :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hsup z) (hg0 z)
    _ ≤ 3 * r * (10 * r) ^ d * (Real.exp (-(r * (m / 2))) * (37 * r * 16 ^ d)) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (htail.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hmom' (Real.exp_pos _).le
    _ = 111 * r ^ 2 * ((10 * r) ^ d * 16 ^ d) * Real.exp (-(r * (m / 2))) := by ring
    _ = 444 * 320 ^ d * ((r * (m / 2)) ^ (d + 2) * Real.exp (-(r * (m / 2)))) /
          m ^ (d + 2) := by
        rw [← mul_pow, show 10 * r * 16 = 320 * (r * (m / 2)) / m by field_simp; ring, div_pow,
          mul_pow, show r ^ 2 = 4 * (r * (m / 2)) ^ 2 / m ^ 2 by field_simp; ring]
        ring
    _ ≤ 444 * 320 ^ d * (d + 2)! / m ^ (d + 2) := by gcongr
    _ = _ := by ring

/-- **rs17 (30.1), second line, `p = 2`**: for a scale `1 ≤ m ≤ n`, the truncated heat kernel
`K_{2,m} = ∫_0^{m²} K_t dt` satisfies `∑_{torusDist x z ≥ m/2} K_{2,m}(z - x)² ≤ d! 160^d m⁴/m^d`,
i.e. `‖1_{|z| ≥ m/2} K_{2,m}‖₂ ≤ H_d m^{2 - d/2}`. -/
theorem truncatedHeatKernel_far_l2_le {m : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) (x : ι → ZMod n) :
    ∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z), truncatedHeatKernel n (m ^ 2) (z - x) ^ 2 ≤
      (Fintype.card ι)! * 160 ^ Fintype.card ι * m ^ 4 / m ^ Fintype.card ι := by
  have h := sum_sq_intervalIntegral_le (univ.filter fun z ↦ m / 2 ≤ torusDist x z)
    (f := fun t z ↦ torusHeatKernel n t (z - x)) (T := m ^ 2) (by positivity)
    (fun z _ ↦ (continuous_torusHeatKernel (z - x)).intervalIntegrable 0 _)
    fun t ht ↦ by
      rw [Set.uIoc_of_le (by positivity)] at ht
      exact sum_filter_torusHeatKernel_sq_le ht.1.le ht.2 hm hmn x
  refine h.trans_eq ?_
  ring

/-- **rs17 (30.1), second line, `p = 1`**: for a scale `1 ≤ m ≤ n` and a direction `μ`, the
difference `K_{1,m}` of the truncated heat kernel satisfies
`∑_{torusDist x z ≥ m/2} (K_{2,m}(z - x - e_μ) - K_{2,m}(z - x))² ≤ 444 (d+2)! 320^d m⁴/m^{d+2}`,
i.e. `‖1_{|z| ≥ m/2} K_{1,m}‖₂ ≤ H_d m^{1 - d/2}`. -/
theorem truncatedHeatKernel_sub_far_l2_le {m : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) (x : ι → ZMod n)
    (μ : ι) :
    ∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z),
        (truncatedHeatKernel n (m ^ 2) (z - x - Pi.single μ 1) -
          truncatedHeatKernel n (m ^ 2) (z - x)) ^ 2 ≤
      444 * (Fintype.card ι + 2)! * 320 ^ Fintype.card ι * m ^ 4 /
        m ^ (Fintype.card ι + 2) := by
  have h := sum_sq_intervalIntegral_le (univ.filter fun z ↦ m / 2 ≤ torusDist x z)
    (f := fun t z ↦ torusHeatKernel n t (z - x - Pi.single μ 1) - torusHeatKernel n t (z - x))
    (T := m ^ 2) (by positivity)
    (fun z _ ↦ ((continuous_torusHeatKernel (z - x - Pi.single μ 1)).sub
      (continuous_torusHeatKernel (z - x))).intervalIntegrable 0 _)
    fun t ht ↦ by
      rw [Set.uIoc_of_le (by positivity)] at ht
      exact sum_filter_torusHeatKernel_sub_sq_le ht.1.le ht.2 hm hmn x μ
  have hsub : ∀ z, truncatedHeatKernel n (m ^ 2) (z - x - Pi.single μ 1) -
      truncatedHeatKernel n (m ^ 2) (z - x) = ∫ t in (0)..m ^ 2,
        (torusHeatKernel n t (z - x - Pi.single μ 1) - torusHeatKernel n t (z - x)) :=
    fun z ↦ (intervalIntegral.integral_sub
      ((continuous_torusHeatKernel (z - x - Pi.single μ 1)).intervalIntegrable 0 _)
      ((continuous_torusHeatKernel (z - x)).intervalIntegrable 0 _)).symm
  simp_rw [hsub]
  refine h.trans_eq ?_
  ring

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integrated heat operator on an annular source, with arbitrary Banach coefficients.
This is the value estimate for the cutoff commutator in rs17 (51.18c); the full bootstrap
remains owed in Divergences row REG-X. -/
theorem norm_intervalIntegral_exp_apply_le_of_far
    {m : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) (f : (ι → ZMod n) → E) (x : ι → ZMod n)
    (hf : ∀ z, f z ≠ 0 → m / 2 ≤ torusDist x z) :
    ‖(∫ t in (0 : ℝ)..m ^ 2, NormedSpace.exp ((-t) •
        LatticeResolvent.latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1)) f x‖ ≤
      Real.sqrt ((Fintype.card ι)! * 160 ^ Fintype.card ι * m ^ 4 /
        m ^ Fintype.card ι) *
          Real.sqrt (∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z), ‖f z‖ ^ 2) := by
  rw [LatticeResolvent.intervalIntegral_exp_neg_smul_latticeLaplacianCLM_apply]
  let S := univ.filter (fun z ↦ m / 2 ≤ torusDist x z)
  have heq : ∑ z, truncatedHeatKernel n (m ^ 2) (z - x) • f z =
      ∑ z ∈ S, truncatedHeatKernel n (m ^ 2) (z - x) • f z := by
    symm
    apply sum_subset (subset_univ S)
    intro z _ hz
    have hz0 : f z = 0 := by
      by_contra hn
      exact hz (mem_filter.2 ⟨mem_univ _, hf z hn⟩)
    simp only [hz0, smul_zero]
  rw [heq]
  calc
    ‖∑ z ∈ S, truncatedHeatKernel n (m ^ 2) (z - x) • f z‖ ≤
        ∑ z ∈ S, |truncatedHeatKernel n (m ^ 2) (z - x)| * ‖f z‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le S
        (fun z ↦ truncatedHeatKernel n (m ^ 2) (z - x) • f z)
    _ ≤ Real.sqrt (∑ z ∈ S, truncatedHeatKernel n (m ^ 2) (z - x) ^ 2) *
        Real.sqrt (∑ z ∈ S, ‖f z‖ ^ 2) := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt S
        (fun z ↦ |truncatedHeatKernel n (m ^ 2) (z - x)|) (fun z ↦ ‖f z‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (truncatedHeatKernel_far_l2_le hm hmn x)) (Real.sqrt_nonneg _)

/-- An output gradient on an annular source has the corresponding one-scale gain. The
support is measured from the original observation site, including the shifted kernel pole. -/
theorem norm_latticeDerivCLM_intervalIntegral_exp_apply_le_of_far
    {m : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) (f : (ι → ZMod n) → E) (x : ι → ZMod n)
    (hf : ∀ z, f z ≠ 0 → m / 2 ≤ torusDist x z) (μ : ι) :
    ‖LatticeResolvent.latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ
        ((∫ t in (0 : ℝ)..m ^ 2, NormedSpace.exp ((-t) •
          LatticeResolvent.latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1)) f) x‖ ≤
      Real.sqrt (444 * (Fintype.card ι + 2)! * 320 ^ Fintype.card ι * m ^ 4 /
        m ^ (Fintype.card ι + 2)) *
          Real.sqrt (∑ z ∈ univ.filter (fun z ↦ m / 2 ≤ torusDist x z), ‖f z‖ ^ 2) := by
  rw [LatticeResolvent.latticeDerivCLM_intervalIntegral_exp_apply]
  let S := univ.filter (fun z ↦ m / 2 ≤ torusDist x z)
  let K := fun z ↦ truncatedHeatKernel n (m ^ 2) (z - x - Pi.single μ 1) -
    truncatedHeatKernel n (m ^ 2) (z - x)
  have heq : ∑ z, K z • f z = ∑ z ∈ S, K z • f z := by
    symm
    apply sum_subset (subset_univ S)
    intro z _ hz
    have hz0 : f z = 0 := by
      by_contra hn
      exact hz (mem_filter.2 ⟨mem_univ _, hf z hn⟩)
    simp only [hz0, smul_zero]
  change ‖∑ z, K z • f z‖ ≤ _
  rw [heq]
  calc
    ‖∑ z ∈ S, K z • f z‖ ≤ ∑ z ∈ S, |K z| * ‖f z‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le S (fun z ↦ K z • f z)
    _ ≤ Real.sqrt (∑ z ∈ S, K z ^ 2) * Real.sqrt (∑ z ∈ S, ‖f z‖ ^ 2) := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt S (fun z ↦ |K z|) (fun z ↦ ‖f z‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (truncatedHeatKernel_sub_far_l2_le hm hmn x μ)) (Real.sqrt_nonneg _)

end Banach

end LatticeGauge
