/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.UnitInterval

/-!
# The cubic smoothstep and its bump

The cubic smoothstep `ϑ(r) = 3 u² - 2 u³`, `u = max 0 (min 1 r)`: `0` for `r ≤ 0`, `1` for
`r ≥ 1`, with `ϑ(r) + ϑ(1 - r) = 1`. It is `C¹` with derivative `ϑ' = 6 u (1 - u)`, which has
`0 ≤ ϑ' ≤ 3/2` and is `6`-Lipschitz. Its bump `φ(t) = ϑ(3/2 + 2t) ϑ(3/2 - 2t) = ϑ(2 (3/4 - |t|))`
is even, `1` on `|t| ≤ 1/4`, `0` on `|t| ≥ 3/4`, its integer translates sum to `1`
(`φ(t) + φ(t - 1) = 1` on `[0, 1]`), `|φ'| ≤ 3` and `φ'` is `24`-Lipschitz. These are the
functions `ϑ`, `φ` of MBM1 §5 (*Maxwell block analysis*, MBM1.tex:1131–1143) with its printed
constants.

* `Real.hasDerivAt_cubicSmoothstep`, `Real.cubicSmoothstepSlope_nonneg`,
  `Real.cubicSmoothstepSlope_le`, `Real.abs_cubicSmoothstepSlope_sub_le`;
* `Real.smoothstepBump_eq`: `φ(t) = ϑ(2 (3/4 - |t|))`;
* `Real.smoothstepBump_add_smoothstepBump_sub_one`: the partition of unity;
* `Real.hasDerivAt_smoothstepBump`, `Real.abs_smoothstepBumpSlope_le`,
  `Real.abs_smoothstepBumpSlope_sub_le`: `|φ'| ≤ 3`, `φ'` `24`-Lipschitz;
* `Real.abs_smoothstepBump_sub_le`, `Real.abs_smoothstepBump_sub_sub_le`: the first and second
  differences, `|φ(a) - φ(b)| ≤ 3 |a - b|`, `|φ(a + h) - φ(a) - (φ(b + h) - φ(b))| ≤
  24 |h| |a - b|`.
-/

@[expose] public section

open Set Filter Topology intervalIntegral

namespace Real

/-- **The cubic smoothstep** `ϑ(r) = 3 u² - 2 u³`, `u = max 0 (min 1 r)` (MBM1.tex:1131: `0` for
`r ≤ 0`, `3 r² - 2 r³` on `[0, 1]`, `1` for `r ≥ 1`). -/
noncomputable def cubicSmoothstep (r : ℝ) : ℝ :=
  3 * max 0 (min 1 r) ^ 2 - 2 * max 0 (min 1 r) ^ 3

/-- **The derivative of the cubic smoothstep** `ϑ'(r) = 6 u (1 - u)`, `u = max 0 (min 1 r)`. -/
noncomputable def cubicSmoothstepSlope (r : ℝ) : ℝ :=
  6 * max 0 (min 1 r) * (1 - max 0 (min 1 r))

theorem cubicSmoothstep_of_nonpos {r : ℝ} (hr : r ≤ 0) : cubicSmoothstep r = 0 := by
  simp [cubicSmoothstep, max_eq_left (min_le_of_right_le hr)]

theorem cubicSmoothstep_of_one_le {r : ℝ} (hr : 1 ≤ r) : cubicSmoothstep r = 1 := by
  rw [cubicSmoothstep, min_eq_left hr, max_eq_right zero_le_one]
  norm_num

theorem cubicSmoothstep_of_mem_Icc {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    cubicSmoothstep r = 3 * r ^ 2 - 2 * r ^ 3 := by
  rw [cubicSmoothstep, min_eq_right h1, max_eq_right h0]

theorem cubicSmoothstepSlope_of_nonpos {r : ℝ} (hr : r ≤ 0) : cubicSmoothstepSlope r = 0 := by
  simp [cubicSmoothstepSlope, max_eq_left (min_le_of_right_le hr)]

theorem cubicSmoothstepSlope_of_one_le {r : ℝ} (hr : 1 ≤ r) : cubicSmoothstepSlope r = 0 := by
  rw [cubicSmoothstepSlope, min_eq_left hr, max_eq_right zero_le_one]
  norm_num

theorem cubicSmoothstepSlope_of_mem_Icc {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    cubicSmoothstepSlope r = 6 * r * (1 - r) := by
  rw [cubicSmoothstepSlope, min_eq_right h1, max_eq_right h0]

theorem clamp_mem_Icc (r : ℝ) : 0 ≤ max 0 (min 1 r) ∧ max 0 (min 1 r) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cubicSmoothstep_nonneg (r : ℝ) : 0 ≤ cubicSmoothstep r := by
  obtain ⟨h0, h1⟩ := clamp_mem_Icc r
  rw [cubicSmoothstep]
  nlinarith [sq_nonneg (max 0 (min 1 r)), mul_nonneg (sq_nonneg (max 0 (min 1 r))) h0]

theorem cubicSmoothstep_le_one (r : ℝ) : cubicSmoothstep r ≤ 1 := by
  obtain ⟨h0, h1⟩ := clamp_mem_Icc r
  rw [cubicSmoothstep]
  nlinarith [mul_nonneg (sq_nonneg (1 - max 0 (min 1 r))) h0]

/-- **`ϑ(r) + ϑ(1 - r) = 1`** (MBM1.tex:1138). -/
theorem cubicSmoothstep_add_cubicSmoothstep_one_sub (r : ℝ) :
    cubicSmoothstep r + cubicSmoothstep (1 - r) = 1 := by
  have hc : max 0 (min 1 (1 - r)) = 1 - max 0 (min 1 r) := by
    rcases le_total r 0 with h | h
    · rw [max_eq_left (min_le_of_right_le h), min_eq_left (by linarith), max_eq_right zero_le_one]
      norm_num
    rcases le_total r 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_left h', max_eq_right zero_le_one, min_eq_right (by linarith),
        max_eq_left (by linarith)]
      norm_num
  rw [cubicSmoothstep, cubicSmoothstep, hc]
  ring

theorem cubicSmoothstepSlope_nonneg (r : ℝ) : 0 ≤ cubicSmoothstepSlope r := by
  obtain ⟨h0, h1⟩ := clamp_mem_Icc r
  rw [cubicSmoothstepSlope]
  have : 0 ≤ 1 - max 0 (min 1 r) := by linarith
  positivity

theorem cubicSmoothstepSlope_le (r : ℝ) : cubicSmoothstepSlope r ≤ 3 / 2 := by
  rw [cubicSmoothstepSlope]
  nlinarith [sq_nonneg (2 * max 0 (min 1 r) - 1)]

/-- **`ϑ'` is `6`-Lipschitz.** -/
theorem abs_cubicSmoothstepSlope_sub_le (r s : ℝ) :
    |cubicSmoothstepSlope r - cubicSmoothstepSlope s| ≤ 6 * |r - s| := by
  obtain ⟨hu0, hu1⟩ := clamp_mem_Icc r
  obtain ⟨hv0, hv1⟩ := clamp_mem_Icc s
  set u := max 0 (min 1 r)
  set v := max 0 (min 1 s)
  have e : cubicSmoothstepSlope r - cubicSmoothstepSlope s = 6 * (u - v) * (1 - u - v) := by
    simp only [cubicSmoothstepSlope, u, v]
    ring
  have hw : |1 - u - v| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  calc 6 * |u - v| * |1 - u - v| ≤ 6 * |u - v| * 1 := by gcongr
    _ ≤ 6 * |r - s| := by
        rw [mul_one]
        -- the clamp is `Set.projIcc 0 1`, a contraction
        exact mul_le_mul_of_nonneg_left
          (Set.abs_projIcc_sub_projIcc (a := (0 : ℝ)) (b := 1) zero_le_one) (by norm_num)

theorem continuous_cubicSmoothstepSlope : Continuous cubicSmoothstepSlope := by
  unfold cubicSmoothstepSlope
  fun_prop

/-- **The cubic smoothstep is `C¹`**: `ϑ' = 6 u (1 - u)` everywhere, including the junctions
`r = 0, 1`, where both one-sided derivatives vanish. -/
theorem hasDerivAt_cubicSmoothstep (r : ℝ) :
    HasDerivAt cubicSmoothstep (cubicSmoothstepSlope r) r := by
  have hp : ∀ x : ℝ, HasDerivAt (fun x ↦ 3 * x ^ 2 - 2 * x ^ 3) (6 * x * (1 - x)) x := fun x ↦ by
    have := ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)
    convert this using 1
    push_cast
    ring
  have hlo : ∀ a : ℝ, HasDerivWithinAt cubicSmoothstep 0 (Iic a) a →
      HasDerivWithinAt cubicSmoothstep 0 (Ici a) a → HasDerivAt cubicSmoothstep 0 a :=
    fun a h1 h2 ↦ by
      have := h1.union h2
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [cubicSmoothstepSlope_of_nonpos h.le]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy using cubicSmoothstep_of_nonpos hy.le
  · rw [cubicSmoothstepSlope_of_nonpos le_rfl]
    refine hlo 0 ((hasDerivWithinAt_const 0 _ (0 : ℝ)).congr
      (fun y hy ↦ cubicSmoothstep_of_nonpos hy) (cubicSmoothstep_of_nonpos le_rfl)) ?_
    have h2 := (hp 0).hasDerivWithinAt (s := Ici 0)
    norm_num at h2
    refine h2.congr_of_eventuallyEq ?_ (cubicSmoothstep_of_mem_Icc le_rfl zero_le_one)
    filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with y hy using cubicSmoothstep_of_mem_Icc hy.1 hy.2.le
  rcases lt_trichotomy r 1 with h' | rfl | h'
  · rw [cubicSmoothstepSlope_of_mem_Icc h.le h'.le]
    refine (hp r).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with y hy using cubicSmoothstep_of_mem_Icc hy.1.le hy.2.le
  · rw [cubicSmoothstepSlope_of_one_le le_rfl]
    refine hlo 1 ?_ ((hasDerivWithinAt_const 1 _ (1 : ℝ)).congr
      (fun y hy ↦ cubicSmoothstep_of_one_le hy) (cubicSmoothstep_of_one_le le_rfl))
    have h2 := (hp 1).hasDerivWithinAt (s := Iic 1)
    norm_num at h2
    refine h2.congr_of_eventuallyEq ?_ (cubicSmoothstep_of_mem_Icc zero_le_one le_rfl)
    filter_upwards [inter_mem_nhdsWithin (Iic (1 : ℝ)) (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with y hy using cubicSmoothstep_of_mem_Icc hy.2.le hy.1
  · rw [cubicSmoothstepSlope_of_one_le h'.le]
    refine (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h'] with y hy using cubicSmoothstep_of_one_le hy.le

/-! ### The bump -/

/-- **The smoothstep bump** `φ(t) = ϑ(3/2 + 2 t) ϑ(3/2 - 2 t)`, which is MBM1's
`φ(t) = ϑ(2 (3/4 - |t|))` (MBM1.tex:1131, `smoothstepBump_eq`). -/
noncomputable def smoothstepBump (t : ℝ) : ℝ :=
  cubicSmoothstep (3 / 2 + 2 * t) * cubicSmoothstep (3 / 2 - 2 * t)

/-- **The derivative of the bump** `φ'(t) = 2 ϑ'(3/2 + 2 t) - 2 ϑ'(3/2 - 2 t)`
(`hasDerivAt_smoothstepBump`). -/
noncomputable def smoothstepBumpSlope (t : ℝ) : ℝ :=
  2 * cubicSmoothstepSlope (3 / 2 + 2 * t) - 2 * cubicSmoothstepSlope (3 / 2 - 2 * t)

theorem smoothstepBump_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    smoothstepBump t = cubicSmoothstep (3 / 2 - 2 * t) := by
  rw [smoothstepBump, cubicSmoothstep_of_one_le (by linarith), one_mul]

theorem smoothstepBump_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    smoothstepBump t = cubicSmoothstep (3 / 2 + 2 * t) := by
  rw [smoothstepBump, cubicSmoothstep_of_one_le (r := 3 / 2 - 2 * t) (by linarith), mul_one]

/-- **MBM1's form of the bump**: `φ(t) = ϑ(2 (3/4 - |t|))`. -/
theorem smoothstepBump_eq (t : ℝ) : smoothstepBump t = cubicSmoothstep (2 * (3 / 4 - |t|)) := by
  rcases le_total 0 t with ht | ht
  · rw [smoothstepBump_of_nonneg ht, abs_of_nonneg ht]
    ring_nf
  · rw [smoothstepBump_of_nonpos ht, abs_of_nonpos ht]
    ring_nf

theorem smoothstepBump_neg (t : ℝ) : smoothstepBump (-t) = smoothstepBump t := by
  rw [smoothstepBump_eq, smoothstepBump_eq, abs_neg]

theorem smoothstepBump_nonneg (t : ℝ) : 0 ≤ smoothstepBump t :=
  mul_nonneg (cubicSmoothstep_nonneg _) (cubicSmoothstep_nonneg _)

theorem smoothstepBump_le_one (t : ℝ) : smoothstepBump t ≤ 1 := by
  rw [smoothstepBump_eq]
  exact cubicSmoothstep_le_one _

theorem smoothstepBump_eq_zero {t : ℝ} (ht : 3 / 4 ≤ |t|) : smoothstepBump t = 0 := by
  rw [smoothstepBump_eq]
  exact cubicSmoothstep_of_nonpos (by linarith)

theorem smoothstepBump_eq_one {t : ℝ} (ht : |t| ≤ 1 / 4) : smoothstepBump t = 1 := by
  rw [smoothstepBump_eq]
  exact cubicSmoothstep_of_one_le (by linarith)

/-- **The translates of the bump by `1` sum to `1` on `[0, 1]`** (MBM1.tex:1138:
`∑_j φ(t - j) = 1`). -/
theorem smoothstepBump_add_smoothstepBump_sub_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    smoothstepBump t + smoothstepBump (t - 1) = 1 := by
  rw [smoothstepBump_of_nonneg h0, smoothstepBump_of_nonpos (by linarith),
    show 3 / 2 + 2 * (t - 1) = 1 - (3 / 2 - 2 * t) by ring]
  exact cubicSmoothstep_add_cubicSmoothstep_one_sub _

theorem smoothstepBumpSlope_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    smoothstepBumpSlope t = -2 * cubicSmoothstepSlope (3 / 2 - 2 * t) := by
  rw [smoothstepBumpSlope, cubicSmoothstepSlope_of_one_le (by linarith)]
  ring

theorem smoothstepBumpSlope_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    smoothstepBumpSlope t = 2 * cubicSmoothstepSlope (3 / 2 + 2 * t) := by
  rw [smoothstepBumpSlope, cubicSmoothstepSlope_of_one_le (r := 3 / 2 - 2 * t) (by linarith)]
  ring

theorem continuous_smoothstepBumpSlope : Continuous smoothstepBumpSlope := by
  have := continuous_cubicSmoothstepSlope
  unfold smoothstepBumpSlope
  fun_prop

/-- **The bump is `C¹`**, `φ' = 2 ϑ'(3/2 + 2 t) - 2 ϑ'(3/2 - 2 t)`. -/
theorem hasDerivAt_smoothstepBump (t : ℝ) :
    HasDerivAt smoothstepBump (smoothstepBumpSlope t) t := by
  have hf : HasDerivAt (fun t : ℝ ↦ 3 / 2 + 2 * t) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (3 / 2 : ℝ)
  have hg : HasDerivAt (fun t : ℝ ↦ 3 / 2 - 2 * t) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (3 / 2 : ℝ)
  have h := ((hasDerivAt_cubicSmoothstep (3 / 2 + 2 * t)).comp t hf).mul
    ((hasDerivAt_cubicSmoothstep (3 / 2 - 2 * t)).comp t hg)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, smoothstepBumpSlope]
  rcases le_total 0 t with ht | ht
  · rw [cubicSmoothstep_of_one_le (r := 3 / 2 + 2 * t) (by linarith),
      cubicSmoothstepSlope_of_one_le (r := 3 / 2 + 2 * t) (by linarith)]
    ring
  · rw [cubicSmoothstep_of_one_le (r := 3 / 2 - 2 * t) (by linarith),
      cubicSmoothstepSlope_of_one_le (r := 3 / 2 - 2 * t) (by linarith)]
    ring

/-- **`|φ'| ≤ 3`** (MBM1.tex:1140). -/
theorem abs_smoothstepBumpSlope_le (t : ℝ) : |smoothstepBumpSlope t| ≤ 3 := by
  rcases le_total 0 t with ht | ht
  · rw [smoothstepBumpSlope_of_nonneg ht, abs_le]
    constructor <;> nlinarith [cubicSmoothstepSlope_nonneg (3 / 2 - 2 * t),
      cubicSmoothstepSlope_le (3 / 2 - 2 * t)]
  · rw [smoothstepBumpSlope_of_nonpos ht, abs_le]
    constructor <;> nlinarith [cubicSmoothstepSlope_nonneg (3 / 2 + 2 * t),
      cubicSmoothstepSlope_le (3 / 2 + 2 * t)]

/-- **`φ'` is `24`-Lipschitz** (MBM1.tex:1140). -/
theorem abs_smoothstepBumpSlope_sub_le (a b : ℝ) :
    |smoothstepBumpSlope a - smoothstepBumpSlope b| ≤ 24 * |a - b| := by
  have hpos : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |smoothstepBumpSlope a - smoothstepBumpSlope b| ≤ 24 * |a - b| := fun a b ha hb ↦ by
    rw [smoothstepBumpSlope_of_nonneg ha, smoothstepBumpSlope_of_nonneg hb, ← mul_sub, abs_mul]
    have := abs_cubicSmoothstepSlope_sub_le (3 / 2 - 2 * a) (3 / 2 - 2 * b)
    rw [show 3 / 2 - 2 * a - (3 / 2 - 2 * b) = -2 * (a - b) by ring, abs_mul] at this
    norm_num at this ⊢
    linarith
  have hneg : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 →
      |smoothstepBumpSlope a - smoothstepBumpSlope b| ≤ 24 * |a - b| := fun a b ha hb ↦ by
    rw [smoothstepBumpSlope_of_nonpos ha, smoothstepBumpSlope_of_nonpos hb, ← mul_sub, abs_mul]
    have := abs_cubicSmoothstepSlope_sub_le (3 / 2 + 2 * a) (3 / 2 + 2 * b)
    rw [show 3 / 2 + 2 * a - (3 / 2 + 2 * b) = 2 * (a - b) by ring, abs_mul] at this
    norm_num at this ⊢
    linarith
  have hmix : ∀ a b : ℝ, b ≤ 0 → 0 ≤ a →
      |smoothstepBumpSlope a - smoothstepBumpSlope b| ≤ 24 * |a - b| := fun a b hb ha ↦ by
    have h1 := hpos a 0 ha le_rfl
    have h2 := hneg 0 b le_rfl hb
    have h3 := abs_sub_le (smoothstepBumpSlope a) (smoothstepBumpSlope 0) (smoothstepBumpSlope b)
    rw [sub_zero] at h1
    rw [zero_sub, abs_neg] at h2
    rw [abs_of_nonneg ha] at h1
    rw [abs_of_nonpos hb] at h2
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
    linarith
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · exact hpos a b ha hb
  · exact hmix a b hb ha
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact hmix b a ha hb
  · exact hneg a b ha hb

theorem smoothstepBump_sub (a b : ℝ) :
    smoothstepBump a - smoothstepBump b = ∫ t in b..a, smoothstepBumpSlope t :=
  (integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_smoothstepBump t)
    (continuous_smoothstepBumpSlope.intervalIntegrable _ _)).symm

/-- **The bump is `3`-Lipschitz.** -/
theorem abs_smoothstepBump_sub_le (a b : ℝ) :
    |smoothstepBump a - smoothstepBump b| ≤ 3 * |a - b| := by
  rw [smoothstepBump_sub, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const fun t _ ↦ by
    rw [Real.norm_eq_abs]; exact abs_smoothstepBumpSlope_le t

/-- **The second difference of the bump**: `φ'` being `24`-Lipschitz,
`|φ(a + h) - φ(a) - (φ(b + h) - φ(b))| ≤ 24 |h| |a - b|`. -/
theorem abs_smoothstepBump_sub_sub_le (a b h : ℝ) :
    |smoothstepBump (a + h) - smoothstepBump a - (smoothstepBump (b + h) - smoothstepBump b)|
      ≤ 24 * |h| * |a - b| := by
  have e (c : ℝ) : smoothstepBump (c + h) - smoothstepBump c =
      ∫ x in (0 : ℝ)..h, smoothstepBumpSlope (x + c) := by
    rw [smoothstepBump_sub, integral_comp_add_right, zero_add, add_comm h c]
  have hi (c : ℝ) : IntervalIntegrable (fun x ↦ smoothstepBumpSlope (x + c))
      MeasureTheory.volume 0 h :=
    (continuous_smoothstepBumpSlope.comp (continuous_id.add continuous_const)).intervalIntegrable
      _ _
  rw [e, e, ← integral_sub (hi a) (hi b), ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := 24 * |a - b|)
    (f := fun x ↦ smoothstepBumpSlope (x + a) - smoothstepBumpSlope (x + b)) fun x _ ↦ by
      rw [Real.norm_eq_abs]
      have := abs_smoothstepBumpSlope_sub_le (x + a) (x + b)
      rwa [show x + a - (x + b) = a - b by ring] at this
  rw [sub_zero] at this
  refine this.trans (le_of_eq ?_)
  ring

end Real
