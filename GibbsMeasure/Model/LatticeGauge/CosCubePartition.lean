/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CubePartition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The quadratic partition of unity of the cubes

FBM1 §3.3 (the parametrix cutoffs): the one-dimensional cutoff

  `h₀(t) = cos((π/2) min(1, max(0, 2|t| - 1/2)))`

(`cosCutoff`), which is `1` for `|t| ≤ 1/4` (`cosCutoff_eq_one`), `0` for `|t| ≥ 3/4`
(`cosCutoff_eq_zero`), takes values in `[0, 1]`, is `π`-Lipschitz (`abs_cosCutoff_sub_le`), and
satisfies `h₀(t)² + h₀(t - 1)² = 1` on `[0, 1]` (`cosCutoff_sq_add_cosCutoff_sub_one_sq`): on the
overlap the two values are `cos θ` and `sin θ`.

On the fine torus `(ℤ/n)^ι`, `n = s N`, the product cutoffs of the corners `c ∈ (ℤ/N)^ι`,
`h_c(x) = ∏_μ h₀(|x_μ - s c_μ| / s)` (`cosCubePartition`), form a **quadratic** partition of
unity, `∑_c h_c(x)² = 1` (`sum_cosCubePartition_sq_eq_one`), the hypothesis of the parametrix
identity (`Parametrix.mul_sum_eq_one_sub`). The cutoff `h_c` vanishes at distance at least
`3s/4` from the corner in some direction (`cosCubePartition_eq_zero_of_le`), changes by at most
`#ι π d / s` over distance `d` (`abs_cosCubePartition_sub_le`), and at most `2^#ι` corners have a
cutoff not vanishing within `s/4` of a site (`exists_card_le_cosCubePartition_eq_zero`). The
neighbouring corners `□^{~1}` of a corner number at most `3^#ι` (`card_cubeNeighbours_le`).

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3, the cutoffs `h_□`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-! ### The cutoff on the line -/

section Cutoff

/-- **The cutoff of FBM1** `h₀(t) = cos((π/2) min(1, max(0, 2|t| - 1/2)))`. -/
noncomputable def cosCutoff (t : ℝ) : ℝ :=
  Real.cos (Real.pi / 2 * max 0 (min 1 (2 * |t| - 1 / 2)))

theorem cosCutoff_nonneg (t : ℝ) : 0 ≤ cosCutoff t := by
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have : 0 ≤ Real.pi / 2 * max 0 (min 1 (2 * |t| - 1 / 2)) :=
      mul_nonneg (by positivity) (le_max_left _ _)
    linarith [Real.pi_pos]
  · calc Real.pi / 2 * max 0 (min 1 (2 * |t| - 1 / 2)) ≤ Real.pi / 2 * 1 :=
          mul_le_mul_of_nonneg_left (max_le zero_le_one (min_le_left _ _)) (by positivity)
      _ = Real.pi / 2 := mul_one _

theorem cosCutoff_le_one (t : ℝ) : cosCutoff t ≤ 1 :=
  Real.cos_le_one _

theorem cosCutoff_eq_one {t : ℝ} (h : |t| ≤ 1 / 4) : cosCutoff t = 1 := by
  have : max 0 (min 1 (2 * |t| - 1 / 2)) = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [cosCutoff, this, mul_zero, Real.cos_zero]

theorem cosCutoff_eq_zero {t : ℝ} (h : 3 / 4 ≤ |t|) : cosCutoff t = 0 := by
  have : max 0 (min 1 (2 * |t| - 1 / 2)) = 1 := by
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [cosCutoff, this, mul_one, Real.cos_pi_div_two]

theorem cosCutoff_abs (t : ℝ) : cosCutoff |t| = cosCutoff t := by
  rw [cosCutoff, cosCutoff, abs_abs]

/-- **The cutoff is `π`-Lipschitz.** -/
theorem abs_cosCutoff_sub_le (t u : ℝ) : |cosCutoff t - cosCutoff u| ≤ Real.pi * |t - u| := by
  have hclamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b ↦
    (abs_max_sub_max_le_max _ _ _ _).trans (by
      rw [sub_self, abs_zero]
      exact max_le (abs_nonneg _) (abs_min_sub_min_le_max _ _ _ _ |>.trans (by
        rw [sub_self, abs_zero]
        exact max_le (abs_nonneg _) le_rfl)))
  calc |cosCutoff t - cosCutoff u| ≤ |Real.pi / 2 * max 0 (min 1 (2 * |t| - 1 / 2)) -
        Real.pi / 2 * max 0 (min 1 (2 * |u| - 1 / 2))| := Real.abs_cos_sub_cos_le _ _
    _ = Real.pi / 2 * |max 0 (min 1 (2 * |t| - 1 / 2)) - max 0 (min 1 (2 * |u| - 1 / 2))| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    _ ≤ Real.pi / 2 * |(2 * |t| - 1 / 2) - (2 * |u| - 1 / 2)| :=
        mul_le_mul_of_nonneg_left (hclamp _ _) (by positivity)
    _ = Real.pi * |(|t| - |u|)| := by
        rw [show (2 * |t| - 1 / 2) - (2 * |u| - 1 / 2) = 2 * (|t| - |u|) by ring, abs_mul,
          abs_two]
        ring
    _ ≤ Real.pi * |t - u| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) Real.pi_pos.le

/-- **The squares of two neighbouring cutoffs add to one** on `[0, 1]`: the values are `cos θ`
and `sin θ`, `θ = (π/2) min(1, max(0, 2t - 1/2))`. -/
theorem cosCutoff_sq_add_cosCutoff_sub_one_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    cosCutoff t ^ 2 + cosCutoff (t - 1) ^ 2 = 1 := by
  have ht : |t| = t := abs_of_nonneg h0
  have ht1 : |t - 1| = 1 - t := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have hclamp : max 0 (min 1 (2 * (1 - t) - 1 / 2)) = 1 - max 0 (min 1 (2 * t - 1 / 2)) := by
    rw [show 2 * (1 - t) - 1 / 2 = 1 - (2 * t - 1 / 2) by ring]
    rcases le_total (2 * t - 1 / 2) 0 with h | h
    · rw [max_eq_left (min_le_right _ _ |>.trans h), min_eq_left (by linarith),
        max_eq_right zero_le_one]
      ring
    · rcases le_total (2 * t - 1 / 2) 1 with h' | h'
      · rw [min_eq_right h', max_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_left h', max_eq_right zero_le_one, min_eq_right (by linarith),
          max_eq_left (by linarith)]
        ring
  rw [cosCutoff, cosCutoff, ht, ht1, hclamp, mul_sub, mul_one, Real.cos_pi_div_two_sub]
  exact Real.cos_sq_add_sin_sq _

end Cutoff

/-! ### The product cutoffs on the torus -/

section Torus

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- **The cutoff of the corner `c`** on the fine torus `(ℤ/n)^ι` with cubes of side `s`:
`h_c(x) = ∏_μ h₀(|x_μ - s c_μ| / s)`, torus distances (FBM1 §3.3). -/
noncomputable def cosCubePartition (s : ℕ) {N : ℕ} (c : ι → ZMod N) (x : ι → ZMod n) : ℝ :=
  ∏ μ, cosCutoff ((circleDist (x μ - cubeCorner s n (c μ)) : ℝ) / s)

theorem cosCubePartition_nonneg (s : ℕ) {N : ℕ} (c : ι → ZMod N) (x : ι → ZMod n) :
    0 ≤ cosCubePartition s c x :=
  prod_nonneg fun _ _ ↦ cosCutoff_nonneg _

theorem cosCubePartition_le_one (s : ℕ) {N : ℕ} (c : ι → ZMod N) (x : ι → ZMod n) :
    cosCubePartition s c x ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ cosCutoff_nonneg _) fun _ _ ↦ cosCutoff_le_one _

/-- **The support of `h_c`**: it vanishes at the sites at distance at least `3 s / 4` from the
corner in some direction. -/
theorem cosCubePartition_eq_zero_of_le (s : ℕ) (hs : 0 < s) {N : ℕ} (c : ι → ZMod N)
    {x : ι → ZMod n} {μ : ι} (h : 3 * (s : ℝ) / 4 ≤ circleDist (x μ - cubeCorner s n (c μ))) :
    cosCubePartition s c x = 0 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  refine prod_eq_zero (mem_univ μ) (cosCutoff_eq_zero ?_)
  rw [abs_of_nonneg (by positivity), le_div_iff₀ hsR]
  linarith

theorem lt_of_cosCubePartition_ne_zero (s : ℕ) (hs : 0 < s) {N : ℕ} (c : ι → ZMod N)
    {x : ι → ZMod n} (h : cosCubePartition s c x ≠ 0) (μ : ι) :
    (circleDist (x μ - cubeCorner s n (c μ)) : ℝ) < 3 * s / 4 :=
  not_le.1 fun h' ↦ h (cosCubePartition_eq_zero_of_le s hs c h')

/-- **The squares of the cutoffs of the corners sum to `1` on the circle** `ℤ/n`, `n = s N`,
`N ≥ 2`. -/
theorem sum_cosCutoff_circleDist_sq_eq_one {s N : ℕ} (hn : s * N = n) (hs : 0 < s) (hN : 2 ≤ N)
    [NeZero n] [NeZero N] (x : ZMod n) :
    ∑ c : ZMod N, cosCutoff ((circleDist (x - cubeCorner s n c) : ℝ) / s) ^ 2 = 1 := by
  obtain ⟨ha, hb, hc⟩ := circleDist_sub_cubeCorner hn hs hN x
  have hab : ((x.val / s : ℕ) : ZMod N) ≠ ((x.val / s : ℕ) + 1 : ZMod N) := by
    intro h
    have h1 : (1 : ZMod N) = 0 := by
      have := congrArg (· - ((x.val / s : ℕ) : ZMod N)) h
      simpa using this.symm
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero h1
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Fintype.sum_eq_add _ _ hab fun c ⟨hca, hcb⟩ ↦ ?_, ha, hb]
  · have hρ : x.val % s < s := Nat.mod_lt _ hs
    have e : ((s - x.val % s : ℕ) : ℝ) / s = -((x.val % s : ℕ) / (s : ℝ) - 1) := by
      rw [Nat.cast_sub hρ.le]
      field_simp
      ring
    rw [e, ← cosCutoff_abs (-((x.val % s : ℕ) / (s : ℝ) - 1)), abs_neg, cosCutoff_abs]
    refine cosCutoff_sq_add_cosCutoff_sub_one_sq (by positivity) ?_
    rw [div_le_one hsR]
    exact_mod_cast hρ.le
  · rw [cosCutoff_eq_zero, zero_pow two_ne_zero]
    have h := hc c hca hcb
    rw [abs_of_nonneg (by positivity), le_div_iff₀ hsR]
    have : (s : ℝ) ≤ circleDist (x - cubeCorner s n c) := by exact_mod_cast h
    linarith

/-- **The quadratic partition of unity** (FBM1 §3.3, `∑_□ h_□² = 1`): on the fine torus
`(ℤ/n)^ι`, `n = s N`, `N ≥ 2`, the squares of the cutoffs of the corners sum to `1`. -/
theorem sum_cosCubePartition_sq_eq_one [DecidableEq ι] [NeZero n] {s N : ℕ} [NeZero N]
    (hn : s * N = n) (hs : 0 < s) (hN : 2 ≤ N) (x : ι → ZMod n) :
    ∑ c : ι → ZMod N, cosCubePartition s c x ^ 2 = 1 := by
  have h := sum_prod_piFinset (ι := ι) (univ : Finset (ZMod N))
    (fun μ c ↦ cosCutoff ((circleDist (x μ - cubeCorner s n c) : ℝ) / s) ^ 2)
  rw [Fintype.piFinset_univ] at h
  simp only [cosCubePartition, ← prod_pow]
  rw [h]
  exact prod_eq_one fun μ _ ↦ sum_cosCutoff_circleDist_sq_eq_one hn hs hN (x μ)

/-- The circle distance satisfies the triangle inequality. -/
theorem circleDist_sub_le (a b c : ZMod n) :
    circleDist (a - c) ≤ circleDist (a - b) + circleDist (b - c) := by
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- **Telescoping a product of numbers in `[0, 1]`**: `|∏ a - ∏ b| ≤ ∑ |a - b|`. -/
theorem abs_prod_sub_prod_le_sum {κ : Type*} (t : Finset κ) {a b : κ → ℝ}
    (ha0 : ∀ i ∈ t, 0 ≤ a i) (ha1 : ∀ i ∈ t, a i ≤ 1) (hb0 : ∀ i ∈ t, 0 ≤ b i)
    (hb1 : ∀ i ∈ t, b i ≤ 1) : |∏ i ∈ t, a i - ∏ i ∈ t, b i| ≤ ∑ i ∈ t, |a i - b i| := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have ih' := ih (fun i hi ↦ ha0 i (mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (mem_insert_of_mem hi)) (fun i hi ↦ hb0 i (mem_insert_of_mem hi))
      (fun i hi ↦ hb1 i (mem_insert_of_mem hi))
    have hB0 : 0 ≤ ∏ i ∈ t, b i := prod_nonneg fun i hi ↦ hb0 i (mem_insert_of_mem hi)
    have hB1 : ∏ i ∈ t, b i ≤ 1 :=
      prod_le_one₀ (fun i hi ↦ hb0 i (mem_insert_of_mem hi)) fun i hi ↦ hb1 i (mem_insert_of_mem hi)
    have haj0 := ha0 j (mem_insert_self j t)
    have haj1 := ha1 j (mem_insert_self j t)
    calc |a j * ∏ i ∈ t, a i - b j * ∏ i ∈ t, b i|
        = |a j * (∏ i ∈ t, a i - ∏ i ∈ t, b i) + (a j - b j) * ∏ i ∈ t, b i| := by ring_nf
      _ ≤ |a j| * |∏ i ∈ t, a i - ∏ i ∈ t, b i| + |a j - b j| * |∏ i ∈ t, b i| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 1 * ∑ i ∈ t, |a i - b i| + |a j - b j| * 1 := by
          gcongr
          · rwa [abs_of_nonneg haj0]
          · rwa [abs_of_nonneg hB0]
      _ = |a j - b j| + ∑ i ∈ t, |a i - b i| := by ring

/-- **The cutoffs are Lipschitz**: `|h_c(x) - h_c(y)| ≤ π ∑_μ |x_μ - y_μ| / s`. -/
theorem abs_cosCubePartition_sub_le (s : ℕ) {N : ℕ} (c : ι → ZMod N) (x y : ι → ZMod n) :
    |cosCubePartition s c x - cosCubePartition s c y| ≤
      Real.pi / s * ∑ μ, (circleDist (x μ - y μ) : ℝ) := by
  refine (abs_prod_sub_prod_le_sum _ (fun _ _ ↦ cosCutoff_nonneg _) (fun _ _ ↦ cosCutoff_le_one _)
    (fun _ _ ↦ cosCutoff_nonneg _) fun _ _ ↦ cosCutoff_le_one _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ (abs_cosCutoff_sub_le _ _).trans ?_
  rcases Nat.eq_zero_or_pos s with hs | hs
  · simp [hs]
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [← sub_div, abs_div, abs_of_pos hsR, ← mul_div_assoc, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le) hsR.le
  rw [abs_le]
  have h1 := circleDist_sub_le (x μ) (y μ) (cubeCorner s n (c μ))
  have h2 := circleDist_sub_le (y μ) (x μ) (cubeCorner s n (c μ))
  have h3 : circleDist (y μ - x μ) = circleDist (x μ - y μ) := by
    rw [← neg_sub, circleDist_neg]
  rw [h3] at h2
  constructor
  · have : (circleDist (y μ - cubeCorner s n (c μ)) : ℝ) ≤
        circleDist (x μ - y μ) + circleDist (x μ - cubeCorner s n (c μ)) := by exact_mod_cast h2
    linarith
  · have : (circleDist (x μ - cubeCorner s n (c μ)) : ℝ) ≤
        circleDist (x μ - y μ) + circleDist (y μ - cubeCorner s n (c μ)) := by exact_mod_cast h1
    linarith

/-- **Finite overlap**: for `R ≤ s/4`, at most `2^#ι` corners have a cutoff that does not vanish
at some site within `R` of `x` in every direction. -/
theorem exists_card_le_cosCubePartition_eq_zero [NeZero n] {s N : ℕ}
    [NeZero N] (hn : s * N = n) (hs : 0 < s) (hN : 2 ≤ N) (x : ι → ZMod n) {R : ℝ}
    (hR : 4 * R ≤ s) :
    ∃ S : Finset (ι → ZMod N), S.card ≤ 2 ^ Fintype.card ι ∧ ∀ c ∉ S, ∀ y : ι → ZMod n,
      (∀ μ, (circleDist (x μ - y μ) : ℝ) ≤ R) → cosCubePartition s c y = 0 := by
  classical
  refine ⟨Fintype.piFinset fun μ ↦
    {(((x μ).val / s : ℕ) : ZMod N), (((x μ).val / s : ℕ) : ZMod N) + 1}, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    calc ∏ μ, ({(((x μ).val / s : ℕ) : ZMod N), (((x μ).val / s : ℕ) : ZMod N) + 1} :
          Finset (ZMod N)).card ≤ ∏ _μ : ι, 2 :=
          prod_le_prod fun μ _ ↦ card_le_two
      _ = 2 ^ Fintype.card ι := by rw [prod_const, card_univ]
  · intro c hc y hy
    by_contra h0
    rw [Fintype.mem_piFinset, not_forall] at hc
    obtain ⟨μ, hμ⟩ := hc
    simp only [mem_insert, mem_singleton, not_or] at hμ
    have hfar := (circleDist_sub_cubeCorner hn hs hN (x μ)).2.2 (c μ) hμ.1 hμ.2
    have hnear := lt_of_cosCubePartition_ne_zero s hs c h0 μ
    have htri : (circleDist (x μ - cubeCorner s n (c μ)) : ℝ) ≤
        circleDist (x μ - y μ) + circleDist (y μ - cubeCorner s n (c μ)) := by
      exact_mod_cast circleDist_sub_le (x μ) (y μ) (cubeCorner s n (c μ))
    have hfar' : (s : ℝ) ≤ circleDist (x μ - cubeCorner s n (c μ)) := by exact_mod_cast hfar
    linarith [hy μ]

/-- **The neighbouring corners** `□^{~1}` of the corner `k`: those within one step in every
direction (FBM1 §4.1, the cubes weakened along a walk through `k`). -/
def cubeNeighbours [DecidableEq ι] {N : ℕ} (k : ι → ZMod N) : Finset (ι → ZMod N) :=
  Fintype.piFinset fun μ ↦ {k μ - 1, k μ, k μ + 1}

/-- **At most `3^d` neighbouring corners.** -/
theorem card_cubeNeighbours_le [DecidableEq ι] {N : ℕ} (k : ι → ZMod N) :
    #(cubeNeighbours k) ≤ 3 ^ Fintype.card ι := by
  rw [cubeNeighbours, Fintype.card_piFinset]
  calc ∏ μ, #({k μ - 1, k μ, k μ + 1} : Finset (ZMod N)) ≤ ∏ _μ : ι, 3 :=
        prod_le_prod fun μ _ ↦ card_le_three
    _ = 3 ^ Fintype.card ι := by rw [prod_const, card_univ]

theorem self_mem_cubeNeighbours [DecidableEq ι] {N : ℕ} (k : ι → ZMod N) :
    k ∈ cubeNeighbours k := by
  simp [cubeNeighbours, Fintype.mem_piFinset]

end Torus

end LatticeGauge
