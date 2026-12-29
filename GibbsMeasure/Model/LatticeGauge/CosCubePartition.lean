/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Block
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

On the fine torus `(ℤ/n)^ι`, `n = s N`, the cube `c ∈ (ℤ/N)^ι` is `s c + [0, s)^ι` and its
centre is `z_c = s c + ⌊s/2⌋` (FBM1's `z_□`; on `(ℤ/sN)^ι` it is `torusBlockCenter s N c`,
`cubeCorner_add_eq_torusBlockCenter`). The product cutoffs centred there,
`h_c(x) = ∏_μ h₀(|x_μ - z_{c,μ}| / s)` (`cosCubePartition`), form a **quadratic** partition of
unity, `∑_c h_c(x)² = 1` (`sum_cosCubePartition_sq_eq_one`), the hypothesis of the parametrix
identity (`Parametrix.mul_sum_eq_one_sub`). The cutoff `h_c` vanishes at distance at least
`3s/4` from the centre in some direction (`cosCubePartition_eq_zero_of_le`), changes by at most
`#ι π d / s` over distance `d` (`abs_cosCubePartition_sub_le`), and at most `2^#ι` cubes have a
cutoff not vanishing within `s/4` of a site (`exists_card_le_cosCubePartition_eq_zero`). The
neighbouring cubes `□^{~1}` of a cube number at most `3^#ι` (`card_cubeNeighbours_le`); a site
within `3s/2` of the centre of `c` lies in one of them (`val_div_mem_of_circleDist_add_lt`). Their
sites `cubeSites s N □^{~1}` (FBM1's enlarged cube `W_□`) contain the sites within `3s/2` of the
centre (`mem_cubeSites_cubeNeighbours_of_circleDist_lt`) and lie within `s + ⌊s/2⌋` of it
(`circleDist_sub_le_of_mem_cubeSites_cubeNeighbours`); they are the sites with lifts in
`[s k - s, s k + 2 s)` (`mem_cubeSites_cubeNeighbours_of_le_of_lt`).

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

/-- **The cutoff of the cube `c`** on the fine torus `(ℤ/n)^ι` with cubes of side `s`, centred
at the centre `z_c = s c + ⌊s/2⌋` of the cube (FBM1 §3.3, "the product cutoff `h_□` with center
`z_□`"): `h_c(x) = ∏_μ h₀(|x_μ - z_{c,μ}| / s)`, torus distances. -/
noncomputable def cosCubePartition (s : ℕ) {N : ℕ} (c : ι → ZMod N) (x : ι → ZMod n) : ℝ :=
  ∏ μ, cosCutoff ((circleDist (x μ - (cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n))) : ℝ) / s)

omit [Fintype ι] in
/-- **The centre of the cutoff is the block centre**: on `ℤ/sN` the centre `s c + ⌊s/2⌋` of the
cutoff of the cube `c` is `torusBlockCenter s N c`. -/
theorem cubeCorner_add_eq_torusBlockCenter (s : ℕ) {N : ℕ} (c : ι → ZMod N) (μ : ι) :
    cubeCorner s (s * N) (c μ) + ((s / 2 : ℕ) : ZMod (s * N)) = torusBlockCenter s N c μ := by
  simp only [cubeCorner, torusBlockCenter]
  push_cast
  rfl

theorem cosCubePartition_nonneg (s : ℕ) {N : ℕ} (c : ι → ZMod N) (x : ι → ZMod n) :
    0 ≤ cosCubePartition s c x :=
  prod_nonneg fun _ _ ↦ cosCutoff_nonneg _

theorem cosCubePartition_le_one (s : ℕ) {N : ℕ} (c : ι → ZMod N) (x : ι → ZMod n) :
    cosCubePartition s c x ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ cosCutoff_nonneg _) fun _ _ ↦ cosCutoff_le_one _

/-- **The support of `h_c`**: it vanishes at the sites at distance at least `3 s / 4` from the
centre in some direction. -/
theorem cosCubePartition_eq_zero_of_le (s : ℕ) (hs : 0 < s) {N : ℕ} (c : ι → ZMod N)
    {x : ι → ZMod n} {μ : ι}
    (h : 3 * (s : ℝ) / 4 ≤ circleDist (x μ - (cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n)))) :
    cosCubePartition s c x = 0 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  refine prod_eq_zero (mem_univ μ) (cosCutoff_eq_zero ?_)
  rw [abs_of_nonneg (by positivity), le_div_iff₀ hsR]
  linarith

theorem lt_of_cosCubePartition_ne_zero (s : ℕ) (hs : 0 < s) {N : ℕ} (c : ι → ZMod N)
    {x : ι → ZMod n} (h : cosCubePartition s c x ≠ 0) (μ : ι) :
    (circleDist (x μ - (cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n))) : ℝ) < 3 * s / 4 :=
  not_le.1 fun h' ↦ h (cosCubePartition_eq_zero_of_le s hs c h')

/-- **The squares of the translated cutoffs of the cubes sum to `1` on the circle** `ℤ/n`,
`n = s N`, `N ≥ 2`: for every translation `t` of the corners `s c` (the cutoffs of
`cosCubePartition` have `t = ⌊s/2⌋`). -/
theorem sum_cosCutoff_circleDist_sq_eq_one {s N : ℕ} (hn : s * N = n) (hs : 0 < s) (hN : 2 ≤ N)
    [NeZero n] [NeZero N] (x t : ZMod n) :
    ∑ c : ZMod N, cosCutoff ((circleDist (x - (cubeCorner s n c + t)) : ℝ) / s) ^ 2 = 1 := by
  simp only [sub_add_eq_sub_sub_swap x]
  generalize x - t = x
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
`(ℤ/n)^ι`, `n = s N`, `N ≥ 2`, the squares of the cutoffs of the cubes sum to `1`. -/
theorem sum_cosCubePartition_sq_eq_one [DecidableEq ι] [NeZero n] {s N : ℕ} [NeZero N]
    (hn : s * N = n) (hs : 0 < s) (hN : 2 ≤ N) (x : ι → ZMod n) :
    ∑ c : ι → ZMod N, cosCubePartition s c x ^ 2 = 1 := by
  have h := sum_prod_piFinset (ι := ι) (univ : Finset (ZMod N))
    (fun μ c ↦ cosCutoff ((circleDist (x μ - (cubeCorner s n c + ((s / 2 : ℕ) : ZMod n))) : ℝ) /
      s) ^ 2)
  rw [Fintype.piFinset_univ] at h
  simp only [cosCubePartition, ← prod_pow]
  rw [h]
  exact prod_eq_one fun μ _ ↦ sum_cosCutoff_circleDist_sq_eq_one hn hs hN (x μ) _

/-- The circle distance satisfies the triangle inequality. -/
theorem circleDist_sub_le (a b c : ZMod n) :
    circleDist (a - c) ≤ circleDist (a - b) + circleDist (b - c) := by
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- **The centre of the cube of a site is within half a side of it**: on `ℤ/n`, `n = s N`,
`|x - (s q + ⌊s/2⌋)| ≤ ⌊s/2⌋` for the cube `q = ⌊x / s⌋` of `x`. -/
theorem circleDist_sub_cubeCorner_add_le {s N : ℕ} [NeZero n] (hn : s * N = n) (hs : 0 < s)
    (x : ZMod n) :
    circleDist (x - (cubeCorner s n ((x.val / s : ℕ) : ZMod N) + ((s / 2 : ℕ) : ZMod n))) ≤
      s / 2 := by
  have hxn : x.val < n := ZMod.val_lt x
  have hq : x.val / s < N := by
    rw [Nat.div_lt_iff_lt_mul hs, mul_comm, hn]
    exact hxn
  have hρ : x.val % s < s := Nat.mod_lt _ hs
  have h2 : 2 * (s / 2) ≤ n := by
    rw [← hn]
    have : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hq
    calc 2 * (s / 2) ≤ s := Nat.mul_div_le s 2
      _ ≤ s * N := Nat.le_mul_of_pos_right s this
  have e : x - (cubeCorner s n ((x.val / s : ℕ) : ZMod N) + ((s / 2 : ℕ) : ZMod n)) =
      ((((x.val % s : ℕ) : ℤ) - ((s / 2 : ℕ) : ℤ) : ℤ) : ZMod n) := by
    rw [cubeCorner, ZMod.val_natCast, Nat.mod_eq_of_lt hq, sub_eq_iff_eq_add]
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.div_add_mod x.val s]
    simp only [Int.cast_sub, Int.cast_natCast, Nat.cast_add]
    ring
  rw [e]
  rcases le_total (s / 2) (x.val % s) with h | h
  · rw [circleDist_intCast_of_le (by omega) (by omega)]
    omega
  · rw [← circleDist_neg, ← Int.cast_neg, circleDist_intCast_of_le (by omega) (by omega)]
    omega

/-- **Corners closer than two sides are neighbours**: on `ℤ/n`, `n = s N`, if the corners `s a`
and `s b` are at circle distance less than `2 s`, then `b ∈ {a - 1, a, a + 1}`. -/
theorem mem_triple_of_circleDist_cubeCorner_sub_lt {s N : ℕ} [NeZero N] (hn : s * N = n)
    (hs : 0 < s) {a b : ZMod N} (h : circleDist (cubeCorner s n a - cubeCorner s n b) < 2 * s) :
    b ∈ ({a - 1, a, a + 1} : Finset (ZMod N)) := by
  have : NeZero n := ⟨by rw [← hn]; exact mul_ne_zero hs.ne' (NeZero.ne N)⟩
  by_contra hb
  refine absurd h (not_lt.2 ?_)
  have hcast : cubeCorner s n a - cubeCorner s n b =
      ((((s : ℤ) * ((a.val : ℤ) - b.val)) : ℤ) : ZMod n) := by
    simp only [cubeCorner]
    push_cast
    ring
  rw [hcast]
  refine le_circleDist_intCast fun k ↦ ?_
  have hnk : (s : ℤ) * ((a.val : ℤ) - b.val) + n * k = s * ((a.val : ℤ) - b.val + N * k) := by
    rw [← hn]
    push_cast
    ring
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  rw [hnk, abs_mul, abs_of_pos hs']
  have hd : 2 ≤ |(a.val : ℤ) - b.val + N * k| := by
    by_contra hlt
    rw [not_le] at hlt
    have hZ : ((((a.val : ℤ) - b.val + N * k) : ℤ) : ZMod N) = a - b := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]
      ring
    have hcases : (a.val : ℤ) - b.val + N * k = -1 ∨ (a.val : ℤ) - b.val + N * k = 0 ∨
        (a.val : ℤ) - b.val + N * k = 1 := by
      rcases abs_lt.1 hlt with ⟨h1, h2⟩
      omega
    apply hb
    simp only [mem_insert, mem_singleton]
    rcases hcases with h | h | h <;> rw [h] at hZ <;> push_cast at hZ
    · exact Or.inr (Or.inr (by linear_combination hZ))
    · exact Or.inr (Or.inl (by linear_combination hZ))
    · exact Or.inl (by linear_combination hZ)
  push_cast
  nlinarith

/-- **A site within `3s/2` of the centre of the cube `k` lies in a neighbouring cube**: on `ℤ/n`,
`n = s N`, if `|x - (s k + ⌊s/2⌋)| + ⌊s/2⌋ < 2 s`, the cube `⌊x / s⌋` of `x` is one of
`k - 1, k, k + 1`. -/
theorem val_div_mem_of_circleDist_add_lt {s N : ℕ} [NeZero n] [NeZero N] (hn : s * N = n)
    (hs : 0 < s) {x : ZMod n} {k : ZMod N}
    (h : circleDist (x - (cubeCorner s n k + ((s / 2 : ℕ) : ZMod n))) + s / 2 < 2 * s) :
    ((x.val / s : ℕ) : ZMod N) ∈ ({k - 1, k, k + 1} : Finset (ZMod N)) := by
  refine mem_triple_of_circleDist_cubeCorner_sub_lt hn hs ?_
  have h1 := circleDist_sub_cubeCorner_add_le (N := N) hn hs x
  have h2 := circleDist_sub_le (cubeCorner s n k + ((s / 2 : ℕ) : ZMod n)) x
    (cubeCorner s n ((x.val / s : ℕ) : ZMod N) + ((s / 2 : ℕ) : ZMod n))
  rw [add_sub_add_right_eq_sub] at h2
  have h3 : circleDist ((cubeCorner s n k + ((s / 2 : ℕ) : ZMod n)) - x) =
      circleDist (x - (cubeCorner s n k + ((s / 2 : ℕ) : ZMod n))) := by
    rw [← circleDist_neg, neg_sub]
  omega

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
  set z := cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n)
  have h1 := circleDist_sub_le (x μ) (y μ) z
  have h2 := circleDist_sub_le (y μ) (x μ) z
  have h3 : circleDist (y μ - x μ) = circleDist (x μ - y μ) := by
    rw [← neg_sub, circleDist_neg]
  rw [h3] at h2
  constructor
  · have : (circleDist (y μ - z) : ℝ) ≤
        circleDist (x μ - y μ) + circleDist (x μ - z) := by exact_mod_cast h2
    linarith
  · have : (circleDist (x μ - z) : ℝ) ≤
        circleDist (x μ - y μ) + circleDist (y μ - z) := by exact_mod_cast h1
    linarith

/-- **Finite overlap**: for `R ≤ s/4`, at most `2^#ι` cubes have a cutoff that does not vanish
at some site within `R` of `x` in every direction. -/
theorem exists_card_le_cosCubePartition_eq_zero [NeZero n] {s N : ℕ}
    [NeZero N] (hn : s * N = n) (hs : 0 < s) (hN : 2 ≤ N) (x : ι → ZMod n) {R : ℝ}
    (hR : 4 * R ≤ s) :
    ∃ S : Finset (ι → ZMod N), S.card ≤ 2 ^ Fintype.card ι ∧ ∀ c ∉ S, ∀ y : ι → ZMod n,
      (∀ μ, (circleDist (x μ - y μ) : ℝ) ≤ R) → cosCubePartition s c y = 0 := by
  classical
  let q : ι → ZMod N := fun μ ↦ (((x μ - ((s / 2 : ℕ) : ZMod n)).val / s : ℕ) : ZMod N)
  refine ⟨Fintype.piFinset fun μ ↦ {q μ, q μ + 1}, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    calc ∏ μ, ({q μ, q μ + 1} : Finset (ZMod N)).card ≤ ∏ _μ : ι, 2 :=
          prod_le_prod fun μ _ ↦ card_le_two
      _ = 2 ^ Fintype.card ι := by rw [prod_const, card_univ]
  · intro c hc y hy
    by_contra h0
    rw [Fintype.mem_piFinset, not_forall] at hc
    obtain ⟨μ, hμ⟩ := hc
    simp only [mem_insert, mem_singleton, not_or] at hμ
    have hfar := (circleDist_sub_cubeCorner hn hs hN (x μ - ((s / 2 : ℕ) : ZMod n))).2.2 (c μ)
      hμ.1 hμ.2
    rw [← sub_add_eq_sub_sub_swap] at hfar
    set z := cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n)
    have hnear := lt_of_cosCubePartition_ne_zero s hs c h0 μ
    have htri : (circleDist (x μ - z) : ℝ) ≤ circleDist (x μ - y μ) + circleDist (y μ - z) := by
      exact_mod_cast circleDist_sub_le (x μ) (y μ) z
    have hfar' : (s : ℝ) ≤ circleDist (x μ - z) := by exact_mod_cast hfar
    linarith [hy μ]

/-- **The neighbouring cubes** `□^{~1}` of the cube `k`: those within one step in every
direction (FBM1 §4.1, the cubes weakened along a walk through `k`). -/
def cubeNeighbours [DecidableEq ι] {N : ℕ} (k : ι → ZMod N) : Finset (ι → ZMod N) :=
  Fintype.piFinset fun μ ↦ {k μ - 1, k μ, k μ + 1}

/-- **At most `3^d` neighbouring cubes.** -/
theorem card_cubeNeighbours_le [DecidableEq ι] {N : ℕ} (k : ι → ZMod N) :
    #(cubeNeighbours k) ≤ 3 ^ Fintype.card ι := by
  rw [cubeNeighbours, Fintype.card_piFinset]
  calc ∏ μ, #({k μ - 1, k μ, k μ + 1} : Finset (ZMod N)) ≤ ∏ _μ : ι, 3 :=
        prod_le_prod fun μ _ ↦ card_le_three
    _ = 3 ^ Fintype.card ι := by rw [prod_const, card_univ]

theorem self_mem_cubeNeighbours [DecidableEq ι] {N : ℕ} (k : ι → ZMod N) :
    k ∈ cubeNeighbours k := by
  simp [cubeNeighbours, Fintype.mem_piFinset]

/-- **The sites of the neighbouring cubes** `□^{~1}` of `k`: `x` lies in `cubeSites s N □^{~1}`
iff in every direction its cube `⌊x_μ / s⌋` is one of `k_μ - 1, k_μ, k_μ + 1`. -/
theorem mem_cubeSites_cubeNeighbours_iff [DecidableEq ι] {s N : ℕ} {k : ι → ZMod N}
    {x : ι → ZMod n} :
    x ∈ cubeSites s N (cubeNeighbours k) ↔
      ∀ μ, (((x μ).val / s : ℕ) : ZMod N) ∈ ({k μ - 1, k μ, k μ + 1} : Finset (ZMod N)) := by
  simp only [cubeSites, Set.mem_preimage, mem_coe, cubeNeighbours, Fintype.mem_piFinset,
    cubeIndex]

/-- **A site of a neighbouring cube is within `3s/2` of the centre**: on `ℤ/n`, `n = s N`, if the
cube `⌊x / s⌋` of `x` is one of `k - 1, k, k + 1`, then `|x - (s k + ⌊s/2⌋)| ≤ s + ⌊s/2⌋`. -/
theorem circleDist_sub_le_of_val_div_mem {s N : ℕ} [NeZero n] (hn : s * N = n) {x : ZMod n}
    {k : ZMod N} (h : ((x.val / s : ℕ) : ZMod N) ∈ ({k - 1, k, k + 1} : Finset (ZMod N))) :
    circleDist (x - (cubeCorner s n k + ((s / 2 : ℕ) : ZMod n))) ≤ s + s / 2 := by
  have : NeZero N := ⟨by rintro rfl; rw [mul_zero] at hn; exact NeZero.ne n hn.symm⟩
  have hs : 0 < s :=
    Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hn; exact NeZero.ne n hn.symm)
  obtain ⟨e, he, hq⟩ : ∃ e : ℤ, (-1 ≤ e ∧ e ≤ 1) ∧
      ((((x.val / s : ℕ) : ℤ) : ZMod N) = (((k.val : ℤ) + e : ℤ) : ZMod N)) := by
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h
    · exact ⟨-1, by norm_num, by
        rw [Int.cast_natCast, h]; push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
    · exact ⟨0, by norm_num, by
        rw [Int.cast_natCast, h]; push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
    · exact ⟨1, by norm_num, by
        rw [Int.cast_natCast, h]; push_cast; rw [ZMod.natCast_zmod_val]⟩
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hq
  have hx : x - (cubeCorner s n k + ((s / 2 : ℕ) : ZMod n)) =
      (((s : ℤ) * e + ((x.val % s : ℕ) : ℤ) - ((s / 2 : ℕ) : ℤ) : ℤ) : ZMod n) := by
    have e1 : x = (((x.val : ℕ) : ℤ) : ZMod n) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have e2 : cubeCorner s n k = (((s * k.val : ℕ) : ℤ) : ZMod n) := by
      rw [cubeCorner, Int.cast_natCast]
    conv_lhs => rw [e1, e2]
    rw [← Int.cast_natCast (R := ZMod n) (s / 2), ← Int.cast_add, ← Int.cast_sub,
      ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨m, ?_⟩
    have hd : ((x.val : ℕ) : ℤ) = s * ((x.val / s : ℕ) : ℤ) + ((x.val % s : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod x.val s).symm
    have hn' : (n : ℤ) = s * N := by rw [← hn]; push_cast; ring
    rw [hd, hn', Nat.cast_mul]
    generalize x.val / s = q at hm ⊢
    linear_combination (s : ℤ) * hm
  rw [hx, circleDist]
  refine (ZMod.natAbs_min_of_le_div_two n _ _ (ZMod.coe_valMinAbs _)
    (ZMod.natAbs_valMinAbs_le _)).trans ?_
  have hρ : x.val % s < s := Nat.mod_lt _ hs
  obtain rfl | rfl | rfl : e = -1 ∨ e = 0 ∨ e = 1 := by omega
  all_goals omega

/-- **A site within `3s/2` of the centre lies over the neighbouring cubes** (FBM1's enlarged cube
`W_□ = {|c - z_□|_∞ < 3M/2}`): on `(ℤ/n)^ι`, `n = s N`, `2 |x_μ - (s k_μ + ⌊s/2⌋)| < 3 s` in every
direction gives `x ∈ cubeSites s N □^{~1}`. -/
theorem mem_cubeSites_cubeNeighbours_of_circleDist_lt [DecidableEq ι] [NeZero n] {s N : ℕ}
    (hn : s * N = n) {k : ι → ZMod N} {x : ι → ZMod n}
    (h : ∀ μ, 2 * circleDist (x μ - (cubeCorner s n (k μ) + ((s / 2 : ℕ) : ZMod n))) < 3 * s) :
    x ∈ cubeSites s N (cubeNeighbours k) := by
  have : NeZero N := ⟨by rintro rfl; rw [mul_zero] at hn; exact NeZero.ne n hn.symm⟩
  have hs : 0 < s :=
    Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hn; exact NeZero.ne n hn.symm)
  exact mem_cubeSites_cubeNeighbours_iff.2 fun μ ↦
    val_div_mem_of_circleDist_add_lt hn hs (by have := h μ; omega)

/-- **The sites of the neighbouring cubes are within `3s/2` of the centre**: on `(ℤ/n)^ι`,
`n = s N`, `x ∈ cubeSites s N □^{~1}` gives `|x_μ - (s k_μ + ⌊s/2⌋)| ≤ s + ⌊s/2⌋`. -/
theorem circleDist_sub_le_of_mem_cubeSites_cubeNeighbours [DecidableEq ι] [NeZero n] {s N : ℕ}
    (hn : s * N = n) {k : ι → ZMod N} {x : ι → ZMod n}
    (hx : x ∈ cubeSites s N (cubeNeighbours k)) (μ : ι) :
    circleDist (x μ - (cubeCorner s n (k μ) + ((s / 2 : ℕ) : ZMod n))) ≤ s + s / 2 :=
  circleDist_sub_le_of_val_div_mem hn (mem_cubeSites_cubeNeighbours_iff.1 hx μ)

/-- **A site with a lift in the three cubes around `k` lies in a neighbouring cube**: on `ℤ/n`,
`n = s N`, an integer `t` with `s k - s ≤ t < s k + 2 s` (`k` lifted to `[0, N)`) lies in one of
the cubes `k - 1, k, k + 1`. -/
theorem val_intCast_div_mem_of_le_of_lt {s N : ℕ} [NeZero n] (hn : s * N = n) {k : ZMod N} {t : ℤ}
    (h1 : (s : ℤ) * k.val - s ≤ t) (h2 : t < (s : ℤ) * k.val + 2 * s) :
    ((((t : ZMod n)).val / s : ℕ) : ZMod N) ∈ ({k - 1, k, k + 1} : Finset (ZMod N)) := by
  have : NeZero N := ⟨by rintro rfl; rw [mul_zero] at hn; exact NeZero.ne n hn.symm⟩
  have hs : 0 < s :=
    Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hn; exact NeZero.ne n hn.symm)
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hn' : (n : ℤ) = s * N := by rw [← hn]; push_cast; ring
  have hq : ((((t : ZMod n)).val / s : ℕ) : ℤ) = t / s + N * (-(t / n)) := by
    rw [Int.natCast_div, ZMod.val_intCast, Int.emod_def, hn',
      show t - s * N * (t / (s * N)) = t + s * (N * (-(t / (s * N)))) by ring,
      Int.add_mul_ediv_left _ _ hs'.ne']
  have hc : ((((t : ZMod n)).val / s : ℕ) : ZMod N) = ((t / s : ℤ) : ZMod N) := by
    rw [← Int.cast_natCast, hq, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero]
  have hlo : (k.val : ℤ) - 1 ≤ t / s := Int.le_ediv_of_mul_le hs' (by linarith)
  have hhi : t / s < (k.val : ℤ) + 2 := Int.ediv_lt_of_lt_mul hs' (by linarith)
  rw [hc]
  simp only [mem_insert, mem_singleton]
  rcases (show t / s = k.val - 1 ∨ t / s = k.val ∨ t / s = k.val + 1 by omega) with h | h | h <;>
    rw [h] <;> push_cast <;> rw [ZMod.natCast_zmod_val] <;> simp

/-- **Sites with lifts in the three cubes around `k`** lie over the neighbouring cubes: on
`(ℤ/n)^ι`, `n = s N`, if `x_μ = t_μ` with `s k_μ - s ≤ t_μ < s k_μ + 2 s`, then
`x ∈ cubeSites s N □^{~1}`. -/
theorem mem_cubeSites_cubeNeighbours_of_le_of_lt [DecidableEq ι] [NeZero n] {s N : ℕ}
    (hn : s * N = n) {k : ι → ZMod N} {x : ι → ZMod n} {t : ι → ℤ}
    (hx : ∀ μ, x μ = (t μ : ZMod n)) (h1 : ∀ μ, (s : ℤ) * (k μ).val - s ≤ t μ)
    (h2 : ∀ μ, t μ < (s : ℤ) * (k μ).val + 2 * s) :
    x ∈ cubeSites s N (cubeNeighbours k) :=
  mem_cubeSites_cubeNeighbours_iff.2 fun μ ↦ by
    rw [hx]; exact val_intCast_div_mem_of_le_of_lt hn (h1 μ) (h2 μ)

end Torus

end LatticeGauge
