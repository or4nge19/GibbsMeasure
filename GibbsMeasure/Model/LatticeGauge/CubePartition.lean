/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.BigOperators.Pi

/-!
# The partition of unity of the cubes

The partition of unity of T. Bałaban, *Renormalization group approach to lattice gauge field
theories I*, CMP 109 (1987), (3.3), on the fine torus `(ℤ/n)^ι` with cubes of side `s`
(`n = s N`).

**The cutoff** (`cubeCutoff`): `ζ(t) = θ(2 - 3 |t|)`, where `θ` is the smooth transition
`Real.smoothTransition`. It is smooth (`contDiff_cubeCutoff`), takes values in `[0, 1]`, equals `1`
for `|t| ≤ 1/3` and `0` for `|t| ≥ 2/3`, and satisfies `ζ(t) + ζ(t - 1) = 1` on `[0, 1]`
(`cubeCutoff_add_cubeCutoff_sub_one`). These are the properties CMP 109 asks of `ζ`, except the
bound `5` on its first two derivatives, which is not proved here.

**The partition.** For a corner `c` of the cube lattice (`cubeCorner`, the site `s c`), the
function `ζ_c(x) = ∏_μ ζ(|x_μ - s c_μ| / s)` (`cubePartition`) has the torus distance in each
direction. It is supported in the cube of side `4 s / 3` about the corner
(`cubePartition_eq_zero_of_le`), so in the union of the `2^d` cubes meeting at the corner (the
`□` of CMP 109 §3). It equals `1` on the cube of side `2 s / 3` about the corner
(`cubePartition_eq_one`), and for `N ≥ 2` the functions sum to `1`
(`sum_cubePartition_eq_one`). The proof works one direction at a time: only the corners `q` and
`q + 1` of the cube of `x` contribute, with values `ζ(ρ / s)` and `ζ(1 - ρ / s)`, where
`x = s q + ρ` (`circleDist_sub_cubeCorner`, `sum_cubeCutoff_circleDist_eq_one`).

**The distance after (3.5).** CMP 109 states that a domain `X` disjoint from `□` is at distance at
least `M` from `□` in the η-scale; this is false as stated (a domain of level `j < k` can be one
cube of level `j` away). What the bound (3.9) needs is the distance to the support of `ζ_□`: a
site at least `s` from the corner in some direction is more than `s / 3` from the support
(`lt_circleDist_of_cubePartition_ne_zero`), so (3.9) holds with `δ₀ M / 6` in place of
`δ₀ M / 2`.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

/-! ### The cutoff -/

section Cutoff

theorem smoothTransition_add_smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  have h := Real.smoothTransition.pos_denom x
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, div_self h.ne']

/-- **The cutoff of CMP 109 (3.3)**: `ζ(t) = θ(2 - 3 |t|)`, `θ` the smooth transition. -/
noncomputable def cubeCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 3 * |t|)

theorem cubeCutoff_nonneg (t : ℝ) : 0 ≤ cubeCutoff t :=
  Real.smoothTransition.nonneg _

theorem cubeCutoff_le_one (t : ℝ) : cubeCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem cubeCutoff_eq_one {t : ℝ} (h : |t| ≤ 1 / 3) : cubeCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cubeCutoff_eq_zero {t : ℝ} (h : 2 / 3 ≤ |t|) : cubeCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

@[simp]
theorem cubeCutoff_neg (t : ℝ) : cubeCutoff (-t) = cubeCutoff t := by
  simp [cubeCutoff, abs_neg]

theorem cubeCutoff_abs (t : ℝ) : cubeCutoff |t| = cubeCutoff t := by
  simp [cubeCutoff, abs_abs]

/-- **The cutoff is smooth**: it is constant near `0` and a composition of smooth maps away from
`0`. -/
theorem contDiff_cubeCutoff {n : ℕ∞} : ContDiff ℝ n cubeCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · have h : cubeCutoff =ᶠ[𝓝 0] fun _ ↦ 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 3)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      exact cubeCutoff_eq_one hs.le
    exact contDiffAt_const.congr_of_eventuallyEq h
  · exact Real.smoothTransition.contDiffAt.comp t
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_abs ht)))

/-- **The translates of the cutoff by `1` sum to `1` on `[0, 1]`.** -/
theorem cubeCutoff_add_cubeCutoff_sub_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    cubeCutoff t + cubeCutoff (t - 1) = 1 := by
  rw [cubeCutoff, cubeCutoff, abs_of_nonneg h0, abs_of_nonpos (by linarith), neg_sub]
  have e : 2 - 3 * (1 - t) = 1 - (2 - 3 * t) := by ring
  rw [e]
  exact smoothTransition_add_smoothTransition_one_sub _

end Cutoff

/-! ### One direction of the torus -/

section Circle

variable {n s N : ℕ}

/-- The corner `s c` of the cube `c` of side `s` on the circle `ℤ/n`. -/
def cubeCorner (s : ℕ) (n : ℕ) {N : ℕ} (c : ZMod N) : ZMod n :=
  ((s * c.val : ℕ) : ZMod n)

/-- The distance on the circle `ℤ/n`. -/
def circleDist {n : ℕ} (v : ZMod n) : ℕ :=
  v.valMinAbs.natAbs

theorem circleDist_neg {n : ℕ} (v : ZMod n) : circleDist (-v) = circleDist v :=
  ZMod.natAbs_valMinAbs_neg v

/-- The distance of an integer at most `n / 2` in absolute value is its absolute value. -/
theorem circleDist_intCast_of_le [NeZero n] {z : ℤ} (hz : 0 ≤ z) (h : z * 2 ≤ n) :
    circleDist (z : ZMod n) = z.natAbs := by
  have hn : 0 < n := NeZero.pos n
  have hspec : (z : ZMod n).valMinAbs = z := by
    rw [ZMod.valMinAbs_spec]
    exact ⟨rfl, by constructor <;> omega⟩
  rw [circleDist, hspec]

/-- The distance of `z (mod n)` is at least `s` if every representative is at least `s` away
from `0`. -/
theorem le_circleDist_intCast [NeZero n] {z : ℤ} (h : ∀ k : ℤ, (s : ℤ) ≤ |z + n * k|) :
    s ≤ circleDist (z : ZMod n) := by
  set y := (z : ZMod n).valMinAbs
  have hy : ((y : ℤ) : ZMod n) = (z : ZMod n) := ZMod.coe_valMinAbs _
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z y n).1 hy.symm
  have := h k
  rw [circleDist]
  have e : z + n * k = y := by linarith
  rw [e] at this
  have habs : ((y.natAbs : ℕ) : ℤ) = |y| := Int.natCast_natAbs y
  omega

variable (hn : s * N = n) (hs : 0 < s) (hN : 2 ≤ N)
include hn hs hN

/-- **Only the two corners of the cube of `x` contribute**: for `x = s q + ρ`, `0 ≤ ρ < s`, the
corners `q` and `q + 1` are at distances `ρ` and `s - ρ`, and every other corner is at least `s`
away. -/
theorem circleDist_sub_cubeCorner [NeZero n] [NeZero N] (x : ZMod n) :
    circleDist (x - cubeCorner s n ((x.val / s : ℕ) : ZMod N)) = x.val % s ∧
    circleDist (x - cubeCorner s n ((x.val / s : ℕ) + 1 : ZMod N)) = s - x.val % s ∧
    ∀ c : ZMod N, c ≠ ((x.val / s : ℕ) : ZMod N) → c ≠ ((x.val / s : ℕ) + 1 : ZMod N) →
      s ≤ circleDist (x - cubeCorner s n c) := by
  have h2s : s * 2 ≤ n := hn ▸ Nat.mul_le_mul_left s hN
  set q := x.val / s
  set ρ := x.val % s
  have hx : x.val = s * q + ρ := (Nat.div_add_mod _ _).symm
  have hxn : x.val < n := ZMod.val_lt x
  have hq : q < N := by
    by_contra h
    have : s * N ≤ s * q := Nat.mul_le_mul_left _ (not_lt.1 h)
    omega
  have hρ : ρ < s := Nat.mod_lt _ hs
  have hnZ : (n : ℤ) = s * N := by rw [← hn]; push_cast; ring
  have hdiff : ∀ c : ZMod N, x - cubeCorner s n c =
      (((ρ : ℤ) + s * ((q : ℤ) - (c.val : ℤ)) : ℤ) : ZMod n) := fun c ↦ by
    have hxc : x = ((x.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val x).symm
    rw [cubeCorner]
    conv_lhs => rw [hxc, hx]
    push_cast
    ring
  have hsucc : ((q : ZMod N) + 1) = ((q + 1 : ℕ) : ZMod N) := by push_cast; ring
  refine ⟨?_, ?_, fun c hca hcb ↦ ?_⟩
  · rw [hdiff, ZMod.val_natCast, Nat.mod_eq_of_lt hq, sub_self, mul_zero, add_zero,
      circleDist_intCast_of_le (by positivity) (by omega)]
    simp
  · rcases Nat.lt_or_ge (q + 1) N with hq1 | hq1
    · rw [hdiff, hsucc, ZMod.val_natCast, Nat.mod_eq_of_lt hq1]
      have e : ((ρ : ℤ) + s * ((q : ℤ) - ((q + 1 : ℕ) : ℤ))) = -((s : ℤ) - ρ) := by
        push_cast; ring
      rw [e, Int.cast_neg, circleDist_neg,
        circleDist_intCast_of_le (by omega) (by omega)]
      omega
    · have hqN : q + 1 = N := by omega
      rw [hdiff, hsucc, hqN, ZMod.natCast_self, ZMod.val_zero]
      have e : ((((ρ : ℤ) + s * ((q : ℤ) - ((0 : ℕ) : ℤ)) : ℤ)) : ZMod n) =
          ((-((s : ℤ) - ρ) : ℤ) : ZMod n) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        refine ⟨-1, ?_⟩
        have : (n : ℤ) = s * ((q : ℤ) + 1) := by rw [hnZ, ← hqN]; push_cast; ring
        rw [this]
        push_cast
        ring
      rw [e, Int.cast_neg, circleDist_neg,
        circleDist_intCast_of_le (by omega) (by omega)]
      omega
  · rw [hdiff]
    refine le_circleDist_intCast fun k ↦ ?_
    set m : ℤ := (q : ℤ) - c.val + N * k with hm
    have hm0 : m ≠ 0 := by
      intro h0
      apply hca
      have : ((c.val : ℤ) : ZMod N) = ((q : ℤ) : ZMod N) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨-k, by linarith⟩
      simpa using this
    have hm1 : m ≠ -1 := by
      intro h1
      apply hcb
      have : ((c.val : ℤ) : ZMod N) = (((q : ℤ) + 1 : ℤ) : ZMod N) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨-k, by linarith⟩
      simpa using this
    have e : (ρ : ℤ) + s * ((q : ℤ) - c.val) + n * k = ρ + s * m := by
      rw [hnZ]
      ring
    rw [e]
    rcases lt_trichotomy m 0 with hlt | heq | hgt
    · have hm2 : m ≤ -2 := by omega
      have : (ρ : ℤ) + s * m ≤ ρ - 2 * s := by nlinarith
      rw [abs_of_neg (by omega)]
      omega
    · exact absurd heq hm0
    · have : (s : ℤ) ≤ s * m := by nlinarith
      rw [abs_of_nonneg (by positivity)]
      omega

/-- **The cutoffs of the corners sum to `1` on the circle** `ℤ/n`, `n = s N`, `N ≥ 2`. -/
theorem sum_cubeCutoff_circleDist_eq_one [NeZero n] [NeZero N] (x : ZMod n) :
    ∑ c : ZMod N, cubeCutoff ((circleDist (x - cubeCorner s n c) : ℝ) / s) = 1 := by
  obtain ⟨ha, hb, hc⟩ := circleDist_sub_cubeCorner hn hs hN x
  have hab : ((x.val / s : ℕ) : ZMod N) ≠ ((x.val / s : ℕ) + 1 : ZMod N) := by
    intro h
    have h1 : (1 : ZMod N) = 0 := by
      have := congrArg (· - ((x.val / s : ℕ) : ZMod N)) h
      simpa using this.symm
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero h1
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Fintype.sum_eq_add _ _ hab fun c ⟨hca, hcb⟩ ↦ cubeCutoff_eq_zero ?_, ha, hb]
  · have hρ : x.val % s < s := Nat.mod_lt _ hs
    have e : ((s - x.val % s : ℕ) : ℝ) / s = -((x.val % s : ℕ) / (s : ℝ) - 1) := by
      rw [Nat.cast_sub hρ.le]
      field_simp
      ring
    rw [e, cubeCutoff_neg]
    refine cubeCutoff_add_cubeCutoff_sub_one (by positivity) ?_
    rw [div_le_one hsR]
    exact_mod_cast hρ.le
  · have h := hc c hca hcb
    rw [abs_of_nonneg (by positivity), le_div_iff₀ hsR]
    have : (s : ℝ) ≤ circleDist (x - cubeCorner s n c) := by exact_mod_cast h
    linarith

end Circle

/-! ### The partition of unity of the torus -/

section Torus

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- **The partition function of the corner `c`** (CMP 109 (3.3)) on the fine torus `(ℤ/n)^ι` with
cubes of side `s`: `ζ_c(x) = ∏_μ ζ(|x_μ - s c_μ| / s)`, torus distances. -/
noncomputable def cubePartition (s : ℕ) {N : ℕ} (c : ι → ZMod N) (x : ι → ZMod n) : ℝ :=
  ∏ μ, cubeCutoff ((circleDist (x μ - cubeCorner s n (c μ)) : ℝ) / s)

theorem cubePartition_nonneg (s : ℕ) {N : ℕ} (c : ι → ZMod N) (x : ι → ZMod n) :
    0 ≤ cubePartition s c x :=
  Finset.prod_nonneg fun _ _ ↦ cubeCutoff_nonneg _

theorem cubePartition_le_one (s : ℕ) {N : ℕ} (c : ι → ZMod N) (x : ι → ZMod n) :
    cubePartition s c x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ cubeCutoff_nonneg _) fun _ _ ↦ cubeCutoff_le_one _

/-- **The support of `ζ_c`**: it vanishes at the sites at distance at least `2 s / 3` from the
corner in some direction. -/
theorem cubePartition_eq_zero_of_le (s : ℕ) (hs : 0 < s) {N : ℕ} (c : ι → ZMod N)
    {x : ι → ZMod n} {μ : ι} (h : 2 * (s : ℝ) / 3 ≤ circleDist (x μ - cubeCorner s n (c μ))) :
    cubePartition s c x = 0 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  refine Finset.prod_eq_zero (Finset.mem_univ μ) (cubeCutoff_eq_zero ?_)
  rw [abs_of_nonneg (by positivity), le_div_iff₀ hsR]
  linarith

/-- **`ζ_c` is `1` near the corner**: at the sites within `s / 3` of the corner in every
direction. -/
theorem cubePartition_eq_one (s : ℕ) (hs : 0 < s) {N : ℕ} (c : ι → ZMod N) {x : ι → ZMod n}
    (h : ∀ μ, (circleDist (x μ - cubeCorner s n (c μ)) : ℝ) ≤ s / 3) :
    cubePartition s c x = 1 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  refine Finset.prod_eq_one fun μ _ ↦ cubeCutoff_eq_one ?_
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hsR]
  linarith [h μ]

/-- **The support of `ζ_c` stays away from the sites outside the cubes of the corner** (the
distance used after CMP 109 (3.5)): if `x` is at least `s` from the corner in the direction `μ`
and `ζ_c(y) ≠ 0`, then `x` and `y` are more than `s / 3` apart in that direction. -/
theorem lt_circleDist_of_cubePartition_ne_zero (s : ℕ) (hs : 0 < s) {N : ℕ} (c : ι → ZMod N)
    {x y : ι → ZMod n} {μ : ι} (hx : s ≤ circleDist (x μ - cubeCorner s n (c μ)))
    (hy : cubePartition s c y ≠ 0) : (s : ℝ) / 3 < circleDist (x μ - y μ) := by
  have hyμ : (circleDist (y μ - cubeCorner s n (c μ)) : ℝ) < 2 * s / 3 := by
    by_contra h
    exact hy (cubePartition_eq_zero_of_le s hs c (not_lt.1 h))
  have htri : circleDist (x μ - cubeCorner s n (c μ)) ≤
      circleDist (x μ - y μ) + circleDist (y μ - cubeCorner s n (c μ)) := by
    have h := ZMod.natAbs_valMinAbs_add_le (x μ - y μ) (y μ - cubeCorner s n (c μ))
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have hx' : (s : ℝ) ≤ circleDist (x μ - cubeCorner s n (c μ)) := by exact_mod_cast hx
  have htri' : (circleDist (x μ - cubeCorner s n (c μ)) : ℝ) ≤
      circleDist (x μ - y μ) + circleDist (y μ - cubeCorner s n (c μ)) := by exact_mod_cast htri
  linarith

/-- **The partition of unity** (CMP 109 (3.3)): on the fine torus `(ℤ/n)^ι`, `n = s N`, `N ≥ 2`,
the functions `ζ_c` of the corners `c ∈ (ℤ/N)^ι` sum to `1`. -/
theorem sum_cubePartition_eq_one [DecidableEq ι] [NeZero n] {s N : ℕ} [NeZero N]
    (hn : s * N = n) (hs : 0 < s) (hN : 2 ≤ N) (x : ι → ZMod n) :
    ∑ c : ι → ZMod N, cubePartition s c x = 1 := by
  have h := Finset.sum_prod_piFinset (ι := ι) (Finset.univ : Finset (ZMod N))
    (fun μ c ↦ cubeCutoff ((circleDist (x μ - cubeCorner s n c) : ℝ) / s))
  rw [Fintype.piFinset_univ] at h
  simp only [cubePartition]
  rw [h]
  exact Finset.prod_eq_one fun μ _ ↦ sum_cubeCutoff_circleDist_eq_one hn hs hN (x μ)

end Torus

end LatticeGauge
