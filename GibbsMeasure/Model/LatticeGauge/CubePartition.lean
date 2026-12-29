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
(`cubeCutoff_add_cubeCutoff_sub_one`). These are the properties CMP 109 asks of `ζ`; its first
two derivatives are bounded with some constant (`exists_abs_cubeCutoff_sub_le`,
`exists_abs_cubeCutoff_second_le`: Lipschitz, and quadratic mixed second differences), not with
the constant `5` of CMP 109.

**The partition.** For a corner `c` of the cube lattice (`cubeCorner`, the site `s c`), the
function `ζ_c(x) = ∏_μ ζ(|x_μ - s c_μ| / s)` (`cubePartition`) has the torus distance in each
direction. It is supported in the cube of side `4 s / 3` about the corner
(`cubePartition_eq_zero_of_le`), so in the union of the `2^d` cubes meeting at the corner (the
`□` of CMP 109 §3). It equals `1` on the cube of side `2 s / 3` about the corner
(`cubePartition_eq_one`), and for `N ≥ 2` the functions sum to `1`
(`sum_cubePartition_eq_one`). The proof works one direction at a time: only the corners `q` and
`q + 1` of the cube of `x` contribute, with values `ζ(ρ / s)` and `ζ(1 - ρ / s)`, where
`x = s q + ρ` (`circleDist_sub_cubeCorner`, `sum_cubeCutoff_circleDist_eq_one`).

**The cube lattice.** The cube of side `s` containing a site, `⌊x / s⌋ mod N` in each direction
(`cubeIndex`; its corner is `cubeCorner`), and the sites of a set of cubes (`cubeSites`).

**Regularity on the torus.** Near a site, at offsets `j` with `3 |j_μ| ≤ s` and for `2 s ≤ n`,
`ζ_c(x + j)` is the product `∏_μ ζ((m_μ + j_μ) / s)` of cutoffs on the line
(`cubePartition_add_intCast`); hence `|ζ_c(x + e_α) - ζ_c(x)| ≤ C / s` for `s ≥ 3`
(`exists_abs_cubePartition_add_single_sub_le`) and the mixed second differences are at most
`C / s²` for `s ≥ 6` (`exists_abs_cubePartition_second_le`).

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

/-! ### The cube lattice of the torus -/

section CubeIndex

variable {ι : Type*} {n : ℕ}

/-- The index `⌊xᵢ / s⌋ mod N` of the cube of side `s` containing the site `x` of the fine torus
`(ℤ/n)^ι`: the cubes of `π_j` have side `s = M L^j` fine steps and their corners on the
multiples of `s` (CMP 109, pp. 250, 257). -/
def cubeIndex (s N : ℕ) (x : ι → ZMod n) : ι → ZMod N :=
  fun i ↦ (((x i).val / s : ℕ) : ZMod N)

/-- The sites of a set of cubes of side `s`. -/
def cubeSites (s N : ℕ) (Xc : Set (ι → ZMod N)) : Set (ι → ZMod n) :=
  cubeIndex s N ⁻¹' Xc

theorem cubeSites_mono (s N : ℕ) {Xc Xc' : Set (ι → ZMod N)} (h : Xc ⊆ Xc') :
    cubeSites (n := n) s N Xc ⊆ cubeSites s N Xc' :=
  Set.preimage_mono h

instance (s N : ℕ) (Xc : Set (ι → ZMod N)) [DecidablePred (· ∈ Xc)] (x : ι → ZMod n) :
    Decidable (x ∈ cubeSites s N Xc) :=
  inferInstanceAs (Decidable (cubeIndex s N x ∈ Xc))

end CubeIndex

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


/-! ### Regularity of the cutoff and of the partition -/

section Regularity

theorem hasCompactSupport_cubeCutoff : HasCompactSupport cubeCutoff :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 / 3)) fun t ht ↦ by
    refine cubeCutoff_eq_zero ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at ht
    exact ht.le

/-- **The cutoff is Lipschitz.** -/
theorem exists_abs_cubeCutoff_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t u : ℝ,
    |cubeCutoff t - cubeCutoff u| ≤ C * |t - u| := by
  obtain ⟨C, hC⟩ := ((contDiff_cubeCutoff (n := 1)).continuous_deriv
    le_rfl).bounded_above_of_compact_support hasCompactSupport_cubeCutoff.deriv
  refine ⟨max C 0, le_max_right _ _, fun t u ↦ ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := cubeCutoff)
    (fun x _ ↦ (contDiff_cubeCutoff (n := 1)).differentiable one_ne_zero x)
    (fun x _ ↦ (hC x).trans (le_max_left C 0)) convex_univ (Set.mem_univ u) (Set.mem_univ t)
  simpa [Real.norm_eq_abs] using h

/-- **The mixed second differences of the cutoff are quadratic**:
`|ζ(t + h + h') - ζ(t + h) - ζ(t + h') + ζ(t)| ≤ C |h| |h'|`. -/
theorem exists_abs_cubeCutoff_second_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t h h' : ℝ,
    |cubeCutoff (t + h + h') - cubeCutoff (t + h) - cubeCutoff (t + h') + cubeCutoff t| ≤
      C * |h| * |h'| := by
  have h2 : ContDiff ℝ 2 cubeCutoff := contDiff_cubeCutoff
  have hd1 : ContDiff ℝ 1 (deriv cubeCutoff) := h2.deriv'
  obtain ⟨C, hC⟩ := (hd1.continuous_deriv le_rfl).bounded_above_of_compact_support
    hasCompactSupport_cubeCutoff.deriv.deriv
  refine ⟨max C 0, le_max_right _ _, fun t h h' ↦ ?_⟩
  -- the derivative is Lipschitz
  have hlip : ∀ u v : ℝ, |deriv cubeCutoff u - deriv cubeCutoff v| ≤ max C 0 * |u - v| :=
    fun u v ↦ by
      have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
        (f := deriv cubeCutoff) (fun x _ ↦ hd1.differentiable one_ne_zero x)
        (fun x _ ↦ (hC x).trans (le_max_left C 0)) convex_univ (Set.mem_univ v)
        (Set.mem_univ u)
      simpa [Real.norm_eq_abs] using h
  set g : ℝ → ℝ := fun u ↦ cubeCutoff (u + h') - cubeCutoff u
  have hg : ∀ u, HasDerivAt g (deriv cubeCutoff (u + h') - deriv cubeCutoff u) u := fun u ↦ by
    have hd : ∀ v, HasDerivAt cubeCutoff (deriv cubeCutoff v) v := fun v ↦
      ((h2.differentiable (by norm_num)) v).hasDerivAt
    exact ((hd (u + h')).comp_add_const u h').sub (hd u)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := g)
    (C := max C 0 * |h'|) (fun u _ ↦ (hg u).differentiableAt)
    (fun u _ ↦ by
      rw [(hg u).deriv, Real.norm_eq_abs]
      simpa using hlip (u + h') u)
    convex_univ (Set.mem_univ t) (Set.mem_univ (t + h))
  simp only [g, Real.norm_eq_abs, add_sub_cancel_left] at hmv
  calc |cubeCutoff (t + h + h') - cubeCutoff (t + h) - cubeCutoff (t + h') + cubeCutoff t|
      = |cubeCutoff (t + h + h') - cubeCutoff (t + h) - (cubeCutoff (t + h') - cubeCutoff t)| := by
        ring_nf
    _ ≤ max C 0 * |h'| * |h| := hmv
    _ = max C 0 * |h| * |h'| := by ring

variable {n s N : ℕ}

/-- **The cutoff of a lifted distance**: if `3 |z| + 2 s ≤ 3 n` and `2 s ≤ n`, the cutoff of the
circle distance of `z (mod n)` is the cutoff of `z`. -/
theorem cubeCutoff_circleDist_intCast [NeZero n] (hs : 0 < s) (h2s : 2 * s ≤ n) {z : ℤ}
    (hz : 3 * |z| + 2 * s ≤ 3 * n) :
    cubeCutoff ((circleDist (z : ZMod n) : ℝ) / s) = cubeCutoff ((z : ℝ) / s) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  set y := (z : ZMod n).valMinAbs
  have hy : ((y : ℤ) : ZMod n) = (z : ZMod n) := ZMod.coe_valMinAbs _
  have hy2 := ZMod.valMinAbs_mem_Ioc (z : ZMod n)
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z y n).1 hy.symm
  have hcd : ((circleDist (z : ZMod n) : ℕ) : ℝ) = |(y : ℝ)| := by
    rw [circleDist, Nat.cast_natAbs, Int.cast_abs]
  rw [hcd, show |(y : ℝ)| / s = |(y : ℝ) / s| by rw [abs_div, abs_of_pos hsR], cubeCutoff_abs]
  rcases eq_or_ne k 0 with rfl | hk0
  · have : z = y := by linarith
    rw [this]
  · -- both sides vanish
    have hkabs : 1 ≤ |k| := Int.one_le_abs hk0
    have hyz : y = z + n * k := by linarith
    have hnk : (n : ℤ) ≤ |(n : ℤ) * k| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      nlinarith
    have hy3 : 2 * |y| ≤ n := by
      rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [hy2.1, hy2.2]
    have hz1 : s ≤ |z| := by
      have h1 := abs_sub y z
      have e : y - z = n * k := by linarith
      rw [e] at h1
      have : (2 * s : ℤ) ≤ n := by exact_mod_cast h2s
      linarith
    have hy4 : 2 * s ≤ 3 * |y| := by
      have h1 := abs_sub_abs_le_abs_sub ((n : ℤ) * k) (-z)
      have e : (n : ℤ) * k - -z = y := by linarith
      rw [e, abs_neg] at h1
      linarith
    rw [cubeCutoff_eq_zero, cubeCutoff_eq_zero]
    · rw [abs_div, abs_of_pos hsR, le_div_iff₀ hsR]
      have : (s : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hz1
      linarith
    · rw [abs_div, abs_of_pos hsR, le_div_iff₀ hsR]
      have : (2 * s : ℝ) ≤ 3 * |(y : ℝ)| := by exact_mod_cast hy4
      linarith

end Regularity


section ProductRegularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The product cutoff is Lipschitz in each coordinate.** -/
theorem exists_abs_prod_cubeCutoff_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ι → ℝ) (α : ι) (h : ℝ),
    |∏ μ, cubeCutoff (t μ + (Pi.single α h : ι → ℝ) μ) - ∏ μ, cubeCutoff (t μ)| ≤ C * |h| := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_cubeCutoff_sub_le
  refine ⟨C, hC0, fun t α h ↦ ?_⟩
  rw [Fintype.prod_eq_mul_prod_compl α, Fintype.prod_eq_mul_prod_compl α]
  have hR : ∏ μ ∈ ({α}ᶜ : Finset ι), cubeCutoff (t μ + (Pi.single α h : ι → ℝ) μ) =
      ∏ μ ∈ ({α}ᶜ : Finset ι), cubeCutoff (t μ) :=
    Finset.prod_congr rfl fun μ hμ ↦ by
      rw [Finset.mem_compl, Finset.mem_singleton] at hμ
      rw [Pi.single_eq_of_ne hμ, add_zero]
  have hR0 : 0 ≤ ∏ μ ∈ ({α}ᶜ : Finset ι), cubeCutoff (t μ) :=
    Finset.prod_nonneg fun _ _ ↦ cubeCutoff_nonneg _
  have hR1 : ∏ μ ∈ ({α}ᶜ : Finset ι), cubeCutoff (t μ) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ cubeCutoff_nonneg _) fun _ _ ↦ cubeCutoff_le_one _
  rw [hR, Pi.single_eq_same, ← sub_mul, abs_mul, abs_of_nonneg hR0]
  calc |cubeCutoff (t α + h) - cubeCutoff (t α)| * ∏ μ ∈ ({α}ᶜ : Finset ι), cubeCutoff (t μ)
      ≤ C * |t α + h - t α| * 1 := mul_le_mul (hC _ _) hR1 hR0 (by positivity)
    _ = C * |h| := by rw [add_sub_cancel_left, mul_one]

/-- **The mixed second differences of the product cutoff are quadratic.** -/
theorem exists_abs_prod_cubeCutoff_second_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : ι → ℝ) (α β : ι) (h h' : ℝ),
      |∏ μ, cubeCutoff (t μ + (Pi.single α h : ι → ℝ) μ + (Pi.single β h' : ι → ℝ) μ) -
          ∏ μ, cubeCutoff (t μ + (Pi.single α h : ι → ℝ) μ) -
          ∏ μ, cubeCutoff (t μ + (Pi.single β h' : ι → ℝ) μ) +
          ∏ μ, cubeCutoff (t μ)| ≤ C * |h| * |h'| := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_cubeCutoff_sub_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_cubeCutoff_second_le
  refine ⟨max C₂ (C₁ * C₁), le_max_of_le_left hC₂0, fun t α β h h' ↦ ?_⟩
  rcases eq_or_ne α β with rfl | hαβ
  · -- one direction: the second difference of the cutoff
    set R := ∏ μ ∈ ({α}ᶜ : Finset ι), cubeCutoff (t μ)
    have hsplit : ∀ u : ι → ℝ, (∀ μ, μ ≠ α → u μ = t μ) →
        ∏ μ, cubeCutoff (u μ) = cubeCutoff (u α) * R := fun u hu ↦ by
      rw [Fintype.prod_eq_mul_prod_compl α]
      congr 1
      exact Finset.prod_congr rfl fun μ hμ ↦ by
        rw [Finset.mem_compl, Finset.mem_singleton] at hμ
        rw [hu μ hμ]
    have e1 : ∏ μ, cubeCutoff (t μ + (Pi.single α h : ι → ℝ) μ + (Pi.single α h' : ι → ℝ) μ) =
        cubeCutoff (t α + h + h') * R :=
      (hsplit _ fun μ hμ ↦ by simp [Pi.single_eq_of_ne hμ]).trans (by simp)
    have e2 : ∏ μ, cubeCutoff (t μ + (Pi.single α h : ι → ℝ) μ) = cubeCutoff (t α + h) * R :=
      (hsplit _ fun μ hμ ↦ by simp [Pi.single_eq_of_ne hμ]).trans (by simp)
    have e3 : ∏ μ, cubeCutoff (t μ + (Pi.single α h' : ι → ℝ) μ) = cubeCutoff (t α + h') * R :=
      (hsplit _ fun μ hμ ↦ by simp [Pi.single_eq_of_ne hμ]).trans (by simp)
    have e4 : ∏ μ, cubeCutoff (t μ) = cubeCutoff (t α) * R := hsplit t fun _ _ ↦ rfl
    rw [e1, e2, e3, e4]
    have hR0 : 0 ≤ R := Finset.prod_nonneg fun _ _ ↦ cubeCutoff_nonneg _
    have hR1 : R ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ cubeCutoff_nonneg _) fun _ _ ↦ cubeCutoff_le_one _
    have e : ∀ a b c d R : ℝ, a * R - b * R - c * R + d * R = (a - b - c + d) * R :=
      fun _ _ _ _ _ ↦ by ring
    rw [e, abs_mul, abs_of_nonneg hR0]
    calc |cubeCutoff (t α + h + h') - cubeCutoff (t α + h) - cubeCutoff (t α + h') +
          cubeCutoff (t α)| * R
        ≤ C₂ * |h| * |h'| * 1 := mul_le_mul (hC₂ _ _ _) hR1 hR0 (by positivity)
      _ ≤ max C₂ (C₁ * C₁) * |h| * |h'| := by
          rw [mul_one]
          gcongr
          exact le_max_left _ _
  · -- two directions: the product of two first differences
    have hβ : β ∈ ({α}ᶜ : Finset ι) := by simpa using hαβ.symm
    have split : ∀ u : ι → ℝ, ∏ μ, cubeCutoff (u μ) = cubeCutoff (u α) * (cubeCutoff (u β) *
        ∏ μ ∈ ({α}ᶜ : Finset ι).erase β, cubeCutoff (u μ)) := fun u ↦ by
      rw [Fintype.prod_eq_mul_prod_compl α, ← Finset.mul_prod_erase _ _ hβ]
    have hR : ∀ u : ι → ℝ, (∀ μ, μ ≠ α → μ ≠ β → u μ = t μ) →
        ∏ μ ∈ ({α}ᶜ : Finset ι).erase β, cubeCutoff (u μ) =
          ∏ μ ∈ ({α}ᶜ : Finset ι).erase β, cubeCutoff (t μ) :=
      fun u hu ↦ Finset.prod_congr rfl fun μ hμ ↦ by
        rw [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton] at hμ
        rw [hu μ hμ.2 hμ.1]
    rw [split (fun μ ↦ t μ + (Pi.single α h : ι → ℝ) μ + (Pi.single β h' : ι → ℝ) μ),
      split (fun μ ↦ t μ + (Pi.single α h : ι → ℝ) μ),
      split (fun μ ↦ t μ + (Pi.single β h' : ι → ℝ) μ), split t,
      hR (fun μ ↦ t μ + (Pi.single α h : ι → ℝ) μ + (Pi.single β h' : ι → ℝ) μ) fun μ h1 h2 ↦ by
        simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2],
      hR (fun μ ↦ t μ + (Pi.single α h : ι → ℝ) μ) fun μ h1 h2 ↦ by simp [Pi.single_eq_of_ne h1],
      hR (fun μ ↦ t μ + (Pi.single β h' : ι → ℝ) μ) fun μ h1 h2 ↦ by simp [Pi.single_eq_of_ne h2]]
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hαβ, Pi.single_eq_of_ne hαβ.symm,
      add_zero]
    set R := ∏ μ ∈ ({α}ᶜ : Finset ι).erase β, cubeCutoff (t μ)
    have hR0 : 0 ≤ R := Finset.prod_nonneg fun _ _ ↦ cubeCutoff_nonneg _
    have hR1 : R ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ cubeCutoff_nonneg _) fun _ _ ↦ cubeCutoff_le_one _
    have e : cubeCutoff (t α + h) * (cubeCutoff (t β + h') * R) -
        cubeCutoff (t α + h) * (cubeCutoff (t β) * R) -
        cubeCutoff (t α) * (cubeCutoff (t β + h') * R) + cubeCutoff (t α) * (cubeCutoff (t β) * R) =
        (cubeCutoff (t α + h) - cubeCutoff (t α)) * (cubeCutoff (t β + h') - cubeCutoff (t β)) *
          R := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg hR0]
    have h1 := hC₁ (t α + h) (t α)
    have h2 := hC₁ (t β + h') (t β)
    rw [add_sub_cancel_left] at h1 h2
    calc |cubeCutoff (t α + h) - cubeCutoff (t α)| * |cubeCutoff (t β + h') - cubeCutoff (t β)| * R
        ≤ (C₁ * |h|) * (C₁ * |h'|) * 1 :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) hR1 hR0 (by positivity)
      _ = C₁ * C₁ * |h| * |h'| := by ring
      _ ≤ max C₂ (C₁ * C₁) * |h| * |h'| := by
          gcongr
          exact le_max_right _ _

variable {n s N : ℕ}

omit [Fintype ι] in
theorem intCast_single_apply (α : ι) (k : ℤ) :
    (fun μ ↦ (((Pi.single α k : ι → ℤ) μ : ℤ) : ZMod n)) = Pi.single α (k : ZMod n) := by
  funext μ
  by_cases h : μ = α
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

omit [DecidableEq ι] in
/-- **The partition near a site is a product of cutoffs on the line**: for offsets `j` with
`3 |j_μ| ≤ s`, `ζ_c(x + j) = ∏_μ ζ((m_μ + j_μ) / s)`, `m_μ` the signed offset of `x_μ` from the
corner. -/
theorem cubePartition_add_intCast [NeZero n] (hs : 0 < s) (h2s : 2 * s ≤ n) (c : ι → ZMod N)
    (x : ι → ZMod n) {j : ι → ℤ} (hj : ∀ μ, 3 * |j μ| ≤ s) :
    cubePartition s c (x + fun μ ↦ (j μ : ZMod n)) =
      ∏ μ, cubeCutoff ((((x μ - cubeCorner s n (c μ)).valMinAbs + j μ : ℤ) : ℝ) / s) := by
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  set m := (x μ - cubeCorner s n (c μ)).valMinAbs
  have hm : ((m : ℤ) : ZMod n) = x μ - cubeCorner s n (c μ) := ZMod.coe_valMinAbs _
  have e : (x + fun μ ↦ (j μ : ZMod n)) μ - cubeCorner s n (c μ) = ((m + j μ : ℤ) : ZMod n) := by
    push_cast
    rw [hm, Pi.add_apply]
    ring
  rw [e]
  refine cubeCutoff_circleDist_intCast hs h2s ?_
  have hm2 := ZMod.valMinAbs_mem_Ioc (x μ - cubeCorner s n (c μ))
  have hm3 : 2 * |m| ≤ n := by
    rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [hm2.1, hm2.2]
  have h2s' : (2 * s : ℤ) ≤ n := by exact_mod_cast h2s
  have := abs_add_le m (j μ)
  linarith [hj μ]

/-- **The partition is Lipschitz on the torus**: `|ζ_c(x + e_α) - ζ_c(x)| ≤ C / s`. -/
theorem exists_abs_cubePartition_add_single_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n s N : ℕ} [NeZero n], 3 ≤ s → 2 * s ≤ n → ∀ (c : ι → ZMod N) (x : ι → ZMod n) (α : ι),
      |cubePartition s c (x + Pi.single α 1) - cubePartition s c x| ≤ C / s := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_prod_cubeCutoff_sub_le (ι := ι)
  refine ⟨C, hC0, fun {n s N} _ hs h2s c x α ↦ ?_⟩
  have hs0 : 0 < s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have h1 := cubePartition_add_intCast hs0 h2s c x (j := Pi.single α 1) fun μ ↦ by
    by_cases h : μ = α <;> simp [h, Pi.single_eq_of_ne]; omega
  have h0 := cubePartition_add_intCast hs0 h2s c x (j := 0) fun μ ↦ by simp
  rw [intCast_single_apply, Int.cast_one] at h1
  simp only [Pi.zero_apply, Int.cast_zero, add_zero] at h0
  rw [show x + (fun _ ↦ (0 : ZMod n)) = x from add_zero x] at h0
  rw [h1, h0]
  set t : ι → ℝ := fun μ ↦ ((x μ - cubeCorner s n (c μ)).valMinAbs : ℝ) / s
  have e : ∀ μ, ((((x μ - cubeCorner s n (c μ)).valMinAbs + (Pi.single α 1 : ι → ℤ) μ : ℤ) : ℝ) /
      s) =
      t μ + (Pi.single α (1 / (s : ℝ)) : ι → ℝ) μ := fun μ ↦ by
    by_cases h : μ = α
    · subst h; simp [t, add_div]
    · simp [t, Pi.single_eq_of_ne h]
  simp only [e]
  calc |∏ μ, cubeCutoff (t μ + (Pi.single α (1 / (s : ℝ)) : ι → ℝ) μ) - ∏ μ, cubeCutoff (t μ)|
      ≤ C * |1 / (s : ℝ)| := hC t α _
    _ = C / s := by rw [abs_of_pos (by positivity)]; ring

/-- **The mixed second differences of the partition** on the torus are at most `C / s²`. -/
theorem exists_abs_cubePartition_second_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n s N : ℕ} [NeZero n], 6 ≤ s → 2 * s ≤ n →
      ∀ (c : ι → ZMod N) (x : ι → ZMod n) (α β : ι),
      |cubePartition s c (x + Pi.single α 1 + Pi.single β 1) -
          cubePartition s c (x + Pi.single α 1) - cubePartition s c (x + Pi.single β 1) +
          cubePartition s c x| ≤ C / s ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_prod_cubeCutoff_second_le (ι := ι)
  refine ⟨C, hC0, fun {n s N} _ hs h2s c x α β ↦ ?_⟩
  have hs0 : 0 < s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hj : ∀ j : ι → ℤ, (∀ μ, |j μ| ≤ 2) → ∀ μ, 3 * |j μ| ≤ s := fun j hj μ ↦ by
    have := hj μ
    have hs' : (6 : ℤ) ≤ s := by exact_mod_cast hs
    linarith
  have hsingle : ∀ γ μ, |(Pi.single γ (1 : ℤ) : ι → ℤ) μ| ≤ 1 := fun γ μ ↦ by
    by_cases h : μ = γ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hαβ := cubePartition_add_intCast hs0 h2s c x
    (j := Pi.single α 1 + Pi.single β 1) (hj _ fun μ ↦ by
      have := abs_add_le ((Pi.single α (1 : ℤ) : ι → ℤ) μ) ((Pi.single β 1 : ι → ℤ) μ)
      simp only [Pi.add_apply]
      linarith [hsingle α μ, hsingle β μ])
  have hα := cubePartition_add_intCast hs0 h2s c x (j := Pi.single α 1)
    (hj _ fun μ ↦ (hsingle α μ).trans (by norm_num))
  have hβ := cubePartition_add_intCast hs0 h2s c x (j := Pi.single β 1)
    (hj _ fun μ ↦ (hsingle β μ).trans (by norm_num))
  have h0 := cubePartition_add_intCast hs0 h2s c x (j := 0) fun μ ↦ by simp
  have ecast : (fun μ ↦ (((Pi.single α (1 : ℤ) + Pi.single β 1 : ι → ℤ) μ : ℤ) : ZMod n)) =
      Pi.single α 1 + Pi.single β 1 := by
    funext μ
    simp only [Pi.add_apply, Int.cast_add, Pi.single_apply]
    split_ifs <;> simp
  rw [ecast, ← add_assoc] at hαβ
  rw [intCast_single_apply, Int.cast_one] at hα hβ
  simp only [Pi.zero_apply, Int.cast_zero, add_zero] at h0
  rw [show x + (fun _ ↦ (0 : ZMod n)) = x from add_zero x] at h0
  rw [hαβ, hα, hβ, h0]
  set t : ι → ℝ := fun μ ↦ ((x μ - cubeCorner s n (c μ)).valMinAbs : ℝ) / s
  have e1 : ∀ γ μ, ((((x μ - cubeCorner s n (c μ)).valMinAbs + (Pi.single γ 1 : ι → ℤ) μ : ℤ) :
      ℝ) / s) =
      t μ + (Pi.single γ (1 / (s : ℝ)) : ι → ℝ) μ := fun γ μ ↦ by
    by_cases h : μ = γ
    · subst h; simp [t, add_div]
    · simp [t, Pi.single_eq_of_ne h]
  have e2 : ∀ μ, ((((x μ - cubeCorner s n (c μ)).valMinAbs +
      (Pi.single α 1 + Pi.single β 1 : ι → ℤ) μ : ℤ) : ℝ) / s) =
      t μ + (Pi.single α (1 / (s : ℝ)) : ι → ℝ) μ + (Pi.single β (1 / (s : ℝ)) : ι → ℝ) μ :=
      fun μ ↦ by
    rw [Pi.add_apply, ← add_assoc, Int.cast_add, add_div, e1 α μ]
    by_cases h : μ = β
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  simp only [e1, e2]
  calc _ ≤ C * |1 / (s : ℝ)| * |1 / (s : ℝ)| := hC t α β _ _
    _ = C / s ^ 2 := by rw [abs_of_pos (by positivity)]; ring

end ProductRegularity

end LatticeGauge
