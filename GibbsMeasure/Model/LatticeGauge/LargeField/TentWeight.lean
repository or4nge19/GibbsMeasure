/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The tent weights of the site assignment

Ported from lgt (SPEC-YM3 r7, branch `wt/spec-ym3` at `0d2080b`, staged at
`EuclideanQFT/ToGibbsMeasure/Model/LatticeGauge/LargeField/TentWeight.lean`), unchanged except for
the closing `end LatticeGauge` and `classical` in place of two `[DecidableEq ι]` binders unused in
the statements (carrier linters). The owed clauses are added below the ported part.

YM3 (`YM3/YM3_main.tex`, upstream 5d883a6) assigns local terms to sites by periodised product
tents (II-20-6, L37312–37321): in level-`j` units, on the torus of side `q_j = 2L^{m+K-j}`,
`ĥ(u) = ∏_ν (1 - |u_ν|)₊` and `h_z^{(j)}(y) = ∑_{n ∈ ℤ³} ĥ(ŷ - ẑ - q_j n)`, evaluated at the
midpoints of bonds and the barycentres of plaquettes.

* `tentProfile u = (1 - |u|)₊` (the factor `ĥ₁`) and `tentWeight q z y` (the tent `h_z(y)` of
  the site `z` of `(ℤ/q)^ι` at the point `y`). The evaluation points are the carrier's: the
  barycentre of a plaquette is `torusBarycentre`; the midpoint of a link is written out in
  `tentWeight_midpoint` (no carrier object; lgt's `CubicalCell.torusMidpoint` is the cell midpoint
  of QCM1 in `AddCircle`, at spacing `1`, without the half shift).
* **Coordinates.** The carrier places the site `x` of a torus of spacing `ε` at `ε (x + ½)`
  (`torusBarycentre`). At spacing `1` the site `z` sits at `z + ½`, the centre of its block, so
  the source's lift `ẑ ∈ ℤ³` reads `z + ½` here. For odd `L` this is a translation of the
  source's nested lattices (centred blocks, L763–770), applied to every evaluation point.
* Proposition II-20-13 (L37326–37350), the parts proved here:
  - **well defined**: `tentWeight_eq_prod` (the product of the one-dimensional periodised hats,
    finitely many nonzero terms), `tentWeight_add_mul_intCast` (independent of the lift);
  - **values in `[0, 1]`**: `tentWeight_nonneg`, `tentWeight_le_one`;
  - **partition of unity**: `sum_tentWeight` (the tents of the sites sum to one at every point),
    from `tsum_tentProfile_sub_intCast` and `sum_tsum_tentProfile_sub`;
  - **support**: `exists_abs_sub_lt_one_of_tentWeight_ne_zero`;
  - **the midpoint identity**: `tentWeight_midpoint`, for a link of a torus `r` blockings
    finer and odd `L` (the hat is affine on unit intervals, `tentProfile_midpoint`);
  - **the bond sum**: `sum_tentWeight_midpoint`, `∑_b h_z(b) = d L^d` over the links of the
    torus one blocking finer (`3L³` at `ι = Fin 3`), from the normalisation
    `tsum_tentProfile_add_div` (`∑_n ĥ₁((n + c)/N) = N`, L37370–37373).

Added in the carrier (YM3-D r1): **covariance** under lattice translations
(`tentWeight_add_intCast`) and signed coordinate permutations (`tentWeight_signedPerm`), and
**the plaquette sum** `sum_tentWeight_barycentre` (`#{μ < ν} N^d`, the source's `3 η_j^{-3}`,
proof of II-20-18).

The remaining bond clauses of II-20-13 are proved with the enlargement `b^♯ = (□(b)^∼)^↑` of the
cube labels (L35428–35436) in `GibbsMeasure.Model.LatticeGauge.LargeField.SharpRegion`: the
endpoint bound `|b_± - z|_∞ ≤ L` (`exists_abs_sub_le_of_bondTent_ne_zero`), `h_z(b) ≠ 0 ⇒ z ∈ b^♯`
for `M ≥ L` (`levelCube_mem_linkSharp_of_bondTent_ne_zero`) and (II-20-14)
(`sum_sum_bondTent_mul`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-! ### The one-dimensional hat -/

/-- **The hat** `ĥ₁(u) = (1 - |u|)₊` (YM3_main II-20-6, L37318). -/
noncomputable def tentProfile (u : ℝ) : ℝ :=
  max 0 (1 - |u|)

theorem tentProfile_nonneg (u : ℝ) : 0 ≤ tentProfile u :=
  le_max_left _ _

theorem tentProfile_le_one (u : ℝ) : tentProfile u ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg u])

theorem tentProfile_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : tentProfile u = 0 :=
  max_eq_left (by linarith)

theorem abs_lt_one_of_tentProfile_ne_zero {u : ℝ} (hu : tentProfile u ≠ 0) : |u| < 1 :=
  lt_of_not_ge fun h ↦ hu (tentProfile_eq_zero h)

/-- **The hat is affine on each unit interval** `[k, k + 1]`, `k ∈ ℤ`. -/
theorem tentProfile_midpoint {k : ℤ} {a b : ℝ} (ha : (k : ℝ) ≤ a) (ha' : a ≤ k + 1)
    (hb : (k : ℝ) ≤ b) (hb' : b ≤ k + 1) :
    tentProfile ((a + b) / 2) = (tentProfile a + tentProfile b) / 2 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rcases eq_or_lt_of_le (show k ≤ -1 by omega) with rfl | hk'
    · have h : ∀ u : ℝ, -1 ≤ u → u ≤ 0 → tentProfile u = 1 + u := fun u h1 h2 ↦ by
        rw [tentProfile, abs_of_nonpos h2, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - -u)]
        ring
      push_cast at ha ha' hb hb'
      rw [h _ (by linarith) (by linarith), h a (by linarith) (by linarith),
        h b (by linarith) (by linarith)]
      ring
    · have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      have h : ∀ u : ℝ, u ≤ -1 → tentProfile u = 0 := fun u hu ↦
        tentProfile_eq_zero (by rw [abs_of_neg (by linarith)]; linarith)
      rw [h _ (by linarith), h a (by linarith), h b (by linarith)]
      ring
  · have h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → tentProfile u = 1 - u := fun u h1 h2 ↦ by
      rw [tentProfile, abs_of_nonneg h1]
      exact max_eq_right (by linarith)
    push_cast at ha ha' hb hb'
    rw [h _ (by linarith) (by linarith), h a (by linarith) (by linarith),
      h b (by linarith) (by linarith)]
    ring
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h : ∀ u : ℝ, 1 ≤ u → tentProfile u = 0 := fun u hu ↦
      tentProfile_eq_zero (by rw [abs_of_pos (by linarith)]; exact hu)
    rw [h _ (by linarith), h a (by linarith), h b (by linarith)]
    ring

/-- Only the two integers next to `t` see `t` in their hat. -/
theorem tentProfile_sub_intCast_eq_zero (t : ℝ) {m : ℤ}
    (hm : m ∉ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ)) : tentProfile (t - m) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  obtain ⟨hm1, hm2⟩ := hm
  have h0 := Int.floor_le t
  have h1 := Int.lt_floor_add_one t
  apply tentProfile_eq_zero
  rcases lt_or_gt_of_ne hm1 with h | h
  · have : (m : ℝ) ≤ ⌊t⌋ - 1 := by exact_mod_cast (show m ≤ ⌊t⌋ - 1 by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (⌊t⌋ : ℝ) + 2 ≤ m := by exact_mod_cast (show ⌊t⌋ + 2 ≤ m by omega)
    rw [abs_of_neg (by linarith)]
    linarith

/-- **The integer translates of the hat sum to one** (proof of II-20-13, L37355). -/
theorem tsum_tentProfile_sub_intCast (t : ℝ) : ∑' m : ℤ, tentProfile (t - m) = 1 := by
  rw [tsum_eq_sum fun m hm ↦ tentProfile_sub_intCast_eq_zero t hm,
    Finset.sum_pair (by omega)]
  have h0 := Int.floor_le t
  have h1 := Int.lt_floor_add_one t
  push_cast
  rw [tentProfile, tentProfile, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem summable_tentProfile_sub_intCast (t : ℝ) : Summable fun m : ℤ ↦ tentProfile (t - m) :=
  summable_of_ne_finset_zero fun _ hm ↦ tentProfile_sub_intCast_eq_zero t hm

/-- The translates by multiples of a period `q ≥ 1` seeing `t` lie in a bounded window. -/
theorem mem_Icc_of_tentProfile_sub_mul_ne_zero {q : ℕ} (hq : 1 ≤ q) {t : ℝ} {m : ℤ}
    (h : tentProfile (t - q * m) ≠ 0) : m ∈ Icc (-(⌈|t|⌉ + 1)) (⌈|t|⌉ + 1) := by
  obtain ⟨hl, hr⟩ := abs_lt.mp (abs_lt_one_of_tentProfile_ne_zero h)
  have hqm : |(q : ℝ) * m| < |t| + 1 :=
    abs_lt.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h2 : |(m : ℝ)| ≤ |(q : ℝ) * m| := by
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hq)
  obtain ⟨hl', hr'⟩ := abs_lt.mp (show |(m : ℝ)| < ⌈|t|⌉ + 1 by linarith [Int.le_ceil |t|])
  rw [mem_Icc]
  constructor
  · have : ((-(⌈|t|⌉ + 1) : ℤ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  · have : (m : ℝ) ≤ ((⌈|t|⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem summable_tentProfile_sub_mul {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    Summable fun m : ℤ ↦ tentProfile (t - q * m) :=
  summable_of_ne_finset_zero fun _ hm ↦
    not_not.mp fun h ↦ hm (mem_Icc_of_tentProfile_sub_mul_ne_zero hq h)

/-- **The periodised hat is periodic**: shifting the point by the period reindexes the sum. -/
theorem tsum_tentProfile_add_sub_mul (q : ℕ) (t : ℝ) :
    ∑' m : ℤ, tentProfile (t + q - q * m) = ∑' m : ℤ, tentProfile (t - q * m) := by
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  congr 1
  funext m
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  ring_nf

theorem sum_zmod_val_eq_sum_fin {q : ℕ} [NeZero q] (G : ℕ → ℝ) :
    ∑ a : ZMod q, G a.val = ∑ c : Fin q, G c := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rfl

/-- **The periodised hats of the residues sum to one**: `∑_{a ∈ ℤ/q} ∑_m ĥ₁(t - a - q m) = 1`. -/
theorem sum_tsum_tentProfile_sub {q : ℕ} [NeZero q] (t : ℝ) :
    ∑ a : ZMod q, ∑' m : ℤ, tentProfile (t - a.val - q * m) = 1 := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hF := summable_tentProfile_sub_intCast t
  have hS : Summable fun p : ℤ × Fin q ↦
      tentProfile (t - (((Int.divModEquiv q).symm p : ℤ) : ℝ)) :=
    (Equiv.summable_iff (Int.divModEquiv q).symm).2 hF
  have hslice (c : Fin q) : Summable fun b : ℤ ↦
      tentProfile (t - (((Int.divModEquiv q).symm (b, c) : ℤ) : ℝ)) :=
    hF.comp_injective (f := fun m : ℤ ↦ tentProfile (t - m))
      (fun b b' hbb' ↦ by
        simp only [Int.divModEquiv_symm_apply, add_left_inj] at hbb'
        exact mul_right_cancel₀ hq hbb')
  rw [← tsum_tentProfile_sub_intCast t, ← (Int.divModEquiv q).symm.tsum_eq,
    hS.tsum_prod' fun _ ↦ Summable.of_finite]
  simp only [tsum_fintype]
  rw [Summable.tsum_finsetSum fun c _ ↦ hslice c,
    sum_zmod_val_eq_sum_fin (fun k ↦ ∑' m : ℤ, tentProfile (t - k - q * m))]
  refine Finset.sum_congr rfl fun c _ ↦ tsum_congr fun b ↦ ?_
  simp only [Int.divModEquiv_symm_apply]
  push_cast
  ring_nf

/-! ### The tent weights -/

variable {ι : Type*} [Fintype ι]

/-- **The tent weight** of the site `z` of `(ℤ/q)^ι` at the point `y` (YM3_main II-20-6,
L37316–37321): `h_z(y) = ∑_{n ∈ ℤ^ι} ∏_ν ĥ₁(y_ν - ẑ_ν - q n_ν)`, with the lift `ẑ_ν = z_ν + ½`
of the carrier's coordinates (sites at the centres of their blocks, see the module
documentation). The source's period is `q = q_j = 2L^{m+K-j}`; for `q ≥ 1` only finitely many
terms are nonzero (`tentWeight_eq_prod`). -/
noncomputable def tentWeight (q : ℕ) (z : ι → ZMod q) (y : ι → ℝ) : ℝ :=
  ∑' n : ι → ℤ, ∏ ν, tentProfile (y ν - ((z ν).val + 1 / 2) - q * n ν)

/-- **The tent is a product of periodised hats** (II-20-13, "well defined"): for `q ≥ 1`. -/
theorem tentWeight_eq_prod {q : ℕ} (hq : 1 ≤ q) (z : ι → ZMod q) (y : ι → ℝ) :
    tentWeight q z y = ∏ ν, ∑' m : ℤ, tentProfile (y ν - ((z ν).val + 1 / 2) - q * m) := by
  classical
  let F : ι → ℤ → ℝ := fun ν m ↦ tentProfile (y ν - ((z ν).val + 1 / 2) - q * m)
  let S : ι → Finset ℤ := fun ν ↦
    Icc (-(⌈|y ν - ((z ν).val + 1 / 2)|⌉ + 1)) (⌈|y ν - ((z ν).val + 1 / 2)|⌉ + 1)
  have hz : ∀ ν, ∀ m ∉ S ν, F ν m = 0 := fun ν m hm ↦
    not_not.mp fun h ↦ hm (mem_Icc_of_tentProfile_sub_mul_ne_zero hq h)
  have h1 : ∀ n ∉ Fintype.piFinset S, ∏ ν, F ν (n ν) = 0 := by
    intro n hn
    rw [Fintype.mem_piFinset, not_forall] at hn
    obtain ⟨ν, hν⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ ν) (hz ν _ hν)
  calc tentWeight q z y = ∑' n : ι → ℤ, ∏ ν, F ν (n ν) := rfl
    _ = ∑ n ∈ Fintype.piFinset S, ∏ ν, F ν (n ν) := tsum_eq_sum h1
    _ = ∏ ν, ∑ m ∈ S ν, F ν m := (Finset.prod_univ_sum S F).symm
    _ = ∏ ν, ∑' m : ℤ, F ν m := Finset.prod_congr rfl fun ν _ ↦ (tsum_eq_sum (hz ν)).symm

theorem tentWeight_nonneg (q : ℕ) (z : ι → ZMod q) (y : ι → ℝ) : 0 ≤ tentWeight q z y :=
  tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ tentProfile_nonneg _

/-- **The tent does not depend on the lift** of the point (II-20-13: "changing a lift reindexes
the sum"). -/
theorem tentWeight_add_mul_intCast (q : ℕ) (z : ι → ZMod q) (y : ι → ℝ) (k : ι → ℤ) :
    tentWeight q z (fun ν ↦ y ν + q * k ν) = tentWeight q z y := by
  rw [tentWeight, tentWeight, ← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun n ↦ Finset.prod_congr rfl fun ν _ ↦ congrArg tentProfile ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

/-- **The tents of the sites sum to one** at every point (II-20-13, partition of unity). -/
theorem sum_tentWeight [DecidableEq ι] {q : ℕ} [NeZero q] (y : ι → ℝ) :
    ∑ z : ι → ZMod q, tentWeight q z y = 1 := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  simp_rw [tentWeight_eq_prod hq]
  calc ∑ z : ι → ZMod q, ∏ ν, ∑' m : ℤ, tentProfile (y ν - ((z ν).val + 1 / 2) - q * m)
      = ∏ ν, ∑ a : ZMod q, ∑' m : ℤ, tentProfile (y ν - (a.val + 1 / 2) - q * m) :=
        (Fintype.prod_sum fun ν (a : ZMod q) ↦
          ∑' m : ℤ, tentProfile (y ν - (a.val + 1 / 2) - q * m)).symm
    _ = 1 := Finset.prod_eq_one fun ν _ ↦
        (Finset.sum_congr rfl fun a _ ↦ tsum_congr fun m ↦ congrArg tentProfile (by ring)).trans
          (sum_tsum_tentProfile_sub (q := q) (y ν - 1 / 2))

/-- **The tents take values in `[0, 1]`** (II-20-13). -/
theorem tentWeight_le_one {q : ℕ} [NeZero q] (z : ι → ZMod q) (y : ι → ℝ) :
    tentWeight q z y ≤ 1 := by
  classical
  exact (Finset.single_le_sum (f := fun z' ↦ tentWeight q z' y)
    (fun z' _ ↦ tentWeight_nonneg q z' y) (Finset.mem_univ z)).trans_eq (sum_tentWeight y)

/-- **The support of a tent**: a nonzero tent at `y` has a lift of `y` within sup distance `< 1`
of the site (II-20-13, "the support gives the strict midpoint distance"). -/
theorem exists_abs_sub_lt_one_of_tentWeight_ne_zero {q : ℕ} {z : ι → ZMod q} {y : ι → ℝ}
    (h : tentWeight q z y ≠ 0) :
    ∃ n : ι → ℤ, ∀ ν, |y ν - ((z ν).val + 1 / 2) - q * n ν| < 1 := by
  by_contra hne
  simp only [not_exists, not_forall, not_lt] at hne
  refine h (Eq.trans (tsum_congr fun n ↦ ?_) tsum_zero)
  obtain ⟨ν, hν⟩ := hne n
  exact Finset.prod_eq_zero (Finset.mem_univ ν) (tentProfile_eq_zero hν)

/-- **The periodised hat is affine along a link of a finer torus** (proof of II-20-13,
L37357–37360): for odd `L`, the link `[x, x + 1]` at spacing `L^{-r}` lies in one unit interval
of every translate of the hat, so the value at its midpoint is the mean of the end values. -/
theorem tsum_tentProfile_midpoint {L : ℕ} (hL : Odd L) (r : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (c x : ℕ) :
    ∑' m : ℤ, tentProfile (((L : ℝ) ^ r)⁻¹ * (x + 1 / 2 + 1 / 2) - (c + 1 / 2) - q * m) =
      (∑' m : ℤ, tentProfile (((L : ℝ) ^ r)⁻¹ * (x + 1 / 2) - (c + 1 / 2) - q * m) +
        ∑' m : ℤ, tentProfile (((L : ℝ) ^ r)⁻¹ * (x + 1 + 1 / 2) - (c + 1 / 2) - q * m)) / 2 := by
  obtain ⟨h, hh⟩ := hL.pow (n := r)
  have hP : (L : ℝ) ^ r = 2 * h + 1 := by exact_mod_cast hh
  have hP0 : (0 : ℝ) < 2 * h + 1 := by positivity
  have hP0' : (2 * (h : ℝ) + 1) ≠ 0 := hP0.ne'
  rw [← (summable_tentProfile_sub_mul hq _).tsum_add (summable_tentProfile_sub_mul hq _),
    ← tsum_div_const]
  refine tsum_congr fun m ↦ ?_
  have hpos : (0 : ℤ) < 2 * h + 1 := by omega
  have hk1 := Int.ediv_mul_le ((x : ℤ) - h - (2 * h + 1) * (c + q * m)) hpos.ne'
  have hk2 := Int.lt_ediv_add_one_mul_self ((x : ℤ) - h - (2 * h + 1) * (c + q * m)) hpos
  set j : ℤ := (x : ℤ) - h - (2 * h + 1) * (c + q * m) with hj
  set k : ℤ := j / (2 * h + 1) with hk
  have hjR : (j : ℝ) = x - h - (2 * h + 1) * (c + q * m) := by rw [hj]; push_cast; ring
  have ha : ((L : ℝ) ^ r)⁻¹ * (x + 1 / 2) - (c + 1 / 2) - q * m = j / (2 * h + 1) := by
    rw [hjR, hP]; field_simp; ring
  have hb : ((L : ℝ) ^ r)⁻¹ * (x + 1 + 1 / 2) - (c + 1 / 2) - q * m =
      (j + 1) / (2 * h + 1) := by
    rw [hjR, hP]; field_simp; ring
  have hmid : ((L : ℝ) ^ r)⁻¹ * (x + 1 / 2 + 1 / 2) - (c + 1 / 2) - q * m =
      ((j : ℝ) / (2 * h + 1) + (j + 1) / (2 * h + 1)) / 2 := by
    rw [hjR, hP]; field_simp; ring
  have hk1R : (k : ℝ) * (2 * h + 1) ≤ j := by exact_mod_cast hk1
  have hk2R : (j : ℝ) + 1 ≤ (k + 1) * (2 * h + 1) := by
    have : j + 1 ≤ (k + 1) * (2 * h + 1) := Int.add_one_le_iff.mpr hk2
    exact_mod_cast this
  rw [hmid, ha, hb]
  exact tentProfile_midpoint (k := k) ((le_div_iff₀ hP0).2 hk1R)
    ((div_le_iff₀ hP0).2 (by linarith)) ((le_div_iff₀ hP0).2 (by linarith))
    ((div_le_iff₀ hP0).2 hk2R)

/-- **A link across the seam**: the end `x + 1` of a link of `ℤ/(q L^r)` at spacing `L^{-r}` reads
the periodised hat at `L^{-r} (x + 1 + ½)` (the lift through the period, II-20-13). -/
theorem tsum_tentProfile_val_add_one {L q r : ℕ} [NeZero q] (hL : L ≠ 0) (c : ℝ)
    (x : ZMod (q * L ^ r)) :
    ∑' m : ℤ, tentProfile (((L : ℝ) ^ r)⁻¹ * ((x + 1).val + 1 / 2) - c - q * m) =
      ∑' m : ℤ, tentProfile (((L : ℝ) ^ r)⁻¹ * (x.val + 1 + 1 / 2) - c - q * m) := by
  have : NeZero (q * L ^ r) := ⟨mul_ne_zero (NeZero.ne q) (pow_ne_zero r hL)⟩
  have hx := ZMod.val_lt x
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rcases lt_or_ge (x.val + 1) (q * L ^ r) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
  · have h' : x.val + 1 = q * L ^ r := le_antisymm hx hge
    rw [h', Nat.mod_self]
    have hε : ((L : ℝ) ^ r)⁻¹ * ((x.val : ℝ) + 1) = q := by
      rw [show ((x.val : ℝ) + 1) = ((q * L ^ r : ℕ) : ℝ) by exact_mod_cast h']
      have : ((L : ℝ) ^ r) ≠ 0 := pow_ne_zero r (by exact_mod_cast hL)
      push_cast
      field_simp
    refine (tsum_congr fun m ↦ congrArg tentProfile ?_).trans
      ((tsum_tentProfile_add_sub_mul q (((L : ℝ) ^ r)⁻¹ * (1 / 2) - c)).symm.trans
        (tsum_congr fun m ↦ congrArg tentProfile ?_))
    · push_cast
      ring
    · rw [show ((L : ℝ) ^ r)⁻¹ * ((x.val : ℝ) + 1 + 1 / 2) =
        ((L : ℝ) ^ r)⁻¹ * ((x.val : ℝ) + 1) + ((L : ℝ) ^ r)⁻¹ * (1 / 2) by ring, hε]
      ring

/-- Products of families agreeing off one index, where the first is the mean of the others. -/
theorem prod_eq_add_div_two_of_eq_on_ne {f g h : ι → ℝ} (μ : ι)
    (hg : ∀ ν, ν ≠ μ → g ν = f ν) (hh : ∀ ν, ν ≠ μ → h ν = f ν)
    (hμ : f μ = (g μ + h μ) / 2) : ∏ ν, f ν = (∏ ν, g ν + ∏ ν, h ν) / 2 := by
  classical
  have e1 : ∏ ν ∈ univ.erase μ, g ν = ∏ ν ∈ univ.erase μ, f ν :=
    Finset.prod_congr rfl fun ν hν ↦ hg ν (Finset.ne_of_mem_erase hν)
  have e2 : ∏ ν ∈ univ.erase μ, h ν = ∏ ν ∈ univ.erase μ, f ν :=
    Finset.prod_congr rfl fun ν hν ↦ hh ν (Finset.ne_of_mem_erase hν)
  rw [← Finset.mul_prod_erase univ f (mem_univ μ), ← Finset.mul_prod_erase univ g (mem_univ μ),
    ← Finset.mul_prod_erase univ h (mem_univ μ), e1, e2, hμ]
  ring

/-- **The midpoint identity** (YM3_main II-20-13, L37330–37333): for odd `L`, on every link of
the torus `r` blockings finer than that of the sites, the tent at the midpoint
`ε (x + ½ + ½ e_μ)`, `ε = L^{-r}` (the carrier's coordinates, as in `torusBarycentre`), is the
mean of the tents at the two ends `ε (x + ½)` and `ε (x + e_μ + ½)`. -/
theorem tentWeight_midpoint [DecidableEq ι] {L : ℕ} (hL : Odd L) {q r : ℕ} [NeZero q]
    (z : ι → ZMod q) (l : LatticeLink (ι → ZMod (q * L ^ r)) ι) :
    tentWeight q z (fun ν ↦ ((L : ℝ) ^ r)⁻¹ *
        ((l.site ν).val + 1 / 2 + (Pi.single l.dir (1 / 2 : ℝ) : ι → ℝ) ν)) =
      (tentWeight q z (fun ν ↦ ((L : ℝ) ^ r)⁻¹ * ((l.site ν).val + 1 / 2)) +
        tentWeight q z (fun ν ↦ ((L : ℝ) ^ r)⁻¹ *
          (((l.site + (Pi.single l.dir 1 : ι → ZMod (q * L ^ r))) ν).val + 1 / 2))) / 2 := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  rw [tentWeight_eq_prod hq, tentWeight_eq_prod hq, tentWeight_eq_prod hq]
  refine prod_eq_add_div_two_of_eq_on_ne l.dir (fun ν hν ↦ ?_) (fun ν hν ↦ ?_) ?_
  · simp only [Pi.single_eq_of_ne hν, add_zero]
  · simp only [Pi.single_eq_of_ne hν, Pi.add_apply, add_zero]
  · simp only [Pi.single_eq_same, Pi.add_apply]
    rw [tsum_tentProfile_val_add_one hL.pos.ne']
    exact tsum_tentProfile_midpoint hL r hq _ _

/-! ### The bond sum -/

theorem tentProfile_neg (u : ℝ) : tentProfile (-u) = tentProfile u := by
  rw [tentProfile, tentProfile, abs_neg]

/-- **Sums over `ℤ` by residues**: for a summable `F : ℤ → ℝ` and `n ≥ 1`,
`∑_s F s = ∑_{a ∈ ℤ/n} ∑_m F (a + n m)`. -/
theorem tsum_int_eq_sum_zmod {n : ℕ} [NeZero n] {F : ℤ → ℝ} (hF : Summable F) :
    ∑' s : ℤ, F s = ∑ a : ZMod n, ∑' m : ℤ, F (a.val + n * m) := by
  have hS : Summable fun p : ℤ × Fin n ↦ F ((Int.divModEquiv n).symm p) :=
    (Equiv.summable_iff (Int.divModEquiv n).symm).2 hF
  have hslice (c : Fin n) : Summable fun b : ℤ ↦ F ((Int.divModEquiv n).symm (b, c)) :=
    hF.comp_injective ((Int.divModEquiv n).symm.injective.comp (Prod.mk_left_injective c))
  rw [← (Int.divModEquiv n).symm.tsum_eq, hS.tsum_prod' fun _ ↦ Summable.of_finite]
  simp only [tsum_fintype]
  rw [Summable.tsum_finsetSum fun c _ ↦ hslice c]
  refine ((sum_zmod_val_eq_sum_fin (fun k ↦ ∑' m : ℤ, F (k + n * m))).trans ?_).symm
  refine Finset.sum_congr rfl fun c _ ↦ tsum_congr fun b ↦ ?_
  simp only [Int.divModEquiv_symm_apply]
  congr 1
  ring

theorem summable_tentProfile_add_div {N : ℕ} [NeZero N] (c : ℝ) :
    Summable fun s : ℤ ↦ tentProfile ((s + c) / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine summable_of_ne_finset_zero (s := Icc (-((N : ℤ) + ⌈|c|⌉)) ((N : ℤ) + ⌈|c|⌉))
    fun s hs ↦ ?_
  by_contra h
  obtain ⟨hl, hr⟩ := abs_lt.mp (abs_lt_one_of_tentProfile_ne_zero h)
  rw [lt_div_iff₀ hN] at hl
  rw [div_lt_iff₀ hN] at hr
  apply hs
  have hc1 := le_abs_self c
  have hc2 := neg_abs_le c
  have hc3 := Int.le_ceil |c|
  rw [mem_Icc]
  constructor
  · have : ((-((N : ℤ) + ⌈|c|⌉) : ℤ) : ℝ) ≤ s := by push_cast; linarith
    exact_mod_cast this
  · have : (s : ℝ) ≤ (((N : ℤ) + ⌈|c|⌉ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- **The hat at scale `N` sums to `N`** over the integers, at every shift `c` (proof of II-20-13,
L37370–37373: `∑_n ĥ₁(n/N) = ∑_n ĥ₁((n + ½)/N) = N`). -/
theorem tsum_tentProfile_add_div {N : ℕ} [NeZero N] (c : ℝ) :
    ∑' s : ℤ, tentProfile ((s + c) / N) = N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [tsum_int_eq_sum_zmod (n := N) (summable_tentProfile_add_div c)]
  have h1 : ∀ a : ZMod N,
      ∑' m : ℤ, tentProfile (((((a.val : ℤ) + (N : ℤ) * m : ℤ) : ℝ) + c) / N) = 1 := by
    intro a
    rw [← tsum_tentProfile_sub_intCast (-((a.val + c) / N))]
    refine tsum_congr fun m ↦ ?_
    rw [← tentProfile_neg]
    congr 1
    push_cast
    field_simp
    ring
  refine (Finset.sum_congr rfl fun a _ ↦ h1 a).trans ?_
  simp

/-- **The tents read on a finer torus sum to its blocking factor**: on `ℤ/(q L)` at spacing
`L⁻¹`, `∑_a ∑_m ĥ₁(L⁻¹ (a + ½ + s) - w - q m) = L` for all real `s`, `w`. -/
theorem sum_tsum_tentProfile_fine {q L : ℕ} [NeZero q] [NeZero L] (s w : ℝ) :
    ∑ a : ZMod (q * L), ∑' m : ℤ, tentProfile ((L : ℝ)⁻¹ * (a.val + 1 / 2 + s) - w - q * m) =
      L := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have : NeZero (q * L) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne L)⟩
  have hF : Summable fun n : ℤ ↦ tentProfile ((L : ℝ)⁻¹ * (n + 1 / 2 + s) - w) :=
    (summable_tentProfile_add_div (N := L) (1 / 2 + s - L * w)).congr fun n ↦
      congrArg tentProfile (by field_simp; ring)
  calc ∑ a : ZMod (q * L), ∑' m : ℤ, tentProfile ((L : ℝ)⁻¹ * (a.val + 1 / 2 + s) - w - q * m)
      = ∑ a : ZMod (q * L), ∑' m : ℤ, tentProfile ((L : ℝ)⁻¹ *
          ((((a.val : ℤ) + ((q * L : ℕ) : ℤ) * m : ℤ) : ℝ) + 1 / 2 + s) - w) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← (Equiv.neg ℤ).tsum_eq]
        refine tsum_congr fun m ↦ congrArg tentProfile ?_
        simp only [Equiv.neg_apply]
        push_cast
        field_simp
        ring
    _ = ∑' n : ℤ, tentProfile ((L : ℝ)⁻¹ * (n + 1 / 2 + s) - w) :=
        (tsum_int_eq_sum_zmod hF).symm
    _ = ∑' n : ℤ, tentProfile ((n + (1 / 2 + s - L * w)) / L) :=
        tsum_congr fun n ↦ congrArg tentProfile (by field_simp; ring)
    _ = L := tsum_tentProfile_add_div _

/-- **The bond sum** (YM3_main II-20-13, L37336–37339): at step `k + 1`, in level-`(k + 1)`
units, the tent of a site summed over the midpoints of all positive links of the level-`k` torus
(spacing `L⁻¹`) is `d L^d`, `d = #ι`: the source's `3L³` at `ι = Fin 3`. -/
theorem sum_tentWeight_midpoint [DecidableEq ι] {q L : ℕ} [NeZero q] [NeZero L]
    (z : ι → ZMod q) :
    ∑ l : LatticeLink (ι → ZMod (q * L)) ι, tentWeight q z (fun ν ↦ (L : ℝ)⁻¹ *
        ((l.site ν).val + 1 / 2 + (Pi.single l.dir (1 / 2 : ℝ) : ι → ℝ) ν)) =
      Fintype.card ι * (L : ℝ) ^ Fintype.card ι := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have : NeZero (q * L) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne L)⟩
  have key (μ : ι) : ∑ x : ι → ZMod (q * L), tentWeight q z (fun ν ↦ (L : ℝ)⁻¹ *
      ((x ν).val + 1 / 2 + (Pi.single μ (1 / 2 : ℝ) : ι → ℝ) ν)) =
        (L : ℝ) ^ Fintype.card ι := by
    simp_rw [tentWeight_eq_prod hq]
    refine ((Fintype.prod_sum fun ν (a : ZMod (q * L)) ↦ ∑' m : ℤ, tentProfile ((L : ℝ)⁻¹ *
      (a.val + 1 / 2 + (Pi.single μ (1 / 2 : ℝ) : ι → ℝ) ν) - ((z ν).val + 1 / 2) - q * m)
      ).symm.trans ((Finset.prod_congr rfl fun ν _ ↦ sum_tsum_tentProfile_fine (q := q) (L := L)
        ((Pi.single μ (1 / 2 : ℝ) : ι → ℝ) ν) ((z ν).val + 1 / 2)).trans ?_))
    simp
  calc ∑ l : LatticeLink (ι → ZMod (q * L)) ι, tentWeight q z (fun ν ↦ (L : ℝ)⁻¹ *
        ((l.site ν).val + 1 / 2 + (Pi.single l.dir (1 / 2 : ℝ) : ι → ℝ) ν))
      = ∑ p : (ι → ZMod (q * L)) × ι, tentWeight q z (fun ν ↦ (L : ℝ)⁻¹ *
          ((p.1 ν).val + 1 / 2 + (Pi.single p.2 (1 / 2 : ℝ) : ι → ℝ) ν)) :=
        Fintype.sum_equiv LatticeLink.equivProd _ _ fun _ ↦ rfl
    _ = ∑ μ : ι, ∑ x : ι → ZMod (q * L), tentWeight q z (fun ν ↦ (L : ℝ)⁻¹ *
          ((x ν).val + 1 / 2 + (Pi.single μ (1 / 2 : ℝ) : ι → ℝ) ν)) :=
        Fintype.sum_prod_type_right _
    _ = ∑ _μ : ι, (L : ℝ) ^ Fintype.card ι := Finset.sum_congr rfl fun μ _ ↦ key μ
    _ = Fintype.card ι * (L : ℝ) ^ Fintype.card ι := by simp

/-! ### Covariance (II-20-13) -/

/-- An integer representative `t` of a residue `x` differs from its value by a multiple of the
period: `x.val = t - q k`. -/
theorem exists_val_eq_sub_mul {q : ℕ} [NeZero q] {x : ZMod q} {t : ℤ} (h : (t : ZMod q) = x) :
    ∃ k : ℤ, (x.val : ℤ) = t - q * k := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (x.val : ℤ) t q).1 (by
    rw [h, Int.cast_natCast, ZMod.natCast_zmod_val])
  exact ⟨k, by linarith⟩

/-- **Translation covariance** (YM3_main II-20-13, L37334): translating the site and the point by
a lattice vector `a ∈ ℤ^ι` leaves the tent unchanged, `h_{z + a}(y + a) = h_z(y)`. -/
theorem tentWeight_add_intCast {q : ℕ} [NeZero q] (z : ι → ZMod q) (y : ι → ℝ) (a : ι → ℤ) :
    tentWeight q (fun ν ↦ z ν + (a ν : ZMod q)) (fun ν ↦ y ν + a ν) = tentWeight q z y := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  rw [tentWeight_eq_prod hq, tentWeight_eq_prod hq]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  obtain ⟨k, hk⟩ := exists_val_eq_sub_mul (x := z ν + (a ν : ZMod q)) (t := (z ν).val + a ν)
    (by push_cast; rw [ZMod.natCast_zmod_val])
  have hkR : (((z ν + (a ν : ZMod q)).val : ℕ) : ℝ) = (z ν).val + a ν - q * k := by
    exact_mod_cast hk
  conv_rhs => rw [← (Equiv.subRight k).tsum_eq]
  refine tsum_congr fun m ↦ congrArg tentProfile ?_
  rw [hkR, Equiv.subRight_apply]
  push_cast
  ring

/-- **The periodised hat under a reflection**: reflecting the point `t ↦ -t` and the residue
`c ↦ -c - 1` (the site `c` sits at `c + ½`) leaves the periodised hat unchanged; the hat is
even. -/
theorem tsum_tentProfile_neg {q : ℕ} [NeZero q] (c : ZMod q) (t : ℝ) :
    ∑' m : ℤ, tentProfile (-t - ((-c - 1).val + 1 / 2) - q * m) =
      ∑' m : ℤ, tentProfile (t - (c.val + 1 / 2) - q * m) := by
  obtain ⟨k, hk⟩ := exists_val_eq_sub_mul (x := -c - 1) (t := -(c.val : ℤ) - 1)
    (by push_cast; rw [ZMod.natCast_zmod_val])
  have hkR : (((-c - 1).val : ℕ) : ℝ) = -(c.val : ℝ) - 1 - q * k := by exact_mod_cast hk
  conv_rhs => rw [← (Equiv.subLeft k).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [hkR, Equiv.subLeft_apply, ← tentProfile_neg]
  congr 1
  push_cast
  ring

/-- **Covariance under signed coordinate permutations** (YM3_main II-20-13, L37334–37335):
permuting the coordinates by `σ` and reflecting those with `s ν` (the point `y ↦ -y`, the site
`z ↦ -z - 1`, the site `z` sitting at `z + ½`) leaves the tent unchanged. -/
theorem tentWeight_signedPerm {q : ℕ} [NeZero q] (σ : Equiv.Perm ι) (s : ι → Bool)
    (z : ι → ZMod q) (y : ι → ℝ) :
    tentWeight q (fun ν ↦ if s ν then -z (σ ν) - 1 else z (σ ν))
        (fun ν ↦ if s ν then -y (σ ν) else y (σ ν)) = tentWeight q z y := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  rw [tentWeight_eq_prod hq, tentWeight_eq_prod hq,
    ← Equiv.prod_comp σ (fun μ ↦ ∑' m : ℤ, tentProfile (y μ - ((z μ).val + 1 / 2) - q * m))]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  by_cases hs : s ν
  · simp only [hs, ↓reduceIte]
    exact tsum_tentProfile_neg (z (σ ν)) (y (σ ν))
  · simp [hs]

/-! ### The plaquette sum (proof of II-20-18) -/

/-- **The plaquette sum** (proof of YM3_main II-20-18, L37426–37429): the tent of a site, summed
over the barycentres of all plaquettes of the torus `N` blockings finer (spacing `N⁻¹`; the
barycentre in the carrier's coordinates, the formula of `torusBarycentre`), is `#{μ < ν} N^d`.
At level `j`, `N = L^j` and `ι = Fin 3` this is the source's `3 L^{3j} = 3 η_j^{-3}`. -/
theorem sum_tentWeight_barycentre [LinearOrder ι] {q N : ℕ} [NeZero q] [NeZero N]
    (z : ι → ZMod q) :
    ∑ p : LatticePlaquette (ι → ZMod (q * N)) ι, tentWeight q z (fun ν ↦ (N : ℝ)⁻¹ *
        ((p.site ν).val + 1 / 2 + ((if ν = p.dir1 then 1 / 2 else 0) +
          (if ν = p.dir2 then 1 / 2 else 0)))) =
      Fintype.card {e : ι × ι // e.1 < e.2} * (N : ℝ) ^ Fintype.card ι := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have : NeZero (q * N) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne N)⟩
  have key (e : {e : ι × ι // e.1 < e.2}) : ∑ x : ι → ZMod (q * N), tentWeight q z (fun ν ↦
      (N : ℝ)⁻¹ * ((x ν).val + 1 / 2 + ((if ν = e.1.1 then 1 / 2 else 0) +
        (if ν = e.1.2 then 1 / 2 else 0)))) = (N : ℝ) ^ Fintype.card ι := by
    simp_rw [tentWeight_eq_prod hq]
    refine ((Fintype.prod_sum fun ν (a : ZMod (q * N)) ↦ ∑' m : ℤ, tentProfile ((N : ℝ)⁻¹ *
      (a.val + 1 / 2 + ((if ν = e.1.1 then 1 / 2 else 0) + (if ν = e.1.2 then 1 / 2 else 0))) -
        ((z ν).val + 1 / 2) - q * m)).symm.trans ((Finset.prod_congr rfl fun ν _ ↦
          sum_tsum_tentProfile_fine (q := q) (L := N) _ ((z ν).val + 1 / 2)).trans ?_))
    simp
  calc _ = ∑ p : (ι → ZMod (q * N)) × {e : ι × ι // e.1 < e.2}, tentWeight q z (fun ν ↦
        (N : ℝ)⁻¹ * ((p.1 ν).val + 1 / 2 + ((if ν = p.2.1.1 then 1 / 2 else 0) +
          (if ν = p.2.1.2 then 1 / 2 else 0)))) :=
        Fintype.sum_equiv LatticePlaquette.equivProd _ _ fun _ ↦ rfl
    _ = ∑ e : {e : ι × ι // e.1 < e.2}, ∑ x : ι → ZMod (q * N), tentWeight q z (fun ν ↦
          (N : ℝ)⁻¹ * ((x ν).val + 1 / 2 + ((if ν = e.1.1 then 1 / 2 else 0) +
            (if ν = e.1.2 then 1 / 2 else 0)))) :=
        Fintype.sum_prod_type_right _
    _ = ∑ _e : {e : ι × ι // e.1 < e.2}, (N : ℝ) ^ Fintype.card ι :=
        Finset.sum_congr rfl fun e _ ↦ key e
    _ = _ := by simp

end LatticeGauge
