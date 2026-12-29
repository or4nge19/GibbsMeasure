/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.GaussianCoefficients
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The clearance neighbourhood on the continuum torus

YM3_main.tex (upstream `5d883a6`), L38436–38437: "For a level-`k` bond `b`, let `S_N(b)` be the
union of the coarse cubes at sup distance less than `r_N` from its segment." The carrier's
`normalizerNeighbourhood` (Normalizer) takes the coarse cubes containing a level-`k` site within
lattice sup distance `r_N` of an end point of `b`. This file proves that the two agree for
`r_N ≥ 1`, on the continuum torus `(ℝ/Tℤ)^ι` (Mathlib's `AddCircle`, with the sup metric of the
product), `T` the side of the level-`k` torus in level-`k` units.

* `bondSegment T b`: the segment of the bond `b`, from the point `x + (1/2, …, 1/2)` of its start
  `x` to that of its end (the centred convention of the carrier: a site is the centre of its unit
  cell, so the cubes of side `s` with corners on the multiples of `s` contain exactly the sites of
  their `cubeIndex`).
* `closedCube T s q`: the closed cube `∏_ν [s q_ν, s q_ν + s]` of side `s` with label `q`.
  Witnesses: `start_mem_bondSegment`, `corner_mem_closedCube`.
* `exists_mem_Icc_norm_lt_of_natAbs_valMinAbs_le`, `exists_natAbs_valMinAbs_lt_of_norm_lt`: one
  coordinate. A site `y` of the block `[a, a + w)` within periodic lattice distance `r ≥ 1` of `e`
  gives a point `t` of `[a, a + w]` at circle distance `< r` from `e + 1/2` (move `y + 1/2` by
  `1/2` towards `e`); conversely a point at circle distance `< ρ` from a point within `θ` of
  `E + 1/2` gives a site of the block within periodic lattice distance `< ρ + θ + 1/2` of `E`.
* `exists_torusSupDist_le_iff_exists_dist_lt`, `mem_bondCubeNeighbourhood_iff_exists_dist_lt`:
  the same for `bondCubeNeighbourhood` (GaussianCoefficients) on any torus `(ℤ/T)^ι` tiled by cubes
  of side `s` (`T = C s`); `mem_grainNeighbourhood_iff_exists_dist_lt`: the grain neighbourhood
  `S₀(b) = {σ : dist_∞(b, σ) < r}` (L37670) at the grain cubes.
* `mem_normalizerNeighbourhood_iff_exists_dist_lt`: **the reading R4-1 as a theorem**: for
  `r ≥ 1` and coarse cubes of side `L M` tiling the level-`k` torus, `q ∈ S_N(b)` (the carrier's
  set) iff the closed cube `q` is at sup distance less than `r` from the segment of `b`. The sup
  distance of two products is the largest coordinate distance; the minimum over the two end points
  commutes with the maximum over the transverse coordinates because they share them.
-/

@[expose] public section

namespace LatticeGauge.LargeField

/-! ### The segment of a bond and the closed cubes -/

section Geometry

variable {ι : Type*} [DecidableEq ι]

variable (T : ℕ) in
/-- **The segment of a bond** `b = ⟨x, μ⟩` of `(ℤ/T)^ι` on the continuum torus `(ℝ/Tℤ)^ι`
(L38436–38437): the points `x + (1/2, …, 1/2) + τ e_μ`, `0 ≤ τ ≤ 1`. -/
def bondSegment (b : LatticeLink (ι → ZMod T) ι) : Set (ι → AddCircle (T : ℝ)) :=
  {p | ∃ τ ∈ Set.Icc (0 : ℝ) 1, p = fun ν ↦
    (((((b.site ν).val : ℝ) + 1 / 2 + if ν = b.dir then τ else 0) : ℝ) : AddCircle (T : ℝ))}

variable (T : ℕ) in
/-- **The closed cube of side `s` with label `q`** on the continuum torus `(ℝ/Tℤ)^ι`:
`∏_ν [s q_ν, s q_ν + s]` (corners on the multiples of `s`). -/
def closedCube (s : ℕ) {C : ℕ} (q : ι → ZMod C) : Set (ι → AddCircle (T : ℝ)) :=
  {p | ∃ t : ι → ℝ, (∀ ν, t ν ∈ Set.Icc ((s * (q ν).val : ℕ) : ℝ) ((s * (q ν).val + s : ℕ) : ℝ)) ∧
    p = fun ν ↦ ((t ν : ℝ) : AddCircle (T : ℝ))}

/-- **Witness**: the point of the start of `b` lies on its segment. -/
theorem start_mem_bondSegment (T : ℕ) (b : LatticeLink (ι → ZMod T) ι) :
    (fun ν ↦ ((((b.site ν).val : ℝ) + 1 / 2 : ℝ) : AddCircle (T : ℝ))) ∈ bondSegment T b :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, funext fun ν ↦ by rw [ite_self, add_zero]⟩

omit [DecidableEq ι] in
/-- **Witness**: the lower corner of a closed cube lies in it. -/
theorem corner_mem_closedCube (T s : ℕ) {C : ℕ} (q : ι → ZMod C) :
    (fun ν ↦ ((((s * (q ν).val : ℕ) : ℝ)) : AddCircle (T : ℝ))) ∈ closedCube T s q :=
  ⟨fun ν ↦ ((s * (q ν).val : ℕ) : ℝ), fun ν ↦ ⟨le_rfl,
    Nat.cast_le.2 (Nat.le_add_right (s * (q ν).val) s)⟩, rfl⟩

end Geometry

/-! ### One coordinate -/

section Coordinate

variable {T : ℕ} [NeZero T]

omit [NeZero T] in
/-- Integers congruent modulo `T` give the same point of `ℝ/Tℤ`. -/
theorem coe_intCast_add_eq_of_intCast_eq {a b : ℤ} (h : (a : ZMod T) = b) (c : ℝ) :
    ((((a : ℝ) + c) : ℝ) : AddCircle (T : ℝ)) = ((((b : ℝ) + c) : ℝ) : AddCircle (T : ℝ)) := by
  have hd : (T : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
    rw [Int.cast_sub, h, sub_self])
  obtain ⟨n, hn⟩ := hd
  have hR : (a : ℝ) - b = T * n := by exact_mod_cast hn
  have e : (a : ℝ) + c = ((b : ℝ) + c) + n • (T : ℝ) := by
    rw [zsmul_eq_mul]
    linarith
  rw [e, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- **A site near `e` gives a point of its block near `e + 1/2`**: if `y` lies in the block
`[a, a + w)` and its periodic lattice distance from `e` is at most `r ≥ 1`, some `t ∈ [a, a + w]`
is at circle distance `< r` from `e + 1/2` (`t = y + 1/2` moved by `1/2` towards `e`). -/
theorem exists_mem_Icc_norm_lt_of_natAbs_valMinAbs_le {a w : ℕ} {y e : ZMod T}
    (hy1 : a ≤ y.val) (hy2 : y.val < a + w) {r : ℝ} (hr : 1 ≤ r)
    (hye : ((y - e).valMinAbs.natAbs : ℝ) ≤ r) :
    ∃ t ∈ Set.Icc (a : ℝ) (a + w),
      ‖((((e.val : ℝ) + 1 / 2) - t : ℝ) : AddCircle (T : ℝ))‖ < r := by
  -- the circle norm is at most the absolute value of a representative (lgt stages this as
  -- `AddCircle.norm_coe_le_abs`, ToMathlib AddCircleChord; not in the carrier's closure)
  have norm_coe_le_abs (x : ℝ) : ‖(x : AddCircle (T : ℝ))‖ ≤ |x| :=
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (T : ℝ)) (m := x)).trans_eq
      (Real.norm_eq_abs x)
  set δ := (e - y).valMinAbs with hδ
  have hδabs : (δ.natAbs : ℝ) ≤ r := by
    rw [hδ, ← neg_sub, ZMod.natAbs_valMinAbs_neg]
    exact hye
  have hδR : |(δ : ℝ)| ≤ r := by
    rwa [Nat.cast_natAbs, Int.cast_abs] at hδabs
  have hcast : ((((e.val : ℤ) - y.val : ℤ)) : ZMod T) = (δ : ZMod T) := by
    rw [hδ, ZMod.coe_valMinAbs]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hpt (t : ℝ) : ((((e.val : ℝ) + 1 / 2) - t : ℝ) : AddCircle (T : ℝ)) =
      ((((δ : ℝ) + ((y.val : ℝ) + 1 / 2 - t)) : ℝ) : AddCircle (T : ℝ)) := by
    have h := coe_intCast_add_eq_of_intCast_eq (T := T) hcast ((y.val : ℝ) + 1 / 2 - t)
    convert h using 2
    push_cast
    ring
  have hy1' : (a : ℝ) ≤ y.val := by exact_mod_cast hy1
  have hy2' : (y.val : ℝ) + 1 ≤ a + w := by exact_mod_cast hy2
  rcases lt_trichotomy δ 0 with hneg | hzero | hpos
  · refine ⟨y.val, ⟨hy1', by linarith⟩, ?_⟩
    rw [hpt]
    refine (norm_coe_le_abs _).trans_lt ?_
    have hδ1 : (δ : ℝ) ≤ -1 := by exact_mod_cast (show δ ≤ -1 by omega)
    have hab : |(δ : ℝ)| = -δ := abs_of_neg (by linarith)
    rw [show (δ : ℝ) + ((y.val : ℝ) + 1 / 2 - y.val) = δ + 1 / 2 by ring,
      abs_of_neg (by linarith)]
    linarith
  · refine ⟨y.val + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hpt, hzero]
    refine (norm_coe_le_abs _).trans_lt ?_
    rw [show ((0 : ℤ) : ℝ) + ((y.val : ℝ) + 1 / 2 - (y.val + 1 / 2)) = 0 by push_cast; ring,
      abs_zero]
    linarith
  · refine ⟨y.val + 1, ⟨by linarith, hy2'⟩, ?_⟩
    rw [hpt]
    refine (norm_coe_le_abs _).trans_lt ?_
    have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast (show 1 ≤ δ by omega)
    have hab : |(δ : ℝ)| = δ := abs_of_pos (by linarith)
    rw [show (δ : ℝ) + ((y.val : ℝ) + 1 / 2 - (y.val + 1)) = δ - 1 / 2 by ring,
      abs_of_pos (by linarith)]
    linarith

/-- **A point near the block gives a site of the block near `E`**: if `t ∈ [a, a + w]`
(`0 < w`, `a + w ≤ T`) is at circle distance `< ρ` from `p` and `|p - (E + 1/2)| ≤ θ` for an
integer `E`, some site `y` of the block `[a, a + w)` has periodic lattice distance
`< ρ + θ + 1/2` from `E` (`y` the integer part of `t`, within `1/2` of `t - 1/2`). -/
theorem exists_natAbs_valMinAbs_lt_of_norm_lt {a w : ℕ} (hw : 0 < w) (haw : a + w ≤ T)
    {t p ρ θ : ℝ} (ht : t ∈ Set.Icc (a : ℝ) (a + w))
    (hpt : ‖((p - t : ℝ) : AddCircle (T : ℝ))‖ < ρ) {E : ℤ} (hE : |p - ((E : ℝ) + 1 / 2)| ≤ θ) :
    ∃ y : ZMod T, a ≤ y.val ∧ y.val < a + w ∧
      ((y - (E : ZMod T)).valMinAbs.natAbs : ℝ) < ρ + θ + 1 / 2 := by
  obtain ⟨ht1, ht2⟩ := ht
  have ht0 : (0 : ℝ) ≤ t := (Nat.cast_nonneg a).trans ht1
  set yi : ℕ := min ⌊t⌋₊ (a + w - 1) with hyi
  have hfl : a ≤ ⌊t⌋₊ := Nat.le_floor ht1
  have hyi1 : a ≤ yi := le_min hfl (by omega)
  have hyi2 : yi < a + w := by
    have := min_le_right ⌊t⌋₊ (a + w - 1)
    omega
  have hyiT : yi < T := lt_of_lt_of_le hyi2 haw
  have hclose : |t - ((yi : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    by_cases hc : ⌊t⌋₊ ≤ a + w - 1
    · have e : yi = ⌊t⌋₊ := min_eq_left hc
      rw [e]
      have h1 := Nat.floor_le ht0
      have h2 := Nat.lt_floor_add_one t
      rw [abs_le]
      constructor <;> linarith
    · have e : yi = a + w - 1 := min_eq_right (by omega)
      have h3 : ((a + w : ℕ) : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast (by omega : a + w ≤ ⌊t⌋₊)
      have h4 := Nat.floor_le ht0
      rw [e, Nat.cast_sub (by omega)]
      push_cast at h3 ⊢
      rw [abs_le]
      constructor <;> linarith
  set m := round ((T : ℝ)⁻¹ * (p - t)) with hm
  have hpt' : |p - t - m * T| < ρ := by
    rw [AddCircle.norm_eq] at hpt
    exact hpt
  refine ⟨(yi : ZMod T), ?_, ?_, ?_⟩
  · rw [ZMod.val_cast_of_lt hyiT]
    exact hyi1
  · rw [ZMod.val_cast_of_lt hyiT]
    exact hyi2
  · set z : ℤ := (yi : ℤ) - E + m * T with hz
    have hzc : ((z : ℤ) : ZMod T) = (yi : ZMod T) - (E : ZMod T) := by
      rw [hz]
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero]
    have h1 := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hzc
    have h2 : |(z : ℝ)| < ρ + θ + 1 / 2 := by
      have e : (z : ℝ) = (((yi : ℝ) + 1 / 2) - t) + (t - p + m * T) +
          (p - ((E : ℝ) + 1 / 2)) := by
        rw [hz]
        push_cast
        ring
      rw [e]
      have h3 : |t - p + m * T| < ρ := by
        rw [show t - p + m * T = -(p - t - m * T) by ring, abs_neg]
        exact hpt'
      have h4 : |((yi : ℝ) + 1 / 2) - t| ≤ 1 / 2 := by rwa [abs_sub_comm]
      calc |(((yi : ℝ) + 1 / 2) - t) + (t - p + m * T) + (p - ((E : ℝ) + 1 / 2))|
          ≤ |((yi : ℝ) + 1 / 2) - t| + |t - p + m * T| + |p - ((E : ℝ) + 1 / 2)| :=
            abs_add_three _ _ _
        _ < 1 / 2 + ρ + θ := by linarith
        _ = ρ + θ + 1 / 2 := by ring
    calc (((yi : ZMod T) - (E : ZMod T)).valMinAbs.natAbs : ℝ) ≤ (z.natAbs : ℝ) := by
          exact_mod_cast h1
      _ = |(z : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      _ < ρ + θ + 1 / 2 := h2

/-- **The blocks of a tiling**: for `T = C s`, `s > 0`, a site `y` of `ℤ/T` lies in the block `q`
(`⌊y/s⌋ = q` in `ℤ/C`) iff `s q ≤ y < s q + s`. -/
theorem natCast_val_div_eq_iff {C s : ℕ} (hT : T = C * s) (hs : 0 < s) (y : ZMod T)
    (qv : ZMod C) :
    (((y.val / s : ℕ)) : ZMod C) = qv ↔ s * qv.val ≤ y.val ∧ y.val < s * qv.val + s := by
  have hC : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h | h
    · exact absurd (hT.trans (by rw [h, zero_mul])) (NeZero.ne T)
    · exact h
  have : NeZero C := ⟨hC.ne'⟩
  have hyC : y.val / s < C := by
    rw [Nat.div_lt_iff_lt_mul hs, ← hT]
    exact y.val_lt
  constructor
  · intro h
    have hv : y.val / s = qv.val := by
      rw [← h, ZMod.val_cast_of_lt hyC]
    constructor
    · rw [← hv, mul_comm]
      exact Nat.div_mul_le_self _ _
    · rw [← hv]
      have := Nat.lt_div_mul_add (a := y.val) hs
      linarith [mul_comm s (y.val / s)]
  · rintro ⟨h1, h2⟩
    have hv : y.val / s = qv.val :=
      Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h1) (by rw [add_mul, one_mul, mul_comm]; omega)
    rw [hv, ZMod.natCast_zmod_val]

end Coordinate

/-! ### The clearance neighbourhood -/

section Clearance

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Near an end point iff near the segment** (L38436–38437, on a torus `(ℤ/T)^ι` tiled by cubes
of side `s`, `T = C s`, for `r ≥ 1`): some site of the cube `q` is within lattice sup distance
`r` of an end point of `b` iff the closed cube `q` is at sup distance less than `r` from the
segment of `b` on `(ℝ/Tℤ)^ι`. -/
theorem exists_torusSupDist_le_iff_exists_dist_lt {T C s : ℕ} [NeZero T] (hT : T = C * s)
    {r : ℕ} (hr : 1 ≤ r) (b : LatticeLink (ι → ZMod T) ι) (q : ι → ZMod C) :
    (∃ y, (ZMod.torusSupDist y b.site ≤ r ∨
        ZMod.torusSupDist y (b.site + Pi.single b.dir 1) ≤ r) ∧ cubeIndex s C y = q) ↔
      ∃ p ∈ bondSegment T b, ∃ p' ∈ closedCube T s q, dist p p' < r := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (hT.trans (by rw [h, mul_zero])) (NeZero.ne T)
    · exact h
  have hC : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h | h
    · exact absurd (hT.trans (by rw [h, zero_mul])) (NeZero.ne T)
    · exact h
  have : NeZero C := ⟨hC.ne'⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hblk : ∀ y : ι → ZMod T, cubeIndex s C y = q ↔
      ∀ ν, s * (q ν).val ≤ (y ν).val ∧ (y ν).val < s * (q ν).val + s := by
    intro y
    rw [funext_iff]
    exact forall_congr' fun ν ↦ natCast_val_div_eq_iff hT hs (y ν) (q ν)
  have hqT : ∀ ν, s * (q ν).val + s ≤ T := by
    intro ν
    have h := (q ν).val_lt
    rw [hT]
    calc s * (q ν).val + s = ((q ν).val + 1) * s := by ring
      _ ≤ C * s := Nat.mul_le_mul_right _ h
  have hdist : ∀ (τ : ℝ) (t : ι → ℝ),
      dist (fun ν ↦ (((((b.site ν).val : ℝ) + 1 / 2 + if ν = b.dir then τ else 0) : ℝ) :
        AddCircle (T : ℝ))) (fun ν ↦ ((t ν : ℝ) : AddCircle (T : ℝ))) < r ↔
        ∀ ν, ‖((((b.site ν).val : ℝ) + 1 / 2 + (if ν = b.dir then τ else 0) - t ν : ℝ) :
          AddCircle (T : ℝ))‖ < r := by
    intro τ t
    rw [dist_pi_lt_iff hr0]
    refine forall_congr' fun ν ↦ ?_
    rw [dist_eq_norm, ← AddCircle.coe_sub]
  have hIcc : ∀ ν (t : ℝ), t ∈ Set.Icc ((s * (q ν).val : ℕ) : ℝ) ((s * (q ν).val + s : ℕ) : ℝ) ↔
      t ∈ Set.Icc ((s * (q ν).val : ℕ) : ℝ) ((s * (q ν).val : ℕ) + (s : ℕ)) := by
    intro ν t
    rw [Nat.cast_add]
  constructor
  · rintro ⟨y, hy, hyq⟩
    have hyb := (hblk y).1 hyq
    -- the end point `e` of `b` within `r` of `y`, at the parameter `τ ∈ {0, 1}`
    have key : ∀ (τ : ℝ) (e : ι → ZMod T), τ ∈ Set.Icc (0 : ℝ) 1 →
        ZMod.torusSupDist y e ≤ r →
        (∀ ν, ((((e ν).val : ℝ) + 1 / 2 : ℝ) : AddCircle (T : ℝ)) =
          ((((b.site ν).val : ℝ) + 1 / 2 + if ν = b.dir then τ else 0 : ℝ) :
            AddCircle (T : ℝ))) →
        ∃ p ∈ bondSegment T b, ∃ p' ∈ closedCube T s q, dist p p' < r := by
      intro τ e hτ hye he
      have hc : ∀ ν, ∃ t ∈ Set.Icc ((s * (q ν).val : ℕ) : ℝ) ((s * (q ν).val + s : ℕ) : ℝ),
          ‖((((e ν).val : ℝ) + 1 / 2 - t : ℝ) : AddCircle (T : ℝ))‖ < r := by
        intro ν
        obtain ⟨t, ht, htn⟩ := exists_mem_Icc_norm_lt_of_natAbs_valMinAbs_le (hyb ν).1
          (hyb ν).2 hr1 (e := e ν) (by exact_mod_cast ZMod.torusSupDist_le_iff.1 hye ν)
        exact ⟨t, (hIcc ν t).2 ht, htn⟩
      choose t ht htn using hc
      refine ⟨_, ⟨τ, hτ, rfl⟩, _, ⟨t, ht, rfl⟩, (hdist τ t).2 fun ν ↦ ?_⟩
      rw [AddCircle.coe_sub, ← he ν, ← AddCircle.coe_sub]
      exact htn ν
    rcases hy with hy | hy
    · refine key 0 b.site ⟨le_rfl, zero_le_one⟩ hy fun ν ↦ ?_
      rw [ite_self, add_zero]
    · refine key 1 (b.site + Pi.single b.dir 1) ⟨zero_le_one, le_rfl⟩ hy fun ν ↦ ?_
      have hcast : (((((b.site + Pi.single b.dir 1 : ι → ZMod T)) ν).val : ℤ) : ZMod T) =
          ((((b.site ν).val : ℤ) + if ν = b.dir then 1 else 0 : ℤ) : ZMod T) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_natCast,
          ZMod.natCast_zmod_val, Pi.add_apply, Pi.single_apply]
        split_ifs <;> simp
      have h := coe_intCast_add_eq_of_intCast_eq (T := T) hcast (1 / 2)
      rw [Int.cast_natCast] at h
      rw [h]
      congr 1
      split_ifs <;> push_cast <;> ring
  · rintro ⟨p, ⟨τ, hτ, rfl⟩, p', ⟨t, ht, rfl⟩, hd⟩
    have hn := (hdist τ t).1 hd
    -- the end point of `b` nearer to the segment point
    have key : ∀ (E : ι → ℤ), (∀ ν, |(((b.site ν).val : ℝ) + 1 / 2 +
        if ν = b.dir then τ else 0) - ((E ν : ℝ) + 1 / 2)| ≤ 1 / 2) →
        ∃ y : ι → ZMod T, ZMod.torusSupDist y (fun ν ↦ (E ν : ZMod T)) ≤ r ∧
          cubeIndex s C y = q := by
      intro E hE
      have hc : ∀ ν, ∃ y : ZMod T, s * (q ν).val ≤ y.val ∧ y.val < s * (q ν).val + s ∧
          ((y - (E ν : ZMod T)).valMinAbs.natAbs : ℝ) < r + 1 / 2 + 1 / 2 :=
        fun ν ↦ exists_natAbs_valMinAbs_lt_of_norm_lt hs (hqT ν) ((hIcc ν (t ν)).1 (ht ν))
          (hn ν) (hE ν)
      choose y hy1 hy2 hy3 using hc
      refine ⟨y, ZMod.torusSupDist_le_iff.2 fun ν ↦ ?_, (hblk y).2 fun ν ↦ ⟨hy1 ν, hy2 ν⟩⟩
      have h := hy3 ν
      have h' : ((y ν - (E ν : ZMod T)).valMinAbs.natAbs : ℝ) < ((r + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have h'' : (y ν - (E ν : ZMod T)).valMinAbs.natAbs < r + 1 := by exact_mod_cast h'
      omega
    by_cases hτ2 : τ ≤ 1 / 2
    · obtain ⟨y, hy, hyq⟩ := key (fun ν ↦ ((b.site ν).val : ℤ)) fun ν ↦ by
        split_ifs
        · rw [abs_le]
          push_cast
          constructor <;> linarith [hτ.1]
        · push_cast
          simp
      refine ⟨y, Or.inl ?_, hyq⟩
      convert hy using 2
      funext ν
      simp
    · obtain ⟨y, hy, hyq⟩ := key (fun ν ↦ ((b.site ν).val : ℤ) + if ν = b.dir then 1 else 0)
        fun ν ↦ by
          split_ifs
          · rw [abs_le]
            push_cast
            constructor <;> linarith [hτ.2]
          · push_cast
            simp
      refine ⟨y, Or.inr ?_, hyq⟩
      convert hy using 2
      funext ν
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> simp

/-- **The cubes near a bond on the continuum torus** (Divergences R4-1): for `r ≥ 1`, on a torus
`(ℤ/T)^ι` tiled by cubes of side `s` (`T = C s`), `bondCubeNeighbourhood s C r b` (the cubes of the
sites within lattice sup distance `r` of an end point of `b`) is the set of the cubes whose closed
cube is at sup distance less than `r` from the segment of `b` on `(ℝ/Tℤ)^ι`. -/
theorem mem_bondCubeNeighbourhood_iff_exists_dist_lt {T C s : ℕ} [NeZero T] (hT : T = C * s)
    {r : ℕ} (hr : 1 ≤ r) (b : LatticeLink (ι → ZMod T) ι) (q : ι → ZMod C) :
    q ∈ bondCubeNeighbourhood s C r b ↔
      ∃ p ∈ bondSegment T b, ∃ p' ∈ closedCube T s q, dist p p' < r := by
  rw [bondCubeNeighbourhood, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_torusSupDist_le_iff_exists_dist_lt hT hr b q

/-- **The clearance neighbourhood `S_N(b)` on the continuum torus** (L38436–38437, Divergences
R4-1): for `r ≥ 1` and coarse cubes of side `L M` (level-`k` units) tiling the level-`k` torus
`(ℤ/T)^ι`, the carrier's `normalizerNeighbourhood` (the coarse cubes containing a level-`k` site
within lattice sup distance `r` of an end point of `b`) is the set of the coarse cubes whose closed
cube is at sup distance less than `r` from the segment of `b`, on `(ℝ/Tℤ)^ι` (Mathlib's
`AddCircle`, sup metric of the product). -/
theorem mem_normalizerNeighbourhood_iff_exists_dist_lt {L N K M k : ℕ} [NeZero L] [NeZero N]
    (hT : towerSize L N (K - k) = cubeCount (towerSize L N K) M L (k + 1) * (L * M))
    {r : ℕ} (hr : 1 ≤ r) (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι)
    (q : Cubes ι L N K M (k + 1)) :
    q ∈ normalizerNeighbourhood L N K M k r b ↔
      ∃ p ∈ bondSegment (towerSize L N (K - k)) b,
        ∃ p' ∈ closedCube (towerSize L N (K - k)) (L * M) q, dist p p' < r := by
  rw [normalizerNeighbourhood_eq]
  exact mem_bondCubeNeighbourhood_iff_exists_dist_lt hT hr b q

/-- **The grain neighbourhood `S₀(b) = {σ : dist_∞(b, σ) < r}` on the continuum torus**
(L37670, Divergences R4-1): for the clearance `r ≥ 1` and grain cubes of side `w` (level-`k`
units) tiling the level-`k` torus, `grainNeighbourhood` is the set of the grain cubes whose closed
cube is at sup distance less than `r` from the segment of `b` on `(ℝ/Tℤ)^ι`. -/
theorem mem_grainNeighbourhood_iff_exists_dist_lt {n : Type*} (D : ConstructionData ι n)
    [NeZero D.L] (N K k : ℕ) [NeZero N]
    (hT : towerSize D.L N (K - k) = cubeCount (towerSize D.L N K) D.w D.L k * D.w)
    (hr : 1 ≤ D.gaussianClearance) (b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)
    (q : Cubes ι D.L N K D.w k) :
    q ∈ grainNeighbourhood D N K k b ↔
      ∃ p ∈ bondSegment (towerSize D.L N (K - k)) b,
        ∃ p' ∈ closedCube (towerSize D.L N (K - k)) D.w q, dist p p' < D.gaussianClearance :=
  mem_bondCubeNeighbourhood_iff_exists_dist_lt hT hr b q

end Clearance

end LatticeGauge.LargeField
