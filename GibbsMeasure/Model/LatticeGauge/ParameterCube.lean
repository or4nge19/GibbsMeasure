/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CubePartition
public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# Parameter cubes on a torus and the cubes met by a rectilinear path

On the torus `(ℤ/n)^ι`, `n = s K`, with the cubes `s c + [0, s)^ι`, `c ∈ (ℤ/K)^ι` (corners
`cubeCorner`), the **parameter cube** of `c` is the closed cube of half-side `s` about the centre
`s c + ⌊s/2⌋` of the cube `c` (`InParamCube`; on `ℤ/sK` the centre is `torusBlockCenter s K c`,
`cubeCorner_add_eq_torusBlockCenter`): the sites within circle distance `s` of the centre in every
direction. These are the overlapping parameter cubes `π_a` (half-side `a`, centres `aℤ^d`) of the
weakened photon kernels (MBM1 §5): the carrier's cubes start at the multiples of `s`, MBM1's are
centred at them, so MBM1's centres `aℤ^d` are the carrier's cube centres (the grid of
`AffineSignedPerm.blockSymm`), and the block symmetries permute the parameter cubes.

* `card_filter_window_le`, `card_filter_window_le_nat`: on the circle, the corners within `s` of
  a window of `D + 1` consecutive sites are at most `D / s + 3` (`⌊D / s⌋ + 3`).
* `card_paramCubesMeeting_straightSegment_le`: a straight segment of `D` steps meets at most
  `3^{d-1} (D / s + 3)` parameter cubes (MBM1.tex:1119–1121: at most `9` transverse choices of
  centres along a segment, `d = 3`).
* `card_paramCubesMeeting_singleton_le`, `card_paramCubesMeeting_le`: a site lies in at most
  `3^d` parameter cubes (MBM1.tex:1117–1118: at most `27`, `d = 3`), a finite set `S` meets at
  most `#S · 3^d`.
* `rectilinearPath` (the sites of the path from `p` with offsets `w`, coordinate by coordinate in
  the order of `ι`) and `card_paramCubesMeeting_rectilinearPath_le`: it meets at most
  `3^{d-1} (∑_μ |w_μ| / s + 3 d)` parameter cubes, i.e. `O(1 + |w|₁ / s)`: the count behind the
  weakening product bound `|∏ s_a| ≤ M^{α₀ n_P} e^{α₀ n_P D log M / M}` (MBM1
  (photon-parameter-path-count), (photon-weakening-product-bound)).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge

section Circle

variable {n s K : ℕ}

/-- **Corners near a window**: the corners `c ∈ ℤ/K` within circle distance `s` of one of the
sites `x + j`, `j ≤ D`, of `ℤ/n`, `n = s K`, are at most `D / s + 3` (their multiples `s c` lie in
`[x - s, x + D + s]`, from `⌈x / s⌉ - 1` to `⌊(x + D) / s⌋ + 1`). -/
theorem card_filter_window_le [NeZero n] [NeZero K] (hn : s * K = n) (hs : 0 < s) (x : ZMod n)
    (D : ℕ) :
    ((univ.filter fun c : ZMod K ↦ ∃ j ≤ D,
      circleDist (x + (j : ZMod n) - cubeCorner s n c) ≤ s).card : ℝ) ≤ D / s + 3 := by
  have hsZ : (0 : ℤ) < s := by exact_mod_cast hs
  set q : ℤ := -(x.val : ℤ) / s
  set lo : ℤ := -q - 1
  set hi : ℤ := ((x.val : ℤ) + D) / s + 1
  have hq : -(x.val : ℤ) < (q + 1) * s := Int.lt_ediv_add_one_mul_self _ hsZ
  have hq' : q * s ≤ -(x.val : ℤ) := Int.ediv_mul_le _ hsZ.ne'
  have hsub : (univ.filter fun c : ZMod K ↦ ∃ j ≤ D,
      circleDist (x + (j : ZMod n) - cubeCorner s n c) ≤ s) ⊆
      (Icc lo hi).image (fun m : ℤ ↦ (m : ZMod K)) := by
    intro c hc
    obtain ⟨j, hj, hcj⟩ := (mem_filter.1 hc).2
    rw [mem_image]
    set v : ℤ := (x + (j : ZMod n) - cubeCorner s n c).valMinAbs
    have hv : |v| ≤ s := by
      have : (v.natAbs : ℤ) ≤ s := by exact_mod_cast hcj
      rwa [Int.natCast_natAbs] at this
    have hcast : ((v : ℤ) : ZMod n) = x + (j : ZMod n) - cubeCorner s n c := ZMod.coe_valMinAbs _
    have hlift : ((x.val + j - s * c.val - v : ℤ) : ZMod n) = 0 := by
      have hx : ((x.val : ℤ) : ZMod n) = x := by simp
      rw [show ((x.val + j - s * c.val - v : ℤ) : ZMod n) =
          ((x.val : ℤ) : ZMod n) + (j : ZMod n) - (((s * c.val : ℕ) : ℤ) : ZMod n) -
            ((v : ℤ) : ZMod n) by push_cast; ring, hx, hcast]
      simp only [cubeCorner]
      push_cast
      ring
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hlift
    set m : ℤ := c.val + K * t
    have hm : (s : ℤ) * m = x.val + j - v := by
      have hnZ : (n : ℤ) = s * K := by rw [← hn]; push_cast; ring
      rw [hnZ] at ht
      simp only [m]
      linarith
    have hjD : (j : ℤ) ≤ D := by exact_mod_cast hj
    refine ⟨m, mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · -- `s m ≥ x - s > (-q - 2) s`
      have h1 : (x.val : ℤ) - s ≤ s * m := by rw [hm]; have := (abs_le.1 hv).2; omega
      by_contra h
      have h2 : m + 2 ≤ -q := by simp only [lo] at h; omega
      have : (m + 2) * s ≤ -q * s := mul_le_mul_of_nonneg_right h2 hsZ.le
      nlinarith
    · have h1 : s * m ≤ (x.val : ℤ) + D + s := by
        rw [hm]
        have := (abs_le.1 hv).1
        omega
      have h2 : (x.val + D : ℤ) < ((x.val : ℤ) + D) / s * s + s := by
        have := Int.lt_ediv_add_one_mul_self ((x.val : ℤ) + D) hsZ
        linarith
      have h3 : m ≤ ((x.val : ℤ) + D) / s + 1 := by
        by_contra h
        push Not at h
        have : (((x.val : ℤ) + D) / s + 2) * s ≤ m * s := by nlinarith
        nlinarith
      simpa [hi] using h3
    · simp only [m]
      push_cast
      simp
  calc ((univ.filter fun c : ZMod K ↦ ∃ j ≤ D,
        circleDist (x + (j : ZMod n) - cubeCorner s n c) ≤ s).card : ℝ)
      ≤ ((Icc lo hi).image (fun m : ℤ ↦ (m : ZMod K))).card := by
        exact_mod_cast card_le_card hsub
    _ ≤ (Icc lo hi).card := by exact_mod_cast card_image_le
    _ ≤ D / s + 3 := by
        rw [Int.card_Icc]
        have hsR : (0 : ℝ) < s := by exact_mod_cast hs
        have e1 : (((x.val : ℤ) + D) / s : ℤ) * s ≤ (x.val : ℤ) + D := Int.ediv_mul_le _ hsZ.ne'
        have e2 : (x.val + D : ℤ) < ((x.val : ℤ) + D) / s * s + s := by
          have := Int.lt_ediv_add_one_mul_self ((x.val : ℤ) + D) hsZ
          linarith
        -- `⌊(x + D)/s⌋ - ⌈x/s⌉ ≤ D / s`
        have hfl : ((((x.val : ℤ) + D) / s + q : ℤ) : ℝ) ≤ D / s := by
          rw [le_div_iff₀ hsR]
          have : (((x.val : ℤ) + D) / s + q) * s ≤ D := by nlinarith
          exact_mod_cast this
        have hnn : 0 ≤ hi + 1 - lo := by
          simp only [hi, lo]
          have : -2 < ((x.val : ℤ) + D) / s + q := by
            by_contra h
            push Not at h
            have : (((x.val : ℤ) + D) / s + q) * s ≤ -2 * s :=
              mul_le_mul_of_nonneg_right h hsZ.le
            have hD0 : (0 : ℤ) ≤ D := by positivity
            nlinarith
          omega
        have hcast : (((hi + 1 - lo).toNat : ℕ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
        rw [hcast]
        simp only [hi, lo]
        push_cast at hfl ⊢
        linarith

/-- **Corners near a window**, in integers: at most `⌊D / s⌋ + 3` (`card_filter_window_le`). -/
theorem card_filter_window_le_nat [NeZero n] [NeZero K] (hn : s * K = n) (hs : 0 < s)
    (x : ZMod n) (D : ℕ) :
    #(univ.filter fun c : ZMod K ↦ ∃ j ≤ D,
      circleDist (x + (j : ZMod n) - cubeCorner s n c) ≤ s) ≤ D / s + 3 := by
  have h := card_filter_window_le hn hs x D
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hD : (D : ℝ) / s < (D / s : ℕ) + 1 := by
    rw [div_lt_iff₀ hsR]
    have : D < (D / s + 1) * s := by
      have := Nat.lt_mul_div_succ D hs
      linarith
    exact_mod_cast this
  have : ((#(univ.filter fun c : ZMod K ↦ ∃ j ≤ D,
      circleDist (x + (j : ZMod n) - cubeCorner s n c) ≤ s) : ℕ) : ℝ) < (D / s + 3 : ℕ) + 1 := by
    push_cast
    linarith
  exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)

end Circle

/-! ### Parameter cubes on the torus -/

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n s K : ℕ}

variable (s) in
/-- **The parameter cube of `c`**: the sites within circle distance `s` of the centre
`s c + ⌊s/2⌋` of the cube `c` in every direction (MBM1 §5: half-side `s`, centred at the centres
`s ℤ^d` of MBM1's cubes, which are the carrier's cube centres). -/
def InParamCube (c : ι → ZMod K) (x : ι → ZMod n) : Prop :=
  ∀ μ, circleDist (x μ - (cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n))) ≤ s

omit [Fintype ι] [DecidableEq ι] in
/-- The parameter cube about the centre is the parameter cube about the corner, translated by
`⌊s/2⌋`. -/
theorem inParamCube_iff_sub {c : ι → ZMod K} {x : ι → ZMod n} :
    InParamCube s c x ↔
      ∀ μ, circleDist (x μ - ((s / 2 : ℕ) : ZMod n) - cubeCorner s n (c μ)) ≤ s := by
  refine forall_congr' fun μ ↦ ?_
  rw [sub_sub, add_comm (cubeCorner s n (c μ))]

instance (c : ι → ZMod K) (x : ι → ZMod n) : Decidable (InParamCube s c x) := by
  unfold InParamCube; infer_instance

variable [NeZero K] in
variable (s K) in
/-- **The parameter cubes meeting a set of sites** `Cub_s(S)`. -/
noncomputable def paramCubesMeeting (S : Finset (ι → ZMod n)) : Finset (ι → ZMod K) :=
  univ.filter fun c ↦ ∃ x ∈ S, InParamCube s c x

theorem mem_paramCubesMeeting [NeZero K] {S : Finset (ι → ZMod n)} {c : ι → ZMod K} :
    c ∈ paramCubesMeeting s K S ↔ ∃ x ∈ S, InParamCube s c x := by
  simp [paramCubesMeeting]

theorem paramCubesMeeting_union [NeZero K] (S T : Finset (ι → ZMod n)) :
    paramCubesMeeting s K (S ∪ T) = paramCubesMeeting s K S ∪ paramCubesMeeting s K T := by
  ext c
  simp only [mem_paramCubesMeeting, mem_union]
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, Or.inl hx, h⟩
    · exact ⟨x, Or.inr hx, h⟩

/-- The straight segment of the sites `y + j e_μ`, `j` between `0` and `t`. -/
noncomputable def straightSegment (y : ι → ZMod n) (μ : ι) (t : ℤ) : Finset (ι → ZMod n) :=
  (Icc (min 0 t) (max 0 t)).image fun j : ℤ ↦ y + Pi.single μ (j : ZMod n)

/-- **A straight segment meets few parameter cubes**: at most `3^{d-1} (|t| / s + 3)`. -/
theorem card_paramCubesMeeting_straightSegment_le [NeZero n] [NeZero K] (hn : s * K = n)
    (hs : 0 < s) (y : ι → ZMod n) (μ : ι) (t : ℤ) :
    ((paramCubesMeeting s K (straightSegment y μ t)).card : ℝ) ≤
      3 ^ (Fintype.card ι - 1) * (|(t : ℝ)| / s + 3) := by
  -- the window of the segment along `μ`, shifted by `-⌊s/2⌋`, starts at `y μ - ⌊s/2⌋ + min 0 t`
  -- and has `|t|` steps
  set h₀ : ZMod n := ((s / 2 : ℕ) : ZMod n)
  set x₀ : ZMod n := y μ - h₀ + ((min 0 t : ℤ) : ZMod n)
  set D : ℕ := t.natAbs
  set win : ι → Finset (ZMod K) := fun ν ↦ if ν = μ then
    univ.filter (fun c ↦ ∃ j ≤ D, circleDist (x₀ + (j : ZMod n) - cubeCorner s n c) ≤ s)
    else univ.filter (fun c ↦ ∃ j ≤ (0 : ℕ),
      circleDist (y ν - h₀ + (j : ZMod n) - cubeCorner s n c) ≤ s)
  have hsub : paramCubesMeeting s K (straightSegment y μ t) ⊆ Fintype.piFinset win := by
    intro c hc
    obtain ⟨x, hx, hcx⟩ := mem_paramCubesMeeting.1 hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    rw [Fintype.mem_piFinset]
    intro ν
    simp only [win]
    split_ifs with hν
    · subst hν
      refine mem_filter.2 ⟨mem_univ _, (j - min 0 t).toNat, ?_, ?_⟩
      · have := mem_Icc.1 hj
        simp only [D]
        omega
      · have h := inParamCube_iff_sub.1 hcx ν
        simp only [Pi.add_apply, Pi.single_eq_same] at h
        have e : x₀ + (((j - min 0 t).toNat : ℕ) : ZMod n) = y ν + (j : ZMod n) - h₀ := by
          have hnn : 0 ≤ j - min 0 t := by have := mem_Icc.1 hj; omega
          simp only [x₀]
          rw [show (((j - min 0 t).toNat : ℕ) : ZMod n) = ((j - min 0 t : ℤ) : ZMod n) by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]]
          push_cast
          ring
        rw [e]
        exact h
    · refine mem_filter.2 ⟨mem_univ _, 0, le_rfl, ?_⟩
      have h := inParamCube_iff_sub.1 hcx ν
      simp only [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero] at h
      simpa using h
  have hwin : ∀ ν, ((win ν).card : ℝ) ≤ if ν = μ then |(t : ℝ)| / s + 3 else 3 := by
    intro ν
    simp only [win]
    split_ifs with hν
    · have h := card_filter_window_le hn hs x₀ D
      have hD : (D : ℝ) = |(t : ℝ)| := by
        simp only [D, Nat.cast_natAbs, Int.cast_abs]
      rwa [hD] at h
    · have h := card_filter_window_le hn hs (y ν - h₀) 0
      simpa using h
  calc ((paramCubesMeeting s K (straightSegment y μ t)).card : ℝ)
      ≤ (Fintype.piFinset win).card := by exact_mod_cast card_le_card hsub
    _ = ∏ ν, ((win ν).card : ℝ) := by rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ ν, (if ν = μ then |(t : ℝ)| / s + 3 else (3 : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun ν _ ↦ hwin ν
    _ = 3 ^ (Fintype.card ι - 1) * (|(t : ℝ)| / s + 3) := by
        rw [← mul_prod_erase univ _ (mem_univ μ),
          prod_congr rfl (g := fun _ ↦ (3 : ℝ)) fun ν hν ↦ by simp [ne_of_mem_erase hν],
          prod_const, card_erase_of_mem (mem_univ μ), card_univ, mul_comm]
        simp

theorem paramCubesMeeting_biUnion [NeZero K] {α : Type*} (t : Finset α)
    (S : α → Finset (ι → ZMod n)) :
    paramCubesMeeting s K (t.biUnion S) = t.biUnion fun a ↦ paramCubesMeeting s K (S a) := by
  ext c
  simp only [mem_paramCubesMeeting, mem_biUnion]
  constructor
  · rintro ⟨x, ⟨a, ha, hx⟩, h⟩
    exact ⟨a, ha, x, hx, h⟩
  · rintro ⟨a, ha, x, hx, h⟩
    exact ⟨x, ⟨a, ha, hx⟩, h⟩

theorem paramCubesMeeting_mono [NeZero K] {S T : Finset (ι → ZMod n)} (h : S ⊆ T) :
    paramCubesMeeting s K S ⊆ paramCubesMeeting s K T := fun c hc ↦ by
  obtain ⟨x, hx, hcx⟩ := mem_paramCubesMeeting.1 hc
  exact mem_paramCubesMeeting.2 ⟨x, h hx, hcx⟩

/-- **A site lies in at most `3^d` parameter cubes.** -/
theorem card_paramCubesMeeting_singleton_le [NeZero n] [NeZero K] (hn : s * K = n) (hs : 0 < s)
    (x : ι → ZMod n) : #(paramCubesMeeting s K {x}) ≤ 3 ^ Fintype.card ι := by
  set t : ι → Finset (ZMod K) := fun μ ↦ univ.filter fun c : ZMod K ↦
    circleDist (x μ - ((s / 2 : ℕ) : ZMod n) - cubeCorner s n c) ≤ s
  have hsub : paramCubesMeeting s K {x} ⊆ Fintype.piFinset t := by
    intro c hc
    obtain ⟨y, hy, hcy⟩ := mem_paramCubesMeeting.1 hc
    rw [mem_singleton] at hy
    subst hy
    rw [Fintype.mem_piFinset]
    intro μ
    simp only [t, mem_filter, mem_univ, true_and]
    exact inParamCube_iff_sub.1 hcy μ
  have ht : ∀ μ, #(t μ) ≤ 3 := fun μ ↦ by
    have h := card_filter_window_le hn hs (x μ - ((s / 2 : ℕ) : ZMod n)) 0
    have h' : (#(t μ) : ℝ) ≤ 3 := by simpa using h
    exact_mod_cast h'
  calc #(paramCubesMeeting s K {x}) ≤ #(Fintype.piFinset t) := card_le_card hsub
    _ = ∏ μ, #(t μ) := Fintype.card_piFinset t
    _ ≤ ∏ _μ : ι, 3 := prod_le_prod fun μ _ ↦ ht μ
    _ = 3 ^ Fintype.card ι := by rw [prod_const, card_univ]

/-- **A finite set of sites meets at most `3^d` parameter cubes per site.** -/
theorem card_paramCubesMeeting_le [NeZero n] [NeZero K] (hn : s * K = n) (hs : 0 < s)
    (S : Finset (ι → ZMod n)) : #(paramCubesMeeting s K S) ≤ #S * 3 ^ Fintype.card ι := by
  conv_lhs => rw [← biUnion_singleton_eq_self (s := S)]
  rw [paramCubesMeeting_biUnion]
  refine card_biUnion_le.trans ?_
  calc ∑ x ∈ S, #(paramCubesMeeting s K {x}) ≤ ∑ _x ∈ S, 3 ^ Fintype.card ι :=
        sum_le_sum fun x _ ↦ card_paramCubesMeeting_singleton_le hn hs x
    _ = #S * 3 ^ Fintype.card ι := by rw [sum_const, smul_eq_mul]

variable [LinearOrder ι]

/-- The corner `p + ∑_{ν < μ} w_ν e_ν` of the rectilinear path before its segment along `μ`. -/
noncomputable def pathCorner (p : ι → ZMod n) (w : ι → ℤ) (μ : ι) : ι → ZMod n :=
  p + fun ν ↦ if ν < μ then (w ν : ZMod n) else 0

/-- **The rectilinear path** from `p` with integer offsets `w`, coordinate by coordinate in the
order of `ι`: the union of the straight segments from `pathCorner p w μ` along `μ` by `w μ`. -/
noncomputable def rectilinearPath (p : ι → ZMod n) (w : ι → ℤ) : Finset (ι → ZMod n) :=
  univ.biUnion fun μ ↦ straightSegment (pathCorner p w μ) μ (w μ)

/-- **A rectilinear path meets few parameter cubes**: at most
`3^{d-1} (∑_μ |w_μ| / s + 3 d)`. -/
theorem card_paramCubesMeeting_rectilinearPath_le [NeZero n] [NeZero K] (hn : s * K = n)
    (hs : 0 < s) (p : ι → ZMod n) (w : ι → ℤ) :
    ((paramCubesMeeting s K (rectilinearPath p w)).card : ℝ) ≤
      3 ^ (Fintype.card ι - 1) * ((∑ μ, |(w μ : ℝ)|) / s + 3 * Fintype.card ι) := by
  rw [rectilinearPath, paramCubesMeeting_biUnion]
  calc ((univ.biUnion fun μ ↦
        paramCubesMeeting s K (straightSegment (pathCorner p w μ) μ (w μ))).card : ℝ)
      ≤ ∑ μ, ((paramCubesMeeting s K (straightSegment (pathCorner p w μ) μ (w μ))).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ μ, 3 ^ (Fintype.card ι - 1) * (|(w μ : ℝ)| / s + 3) :=
        sum_le_sum fun μ _ ↦ card_paramCubesMeeting_straightSegment_le hn hs _ μ _
    _ = 3 ^ (Fintype.card ι - 1) * ((∑ μ, |(w μ : ℝ)|) / s + 3 * Fintype.card ι) := by
        rw [← mul_sum, sum_add_distrib, sum_div, sum_const, card_univ, nsmul_eq_mul]
        ring

omit [DecidableEq ι] [LinearOrder ι] in
/-- The offsets `(p' - p).valMinAbs` of the shortest path between two sites sum to their torus
distance. -/
theorem sum_abs_valMinAbs_eq_torusDist (p p' : ι → ZMod n) :
    ∑ μ, |(((p' μ - p μ).valMinAbs : ℤ) : ℝ)| = torusDist p' p := by
  rw [torusDist]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [Nat.cast_natAbs, Int.cast_abs]

end Torus

end LatticeGauge
