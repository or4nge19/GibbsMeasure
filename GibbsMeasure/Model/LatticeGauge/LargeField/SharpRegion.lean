/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalGaussian
public import GibbsMeasure.Model.LatticeGauge.LargeField.TentWeight

/-!
# The enlargement `b^♯` of a bond and the site assignment of bond terms

YM3_main.tex (upstream `5d883a6`), §"Enlargement and Gaussian data" (L35423–35436): at step
`t = k + 1`, in the scale of level `k`, fine cubes (of `π_k`) have side `M` and big cubes (of
`π_{k+1}`) side `L M`, with a common origin of the two partitions (L35448–35450). For a fine region
`Y`, `Y^↑` is the union of the big cubes containing a fine cube of `Y`, `Y^♯ = (Y^∼)^↑`; for a
bond, `□(b)` is the union of the fine cubes containing its endpoints (`linkCubes`) and
`b^♯ = □(b)^♯`.

* `parentCube`, `upRegion`: the big cube of a fine cube (`⌊u / L⌋`, the common corner origin of
  `childCubes`) and `Y^↑`;
* `touchRegion`: `Y^∼`, the cubes touching `Y` (one layer, `cubeNbhd 1`; L33584: "`X^{∼a}` adds
  `a` layers");
* `sharpRegion Y = (Y^∼)^↑`, `linkSharp b = □(b)^♯`;
* `bondTent z b`: the tent `h_z(b) = h_z^{(k+1)}(b)` of a site `z` of level `k + 1` at the midpoint
  of a bond `b` of level `k` (II-20-6, L37312–37324), in level-`(k + 1)` units with the carrier's
  half shift (`tentWeight`).

Proposition II-20-13 (L37326–37350), the clauses on bonds at step `k + 1`:
* `exists_abs_sub_le_of_bondTent_ne_zero` (odd `L`): `h_z(b) ≠ 0 ⇒ |b_± - z|_∞ ≤ L` in level-`k`
  units, `z` read at the centre `L z + ⌊L/2⌋` of its block (`torusBlockCenter`);
* `levelCube_mem_linkSharp_of_bondTent_ne_zero` (odd `L`, `L ≤ M`, `M ∣` the level-`(k + 1)`
  side): `h_z(b) ≠ 0 ⇒ z ∈ b^♯`;
* `sum_sum_bondTent_mul` (II-20-14): for numbers `E(X, b)` vanishing unless `b^♯ ⊆ X`,
  `∑_{z ∈ X ∩ 𝕋^{(k+1)}} ∑_b h_z(b) E(X, b) = ∑_b E(X, b)`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N K M k : ℕ}

/-! ### The enlargement of a region of fine cubes -/

variable (L N K M k) in
/-- **The parent cube** of a fine cube `u` of level `k`: the big cube `⌊u / L⌋` of level `k + 1`
containing it (L35428–35431; common corner origin of the two partitions, L35448–35450, as in
`childCubes`). -/
def parentCube (u : Cubes ι L N K M k) : Cubes ι L N K M (k + 1) :=
  fun ν ↦ (((u ν).val / L : ℕ) : ZMod _)

variable (L N K M k) in
/-- **The big cubes of a fine region** `Y^↑` (L35429–35431): the parents of its cubes. -/
def upRegion (Y : Region ι L N K M k) : Region ι L N K M (k + 1) :=
  Y.image (parentCube L N K M k)

variable (L N K M k) in
/-- **The touching enlargement** `Y^∼` of a region: the cubes touching a cube of `Y` (sup
distance at most `1` between cube labels, `cubeNbhd 1`; L33584, L37362–37364). -/
def touchRegion (Y : Region ι L N K M k) : Region ι L N K M k :=
  Y.biUnion fun q ↦ (Fintype.piFinset fun _ ↦ ({-1, 0, 1} : Finset ℤ)).image
    fun t ↦ q + fun ν ↦ ((t ν : ℤ) : ZMod _)

variable (L N K M k) in
/-- **The sharp enlargement** `Y^♯ = (Y^∼)^↑` of a fine region (L35432). -/
def sharpRegion (Y : Region ι L N K M k) : Region ι L N K M (k + 1) :=
  upRegion L N K M k (touchRegion L N K M k Y)

variable (L N K M k) in
/-- **The sharp enlargement of a bond** `b^♯ = □(b)^♯` (L35433–35436). -/
def linkSharp (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    Region ι L N K M (k + 1) :=
  sharpRegion L N K M k (linkCubes L N K M k b)

theorem mem_touchRegion_iff {Y : Region ι L N K M k} {u : Cubes ι L N K M k} :
    u ∈ touchRegion L N K M k Y ↔ u ∈ cubeNbhd 1 (Y : Set (Cubes ι L N K M k)) := by
  simp only [touchRegion, mem_biUnion, mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨q, hq, t, ht, rfl⟩
    refine ⟨-t, fun ν ↦ ?_, ?_⟩
    · have h := ht ν
      simp only [mem_insert, mem_singleton] at h
      rw [Pi.neg_apply, abs_neg, abs_le]
      push_cast
      omega
    · convert mem_coe.2 hq using 1
      ext ν
      simp
  · rintro ⟨t, ht, hu⟩
    refine ⟨_, mem_coe.1 hu, -t, fun ν ↦ ?_, ?_⟩
    · have h := abs_le.1 (ht ν)
      push_cast at h
      simp only [mem_insert, mem_singleton, Pi.neg_apply]
      omega
    · ext ν
      simp

/-- A region lies in its touching enlargement. -/
theorem subset_touchRegion (Y : Region ι L N K M k) : Y ⊆ touchRegion L N K M k Y :=
  fun _ hu ↦ mem_touchRegion_iff.2 (subset_cubeNbhd 1 _ hu)

/-! ### The tent of a site at a bond -/

variable (L N K k) in
/-- **The tent of a site at a bond** at step `k + 1` (YM3_main II-20-6, L37312–37324): the tent
`h_z = h_z^{(k+1)}` of the site `z` of level `k + 1` evaluated at the midpoint of the level-`k`
bond `b`, in level-`(k + 1)` units (spacing `L⁻¹` for `b`, the carrier's half shift as in
`tentWeight_midpoint`). The period is the level-`(k + 1)` side `towerSize L N (K - (k + 1))`, the
source's `q_{k+1} = 2L^{m+K-k-1}` at `N = 2L^m`. -/
noncomputable def bondTent (z : ι → ZMod (towerSize L N (K - (k + 1))))
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) : ℝ :=
  tentWeight (towerSize L N (K - (k + 1))) z fun ν ↦
    (L : ℝ)⁻¹ * ((b.site ν).val + 1 / 2 + (Pi.single b.dir (1 / 2 : ℝ) : ι → ℝ) ν)

theorem bondTent_nonneg (z : ι → ZMod (towerSize L N (K - (k + 1))))
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) : 0 ≤ bondTent L N K k z b :=
  tentWeight_nonneg _ _ _

/-- **The tents at a bond sum to one** over the sites of level `k + 1` (II-20-13, partition of
unity). -/
theorem sum_bondTent [NeZero (towerSize L N (K - (k + 1)))]
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    ∑ z, bondTent L N K k z b = 1 :=
  sum_tentWeight _

/-! ### The support of a bond tent (II-20-13) -/

/-- **The endpoint bound** (YM3_main II-20-13, L37334–37336, proof L37362–37366): for odd `L`, if
`h_z(b) ≠ 0` then, in level-`k` units, both endpoints `b_-` and `b_+ = b_- + e_μ` lie within sup
distance `L` of the centre `L z + ⌊L/2⌋` of the block of `z` (one lift `n` of the period
`L q_{k+1}` for both). The midpoint's varying coordinate is a half-integer, so the strict
midpoint bound gives the endpoint bound. -/
theorem exists_abs_sub_le_of_bondTent_ne_zero (hL : Odd L)
    {z : ι → ZMod (towerSize L N (K - (k + 1)))}
    {b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι} (h : bondTent L N K k z b ≠ 0) :
    ∃ n : ι → ℤ, ∀ ν,
      |((b.site ν).val : ℤ) - ((L * (z ν).val + L / 2 : ℕ) : ℤ) -
          L * towerSize L N (K - (k + 1)) * n ν| ≤ L ∧
      |((b.site ν).val : ℤ) + (if ν = b.dir then 1 else 0) - ((L * (z ν).val + L / 2 : ℕ) : ℤ) -
          L * towerSize L N (K - (k + 1)) * n ν| ≤ L := by
  obtain ⟨n, hn⟩ := exists_abs_sub_lt_one_of_tentWeight_ne_zero h
  refine ⟨n, fun ν ↦ ?_⟩
  obtain ⟨a, ha⟩ := hL
  have hL2 : L / 2 = a := by omega
  have hLR : (L : ℝ) = 2 * a + 1 := by exact_mod_cast ha
  have hL0 : (0 : ℝ) < L := by rw [hLR]; positivity
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = ((b.site ν).val : ℤ) - ((L * (z ν).val + L / 2 : ℕ) : ℤ) -
      L * towerSize L N (K - (k + 1)) * n ν := ⟨_, rfl⟩
  set s : ℝ := (Pi.single b.dir (1 / 2 : ℝ) : ι → ℝ) ν with hs
  have key : |(w : ℝ) + s| < L := by
    have e : (w : ℝ) + s = L * ((L : ℝ)⁻¹ * ((b.site ν).val + 1 / 2 + s) -
        ((z ν).val + 1 / 2) - towerSize L N (K - (k + 1)) * n ν) := by
      have hLinv : (L : ℝ) * (L : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hL0.ne'
      rw [hw, hL2]
      push_cast
      linear_combination (-(((b.site ν).val : ℝ) + 1 / 2 + s)) * hLinv + (1 / 2 : ℝ) * hLR
    rw [e, abs_mul, abs_of_pos hL0]
    exact mul_lt_of_lt_one_right hL0 (hn ν)
  by_cases hν : ν = b.dir
  · subst hν
    have hs' : s = 1 / 2 := by rw [hs, Pi.single_eq_same]
    rw [hs', abs_lt] at key
    have h1 : -(L : ℤ) - 1 < w := by
      have : (-(L : ℝ) - 1 : ℝ) < w := by linarith
      exact_mod_cast this
    have h2 : w < L := by
      have : (w : ℝ) < L := by linarith
      exact_mod_cast this
    rw [ite_eq_left rfl, ← hw]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have hs' : s = 0 := by rw [hs, Pi.single_eq_of_ne hν]
    rw [hs', add_zero] at key
    have hw' : |w| < L := by exact_mod_cast key
    rw [ite_eq_right hν, add_zero, ← hw]
    exact ⟨hw'.le, hw'.le⟩

/-- **A nonzero bond tent has its site in `b^♯`** (YM3_main II-20-13, L37337–37338, proof
L37366–37369): for odd `L`, `L ≤ M` and cubes of side `M` tiling the level-`(k + 1)` torus
(`M ∣ towerSize L N (K - (k + 1))`, `k < K`; the source's `m' < m + K - t`), `h_z(b) ≠ 0`
implies that the big cube of `z` lies in `b^♯`. The fine cube of the centre of the block of `z`
touches the fine cube of `b_-` (their sides are `M ≥ L`), and its parent is the cube of `z`. -/
theorem levelCube_mem_linkSharp_of_bondTent_ne_zero [NeZero L] [NeZero N] (hL : Odd L)
    (hLM : L ≤ M) (hk : k < K) (hM : M ∣ towerSize L N (K - (k + 1)))
    {z : ι → ZMod (towerSize L N (K - (k + 1)))}
    {b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι} (h : bondTent L N K k z b ≠ 0) :
    levelCube L N K M (k + 1) z ∈ linkSharp L N K M k b := by
  obtain ⟨n, hn⟩ := exists_abs_sub_le_of_bondTent_ne_zero hL h
  obtain ⟨c, hc⟩ := hM
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hM0 : 0 < M := hL0.trans_le hLM
  -- the cube counts of the levels `k` and `k + 1`
  have hT : towerSize L N K = L ^ (k + 1) * towerSize L N (K - (k + 1)) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have hC1 : cubeCount (towerSize L N K) M L (k + 1) = c := by
    rw [cubeCount, hT, hc, show L ^ (k + 1) * (M * c) = M * L ^ (k + 1) * c by ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hM0 (pow_pos hL0 _))]
  have hC0 : cubeCount (towerSize L N K) M L k = L * c := by
    rw [cubeCount, hT, hc, show L ^ (k + 1) * (M * c) = M * L ^ k * (L * c) by ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hM0 (pow_pos hL0 _))]
  -- the fine cube `u` of the centre of the block of `z`
  obtain ⟨ctr, hctr⟩ : ∃ ctr : ι → ℕ, ctr = fun ν ↦ L * (z ν).val + L / 2 := ⟨_, rfl⟩
  have hctrlt (ν : ι) : ctr ν < M * (L * c) := by
    have h1 : (z ν).val < M * c := hc ▸ (z ν).val_lt
    have h2 : L / 2 < L := Nat.div_lt_self hL0 one_lt_two
    calc ctr ν = L * (z ν).val + L / 2 := by rw [hctr]
      _ < L * (z ν).val + L := Nat.add_lt_add_left h2 _
      _ = L * ((z ν).val + 1) := by ring
      _ ≤ L * (M * c) := Nat.mul_le_mul_left _ h1
      _ = M * (L * c) := by ring
  let u : Cubes ι L N K M k := fun ν ↦ ((ctr ν / M : ℕ) : ZMod _)
  refine mem_image.2 ⟨u, mem_touchRegion_iff.2 ?_, ?_⟩
  · -- `u` touches the fine cube of `b_-`
    refine ⟨fun ν ↦ (((b.site ν).val / M : ℕ) : ℤ) - ((ctr ν / M : ℕ) : ℤ) -
      (cubeCount (towerSize L N K) M L k : ℤ) * n ν, fun ν ↦ ?_, ?_⟩
    · have hb := (hn ν).1
      have hctrν : ((L * (z ν).val + L / 2 : ℕ) : ℤ) = (ctr ν : ℤ) := by rw [hctr]
      rw [hctrν, hc] at hb
      have h1 := abs_ediv_sub_ediv_le hM0 (a := ((b.site ν).val : ℤ))
        (b := (ctr ν : ℤ) + M * (L * c * n ν)) (e := M) (by
          rw [show ((b.site ν).val : ℤ) - ((ctr ν : ℤ) + M * (L * c * n ν)) =
            ((b.site ν).val : ℤ) - (ctr ν : ℤ) - L * ((M * c : ℕ) : ℤ) * n ν by push_cast; ring]
          exact hb.trans (by exact_mod_cast hLM))
      have h2 : ((M + M - 1) / M : ℕ) = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [h2, Int.add_mul_ediv_left _ _ (by exact_mod_cast hM0.ne')] at h1
      simp only [hC0, Int.natCast_div]
      push_cast at h1 ⊢
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
    · refine mem_coe.2 (mem_insert.2 (Or.inl (funext fun ν ↦ ?_)))
      simp only [u, Pi.add_apply, levelCube, cubeIndex]
      rw [← Int.cast_natCast (R := ZMod (cubeCount (towerSize L N K) M L k)) (ctr ν / M),
        ← Int.cast_natCast (R := ZMod (cubeCount (towerSize L N K) M L k)) ((b.site ν).val / M),
        ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨n ν, by ring⟩
  · -- the parent of `u` is the cube of `z`
    funext ν
    have hdiv : ctr ν / M < cubeCount (towerSize L N K) M L k := by
      rw [hC0, Nat.div_lt_iff_lt_mul hM0, mul_comm]
      exact hctrlt ν
    simp only [parentCube, u, levelCube, cubeIndex]
    rw [ZMod.val_natCast_of_lt hdiv, Nat.div_div_eq_div_mul, mul_comm M L,
      ← Nat.div_div_eq_div_mul]
    congr 2
    simp only [hctr]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hL0,
      Nat.div_eq_of_lt (Nat.div_lt_self hL0 one_lt_two), zero_add]

/-- **The site assignment of bond terms** (YM3_main (II-20-14), L37339–37346): for odd `L`,
`L ≤ M` and cubes of side `M` tiling the level-`(k + 1)` torus, and numbers `E(X, b)` vanishing
unless `b^♯ ⊆ X`, `∑_{z ∈ X ∩ 𝕋^{(k+1)}} ∑_b h_z(b) E(X, b) = ∑_b E(X, b)`, the sites of `X` being
those whose cube of level `k + 1` lies in `X`. -/
theorem sum_sum_bondTent_mul [NeZero L] [NeZero N] (hL : Odd L) (hLM : L ≤ M) (hk : k < K)
    (hM : M ∣ towerSize L N (K - (k + 1))) (X : Region ι L N K M (k + 1))
    (E : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → ℂ)
    (hE : ∀ b, E b ≠ 0 → linkSharp L N K M k b ⊆ X) :
    ∑ z ∈ univ.filter (fun z ↦ levelCube L N K M (k + 1) z ∈ X),
        ∑ b, (bondTent L N K k z b : ℂ) * E b = ∑ b, E b := by
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← sum_mul]
  by_cases hb : E b = 0
  · rw [hb, mul_zero]
  have hsum : ∑ z ∈ univ.filter (fun z ↦ levelCube L N K M (k + 1) z ∈ X),
      (bondTent L N K k z b : ℂ) = ∑ z, (bondTent L N K k z b : ℂ) := by
    refine sum_subset (filter_subset _ _) fun z _ hz ↦ ?_
    by_contra hne
    refine hz (mem_filter.2 ⟨mem_univ z, hE b hb ?_⟩)
    exact levelCube_mem_linkSharp_of_bondTent_ne_zero hL hLM hk hM
      fun h0 ↦ hne (by rw [h0, Complex.ofReal_zero])
  rw [hsum, ← Complex.ofReal_sum, sum_bondTent, Complex.ofReal_one, one_mul]

end LatticeGauge.LargeField
