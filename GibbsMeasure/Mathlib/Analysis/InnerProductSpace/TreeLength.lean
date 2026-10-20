/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.TreeLength
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.AnimalSum
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Tree lengths of unions of lattice cubes

`EuclideanSpace.unitCube n` is the closed unit cube `n + [0, 1]^ι` of the lattice `ℤ^ι` in
Euclidean space. Two cubes share a wall iff their corners are adjacent in the nearest-neighbour
graph `addCayley (range fun i => Pi.single i 1)` of `ι → ℤ` (the *wall graph*). For a finite set
`X` of corners,

  `d(X) := treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)`

is Bałaban's linear size `d_j` of the localization domain `X` (CMP 109, p. 257), with the cube side
`M` as unit of length and the infimum taken over connected networks (`treeLength`; a tree graph
is one, so lower bounds on `d(X)` hold for Bałaban's tree-graph infimum). With `d = #ι`:

* **volume bound** (corrected form of CMP 116 (1.28), (2.30); [CA] I lem-tree-cubes):
  `card_le_three_pow_mul_treeLength_add_one`: `#X ≤ 3ᵈ (d(X) + 1)`, for every `X` (and any ambient
  set in place of `⋃ X`). It rests on `card_le_three_pow_mul_hausdorffMeasure_add_one`: a connected
  set of length `ℓ` meets at most `3ᵈ (ℓ + 1)` cubes. Proof: two cubes with corners congruent mod
  `3` are `≥ 2` apart, so the cubes of one of the `3ᵈ` classes met by the set are at most
  `max(1, ℓ)` (`IsPreconnected.card_mul_le_hausdorffMeasure_add`). Bałaban prints
  `M⁻⁴|Y| ≤ 3·2³ d_k(Y)`, false for a single cube (`d = 0`); [CA] proves `5ᵈ (d + 1)` by disjoint
  balls, [CA] III (S5)(a) `2·3ᵈ (d + 1)` by chopping an Euler tour;
* **upper bound** `treeLength_add_one_le_card`: `d(X) + 1 ≤ #X` for wall-connected `X` (the second
  half of (2.30)): attach the cubes one at a time by unit segments;
* **domain count** (CMP 109 (0.26), CMP 116 (1.26), [CA] (g1)), now unconditional:
  `summable_exp_neg_mul_treeLength`, `tsum_exp_neg_mul_treeLength_le`: on `ℤᵈ`,
  `∑_{X ∋ x wall-connected} exp(-κ d(X)) ≤ e^{κ(d)} / (4d²(e - 1))` for
  `κ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`;
* **composition** (CMP 116 (2.27)) `treeLength_biUnion_add_le_of_cubes`: for domains `Y ∈ D` with
  wall-connected union `Y₀`, `d(Y₀) + a ≤ ∑_{Y ∈ D} (d(Y) + a)` for every `a ≥ √(d + 3)`, the
  diameter of two cubes sharing a wall; Bałaban's `a = 5` is admissible for `d ≤ 22`;
* **scaling** (CMP 116 (1.31), [CA] III lem-blind-counts (v)) `treeLength_coarse_le`: grouping the
  cubes into blocks of `Lᵈ` (corner `n ↦ ⌊n / L⌋`), `d_coarse(X') ≤ L⁻¹ d(X)`.
-/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace EuclideanSpace

variable {ι : Type*}

/-- The closed unit cube `n + [0, 1]^ι` of the integer lattice `ℤ^ι`, in Euclidean space. -/
def unitCube (n : ι → ℤ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, (n i : ℝ) ≤ x i ∧ x i ≤ n i + 1}

theorem mem_unitCube {n : ι → ℤ} {x : EuclideanSpace ℝ ι} :
    x ∈ unitCube n ↔ ∀ i, (n i : ℝ) ≤ x i ∧ x i ≤ n i + 1 :=
  Iff.rfl

/-- The lattice point `n` is the lower corner of its cube. -/
theorem toLp_mem_unitCube (n : ι → ℤ) : WithLp.toLp 2 (fun i => (n i : ℝ)) ∈ unitCube n :=
  fun i => by simp

/-- A cube of the lattice `ℤ^ι`, scaled by `L⁻¹`, lies in the cube of the coarse lattice whose
corner is `⌊n / L⌋`. -/
theorem image_inv_smul_unitCube_subset {L : ℕ} (hL : 0 < L) (n : ι → ℤ) :
    ((L : ℝ)⁻¹ • ·) '' unitCube n ⊆ unitCube (fun i => n i / (L : ℤ)) := by
  rintro _ ⟨x, hx, rfl⟩ i
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hL'' : (0 : ℤ) < L := by exact_mod_cast hL
  have h₁ : ((n i / (L : ℤ) * L : ℤ) : ℝ) ≤ n i := by
    exact_mod_cast Int.ediv_mul_le (n i) hL''.ne'
  have h₂ : (n i : ℝ) + 1 ≤ ((n i / (L : ℤ) + 1) * L : ℤ) := by
    have := Int.lt_ediv_add_one_mul_self (n i) hL''
    exact_mod_cast this
  push_cast at h₁ h₂
  obtain ⟨hx₁, hx₂⟩ := hx i
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [inv_mul_eq_div, le_div_iff₀ hL', div_le_iff₀ hL']
  constructor <;> linarith

variable [Fintype ι]

/-! ### Geometry of two cubes -/

/-- Points of two cubes whose corners differ by at least `3` in some coordinate are at distance at
least `2`. -/
theorem two_le_dist_of_mem_unitCube {n m : ι → ℤ} {i : ι} (hi : 3 ≤ |n i - m i|)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ unitCube n) (hy : y ∈ unitCube m) : 2 ≤ dist x y := by
  refine le_trans ?_ (PiLp.dist_apply_le x y i)
  rw [Real.dist_eq]
  have h3 : (3 : ℝ) ≤ |(n i : ℝ) - m i| := by exact_mod_cast hi
  obtain ⟨hx₁, hx₂⟩ := hx i
  obtain ⟨hy₁, hy₂⟩ := hy i
  rcases le_abs.1 h3 with h | h
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))

/-- If the corners `n`, `m` are equal or adjacent (`∑ |mᵢ - nᵢ| ≤ 1`), every segment from the cube
of `n` to the cube of `m` lies in their union: the union is a box. -/
theorem segment_subset_unitCube_union {n m : ι → ℤ} (hnm : ∑ i, |m i - n i| ≤ 1)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ unitCube n) (hy : y ∈ unitCube m) :
    segment ℝ x y ⊆ unitCube n ∪ unitCube m := by
  classical
  have h₁ : ∀ i, |m i - n i| ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => abs_nonneg (m j - n j)) (Finset.mem_univ i)).trans hnm
  have h₂ : ∀ i j, i ≠ j → m i = n i ∨ m j = n j := by
    intro i j hij
    by_contra h
    push Not at h
    have hsum : |m i - n i| + |m j - n j| ≤ 1 := by
      rw [← Finset.sum_pair (f := fun k => |m k - n k|) hij]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => abs_nonneg (m k - n k)).trans hnm
    have hi := Int.one_le_abs (sub_ne_zero.2 h.1)
    have hj := Int.one_le_abs (sub_ne_zero.2 h.2)
    omega
  -- a convex combination of two points of `[c, c + 1]` lies in `[c, c + 1]`
  have hconv : ∀ {a p q c : ℝ}, 0 ≤ a → a ≤ 1 → c ≤ p → p ≤ c + 1 → c ≤ q → q ≤ c + 1 →
      c ≤ a * p + (1 - a) * q ∧ a * p + (1 - a) * q ≤ c + 1 := by
    intro a p q c ha ha₁ hp₁ hp₂ hq₁ hq₂
    have h1 := mul_le_mul_of_nonneg_left hp₁ ha
    have h2 := mul_le_mul_of_nonneg_left hp₂ ha
    have h3 := mul_le_mul_of_nonneg_left hq₁ (sub_nonneg.2 ha₁)
    have h4 := mul_le_mul_of_nonneg_left hq₂ (sub_nonneg.2 ha₁)
    constructor <;> nlinarith
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  obtain rfl : b = 1 - a := by linarith
  have hz : ∀ i, (a • x + (1 - a) • y) i = a * x i + (1 - a) * y i := fun i => by simp
  have ha₁ : a ≤ 1 := by linarith
  by_cases hzn : a • x + (1 - a) • y ∈ unitCube n
  · exact Or.inl hzn
  obtain ⟨i, hi⟩ : ∃ i, ¬((n i : ℝ) ≤ (a • x + (1 - a) • y) i ∧
      (a • x + (1 - a) • y) i ≤ n i + 1) := by
    simpa [mem_unitCube] using hzn
  rw [hz] at hi
  have hmi : m i ≠ n i := by
    intro h
    have hy' := hy i
    rw [h] at hy'
    exact hi (hconv ha ha₁ (hx i).1 (hx i).2 hy'.1 hy'.2)
  refine Or.inr fun j => ?_
  rw [hz]
  by_cases hji : j = i
  · subst hji
    obtain ⟨hx₁, hx₂⟩ := hx j
    obtain ⟨hy₁, hy₂⟩ := hy j
    have p1 := mul_le_mul_of_nonneg_left hx₁ ha
    have p2 := mul_le_mul_of_nonneg_left hx₂ ha
    have p3 := mul_le_mul_of_nonneg_left hy₁ (sub_nonneg.2 ha₁)
    have p4 := mul_le_mul_of_nonneg_left hy₂ (sub_nonneg.2 ha₁)
    rcases (by have := abs_le.1 (h₁ j); omega : m j = n j + 1 ∨ m j = n j - 1) with h | h
    · have h' : (m j : ℝ) = n j + 1 := by exact_mod_cast h
      rw [h'] at p3 p4 ⊢
      constructor <;> by_contra hc <;> apply hi <;> constructor <;> nlinarith
    · have h' : (m j : ℝ) = n j - 1 := by exact_mod_cast h
      rw [h'] at p3 p4 ⊢
      constructor <;> by_contra hc <;> apply hi <;> constructor <;> nlinarith
  · have hmj : m j = n j := (h₂ i j (Ne.symm hji)).resolve_left hmi
    have hy' := hy j
    rw [hmj] at hy' ⊢
    exact hconv ha ha₁ (hx j).1 (hx j).2 hy'.1 hy'.2

/-- If the corners `n`, `m` are equal or adjacent, points of their cubes are at distance at most
`√(d + 3)`, the diameter of two cubes sharing a wall. -/
theorem dist_le_sqrt_of_mem_unitCube {n m : ι → ℤ} (hnm : ∑ i, |m i - n i| ≤ 1)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ unitCube n) (hy : y ∈ unitCube m) :
    dist x y ≤ √(Fintype.card ι + 3) := by
  have h₁ : ∀ i, |m i - n i| ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => abs_nonneg (m j - n j)) (Finset.mem_univ i)).trans hnm
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  have hsum : ∑ i, |(m i : ℝ) - n i| ≤ 1 := by exact_mod_cast hnm
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ i, (1 + 3 * |(m i : ℝ) - n i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.dist_eq, sq_abs]
        obtain ⟨hx₁, hx₂⟩ := hx i
        obtain ⟨hy₁, hy₂⟩ := hy i
        rcases (by have := abs_le.1 (h₁ i); omega : m i = n i ∨ m i = n i + 1 ∨ m i = n i - 1) with
          h | h | h
        · have h' : (m i : ℝ) = n i := by exact_mod_cast h
          rw [h', sub_self, abs_zero]
          rw [h'] at hy₁ hy₂
          nlinarith
        · have h' : (m i : ℝ) = n i + 1 := by exact_mod_cast h
          rw [h', add_sub_cancel_left, abs_one]
          rw [h'] at hy₁ hy₂
          nlinarith
        · have h' : (m i : ℝ) = n i - 1 := by exact_mod_cast h
          rw [h', sub_sub_cancel_left, abs_neg, abs_one]
          rw [h'] at hy₁ hy₂
          nlinarith
    _ = Fintype.card ι + 3 * ∑ i, |(m i : ℝ) - n i| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
    _ ≤ Fintype.card ι + 3 := by linarith

/-- Two cubes with equal or adjacent corners: segments between them stay in their union and have
length at most `√(d + 3)`. -/
theorem segment_subset_unitCube_union_and_edist_le {n m : ι → ℤ} (hnm : ∑ i, |m i - n i| ≤ 1)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ unitCube n) (hy : y ∈ unitCube m) :
    segment ℝ x y ⊆ unitCube n ∪ unitCube m ∧
      edist x y ≤ ENNReal.ofReal √(Fintype.card ι + 3) :=
  ⟨segment_subset_unitCube_union hnm hx hy, by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_le_sqrt_of_mem_unitCube hnm hx hy)⟩

/-! ### The volume bound -/

/-- **A connected set of length `ℓ` meets at most `3ᵈ (ℓ + 1)` unit cubes**, `ℓ = μH[1] Γ`: the
cubes met whose corners are congruent mod `3` are pairwise `≥ 2` apart, so there are at most
`max(1, ℓ)` of them (`IsPreconnected.card_mul_le_hausdorffMeasure_add`). -/
theorem card_le_three_pow_mul_hausdorffMeasure_add_one {Γ : Set (EuclideanSpace ℝ ι)}
    (hΓ : IsPreconnected Γ) (F : Finset (ι → ℤ)) (hF : ∀ n ∈ F, (unitCube n ∩ Γ).Nonempty) :
    (F.card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι * (μH[1] Γ + 1) := by
  classical
  let c : (ι → ℤ) → (ι → ZMod 3) := fun n i => n i
  let p : (ι → ℤ) → EuclideanSpace ℝ ι := fun n => if h : n ∈ F then (hF n h).some else 0
  have hp : ∀ n ∈ F, p n ∈ unitCube n ∩ Γ := fun n hn => by
    have : p n = (hF n hn).some := by simp [p, hn]
    rw [this]
    exact (hF n hn).some_mem
  have hsep : ∀ n ∈ F, ∀ m ∈ F, n ≠ m → c n = c m → 2 ≤ dist (p n) (p m) := by
    intro n hn m hm hnm hc
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hnm
    have h3 : (3 : ℤ) ∣ m i - n i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (n i) (m i) 3).1 (congrFun hc i)
    exact two_le_dist_of_mem_unitCube (i := i) (by rw [le_abs]; omega) (hp n hn).1 (hp m hm).1
  have hfib : ∀ a, (((F.filter (c · = a)).card : ℕ) : ℝ≥0∞) ≤ μH[1] Γ + 1 := by
    intro a
    have hinj : Set.InjOn p (F.filter (c · = a) : Set (ι → ℤ)) := by
      intro n hn m hm h
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_filter] at hn hm
      have := hsep n hn.1 m hm.1 hne (hn.2.trans hm.2.symm)
      rw [h, _root_.dist_self] at this
      norm_num at this
    have hcard := Finset.card_image_of_injOn hinj
    have := hΓ.card_mul_le_hausdorffMeasure_add (t := (F.filter (c · = a)).image p) (r := 1)
      (by
        intro z hz
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        exact (hp n (Finset.mem_filter.1 hn).1).2)
      (by
        intro z hz w hw hzw
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hw
        rw [Finset.mem_filter] at hn hm
        have := hsep n hn.1 m hm.1 (fun h => hzw (h ▸ rfl)) (hn.2.trans hm.2.symm)
        rw [mul_one, edist_dist]
        exact (ENNReal.ofReal_ofNat 2).ge.trans (ENNReal.ofReal_le_ofReal this))
    rwa [hcard, mul_one] at this
  calc (F.card : ℝ≥0∞) = ∑ a : ι → ZMod 3, ((F.filter (c · = a)).card : ℝ≥0∞) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
          fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
        push_cast
        rfl
    _ ≤ ∑ _a : ι → ZMod 3, (μH[1] Γ + 1) := Finset.sum_le_sum fun a _ => hfib a
    _ = 3 ^ Fintype.card ι * (μH[1] Γ + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
        push_cast
        rfl

/-- **Volume bound for the tree length** (Bałaban's CMP 116 (1.28), (2.30), corrected; [CA] I
lem-tree-cubes with `3ᵈ` for `5ᵈ`). For any finite set `F` of cubes and any ambient set `S`,
`#F ≤ 3ᵈ (treeLength S {cubes of F} + 1)`. As printed, `M⁻⁴|Y| ≤ 3·2³ d_k(Y)` fails for a single
cube (`d_k = 0`); the `+ 1` is needed. -/
theorem card_le_three_pow_mul_treeLength_add_one (S : Set (EuclideanSpace ℝ ι))
    (F : Finset (ι → ℤ)) :
    (F.card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι * (treeLength S (unitCube '' F) + 1) := by
  have h3 : (3 : ℝ≥0∞) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3' : (3 : ℝ≥0∞) ^ Fintype.card ι ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h3) (Or.inl h3')]
  refine le_treeLength_add_of_isConnected fun Γ hΓ _ hΓF => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl h3) (Or.inl h3'), mul_comm]
  exact card_le_three_pow_mul_hausdorffMeasure_add_one hΓ.isPreconnected F fun n hn =>
    hΓF _ (mem_image_of_mem _ (Finset.mem_coe.2 hn))

/-! ### Scaling -/

/-- **Scaling of the linear size** (CMP 116 (1.31), [CA] III lem-blind-counts (v)). Group the
cubes of `ℤ^ι` into blocks of `Lᵈ`, the block of `n` having corner `⌊n / L⌋`, and measure lengths
in units of the block side. The blocks meeting `X` form a coarse domain `X'` with
`d(X') ≤ L⁻¹ d(X)`: a network of `X`, scaled by `L⁻¹`, lies in `X'` and meets each of its cubes.
Bałaban's (1.31) is the case `L ↦ Lᵏ⁻ʲ`. -/
theorem treeLength_coarse_le {L : ℕ} (hL : 0 < L) (X : Finset (ι → ℤ)) :
    treeLength (⋃ n ∈ X.image fun k i => k i / (L : ℤ), unitCube n)
        (unitCube '' ↑(X.image fun k i => k i / (L : ℤ))) ≤
      (L : ℝ≥0∞)⁻¹ * treeLength (⋃ k ∈ X, unitCube k) (unitCube '' X) := by
  classical
  have hL₀ : (L : ℝ≥0) ≠ 0 := by exact_mod_cast hL.ne'
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := (L : ℝ)⁻¹ • LinearMap.id
  have hf_apply : ⇑f = ((L : ℝ)⁻¹ • ·) := rfl
  have hf : LipschitzWith (L : ℝ≥0)⁻¹ f := by
    have := lipschitzWith_smul (β := EuclideanSpace ℝ ι) ((L : ℝ)⁻¹)
    rwa [nnnorm_inv, Real.nnnorm_natCast] at this
  calc _ ≤ treeLength (f '' ⋃ k ∈ X, unitCube k) ((f '' ·) '' (unitCube '' X)) := by
        refine treeLength_le_treeLength ?_ ?_
        · rw [image_iUnion₂]
          refine iUnion₂_subset fun k hk => ?_
          rw [hf_apply]
          exact (image_inv_smul_unitCube_subset hL k).trans
            (Finset.subset_set_biUnion_of_mem (Finset.mem_image_of_mem _ hk))
        · rintro _ ⟨n, hn, rfl⟩
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
          exact ⟨f '' unitCube k, mem_image_of_mem _ (mem_image_of_mem _ hk),
            hf_apply ▸ image_inv_smul_unitCube_subset hL k⟩
    _ ≤ ((L : ℝ≥0)⁻¹ : ℝ≥0) * treeLength (⋃ k ∈ X, unitCube k) (unitCube '' X) := by
        exact treeLength_image_le f (inv_ne_zero hL₀) hf
    _ = (L : ℝ≥0∞)⁻¹ * treeLength (⋃ k ∈ X, unitCube k) (unitCube '' X) := by
        rw [ENNReal.coe_inv hL₀, ENNReal.coe_natCast]

variable [DecidableEq ι]

/-- Adjacent corners in the wall graph differ by a unit vector: `∑ |mᵢ - nᵢ| = 1`. -/
theorem sum_abs_sub_eq_one_of_adj {n m : ι → ℤ}
    (h : (addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ))).Adj n m) :
    ∑ i, |m i - n i| = 1 := by
  obtain ⟨-, hmem⟩ := (addCayley_adj_iff_neg_add_mem _).1 h
  obtain ⟨l, s, hs, hl⟩ : ∃ l : ι, ∃ s : ℤ, |s| = 1 ∧ m - n = Pi.single l s := by
    rcases hmem with ⟨l, hl⟩ | ⟨l, hl⟩
    · have hl' : (Pi.single l (1 : ℤ) : ι → ℤ) = -n + m := hl
      exact ⟨l, 1, abs_one, by rw [hl', sub_eq_neg_add]⟩
    · have hl' : (Pi.single l (1 : ℤ) : ι → ℤ) = -(-n + m) := hl
      exact ⟨l, -1, by simp, by rw [Pi.single_neg, hl', neg_neg, sub_eq_neg_add]⟩
  calc ∑ i, |m i - n i| = ∑ i, |(Pi.single l s : ι → ℤ) i| := by
        simp only [← hl, Pi.sub_apply]
    _ = |s| := by
        rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]
    _ = 1 := hs

/-- **Upper bound** (the second half of CMP 116 (2.30)): a wall-connected set of `N` cubes has
tree length at most `N - 1`. The cubes are attached one at a time, each by a unit segment from a
point of the network in an adjacent cube. -/
theorem treeLength_add_one_le_card {X : Finset (ι → ℤ)}
    (hX : ((addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ))).induce
      (X : Set (ι → ℤ))).Connected) :
    treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1 ≤ X.card := by
  classical
  obtain ⟨x, hx⟩ := hX.induce_nonempty
  refine connected_induction (G := addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ)))
    (Λ₀ := {x})
    (P := fun Λ => treeLength (⋃ n ∈ Λ, unitCube n) (unitCube '' Λ) + 1 ≤ Λ.card) ?_ hX
    (Finset.singleton_subset_iff.2 hx) ?_ ?_
  · rw [connected_induce_iff_forall_exists_walk]
    refine ⟨⟨x, by simp⟩, fun u hu v hv => ?_⟩
    simp only [Finset.coe_singleton, mem_singleton_iff] at hu hv
    subst hu hv
    exact ⟨Walk.nil, by simp⟩
  · rw [Finset.set_biUnion_singleton, Finset.coe_singleton, image_singleton,
      treeLength_singleton ⟨_, toLp_mem_unitCube x, toLp_mem_unitCube x⟩]
    simp
  · intro Λ _ _ _ i _ hi hP
    obtain ⟨hiΛ, j, hj, hij⟩ := (mem_outerBoundary _).1 hi
    have hji : ∑ k, |i k - j k| = 1 := sum_abs_sub_eq_one_of_adj hij.symm
    set v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun k => ((i k - j k : ℤ) : ℝ)) with hv_def
    have hv : ‖v‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      have hsq : ∀ k, ‖v.ofLp k‖ ^ 2 = ((|i k - j k| : ℤ) : ℝ) := fun k => by
        have := (Finset.single_le_sum (fun l _ => abs_nonneg (i l - j l))
          (Finset.mem_univ k)).trans hji.le
        simp only [hv_def, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
        rcases (by have := abs_le.1 this; omega : i k - j k = 0 ∨ i k - j k = 1 ∨
          i k - j k = -1) with h | h | h <;>
          simp [h]
      simp only [hsq]
      exact_mod_cast hji
    have hstep : treeLength (⋃ n ∈ insert i Λ, unitCube n) (unitCube '' ↑(insert i Λ)) ≤
        treeLength (⋃ n ∈ Λ, unitCube n) (unitCube '' Λ) + 1 := by
      rw [Finset.coe_insert, image_insert_eq]
      refine treeLength_insert_le (Q₀ := unitCube j) ?_ (mem_image_of_mem _ (Finset.mem_coe.2 hj))
        ?_
      · rw [Finset.set_biUnion_insert]
        exact subset_union_right
      · rintro y ⟨hy, -⟩
        have hz : y + v ∈ unitCube i := fun k => by
          have := hy k
          simp only [hv_def, PiLp.add_apply]
          push_cast
          constructor <;> linarith [this.1, this.2]
        refine ⟨y + v, hz, ?_, ?_⟩
        · rw [Finset.set_biUnion_insert]
          exact (segment_subset_unitCube_union hji.le hy hz).trans
            (union_subset (subset_union_of_subset_right (Finset.subset_set_biUnion_of_mem hj) _)
              subset_union_left)
        · rw [edist_dist, dist_self_add_right, hv, ENNReal.ofReal_one]
    rw [Finset.card_insert_of_notMem hiΛ, Nat.cast_add, Nat.cast_one]
    calc _ ≤ treeLength (⋃ n ∈ Λ, unitCube n) (unitCube '' Λ) + 1 + 1 := by gcongr
      _ ≤ _ := by gcongr

/-- The volume bound in real numbers for a wall-connected `X`, whose tree length is finite:
`#X ≤ 3ᵈ (d(X) + 1)`. -/
theorem card_le_three_pow_mul_toReal_treeLength_add_one {X : Finset (ι → ℤ)}
    (hX : ((addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ))).induce
      (X : Set (ι → ℤ))).Connected) :
    (X.card : ℝ) ≤
      3 ^ Fintype.card ι * ((treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal + 1) := by
  have htop : treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top X.card)
      (le_self_add.trans (treeLength_add_one_le_card hX))
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
    (ENNReal.add_ne_top.2 ⟨htop, ENNReal.one_ne_top⟩))
    (card_le_three_pow_mul_treeLength_add_one (⋃ n ∈ X, unitCube n) X)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add htop ENNReal.one_ne_top] using h

/-! ### Bałaban's domain count -/

/-- **Bałaban's domain count for the linear size is summable** (CMP 109 (0.26), CMP 116 (1.26),
[CA] (g1)): on `ℤᵈ`, the wall-connected sets `X ∋ x` weighted by `exp (-κ d(X))` form a summable
family for `κ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`. -/
theorem summable_exp_neg_mul_treeLength {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) {κ : ℝ}
    (hκ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ) :
    Summable fun X : {X : Finset (Fin d → ℤ) // x ∈ X ∧
        ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).induce
          (X : Set (Fin d → ℤ))).Connected} =>
      Real.exp (-κ * (treeLength (⋃ n ∈ X.1, unitCube n) (unitCube '' X.1)).toReal) := by
  have hcast : ((2 * d : ℕ) : ℝ) = 2 * d := by norm_cast
  refine SimpleGraph.summable_exp_neg_mul_of_card_le (Δ := 2 * d) (c := 5 ^ d) (by omega)
    (fun v => (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])) x
    (fun X => (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal)
    (fun _ _ _ => ENNReal.toReal_nonneg) (fun X _ hX => ?_) (by rwa [hcast])
  refine (card_le_three_pow_mul_toReal_treeLength_add_one hX).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
    (add_nonneg ENNReal.toReal_nonneg zero_le_one)

/-- **Bałaban's domain count for the linear size** (CMP 109 (0.26), CMP 116 (1.26), [CA] (g1)),
with [CA]'s constants and no hypothesis on the size: on `ℤᵈ`, for `κ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`,
`∑_{X ∋ x wall-connected} exp (-κ d(X)) ≤ e^{κ(d)} / (4 d² (e - 1))`. The volume bound it needs
is `card_le_three_pow_mul_toReal_treeLength_add_one` (with `3ᵈ ≤ 5ᵈ`). -/
theorem tsum_exp_neg_mul_treeLength_le {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℤ) {κ : ℝ}
    (hκ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ) :
    ∑' X : {X : Finset (Fin d → ℤ) // x ∈ X ∧
        ((addCayley (Set.range fun i : Fin d => Pi.single i (1 : ℤ))).induce
          (X : Set (Fin d → ℤ))).Connected},
      Real.exp (-κ * (treeLength (⋃ n ∈ X.1, unitCube n) (unitCube '' X.1)).toReal) ≤
      Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1)) := by
  refine SimpleGraph.tsum_exp_neg_mul_le_of_card_le_five_pow hd x
    (fun X => (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)).toReal)
    (fun _ _ _ => ENNReal.toReal_nonneg) (fun X _ hX => ?_) hκ
  refine (card_le_three_pow_mul_toReal_treeLength_add_one hX).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
    (add_nonneg ENNReal.toReal_nonneg zero_le_one)

/-! ### Composition -/

/-- **Composition of linear sizes** (Bałaban, CMP 116 (2.27)). Let `Y ∈ D` be nonempty sets of
cubes whose union `Y₀ = ⋃ D` is wall-connected. Then `d(Y₀) + a ≤ ∑_{Y ∈ D} (d(Y) + a)` for every
`a ≥ √(d + 3)`: optimal networks of the `Y` are joined along a chain of overlapping or
wall-adjacent cubes by segments of length at most the diameter `√(d + 3)` of two cubes sharing a
wall. Bałaban's constant `a = 5` is admissible when `√(d + 3) ≤ 5`, i.e. `d ≤ 22`. -/
theorem treeLength_biUnion_add_le_of_cubes {D : Finset (Finset (ι → ℤ))}
    (hD₀ : ∀ Y ∈ D, Y.Nonempty)
    (hD : ((addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ))).induce
      (D.biUnion id : Set (ι → ℤ))).Connected) {a : ℝ≥0∞}
    (ha : ENNReal.ofReal √(Fintype.card ι + 3) ≤ a) :
    treeLength (⋃ n ∈ D.biUnion id, unitCube n) (unitCube '' ↑(D.biUnion id)) + a ≤
      ∑ Y ∈ D, (treeLength (⋃ n ∈ Y, unitCube n) (unitCube '' Y) + a) := by
  classical
  have e : ((D.biUnion id : Finset (ι → ℤ)) : Set (ι → ℤ)) = ⋃ Y ∈ D, (Y : Set (ι → ℤ)) := by
    ext
    simp
  rw [e] at hD
  have hD' := connected_induce_overlap hD₀ hD
  have hbridge : ∀ {Y Z : Finset (ι → ℤ)} {y z : ι → ℤ}, y ∈ Y → z ∈ Z →
      ∑ i, |z i - y i| ≤ 1 → ∃ Q ∈ unitCube '' (Y : Set (ι → ℤ)),
        ∃ Q' ∈ unitCube '' (Z : Set (ι → ℤ)), ∀ p ∈ Q, ∀ p' ∈ Q',
          segment ℝ p p' ⊆ (⋃ n ∈ Y, unitCube n) ∪ (⋃ n ∈ Z, unitCube n) ∧ edist p p' ≤ a := by
    intro Y Z y z hy hz hyz
    refine ⟨unitCube y, mem_image_of_mem _ hy, unitCube z, mem_image_of_mem _ hz,
      fun p hp p' hp' => ?_⟩
    obtain ⟨h₁, h₂⟩ := segment_subset_unitCube_union_and_edist_le hyz hp hp'
    exact ⟨h₁.trans (union_subset_union (Finset.subset_set_biUnion_of_mem hy)
      (Finset.subset_set_biUnion_of_mem hz)), h₂.trans ha⟩
  have key := treeLength_biUnion_add_le _ hD' (fun Y => ⋃ n ∈ Y, unitCube n)
    (fun Y => unitCube '' (Y : Set (ι → ℤ))) (a := a) fun Y _ Z _ hYZ => by
      obtain ⟨-, ⟨y, hy, z, hz, hyz⟩ | ⟨z, hz, y, hy, hzy⟩⟩ := (fromRel_adj _ _ _).1 hYZ
      · refine hbridge hy hz ?_
        rcases hyz with rfl | hadj
        · simp
        · exact (sum_abs_sub_eq_one_of_adj hadj).le
      · refine hbridge hy hz ?_
        rcases hzy with rfl | hadj
        · simp
        · exact (sum_abs_sub_eq_one_of_adj hadj.symm).le
  have e₁ : (⋃ n ∈ D.biUnion id, unitCube n) = ⋃ Y ∈ D, ⋃ n ∈ Y, unitCube n :=
    Finset.set_biUnion_biUnion _ _ _
  have e₂ : unitCube '' ↑(D.biUnion id) = ⋃ Y ∈ D, unitCube '' (Y : Set (ι → ℤ)) := by
    rw [Finset.coe_biUnion, image_iUnion₂]
    rfl
  rw [e₁, e₂]
  exact key

end EuclideanSpace
