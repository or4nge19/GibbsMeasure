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
Euclidean space, and `EuclideanSpace.cubeSkeleton n` its 1-skeleton (its closed edges). Two
cubes share a wall iff their corners are adjacent in the nearest-neighbour graph
`addCayley (range fun i => Pi.single i 1)` of `ι → ℤ` (the *wall graph*). For a finite set `X` of
corners,

  `d(X) := treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X)`

is Bałaban's linear size `d_j` of the localization domain `X` (CMP 109, p. 257), with the cube side
`M` as unit of length and the infimum taken over connected networks (`treeLength`), which is
Bałaban's infimum over tree graphs (`treeGraphLength_eq_treeLength`, the cubes being finitely
many). With `d = #ι`:

* **volume bound** (corrected form of CMP 116 (1.28), (2.30); [CA] I lem-tree-cubes):
  `card_le_three_pow_mul_treeLength_add_one`: `#X ≤ 3ᵈ (d(X) + 1)`, for every `X` (and any ambient
  set in place of `⋃ X`). It rests on `card_le_three_pow_mul_hausdorffMeasure_add_one`: a connected
  set of length `ℓ` meets at most `3ᵈ (ℓ + 1)` cubes. Proof: two cubes with corners congruent mod
  `3` are `≥ 2` apart, so the cubes of one of the `3ᵈ` classes met by the set are at most
  `max(1, ℓ)` (`IsPreconnected.card_mul_le_hausdorffMeasure_add`). Bałaban prints
  `M⁻⁴|Y| ≤ 3·2³ d_k(Y)`, false for a single cube (`d = 0`); [CA] proves `5ᵈ (d + 1)` by disjoint
  balls, [CA] III (S5)(a) `2·3ᵈ (d + 1)` by chopping an Euler tour;
* **upper bound** `treeLength_add_one_le_card`: `d(X) + 1 ≤ #X` for wall-connected `X` (the second
  half of (2.30)): attach the cubes one at a time by unit segments
  (`treeLength_insert_le_add_one`);
* **spread** `ofReal_abs_sub_le_treeLength_add_one`: `|nᵢ - mᵢ| ≤ d(X) + 1` for `n, m ∈ X` ([CA] I
  (g2): `X` lies in a box of side `d(X) + 2`);
* **domain count** (CMP 109 (0.26), CMP 116 (1.26), [CA] (g1)), now unconditional:
  `summable_exp_neg_mul_treeLength`, `tsum_exp_neg_mul_treeLength_le`: on `ℤᵈ`,
  `∑_{X ∋ x wall-connected} exp(-κ d(X)) ≤ e^{κ(d)} / (4d²(e - 1))` for
  `κ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`;
* **family sum** (CMP 116 (2.29)) `sum_cover_prod_exp_neg_mul_treeLength_le_one`:
  `∑_D ∏_{Y ∈ D} α e^{-κ d(Y)} ≤ 1` over the families `D` of wall-connected domains with union
  `Y₀`, for `α ≤ e^{-3ᵈ K}`, `κ ≥ 2 max(κ₃, 3ᵈ K)`, `κ₃ = 3ᵈ (2 log 2d + 1)`,
  `K = e^{κ₃} / (4d² (e - 1))`;
* **composition** (CMP 116 (2.27)) `treeLength_biUnion_add_le_of_cubes`: for domains `Y ∈ D` with
  wall-connected union `Y₀`, `d(Y₀) + a ≤ ∑_{Y ∈ D} (d(Y) + a)` for every `a ≥ √(d + 3)`, the
  diameter of two cubes sharing a wall; Bałaban's `a = 5` is admissible for `d ≤ 22`;
* **scaling** (CMP 116 (1.31), [CA] III lem-blind-counts (v)) `treeLength_coarse_le`: grouping the
  cubes into blocks of `Lᵈ` (corner `n ↦ ⌊n / L⌋`), `d_coarse(X') ≤ L⁻¹ d(X)`;
* **scaling with the hull** (CMP 116 (2.36), stated there without proof), for coarse sets `X'`
  between the blocks of `X` and the blocks of its hull `X̃` (the cubes touching `X`):
  `treeLength_coarse_hull_le`: `L d(X') ≤ d(X) + √d #X'` for every `L ≥ 1`;
  `treeLength_coarse_hull_le_add_mul`: `L d(X') ≤ (1 + C/L) d(X) + C`, `C = 9ᵈ √d`, every `L ≥ 1`;
  `treeLength_coarse_hull_eq_zero`: `d(X') = 0` if `d(X) + 2 < L`;
  `treeLength_coarse_hull_le_two_mul`, `treeLength_coarse_hull_le_two_mul_of_hull`: Bałaban's
  `L d(X') ≤ 2 d(X)` for `L ≥ 3 √d 3ᵈ + 2`. For Bałaban's `L` (odd, `> 11`) the factor `2` is
  neither proved nor refuted here.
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

/-- The **1-skeleton** of the cube `n + [0, 1]^ι`: its closed edges, the points of the cube with at
most one coordinate off the lattice. -/
def cubeSkeleton (n : ι → ℤ) : Set (EuclideanSpace ℝ ι) :=
  {x | x ∈ unitCube n ∧ ∀ i j, i ≠ j → (∃ k : ℤ, x i = k) ∨ ∃ k : ℤ, x j = k}

theorem mem_cubeSkeleton {n : ι → ℤ} {x : EuclideanSpace ℝ ι} :
    x ∈ cubeSkeleton n ↔
      x ∈ unitCube n ∧ ∀ i j, i ≠ j → (∃ k : ℤ, x i = k) ∨ ∃ k : ℤ, x j = k :=
  Iff.rfl

/-- The 1-skeleton of a cube lies in the cube. -/
theorem cubeSkeleton_subset_unitCube (n : ι → ℤ) : cubeSkeleton n ⊆ unitCube n :=
  fun _ h => h.1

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

/-- A unit cube is convex. -/
theorem convex_unitCube (n : ι → ℤ) : Convex ℝ (unitCube n) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨hx₁, hx₂⟩ := hx i
  obtain ⟨hy₁, hy₂⟩ := hy i
  have e : a * n i + b * n i = n i := by rw [← add_mul, hab, one_mul]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hy₁ hb,
    mul_le_mul_of_nonneg_left hx₂ ha, mul_le_mul_of_nonneg_left hy₂ hb]

/-- Two cubes whose corners differ by at most `1` in every coordinate (the cube of `k` touches the
cube of `n`) share the point with coordinates `max nᵢ kᵢ`. -/
theorem toLp_max_mem_unitCube {n k : ι → ℤ} (h : ∀ i, |k i - n i| ≤ 1) :
    WithLp.toLp 2 (fun i => (max (n i) (k i) : ℝ)) ∈ unitCube n ∩ unitCube k := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
  · have := abs_le.1 (h i)
    have h₁ : (k i : ℝ) ≤ n i + 1 := by exact_mod_cast (by omega : k i ≤ n i + 1)
    have h₂ : (n i : ℝ) ≤ k i + 1 := by exact_mod_cast (by omega : n i ≤ k i + 1)
    constructor
    · first | exact le_max_left _ _ | exact le_max_right _ _
    · exact max_le (by linarith) (by linarith)

/-- Translation by the lattice vector `t` maps the cube of `n` onto the cube of `n + t`. -/
theorem image_add_unitCube (n t : ι → ℤ) :
    (WithLp.toLp 2 (fun i => (t i : ℝ)) + ·) '' unitCube n = unitCube (n + t) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    obtain ⟨h₁, h₂⟩ := hx i
    simp only [PiLp.add_apply, Pi.add_apply, Int.cast_add]
    constructor <;> linarith
  · intro hy
    refine ⟨y - WithLp.toLp 2 (fun i => (t i : ℝ)), fun i => ?_, add_sub_cancel _ _⟩
    obtain ⟨h₁, h₂⟩ := hy i
    simp only [Pi.add_apply, Int.cast_add] at h₁ h₂
    simp only [PiLp.sub_apply]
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

/-- Points of one unit cube are at distance at most `√d`. -/
theorem dist_le_sqrt_card_of_mem_unitCube {n : ι → ℤ} {x y : EuclideanSpace ℝ ι}
    (hx : x ∈ unitCube n) (hy : y ∈ unitCube n) : dist x y ≤ √(Fintype.card ι) := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [Real.dist_eq, sq_abs]
        obtain ⟨hx₁, hx₂⟩ := hx i
        obtain ⟨hy₁, hy₂⟩ := hy i
        nlinarith
    _ = Fintype.card ι := by simp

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

/-- **Tree length bounds the spread of the corners**: for cubes `n, m ∈ F` and any ambient set,
`|nᵢ - mᵢ| ≤ treeLength S {cubes of F} + 1` in every coordinate `i`. A connected set meeting both
cubes has points `x, y` in them with `|nᵢ - mᵢ| ≤ |xᵢ - yᵢ| + 1 ≤ μH[1] Γ + 1`. -/
theorem ofReal_abs_sub_le_treeLength_add_one (S : Set (EuclideanSpace ℝ ι))
    {F : Finset (ι → ℤ)} {n m : ι → ℤ} (hn : n ∈ F) (hm : m ∈ F) (i : ι) :
    ENNReal.ofReal |(n i : ℝ) - m i| ≤ treeLength S (unitCube '' F) + 1 := by
  refine le_treeLength_add_of_isConnected fun Γ hΓ _ hΓF => ?_
  obtain ⟨x, hxn, hxΓ⟩ := hΓF _ (mem_image_of_mem _ (Finset.mem_coe.2 hn))
  obtain ⟨y, hym, hyΓ⟩ := hΓF _ (mem_image_of_mem _ (Finset.mem_coe.2 hm))
  calc ENNReal.ofReal |(n i : ℝ) - m i| ≤ ENNReal.ofReal (dist x y + 1) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := PiLp.dist_apply_le x y i
        rw [Real.dist_eq] at h
        obtain ⟨h₁, h₂⟩ := abs_le.1 (h.trans le_rfl)
        obtain ⟨hx₁, hx₂⟩ := hxn i
        obtain ⟨hy₁, hy₂⟩ := hym i
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = edist x y + 1 := by
        rw [ENNReal.ofReal_add dist_nonneg zero_le_one, ← edist_dist, ENNReal.ofReal_one]
    _ ≤ μH[1] Γ + 1 := by
        gcongr
        exact hΓ.isPreconnected.edist_le_hausdorffMeasure hxΓ hyΓ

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
        exact treeLength_image_le f.toAffineMap (inv_ne_zero hL₀) hf
    _ = (L : ℝ≥0∞)⁻¹ * treeLength (⋃ k ∈ X, unitCube k) (unitCube '' X) := by
        rw [ENNReal.coe_inv hL₀, ENNReal.coe_natCast]

/-! ### Translations -/

/-- **Translation invariance of the linear size**: `d(X + t) = d(X)` for every `t ∈ ℤ^ι`. -/
theorem treeLength_image_add (X : Finset (ι → ℤ)) (t : ι → ℤ) :
    treeLength (⋃ n ∈ X.image (· + t), unitCube n) (unitCube '' ↑(X.image (· + t))) =
      treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) := by
  classical
  have key : ∀ (X : Finset (ι → ℤ)) (t : ι → ℤ),
      treeLength (⋃ n ∈ X.image (· + t), unitCube n) (unitCube '' ↑(X.image (· + t))) ≤
        treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) := by
    intro X t
    set v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (t i : ℝ))
    have hS : (⋃ n ∈ X.image (· + t), unitCube n) = (v + ·) '' ⋃ n ∈ X, unitCube n := by
      rw [image_iUnion₂, Finset.set_biUnion_finset_image]
      exact iUnion₂_congr fun n _ => (image_add_unitCube n t).symm
    have h𝒬 : unitCube '' ↑(X.image (· + t)) = ((v + ·) '' ·) '' (unitCube '' X) := by
      rw [Finset.coe_image, image_image, image_image]
      exact image_congr fun n _ => (image_add_unitCube n t).symm
    rw [hS, h𝒬]
    have h := treeLength_image_le (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ ι) v).toAffineMap
      one_ne_zero (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ ι) v).lipschitz
      (S := ⋃ n ∈ X, unitCube n) (𝒬 := unitCube '' X)
    simpa [vadd_eq_add] using h
  refine le_antisymm (key X t) ?_
  have h := key (X.image (· + t)) (-t)
  rwa [Finset.image_image, show ((· + -t) ∘ (· + t) : (ι → ℤ) → ι → ℤ) = id from
    funext fun n => by simp, Finset.image_id] at h

/-! ### Scaling with the hull -/

/-- **Scaling with the hull, additive form** (CMP 116 (2.36) in the form `L d' ≤ d + C`). Group
the cubes of `ℤ^ι` into blocks of `Lᵈ` as in `treeLength_coarse_le`. Let `X'` be a set of blocks
containing the blocks of the cubes of `X` and contained in the blocks of the cubes touching `X`
(differing by at most `1` in every coordinate from a cube of `X`), such as the blocks of
Bałaban's hull `X̃`. Then `L d(X') ≤ d(X) + √d #X'`: a network of `X` scaled by `L⁻¹` lies in `X'`
and meets the blocks of `X`; each other block of `X'` touches a scaled cube of `X` met by the
network, and is reached inside it by a segment of length `≤ √d / L`. -/
theorem treeLength_coarse_hull_le {L : ℕ} (hL : 0 < L) {X X' : Finset (ι → ℤ)}
    (hXX' : ∀ n ∈ X, (fun i => n i / (L : ℤ)) ∈ X')
    (hX' : ∀ m ∈ X', ∃ n ∈ X, ∃ k : ι → ℤ, (∀ i, |k i - n i| ≤ 1) ∧
      (fun i => k i / (L : ℤ)) = m) :
    (L : ℝ≥0∞) * treeLength (⋃ m ∈ X', unitCube m) (unitCube '' X') ≤
      treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) +
        X'.card * ENNReal.ofReal √(Fintype.card ι) := by
  classical
  have hL₀ : (L : ℝ≥0) ≠ 0 := by exact_mod_cast hL.ne'
  set S' := ⋃ m ∈ X', unitCube m
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := (L : ℝ)⁻¹ • LinearMap.id
  have hf_apply : ⇑f = ((L : ℝ)⁻¹ • ·) := rfl
  have hf : LipschitzWith (L : ℝ≥0)⁻¹ f := by
    have := lipschitzWith_smul (β := EuclideanSpace ℝ ι) ((L : ℝ)⁻¹)
    rwa [nnnorm_inv, Real.nnnorm_natCast] at this
  have hfX : ∀ n ∈ X, f '' unitCube n ⊆ S' := fun n hn =>
    (hf_apply ▸ image_inv_smul_unitCube_subset hL n).trans
      (Finset.subset_set_biUnion_of_mem (hXX' n hn))
  set 𝒬₀ : Set (Set (EuclideanSpace ℝ ι)) := (f '' ·) '' (unitCube '' X)
  -- the scaled network of `X`
  have h₁ : treeLength S' 𝒬₀ ≤
      (L : ℝ≥0∞)⁻¹ * treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) := by
    calc treeLength S' 𝒬₀ ≤ treeLength (f '' ⋃ n ∈ X, unitCube n) 𝒬₀ := by
          refine treeLength_anti ?_
          rw [image_iUnion₂]
          exact iUnion₂_subset fun n hn => hfX n hn
      _ ≤ ((L : ℝ≥0)⁻¹ : ℝ≥0) * treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) :=
          treeLength_image_le f.toAffineMap (inv_ne_zero hL₀) hf
      _ = _ := by rw [ENNReal.coe_inv hL₀, ENNReal.coe_natCast]
  -- one segment of length `≤ √d / L` per block of `X'`
  have h₂ : treeLength S' (𝒬₀ ∪ unitCube '' X') ≤ treeLength S' 𝒬₀ +
      X'.card * ((L : ℝ≥0∞)⁻¹ * ENNReal.ofReal √(Fintype.card ι)) := by
    refine treeLength_union_image_le X' unitCube fun m hm => ?_
    obtain ⟨n, hn, k, hk, rfl⟩ := hX' m hm
    refine ⟨f '' unitCube n, mem_image_of_mem _ (mem_image_of_mem _ hn), ?_⟩
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    obtain ⟨hwn, hwk⟩ := toLp_max_mem_unitCube hk
    refine ⟨f _, image_inv_smul_unitCube_subset hL k (mem_image_of_mem _ hwk), ?_, ?_⟩
    · rw [← LinearMap.coe_toAffineMap, ← image_segment]
      exact (image_mono ((convex_unitCube n).segment_subset hx hwn)).trans (hfX n hn)
    · rw [hf_apply, edist_smul₀, nnnorm_inv, Real.nnnorm_natCast, ENNReal.smul_def, smul_eq_mul,
        ENNReal.coe_inv hL₀, ENNReal.coe_natCast, edist_dist]
      gcongr
      exact dist_le_sqrt_card_of_mem_unitCube hx hwn
  have hLtop : (L : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top L
  have hL0 : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast hL.ne'
  calc (L : ℝ≥0∞) * treeLength S' (unitCube '' X')
      ≤ L * treeLength S' (𝒬₀ ∪ unitCube '' X') := by
        gcongr
        exact treeLength_mono subset_union_right
    _ ≤ L * ((L : ℝ≥0∞)⁻¹ * treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) +
          X'.card * ((L : ℝ≥0∞)⁻¹ * ENNReal.ofReal √(Fintype.card ι))) := by
        gcongr
        exact h₂.trans (by gcongr)
    _ = (L * (L : ℝ≥0∞)⁻¹) * treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) +
          X'.card * ((L * (L : ℝ≥0∞)⁻¹) * ENNReal.ofReal √(Fintype.card ι)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hL0 hLtop, one_mul, one_mul]

/-- **Small domains have coarse hulls of size `0`.** In the setting of `treeLength_coarse_hull_le`,
if `d(X) + 2 < L` then `d(X') = 0`: every coordinate of the cubes of `X` ranges over at most
`L - 1` consecutive integers (`ofReal_abs_sub_le_treeLength_add_one`), so the cubes touching `X`
lie in two consecutive blocks per coordinate, and all blocks of `X'` share a corner. -/
theorem treeLength_coarse_hull_eq_zero {L : ℕ} {X X' : Finset (ι → ℤ)}
    (hXX' : ∀ n ∈ X, (fun i => n i / (L : ℤ)) ∈ X')
    (hX' : ∀ m ∈ X', ∃ n ∈ X, ∃ k : ι → ℤ, (∀ i, |k i - n i| ≤ 1) ∧
      (fun i => k i / (L : ℤ)) = m)
    (hsmall : treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 2 < L) :
    treeLength (⋃ m ∈ X', unitCube m) (unitCube '' X') = 0 := by
  classical
  have hL : (0 : ℤ) < L := by
    have : (0 : ℝ≥0∞) < L := lt_of_le_of_lt (by positivity) hsmall
    exact_mod_cast this
  have hX : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsmall
  -- the least corner in each coordinate
  choose a ha haX using fun i => X.exists_min_image (fun n => n i) hX
  -- every coordinate spreads over at most `L - 1` consecutive integers
  have hspread : ∀ n ∈ X, ∀ i, n i - a i i ≤ L - 2 := by
    intro n hn i
    have h := ofReal_abs_sub_le_treeLength_add_one (⋃ n ∈ X, unitCube n) hn (ha i) i
    have h' : ENNReal.ofReal |(n i : ℝ) - a i i| + 1 < ENNReal.ofReal L := by
      rw [ENNReal.ofReal_natCast]
      refine lt_of_le_of_lt ?_ hsmall
      calc ENNReal.ofReal |(n i : ℝ) - a i i| + 1 ≤
            treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1 + 1 := by gcongr
        _ = _ := by rw [add_assoc, one_add_one_eq_two]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (abs_nonneg _) zero_le_one,
      ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hL)] at h'
    have h'' : ((n i - a i i : ℤ) : ℝ) < L - 1 := by
      push_cast
      linarith [le_abs_self ((n i : ℝ) - a i i)]
    have : n i - a i i < (L : ℤ) - 1 := by exact_mod_cast h''
    omega
  -- the common corner of the blocks
  set z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (((a i i - 1) / L + 1 : ℤ) : ℝ))
  have hz : ∀ m ∈ X', z ∈ unitCube m := by
    intro m hm i
    obtain ⟨n, hn, k, hk, rfl⟩ := hX' m hm
    have hk' := abs_le.1 (hk i)
    have h₁ : (a i i - 1) / L ≤ k i / L :=
      Int.ediv_le_ediv hL (by have := haX i n hn; omega)
    have h₂ : k i / L ≤ (a i i - 1) / L + 1 := by
      calc k i / L ≤ (a i i - 1 + 1 * L) / L :=
            Int.ediv_le_ediv hL (by have := hspread n hn i; omega)
        _ = (a i i - 1) / L + 1 := Int.add_mul_ediv_right _ _ hL.ne'
    simp only [z]
    constructor
    · exact_mod_cast (by omega : k i / L ≤ (a i i - 1) / L + 1)
    · exact_mod_cast (by omega : (a i i - 1) / L + 1 ≤ k i / L + 1)
  obtain ⟨n₀, hn₀⟩ := hX
  refine treeLength_eq_zero_of_mem (x := z) ?_ ?_
  · exact Finset.subset_set_biUnion_of_mem (hXX' n₀ hn₀) (hz _ (hXX' n₀ hn₀))
  · rintro _ ⟨m, hm, rfl⟩
    exact hz m hm

/-- **Scaling with the hull, factor `2`** (CMP 116 (2.36): `2 d_k(Z) ≥ L d_{k+1}(Z')`, stated
there as "simple, but awkward" and not proved). In the setting of `treeLength_coarse_hull_le`,
`L d(X') ≤ 2 d(X)` once `L ≥ 3 √d 3ᵈ + 2`. Either `d(X) + 2 < L` and `d(X') = 0`
(`treeLength_coarse_hull_eq_zero`), or `d(X) ≥ L - 2` and the additive form with the volume bound
`#X' ≤ 3ᵈ (d(X') + 1)` gives `(L - C) d(X') ≤ d(X) + C`, `C = √d 3ᵈ`, whence `L d(X') ≤ 2 d(X)`
as soon as `L ≥ 3C + 2`. Whether the factor `2` holds for Bałaban's `L` (odd, `> 11`) is not
decided here. -/
theorem treeLength_coarse_hull_le_two_mul {L : ℕ}
    (hL : 3 * (√(Fintype.card ι) * 3 ^ Fintype.card ι) + 2 ≤ (L : ℝ)) {X X' : Finset (ι → ℤ)}
    (hXX' : ∀ n ∈ X, (fun i => n i / (L : ℤ)) ∈ X')
    (hX' : ∀ m ∈ X', ∃ n ∈ X, ∃ k : ι → ℤ, (∀ i, |k i - n i| ≤ 1) ∧
      (fun i => k i / (L : ℤ)) = m) :
    (L : ℝ≥0∞) * treeLength (⋃ m ∈ X', unitCube m) (unitCube '' X') ≤
      2 * treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) := by
  set ℓ := treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) with hℓ_def
  set δ := treeLength (⋃ m ∈ X', unitCube m) (unitCube '' X') with hδ_def
  set C : ℝ := √(Fintype.card ι) * 3 ^ Fintype.card ι with hC_def
  have hC : 0 ≤ C := by positivity
  have hLpos : 0 < L := by
    have : (0 : ℝ) < L := by linarith
    exact_mod_cast this
  rcases eq_or_ne ℓ ⊤ with hℓ | hℓ
  · rw [hℓ, ENNReal.mul_top two_ne_zero]
    exact le_top
  by_cases hsmall : ℓ + 2 < L
  · rw [show δ = 0 from treeLength_coarse_hull_eq_zero hXX' hX' hsmall, mul_zero]
    exact zero_le
  have hadd : (L : ℝ≥0∞) * δ ≤ ℓ + X'.card * ENNReal.ofReal √(Fintype.card ι) :=
    treeLength_coarse_hull_le hLpos hXX' hX'
  have hvol : (X'.card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι * (δ + 1) :=
    card_le_three_pow_mul_treeLength_add_one (⋃ m ∈ X', unitCube m) X'
  have hrhs : ℓ + X'.card * ENNReal.ofReal √(Fintype.card ι) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hℓ, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  have hδ : δ ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (by exact_mod_cast hLpos.ne')] at hadd
    exact hrhs (top_le_iff.1 hadd)
  -- real form of the two inequalities
  have hadd' : (L : ℝ) * δ.toReal ≤ ℓ.toReal + X'.card * √(Fintype.card ι) := by
    have := ENNReal.toReal_mono hrhs hadd
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_add hℓ
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      at this
  have hvol' : (X'.card : ℝ) ≤ 3 ^ Fintype.card ι * (δ.toReal + 1) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ENNReal.add_ne_top.2 ⟨hδ, ENNReal.one_ne_top⟩)) hvol
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_add hδ ENNReal.one_ne_top, ENNReal.toReal_one] at this
  have hlarge : (L : ℝ) ≤ ℓ.toReal + 2 := by
    rw [not_lt] at hsmall
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hℓ, ENNReal.ofNat_ne_top⟩) hsmall
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_add hℓ ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat] at this
  have hδ₀ : 0 ≤ δ.toReal := ENNReal.toReal_nonneg
  have hmain : (L : ℝ) * δ.toReal ≤ ℓ.toReal + C * (δ.toReal + 1) := by
    refine hadd'.trans ?_
    have := mul_le_mul_of_nonneg_right hvol' (Real.sqrt_nonneg (Fintype.card ι))
    rw [hC_def]
    nlinarith
  have hkey : 0 ≤ ((L : ℝ) - C) * (2 * ℓ.toReal - L * δ.toReal) := by
    nlinarith [mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) - 2 ≤ ℓ.toReal)
        (by linarith : (0 : ℝ) ≤ L - 2 * C),
      mul_nonneg (by positivity : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ L - 3 * C - 2)]
  have hreal : (L : ℝ) * δ.toReal ≤ 2 * ℓ.toReal := by
    have := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < L - C)).1 hkey
    linarith
  rw [← ENNReal.ofReal_toReal hδ, ← ENNReal.ofReal_toReal hℓ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg L), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Scaling with the hull, in the form `L d(X') ≤ (1 + C/L) d(X) + C`**, `C = 9ᵈ √d`, for every
`L ≥ 1`, in the setting of `treeLength_coarse_hull_le`: each block of `X'` lies within one block, in
every coordinate, of a block of `X`, so `#X' ≤ 3ᵈ #X_c` for the blocks `X_c` of `X`, and
`#X_c ≤ 3ᵈ (L⁻¹ d(X) + 1)` by the volume bound and `treeLength_coarse_le`. -/
theorem treeLength_coarse_hull_le_add_mul {L : ℕ} (hL : 0 < L) {X X' : Finset (ι → ℤ)}
    (hXX' : ∀ n ∈ X, (fun i => n i / (L : ℤ)) ∈ X')
    (hX' : ∀ m ∈ X', ∃ n ∈ X, ∃ k : ι → ℤ, (∀ i, |k i - n i| ≤ 1) ∧
      (fun i => k i / (L : ℤ)) = m) :
    (L : ℝ≥0∞) * treeLength (⋃ m ∈ X', unitCube m) (unitCube '' X') ≤
      treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) +
        9 ^ Fintype.card ι * ENNReal.ofReal √(Fintype.card ι) *
          ((L : ℝ≥0∞)⁻¹ * treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1) := by
  classical
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  have hLpos : (0 : ℤ) < L := by exact_mod_cast hL
  set Xc := X.image fun n i => n i / (L : ℤ)
  have hsub : X' ⊆
      Xc.biUnion fun m => Fintype.piFinset fun i => Finset.Icc (m i - 1) (m i + 1) := by
    intro m hm
    obtain ⟨n, hn, k, hk, rfl⟩ := hX' m hm
    refine Finset.mem_biUnion.2 ⟨fun i => n i / L, Finset.mem_image_of_mem _ hn,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
    · have := abs_le.1 (hk i)
      calc n i / L - 1 = (n i + (-1) * L) / L := by rw [Int.add_mul_ediv_right _ _ hL']; ring
        _ ≤ k i / L := Int.ediv_le_ediv hLpos (by nlinarith)
    · have := abs_le.1 (hk i)
      calc k i / L ≤ (n i + 1 * L) / L := Int.ediv_le_ediv hLpos (by nlinarith)
        _ = n i / L + 1 := Int.add_mul_ediv_right _ _ hL'
  have hcard : (X'.card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι * Xc.card := by
    have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h3 : ∀ m ∈ Xc, (Fintype.piFinset fun i => Finset.Icc (m i - 1) (m i + 1)).card =
        3 ^ Fintype.card ι := fun m _ => by
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc]
      rw [Finset.prod_congr rfl fun i _ => (by omega : (m i + 1 + 1 - (m i - 1)).toNat = 3),
        Finset.prod_const, Finset.card_univ]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm] at h
    exact_mod_cast h
  have hXc : (Xc.card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι *
      ((L : ℝ≥0∞)⁻¹ * treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1) :=
    (card_le_three_pow_mul_treeLength_add_one _ Xc).trans
      (by gcongr; exact treeLength_coarse_le hL X)
  refine (treeLength_coarse_hull_le hL hXX' hX').trans (add_le_add le_rfl ?_)
  calc (X'.card : ℝ≥0∞) * ENNReal.ofReal √(Fintype.card ι)
      ≤ 3 ^ Fintype.card ι * (3 ^ Fintype.card ι *
          ((L : ℝ≥0∞)⁻¹ * treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1)) *
        ENNReal.ofReal √(Fintype.card ι) := by
        gcongr
        exact hcard.trans (by gcongr)
    _ = _ := by
        rw [show (9 : ℝ≥0∞) ^ Fintype.card ι = 3 ^ Fintype.card ι * 3 ^ Fintype.card ι by
          rw [← mul_pow]; norm_num]
        ring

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

/-- **Attaching a wall-adjacent cube costs at most `1`.** If the cube of `i` shares a wall with
the cube of some `j ∈ X`, then `d(insert i X) ≤ d(X) + 1`: from any point `y` of the network in
the cube of `j`, the unit segment `[y, y + (i - j)]` reaches the cube of `i` inside both cubes. -/
theorem treeLength_insert_le_add_one {X : Finset (ι → ℤ)} {i j : ι → ℤ} (hj : j ∈ X)
    (hij : (addCayley (Set.range fun l : ι => Pi.single l (1 : ℤ))).Adj j i) :
    treeLength (⋃ n ∈ insert i X, unitCube n) (unitCube '' ↑(insert i X)) ≤
      treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) + 1 := by
  have hji : ∑ k, |i k - j k| = 1 := sum_abs_sub_eq_one_of_adj hij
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
  rw [Finset.coe_insert, image_insert_eq]
  refine treeLength_insert_le (Q₀ := unitCube j) ?_
    (mem_image_of_mem _ (Finset.mem_coe.2 hj)) ?_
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

/-- **Upper bound** (the second half of CMP 116 (2.30)): a wall-connected set of `N` cubes has
tree length at most `N - 1`. The cubes are attached one at a time, each by a unit segment from a
point of the network in an adjacent cube (`treeLength_insert_le_add_one`). -/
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
    rw [Finset.card_insert_of_notMem hiΛ, Nat.cast_add, Nat.cast_one]
    calc _ ≤ treeLength (⋃ n ∈ Λ, unitCube n) (unitCube '' Λ) + 1 + 1 := by
          gcongr
          exact treeLength_insert_le_add_one hj hij.symm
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

/-- **Bałaban's family sum for the linear size** (CMP 116 (2.29)) on `ℤᵈ`, `d = #ι ≥ 1`. Let `𝒞` be
a finite family of wall-connected sets of cubes. If `0 ≤ α ≤ e^{-3ᵈ K}`, `κ ≥ 2 κ₃` and
`κ ≥ 2·3ᵈ K`, with `κ₃ = 3ᵈ (2 log 2d + 1)` and `K = e^{κ₃} / (4d² (e - 1))`, then for every `Y₀`,
summing over the subfamilies `D ⊆ 𝒞` with union `Y₀`,
`∑_D ∏_{Y ∈ D} α e^{-κ d(Y)} ≤ 1`. Bałaban's sum is the case `𝒞` = the wall-connected subsets of
`Y₀`, with `α₆`, `δκ` for `α`, `κ`. This is `SimpleGraph.sum_cover_prod_exp_neg_mul_le_one` for the
wall graph (degree `2d`) and the volume bound `#Y ≤ 3ᵈ (d(Y) + 1)`. -/
theorem sum_cover_prod_exp_neg_mul_treeLength_le_one [Nonempty ι]
    {𝒞 : Finset (Finset (ι → ℤ))}
    (h𝒞 : ∀ Y ∈ 𝒞, ((addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ))).induce
      (Y : Set (ι → ℤ))).Connected) {α κ : ℝ} (hα₀ : 0 ≤ α)
    (hα : α ≤ Real.exp (-3 ^ Fintype.card ι *
      (Real.exp (3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1)) /
        (4 * Fintype.card ι ^ 2 * (Real.exp 1 - 1)))))
    (hκ₀ : 2 * (3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1)) ≤ κ)
    (hκ : 2 * 3 ^ Fintype.card ι *
      (Real.exp (3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1)) /
        (4 * Fintype.card ι ^ 2 * (Real.exp 1 - 1))) ≤ κ)
    (Y₀ : Finset (ι → ℤ)) :
    ∑ D ∈ 𝒞.powerset with D.biUnion id = Y₀, ∏ Y ∈ D,
      α * Real.exp (-κ * (treeLength (⋃ n ∈ Y, unitCube n) (unitCube '' Y)).toReal) ≤ 1 := by
  have hcast : ((2 * Fintype.card ι : ℕ) : ℝ) = 2 * Fintype.card ι := by push_cast; ring
  have hsq : ((2 : ℝ) * Fintype.card ι) ^ 2 = 4 * Fintype.card ι ^ 2 := by ring
  refine SimpleGraph.sum_cover_prod_exp_neg_mul_le_one (Δ := 2 * Fintype.card ι)
    (c := 3 ^ Fintype.card ι) (by have := Fintype.card_pos (α := ι); omega)
    (fun v => degree_addCayley_range_single_le v) h𝒞
    (fun Y => (treeLength (⋃ n ∈ Y, unitCube n) (unitCube '' Y)).toReal)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun Y hY => card_le_three_pow_mul_toReal_treeLength_add_one (h𝒞 Y hY)) hα₀ ?_ ?_ ?_ Y₀
  · rwa [hcast, hsq]
  · rwa [hcast]
  · rwa [hcast, hsq]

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

/-! ### Bałaban's hull -/

/-- **Bałaban's scaling inequality with the hull** (CMP 116 (2.36): `2 d_k(Z) ≥ L d_{k+1}(Z')`,
`Z'` the least union of `L`-blocks containing the hull `Z̃` of `Z`, the union of the cubes of side
`3` concentric with the cubes of `Z`), for `L ≥ 3 √d 3ᵈ + 2`. The blocks of the hull are
`⌊k / L⌋` for `k` within `1` of a cube of `X` in every coordinate. Bałaban leaves (2.36) unproved
("simple, but awkward … considering locally many possible cases"); the constant here is the one
`treeLength_coarse_hull_le_two_mul` gives, and the additive form `treeLength_coarse_hull_le`
holds for every `L ≥ 1`. -/
theorem treeLength_coarse_hull_le_two_mul_of_hull {L : ℕ}
    (hL : 3 * (√(Fintype.card ι) * 3 ^ Fintype.card ι) + 2 ≤ (L : ℝ)) (X : Finset (ι → ℤ)) :
    (L : ℝ≥0∞) *
      treeLength (⋃ m ∈ (X.biUnion fun n => Fintype.piFinset fun i => Finset.Icc (n i - 1)
          (n i + 1)).image (fun k i => k i / (L : ℤ)), unitCube m)
        (unitCube '' ↑((X.biUnion fun n => Fintype.piFinset fun i => Finset.Icc (n i - 1)
          (n i + 1)).image (fun k i => k i / (L : ℤ)))) ≤
      2 * treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) := by
  refine treeLength_coarse_hull_le_two_mul hL (fun n hn => ?_) fun m hm => ?_
  · refine Finset.mem_image.2 ⟨n, Finset.mem_biUnion.2 ⟨n, hn, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn, hkn⟩ := Finset.mem_biUnion.1 hk
    refine ⟨n, hn, k, fun i => ?_, rfl⟩
    have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hkn i)
    exact abs_le.2 ⟨by omega, by omega⟩

end EuclideanSpace
