/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Grid
public import Mathlib.Data.ZMod.Basic

/-!
# The cells of a periodic grid, their reflection group, and periodised functions

On `ℝ^ι` with the grid of side `a > 0` and period `2Na` in every direction, the open cells are
indexed by `c ∈ (ℤ/2N)^ι` (`EuclideanSpace.gridOpenCell a c`, the open boxes
`∏ (a k_μ, a (k_μ + 1))` with `k ≡ c`). The isometry `gridCellMap a c₀ c` carries the cell `c₀`
onto `c`: in each direction a translation by `a (c - c₀)` if `c - c₀` is even, the reflection
`t ↦ a (c₀ + c + 1) - t` if it is odd ([Y] §3.5, the cell-reflection group).

The **periodisation** of a function `f` of the cell `c₀` over a set `A` of cells is
`∑_{c ∈ A} f ∘ ω_c⁻¹` (`EuclideanSpace.gridPeriodise`, `ω_c⁻¹ = gridCellMap a c c₀`). For `f`
periodic and vanishing off the open cell `c₀`, and `A` nonempty:

* `gridPeriodise_eq_zero_of_not_mem`: the periodisation vanishes off the open cells of `A`;
* `norm_gridPeriodise_le_iff`: it has the bounds of `f`;
* `lipschitzWith_gridPeriodise_iff`: **it has the Lipschitz constants of `f`**
  (`LipschitzWith.of_gridBox`: it vanishes on the grid hyperplanes and agrees on every closed box
  with an isometric copy of `f` or with `0`).

This is [Y] Lemma 3.12 (iii): `‖h^±‖_♯ = ‖f‖_♯` for `h^± = ∑_{sgn 𝔤 = ±} f ∘ 𝔤⁻¹`, any norm
`‖·‖_♯ = max {‖·‖_∞, c Lip}`.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §3.5, §3.6, Lemma 3.12 (iii).
-/

@[expose] public section

open Set Metric
open scoped NNReal

namespace EuclideanSpace

variable {ι : Type*} {N : ℕ}

/-- **The open cell `c`** of the grid of side `a` with `2N` cells per period: the open boxes
`∏_μ (a k_μ, a (k_μ + 1))` with `k ≡ c (mod 2N)`. -/
def gridOpenCell (a : ℝ) (c : ι → ZMod (2 * N)) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ μ, ∃ k : ℤ, (k : ZMod (2 * N)) = c μ ∧ a * k < x μ ∧ x μ < a * (k + 1)}

/-- One coordinate of the cell map carrying the cell `b` onto `b'`. -/
noncomputable def gridCellCoord (a : ℝ) (b b' : ZMod (2 * N)) (t : ℝ) : ℝ :=
  if Even (b' - b).val then t + a * (b' - b).val else a * (b.val + b'.val + 1) - t

/-- **The cell map** carrying the cell `c₀` onto `c`, coordinatewise `gridCellCoord`. -/
noncomputable def gridCellMap (a : ℝ) (c₀ c : ι → ZMod (2 * N)) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ gridCellCoord a (c₀ μ) (c μ) (x μ)

theorem gridCellMap_apply (a : ℝ) (c₀ c : ι → ZMod (2 * N)) (x : EuclideanSpace ℝ ι) (μ : ι) :
    gridCellMap a c₀ c x μ = gridCellCoord a (c₀ μ) (c μ) (x μ) :=
  rfl

/-- The cell map is an isometry. -/
theorem dist_gridCellMap [Fintype ι] (a : ℝ) (c₀ c : ι → ZMod (2 * N)) (x y : EuclideanSpace ℝ ι) :
    dist (gridCellMap a c₀ c x) (gridCellMap a c₀ c y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [gridCellMap_apply, gridCellMap_apply, gridCellCoord, gridCellCoord, Real.dist_eq,
    Real.dist_eq]
  split_ifs
  · ring_nf
  · rw [show a * ((c₀ μ).val + (c μ).val + 1) - x μ - (a * ((c₀ μ).val + (c μ).val + 1) - y μ) =
      -(x μ - y μ) by ring, abs_neg]

/-- The cell map carries the grid hyperplanes into themselves. -/
theorem gridCellMap_mem_gridPlanes {a : ℝ} (c₀ c : ι → ZMod (2 * N)) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ gridPlanes a) : gridCellMap a c₀ c x ∈ gridPlanes a := by
  obtain ⟨μ, k, hk⟩ := hx
  refine ⟨μ, ?_⟩
  rw [gridCellMap_apply, gridCellCoord, hk]
  split_ifs
  · exact ⟨k + (c μ - c₀ μ).val, by push_cast; ring⟩
  · exact ⟨(c₀ μ).val + (c μ).val + 1 - k, by push_cast; ring⟩

/-- The hyperplanes meet no open cell. -/
theorem not_mem_gridOpenCell_of_mem_gridPlanes {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ gridPlanes a) (c : ι → ZMod (2 * N)) : x ∉ gridOpenCell a c := by
  obtain ⟨μ, k, hk⟩ := hx
  intro hc
  obtain ⟨k', -, h1, h2⟩ := hc μ
  rw [hk] at h1 h2
  have h1' : (k' : ℝ) < k := lt_of_mul_lt_mul_left h1 ha.le
  have h2' : (k : ℝ) < k' + 1 := lt_of_mul_lt_mul_left h2 ha.le
  have : k' < k := by exact_mod_cast h1'
  have : k < k' + 1 := by exact_mod_cast h2'
  omega

/-- Different open cells are disjoint. -/
theorem eq_of_mem_gridOpenCell {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ ι}
    {c c' : ι → ZMod (2 * N)} (hc : x ∈ gridOpenCell a c) (hc' : x ∈ gridOpenCell a c') :
    c = c' := by
  funext μ
  obtain ⟨k, hk, h1, h2⟩ := hc μ
  obtain ⟨k', hk', h1', h2'⟩ := hc' μ
  rw [← hk, ← hk']
  have e1 : (k : ℝ) < k' + 1 := lt_of_mul_lt_mul_left (h1.trans h2') ha.le
  have e2 : (k' : ℝ) < k + 1 := lt_of_mul_lt_mul_left (h1'.trans h2) ha.le
  have : k < k' + 1 := by exact_mod_cast e1
  have : k' < k + 1 := by exact_mod_cast e2
  have : k = k' := by omega
  rw [this]

/-- A point of a closed box is on a hyperplane or in the open cell of the box. -/
theorem mem_gridPlanes_or_mem_gridOpenCell {a : ℝ} {k : ι → ℤ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ gridBox a k) :
    x ∈ gridPlanes a ∨ x ∈ gridOpenCell a (N := N) fun μ ↦ (k μ : ZMod (2 * N)) := by
  by_cases h : x ∈ gridPlanes a
  · exact .inl h
  refine .inr fun μ ↦ ⟨k μ, rfl, ?_, ?_⟩
  · refine lt_of_le_of_ne (hx μ).1 fun he ↦ h ⟨μ, k μ, he.symm⟩
  · refine lt_of_le_of_ne (hx μ).2 fun he ↦ h ⟨μ, k μ + 1, by rw [he]; push_cast; ring⟩

variable [NeZero N]

/-- **The cell map carries the open cell `c` onto `c₀`** when it is `gridCellMap a c c₀`: a point
whose image lies in the open cell `c₀` lies in the open cell `c`. -/
theorem mem_gridOpenCell_of_gridCellMap_mem {a : ℝ} {c₀ c : ι → ZMod (2 * N)}
    {x : EuclideanSpace ℝ ι} (hx : gridCellMap a c c₀ x ∈ gridOpenCell a c₀) :
    x ∈ gridOpenCell a c := by
  intro μ
  obtain ⟨k, hk, h1, h2⟩ := hx μ
  rw [gridCellMap_apply, gridCellCoord] at h1 h2
  split_ifs at h1 h2
  · refine ⟨k - (c₀ μ - c μ).val, ?_, ?_, ?_⟩
    · push_cast
      rw [ZMod.natCast_zmod_val, hk]
      ring
    · push_cast; linarith
    · push_cast; linarith
  · refine ⟨(c μ).val + (c₀ μ).val - k, ?_, ?_, ?_⟩
    · push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hk]
      ring
    · push_cast; linarith
    · push_cast; linarith

theorem gridCellCoord_gridCellCoord (a : ℝ) (b b' : ZMod (2 * N)) (t : ℝ) :
    ∃ m : ℤ, gridCellCoord a b' b (gridCellCoord a b b' t) = t + 2 * N * a * m := by
  unfold gridCellCoord
  by_cases h : Even (b' - b).val
  · have h' : Even (b - b').val := by
      rcases eq_or_ne (b' - b) 0 with h0 | h0
      · simp [show b - b' = -(b' - b) by ring, h0]
      · have : NeZero (b' - b) := ⟨h0⟩
        rw [show b - b' = -(b' - b) by ring, ZMod.val_neg_of_ne_zero,
          Nat.even_sub (ZMod.val_lt (b' - b)).le]
        simp only [h, iff_true]
        rw [Nat.even_mul]; exact .inl even_two
    rw [ite_eq_left h', ite_eq_left h]
    have hz : (((b' - b).val + (b - b').val : ℕ) : ZMod (2 * N)) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hz
    refine ⟨q, ?_⟩
    have : ((b' - b).val : ℝ) + (b - b').val = 2 * N * q := by exact_mod_cast hq
    linear_combination a * this
  · have h' : ¬ Even (b - b').val := by
      intro h'
      apply h
      rcases eq_or_ne (b - b') 0 with h0 | h0
      · simp [show b' - b = -(b - b') by ring, h0]
      · have : NeZero (b - b') := ⟨h0⟩
        rw [show b' - b = -(b - b') by ring, ZMod.val_neg_of_ne_zero,
          Nat.even_sub (ZMod.val_lt (b - b')).le]
        simp only [h', iff_true]
        rw [Nat.even_mul]; exact .inl even_two
    rw [ite_eq_right h', ite_eq_right h]
    exact ⟨0, by push_cast; ring⟩

/-- Going to a cell and back is a translation by periods. -/
theorem exists_gridCellMap_gridCellMap (a : ℝ) (c₀ c : ι → ZMod (2 * N))
    (x : EuclideanSpace ℝ ι) : ∃ m : ι → ℤ, gridCellMap a c c₀ (gridCellMap a c₀ c x) =
      x + WithLp.toLp 2 (fun μ ↦ 2 * N * a * m μ) := by
  choose m hm using fun μ ↦ gridCellCoord_gridCellCoord a (c₀ μ) (c μ) (x μ)
  refine ⟨m, ?_⟩
  ext μ
  simp only [gridCellMap_apply, PiLp.add_apply]
  rw [hm μ]

variable {F : Type*} [SeminormedAddCommGroup F]

/-- **The periodisation over the cells `A`** of a function of the cell `c₀`:
`∑_{c ∈ A} f ∘ ω_c⁻¹`, `ω_c⁻¹ = gridCellMap a c c₀`. -/
noncomputable def gridPeriodise (a : ℝ) (c₀ : ι → ZMod (2 * N)) (A : Finset (ι → ZMod (2 * N)))
    (f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) : F :=
  ∑ c ∈ A, f (gridCellMap a c c₀ x)

variable {a : ℝ} {c₀ : ι → ZMod (2 * N)} {A : Finset (ι → ZMod (2 * N))}
  {f : EuclideanSpace ℝ ι → F}

open Classical in
/-- In the open cell `c`, only the copy of index `c` survives. -/
theorem gridPeriodise_eq_of_mem (ha : 0 < a) (hf : ∀ x ∉ gridOpenCell a c₀, f x = 0)
    {c : ι → ZMod (2 * N)} {x : EuclideanSpace ℝ ι} (hx : x ∈ gridOpenCell a c) :
    gridPeriodise a c₀ A f x = if c ∈ A then f (gridCellMap a c c₀ x) else 0 := by
  have hzero : ∀ c' ≠ c, f (gridCellMap a c' c₀ x) = 0 := fun c' hc' ↦
    hf _ fun h ↦ hc' (eq_of_mem_gridOpenCell ha (mem_gridOpenCell_of_gridCellMap_mem h) hx)
  unfold gridPeriodise
  split_ifs with hc
  · exact Finset.sum_eq_single_of_mem c hc fun c' _ hc' ↦ hzero c' hc'
  · exact Finset.sum_eq_zero fun c' hc' ↦ hzero c' fun h ↦ hc (h ▸ hc')

omit [NeZero N] in
/-- The periodisation vanishes on the grid hyperplanes. -/
theorem gridPeriodise_eq_zero_of_mem_gridPlanes (ha : 0 < a)
    (hf : ∀ x ∉ gridOpenCell a c₀, f x = 0) {x : EuclideanSpace ℝ ι} (hx : x ∈ gridPlanes a) :
    gridPeriodise a c₀ A f x = 0 :=
  Finset.sum_eq_zero fun c _ ↦ hf _
    (not_mem_gridOpenCell_of_mem_gridPlanes ha (gridCellMap_mem_gridPlanes c c₀ hx) c₀)

/-- **The periodisation vanishes off the open cells of `A`.** -/
theorem gridPeriodise_eq_zero_of_not_mem (hf : ∀ x ∉ gridOpenCell a c₀, f x = 0)
    {x : EuclideanSpace ℝ ι} (hx : ∀ c ∈ A, x ∉ gridOpenCell a c) :
    gridPeriodise a c₀ A f x = 0 :=
  Finset.sum_eq_zero fun c hc ↦ hf _ fun h ↦ hx c hc (mem_gridOpenCell_of_gridCellMap_mem h)

omit [NeZero N] in
/-- The open cells are periodic. -/
theorem add_period_mem_gridOpenCell_iff {c : ι → ZMod (2 * N)} {x : EuclideanSpace ℝ ι}
    (m : ι → ℤ) : x + WithLp.toLp 2 (fun μ ↦ 2 * N * a * m μ) ∈ gridOpenCell a c ↔
      x ∈ gridOpenCell a c := by
  have hcast : ∀ (k : ℤ) (j : ℤ), ((k + 2 * N * j : ℤ) : ZMod (2 * N)) = (k : ZMod (2 * N)) :=
    fun k j ↦ by
      push_cast
      rw [show ((2 : ZMod (2 * N)) * N) = ((2 * N : ℕ) : ZMod (2 * N)) by push_cast; ring,
        ZMod.natCast_self, zero_mul, add_zero]
  constructor
  · intro h μ
    obtain ⟨k, hk, h1, h2⟩ := h μ
    simp only [PiLp.add_apply] at h1 h2
    refine ⟨k + 2 * N * (-m μ), by rw [hcast, hk], ?_, ?_⟩ <;> push_cast <;> linarith
  · intro h μ
    obtain ⟨k, hk, h1, h2⟩ := h μ
    refine ⟨k + 2 * N * m μ, by rw [hcast, hk], ?_, ?_⟩ <;>
      simp only [PiLp.add_apply] <;> push_cast <;> linarith

/-- On the closed cell `c₀`, `f` is recovered from its periodisation through the cell map onto a
cell of `A`. -/
theorem gridPeriodise_gridCellMap (ha : 0 < a) (hf : ∀ x ∉ gridOpenCell a c₀, f x = 0)
    (hper : ∀ x (m : ι → ℤ), f (x + WithLp.toLp 2 (fun μ ↦ 2 * N * a * m μ)) = f x)
    {c : ι → ZMod (2 * N)} (hc : c ∈ A) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ gridOpenCell a c₀ ∨ x ∈ gridPlanes a) :
    gridPeriodise a c₀ A f (gridCellMap a c₀ c x) = f x := by
  rcases hx with hx | hx
  · obtain ⟨m, hm⟩ := exists_gridCellMap_gridCellMap a c₀ c x
    have hx' : gridCellMap a c₀ c x ∈ gridOpenCell a c :=
      mem_gridOpenCell_of_gridCellMap_mem (by rw [hm, add_period_mem_gridOpenCell_iff]; exact hx)
    rw [gridPeriodise_eq_of_mem ha hf hx', ite_eq_left hc, hm, hper]
  · rw [gridPeriodise_eq_zero_of_mem_gridPlanes ha hf (gridCellMap_mem_gridPlanes c₀ c hx),
      hf x (not_mem_gridOpenCell_of_mem_gridPlanes ha hx c₀)]

open Classical in
/-- On a closed box of the grid, the periodisation is the copy of the index of the box, or `0`. -/
theorem gridPeriodise_eq_of_mem_gridBox (ha : 0 < a) (hf : ∀ x ∉ gridOpenCell a c₀, f x = 0)
    {k : ι → ℤ} {x : EuclideanSpace ℝ ι} (hx : x ∈ gridBox a k) :
    gridPeriodise a c₀ A f x = if (fun μ ↦ (k μ : ZMod (2 * N))) ∈ A then
      f (gridCellMap a (fun μ ↦ (k μ : ZMod (2 * N))) c₀ x) else 0 := by
  rcases mem_gridPlanes_or_mem_gridOpenCell (N := N) hx with hp | hc
  · rw [gridPeriodise_eq_zero_of_mem_gridPlanes ha hf hp]
    split_ifs
    · exact (hf _ (not_mem_gridOpenCell_of_mem_gridPlanes ha
        (gridCellMap_mem_gridPlanes _ c₀ hp) c₀)).symm
    · rfl
  · exact gridPeriodise_eq_of_mem ha hf hc

theorem mem_gridBox_floor {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ ι) :
    x ∈ gridBox a fun μ ↦ ⌊x μ / a⌋ := fun μ ↦ by
  constructor
  · have := Int.floor_le (x μ / a)
    rw [le_div_iff₀ ha] at this
    linarith
  · have := (Int.lt_floor_add_one (x μ / a)).le
    rw [div_le_iff₀ ha] at this
    linarith

/-- **The periodisation has the bounds of `f`** ([Y] Lemma 3.12 (iii), the supremum norm). -/
theorem norm_gridPeriodise_le_iff (ha : 0 < a) (hf : ∀ x ∉ gridOpenCell a c₀, f x = 0)
    (hper : ∀ x (m : ι → ℤ), f (x + WithLp.toLp 2 (fun μ ↦ 2 * N * a * m μ)) = f x)
    (hA : A.Nonempty) {C : ℝ} (hC : 0 ≤ C) :
    (∀ x, ‖gridPeriodise a c₀ A f x‖ ≤ C) ↔ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨c, hc⟩ := hA
  constructor
  · intro h x
    by_cases hx : x ∈ gridOpenCell a c₀
    · rw [← gridPeriodise_gridCellMap ha hf hper hc (.inl hx)]
      exact h _
    · rw [hf x hx, norm_zero]
      exact hC
  · intro h x
    rw [gridPeriodise_eq_of_mem_gridBox ha hf (mem_gridBox_floor ha x)]
    split_ifs
    · exact h _
    · rw [norm_zero]; exact hC

/-- **The periodisation has the Lipschitz constants of `f`** ([Y] Lemma 3.12 (iii)). -/
theorem lipschitzWith_gridPeriodise_iff [Fintype ι] (ha : 0 < a)
    (hf : ∀ x ∉ gridOpenCell a c₀, f x = 0)
    (hper : ∀ x (m : ι → ℤ), f (x + WithLp.toLp 2 (fun μ ↦ 2 * N * a * m μ)) = f x)
    (hA : A.Nonempty) (K : ℝ≥0) :
    LipschitzWith K (gridPeriodise a c₀ A f) ↔ LipschitzWith K f := by
  obtain ⟨c, hc⟩ := hA
  constructor
  · intro hP
    refine LipschitzWith.of_gridBox ha
      (fun x hx ↦ hf x (not_mem_gridOpenCell_of_mem_gridPlanes ha hx c₀)) fun k x hx y hy ↦ ?_
    by_cases hk : (fun μ ↦ (k μ : ZMod (2 * N))) = c₀
    · have hmem : ∀ z ∈ gridBox a k, z ∈ gridOpenCell a c₀ ∨ z ∈ gridPlanes a := fun z hz ↦ by
        rcases mem_gridPlanes_or_mem_gridOpenCell (N := N) hz with h | h
        · exact .inr h
        · exact .inl (hk ▸ h)
      rw [← gridPeriodise_gridCellMap ha hf hper hc (hmem x hx),
        ← gridPeriodise_gridCellMap ha hf hper hc (hmem y hy), ← dist_gridCellMap a c₀ c x y]
      exact hP.dist_le_mul _ _
    · have hzero : ∀ z ∈ gridBox a k, f z = 0 := fun z hz ↦ by
        refine hf z fun h ↦ ?_
        rcases mem_gridPlanes_or_mem_gridOpenCell (N := N) hz with h' | h'
        · exact not_mem_gridOpenCell_of_mem_gridPlanes ha h' c₀ h
        · exact hk (eq_of_mem_gridOpenCell ha h' h)
      rw [hzero x hx, hzero y hy, dist_self]
      positivity
  · intro hF
    refine LipschitzWith.of_gridBox ha (fun x hx ↦ gridPeriodise_eq_zero_of_mem_gridPlanes ha hf hx)
      fun k x hx y hy ↦ ?_
    rw [gridPeriodise_eq_of_mem_gridBox ha hf hx, gridPeriodise_eq_of_mem_gridBox ha hf hy]
    split_ifs
    · rw [← dist_gridCellMap a _ c₀ x y]
      exact hF.dist_le_mul _ _
    · rw [dist_self]
      positivity

end EuclideanSpace
