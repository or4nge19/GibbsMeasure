/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Face
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reflection
public import Mathlib.Data.Int.Interval

/-!
# Height windows of a cubical complex: collars of levels and slab windows

Let `h : X →+ ℤ` be an integer height on the sites of a cubical complex with unit steps `e`; the
step `e i` raises the height by `h (e i)`. The vertices of the cell `x + [0,1]^I` have heights in
`[heightMin c, heightMax c]`, `heightMin c = h x + ∑_{i ∈ I} min 0 (h (e i))` and
`heightMax c = h x + ∑_{i ∈ I} max 0 (h (e i))`, and faces lie in the range of the cell
(`heightMin_le_heightMin_face`, `heightMax_face_le_heightMax`).

* `heightWindow h e lo hi k`: the `k`-cells all of whose vertices have heights in `[lo, hi]`;
  it is closed under faces (`face_mem_heightWindow`), and finite when the fibres of `h` are
  (`finite_heightWindow`): the sites of its cells have heights in `[lo, hi]`.
* `collar h e a δ k = heightWindow h e (a - δ) (a + δ) k`: **the collar of the level `a`**. When the
  span `∑ᵢ |h (e i)|` of the cells is at most `δ + 1`, every cell cut by the level `a` lies in its
  collar (`mem_collar_of_lt_of_lt`).
* `slabWindow h e δ a a' k`: **the slab window between the levels `a < a'`**, the cells of
  `[a, a']` in neither collar.

For a chain of levels `a₀ < ⋯ < a_r` with gaps `a_{j+1} - a_j > 2δ`, the collars and the slab
windows partition the cells of `[a₀ - δ, a_r + δ]` (`mem_collar_or_mem_slabWindow_chain`,
`disjoint_collar_collar`, `disjoint_slabWindow_collar`, `disjoint_slabWindow_slabWindow`); the
faces of a collar cell are collar cells, and those of a slab window cell lie in the slab window or
in one of its two collars (`face_mem_slabWindow_or`).

A translation by `v` shifts all heights by `h v` (`heightMin_translate`,
`mem_heightWindow_translate`), and a lattice reflection in the level `a` (`h (θ x) = 2a - h x`)
reflects them
(`heightMin_cellMap`, `heightMax_cellMap`): it preserves the collar of `a`
(`cellMap_mem_collar`) and exchanges the slab windows on its two sides
(`cellMap_mem_slabWindow`).

## Role: the mirror data of the slab operators

These are the cell classes of the slab operators of a mirror family on the cylinder
`ℤⁿ⁺¹ ⧸ Γ_∥` ([LP1] §4, `thm:slab-operators`), `h` the doubled height `(2 / |n|²) n · x` along an
integer normal `n` (the admissible levels are the integers). The mirror data at a level is the
configuration of its collar; the collar is closed under faces, so its plaquettes read only collar
links, and invariant under the reflection in the level. This departs from [LP1], whose mirror space
`ℋ(c) = L²(Y_c, μ_c)` keeps only the cells in the mirror and replaces the cut cells by the dual
angles and integers `(ϑ, k)` of the photon gluing identity `eq:slab-photon-gluing`: with collars,
composition and trace of slab kernels are Fubini's theorem, as for the coordinate slices of
`Model/AbelianGauge/SlabTrace` (a coordinate site plane cuts no cell, and its collar of
half-width `1` in doubled heights is the slice), and no gluing identity is needed. Collars of
consecutive levels are disjoint when the slab heights exceed `2δ`; for the diagonal and coordinate
mirror families `δ = 1` and slab heights `≥ 3` suffice, which every slab height of [LP1]
(`h ≥ 18` and the exceptional heights `h + s`) satisfies. The statements of [LP1] about the
functional (`eq:slab-trace`, `eq:sides-slab-norm`, `eq:sides-holder`) do not involve the mirror
spaces.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`subsec:slab-kernels`, the cell classes `𝓜ʲ(c)`, `𝓧ʲ(c)`, `𝓑ʲ(c, c')`).
-/

@[expose] public section

open Finset

namespace CubicalCell

variable {X ι : Type*} [AddCommGroup X] (h : X →+ ℤ) (e : ι → X) {k : ℕ}

/-- **The least height of the vertices of a cell**: `h x + ∑_{i ∈ I} min 0 (h (e i))` on the cube
`x + [0,1]^I`. -/
def heightMin (c : CubicalCell X ι k) : ℤ :=
  h c.site + ∑ i ∈ (c.dirs : Finset ι), min 0 (h (e i))

/-- **The greatest height of the vertices of a cell**: `h x + ∑_{i ∈ I} max 0 (h (e i))`. -/
def heightMax (c : CubicalCell X ι k) : ℤ :=
  h c.site + ∑ i ∈ (c.dirs : Finset ι), max 0 (h (e i))

theorem heightMin_le_site (c : CubicalCell X ι k) : c.heightMin h e ≤ h c.site := by
  have : ∑ i ∈ (c.dirs : Finset ι), min 0 (h (e i)) ≤ 0 := sum_nonpos fun _ _ ↦ min_le_left _ _
  simp only [heightMin]
  omega

theorem site_le_heightMax (c : CubicalCell X ι k) : h c.site ≤ c.heightMax h e := by
  have : 0 ≤ ∑ i ∈ (c.dirs : Finset ι), max 0 (h (e i)) := sum_nonneg fun _ _ ↦ le_max_left _ _
  simp only [heightMax]
  omega

theorem heightMin_le_heightMax (c : CubicalCell X ι k) : c.heightMin h e ≤ c.heightMax h e :=
  (heightMin_le_site h e c).trans (site_le_heightMax h e c)

/-- **The span of a cell** is at most the sum of the absolute steps. -/
theorem heightMax_sub_heightMin_le [Fintype ι] (c : CubicalCell X ι k) :
    c.heightMax h e - c.heightMin h e ≤ ∑ i, |h (e i)| := by
  have h1 : c.heightMax h e - c.heightMin h e =
      ∑ i ∈ (c.dirs : Finset ι), (max 0 (h (e i)) - min 0 (h (e i))) := by
    simp only [heightMax, heightMin, sum_sub_distrib]
    ring
  rw [h1]
  calc ∑ i ∈ (c.dirs : Finset ι), (max 0 (h (e i)) - min 0 (h (e i)))
      = ∑ i ∈ (c.dirs : Finset ι), |h (e i)| := sum_congr rfl fun i _ ↦ by
        rcases le_total 0 (h (e i)) with hi | hi
        · rw [max_eq_right hi, min_eq_left hi, abs_of_nonneg hi, sub_zero]
        · rw [max_eq_left hi, min_eq_right hi, abs_of_nonpos hi, zero_sub]
    _ ≤ ∑ i, |h (e i)| := sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

variable [DecidableEq ι]

/-- **Faces lie above the least height of the cell.** -/
theorem heightMin_le_heightMin_face (c : CubicalCell X ι (k + 1)) (j : (c.dirs : Finset ι))
    (b : Bool) : c.heightMin h e ≤ (c.face e j b).heightMin h e := by
  have hs := (add_sum_erase (c.dirs : Finset ι) (fun i ↦ min 0 (h (e i))) j.2).symm
  simp only [heightMin, face_site, face_dirs]
  rw [hs]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := min_le_left 0 (h (e j))
    omega
  · simp only [↓reduceIte, map_add]
    have := min_le_right 0 (h (e j))
    omega

/-- **Faces lie below the greatest height of the cell.** -/
theorem heightMax_face_le_heightMax (c : CubicalCell X ι (k + 1)) (j : (c.dirs : Finset ι))
    (b : Bool) : (c.face e j b).heightMax h e ≤ c.heightMax h e := by
  have hs := (add_sum_erase (c.dirs : Finset ι) (fun i ↦ max 0 (h (e i))) j.2).symm
  simp only [heightMax, face_site, face_dirs]
  rw [hs]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := le_max_left 0 (h (e j))
    omega
  · simp only [↓reduceIte, map_add]
    have := le_max_right 0 (h (e j))
    omega

end CubicalCell

namespace CubicalCochain

open CubicalCell

variable {X ι : Type*} [AddCommGroup X] (h : X →+ ℤ) (e : ι → X)

/-- **The closed height window `[lo, hi]`**: the `k`-cells all of whose vertices have heights in
`[lo, hi]`. -/
def heightWindow (lo hi : ℤ) (k : ℕ) : Set (CubicalCell X ι k) :=
  {c | lo ≤ c.heightMin h e ∧ c.heightMax h e ≤ hi}

/-- **The collar of the level `a`** of half-width `δ`: the window `[a - δ, a + δ]`. -/
def collar (a δ : ℤ) (k : ℕ) : Set (CubicalCell X ι k) :=
  heightWindow h e (a - δ) (a + δ) k

/-- **The slab window between the levels `a` and `a'`**: the cells of `[a, a']` in neither
collar. -/
def slabWindow (δ a a' : ℤ) (k : ℕ) : Set (CubicalCell X ι k) :=
  heightWindow h e a a' k \ (collar h e a δ k ∪ collar h e a' δ k)

variable {h e} {k : ℕ}

theorem heightWindow_mono {lo hi lo' hi' : ℤ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    heightWindow h e lo hi k ⊆ heightWindow h e lo' hi' k := fun _ hc ↦
  ⟨hlo.trans hc.1, hc.2.trans hhi⟩

/-- **Height windows are closed under faces.** -/
theorem face_mem_heightWindow [DecidableEq ι] {lo hi : ℤ} {c : CubicalCell X ι (k + 1)}
    (hc : c ∈ heightWindow h e lo hi (k + 1)) (j : (c.dirs : Finset ι)) (b : Bool) :
    c.face e j b ∈ heightWindow h e lo hi k :=
  ⟨hc.1.trans (heightMin_le_heightMin_face h e c j b),
    (heightMax_face_le_heightMax h e c j b).trans hc.2⟩

/-- **Collars are closed under faces.** -/
theorem face_mem_collar [DecidableEq ι] {a δ : ℤ} {c : CubicalCell X ι (k + 1)}
    (hc : c ∈ collar h e a δ (k + 1)) (j : (c.dirs : Finset ι)) (b : Bool) :
    c.face e j b ∈ collar h e a δ k :=
  face_mem_heightWindow hc j b

/-- **A cell spanning at least `2` lies in no collar of half-width `1` at an even level** when all
heights are even (a coordinate family of site planes, `h = 2 x_μ`): its lowest height is even,
so it starts at the level or above. -/
theorem not_mem_collar_one_of_even (hev : ∀ x, Even (h x)) {a : ℤ} (ha : Even a)
    {c : CubicalCell X ι k} (hc : c.heightMin h e + 2 ≤ c.heightMax h e) :
    c ∉ collar h e a 1 k := by
  rintro ⟨h1, h2⟩
  have hmin : Even (c.heightMin h e) := by
    refine (hev c.site).add (Finset.even_sum _ fun i _ ↦ ?_)
    rcases min_choice 0 (h (e i)) with h' | h' <;> rw [h']
    · exact ⟨0, rfl⟩
    · exact hev (e i)
  obtain ⟨t, ht⟩ := hmin
  obtain ⟨s, hs⟩ := ha
  omega

/-- **The faces of a slab window cell lie in the slab window or in one of its collars.** -/
theorem face_mem_slabWindow_or [DecidableEq ι] {δ a a' : ℤ} {c : CubicalCell X ι (k + 1)}
    (hc : c ∈ slabWindow h e δ a a' (k + 1)) (j : (c.dirs : Finset ι)) (b : Bool) :
    c.face e j b ∈ slabWindow h e δ a a' k ∨ c.face e j b ∈ collar h e a δ k ∨
      c.face e j b ∈ collar h e a' δ k := by
  have hw := face_mem_heightWindow hc.1 j b
  by_cases h1 : c.face e j b ∈ collar h e a δ k
  · exact Or.inr (Or.inl h1)
  by_cases h2 : c.face e j b ∈ collar h e a' δ k
  · exact Or.inr (Or.inr h2)
  exact Or.inl ⟨hw, fun h12 ↦ h12.elim h1 h2⟩

/-- **A cell cut by a level lies in its collar** when the span of the cells is at most
`δ + 1`. -/
theorem mem_collar_of_lt_of_lt [Fintype ι] {a δ : ℤ} (hδ : ∑ i, |h (e i)| ≤ δ + 1)
    {c : CubicalCell X ι k} (h1 : c.heightMin h e < a) (h2 : a < c.heightMax h e) :
    c ∈ collar h e a δ k := by
  have := heightMax_sub_heightMin_le h e c
  exact ⟨by omega, by omega⟩

/-- **Two levels: collars and slab window.** For levels `a < a'`, and either half-width `0` or
cells of span at most `δ + 1`, a cell of `[a - δ, a' + δ]` lies in one of the two collars or in
the slab window. -/
theorem mem_collar_or_mem_slabWindow [Fintype ι] {δ a a' : ℤ} (hδ0 : 0 ≤ δ)
    (hδ : δ = 0 ∨ ∑ i, |h (e i)| ≤ δ + 1) {c : CubicalCell X ι k}
    (hc : c ∈ heightWindow h e (a - δ) (a' + δ) k) :
    c ∈ collar h e a δ k ∨ c ∈ collar h e a' δ k ∨ c ∈ slabWindow h e δ a a' k := by
  by_cases h1 : c ∈ collar h e a δ k
  · exact Or.inl h1
  by_cases h2 : c ∈ collar h e a' δ k
  · exact Or.inr (Or.inl h2)
  rcases hδ with rfl | hδ
  · exact Or.inr (Or.inr ⟨⟨by simpa using hc.1, by simpa using hc.2⟩, fun h12 ↦ h12.elim h1 h2⟩)
  refine Or.inr (Or.inr ⟨⟨?_, ?_⟩, fun h12 ↦ h12.elim h1 h2⟩)
  · by_contra hlt
    push Not at hlt
    rcases lt_or_ge a (c.heightMax h e) with hm | hm
    · exact h1 (mem_collar_of_lt_of_lt hδ hlt hm)
    · exact h1 ⟨hc.1, by omega⟩
  · by_contra hlt
    push Not at hlt
    rcases lt_or_ge (c.heightMin h e) a' with hm | hm
    · exact h2 (mem_collar_of_lt_of_lt hδ hm hlt)
    · exact h2 ⟨by omega, hc.2⟩

/-- **Collars of levels more than `2δ` apart are disjoint.** -/
theorem disjoint_collar_collar {a a' δ : ℤ} (haa' : a + 2 * δ < a') :
    Disjoint (collar h e a δ k) (collar h e a' δ k) := by
  refine Set.disjoint_left.2 fun c hc hc' ↦ ?_
  have := heightMin_le_heightMax h e c
  have := hc.2
  have := hc'.1
  omega

/-- **A slab window is disjoint from the collars of the levels outside it**, for gaps larger
than `2δ`. -/
theorem disjoint_slabWindow_collar {δ a a' b : ℤ} (hb : b + δ < a ∨ a' < b - δ) :
    Disjoint (slabWindow h e δ a a' k) (collar h e b δ k) := by
  refine Set.disjoint_left.2 fun c hc hc' ↦ ?_
  have := heightMin_le_heightMax h e c
  have := hc.1.1
  have := hc.1.2
  have := hc'.1
  have := hc'.2
  omega

/-- **Slab windows of consecutive or separated intervals are disjoint.** -/
theorem disjoint_slabWindow_slabWindow {δ a a' b b' : ℤ} (hδ : 0 ≤ δ) (hab : a' ≤ b) :
    Disjoint (slabWindow h e δ a a' k) (slabWindow h e δ b b' k) := by
  refine Set.disjoint_left.2 fun c hc hc' ↦ ?_
  have := heightMin_le_heightMax h e c
  have h1 := hc.1.2
  have h2 := hc'.1.1
  -- the cell is the single level `a' = b`, in the collar of `b`
  exact hc'.2 (Or.inl ⟨by omega, by omega⟩)

/-- **A chain of levels: collars and slab windows.** For levels `a₀ < ⋯ < a_r` (`StrictMono a`)
and cells of span at most `δ + 1`, every cell of `[a₀ - δ, a_r + δ]` lies in a collar or in a slab
window between consecutive levels. -/
theorem mem_collar_or_mem_slabWindow_chain [Fintype ι] {δ : ℤ} (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) {r : ℕ} {a : Fin (r + 1) → ℤ} (ha : StrictMono a)
    {c : CubicalCell X ι k} (hc : c ∈ heightWindow h e (a 0 - δ) (a (Fin.last r) + δ) k) :
    (∃ j, c ∈ collar h e (a j) δ k) ∨
      ∃ j : Fin r, c ∈ slabWindow h e δ (a j.castSucc) (a j.succ) k := by
  induction r with
  | zero =>
    exact Or.inl ⟨0, hc⟩
  | succ r ih =>
    by_cases hhi : c.heightMax h e ≤ a (Fin.last r).castSucc + δ
    · -- the cell lies in the window of the first `r + 1` levels
      rcases ih (a := fun j ↦ a j.castSucc) (ha.comp Fin.strictMono_castSucc)
          ⟨hc.1, hhi⟩ with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨j.castSucc, hj⟩
      · exact Or.inr ⟨j.castSucc, hj⟩
    · push Not at hhi
      -- the cell is not cut by `a_r`, so it lies in `[a_r, a_{r+1} + δ]`
      have hlo : a (Fin.last r).castSucc ≤ c.heightMin h e := by
        by_contra hlt
        push Not at hlt
        have := (mem_collar_of_lt_of_lt hδ hlt (by omega)).2
        omega
      rcases mem_collar_or_mem_slabWindow (a := a (Fin.last r).castSucc)
          (a' := a (Fin.last (r + 1))) hδ0 (Or.inr hδ) (c := c) ⟨by omega, hc.2⟩ with h1 | h1 | h1
      · exact Or.inl ⟨_, h1⟩
      · exact Or.inl ⟨_, h1⟩
      · exact Or.inr ⟨Fin.last r, by simpa using h1⟩

/-! ### Translations and reflections -/

section Symmetry

variable (h e)

/-- **A translation shifts the heights of a cell.** -/
theorem heightMin_translate (c : CubicalCell X ι k) (v : X) :
    (⟨c.site + v, c.dirs⟩ : CubicalCell X ι k).heightMin h e = c.heightMin h e + h v := by
  simp only [heightMin, map_add]
  ring

theorem heightMax_translate (c : CubicalCell X ι k) (v : X) :
    (⟨c.site + v, c.dirs⟩ : CubicalCell X ι k).heightMax h e = c.heightMax h e + h v := by
  simp only [heightMax, map_add]
  ring

variable {h e}

theorem mem_heightWindow_translate {lo hi : ℤ} (c : CubicalCell X ι k) (v : X) :
    (⟨c.site + v, c.dirs⟩ : CubicalCell X ι k) ∈ heightWindow h e (lo + h v) (hi + h v) k ↔
      c ∈ heightWindow h e lo hi k := by
  simp only [heightWindow, Set.mem_ofPred_eq, heightMin_translate, heightMax_translate]
  omega

variable (θ : LatticeReflection e) {a : ℤ}

/-- The step relation of a reflection in a level: `s_i h (e (σ i)) = -h (e i)`. -/
theorem sign_mul_height_step (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x) (i : ι) :
    (θ.sign i : ℤ) * h (e (θ.dirs i)) = -h (e i) := by
  have h1 := congrArg h (θ.map_add_step 0 i)
  rw [map_add, map_zsmul, hθ, hθ, zero_add, smul_eq_mul, map_zero] at h1
  linarith

/-- **A reflection in the level `a` reflects the least height into the greatest.** -/
theorem heightMin_cellMap (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x) (c : CubicalCell X ι k) :
    (θ.cellMap c).heightMin h e = 2 * a - c.heightMax h e := by
  classical
  have hterm : ∀ i, -(if θ.sign i = -1 then h (e (θ.dirs i)) else 0) +
      min 0 (h (e (θ.dirs i))) = -max 0 (h (e i)) := fun i ↦ by
    have hs := sign_mul_height_step θ hθ i
    rcases Int.units_eq_one_or (θ.sign i) with h1 | h1
    · rw [h1, Units.val_one, one_mul] at hs
      rw [ite_eq_right (by rw [h1]; decide), hs]
      rcases le_total 0 (h (e i)) with h2 | h2
      · rw [min_eq_right (by omega), max_eq_right h2]
        ring
      · rw [min_eq_left (by omega), max_eq_left h2]
        ring
    · rw [h1, Units.val_neg, Units.val_one, neg_one_mul, neg_inj] at hs
      rw [ite_eq_left h1, hs]
      rcases le_total 0 (h (e i)) with h2 | h2
      · rw [min_eq_left h2, max_eq_right h2]
        ring
      · rw [min_eq_right h2, max_eq_left h2]
        ring
  have hsum := sum_congr rfl fun i (_ : i ∈ (c.dirs : Finset ι)) ↦ hterm i
  rw [sum_add_distrib, sum_neg_distrib, sum_neg_distrib, ← sum_filter] at hsum
  rw [heightMin, heightMax, LatticeReflection.cellMap_site, LatticeReflection.coe_cellMap_dirs,
    sum_map, map_sub, map_sum, hθ]
  simp only [Equiv.coe_toEmbedding]
  linarith

/-- **A reflection in the level `a` reflects the greatest height into the least.** -/
theorem heightMax_cellMap (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x) (c : CubicalCell X ι k) :
    (θ.cellMap c).heightMax h e = 2 * a - c.heightMin h e := by
  have := heightMin_cellMap θ hθ (θ.cellMap c)
  rw [θ.cellMap_cellMap] at this
  omega

theorem cellMap_mem_heightWindow (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x) {lo hi : ℤ}
    {c : CubicalCell X ι k} (hc : c ∈ heightWindow h e lo hi k) :
    θ.cellMap c ∈ heightWindow h e (2 * a - hi) (2 * a - lo) k := by
  refine ⟨?_, ?_⟩
  · rw [heightMin_cellMap θ hθ]
    have := hc.2
    omega
  · rw [heightMax_cellMap θ hθ]
    have := hc.1
    omega

/-- **A reflection in a level preserves its collar.** -/
theorem cellMap_mem_collar (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x) {δ : ℤ}
    {c : CubicalCell X ι k} : θ.cellMap c ∈ collar h e a δ k ↔ c ∈ collar h e a δ k := by
  have key : ∀ {c : CubicalCell X ι k}, c ∈ collar h e a δ k → θ.cellMap c ∈ collar h e a δ k :=
    fun hc ↦ by
      have := cellMap_mem_heightWindow θ hθ hc
      rwa [show 2 * a - (a + δ) = a - δ by ring, show 2 * a - (a - δ) = a + δ by ring] at this
  exact ⟨fun hc ↦ θ.cellMap_cellMap c ▸ key hc, key⟩

/-- **A reflection in the level `a` carries the slab window below `a` to the one above.** -/
theorem cellMap_mem_slabWindow (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x) {δ a' : ℤ}
    {c : CubicalCell X ι k} (hc : c ∈ slabWindow h e δ a' a k) :
    θ.cellMap c ∈ slabWindow h e δ a (2 * a - a') k := by
  refine ⟨?_, fun h12 ↦ hc.2 ?_⟩
  · have := cellMap_mem_heightWindow θ hθ hc.1
    rwa [show 2 * a - a = a by ring] at this
  · rcases h12 with h1 | h1
    · exact Or.inr ((cellMap_mem_collar θ hθ).1 h1)
    · refine Or.inl ⟨?_, ?_⟩
      · have := h1.2
        rw [heightMax_cellMap θ hθ] at this
        omega
      · have := h1.1
        rw [heightMin_cellMap θ hθ] at this
        omega

end Symmetry

/-- **Height windows are finite** when the fibres of the height are: the sites of their cells
have heights in `[lo, hi]`. -/
theorem finite_heightWindow [Finite ι] (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (lo hi : ℤ) :
    (heightWindow h e lo hi k).Finite := by
  have hsites : (h ⁻¹' Set.Icc lo hi).Finite := by
    rw [← Set.biUnion_of_singleton (Set.Icc lo hi), Set.preimage_iUnion₂]
    exact (Set.finite_Icc lo hi).biUnion fun t _ ↦ hfin t
  have : (equivProd.symm '' ((h ⁻¹' Set.Icc lo hi) ×ˢ (Set.univ : Set (Set.powersetCard ι k))) :
      Set (CubicalCell X ι k)).Finite :=
    (hsites.prod Set.finite_univ).image _
  refine this.subset fun c hc ↦ ⟨(c.site, c.dirs), ⟨⟨?_, ?_⟩, Set.mem_univ _⟩, rfl⟩
  · exact hc.1.trans (heightMin_le_site h e c)
  · exact (site_le_heightMax h e c).trans hc.2

end CubicalCochain
