/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.UnitCube.GridCells

/-!
# Walls of lattice cubes and Bałaban's localization domains

Bałaban's localization domains `𝐃_j` (CMP 109, p. 257) are the unions of the connected finite
families of closed cubes of `π_j`, a family being connected when any two of its cubes are joined
by a chain in which "two consecutive cubes have a common wall, i.e. their intersection is a
`d - 1`-dimensional cube"; `□̃ⁿ` is the cube of side `(1 + 2n) M` with the centre of `□`, and
`X̃ⁿ` the union of the `□̃ⁿ`, `□ ⊂ X`. In units of the cube side `M`:

* `addCayley_adj_iff_inter_eq_facet`: two closed lattice cubes have a common wall (their
  intersection is a facet `{x ∈ n + [0, 1]^ι | x i = c}`, `c ∈ {n i, n i + 1}`) iff their corners
  are adjacent in the wall graph `addCayley (range fun i ↦ Pi.single i 1)`;
* `biUnion_unitCube_injective`: the union of the cubes determines the set of corners.

Hence Bałaban's localization domains are exactly the unions `⋃ n ∈ X, unitCube n` over the finite
sets `X` of corners whose induced wall graph is connected, the domains of `treeLength`,
`EuclideanSpace.cubeHull` and the domain sums of this library.

* `exists_unitCube_inter_nonempty_iff`: the union of the closed cubes that meet the cube of `n` is
  `□̃¹ = n + [-1, 2]^ι`. So the hull `X⁺` of [Y] §3.1, the union of the cubes of `π_j` that meet
  `X`, is Bałaban's `X̃¹`;
* `cubeHull_eq`: `EuclideanSpace.cubeHull s X` is `s X̃¹` in all periodic lifts, on the torus
  `(ℤ/M)^d` of cubes of side `s` (the scale tori of [Y] §3.1 in level-`j` units).

## References

* T. Bałaban, Commun. Math. Phys. 109 (1987), p. 257.
* [Y] the Yang–Mills Theorem 0 manuscript, §3.1 (scales and localisation domains).
-/

@[expose] public section

open Set SimpleGraph

namespace EuclideanSpace

variable {ι : Type*}

/-- **Two lattice cubes have a common wall iff their corners are adjacent in the wall graph**
(Bałaban's connectivity, CMP 109, p. 257): the corners differ by a unit vector iff the
intersection of the two closed cubes is a facet `{x ∈ n + [0, 1]^ι | x i = c}`,
`c ∈ {n i, n i + 1}`, a `(d - 1)`-dimensional cube. -/
theorem addCayley_adj_iff_inter_eq_facet [DecidableEq ι] {n m : ι → ℤ} :
    (addCayley (Set.range fun i : ι => Pi.single i (1 : ℤ))).Adj n m ↔
      ∃ i, ∃ c ∈ ({(n i : ℝ), (n i : ℝ) + 1} : Set ℝ),
        unitCube n ∩ unitCube m = {x | x ∈ unitCube n ∧ x i = c} := by
  constructor
  · intro h
    obtain ⟨-, hmem⟩ := (addCayley_adj_iff_neg_add_mem _).1 h
    obtain ⟨l, s, hs, hl⟩ : ∃ l : ι, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ m = n + Pi.single l s := by
      rcases hmem with ⟨l, hl⟩ | ⟨l, hl⟩
      · have hl' : (Pi.single l (1 : ℤ) : ι → ℤ) = -n + m := hl
        exact ⟨l, 1, .inl rfl, by rw [hl', add_neg_cancel_left]⟩
      · have hl' : (Pi.single l (1 : ℤ) : ι → ℤ) = -(-n + m) := hl
        refine ⟨l, -1, .inr rfl, ?_⟩
        rw [Pi.single_neg, hl', neg_neg, add_neg_cancel_left]
    have hk : ∀ k, k ≠ l → m k = n k := fun k hk ↦ by simp [hl, hk]
    have hll : m l = n l + s := by simp [hl]
    refine ⟨l, if s = 1 then (n l : ℝ) + 1 else n l, by split_ifs <;> simp, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_unitCube, mem_ofPred_eq]
    constructor
    · rintro ⟨hn, hm⟩
      refine ⟨hn, ?_⟩
      have h1 := hn l
      have h2 := hm l
      rw [hll] at h2
      rcases hs with rfl | rfl
      · simp only [ite_true]
        push_cast at h2
        linarith
      · simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false]
        push_cast at h2
        linarith
    · rintro ⟨hn, hx⟩
      refine ⟨hn, fun k ↦ ?_⟩
      by_cases hkl : k = l
      · subst hkl
        rw [hll]
        rcases hs with rfl | rfl
        · simp only [ite_true] at hx
          push_cast
          constructor <;> linarith
        · simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false] at hx
          push_cast
          constructor <;> linarith
      · rw [hk k hkl]
        exact hn k
  · rintro ⟨i, c, hc, h⟩
    have hc' : (n i : ℝ) ≤ c ∧ c ≤ n i + 1 := by
      rcases hc with rfl | rfl
      · constructor <;> linarith
      · constructor <;> linarith
    -- two points of the facet: the non-`i` coordinates at the lower, resp. upper, corner
    set p₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ if k = i then c else (n k : ℝ)
    set p₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ if k = i then c else (n k : ℝ) + 1
    have hp₀ : p₀ ∈ unitCube m := by
      have : p₀ ∈ unitCube n ∩ unitCube m := by
        rw [h]
        refine ⟨fun k ↦ ?_, by simp [p₀]⟩
        by_cases hk : k = i
        · subst hk
          simpa [p₀] using hc'
        · simp [p₀, hk]
      exact this.2
    have hp₁ : p₁ ∈ unitCube m := by
      have : p₁ ∈ unitCube n ∩ unitCube m := by
        rw [h]
        refine ⟨fun k ↦ ?_, by simp [p₁]⟩
        by_cases hk : k = i
        · subst hk
          simpa [p₁] using hc'
        · simp [p₁, hk]
      exact this.2
    have hk : ∀ k, k ≠ i → m k = n k := fun k hk ↦ by
      have h0 := (hp₀ k).1
      have h1 := (hp₁ k).2
      simp only [p₀, p₁, hk, ite_false] at h0 h1
      have h0' : m k ≤ n k := by exact_mod_cast h0
      have h1' : n k ≤ m k := by
        have : (n k : ℝ) ≤ m k := by linarith
        exact_mod_cast this
      omega
    have hmi := hp₀ i
    simp only [p₀, ite_true] at hmi
    -- the cubes differ in the coordinate `i`
    have hne : m i ≠ n i := by
      intro hmn
      have hmn' : m = n := funext fun k ↦ by
        by_cases hki : k = i
        · rw [hki, hmn]
        · exact hk k hki
      subst hmn'
      rw [inter_self] at h
      set q : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦
        if k = i then (if c = m i then (m i : ℝ) + 1 else m i) else (m k : ℝ)
      have hq : q ∈ unitCube m := fun k ↦ by
        by_cases hki : k = i
        · subst hki
          simp only [q, ite_true]
          split_ifs <;> constructor <;> linarith
        · simp [q, hki]
      have hqi := (h ▸ hq : q ∈ {x | x ∈ unitCube m ∧ x i = c}).2
      simp only [q, ite_true] at hqi
      split_ifs at hqi with hcm
      · linarith
      · exact hcm hqi.symm
    have hmi' : m i = n i + 1 ∨ m i = n i - 1 := by
      rcases hc with rfl | rfl
      · have h1 : m i ≤ n i := by exact_mod_cast hmi.1
        have h2 : n i ≤ m i + 1 := by exact_mod_cast hmi.2
        omega
      · have h1 : m i ≤ n i + 1 := by exact_mod_cast hmi.1
        have h2 : n i ≤ m i := by
          have : (n i : ℝ) ≤ m i := by linarith [hmi.2]
          exact_mod_cast this
        omega
    refine (addCayley_adj_iff_neg_add_mem _).2 ⟨fun hnm ↦ hne (by rw [hnm]), ?_⟩
    rcases hmi' with hmi' | hmi'
    · refine .inl ⟨i, funext fun k ↦ ?_⟩
      by_cases hki : k = i
      · subst hki
        simp [hmi']
      · simp [hki, hk k hki]
    · refine .inr ⟨i, funext fun k ↦ ?_⟩
      by_cases hki : k = i
      · subst hki
        simp [hmi']
      · simp [hki, hk k hki]

/-- **The union of the cubes determines the corners**: the centre `n + ½` of the cube of `n` lies
in no other cube. -/
theorem biUnion_unitCube_injective :
    Function.Injective fun X : Set (ι → ℤ) ↦ ⋃ n ∈ X, unitCube n := by
  have key : ∀ {X Y : Set (ι → ℤ)}, (⋃ n ∈ X, unitCube n) ⊆ ⋃ n ∈ Y, unitCube n → X ⊆ Y := by
    intro X Y hXY n hn
    have hc : (WithLp.toLp 2 fun k ↦ (n k : ℝ) + 1 / 2 : EuclideanSpace ℝ ι) ∈
        ⋃ n ∈ X, unitCube n :=
      mem_biUnion hn fun k ↦ by simp only; constructor <;> linarith
    obtain ⟨m, hm, hcm⟩ := mem_iUnion₂.1 (hXY hc)
    have hmn : m = n := funext fun k ↦ by
      obtain ⟨h1, h2⟩ := hcm k
      simp only at h1 h2
      have h1' : m k ≤ n k := by
        have : (m k : ℝ) < n k + 1 := by linarith
        exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
      have h2' : n k ≤ m k := by
        have : (n k : ℝ) < m k + 1 := by linarith
        exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
      omega
    rwa [← hmn]
  intro X Y hXY
  exact (key hXY.le).antisymm (key hXY.ge)

/-- **The cubes that meet a cube fill `□̃¹`**: a point lies in a closed lattice cube meeting the
cube of `n` iff it lies in `n + [-1, 2]^ι`, the cube of side `3` with the centre of the cube of
`n`. -/
theorem exists_unitCube_inter_nonempty_iff {n : ι → ℤ} {x : EuclideanSpace ℝ ι} :
    (∃ m, (unitCube n ∩ unitCube m).Nonempty ∧ x ∈ unitCube m) ↔
      ∀ k, (n k : ℝ) - 1 ≤ x k ∧ x k ≤ n k + 2 := by
  constructor
  · rintro ⟨m, ⟨y, hyn, hym⟩, hx⟩ k
    obtain ⟨h1, h2⟩ := hyn k
    obtain ⟨h3, h4⟩ := hym k
    obtain ⟨h5, h6⟩ := hx k
    constructor <;> linarith
  · intro hx
    refine ⟨fun k ↦ min ⌊x k⌋ (n k + 1), ?_, fun k ↦ ?_⟩
    · have hd : ∀ k, |min ⌊x k⌋ (n k + 1) - n k| ≤ 1 := fun k ↦ by
        have h1 : n k - 1 ≤ ⌊x k⌋ := by
          rw [Int.le_floor]
          push_cast
          exact (hx k).1
        rw [abs_le]
        constructor <;> omega
      exact ⟨_, toLp_max_mem_unitCube hd⟩
    · have h0 := Int.floor_le (x k)
      have h1 := Int.lt_floor_add_one (x k)
      dsimp only
      rcases min_choice ⌊x k⌋ (n k + 1) with h | h
      · rw [h]
        constructor <;> linarith
      · have hle : n k + 1 ≤ ⌊x k⌋ := h ▸ min_le_left _ _
        rw [h]
        push_cast
        have : ((n k + 1 : ℤ) : ℝ) ≤ ⌊x k⌋ := by exact_mod_cast hle
        push_cast at this
        constructor <;> linarith [(hx k).2]

/-- **The hull `X⁺` is Bałaban's `X̃¹`**: on the torus `(ℤ/M)^d` of cubes of side `s`, the hull
`EuclideanSpace.cubeHull s X` is `s` times the union of the cubes `m + [-1, 2]^d` of side `3`
about the lifts `m` of the cubes of `X`. -/
theorem cubeHull_eq {d M : ℕ} (s : ℝ) (X : Finset (Fin d → ZMod M)) :
    cubeHull s X = {z | ∃ m : Fin d → ℤ, (fun k ↦ (m k : ZMod M)) ∈ X ∧
      ∃ w : EuclideanSpace ℝ (Fin d), (∀ k, (m k : ℝ) - 1 ≤ w k ∧ w k ≤ m k + 2) ∧
        z = s • w} := by
  ext z
  constructor
  · rintro ⟨m, m', hX, hne, w, hw, rfl⟩
    exact ⟨m, hX, w, exists_unitCube_inter_nonempty_iff.1 ⟨m', hne, hw⟩, rfl⟩
  · rintro ⟨m, hX, w, hw, rfl⟩
    obtain ⟨m', hne, hw'⟩ := exists_unitCube_inter_nonempty_iff.2 hw
    exact ⟨m, m', hX, hne, w, hw', rfl⟩

end EuclideanSpace
