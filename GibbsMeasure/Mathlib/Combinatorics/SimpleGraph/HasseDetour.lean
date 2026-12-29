/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Hasse
public import GibbsMeasure.Mathlib.Data.List.Destutter
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Pi.Interval
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Detours of walks around a set; boxes with box holes in `ℤ^ι` are connected

**Detours** (`SimpleGraph.Walk.exists_detour_around`). Let `S` be disjoint from a set `H` of
vertices, contain every vertex outside `H` adjacent to `H`, and join any two of its vertices inside
`S` by a walk of length at most `K`. A walk between two vertices outside `H` is replaced by a walk
avoiding `H`, longer by at most `K`, through vertices of the walk or of `S`: cut it before its
first entry into `H` (`SimpleGraph.Walk.exists_eq_append_of_exists_mem_support`) and after its last
exit.

**Boxes with holes** (Codex rs44 §6.1, the fixed-domain connectivity that replaces the contours
of T. Bałaban, CMP 122 (1989) 175, pp. 195–196, for several holes). In `ℤ^ι`, `|ι| = d ≥ 2`, let
`P = [a, b]` with sides `b ν - a ν ≤ D`, and let `H_i = [lo i, hi i]` (`i ∈ κ`, `|κ| = n`) be
nonempty boxes whose one-cell enlargements `[lo i - 1, hi i + 1]` lie in `P`, at sup-distance at
least `2` from each other. Every site `x` of `A = P ∖ ⋃ H_i` is joined to the corner `a` by a walk
of the nearest-neighbour graph `hasse (ι → ℤ)` inside `A` of length at most `d (2n + 1) D`
(`SimpleGraph.exists_walk_hasse_pi_int_length_le_of_holes`, rs44 (6.1)); in the graph induced on
`A` there is such a path (`SimpleGraph.exists_isPath_induce_hasse_pi_int_length_le`), and that
graph is connected (`SimpleGraph.connected_induce_hasse_pi_int_sdiff_iUnion_Icc`).

Proof: a coordinatewise monotone walk `a → x` has length `∑ ν, (x ν - a ν) ≤ d D`
(`SimpleGraph.exists_walk_hasse_pi_int_of_le`). Every site of the shell
`[lo - 1, hi + 1] ∖ [lo, hi]` is reached from the corner `lo - 1` by a walk inside the shell of
length at most `d D` (`SimpleGraph.exists_walk_hasse_pi_int_shell`; here `d ≥ 2` enters), so two
shell sites are joined inside the shell in length `2 d D`; one detour per hole. The shell of one
hole misses the others by the separation.

**Product cells** (Codex rs44 §6.2). Cut each coordinate `ν` at the lower hole endpoints `lo i ν`
and one past the upper ones, `hi i ν + 1` (`SimpleGraph.holeCuts`); the cell of a site is the
vector of the numbers of cuts below its coordinates (`SimpleGraph.holeCell`). A cell lies inside a
hole or misses it (`SimpleGraph.mem_Icc_iff_of_holeCell_eq`), is convex in each coordinate
(`SimpleGraph.holeCell_eq_of_mem_uIcc`), and there are at most `(2 n + 1) ^ d` cells
(`SimpleGraph.card_image_holeCell_le`).

**Root paths** (`SimpleGraph.exists_isPath_getVert_eq_iterate`). A parent map that strictly lowers
a rank on a set `A` gives, from every `x ∈ A`, a path to the root through the iterates
`parent^[j] x`; a potential that drops by one, or keeps the step and does not grow, bounds the
number of straight pieces (runs of equal steps, `List.destutter (· ≠ ·)`).

**The corridor tree** (Codex rs44 §6.2 with the canonical crossing rule of Codex rs66 §3; data:
`SimpleGraph.corridorParent`, theorem `SimpleGraph.corridorParent_spec`, forest form
`SimpleGraph.exists_corridorTree_hasse_pi_int`). Every site `x ≠ a` of `A` has a free negative
step `x - e_μ ∈ A`, `a_μ < x_μ` (`SimpleGraph.exists_sub_single_mem_Icc_sdiff_iUnion_Icc`, rs66
§2). The corridor parent, root `a`, is a unit step down at every other site of `A`, hence lowers
the height `∑ ν, (x ν - a ν)` by one (`SimpleGraph.sum_toNat_sub_add_one_of_adj_of_le`; forest
data for the tree gauge `LatticeGauge.integral_eq_integral_treeGauge`), whose root paths have
length at most `∑ ν, (x ν - a ν) ≤ d D` (`SimpleGraph.sum_toNat_sub_le_card_mul`) and at most
`(d + 1) (2 d n + 1)` straight pieces: inside each cell the axial steps (`SimpleGraph.axialStep`,
first differing coordinate in the order of `ι`) towards its lower corner
(`SimpleGraph.holeCellCorner`), from the corner the first free negative step
(`SimpleGraph.corridorDescent`), which lowers the sum of the cell indices by one. The bounds
`(2 d + 1) Q D` and `(2 d + 1) Q`, `Q = (2 n + 1) ^ d`, of rs44 (6.2) follow
(`SimpleGraph.exists_corridorTree_hasse_pi_int_le_two_mul_add_one`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace Walk

/-- **The first entry of a walk into a set**: a walk from outside `H` meeting `H` is a walk outside
`H` to a vertex `s` adjacent to a vertex of `H`, followed by a walk from `s`. -/
theorem exists_eq_append_of_exists_mem_support {H : Set V} :
    ∀ {u v : V} (p : G.Walk u v), u ∉ H → (∃ w ∈ p.support, w ∈ H) →
      ∃ (s : V) (q : G.Walk u s) (r : G.Walk s v), p = q.append r ∧
        (∀ w ∈ q.support, w ∉ H) ∧ ∃ t ∈ H, G.Adj s t
  | _, _, .nil, hu, ⟨w, hw, hwH⟩ => by
    rw [support_nil, List.mem_singleton] at hw
    exact absurd (hw ▸ hwH) hu
  | u, _, .cons (v := b) hub p, hu, ⟨w, hw, hwH⟩ => by
    by_cases hb : b ∈ H
    · exact ⟨u, .nil, .cons hub p, rfl, by simpa using hu, b, hb, hub⟩
    · rw [support_cons, List.mem_cons] at hw
      obtain ⟨s, q, r, rfl, hq, ht⟩ := exists_eq_append_of_exists_mem_support p hb
        ⟨w, hw.resolve_left (by rintro rfl; exact hu hwH), hwH⟩
      refine ⟨s, .cons hub q, r, (cons_append _ _ _).symm, fun z hz ↦ ?_, ht⟩
      rw [support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hu
      · exact hq z hz

/-- **A detour around a set** `H`. If `S` is disjoint from `H`, contains every vertex outside `H`
adjacent to a vertex of `H`, and any two of its vertices are joined inside `S` by a walk of length
at most `K`, then a walk `p` between two vertices outside `H` is replaced by a walk avoiding `H`, of
length at most `p.length + K`, all of whose vertices are vertices of `p` or of `S`. -/
theorem exists_detour_around {H S : Set V} {K : ℕ}
    (hS : ∀ s t, s ∉ H → t ∈ H → G.Adj s t → s ∈ S) (hSH : ∀ s ∈ S, s ∉ H)
    (hσ : ∀ s ∈ S, ∀ s' ∈ S, ∃ σ : G.Walk s s', σ.length ≤ K ∧ ∀ w ∈ σ.support, w ∈ S)
    {u v : V} (p : G.Walk u v) (hu : u ∉ H) (hv : v ∉ H) :
    ∃ q : G.Walk u v, q.length ≤ p.length + K ∧
      ∀ w ∈ q.support, (w ∈ p.support ∨ w ∈ S) ∧ w ∉ H := by
  by_cases h : ∃ w ∈ p.support, w ∈ H
  · obtain ⟨s, q₁, r, rfl, hq₁, t, ht, hst⟩ := p.exists_eq_append_of_exists_mem_support hu h
    have hsS : s ∈ S := hS s t (hq₁ s q₁.end_mem_support) ht hst
    have hr : ∃ w ∈ r.reverse.support, w ∈ H := by
      obtain ⟨w, hw, hwH⟩ := h
      rcases (mem_support_append_iff q₁ r).1 hw with hw | hw
      · exact absurd hwH (hq₁ w hw)
      · exact ⟨w, by simpa using hw, hwH⟩
    obtain ⟨s', q₂, r₂, hr₂, hq₂, t', ht', hst'⟩ :=
      r.reverse.exists_eq_append_of_exists_mem_support hv hr
    have hs'S : s' ∈ S := hS s' t' (hq₂ s' q₂.end_mem_support) ht' hst'
    obtain ⟨σ, hσl, hσS⟩ := hσ s hsS s' hs'S
    have hlen : q₂.length ≤ r.length := by
      rw [← length_reverse r, hr₂, length_append]
      omega
    refine ⟨q₁.append (σ.append q₂.reverse), ?_, fun w hw ↦ ?_⟩
    · simp only [length_append, length_reverse]
      omega
    · rw [mem_support_append_iff, mem_support_append_iff, support_reverse, List.mem_reverse] at hw
      rcases hw with hw | hw | hw
      · exact ⟨.inl ((mem_support_append_iff q₁ r).2 (.inl hw)), hq₁ w hw⟩
      · exact ⟨.inr (hσS w hw), hSH w (hσS w hw)⟩
      · refine ⟨.inl ((mem_support_append_iff q₁ r).2 (.inr ?_)), hq₂ w hw⟩
        have : w ∈ r.reverse.support := by
          rw [hr₂]
          exact (mem_support_append_iff _ _).2 (.inl hw)
        simpa using this
  · simp only [not_exists, not_and] at h
    exact ⟨p, by omega, fun w hw ↦ ⟨.inl hw, h w hw⟩⟩

end Walk

/-! ### Monotone walks and shells of boxes in `ℤ^ι` -/

section Box

variable {ι : Type*}

/-- **A monotone walk**: for `a ≤ x` in `ℤ^ι` there is a walk of the nearest-neighbour graph from
`a` to `x` inside `[a, x]` of length `∑ ν, (x ν - a ν)`. -/
theorem exists_walk_hasse_pi_int_of_le [Fintype ι] {a x : ι → ℤ} (hax : a ≤ x) :
    ∃ p : (hasse (ι → ℤ)).Walk a x, (p.length : ℤ) = ∑ ν, (x ν - a ν) ∧
      ∀ w ∈ p.support, w ∈ Set.Icc a x := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∑ ν, (x ν - a ν) = m :=
    Int.eq_ofNat_of_zero_le (Finset.sum_nonneg fun ν _ ↦ sub_nonneg.2 (hax ν))
  induction m generalizing x with
  | zero =>
    have hx : x = a := funext fun ν ↦ by
      have h0 : x ν - a ν = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ν _ ↦ sub_nonneg.2 (hax ν)).1
          (by simpa using hm) ν (Finset.mem_univ ν)
      omega
    subst hx
    exact ⟨.nil, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨μ, hμ⟩ : ∃ μ, a μ < x μ := by
      by_contra! H
      have : ∑ ν, (x ν - a ν) = 0 := Finset.sum_eq_zero fun ν _ ↦ by
        have h1 : a ν ≤ x ν := hax ν
        have h2 : x ν ≤ a ν := H ν
        omega
      omega
    have hay : a ≤ x - Pi.single μ 1 := fun ν ↦ by
      rcases eq_or_ne ν μ with rfl | h
      · simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]
        exact hax ν
    have hxy : x - Pi.single μ 1 ≤ x := fun ν ↦ by
      rcases eq_or_ne ν μ with rfl | h
      · simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]
        exact le_rfl
    have hy : ∀ ν, (x - (Pi.single μ 1 : ι → ℤ)) ν - a ν =
        (x ν - a ν) - (Pi.single μ 1 : ι → ℤ) ν :=
      fun ν ↦ by simp only [Pi.sub_apply]; ring
    have hsum : ∑ ν, ((x - (Pi.single μ 1 : ι → ℤ)) ν - a ν) = m := by
      rw [Finset.sum_congr rfl fun ν _ ↦ hy ν, Finset.sum_sub_distrib, hm]
      simp
    obtain ⟨p, hp, hps⟩ := ih hay hsum
    have hadj : (hasse (ι → ℤ)).Adj (x - Pi.single μ 1) x :=
      (hasse_pi_int_adj _ _).2 ⟨μ, .inl (sub_add_cancel _ _)⟩
    refine ⟨p.concat hadj, by rw [Walk.length_concat]; push_cast; omega, fun w hw ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact ⟨(hps w hw).1, (hps w hw).2.trans hxy⟩
    · exact ⟨hax, le_rfl⟩

/-- A neighbour of a site of `[lo, hi]` lies in `[lo - 1, hi + 1]`. -/
theorem mem_Icc_sub_one_add_one_of_hasse_pi_int_adj {lo hi s y : ι → ℤ}
    (hy : y ∈ Set.Icc lo hi) (h : (hasse (ι → ℤ)).Adj s y) : s ∈ Set.Icc (lo - 1) (hi + 1) := by
  classical
  obtain ⟨μ, h⟩ := (hasse_pi_int_adj s y).1 h
  have key : ∀ ν, y ν - 1 ≤ s ν ∧ s ν ≤ y ν + 1 := fun ν ↦ by
    have h0 : (Pi.single μ 1 : ι → ℤ) ν = 0 ∨ (Pi.single μ 1 : ι → ℤ) ν = 1 := by
      rcases eq_or_ne ν μ with rfl | hν
      · simp
      · simp [hν]
    rcases h with h | h
    · have h4 : s ν + (Pi.single μ 1 : ι → ℤ) ν = y ν := congrFun h ν
      omega
    · have h4 : y ν + (Pi.single μ 1 : ι → ℤ) ν = s ν := congrFun h ν
      omega
  refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
  · have h1 : lo ν ≤ y ν := hy.1 ν
    have h2 := key ν
    simp only [Pi.sub_apply, Pi.one_apply]
    omega
  · have h1 : y ν ≤ hi ν := hy.2 ν
    have h2 := key ν
    simp only [Pi.add_apply, Pi.one_apply]
    omega

/-- The shell `[lo - 1, hi + 1] ∖ [lo, hi]` contains every box `[y, z] ⊆ [lo - 1, hi + 1]` on
which one coordinate is constant, equal to `lo μ - 1` or to `hi μ + 1`. -/
theorem Icc_subset_Icc_sub_one_add_one_sdiff_Icc {lo hi y z : ι → ℤ} (hy : lo - 1 ≤ y)
    (hz : z ≤ hi + 1) {μ : ι} (hμ : y μ = z μ) (hμ' : z μ = lo μ - 1 ∨ z μ = hi μ + 1) :
    Set.Icc y z ⊆ Set.Icc (lo - 1) (hi + 1) \ Set.Icc lo hi := fun w hw ↦
  ⟨⟨hy.trans hw.1, hw.2.trans hz⟩, fun h ↦ by
    have h1 : y μ ≤ w μ := hw.1 μ
    have h2 : w μ ≤ z μ := hw.2 μ
    have h3 : lo μ ≤ w μ := h.1 μ
    have h4 : w μ ≤ hi μ := h.2 μ
    omega⟩

/-- **Walks in the shell of a box** (`|ι| ≥ 2`): every site `s` of `[lo - 1, hi + 1] ∖ [lo, hi]`
is joined to the corner `lo - 1` by a walk inside the shell of length `∑ ν, (s ν - (lo - 1) ν)`.
Lower one coordinate `ν` of `s` to `lo ν - 1` (`ν = μ` if `s μ = lo μ - 1`; if only
`s μ = hi μ + 1`, any `ν ≠ μ`), then go monotonically from the corner in two legs. -/
theorem exists_walk_hasse_pi_int_shell [Fintype ι] [Nontrivial ι] {lo hi s : ι → ℤ}
    (hs : s ∈ Set.Icc (lo - 1) (hi + 1) \ Set.Icc lo hi) :
    ∃ p : (hasse (ι → ℤ)).Walk (lo - 1) s, (p.length : ℤ) = ∑ ν, (s ν - (lo - 1) ν) ∧
      ∀ w ∈ p.support, w ∈ Set.Icc (lo - 1) (hi + 1) \ Set.Icc lo hi := by
  classical
  obtain ⟨⟨hs₁, hs₂⟩, hs₃⟩ := hs
  have hs₁' : ∀ ν, lo ν - 1 ≤ s ν := fun ν ↦ by
    have h1 : (lo - 1) ν ≤ s ν := hs₁ ν
    simpa using h1
  have hs₂' : ∀ ν, s ν ≤ hi ν + 1 := fun ν ↦ by
    have h1 : s ν ≤ (hi + 1) ν := hs₂ ν
    simpa using h1
  obtain ⟨μ, hμ⟩ : ∃ μ, s μ = lo μ - 1 ∨ s μ = hi μ + 1 := by
    by_contra! H
    refine hs₃ ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
    · have h1 := hs₁' ν
      have h2 := (H ν).1
      change lo ν ≤ s ν
      omega
    · have h1 := hs₂' ν
      have h2 := (H ν).2
      change s ν ≤ hi ν
      omega
  obtain ⟨ν, hν⟩ : ∃ ν, Function.update s ν (lo ν - 1) μ = s μ := by
    by_cases h : s μ = lo μ - 1
    · exact ⟨μ, by rw [Function.update_self, h]⟩
    · obtain ⟨ν, hν⟩ := exists_ne μ
      exact ⟨ν, Function.update_of_ne hν.symm _ _⟩
  have ht₁ : lo - 1 ≤ Function.update s ν (lo ν - 1) := fun j ↦ by
    by_cases h : j = ν
    · subst h
      simp
    · rw [Function.update_of_ne h]
      exact hs₁ j
  have ht₂ : Function.update s ν (lo ν - 1) ≤ s := fun j ↦ by
    by_cases h : j = ν
    · subst h
      simpa using hs₁' j
    · exact (Function.update_of_ne h _ _).le
  have hA : Set.Icc (lo - 1) (Function.update s ν (lo ν - 1)) ⊆
      Set.Icc (lo - 1) (hi + 1) \ Set.Icc lo hi :=
    Icc_subset_Icc_sub_one_add_one_sdiff_Icc le_rfl (ht₂.trans hs₂) (μ := ν) (by simp)
      (.inl (by simp))
  have hB : Set.Icc (Function.update s ν (lo ν - 1)) s ⊆
      Set.Icc (lo - 1) (hi + 1) \ Set.Icc lo hi :=
    Icc_subset_Icc_sub_one_add_one_sdiff_Icc ht₁ hs₂ hν hμ
  obtain ⟨p₁, hp₁, hps₁⟩ := exists_walk_hasse_pi_int_of_le ht₁
  obtain ⟨p₂, hp₂, hps₂⟩ := exists_walk_hasse_pi_int_of_le ht₂
  refine ⟨p₁.append p₂, ?_, fun w hw ↦ ?_⟩
  · rw [Walk.length_append, Nat.cast_add, hp₁, hp₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rcases (Walk.mem_support_append_iff p₁ p₂).1 hw with hw | hw
    · exact hA (hps₁ w hw)
    · exact hB (hps₂ w hw)

/-- Two sites of the shell of a box with enlarged sides `hi ν + 1 - (lo ν - 1) ≤ D` are joined
inside the shell by a walk of length at most `2 d D`, `d = |ι| ≥ 2`. -/
theorem exists_walk_hasse_pi_int_shell_shell [Fintype ι] [Nontrivial ι] {lo hi s s' : ι → ℤ}
    {D : ℕ} (hD : ∀ ν, hi ν + 1 - (lo ν - 1) ≤ D)
    (hs : s ∈ Set.Icc (lo - 1) (hi + 1) \ Set.Icc lo hi)
    (hs' : s' ∈ Set.Icc (lo - 1) (hi + 1) \ Set.Icc lo hi) :
    ∃ σ : (hasse (ι → ℤ)).Walk s s', σ.length ≤ 2 * (Fintype.card ι * D) ∧
      ∀ w ∈ σ.support, w ∈ Set.Icc (lo - 1) (hi + 1) \ Set.Icc lo hi := by
  have bound : ∀ s ∈ Set.Icc (lo - 1) (hi + 1) \ Set.Icc lo hi,
      ∀ p : (hasse (ι → ℤ)).Walk (lo - 1) s, (p.length : ℤ) = ∑ ν, (s ν - (lo - 1) ν) →
        p.length ≤ Fintype.card ι * D := by
    intro s hs p hp
    have h : ∑ ν, (s ν - (lo - 1) ν) ≤ ∑ _ν : ι, (D : ℤ) := Finset.sum_le_sum fun ν _ ↦ by
      have h1 : s ν ≤ (hi + 1) ν := hs.1.2 ν
      have h2 := hD ν
      simp only [Pi.add_apply, Pi.one_apply] at h1
      simp only [Pi.sub_apply, Pi.one_apply]
      omega
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp] at h
    exact_mod_cast h
  obtain ⟨p, hp, hps⟩ := exists_walk_hasse_pi_int_shell hs
  obtain ⟨p', hp', hps'⟩ := exists_walk_hasse_pi_int_shell hs'
  refine ⟨p.reverse.append p', ?_, fun w hw ↦ ?_⟩
  · rw [Walk.length_append, Walk.length_reverse]
    have := bound s hs p hp
    have := bound s' hs' p' hp'
    omega
  · rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    exact hw.elim (hps w) (hps' w)

/-- The separation `dist_∞(H, H') ≥ 2` of a nonempty box `H = [lo, hi]` from a box `H'` makes the
one-cell enlargement `[lo - 1, hi + 1]` of `H` disjoint from `H'`. -/
theorem disjoint_Icc_sub_one_add_one_of_two_le_dist [Fintype ι] {lo hi lo' hi' : ι → ℤ}
    (hne : lo ≤ hi) (h : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo' hi', 2 ≤ Dist.dist x y) :
    Disjoint (Set.Icc (lo - 1) (hi + 1)) (Set.Icc lo' hi') := by
  refine Set.disjoint_left.2 fun z hz hz' ↦ ?_
  have hy : (fun ν ↦ max (lo ν) (min (hi ν) (z ν))) ∈ Set.Icc lo hi :=
    ⟨fun ν ↦ le_max_left _ _, fun ν ↦ max_le (hne ν) (min_le_left _ _)⟩
  have h1 : Dist.dist (fun ν ↦ max (lo ν) (min (hi ν) (z ν))) z ≤ 1 := by
    refine (dist_pi_le_iff zero_le_one).2 fun ν ↦ ?_
    rw [Int.dist_eq']
    have h₁ : (lo - 1) ν ≤ z ν := hz.1 ν
    have h₂ : z ν ≤ (hi + 1) ν := hz.2 ν
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h₁ h₂
    have : |max (lo ν) (min (hi ν) (z ν)) - z ν| ≤ 1 := by
      rw [abs_le, max_def, min_def]
      split_ifs <;> constructor <;> omega
    exact_mod_cast this
  linarith [h _ hy z hz']

/-- **(6.1) for a finite set `t` of holes**, with the enlarged holes inside `P` and the enlargement
of each hole disjoint from the other holes: a walk from `a` to `x` inside `P` avoiding the holes
of `t`, of length at most `d D + |t| (2 d D)`. One detour per hole (`Walk.exists_detour_around`). -/
theorem exists_walk_hasse_pi_int_length_le_of_finset_holes [Fintype ι] [Nontrivial ι] {κ : Type*}
    {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D) {lo hi : κ → ι → ℤ}
    (hP : ∀ i, a ≤ lo i - 1 ∧ hi i + 1 ≤ b)
    (hsep : ∀ i l, i ≠ l → Disjoint (Set.Icc (lo i - 1) (hi i + 1)) (Set.Icc (lo l) (hi l)))
    (t : Finset κ) {x : ι → ℤ} (hx : x ∈ Set.Icc a b)
    (hxt : ∀ i ∈ t, x ∉ Set.Icc (lo i) (hi i)) :
    ∃ p : (hasse (ι → ℤ)).Walk a x,
      p.length ≤ Fintype.card ι * D + t.card * (2 * (Fintype.card ι * D)) ∧
      ∀ w ∈ p.support, w ∈ Set.Icc a b ∧ ∀ i ∈ t, w ∉ Set.Icc (lo i) (hi i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨p, hp, hps⟩ := exists_walk_hasse_pi_int_of_le hx.1
    refine ⟨p, ?_, fun w hw ↦ ⟨⟨(hps w hw).1, (hps w hw).2.trans hx.2⟩, by simp⟩⟩
    have h : ∑ ν, (x ν - a ν) ≤ ∑ _ν : ι, (D : ℤ) := Finset.sum_le_sum fun ν _ ↦ by
      have h1 : x ν ≤ b ν := hx.2 ν
      have h2 := hD ν
      omega
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp] at h
    simp only [Finset.card_empty, zero_mul, add_zero]
    exact_mod_cast h
  | insert i t hit ih =>
    obtain ⟨p, hp, hps⟩ := ih fun l hl ↦ hxt l (Finset.mem_insert_of_mem hl)
    have hD' : ∀ ν, hi i ν + 1 - (lo i ν - 1) ≤ D := fun ν ↦ by
      have h1 : a ν ≤ (lo i - 1) ν := (hP i).1 ν
      have h2 : (hi i + 1) ν ≤ b ν := (hP i).2 ν
      have := hD ν
      simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h1 h2
      omega
    have ha : a ∉ Set.Icc (lo i) (hi i) := fun h ↦ by
      obtain ⟨μ⟩ := (inferInstance : Nonempty ι)
      have h1 : a μ ≤ (lo i - 1) μ := (hP i).1 μ
      have h2 : lo i μ ≤ a μ := h.1 μ
      simp only [Pi.sub_apply, Pi.one_apply] at h1
      omega
    obtain ⟨q, hq, hqs⟩ := Walk.exists_detour_around (H := Set.Icc (lo i) (hi i))
      (S := Set.Icc (lo i - 1) (hi i + 1) \ Set.Icc (lo i) (hi i))
      (K := 2 * (Fintype.card ι * D))
      (fun s y hs hy hsy ↦ ⟨mem_Icc_sub_one_add_one_of_hasse_pi_int_adj hy hsy, hs⟩)
      (fun s hs ↦ hs.2) (fun s hs s' hs' ↦ exists_walk_hasse_pi_int_shell_shell hD' hs hs')
      p ha (hxt i (Finset.mem_insert_self i t))
    refine ⟨q, ?_, fun w hw ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hit, add_mul, one_mul]
      omega
    · obtain ⟨hw₁ | hw₁, hw₂⟩ := hqs w hw
      · refine ⟨(hps w hw₁).1, fun l hl ↦ ?_⟩
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact hw₂
        · exact (hps w hw₁).2 l hl
      · refine ⟨⟨(hP i).1.trans hw₁.1.1, hw₁.1.2.trans (hP i).2⟩, fun l hl ↦ ?_⟩
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact hw₂
        · exact Set.disjoint_left.1 (hsep i l (by rintro rfl; exact hit hl)) hw₁.1

/-- `[lo - 1, hi + 1]` is nonempty when `[lo, hi]` is. -/
theorem sub_one_le_add_one {lo hi : ι → ℤ} (hne : lo ≤ hi) : lo - 1 ≤ hi + 1 := fun ν ↦ by
  have h : lo ν ≤ hi ν := hne ν
  simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
  omega

/-- **Boxes with box holes are connected, with a linear detour bound** (Codex rs44 (6.1)). Let
`d = |ι| ≥ 2`, `P = [a, b]` with sides `b ν - a ν ≤ D`, and `H_i = [lo i, hi i]` (`i ∈ κ`,
`n = |κ|`) nonempty boxes with `[lo i - 1, hi i + 1] ⊆ P` and `dist_∞(H_i, H_l) ≥ 2` for `i ≠ l`.
Every site `x` of `P ∖ ⋃ H_i` is joined to the corner `a` by a walk of the nearest-neighbour
graph inside `P ∖ ⋃ H_i` of length at most `d (2 n + 1) D`. -/
theorem exists_walk_hasse_pi_int_length_le_of_holes [Fintype ι] [Nontrivial ι] {κ : Type*}
    [Fintype κ] {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D) {lo hi : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {x : ι → ℤ} (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) :
    ∃ p : (hasse (ι → ℤ)).Walk a x,
      p.length ≤ Fintype.card ι * (2 * Fintype.card κ + 1) * D ∧
      ∀ w ∈ p.support, w ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) := by
  have hP' : ∀ i, a ≤ lo i - 1 ∧ hi i + 1 ≤ b := fun i ↦
    (Set.Icc_subset_Icc_iff (sub_one_le_add_one (hne i))).1 (hP i)
  obtain ⟨p, hp, hps⟩ := exists_walk_hasse_pi_int_length_le_of_finset_holes hD hP'
    (fun i l hil ↦ disjoint_Icc_sub_one_add_one_of_two_le_dist (hne i) (hsep i l hil))
    Finset.univ hx.1 fun i _ hxi ↦ hx.2 (Set.mem_iUnion.2 ⟨i, hxi⟩)
  refine ⟨p, hp.trans_eq (by rw [Finset.card_univ]; ring), fun w hw ↦
    ⟨(hps w hw).1, fun hwU ↦ ?_⟩⟩
  obtain ⟨i, hwi⟩ := Set.mem_iUnion.1 hwU
  exact (hps w hw).2 i (Finset.mem_univ i) hwi

/-- The corner `a` of `P = [a, b]` lies in `P ∖ ⋃ H_i` when the enlarged nonempty holes lie
in `P`. -/
theorem left_mem_Icc_sdiff_iUnion_Icc [Nonempty ι] {κ : Type*} {a b : ι → ℤ} (hab : a ≤ b)
    {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b) :
    a ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) := by
  refine ⟨⟨le_rfl, hab⟩, fun h ↦ ?_⟩
  obtain ⟨i, hai⟩ := Set.mem_iUnion.1 h
  obtain ⟨μ⟩ := (inferInstance : Nonempty ι)
  have h1 : a μ ≤ (lo i - 1) μ := (hP i ⟨le_rfl, sub_one_le_add_one (hne i)⟩).1 μ
  have h2 : lo i μ ≤ a μ := hai.1 μ
  simp only [Pi.sub_apply, Pi.one_apply] at h1
  omega

/-- **(6.1) in the induced graph** (Codex rs44 (6.1)): under the hypotheses of
`exists_walk_hasse_pi_int_length_le_of_holes` and `a ≤ b`, the corner `a` is joined to every site
of `P ∖ ⋃ H_i` by a path of the nearest-neighbour graph induced on `P ∖ ⋃ H_i` of length at most
`d (2 n + 1) D`. -/
theorem exists_isPath_induce_hasse_pi_int_length_le [Fintype ι] [Nontrivial ι] {κ : Type*}
    [Fintype κ] {a b : ι → ℤ} (hab : a ≤ b) {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D)
    {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    (x : ↥(Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))) :
    ∃ p : ((hasse (ι → ℤ)).induce (Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))).Walk
        ⟨a, left_mem_Icc_sdiff_iUnion_Icc hab hne hP⟩ x,
      p.IsPath ∧ p.length ≤ Fintype.card ι * (2 * Fintype.card κ + 1) * D := by
  obtain ⟨p, hp, hps⟩ := exists_walk_hasse_pi_int_length_le_of_holes hD hne hP hsep x.2
  exact ⟨(p.induce _ hps).bypass, Walk.bypass_isPath _,
    (Walk.length_bypass_le_length _).trans ((Walk.length_induce (w := p) hps).trans_le hp)⟩

/-- **The nearest-neighbour graph induced on a box with box holes is connected** (Codex rs44
§6.1): `|ι| ≥ 2`, `a ≤ b`, nonempty holes whose one-cell enlargements lie in `[a, b]`, at
sup-distance at least `2` from each other. -/
theorem connected_induce_hasse_pi_int_sdiff_iUnion_Icc [Fintype ι] [Nontrivial ι] {κ : Type*}
    [Finite κ] {a b : ι → ℤ} (hab : a ≤ b) {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y) :
    ((hasse (ι → ℤ)).induce (Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i))).Connected := by
  have := Fintype.ofFinite κ
  have hD : ∀ ν, b ν - a ν ≤ ((∑ μ, (b μ - a μ).toNat : ℕ) : ℤ) := fun ν ↦ by
    have h1 := Finset.single_le_sum (f := fun μ ↦ (b μ - a μ).toNat)
      (fun μ _ ↦ Nat.zero_le _) (Finset.mem_univ ν)
    have h2 := Int.self_le_toNat (b ν - a ν)
    omega
  refine (connected_iff _).2 ⟨fun x y ↦ ?_, ⟨⟨a, left_mem_Icc_sdiff_iUnion_Icc hab hne hP⟩⟩⟩
  obtain ⟨p, -, -⟩ := exists_isPath_induce_hasse_pi_int_length_le hab hD hne hP hsep x
  obtain ⟨q, -, -⟩ := exists_isPath_induce_hasse_pi_int_length_le hab hD hne hP hsep y
  exact ⟨p.reverse.append q⟩

end Box

/-! ### Product cells of a box with box holes (rs44 §6.2) -/

section Cells

variable {ι κ : Type*} [Fintype κ]

/-- **The cut points of coordinate `ν`** (Codex rs44 §6.2): the lower endpoints `lo i ν` of the
holes and the points `hi i ν + 1` one past their upper endpoints. -/
def holeCuts (lo hi : κ → ι → ℤ) (ν : ι) : Finset ℤ :=
  Finset.univ.image (fun i ↦ lo i ν) ∪ Finset.univ.image (fun i ↦ hi i ν + 1)

/-- **The product cell of a site** (Codex rs44 §6.2): in each coordinate `ν`, the number of cut
points `≤ x ν`. The product cells are the fibres of `holeCell lo hi`; each lies inside a hole or
misses every hole (`mem_Icc_iff_of_holeCell_eq`), is convex in each coordinate
(`holeCell_eq_of_mem_uIcc`), and there are at most `(2 n + 1) ^ d` of them
(`card_image_holeCell_le`). -/
def holeCell (lo hi : κ → ι → ℤ) (x : ι → ℤ) (ν : ι) : ℕ :=
  ((holeCuts lo hi ν).filter (· ≤ x ν)).card

theorem card_holeCuts_le (lo hi : κ → ι → ℤ) (ν : ι) :
    (holeCuts lo hi ν).card ≤ 2 * Fintype.card κ := by
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := Finset.univ) (f := fun i ↦ lo i ν)
  have h2 := Finset.card_image_le (s := Finset.univ) (f := fun i ↦ hi i ν + 1)
  rw [Finset.card_univ] at h1 h2
  omega

theorem holeCell_le (lo hi : κ → ι → ℤ) (x : ι → ℤ) (ν : ι) :
    holeCell lo hi x ν ≤ 2 * Fintype.card κ :=
  (Finset.card_filter_le _ _).trans (card_holeCuts_le lo hi ν)

/-- Equal cell indices give equal sets of cut points below the coordinates. -/
theorem filter_le_eq_of_holeCell_eq {lo hi : κ → ι → ℤ} {x y : ι → ℤ}
    (h : holeCell lo hi x = holeCell lo hi y) (ν : ι) :
    (holeCuts lo hi ν).filter (· ≤ x ν) = (holeCuts lo hi ν).filter (· ≤ y ν) := by
  have hc : ((holeCuts lo hi ν).filter (· ≤ x ν)).card =
      ((holeCuts lo hi ν).filter (· ≤ y ν)).card := congrFun h ν
  have mono : ∀ {s t : ℤ}, s ≤ t → (holeCuts lo hi ν).filter (· ≤ s) ⊆
      (holeCuts lo hi ν).filter (· ≤ t) := fun hst c hc ↦ by
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans hst⟩
  rcases le_total (x ν) (y ν) with hxy | hxy
  · exact Finset.eq_of_subset_of_card_le (mono hxy) hc.ge
  · exact (Finset.eq_of_subset_of_card_le (mono hxy) hc.le).symm

/-- **A product cell lies inside a hole or misses it.** -/
theorem mem_Icc_iff_of_holeCell_eq {lo hi : κ → ι → ℤ} {x y : ι → ℤ}
    (h : holeCell lo hi x = holeCell lo hi y) (i : κ) :
    x ∈ Set.Icc (lo i) (hi i) ↔ y ∈ Set.Icc (lo i) (hi i) := by
  have key : ∀ z : ι → ℤ, z ∈ Set.Icc (lo i) (hi i) ↔ ∀ ν,
      lo i ν ∈ (holeCuts lo hi ν).filter (· ≤ z ν) ∧
        hi i ν + 1 ∉ (holeCuts lo hi ν).filter (· ≤ z ν) := fun z ↦ by
    have hlo : ∀ ν, lo i ν ∈ holeCuts lo hi ν := fun ν ↦
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hhi : ∀ ν, hi i ν + 1 ∈ holeCuts lo hi ν := fun ν ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i ↦ hi i ν + 1) (Finset.mem_univ i))
    simp only [Finset.mem_filter, hlo, hhi, true_and, not_le]
    exact ⟨fun hz ν ↦ ⟨hz.1 ν, by have : z ν ≤ hi i ν := hz.2 ν; omega⟩,
      fun hz ↦ ⟨fun ν ↦ (hz ν).1, fun ν ↦ by have := (hz ν).2; change z ν ≤ hi i ν; omega⟩⟩
  rw [key, key]
  simp only [filter_le_eq_of_holeCell_eq h]

/-- **Product cells are convex in each coordinate**: a site whose every coordinate lies between
those of two sites of one cell lies in that cell. -/
theorem holeCell_eq_of_mem_uIcc {lo hi : κ → ι → ℤ} {x y z : ι → ℤ}
    (h : holeCell lo hi x = holeCell lo hi y) (hz : ∀ ν, z ν ∈ Set.uIcc (x ν) (y ν)) :
    holeCell lo hi z = holeCell lo hi x := by
  funext ν
  have hxy := filter_le_eq_of_holeCell_eq h ν
  have mono : ∀ {s t : ℤ}, s ≤ t → (holeCuts lo hi ν).filter (· ≤ s) ⊆
      (holeCuts lo hi ν).filter (· ≤ t) := fun hst c hc ↦ by
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans hst⟩
  change ((holeCuts lo hi ν).filter (· ≤ z ν)).card = ((holeCuts lo hi ν).filter (· ≤ x ν)).card
  rcases Set.mem_uIcc.1 (hz ν) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact congrArg Finset.card ((Finset.Subset.antisymm (mono h2) (hxy ▸ mono h1)).trans hxy.symm)
  · exact congrArg Finset.card (Finset.Subset.antisymm (mono h2) (hxy ▸ mono h1))

/-- **There are at most `(2 n + 1) ^ d` product cells** (Codex rs44 §6.2, `Q = (2n+1)^d`). -/
theorem card_image_holeCell_le [Fintype ι] (lo hi : κ → ι → ℤ) (s : Finset (ι → ℤ)) :
    (s.image (holeCell lo hi)).card ≤ (2 * Fintype.card κ + 1) ^ Fintype.card ι := by
  classical
  have hsub : s.image (holeCell lo hi) ⊆
      Fintype.piFinset fun _ : ι ↦ Finset.range (2 * Fintype.card κ + 1) := by
    intro k hk
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
    exact Fintype.mem_piFinset.2 fun ν ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (holeCell_le _ _ x ν))
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]

end Cells

/-! ### Root paths of a ranked parent map -/

section RootPath

/-- **The root paths of a ranked parent map.** Let `parent` fix `r` and send every other vertex
`x` of `A` to an adjacent vertex of `A` of smaller `rank`, and let `g` bound the straight pieces:
along `x → parent x` either `g` drops by one, or the next step is the same step and `g` does not
grow. Then every `x ∈ A` has a path to `r` through the vertices `parent^[j] x`, inside `A`, of
length at most `rank x` and with at most `g x` straight pieces. -/
theorem exists_isPath_getVert_eq_iterate {V : Type*} [AddGroup V] [DecidableEq V]
    {G : SimpleGraph V} {A : Set V} {r : V} (hr : r ∈ A) {parent : V → V} {rank g : V → ℕ}
    (hpr : parent r = r)
    (h : ∀ x ∈ A, x ≠ r → parent x ∈ A ∧ G.Adj x (parent x) ∧ rank (parent x) < rank x ∧
      (g (parent x) + 1 ≤ g x ∨
        parent x ≠ r ∧ parent (parent x) - parent x = parent x - x ∧ g (parent x) ≤ g x)) :
    ∀ x ∈ A, ∃ p : G.Walk x r, p.IsPath ∧ p.length ≤ rank x ∧
      (∀ j, p.getVert j = parent^[j] x) ∧ (∀ w ∈ p.support, w ∈ A) ∧
      ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤ g x := by
  have hbase : ∃ p : G.Walk r r, p.IsPath ∧ p.length ≤ rank r ∧
      (∀ j, p.getVert j = parent^[j] r) ∧ (∀ w ∈ p.support, w ∈ A ∧ rank w ≤ rank r) ∧
      ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤ g r ∧
      (p.darts.map fun e ↦ e.snd - e.fst).head? =
        if r = r then none else some (parent r - r) := by
    refine ⟨Walk.nil, Walk.IsPath.nil, Nat.zero_le _,
      fun j ↦ (Function.iterate_fixed hpr j).symm, fun w hw ↦ ?_, Nat.zero_le _, by simp⟩
    rw [Walk.support_nil, List.mem_singleton] at hw
    rw [hw]
    exact ⟨hr, le_rfl⟩
  have key : ∀ n, ∀ x ∈ A, rank x < n → ∃ p : G.Walk x r, p.IsPath ∧ p.length ≤ rank x ∧
      (∀ j, p.getVert j = parent^[j] x) ∧ (∀ w ∈ p.support, w ∈ A ∧ rank w ≤ rank x) ∧
      ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤ g x ∧
      (p.darts.map fun e ↦ e.snd - e.fst).head? =
        if x = r then none else some (parent x - x) := by
    intro n
    induction n with
    | zero => intro x _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx hxn
      by_cases hxr : x = r
      · exact hxr ▸ hbase
      obtain ⟨hpA, hadj, hlt, hcase⟩ := h x hx hxr
      obtain ⟨q, hq, hql, hqv, hqs, hqp, hqh⟩ := ih (parent x) hpA (by omega)
      have e1 : (Walk.cons hadj q).darts.map (fun e ↦ e.snd - e.fst) =
          (parent x - x) :: q.darts.map (fun e ↦ e.snd - e.fst) := rfl
      refine ⟨Walk.cons hadj q, (Walk.cons_isPath_iff hadj q).2 ⟨hq, fun hm ↦ ?_⟩, ?_,
        fun j ↦ ?_, fun w hw ↦ ?_, ?_, ?_⟩
      · exact absurd (hqs x hm).2 (not_le.2 hlt)
      · rw [Walk.length_cons]; omega
      · cases j with
        | zero => rfl
        | succ j => rw [Walk.getVert_cons_succ, hqv, Function.iterate_succ_apply]
      · rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ⟨hx, le_rfl⟩
        · exact ⟨(hqs w hw).1, (hqs w hw).2.trans hlt.le⟩
      · rw [e1]
        have h1 := List.length_destutter_ne_cons_le (parent x - x)
          (q.darts.map fun e ↦ e.snd - e.fst)
        rcases hcase with hg | ⟨hne, h2, hg⟩
        · omega
        · rw [ite_eq_right hne, h2, List.head?_eq_some_iff] at hqh
          obtain ⟨tl, htl⟩ := hqh
          rw [htl, List.destutter_cons_cons_of_not _ _ fun h ↦ h rfl, ← htl]
          omega
      · rw [e1, ite_eq_right hxr]; rfl
  intro x hx
  obtain ⟨p, hp, hpl, hpv, hps, hpp, -⟩ := key (rank x + 1) x hx (Nat.lt_succ_self _)
  exact ⟨p, hp, hpl, hpv, fun w hw ↦ (hps w hw).1, hpp⟩

end RootPath

/-! ### The corridor tree of a box with box holes (rs44 §6.2) -/

section Corridor

variable {ι : Type*}

open Function

/-- **The axial step towards a site** (the axial tree of a product cell, Codex rs44 §6.2, rs66 §3):
from `x ≠ y`, one unit step towards `y` in the first coordinate, in the order of `ι`, in which
they differ (`axialStep_eq_update`); `x` itself if `x = y`. -/
def axialStep [Fintype ι] [LinearOrder ι] (x y : ι → ℤ) : ι → ℤ :=
  if h : (Finset.univ.filter fun μ ↦ x μ ≠ y μ).Nonempty then
    let μ := (Finset.univ.filter fun μ ↦ x μ ≠ y μ).min' h
    update x μ (if x μ < y μ then x μ + 1 else x μ - 1)
  else x

/-- The axial step from `x ≠ y` moves the first coordinate `μ` in which `x` and `y` differ by one
unit towards `y`. -/
theorem axialStep_eq_update [Fintype ι] [LinearOrder ι] {x y : ι → ℤ} (h : x ≠ y) :
    ∃ μ, x μ ≠ y μ ∧ (∀ ν, x ν ≠ y ν → μ ≤ ν) ∧
      axialStep x y = update x μ (if x μ < y μ then x μ + 1 else x μ - 1) := by
  have hne : (Finset.univ.filter fun μ ↦ x μ ≠ y μ).Nonempty := by
    obtain ⟨μ, hμ⟩ := Function.ne_iff.1 h
    exact ⟨μ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hμ⟩⟩
  exact ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2,
    fun ν hν ↦ Finset.min'_le (Finset.univ.filter fun μ ↦ x μ ≠ y μ) ν
      (Finset.mem_filter.2 ⟨Finset.mem_univ ν, hν⟩),
    by rw [axialStep, dite_eq_left hne]⟩

theorem axialStep_self [Fintype ι] [LinearOrder ι] (x : ι → ℤ) : axialStep x x = x :=
  dite_eq_right fun ⟨_, h⟩ ↦ (Finset.mem_filter.1 h).2 rfl

/-- **The axial step** (Codex rs44 §6.2): from `x ≠ y` it is a nearest-neighbour step inside the
box spanned by `x` and `y` and lowers the `ℓ¹` distance to `y` by one; it lowers the number of
coordinates in which the sites differ, or the next step towards `y` is the same step. -/
theorem axialStep_spec [Fintype ι] [LinearOrder ι] {x y : ι → ℤ} (hxy : x ≠ y) :
    (hasse (ι → ℤ)).Adj x (axialStep x y) ∧ (∀ μ, axialStep x y μ ∈ Set.uIcc (x μ) (y μ)) ∧
      ∑ μ, (axialStep x y μ - y μ).natAbs + 1 = ∑ μ, (x μ - y μ).natAbs ∧
      ((Finset.univ.filter fun μ ↦ axialStep x y μ ≠ y μ).card + 1 =
          (Finset.univ.filter fun μ ↦ x μ ≠ y μ).card ∨
        axialStep x y ≠ y ∧ axialStep (axialStep x y) y - axialStep x y = axialStep x y - x ∧
          (Finset.univ.filter fun μ ↦ axialStep x y μ ≠ y μ).card =
            (Finset.univ.filter fun μ ↦ x μ ≠ y μ).card) := by
  -- the new value of the coordinate `μ₀`: one step from `s` towards `t`
  have hv (s t : ℤ) (h : s ≠ t) : (if s < t then s + 1 else s - 1) ∈ Set.uIcc s t ∧
      ((if s < t then s + 1 else s - 1) - t).natAbs + 1 = (s - t).natAbs ∧
      ((if s < t then s + 1 else s - 1) ≠ t →
        (if (if s < t then s + 1 else s - 1) < t then (if s < t then s + 1 else s - 1) + 1
          else (if s < t then s + 1 else s - 1) - 1) - (if s < t then s + 1 else s - 1) =
          (if s < t then s + 1 else s - 1) - s) ∧
      (s + 1 = (if s < t then s + 1 else s - 1) ∨ (if s < t then s + 1 else s - 1) + 1 = s) := by
    rw [Set.mem_uIcc]
    split_ifs <;> omega
  obtain ⟨μ₀, hμ, hmin, hstx⟩ := axialStep_eq_update hxy
  obtain ⟨hv₁, hv₂, hv₃, hv₄⟩ := hv (x μ₀) (y μ₀) hμ
  set w := if x μ₀ < y μ₀ then x μ₀ + 1 else x μ₀ - 1 with hw
  rw [hstx]
  refine ⟨?_, fun μ ↦ ?_, ?_, ?_⟩
  · rw [hasse_pi_int_adj]
    refine ⟨μ₀, hv₄.imp (fun h ↦ ?_) (fun h ↦ ?_)⟩
    · funext ν
      by_cases hν : ν = μ₀
      · rw [hν]; simp [h]
      · simp [hν]
    · funext ν
      by_cases hν : ν = μ₀
      · rw [hν]; simp [h]
      · simp [hν]
  · by_cases hν : μ = μ₀
    · rw [hν]; simpa using hv₁
    · simp [hν]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ μ₀), update_self, add_right_comm, hv₂]
    congr 1
    exact Finset.sum_congr rfl fun ν hν ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hν)]
  · by_cases hwy : w = y μ₀
    · left
      have : (Finset.univ.filter fun μ ↦ update x μ₀ w μ ≠ y μ) =
          (Finset.univ.filter fun μ ↦ x μ ≠ y μ).erase μ₀ := by
        ext ν
        by_cases hν : ν = μ₀
        · rw [hν]; simp [hwy]
        · simp [hν]
      rw [this, Finset.card_erase_add_one (by simpa using hμ)]
    · right
      have hne : update x μ₀ w ≠ y := fun h ↦ hwy (by rw [← h, update_self])
      have hD : (Finset.univ.filter fun μ ↦ update x μ₀ w μ ≠ y μ) =
          (Finset.univ.filter fun μ ↦ x μ ≠ y μ) := by
        ext ν
        by_cases hν : ν = μ₀
        · rw [hν]; simp [hwy, hμ]
        · simp [hν]
      refine ⟨hne, ?_, by rw [hD]⟩
      -- the next step is in the same coordinate
      obtain ⟨μ', hμ', hmin', hst'⟩ := axialStep_eq_update hne
      have hm' : μ' = μ₀ := by
        refine le_antisymm (hmin' μ₀ (by simpa using hwy)) (hmin _ ?_)
        have : μ' ∈ Finset.univ.filter fun μ ↦ x μ ≠ y μ := by
          rw [← hD]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hμ'⟩
        exact (Finset.mem_filter.1 this).2
      rw [hst', hm']
      funext ν
      by_cases hν : ν = μ₀
      · rw [hν]; simpa using hv₃ hwy
      · simp [hν]

/-- The axial step of `axialStep_spec`, for any finite set of coordinates (with the order
`Fintype.equivFin`). -/
theorem exists_axialStep_hasse_pi_int [Fintype ι] :
    ∃ st : (ι → ℤ) → (ι → ℤ) → ι → ℤ, ∀ x y, x ≠ y →
      (hasse (ι → ℤ)).Adj x (st x y) ∧ (∀ μ, st x y μ ∈ Set.uIcc (x μ) (y μ)) ∧
      ∑ μ, (st x y μ - y μ).natAbs + 1 = ∑ μ, (x μ - y μ).natAbs ∧
      ((Finset.univ.filter fun μ ↦ st x y μ ≠ y μ).card + 1 =
          (Finset.univ.filter fun μ ↦ x μ ≠ y μ).card ∨
        st x y ≠ y ∧ st (st x y) y - st x y = st x y - x ∧
          (Finset.univ.filter fun μ ↦ st x y μ ≠ y μ).card =
            (Finset.univ.filter fun μ ↦ x μ ≠ y μ).card) :=
  letI : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  ⟨axialStep, fun _ _ ↦ axialStep_spec⟩

/-- **A free negative step** (Codex rs66 §2). Under the hypotheses of (6.1)
(`exists_walk_hasse_pi_int_length_le_of_holes`), every site `x ≠ a` of `A = P ∖ ⋃ H_i` has a
neighbour `x - e_μ` in `A` with `a_μ < x_μ`. Two blocked candidates `x - e_μ`, `x - e_ν` lie in
one hole (the enlargement of the hole of the first contains the second), and that hole then
contains `x`; a single candidate is free, since every hole lies above the lower faces of `P`. -/
theorem exists_sub_single_mem_Icc_sdiff_iUnion_Icc [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {κ : Type*} {a b : ι → ℤ} {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    {x : ι → ℤ} (hx : x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) (hxa : x ≠ a) :
    ∃ μ, a μ < x μ ∧ x - Pi.single μ 1 ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) := by
  have hlo : ∀ i ν, a ν + 1 ≤ lo i ν := fun i ν ↦ by
    have h := ((Set.Icc_subset_Icc_iff (sub_one_le_add_one (hne i))).1 (hP i)).1 ν
    simp only [Pi.sub_apply, Pi.one_apply] at h
    omega
  have hc : ∀ μ ρ, (x - Pi.single μ 1 : ι → ℤ) ρ = if ρ = μ then x ρ - 1 else x ρ := fun μ ρ ↦ by
    by_cases h : ρ = μ
    · subst h; simp
    · simp [h]
  have hPμ : ∀ μ, a μ < x μ → x - Pi.single μ 1 ∈ Set.Icc a b := fun μ hμ ↦
    ⟨fun ρ ↦ by
        have h1 : a ρ ≤ x ρ := hx.1.1 ρ
        change a ρ ≤ (x - Pi.single μ 1 : ι → ℤ) ρ
        rw [hc]
        split_ifs with h
        · subst h; omega
        · exact h1,
      fun ρ ↦ by
        have h1 : x ρ ≤ b ρ := hx.1.2 ρ
        change (x - Pi.single μ 1 : ι → ℤ) ρ ≤ b ρ
        rw [hc]
        split_ifs <;> omega⟩
  by_contra hno
  push Not at hno
  have hblk : ∀ μ, a μ < x μ → ∃ i, x - Pi.single μ 1 ∈ Set.Icc (lo i) (hi i) := fun μ hμ ↦ by
    by_contra h
    push Not at h
    exact hno μ hμ ⟨hPμ μ hμ, fun hU ↦ by
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hU
      exact h i hxi⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, a μ < x μ := by
    by_contra h
    push Not at h
    exact hxa (funext fun ν ↦ le_antisymm (h ν) (hx.1.1 ν))
  obtain ⟨i, hxi⟩ := hblk μ hμ
  obtain ⟨ν, hνμ⟩ := exists_ne μ
  have hν : a ν < x ν := by
    have h1 : lo i ν ≤ (x - Pi.single μ 1 : ι → ℤ) ν := hxi.1 ν
    rw [hc, ite_eq_right hνμ] at h1
    have := hlo i ν
    omega
  obtain ⟨l, hxl⟩ := hblk ν hν
  have hmem : x - Pi.single ν 1 ∈ Set.Icc (lo i - 1) (hi i + 1) := by
    refine ⟨fun ρ ↦ ?_, fun ρ ↦ ?_⟩
    · have h1 : lo i ρ ≤ (x - Pi.single μ 1 : ι → ℤ) ρ := hxi.1 ρ
      change lo i ρ - 1 ≤ (x - Pi.single ν 1 : ι → ℤ) ρ
      simp only [hc] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
    · have h1 : (x - Pi.single μ 1 : ι → ℤ) ρ ≤ hi i ρ := hxi.2 ρ
      change (x - Pi.single ν 1 : ι → ℤ) ρ ≤ hi i ρ + 1
      simp only [hc] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega
  obtain rfl : i = l := by
    by_contra h
    exact Set.disjoint_left.1 (disjoint_Icc_sub_one_add_one_of_two_le_dist (hne i) (hsep i l h))
      hmem hxl
  have key : ∀ ρ, lo i ρ ≤ x ρ ∧ x ρ ≤ hi i ρ := fun ρ ↦ by
    have h1 : lo i ρ ≤ (x - Pi.single μ 1 : ι → ℤ) ρ := hxi.1 ρ
    have h2 : (x - Pi.single μ 1 : ι → ℤ) ρ ≤ hi i ρ := hxi.2 ρ
    have h3 : lo i ρ ≤ (x - Pi.single ν 1 : ι → ℤ) ρ := hxl.1 ρ
    have h4 : (x - Pi.single ν 1 : ι → ℤ) ρ ≤ hi i ρ := hxl.2 ρ
    simp only [hc] at h1 h2 h3 h4
    by_cases hρ : ρ = μ
    · have hρν : ρ ≠ ν := fun h ↦ hνμ (h.symm.trans hρ)
      rw [ite_eq_right hρν] at h3 h4
      exact ⟨h3, h4⟩
    · rw [ite_eq_right hρ] at h1 h2
      exact ⟨h1, h2⟩
  exact hx.2 (Set.mem_iUnion.2 ⟨i, fun ρ ↦ (key ρ).1, fun ρ ↦ (key ρ).2⟩)

/-- **A unit step down lowers the height above `a` by one**: if `y ≤ x` are adjacent in `ℤ^ι`
and `a ≤ y`, then `∑ ν, (y ν - a ν) + 1 = ∑ ν, (x ν - a ν)`. -/
theorem sum_toNat_sub_add_one_of_adj_of_le [Fintype ι] {a x y : ι → ℤ}
    (hxy : (hasse (ι → ℤ)).Adj x y) (hyx : y ≤ x) (hay : a ≤ y) :
    ∑ ν, (y ν - a ν).toNat + 1 = ∑ ν, (x ν - a ν).toNat := by
  classical
  obtain ⟨μ, h | h⟩ := (hasse_pi_int_adj x y).1 hxy
  · have := hyx μ
    rw [← h] at this
    simp at this
  · subst h
    have key : ∀ ν, ((y + Pi.single μ 1 : ι → ℤ) ν - a ν).toNat =
        (y ν - a ν).toNat + if ν = μ then 1 else 0 := fun ν ↦ by
      have h1 : a ν ≤ y ν := hay ν
      by_cases hν : ν = μ
      · subst hν; simp; omega
      · simp [hν]
    simp only [key]
    simp [Finset.sum_add_distrib]

/-- The height `∑ ν, (x ν - a ν)` of a site of `[a, b]`, sides at most `D`, is at most `d D`. -/
theorem sum_toNat_sub_le_card_mul [Fintype ι] {a b x : ι → ℤ} {D : ℕ}
    (hD : ∀ ν, b ν - a ν ≤ D) (hx : x ∈ Set.Icc a b) :
    ∑ ν, (x ν - a ν).toNat ≤ Fintype.card ι * D := by
  refine (Finset.sum_le_card_nsmul _ _ D fun ν _ ↦ ?_).trans_eq (by simp)
  have h1 : a ν ≤ x ν := hx.1 ν
  have h2 : x ν ≤ b ν := hx.2 ν
  have := hD ν
  omega

/-- **The lower corner of the product cell of `x` in `[a, ∞)`** (Codex rs66 §3): in each
coordinate `ν` the largest of `a ν` and the cut points `≤ x ν` (`holeCuts`). For `a ≤ x` it lies
in the cell of `x` (`holeCell_holeCellCorner`), below `x`, and depends only on that cell. -/
def holeCellCorner {κ : Type*} [Fintype κ] (lo hi : κ → ι → ℤ) (a x : ι → ℤ) (ν : ι) : ℤ :=
  (insert (a ν) ((holeCuts lo hi ν).filter (· ≤ x ν))).max' (Finset.insert_nonempty _ _)

section CellCorner

variable {κ : Type*} [Fintype κ]

theorem le_holeCellCorner (lo hi : κ → ι → ℤ) (a x : ι → ℤ) : a ≤ holeCellCorner lo hi a x :=
  fun _ ↦ Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem holeCellCorner_le {lo hi : κ → ι → ℤ} {a x : ι → ℤ} (hx : a ≤ x) :
    holeCellCorner lo hi a x ≤ x := fun ν ↦
  Finset.max'_le _ _ _ fun t ht ↦ by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hx ν
    · exact (Finset.mem_filter.1 ht).2

theorem holeCell_holeCellCorner {lo hi : κ → ι → ℤ} {a x : ι → ℤ} (hx : a ≤ x) :
    holeCell lo hi (holeCellCorner lo hi a x) = holeCell lo hi x := funext fun ν ↦ by
  change ((holeCuts lo hi ν).filter (· ≤ holeCellCorner lo hi a x ν)).card =
    ((holeCuts lo hi ν).filter (· ≤ x ν)).card
  congr 1
  ext t
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1, h.2.trans (holeCellCorner_le hx ν)⟩,
    fun h ↦ ⟨h.1, Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 h))⟩⟩

theorem holeCellCorner_eq_of_holeCell_eq {lo hi : κ → ι → ℤ} (a : ι → ℤ) {x y : ι → ℤ}
    (h : holeCell lo hi x = holeCell lo hi y) :
    holeCellCorner lo hi a x = holeCellCorner lo hi a y := funext fun ν ↦ by
  simp only [holeCellCorner, filter_le_eq_of_holeCell_eq h ν]

/-- A coordinate of the lower corner above `a` is a cut point. -/
theorem holeCellCorner_mem_holeCuts {lo hi : κ → ι → ℤ} {a x : ι → ℤ} {ν : ι}
    (h : a ν < holeCellCorner lo hi a x ν) : holeCellCorner lo hi a x ν ∈ holeCuts lo hi ν := by
  rw [holeCellCorner] at h ⊢
  rcases Finset.mem_insert.1 (Finset.max'_mem (insert (a ν) ((holeCuts lo hi ν).filter (· ≤ x ν)))
    (Finset.insert_nonempty _ _)) with h' | h'
  · exact absurd h' (ne_of_gt h)
  · exact (Finset.mem_filter.1 h').1

theorem holeCellCorner_left (lo hi : κ → ι → ℤ) (a : ι → ℤ) : holeCellCorner lo hi a a = a :=
  le_antisymm (holeCellCorner_le le_rfl) (le_holeCellCorner lo hi a a)

end CellCorner

open scoped Classical in
/-- **The first free negative step** (Codex rs66 §2–§3): from `x`, the step `x - e_μ` in the first
direction `μ`, in the order of `ι`, with `x - e_μ ∈ A` (`corridorDescent_eq`); `x` itself if
there is none. -/
noncomputable def corridorDescent [Fintype ι] [LinearOrder ι] (A : Set (ι → ℤ)) (x : ι → ℤ) :
    ι → ℤ :=
  let F : Finset ι := Finset.univ.filter fun μ ↦ (x - Pi.single μ 1 : ι → ℤ) ∈ A
  if h : F.Nonempty then x - Pi.single (F.min' h) 1 else x

theorem corridorDescent_eq [Fintype ι] [LinearOrder ι] {A : Set (ι → ℤ)} {x : ι → ℤ} {μ : ι}
    (hμ : x - Pi.single μ 1 ∈ A) :
    ∃ σ, x - Pi.single σ 1 ∈ A ∧ (∀ ν, x - Pi.single ν 1 ∈ A → σ ≤ ν) ∧
      corridorDescent A x = x - Pi.single σ 1 := by
  classical
  unfold corridorDescent
  dsimp only
  split
  · next h => exact ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ h)).2,
      fun ν hν ↦ Finset.min'_le _ ν (Finset.mem_filter.2 ⟨Finset.mem_univ ν, hν⟩), rfl⟩
  · next h => exact absurd ⟨μ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hμ⟩⟩ h

theorem corridorDescent_of_forall_notMem [Fintype ι] [LinearOrder ι] {A : Set (ι → ℤ)}
    {x : ι → ℤ} (h : ∀ μ, x - Pi.single μ 1 ∉ A) : corridorDescent A x = x := by
  classical
  unfold corridorDescent
  dsimp only
  split
  · next h' =>
      obtain ⟨μ, hμ⟩ := h'
      exact absurd (Finset.mem_filter.1 hμ).2 (h μ)
  · rfl

/-- **The corridor parent** (Codex rs44 §6.2 with the canonical crossing of rs66 §3) on
`A = [a, b] ∖ ⋃ [lo i, hi i]`: off the lower corner of its product cell (`holeCellCorner`), the
axial step of `x` towards that corner (`axialStep`); at the corner, the first free negative step
(`corridorDescent`). Its tree: `corridorParent_spec`. -/
noncomputable def corridorParent [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ]
    (a b : ι → ℤ) (lo hi : κ → ι → ℤ) (x : ι → ℤ) : ι → ℤ :=
  if x = holeCellCorner lo hi a x then
    corridorDescent (Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) x
  else axialStep x (holeCellCorner lo hi a x)

theorem corridorParent_left [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] (a b : ι → ℤ)
    (lo hi : κ → ι → ℤ) : corridorParent a b lo hi a = a := by
  rw [corridorParent, ite_eq_left (holeCellCorner_left lo hi a).symm]
  refine corridorDescent_of_forall_notMem fun μ h ↦ ?_
  have h1 : a μ ≤ (a - Pi.single μ 1 : ι → ℤ) μ := h.1.1 μ
  simp only [Pi.sub_apply, Pi.single_eq_same] at h1
  omega

/-- **The corridor tree of a box with box holes** (Codex rs44 §6.2, with the canonical crossing
rule of Codex rs66 §3). Under the hypotheses of (6.1)
(`exists_walk_hasse_pi_int_length_le_of_holes`), let `A = P ∖ ⋃ H_i`, `d = |ι|`, `n = |κ|`. The
corridor parent (`corridorParent`, root `a`: `corridorParent_left`) is a unit step down: the
parent of `x ≠ a` in `A` lies in `A`, is adjacent to `x` and is `≤ x`. The root path of `x` (the
walk through the iterates of the parent) lies in `A`, is a path of length at most
`∑ ν, (x ν - a ν)` (`≤ d D`, `sum_toNat_sub_le_card_mul`) and has at most `(d + 1) (2 d n + 1)`
straight pieces (runs of equal steps). With the rank `∑ ν, (x ν - a ν)`
(`sum_toNat_sub_add_one_of_adj_of_le`) the parent is forest data for
`LatticeGauge.integral_eq_integral_treeGauge`.

Proof (rs66 §3): off the lower corner of its cell the parent is the axial step towards it
(`axialStep_spec`), which stays in the cell; at a corner `y ≠ a` the first free negative step
`y - e_μ` exists (`exists_sub_single_mem_Icc_sdiff_iUnion_Icc`), and since `y_μ` is a cut it
lowers `∑ ν, holeCell x ν ≤ 2 d n` by one: a root path visits at most `2 d n + 1` cells, with at
most `d` straight pieces in each and one crossing step to the next. -/
theorem corridorParent_spec [Fintype ι] [LinearOrder ι] [Nontrivial ι] {κ : Type*}
    [Fintype κ] {a b : ι → ℤ} {lo hi : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y) :
    (∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i), x ≠ a →
        corridorParent a b lo hi x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) ∧
          (hasse (ι → ℤ)).Adj x (corridorParent a b lo hi x) ∧ corridorParent a b lo hi x ≤ x) ∧
      ∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i),
        ∃ p : (hasse (ι → ℤ)).Walk x a, p.IsPath ∧ p.length ≤ ∑ ν, (x ν - a ν).toNat ∧
          (∀ j, p.getVert j = (corridorParent a b lo hi)^[j] x) ∧
          (∀ w ∈ p.support, w ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            (Fintype.card ι + 1) * (2 * Fintype.card ι * Fintype.card κ + 1) := by
  set A := Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) with hA
  set parent := corridorParent a b lo hi with hparent
  by_cases hab : ¬a ≤ b
  · exact ⟨fun x hx ↦ absurd (hx.1.1.trans hx.1.2) hab,
      fun x hx ↦ absurd (hx.1.1.trans hx.1.2) hab⟩
  rw [not_not] at hab
  have haA : a ∈ A := left_mem_Icc_sdiff_iUnion_Icc hab hne hP
  obtain ⟨d, hd⟩ : ∃ d, d = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card κ := ⟨_, rfl⟩
  rw [← hd, ← hn]
  set c := holeCell lo hi
  set Y := holeCellCorner lo hi a with hYdef
  have hYc : ∀ x y, c x = c y → Y x = Y y := fun x y h ↦ holeCellCorner_eq_of_holeCell_eq a h
  have hYA : ∀ x ∈ A, Y x ∈ A ∧ c (Y x) = c x ∧ Y x ≤ x := fun x hx ↦
    ⟨⟨⟨le_holeCellCorner lo hi a x, (holeCellCorner_le hx.1.1).trans hx.1.2⟩, fun hU ↦ hx.2 (by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hU
      exact Set.mem_iUnion.2 ⟨i, (mem_Icc_iff_of_holeCell_eq
        (holeCell_holeCellCorner hx.1.1) i).1 hi⟩)⟩,
      holeCell_holeCellCorner hx.1.1, holeCellCorner_le hx.1.1⟩
  have hpar : ∀ x, parent x = if x = Y x then corridorDescent A x else axialStep x (Y x) :=
    fun _ ↦ rfl
  -- a crossing from a corner lowers the sum of the cell indices by one
  have hcross : ∀ x μ, a μ < x μ → Y x = x →
      ∑ ν, c (x - Pi.single μ 1) ν + 1 = ∑ ν, c x ν := by
    intro x μ hμ hxY
    have hYμ : Y x μ = x μ := congrFun hxY μ
    have hcut : x μ ∈ holeCuts lo hi μ := by
      have h := holeCellCorner_mem_holeCuts (lo := lo) (hi := hi) (a := a) (x := x) (ν := μ)
        (by change a μ < Y x μ; rw [hYμ]; exact hμ)
      change Y x μ ∈ _ at h
      rwa [hYμ] at h
    have hν : ∀ ν, ν ≠ μ → c (x - Pi.single μ 1) ν = c x ν := fun ν hν ↦ by
      change ((holeCuts lo hi ν).filter (· ≤ (x - Pi.single μ 1 : ι → ℤ) ν)).card =
        ((holeCuts lo hi ν).filter (· ≤ x ν)).card
      simp [hν]
    have hμc : c (x - Pi.single μ 1) μ + 1 = c x μ := by
      change ((holeCuts lo hi μ).filter (· ≤ (x - Pi.single μ 1 : ι → ℤ) μ)).card + 1 =
        ((holeCuts lo hi μ).filter (· ≤ x μ)).card
      have h1 : (x - Pi.single μ 1 : ι → ℤ) μ = x μ - 1 := by simp
      have h2 : (holeCuts lo hi μ).filter (· ≤ x μ) =
          insert (x μ) ((holeCuts lo hi μ).filter (· ≤ x μ - 1)) := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro ⟨ht, htx⟩
          rcases eq_or_lt_of_le htx with h | h
          · exact Or.inl h
          · exact Or.inr ⟨ht, by omega⟩
        · rintro (rfl | ⟨ht, htx⟩)
          · exact ⟨hcut, le_rfl⟩
          · exact ⟨ht, by omega⟩
      rw [h1, h2, Finset.card_insert_of_notMem fun h ↦ by
        have := (Finset.mem_filter.1 h).2; omega]
    have h3 : ∑ ν ∈ Finset.univ.erase μ, c (x - Pi.single μ 1) ν =
        ∑ ν ∈ Finset.univ.erase μ, c x ν :=
      Finset.sum_congr rfl fun ν hν' ↦ hν ν (Finset.ne_of_mem_erase hν')
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ),
      ← Finset.add_sum_erase _ (fun ν ↦ c x ν) (Finset.mem_univ μ), h3]
    omega
  have hpa : parent a = a := corridorParent_left a b lo hi
  obtain ⟨rank, hrank⟩ : ∃ rank : (ι → ℤ) → ℕ, ∀ x, rank x = ∑ ν, (x ν - a ν).toNat :=
    ⟨_, fun _ ↦ rfl⟩
  have hφ : ∀ x y : ι → ℤ, (Finset.univ.filter fun μ ↦ x μ ≠ y μ).card ≤ d := fun x y ↦
    hd ▸ (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  -- one step of the tree
  have hstep : ∀ x ∈ A, x ≠ a → parent x ∈ A ∧ (hasse (ι → ℤ)).Adj x (parent x) ∧
      parent x ≤ x ∧
      ((x = Y x ∧ ∑ ν, c (parent x) ν + 1 = ∑ ν, c x ν) ∨
        (x ≠ Y x ∧ c (parent x) = c x ∧ Y (parent x) = Y x ∧
          ((Finset.univ.filter fun μ ↦ parent x μ ≠ Y x μ).card + 1 =
              (Finset.univ.filter fun μ ↦ x μ ≠ Y x μ).card ∨
            parent x ≠ Y x ∧ parent (parent x) - parent x = parent x - x ∧
              (Finset.univ.filter fun μ ↦ parent x μ ≠ Y x μ).card =
                (Finset.univ.filter fun μ ↦ x μ ≠ Y x μ).card))) := by
    intro x hx hxa
    obtain ⟨-, hcY', hYle⟩ := hYA x hx
    by_cases hxY : x = Y x
    · obtain ⟨μ₀, -, hμ₀⟩ := exists_sub_single_mem_Icc_sdiff_iUnion_Icc hne hP hsep hx hxa
      obtain ⟨σ, hzA, -, hdesc⟩ := corridorDescent_eq hμ₀
      have hμ : a σ < x σ := by
        have h1 : a σ ≤ (x - Pi.single σ 1 : ι → ℤ) σ := hzA.1.1 σ
        simp only [Pi.sub_apply, Pi.single_eq_same] at h1
        omega
      have hpx : parent x = x - Pi.single σ 1 := by rw [hpar, ite_eq_left hxY, hdesc]
      have hle : x - Pi.single σ 1 ≤ x := fun ρ ↦ by
        by_cases h : ρ = σ
        · subst h; simp
        · simp [h]
      rw [hpx]
      exact ⟨hzA, (hasse_pi_int_adj _ _).2 ⟨σ, Or.inr (sub_add_cancel _ _)⟩, hle,
        Or.inl ⟨hxY, hcross x σ hμ hxY.symm⟩⟩
    · have hpx : parent x = axialStep x (Y x) := by rw [hpar, ite_eq_right hxY]
      obtain ⟨hadj, huIcc, -, halt⟩ := axialStep_spec hxY
      have hcp : c (axialStep x (Y x)) = c x := holeCell_eq_of_mem_uIcc hcY'.symm huIcc
      have hYp : Y (axialStep x (Y x)) = Y x := hYc _ _ hcp
      have hIcc : ∀ μ, axialStep x (Y x) μ ∈ Set.Icc (Y x μ) (x μ) := fun μ ↦
        Set.uIcc_of_ge (hYle μ) ▸ huIcc μ
      have hpA : axialStep x (Y x) ∈ A := by
        refine ⟨⟨fun μ ↦ (le_holeCellCorner lo hi a x μ).trans (hIcc μ).1,
          fun μ ↦ (hIcc μ).2.trans (hx.1.2 μ)⟩, fun hU ↦ hx.2 ?_⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hU
        exact Set.mem_iUnion.2 ⟨i, (mem_Icc_iff_of_holeCell_eq hcp i).1 hi⟩
      rw [hpx]
      refine ⟨hpA, hadj, fun μ ↦ (hIcc μ).2, Or.inr ⟨hxY, hcp, hYp, ?_⟩⟩
      rcases halt with h | ⟨hne', h2, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨hne', ?_, h3⟩
        rw [hpar (axialStep x (Y x)), hYp, ite_eq_right hne', h2]
  have hYa : Y a = a := holeCellCorner_left lo hi a
  -- the root paths: the potential is the number of coordinates off the target plus `d + 1` per
  -- cell index
  have hpath := exists_isPath_getVert_eq_iterate (G := hasse (ι → ℤ)) haA hpa (rank := rank)
    (g := fun x ↦ (Finset.univ.filter fun μ ↦ x μ ≠ Y x μ).card + (d + 1) * ∑ ν, c x ν)
    fun x hx hxa ↦ by
      obtain ⟨hpA, hadj, hle, hcase⟩ := hstep x hx hxa
      have hlt : rank (parent x) < rank x := by
        rw [hrank, hrank, ← sum_toNat_sub_add_one_of_adj_of_le hadj hle hpA.1.1]
        exact Nat.lt_succ_self _
      refine ⟨hpA, hadj, hlt, ?_⟩
      rcases hcase with ⟨hxY, hS⟩ | ⟨hxY, hcp, hYp, halt⟩
      · have h0 : (Finset.univ.filter fun μ ↦ x μ ≠ Y x μ).card = 0 :=
          Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun μ _ h ↦ h (congrFun hxY μ))
        have h2 := hφ (parent x) (Y (parent x))
        have h3 : (d + 1) * (∑ ν, c (parent x) ν + 1) = (d + 1) * ∑ ν, c x ν := by rw [hS]
        rw [mul_add, mul_one] at h3
        left
        omega
      · rw [hYp, hcp]
        rcases halt with h | ⟨hne', h2, h3⟩
        · left
          omega
        · exact Or.inr ⟨fun h ↦ hne' (by rw [← hYp, h, hYa]), h2, by omega⟩
  refine ⟨fun x hx hxa ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hstep x hx hxa
    exact ⟨h1, h2, h3⟩
  · obtain ⟨p, hp, hpl, hpv, hps, hpp⟩ := hpath x hx
    refine ⟨p, hp, hpl.trans_eq (hrank x), hpv, hps, ?_⟩
    have hS : ∑ ν, c x ν ≤ d * (2 * n) := by
      refine (Finset.sum_le_card_nsmul _ _ (2 * n) fun ν _ ↦ ?_).trans_eq (by simp [hd])
      exact (holeCell_le lo hi x ν).trans_eq (by rw [hn])
    have h1 := Nat.mul_le_mul_left (d + 1) hS
    have h2 := hφ x (Y x)
    have e1 : (d + 1) * (2 * d * n + 1) = (d + 1) * (d * (2 * n)) + (d + 1) := by ring
    omega

/-- The corridor tree of `corridorParent_spec` as forest data, for any finite set of coordinates
(with the order `Fintype.equivFin`). -/
theorem exists_corridorTree_hasse_pi_int [Fintype ι] [Nontrivial ι] {κ : Type*}
    [Fintype κ] {a b : ι → ℤ} {lo hi : κ → ι → ℤ}
    (hne : ∀ i, lo i ≤ hi i) (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y) :
    ∃ parent : (ι → ℤ) → ι → ℤ, parent a = a ∧
      (∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i), x ≠ a →
        parent x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) ∧
          (hasse (ι → ℤ)).Adj x (parent x) ∧ parent x ≤ x) ∧
      ∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i),
        ∃ p : (hasse (ι → ℤ)).Walk x a, p.IsPath ∧ p.length ≤ ∑ ν, (x ν - a ν).toNat ∧
          (∀ j, p.getVert j = parent^[j] x) ∧
          (∀ w ∈ p.support, w ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            (Fintype.card ι + 1) * (2 * Fintype.card ι * Fintype.card κ + 1) :=
  letI : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  ⟨corridorParent a b lo hi, corridorParent_left a b lo hi, corridorParent_spec hne hP hsep⟩

/-- **rs44 (6.2)** (Codex rs44 §6.2): the corridor tree of `exists_corridorTree_hasse_pi_int` has
root paths of length at most `(2 d + 1) Q D` with at most `(2 d + 1) Q` straight pieces,
`Q = (2 n + 1) ^ d` (from `d D` and `(d + 1) (2 d n + 1)`, by Bernoulli's inequality). -/
theorem exists_corridorTree_hasse_pi_int_le_two_mul_add_one [Fintype ι] [Nontrivial ι]
    {κ : Type*} [Fintype κ] {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D)
    {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y) :
    ∃ (parent : (ι → ℤ) → ι → ℤ) (rank : (ι → ℤ) → ℕ), parent a = a ∧
      (∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i), x ≠ a →
        parent x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) ∧
          (hasse (ι → ℤ)).Adj x (parent x) ∧ rank (parent x) < rank x) ∧
      ∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i),
        ∃ p : (hasse (ι → ℤ)).Walk x a, p.IsPath ∧ (∀ j, p.getVert j = parent^[j] x) ∧
          (∀ w ∈ p.support, w ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) ∧
          p.length ≤ (2 * Fintype.card ι + 1) * (2 * Fintype.card κ + 1) ^ Fintype.card ι * D ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            (2 * Fintype.card ι + 1) * (2 * Fintype.card κ + 1) ^ Fintype.card ι := by
  obtain ⟨parent, hpa, htree, hx⟩ := exists_corridorTree_hasse_pi_int hne hP hsep
  refine ⟨parent, fun x ↦ ∑ ν, (x ν - a ν).toNat, hpa, fun x hxA hxa ↦ ?_, fun x hxA ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := htree x hxA hxa
    have := sum_toNat_sub_add_one_of_adj_of_le h2 h3 h1.1.1
    exact ⟨h1, h2, by dsimp only; omega⟩
  obtain ⟨p, hp, hpl, hpv, hps, hpp⟩ := hx x hxA
  have hQ : 2 * Fintype.card ι * Fintype.card κ + 1 ≤
      (2 * Fintype.card κ + 1) ^ Fintype.card ι := by
    have h := one_add_le_pow_of_two_add_nonneg (a := 2 * Fintype.card κ) (by positivity)
      (Fintype.card ι)
    calc 2 * Fintype.card ι * Fintype.card κ + 1
          = 1 + Fintype.card ι * (2 * Fintype.card κ) := by ring
      _ ≤ (1 + 2 * Fintype.card κ) ^ Fintype.card ι := by simpa only [Nat.cast_id] using h
      _ = _ := by ring
  have hQ1 : 0 < (2 * Fintype.card κ + 1) ^ Fintype.card ι := by positivity
  refine ⟨p, hp, hpv, hps, ?_, hpp.trans ?_⟩
  · have h1 : Fintype.card ι * D ≤ (2 * Fintype.card ι + 1) * D :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * Fintype.card ι + 1) * D ≤
        (2 * Fintype.card ι + 1) * (2 * Fintype.card κ + 1) ^ Fintype.card ι * D := by
      rw [mul_right_comm]; exact Nat.le_mul_of_pos_right _ hQ1
    exact (hpl.trans (sum_toNat_sub_le_card_mul hD hxA.1)).trans (h1.trans h2)
  · calc (Fintype.card ι + 1) * (2 * Fintype.card ι * Fintype.card κ + 1)
        ≤ (2 * Fintype.card ι + 1) * (2 * Fintype.card ι * Fintype.card κ + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ hQ

end Corridor

end SimpleGraph
