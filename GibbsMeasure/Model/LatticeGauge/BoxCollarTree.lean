/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BoxTreeGauge

/-!
# The frame tree of a box and its boundary collar

Research note RS11 `solution.md` Definition 3.1 (`BoxLiftAndCollar`, clause 5: a spanning tree of
the box containing a spanning tree of the fixed collar), for the full integer box
`a ≤ x ≤ b` of `ℤ^ι` with the fixed collar its boundary `∂Q` (`boxBoundary`: some coordinate at
an end of its side), rooted at the corner `a`.

**Parent trees** (`IsParentTree`, `parentWord`). A parent map `π` with a step `s x` from `π x` to
`x` and a rank `ρ` dropping by one along `π` and vanishing only at the root defines the words
`parentWord (ρ x) x` (the word of `π x`, then the step to `x`). They form a frame tree of the box
(`isBoxTree_parentWord`: every prefix of a word is the word of an ancestor), compatible with every
set `F` of the box closed under `π` (`isFixedCompatible_parentWord`).

**The boundary tree** (`boxParent`, `boxRank`). The rank is the `ℓ¹` distance `∑ (x_ν - a_ν)` to
the corner; the parent lowers by one the least coordinate above its lower end that is not at its
upper end, or else the least coordinate above its lower end. On the boundary this keeps a
coordinate at an end when there are at least two directions (`boxParent_mem_boxBoundary`), so the
words of the collar stay in the collar (`isFixedCompatible_boxWord`) and the tree has depth
`∑ (b_ν - a_ν)` (`isBoxTree_boxWord`). With RS11 Lemma 3.3 (`exists_fixedExterior_frame`) this
gives the relative gauge of the box fixed on its boundary (`exists_fixedExterior_frame_boxWord`).
With one direction the collar `{a, b}` is disconnected and no such tree exists.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [LinearOrder ι]

/-! ### Parent trees -/

section ParentTree

variable (π : (ι → ℤ) → ι → ℤ) (s : (ι → ℤ) → ι × Bool)

/-- **The word of a parent tree**: `n` steps back along the parents from `x`, read forwards. -/
def parentWord : ℕ → (ι → ℤ) → List (ι × Bool)
  | 0, _ => []
  | n + 1, x => parentWord n (π x) ++ [s x]

omit [LinearOrder ι] in
@[simp]
theorem length_parentWord (n : ℕ) (x : ι → ℤ) : (parentWord π s n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [parentWord, ih]

/-- **A parent tree of the box** `a ≤ x ≤ b` rooted at `r` with rank `ρ`: the parent of a site of
positive rank is in the box, of rank one less, and the step `s x` leads from it to `x`; the root
is the only site of rank `0`. -/
structure IsParentTree (a b r : ι → ℤ) (ρ : (ι → ℤ) → ℕ) : Prop where
  root : ∀ x ∈ integerBox a b, ρ x = 0 → x = r
  parent_mem : ∀ x ∈ integerBox a b, ρ x ≠ 0 → π x ∈ integerBox a b
  rank_parent : ∀ x ∈ integerBox a b, ρ x ≠ 0 → ρ (π x) + 1 = ρ x
  step : ∀ x ∈ integerBox a b, ρ x ≠ 0 → stepTarget (Pi.single · 1) (π x) (s x) = x

variable {π s} {a b r : ι → ℤ} {ρ : (ι → ℤ) → ℕ}

/-- The ancestors of a site of the box are in the box, with the rank dropping by one per step. -/
theorem IsParentTree.iterate (hT : IsParentTree π s a b r ρ) {x : ι → ℤ}
    (hx : x ∈ integerBox a b) {j : ℕ} (hj : j ≤ ρ x) :
    π^[j] x ∈ integerBox a b ∧ ρ (π^[j] x) + j = ρ x := by
  induction j with
  | zero => exact ⟨hx, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hne : ρ (π^[j] x) ≠ 0 := by omega
    rw [Function.iterate_succ_apply']
    exact ⟨hT.parent_mem _ h1 hne, by have := hT.rank_parent _ h1 hne; omega⟩

/-- **The prefixes of a word are the words of the ancestors.** -/
theorem IsParentTree.take_parentWord (hT : IsParentTree π s a b r ρ) {x : ι → ℤ}
    (hx : x ∈ integerBox a b) {k : ℕ} (hk : k ≤ ρ x) :
    (parentWord π s (ρ x) x).take k = parentWord π s k (π^[ρ x - k] x) := by
  suffices key : ∀ n, ∀ x ∈ integerBox a b, ρ x = n → ∀ k ≤ n,
      (parentWord π s n x).take k = parentWord π s k (π^[n - k] x) from key _ x hx rfl k hk
  intro n
  induction n with
  | zero => intro x _ _ k hk; simp [Nat.le_zero.1 hk, parentWord]
  | succ n ih =>
    intro x hx hρ k hk
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · have hne : ρ x ≠ 0 := by omega
      have hπ := ih (π x) (hT.parent_mem x hx hne) (by have := hT.rank_parent x hx hne; omega) k
        (by omega)
      rw [parentWord, List.take_append_of_le_length (by simp; omega), hπ,
        show n + 1 - k = (n - k) + 1 by omega, Function.iterate_succ_apply]
    · rw [show k = n + 1 by omega, Nat.sub_self, Function.iterate_zero_apply,
        List.take_of_length_le (by simp)]

/-- **A word ends at its site.** -/
theorem IsParentTree.pathEnd_parentWord (hT : IsParentTree π s a b r ρ) {x : ι → ℤ}
    (hx : x ∈ integerBox a b) : pathEnd (Pi.single · 1) r (parentWord π s (ρ x) x) = x := by
  suffices key : ∀ n, ∀ x ∈ integerBox a b, ρ x = n →
      pathEnd (Pi.single · 1) r (parentWord π s n x) = x from key _ x hx rfl
  intro n
  induction n with
  | zero => intro x hx hρ; exact (hT.root x hx hρ).symm
  | succ n ih =>
    intro x hx hρ
    have hne : ρ x ≠ 0 := by omega
    rw [parentWord, pathEnd_append, ih (π x) (hT.parent_mem x hx hne)
      (by have := hT.rank_parent x hx hne; omega)]
    exact hT.step x hx hne

/-- **A parent tree is a frame tree of the box** (`IsBoxTree`), of depth at most `R` if the rank
is at most `R` on the box. -/
theorem isBoxTree_parentWord (hT : IsParentTree π s a b r ρ) {R : ℕ}
    (hR : ∀ x ∈ integerBox a b, ρ x ≤ R) :
    IsBoxTree a b r (fun x ↦ parentWord π s (ρ x) x) R where
  end_eq x hx := hT.pathEnd_parentWord hx
  mem x hx k hk := by
    simp only [length_parentWord] at hk
    rw [hT.take_parentWord hx hk]
    obtain ⟨h1, h2⟩ := hT.iterate hx (j := ρ x - k) (by omega)
    have := hT.pathEnd_parentWord h1
    rw [show ρ (π^[ρ x - k] x) = k by omega] at this
    rw [this]
    exact h1
  length_le x hx := by simpa using hR x hx
  prefix_closed x hx k hk := by
    simp only [length_parentWord] at hk
    rw [hT.take_parentWord hx hk]
    obtain ⟨h1, h2⟩ := hT.iterate hx (j := ρ x - k) (by omega)
    have hρ : ρ (π^[ρ x - k] x) = k := by omega
    have := hT.pathEnd_parentWord h1
    rw [hρ] at this
    rw [this, hρ]

/-- **A set of the box closed under the parents is compatible with the tree**: the words of its
sites stay in it. -/
theorem isFixedCompatible_parentWord (hT : IsParentTree π s a b r ρ) {F : Set (ι → ℤ)}
    (hFQ : F ⊆ integerBox a b) (hF : ∀ x ∈ F, ρ x ≠ 0 → π x ∈ F) :
    IsFixedCompatible F r (fun x ↦ parentWord π s (ρ x) x) := by
  intro x hx k hk
  simp only [length_parentWord] at hk
  have hxQ := hFQ hx
  rw [hT.take_parentWord hxQ hk]
  have hiter : ∀ j ≤ ρ x, π^[j] x ∈ F := by
    intro j hj
    induction j with
    | zero => exact hx
    | succ j ih =>
      obtain ⟨h1, h2⟩ := hT.iterate hxQ (j := j) (by omega)
      rw [Function.iterate_succ_apply']
      exact hF _ (ih (by omega)) (by omega)
  obtain ⟨h1, h2⟩ := hT.iterate hxQ (j := ρ x - k) (by omega)
  have := hT.pathEnd_parentWord h1
  rw [show ρ (π^[ρ x - k] x) = k by omega] at this
  rw [this]
  exact hiter _ (by omega)

end ParentTree

/-! ### The boundary tree of a box -/

section Boundary

variable [Fintype ι]

/-- **The boundary collar of a box**: the sites of the box with some coordinate at an end of its
side. -/
def boxBoundary (a b : ι → ℤ) : Set (ι → ℤ) :=
  {x | x ∈ integerBox a b ∧ ∃ ν, x ν = a ν ∨ x ν = b ν}

/-- **The rank of the boundary tree**: the `ℓ¹` distance `∑ (x_ν - a_ν)` to the corner `a`. -/
def boxRank (a : ι → ℤ) (x : ι → ℤ) : ℕ :=
  ∑ ν, (x ν - a ν).toNat

open Classical in
/-- **The direction lowered by the parent**: the least direction above its lower end and not at
its upper end, or else the least direction above its lower end. -/
noncomputable def boxParentDir [Nonempty ι] (a b : ι → ℤ) (x : ι → ℤ) : ι :=
  if h : (univ.filter fun ν ↦ a ν < x ν ∧ x ν ≠ b ν).Nonempty then
    (univ.filter fun ν ↦ a ν < x ν ∧ x ν ≠ b ν).min' h
  else if h' : (univ.filter fun ν ↦ a ν < x ν).Nonempty then
    (univ.filter fun ν ↦ a ν < x ν).min' h'
  else Classical.arbitrary ι

/-- **The parent in the boundary tree**: one step down in `boxParentDir`. -/
noncomputable def boxParent [Nonempty ι] (a b : ι → ℤ) (x : ι → ℤ) : ι → ℤ :=
  x - Pi.single (boxParentDir a b x) 1

/-- **The words of the boundary tree.** -/
noncomputable def boxWord [Nonempty ι] (a b : ι → ℤ) (x : ι → ℤ) : List (ι × Bool) :=
  parentWord (boxParent a b) (fun x ↦ (boxParentDir a b x, true)) (boxRank a x) x

variable {a b : ι → ℤ}

omit [LinearOrder ι] in
theorem exists_lt_of_boxRank_ne_zero {x : ι → ℤ} (hx : boxRank a x ≠ 0) : ∃ ν, a ν < x ν := by
  by_contra h
  push Not at h
  exact hx (sum_eq_zero fun ν _ ↦ Int.toNat_eq_zero.2 (by linarith [h ν]))

/-- **The parent direction lowers a coordinate above its lower end**, one not at its upper end
when there is one. -/
theorem boxParentDir_spec [Nonempty ι] {x : ι → ℤ} (hx : boxRank a x ≠ 0) :
    a (boxParentDir a b x) < x (boxParentDir a b x) ∧
      ((∃ ν, a ν < x ν ∧ x ν ≠ b ν) → x (boxParentDir a b x) ≠ b (boxParentDir a b x)) := by
  classical
  unfold boxParentDir
  split_ifs with h h'
  · have := mem_filter.1 (min'_mem _ h)
    exact ⟨this.2.1, fun _ ↦ this.2.2⟩
  · have := mem_filter.1 (min'_mem _ h')
    refine ⟨this.2, fun ⟨ν, hν⟩ ↦ absurd ⟨ν, mem_filter.2 ⟨mem_univ _, hν⟩⟩ h⟩
  · obtain ⟨ν, hν⟩ := exists_lt_of_boxRank_ne_zero hx
    exact absurd ⟨ν, mem_filter.2 ⟨mem_univ _, hν⟩⟩ h'

theorem boxParent_apply [Nonempty ι] (x : ι → ℤ) (ν : ι) :
    boxParent a b x ν = if ν = boxParentDir a b x then x ν - 1 else x ν := by
  simp only [boxParent, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

theorem boxRank_boxParent [Nonempty ι] {x : ι → ℤ} (hx : boxRank a x ≠ 0) :
    boxRank a (boxParent a b x) + 1 = boxRank a x := by
  obtain ⟨hlt, -⟩ := boxParentDir_spec (b := b) hx
  set μ := boxParentDir a b x
  unfold boxRank
  rw [← add_sum_erase _ _ (mem_univ μ), ← add_sum_erase _ _ (mem_univ μ)]
  have hrest : ∑ ν ∈ univ.erase μ, (boxParent a b x ν - a ν).toNat =
      ∑ ν ∈ univ.erase μ, (x ν - a ν).toNat :=
    sum_congr rfl fun ν hν ↦ by rw [boxParent_apply, ite_eq_right (ne_of_mem_erase hν)]
  rw [hrest, boxParent_apply, ite_eq_left rfl]
  omega

/-- **The boundary tree is a parent tree of the box** rooted at the corner `a`. -/
theorem isParentTree_boxParent [Nonempty ι] :
    IsParentTree (boxParent a b) (fun x ↦ (boxParentDir a b x, true)) a b a (boxRank a) where
  root x hx h0 := by
    funext ν
    have := (sum_eq_zero_iff.1 h0) ν (mem_univ ν)
    have h1 := (hx ν).1
    omega
  parent_mem x hx hne ν := by
    obtain ⟨hlt, -⟩ := boxParentDir_spec (b := b) hne
    have h1 := hx ν
    rw [boxParent_apply]
    split_ifs with h
    · subst h
      constructor <;> omega
    · exact h1
  rank_parent x _ hne := boxRank_boxParent hne
  step x _ _ := by
    simp [stepTarget, boxParent]

omit [LinearOrder ι] in
/-- **The boundary tree has depth at most `∑ (b_ν - a_ν)`.** -/
theorem boxRank_le {x : ι → ℤ} (hx : x ∈ integerBox a b) :
    boxRank a x ≤ ∑ ν, (b ν - a ν).toNat :=
  sum_le_sum fun ν _ ↦ by have := hx ν; omega

/-- **The boundary tree is a frame tree of the box** of depth `∑ (b_ν - a_ν)`. -/
theorem isBoxTree_boxWord [Nonempty ι] :
    IsBoxTree a b a (boxWord a b) (∑ ν, (b ν - a ν).toNat) :=
  isBoxTree_parentWord isParentTree_boxParent fun _ hx ↦ boxRank_le hx

/-- **The parent of a boundary site is a boundary site** when there are at least two
directions. -/
theorem boxParent_mem_boxBoundary [Nonempty ι] (hι : Nontrivial ι) {x : ι → ℤ}
    (hx : x ∈ boxBoundary a b) (hne : boxRank a x ≠ 0) :
    boxParent a b x ∈ boxBoundary a b := by
  obtain ⟨hlt, hnb⟩ := boxParentDir_spec (b := b) hne
  set μ := boxParentDir a b x
  refine ⟨isParentTree_boxParent.parent_mem x hx.1 hne, ?_⟩
  by_cases hA : ∃ ν, x ν = a ν
  · obtain ⟨ν, hν⟩ := hA
    have : ν ≠ μ := fun h ↦ by subst h; omega
    exact ⟨ν, Or.inl (by rw [boxParent_apply, ite_eq_right this, hν])⟩
  push Not at hA
  obtain ⟨ν₀, hν₀⟩ := hx.2
  have hν₀b : x ν₀ = b ν₀ := hν₀.resolve_left (hA ν₀)
  by_cases hB : ∃ ν, a ν < x ν ∧ x ν ≠ b ν
  · have : ν₀ ≠ μ := fun h ↦ by subst h; exact hnb hB hν₀b
    exact ⟨ν₀, Or.inr (by rw [boxParent_apply, ite_eq_right this, hν₀b])⟩
  push Not at hB
  obtain ⟨ν, hν⟩ := exists_ne μ
  have hxν : x ν = b ν := hB ν (lt_of_le_of_ne (hx.1 ν).1 (hA ν).symm)
  exact ⟨ν, Or.inr (by rw [boxParent_apply, ite_eq_right hν, hxν])⟩

/-- **The words of the boundary collar stay in the collar** (RS11 Definition 3.1, clause 5: the
tree of the box contains a spanning tree of its boundary), when there are at least two
directions. -/
theorem isFixedCompatible_boxWord [Nonempty ι] (hι : Nontrivial ι) :
    IsFixedCompatible (boxBoundary a b) a (boxWord a b) :=
  isFixedCompatible_parentWord isParentTree_boxParent (fun _ hx ↦ hx.1)
    fun _ hx hne ↦ boxParent_mem_boxBoundary hι hx hne

omit [LinearOrder ι] [Fintype ι] in
/-- **The box lifts injectively to the torus** (RS11 Definition 3.1, clause 1, the non-wrapping
lift): a box with every side shorter than the torus maps injectively to `(ℤ/n)^ι`. -/
theorem injOn_intCast_integerBox {n : ℕ} (hn : ∀ ν, b ν - a ν < n) :
    Set.InjOn (fun x : ι → ℤ ↦ fun ν ↦ (x ν : ZMod n)) (integerBox a b) := by
  intro x hx y hy hxy
  funext ν
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hxy ν)
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by
    have := hx ν
    have := hy ν
    have := hn ν
    omega)
  omega

omit [LinearOrder ι] [Fintype ι] in
/-- **The corner is on the collar.** -/
theorem mem_boxBoundary_self [Nonempty ι] (hab : a ≤ b) : a ∈ boxBoundary a b :=
  ⟨fun ν ↦ ⟨le_rfl, hab ν⟩, Classical.arbitrary ι, Or.inl rfl⟩

variable [CStarAlgebra A]

/-- **The relative gauge of a box fixed on its boundary** (RS11 Lemma 3.3 for the boundary tree):
fields `V`, `V⁰` equal on the links of the boundary collar with plaquettes in the box within
`δ`, `δ₀` of `1` are related by a gauge `h = 1` on the collar after which, in the frames of the
boundary tree, `‖(g_V V)(e) ((g_{V⁰} V⁰)(e))⁻¹ - 1‖ ≤ (2 R + 1)² (δ + δ₀)`,
`R = ∑ (b_ν - a_ν)`, on every link of the box. -/
theorem exists_fixedExterior_frame_boxWord [Nonempty ι] (hι : Nontrivial ι) (hab : a ≤ b)
    {V V₀ : LatticeLink (ι → ℤ) ι → unitary A}
    (hVV : ∀ l : LatticeLink (ι → ℤ) ι, l.site ∈ boxBoundary a b →
      l.site + Pi.single l.dir 1 ∈ boxBoundary a b → V l = V₀ l)
    {δ δ₀ : ℝ} (hδ : 0 ≤ δ) (hδ₀ : 0 ≤ δ₀)
    (hV : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (hV₀ : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ δ₀) :
    ∃ h : (ι → ℤ) → unitary A, (∀ x ∈ boxBoundary a b, h x = 1) ∧
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (pathFrame (Pi.single · 1) a (boxWord a b) V₀)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (pathFrame (Pi.single · 1) a (boxWord a b) V) V ∧
      ∀ l : LatticeLink (ι → ℤ) ι, l.site ∈ integerBox a b →
        l.site + Pi.single l.dir 1 ∈ integerBox a b →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (pathFrame (Pi.single · 1) a (boxWord a b) V) V l *
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (pathFrame (Pi.single · 1) a (boxWord a b) V₀) V₀ l)⁻¹ : unitary A) : A) - 1‖ ≤
          ((2 * (∑ ν, (b ν - a ν).toNat) + 1 : ℕ) : ℝ) ^ 2 * (δ + δ₀) :=
  exists_fixedExterior_frame hab isBoxTree_boxWord.toIsBoxPathFamily
    (isFixedCompatible_boxWord hι) hVV hδ hδ₀ hV hV₀

end Boundary

end LatticeGauge
