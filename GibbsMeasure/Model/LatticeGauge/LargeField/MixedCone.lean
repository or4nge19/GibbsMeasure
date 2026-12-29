/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.AxialGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparedDomains
public import GibbsMeasure.Model.LatticeGauge.BoxTreeGauge

/-!
# The read cone of a bond off the mixed data

The block average (0.4) on a coarse link `c` reads the fine field only inside the two blocks of
the end points of `c` (`torusBlockIndex_mem_of_mem_blockAverageReadLinks`): the straight transport
between the centres, and the loops made of an axial contour in the block of `c₋`, a straight
segment of `L` steps along `c` and an axial contour back in the block of `c₊`. The vertices of a
path whose prefixes end in a set `S` have their links' end points in `S`
(`site_mem_of_mem_pathLinks`), and the prefixes of an axial contour stay between its start and
its end in every coordinate (`exists_pathEnd_take_axialWord`).

**The read cone of a plaquette of `Λ_j`** (`isMixedCone_of_isMixedPlaquette`). On a domain
sequence with `Ω 0` the torus and separation `ϱ ≥ 2 d L`, a bond of a plaquette of `Λ_j` (level
`i = K - j`) off the data has both end points outside `Ω_j`; the block average on it reads the
blocks of its end points, whose sites of level `i + 1` lie outside `Ω_j` and, within
`2 d L^j` of the corner of the plaquette in `Ω_j` (`dist_towerCorner_le`), inside `Ω_{j-1}`: they
are sites of `Λ_{j-1}`, retained at level `i + 1`. Hence (7) for `mixedData Ω U` is the curvature
bound of the averages of `U` (`mixedCurvatureSmall_mixedData_iff_of_isDomainSequence`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι]

/-! ### Vertices of paths -/

section Vertices

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **The links of a path end in its vertices**: if every prefix of `w` from `x` ends in `S`, both
end points of every link traversed by the path lie in `S`. -/
theorem site_mem_of_mem_pathLinks {X : Type*} [AddCommGroup X] (e : ι → X) {S : Set X} :
    ∀ {x : X} {w : List (ι × Bool)}, (∀ k ≤ w.length, pathEnd e x (w.take k) ∈ S) →
      ∀ l ∈ pathLinks e x w, l.site ∈ S ∧ l.site + e l.dir ∈ S
  | x, [], _, l, hl => by simp at hl
  | x, s :: w, h, l, hl => by
    rw [pathLinks_cons, List.mem_cons] at hl
    have h0 : x ∈ S := by simpa using h 0 (Nat.zero_le _)
    have h1 : stepTarget e x s ∈ S := by simpa using h 1 (by simp)
    rcases hl with rfl | hl
    · obtain ⟨μ, _ | _⟩ := s
      · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [stepLink, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]
        exact ⟨h1, h0⟩
      · simp only [stepTarget, ↓reduceIte] at h1
        simp only [stepLink, ↓reduceIte]
        exact ⟨h0, h1⟩
    · refine site_mem_of_mem_pathLinks e (fun k hk ↦ ?_) l hl
      have := h (k + 1) (by simp; omega)
      simpa using this

omit [Fintype ι] [DecidableEq ι] in
/-- **Paths under an affine map**: the links of the path from `x₀ + f y` are the images under
`y ↦ x₀ + f y` of the links of the path from `y`, for an additive map `f` taking the unit steps
`e′` to `e` (e.g. a path on the torus lifted to `ℤ^ι`). -/
theorem pathLinks_add_map {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (e : ι → X)
    (e' : ι → Y) (f : Y →+ X) (hf : ∀ μ, f (e' μ) = e μ) (x₀ : X) :
    ∀ (y : Y) (w : List (ι × Bool)), pathLinks e (x₀ + f y) w =
      (pathLinks e' y w).map fun l ↦ ⟨x₀ + f l.site, l.dir⟩
  | y, [] => by simp
  | y, s :: w => by
    have ht : stepTarget e (x₀ + f y) s = x₀ + f (stepTarget e' y s) := by
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTarget, hf, add_sub_assoc, add_assoc]
    rw [pathLinks_cons, pathLinks_cons, List.map_cons, ht, pathLinks_add_map e e' f hf x₀ _ w]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;> simp [stepLink, hf, add_sub_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- **The prefixes of a concatenation**: if the prefixes of `a` from `x` and those of `b` from the
end of `a` end in `S`, so do those of `a ++ b`. -/
theorem pathEnd_take_append_mem {X : Type*} [AddGroup X] (e : ι → X) {S : Set X} {x : X}
    {a b : List (ι × Bool)} (ha : ∀ k ≤ a.length, pathEnd e x (a.take k) ∈ S)
    (hb : ∀ k ≤ b.length, pathEnd e (pathEnd e x a) (b.take k) ∈ S) :
    ∀ k ≤ (a ++ b).length, pathEnd e x ((a ++ b).take k) ∈ S := by
  intro k hk
  rw [List.take_append]
  rcases le_or_gt k a.length with h | h
  · rw [Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]
    exact ha k h
  · rw [List.take_of_length_le h.le, pathEnd_append]
    exact hb _ (by simp at hk; omega)

omit [Fintype ι] in
/-- The number of steps `(ν, b)` in an axial word: none against the sign of `n ν`, and `|n ν|`
along it when `ν` occurs once. -/
theorem count_axialWord_le {o : List ι} (ho : o.Nodup) (n : ι → ℤ) (ν : ι) (b : Bool) :
    (axialWord o n).count (ν, b) ≤ if b = decide (0 ≤ n ν) then (n ν).natAbs else 0 := by
  induction o with
  | nil => simp [axialWord]
  | cons μ o ih =>
    have hnd := List.nodup_cons.1 ho
    have hsplit : (axialWord (μ :: o) n).count (ν, b) =
        (List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ))).count (ν, b) +
          (axialWord o n).count (ν, b) := by
      rw [axialWord, List.flatMap_cons, List.count_append]
      rfl
    rw [hsplit]
    by_cases hνμ : ν = μ
    · subst hνμ
      have h0 : (axialWord o n).count (ν, b) = 0 := List.count_eq_zero.2 fun hmem ↦ by
        obtain ⟨κ, hκ, hmem'⟩ := List.mem_flatMap.1 hmem
        have := (List.eq_of_mem_replicate hmem').symm
        simp only [Prod.mk.injEq] at this
        exact hnd.1 (this.1 ▸ hκ)
      rw [h0, add_zero, List.count_replicate]
      by_cases hb : b = decide (0 ≤ n ν)
      · subst hb
        simp
      · have hne : ((ν, decide (0 ≤ n ν)) == (ν, b)) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, true_and]
          exact fun h ↦ hb h.symm
        simp [hne, hb]
    · have hzero : (List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ))).count (ν, b) = 0 :=
        List.count_eq_zero.2 fun hmem ↦ hνμ (by
          have := (List.eq_of_mem_replicate hmem).symm
          simp only [Prod.mk.injEq] at this
          exact this.1.symm)
      rw [hzero, zero_add]
      exact ih hnd.2

omit [Fintype ι] in
/-- **The prefixes of an axial contour stay between its start and its end**: every prefix of the
axial word with offset `n` ends at `x + d` with `d ν` between `0` and `n ν`. -/
theorem exists_pathEnd_take_axialWord {R : Type*} [AddCommGroupWithOne R] (x : ι → R)
    {o : List ι} (ho : o.Nodup) (n : ι → ℤ) (k : ℕ) :
    ∃ d : ι → ℤ, (∀ ν, min 0 (n ν) ≤ d ν ∧ d ν ≤ max 0 (n ν)) ∧
      pathEnd (Pi.single · 1) x ((axialWord o n).take k) = x + fun ν ↦ (d ν : R) := by
  refine ⟨fun ν ↦ (((axialWord o n).take k).count (ν, true) : ℤ) -
    (((axialWord o n).take k).count (ν, false) : ℤ), fun ν ↦ ?_, ?_⟩
  · have ht := ((List.take_sublist k (axialWord o n)).count_le (ν, true)).trans
      (count_axialWord_le ho n ν true)
    have hf := ((List.take_sublist k (axialWord o n)).count_le (ν, false)).trans
      (count_axialWord_le ho n ν false)
    by_cases h : 0 ≤ n ν
    · simp only [h, decide_true, ↓reduceIte, Bool.false_eq_true] at ht hf
      have hn : ((n ν).natAbs : ℤ) = n ν := Int.natAbs_of_nonneg h
      constructor <;> simp only [min_eq_left h, max_eq_right h] <;> omega
    · simp only [h, decide_false, Bool.true_eq_false, ↓reduceIte] at ht hf
      have hn : ((n ν).natAbs : ℤ) = -n ν := by omega
      push Not at h
      constructor <;> simp only [min_eq_right h.le, max_eq_left h.le] <;> omega
  · funext ν
    rw [pathEnd_single_apply_eq_count]
    simp only [Pi.add_apply, Int.cast_sub, Int.cast_natCast]
    abel

end Vertices

/-! ### The blocks read by the block average -/

section Blocks

variable [LinearOrder ι] {L M : ℕ} [NeZero L] [NeZero M]

omit [Fintype ι] in
/-- **The block of a site at a bounded offset from a block centre**: with the offsets other than
`μ` in the block range and the offset along `μ` in `[-⌊L/2⌋, 2L - ⌊L/2⌋)`, the site lies in the
block `z` if its offset along `μ` is below `L - ⌊L/2⌋`, and in the next block along `μ`
otherwise. -/
theorem torusBlockIndex_torusBlockCenter_add_eq_ite (z : ι → ZMod M) (μ : ι) {v : ι → ℤ}
    (hv : ∀ ν, ν ≠ μ → -((L / 2 : ℕ) : ℤ) ≤ v ν ∧ v ν < L - (L / 2 : ℕ))
    (hμ : -((L / 2 : ℕ) : ℤ) ≤ v μ ∧ v μ < 2 * L - (L / 2 : ℕ)) :
    torusBlockIndex L M (torusBlockCenter L M z + fun ν ↦ (v ν : ZMod (L * M))) =
      if v μ < L - (L / 2 : ℕ) then z else z + Pi.single μ 1 := by
  split_ifs with h
  · refine (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z fun ν ↦ ?_).1
    by_cases hν : ν = μ
    · subst hν
      exact ⟨hμ.1, h⟩
    · exact hv ν hν
  · have e : torusBlockCenter L M z + (fun ν ↦ (v ν : ZMod (L * M))) =
        torusBlockCenter L M (z + Pi.single μ 1) +
          fun ν ↦ ((v ν - (Pi.single μ (L : ℤ) : ι → ℤ) ν : ℤ) : ZMod (L * M)) := by
      rw [torusBlockCenter_add_single]
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_sub, Int.cast_natCast,
          nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, mul_one]
        ring
      · simp [Pi.single_apply, hν]
    rw [e]
    refine (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (z + Pi.single μ 1)
      fun ν ↦ ?_).1
    by_cases hν : ν = μ
    · subst hν
      simp only [Pi.single_eq_same]
      omega
    · simp only [Pi.single_eq_of_ne hν, sub_zero]
      exact hv ν hν

omit [Fintype ι] in
/-- **A site at a bounded offset from a block centre lies in that block or the next one along
`μ`**: the offsets other than `μ` in the block range, the offset along `μ` in
`[-⌊L/2⌋, 2L - ⌊L/2⌋)`. -/
theorem torusBlockIndex_torusBlockCenter_add_mem_pair (z : ι → ZMod M) (μ : ι) {v : ι → ℤ}
    (hv : ∀ ν, ν ≠ μ → -((L / 2 : ℕ) : ℤ) ≤ v ν ∧ v ν < L - (L / 2 : ℕ))
    (hμ : -((L / 2 : ℕ) : ℤ) ≤ v μ ∧ v μ < 2 * L - (L / 2 : ℕ)) :
    torusBlockIndex L M (torusBlockCenter L M z + fun ν ↦ (v ν : ZMod (L * M))) = z ∨
      torusBlockIndex L M (torusBlockCenter L M z + fun ν ↦ (v ν : ZMod (L * M))) =
        z + Pi.single μ 1 := by
  rw [torusBlockIndex_torusBlockCenter_add_eq_ite z μ hv hμ]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The block average reads only the two blocks of the link**: the end points of every link it
reads lie in the block of `c₋` or in the block of `c₊`. -/
theorem torusBlockIndex_mem_of_mem_blockAverageReadLinks {c : LatticeLink (ι → ZMod M) ι}
    {l : LatticeLink (ι → ZMod (L * M)) ι} (hl : l ∈ blockAverageReadLinks L M c) :
    (torusBlockIndex L M l.site = c.site ∨
      torusBlockIndex L M l.site = c.site + Pi.single c.dir 1) ∧
    (torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site ∨
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) := by
  set S : Set (ι → ZMod (L * M)) := {y | torusBlockIndex L M y = c.site ∨
    torusBlockIndex L M y = c.site + Pi.single c.dir 1}
  have hL := NeZero.pos L
  have hL2 : L / 2 < L := Nat.div_lt_self hL (by norm_num)
  -- the straight segment of `t ≤ L` steps along `c.dir` from the centre of a block `z`
  have hstraight (z : ι → ZMod M) (hz : z = c.site) (t : ℕ) (ht : t ≤ L) :
      torusBlockCenter L M z + t • (Pi.single c.dir 1 : ι → ZMod (L * M)) ∈ S := by
    subst hz
    exact torusBlockIndex_torusBlockCenter_add_nsmul _ _ ht
  -- an axial contour of a block offset, from the centre of the block of `c₋` or `c₊`
  have hcontour (z : ι → ZMod M) (hz : z = c.site ∨ z = c.site + Pi.single c.dir 1)
      {n : ι → ℤ} (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) :
      ∀ k ≤ Γ.length, pathEnd (Pi.single · 1) (torusBlockCenter L M z) (Γ.take k) ∈ S := by
    intro k _
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
    obtain ⟨d, hd, hend⟩ := exists_pathEnd_take_axialWord (torusBlockCenter L M z) ho n k
    rw [hend]
    have hidx := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z
      (m := d) fun ν ↦ ?_).1
    · simp only [S, Set.mem_ofPred_eq, hidx]
      exact hz
    · have := (mem_blockOffsets.1 hn) ν
      have := hd ν
      constructor <;> omega
  rcases hl with hl | ⟨t, ht, hl⟩
  · refine site_mem_of_mem_pathLinks (S := S) _ (fun k hk ↦ ?_) l hl
    rw [List.take_replicate, pathEnd_replicate]
    exact hstraight _ rfl _ (min_le_right _ _)
  · obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    refine site_mem_of_mem_pathLinks (S := S) _ ?_ l hl
    -- the end of the first contour and of the straight segment
    have hend₁ : pathEnd (Pi.single · 1) (torusBlockCenter L M c.site) t.2.1 =
        torusBlockCenter L M c.site + fun ν ↦ (t.1 ν : ZMod (L * M)) := by
      rw [pathEnd_of_mem_contourFamily hΓ, sum_zsmul_single_one]
    have hend₂ : pathEnd (Pi.single · 1) (torusBlockCenter L M c.site + fun ν ↦
          (t.1 ν : ZMod (L * M))) (List.replicate L (c.dir, true)) =
        pathEnd (Pi.single · 1) (torusBlockCenter L M (c.site + Pi.single c.dir 1)) t.2.2 := by
      rw [pathEnd_replicate, pathEnd_of_mem_contourFamily hΓ', sum_zsmul_single_one,
        torusBlockCenter_add_single]
      abel
    unfold blockLoopWord
    refine pathEnd_take_append_mem _ (pathEnd_take_append_mem _ (pathEnd_take_append_mem _
      (hcontour _ (Or.inl rfl) hn hΓ) ?_) ?_) ?_
    · -- the straight segment from the end of the first contour
      intro k hk
      rw [hend₁, List.take_replicate, pathEnd_replicate]
      simp only [List.length_replicate] at hk
      have hmin : min k L ≤ L := min_le_right _ _
      have hv : torusBlockCenter L M c.site + (fun ν ↦ (t.1 ν : ZMod (L * M))) +
          min k L • (Pi.single c.dir 1 : ι → ZMod (L * M)) =
          torusBlockCenter L M c.site + fun ν ↦
            ((t.1 ν + (Pi.single c.dir ((min k L : ℕ) : ℤ) : ι → ℤ) ν : ℤ) : ZMod (L * M)) := by
        funext ν
        by_cases hν : ν = c.dir
        · subst hν
          simp only [Pi.add_apply, Pi.single_eq_same, nsmul_eq_mul, Pi.mul_apply,
            Pi.natCast_apply, mul_one, Int.cast_add, Int.cast_natCast, add_assoc]
        · simp [Pi.single_apply, hν]
      rw [hv]
      have hb := mem_blockOffsets.1 hn
      refine torusBlockIndex_torusBlockCenter_add_mem_pair c.site c.dir (fun ν hν ↦ ?_) ?_
      · simp only [Pi.single_eq_of_ne hν, add_zero]
        exact hb ν
      · simp only [Pi.single_eq_same]
        have := hb c.dir
        constructor <;> omega
    · -- the reversed second contour, back to the centre of the block of `c₊`
      intro k hk
      rw [pathEnd_append, hend₁, hend₂]
      simp only [FreeGroup.invRev_length] at hk
      rw [pathEnd_take_invRev _ _ _ hk]
      exact hcontour _ (Or.inr rfl) hn hΓ' _ (Nat.sub_le _ _)
    · -- the straight segment back from the centre of the block of `c₊`
      intro k hk
      rw [pathEnd_append, pathEnd_append, hend₁, hend₂, pathEnd_invRev, invRev_replicate,
        List.take_replicate]
      simp only [FreeGroup.invRev_length, List.length_replicate] at hk
      have hpe : pathEnd (Pi.single · 1) (torusBlockCenter L M (c.site + Pi.single c.dir 1))
          (List.replicate (min k L) (c.dir, !true)) =
          torusBlockCenter L M c.site + (L - min k L) • (Pi.single c.dir 1 : ι → ZMod (L * M)) := by
        rw [torusBlockCenter_add_single, pathEnd_eq_add_sum]
        simp only [List.map_replicate, List.sum_replicate, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
        have hsplit : L • (Pi.single c.dir 1 : ι → ZMod (L * M)) =
            (L - min k L) • (Pi.single c.dir 1 : ι → ZMod (L * M)) +
              min k L • (Pi.single c.dir 1 : ι → ZMod (L * M)) := by
          rw [← add_nsmul, Nat.sub_add_cancel (min_le_right _ _)]
        rw [hsplit, smul_neg]
        abel
      rw [hpe]
      exact hstraight _ rfl _ (Nat.sub_le _ _)

omit [NeZero M] in
/-- **The block average reads inside one integer window** (no link across the far face): every
link `l` read by the average on `c` lifts to `ℤ^ι` about the centre of the block of `c₋` with
both end points, `a` and `a + e_{l.dir}`, in the window of the two blocks of `c`: the offsets off
`μ = c.dir` in the block range `[-⌊L/2⌋, L - ⌊L/2⌋)`, the offset along `μ` in
`[-⌊L/2⌋, 2L - ⌊L/2⌋)`. On a torus of two blocks along `μ` this excludes the links from the block
of `c₊` into the block of `c₋` across the far face, which the block statement
`torusBlockIndex_mem_of_mem_blockAverageReadLinks` does not. -/
theorem exists_lift_of_mem_blockAverageReadLinks {c : LatticeLink (ι → ZMod M) ι}
    {l : LatticeLink (ι → ZMod (L * M)) ι} (hl : l ∈ blockAverageReadLinks L M c) :
    ∃ a : ι → ℤ, l.site = torusBlockCenter L M c.site + (fun ν ↦ (a ν : ZMod (L * M))) ∧
      ∀ v ∈ ({a, a + Pi.single l.dir 1} : Set (ι → ℤ)),
        (∀ ν, ν ≠ c.dir → -((L / 2 : ℕ) : ℤ) ≤ v ν ∧ v ν < (L : ℤ) - (L / 2 : ℕ)) ∧
          -((L / 2 : ℕ) : ℤ) ≤ v c.dir ∧ v c.dir < 2 * (L : ℤ) - (L / 2 : ℕ) := by
  set R : Set (ι → ℤ) := {v | (∀ ν, ν ≠ c.dir → -((L / 2 : ℕ) : ℤ) ≤ v ν ∧
    v ν < (L : ℤ) - (L / 2 : ℕ)) ∧ -((L / 2 : ℕ) : ℤ) ≤ v c.dir ∧
      v c.dir < 2 * (L : ℤ) - (L / 2 : ℕ)}
  have hL := NeZero.pos L
  have hL2 : L / 2 < L := Nat.div_lt_self hL (by norm_num)
  -- a block offset moved by `s ≤ L` steps along `μ` lies in the window
  have hwin (n : ι → ℤ) (hn : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ n ν ∧ n ν < (L : ℤ) - (L / 2 : ℕ))
      (s : ℕ) (hs : s ≤ L) : n + s • (Pi.single c.dir 1 : ι → ℤ) ∈ R := by
    simp only [R, Set.mem_ofPred_eq]
    refine ⟨fun ν hν ↦ ?_, ?_⟩
    · simpa [Pi.single_eq_of_ne hν] using hn ν
    · have := hn c.dir
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_one]
      constructor <;> omega
  have h0 : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ (0 : ι → ℤ) ν ∧ (0 : ι → ℤ) ν < (L : ℤ) - (L / 2 : ℕ) :=
    fun ν ↦ by simp only [Pi.zero_apply]; constructor <;> omega
  -- the reduction to the lifted path from `0`
  suffices key : ∀ w : List (ι × Bool),
      (∀ k ≤ w.length, pathEnd (Pi.single · (1 : ℤ)) (0 : ι → ℤ) (w.take k) ∈ R) →
      l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M c.site) w →
      ∃ a : ι → ℤ, l.site = torusBlockCenter L M c.site + (fun ν ↦ (a ν : ZMod (L * M))) ∧
        ∀ v ∈ ({a, a + Pi.single l.dir 1} : Set (ι → ℤ)), v ∈ R by
    rcases hl with hl | ⟨t, ht, hl⟩
    · refine key _ (fun k _ ↦ ?_) hl
      rw [List.take_replicate, pathEnd_replicate, zero_add]
      simpa using hwin 0 h0 (min k L) (min_le_right _ _)
    · obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
      have hb := mem_blockOffsets.1 hn
      have hcont (s : ℕ) (hs : s ≤ L) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily t.1)
          (k : ℕ) : pathEnd (Pi.single · (1 : ℤ)) (s • (Pi.single c.dir 1 : ι → ℤ))
            (Γ.take k) ∈ R := by
        obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
        obtain ⟨d, hd, hend⟩ :=
          exists_pathEnd_take_axialWord (s • (Pi.single c.dir 1 : ι → ℤ)) ho t.1 k
        rw [hend, add_comm, show (fun ν ↦ (Int.cast (d ν) : ℤ)) = d from funext fun _ ↦ Int.cast_id]
        exact hwin d (fun ν ↦ by have := hb ν; have := hd ν; constructor <;> omega) s hs
      have hend₁ : pathEnd (Pi.single · (1 : ℤ)) (0 : ι → ℤ) t.2.1 = t.1 := by
        rw [pathEnd_of_mem_contourFamily hΓ, sum_zsmul_single_one, zero_add]
        exact funext fun _ ↦ Int.cast_id
      have hend₂ : pathEnd (Pi.single · (1 : ℤ)) t.1 (List.replicate L (c.dir, true)) =
          pathEnd (Pi.single · (1 : ℤ)) (L • (Pi.single c.dir 1 : ι → ℤ)) t.2.2 := by
        rw [pathEnd_replicate, pathEnd_of_mem_contourFamily hΓ', sum_zsmul_single_one,
          show (fun ν ↦ (Int.cast (t.1 ν) : ℤ)) = t.1 from funext fun _ ↦ Int.cast_id,
          add_comm]
      refine key _ ?_ hl
      unfold blockLoopWord
      refine pathEnd_take_append_mem _ (pathEnd_take_append_mem _ (pathEnd_take_append_mem _
        (fun k _ ↦ by simpa using hcont 0 (Nat.zero_le _) hΓ k) ?_) ?_) ?_
      · intro k _
        rw [hend₁, List.take_replicate, pathEnd_replicate]
        exact hwin t.1 hb (min k L) (min_le_right _ _)
      · intro k hk
        rw [pathEnd_append, hend₁, hend₂]
        simp only [FreeGroup.invRev_length] at hk
        rw [pathEnd_take_invRev _ _ _ hk]
        exact hcont L le_rfl hΓ' _
      · intro k hk
        rw [pathEnd_append, pathEnd_append, hend₁, hend₂, pathEnd_invRev, invRev_replicate,
          List.take_replicate]
        have hpe : pathEnd (Pi.single · (1 : ℤ)) (L • (Pi.single c.dir 1 : ι → ℤ))
            (List.replicate (min k L) (c.dir, !true)) =
            0 + (L - min k L) • (Pi.single c.dir 1 : ι → ℤ) := by
          rw [pathEnd_eq_add_sum]
          funext ν
          by_cases hν : ν = c.dir
          · subst hν
            simp [List.map_replicate, List.sum_replicate]
            omega
          · simp [List.map_replicate, List.sum_replicate, Pi.single_eq_of_ne hν]
        rw [hpe]
        exact hwin 0 h0 _ (Nat.sub_le _ _)
  intro w hw hlw
  let f : (ι → ℤ) →+ (ι → ZMod (L * M)) := AddMonoidHom.compLeft (Int.castAddHom _) ι
  have hf : ∀ μ, f (Pi.single μ (1 : ℤ)) = Pi.single μ 1 := fun μ ↦ by
    funext ν
    by_cases h : ν = μ
    · subst h
      simp [f]
    · simp [f, Pi.single_eq_of_ne h]
  rw [show torusBlockCenter L M c.site = torusBlockCenter L M c.site + f 0 by simp,
    pathLinks_add_map (Pi.single · 1) (Pi.single · (1 : ℤ)) f hf] at hlw
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hlw
  obtain ⟨h1, h2⟩ := site_mem_of_mem_pathLinks _ hw l' hl'
  refine ⟨l'.site, rfl, ?_⟩
  rintro v (rfl | rfl)
  · exact h1
  · exact h2

end Blocks

/-! ### The read cone of a plaquette of `Λ_j` on a domain sequence -/

section Domains

open SimpleGraph

variable [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "𝕋 " n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable (L N K) in
/-- The finest site at the lower corner of the block of a site of level `i`. -/
def towerCorner (i : ℕ) (s : ι → ZMod (towerSize L N i)) : ι → ZMod (towerSize L N K) :=
  fun ν ↦ (((s ν).val * L ^ (K - i) : ℕ) : ZMod (towerSize L N K))

omit [Fintype ι] [LinearOrder ι] in
theorem val_towerCorner {i : ℕ} (hi : i ≤ K) (s : ι → ZMod (towerSize L N i)) (ν : ι) :
    (towerCorner L N K i s ν).val = (s ν).val * L ^ (K - i) := by
  unfold towerCorner
  refine ZMod.val_natCast_of_lt ?_
  have hs : (s ν).val < L ^ i * N := (ZMod.val_lt _).trans_eq (towerSize_eq (L := L) (N := N) i)
  calc (s ν).val * L ^ (K - i) < L ^ i * N * L ^ (K - i) :=
        Nat.mul_lt_mul_of_pos_right hs (pow_pos (NeZero.pos L) _)
    _ = L ^ K * N := by rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hi]
    _ = towerSize L N K := (towerSize_eq (L := L) (N := N) K).symm

omit [Fintype ι] [LinearOrder ι] in
/-- The fine corner of a site lies in its block. -/
theorem towerIndex_towerCorner {i : ℕ} (hi : i ≤ K) (s : ι → ZMod (towerSize L N i)) :
    towerIndex L N K i (towerCorner L N K i s) = s := by
  funext ν
  change (((towerCorner L N K i s ν).val / L ^ (K - i) : ℕ) : ZMod (towerSize L N i)) = s ν
  rw [val_towerCorner hi, Nat.mul_div_cancel _ (pow_pos (NeZero.pos L) _), ZMod.natCast_zmod_val]

omit [Fintype ι] [LinearOrder ι] in
/-- The cell `c_t` of level `t` is the block of side `L^{K-t}` of its corner. -/
theorem towerIndex_eq_iff_blockCorner_eq {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t))
    (x : ι → ZMod (towerSize L N K)) :
    towerIndex L N K t x = ct ↔ Multiscale.blockCorner L (K - t) x =
      Multiscale.blockCorner L (K - t) (towerCorner L N K t ct) := by
  conv_lhs => rw [← towerIndex_towerCorner (L := L) (N := N) (K := K) ht ct]
  exact towerIndex_eq_iff ht

/-- A cell of level `t` has `L^{d (K - t)}` sites. -/
theorem card_filter_towerIndex_eq {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t)) :
    ((univ.filter (fun x : ι → ZMod (towerSize L N K) ↦ towerIndex L N K t x = ct)).card :
      ℝ) = (L : ℝ) ^ (Fintype.card ι * (K - t)) := by
  classical
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have hLn : L ^ (K - t) ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact (pow_dvd_pow L (Nat.sub_le K t)).mul_right N
  rw [filter_congr fun x _ ↦ towerIndex_eq_iff_blockCorner_eq ht ct x,
    Multiscale.card_filter_blockCorner_eq (NeZero.pos L) hLn]
  push_cast
  rw [← pow_mul, mul_comm]

/-- A sum over the sites of a constant on the sites whose shift by `y` lies in a cell. -/
theorem sum_ite_towerIndex_add_eq {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t))
    (y : ι → ZMod (towerSize L N K)) (c : ℝ) :
    ∑ x : ι → ZMod (towerSize L N K), (if towerIndex L N K t (x + y) = ct then c else 0) =
      (L : ℝ) ^ (Fintype.card ι * (K - t)) * c := by
  rw [Fintype.sum_equiv (Equiv.addRight y) _ (fun x ↦ if towerIndex L N K t x = ct then c else 0)
    fun x ↦ by rw [Equiv.coe_addRight], ← sum_filter, sum_const, nsmul_eq_mul,
    card_filter_towerIndex_eq ht]

/-- **Fine corners of nearby blocks are near**: if `s₁` of level `i + 1` lies in the block `s` of
level `i` and `c = s + δ` with `|δ| ≤ 1`, the fine corners of `s₁` and `c` are within
`2 d L^{K-i}`. -/
theorem dist_towerCorner_le {i : ℕ} (hi : i + 1 ≤ K) {s₁ : ι → ZMod (towerSize L N (i + 1))}
    {c : ι → ZMod (towerSize L N i)} {δ : ι → ℤ} (hδ : ∀ ν, |δ ν| ≤ 1)
    (hc : c = torusBlockIndex L (towerSize L N i) s₁ + fun ν ↦ (δ ν : ZMod (towerSize L N i))) :
    (𝕋 (towerSize L N K)).dist (towerCorner L N K (i + 1) s₁) (towerCorner L N K i c) ≤
      Fintype.card ι * (2 * L ^ (K - i)) := by
  have hL := NeZero.pos L
  have hj : K - i = K - (i + 1) + 1 := by omega
  set P := L ^ (K - (i + 1)) with hP
  have hPL : L ^ (K - i) = L * P := by rw [hj, pow_succ, mul_comm]
  refine LargeField.dist_le_of_add_eq (t := fun ν ↦ (L ^ (K - i) : ℤ) * δ ν -
    (((s₁ ν).val % L : ℕ) : ℤ) * P) (fun ν ↦ ?_) ?_
  · have hA : (L : ℤ) ^ (K - i) = (L : ℤ) * P := by exact_mod_cast hPL
    have hA0 : (0 : ℤ) ≤ (L : ℤ) ^ (K - i) := by positivity
    have hr0 : (0 : ℤ) ≤ (((s₁ ν).val % L : ℕ) : ℤ) := by positivity
    have hr1 : (((s₁ ν).val % L : ℕ) : ℤ) ≤ L := by exact_mod_cast (Nat.mod_lt _ hL).le
    have hrP : (((s₁ ν).val % L : ℕ) : ℤ) * P ≤ (L : ℤ) ^ (K - i) := by
      rw [hA]
      exact mul_le_mul_of_nonneg_right hr1 (by positivity)
    have hrP0 : 0 ≤ (((s₁ ν).val % L : ℕ) : ℤ) * P := by positivity
    obtain ⟨h2a, h2b⟩ := abs_le.1 (hδ ν)
    have hAδ1 : (L : ℤ) ^ (K - i) * δ ν ≤ (L : ℤ) ^ (K - i) := by nlinarith
    have hAδ2 : -(L : ℤ) ^ (K - i) ≤ (L : ℤ) ^ (K - i) * δ ν := by nlinarith
    rw [abs_le]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    constructor <;> linarith
  · funext ν
    set r : ℕ := (s₁ ν).val % L with hr
    set a : ℕ := (torusBlockIndex L (towerSize L N i) s₁ ν).val with ha
    have hsv : (s₁ ν).val = L * a + r := by
      rw [ha, hr]
      calc (s₁ ν).val = L * ((s₁ ν).val / L) + (s₁ ν).val % L := (Nat.div_add_mod _ _).symm
        _ = _ := by
          congr 2
          exact (val_torusBlockIndex (L := L) (N := towerSize L N i) s₁ ν).symm
    -- the class of `c ν` modulo the torus of level `i`
    have hcν : (((c ν).val : ℤ) : ZMod (towerSize L N i)) =
        ((a + δ ν : ℤ) : ZMod (towerSize L N i)) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_natCast, ha,
        ZMod.natCast_zmod_val, hc]
      rfl
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hcν
    obtain ⟨q, hq⟩ := hcν
    have hT : (towerSize L N K : ℤ) = (L : ℤ) ^ (K - i) * towerSize L N i := by
      rw [towerSize_eq, towerSize_eq]
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : i ≤ K)]
    have hA : (L : ℤ) ^ (K - i) = (L : ℤ) * P := by exact_mod_cast hPL
    have hmod : (((s₁ ν).val * P : ℕ) : ℤ) + ((L : ℤ) ^ (K - i) * δ ν - (r : ℤ) * P) ≡
        (((c ν).val * L ^ (K - i) : ℕ) : ℤ) [ZMOD (towerSize L N K)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-q, ?_⟩
      rw [hT]
      push_cast [hsv]
      rw [hA] at *
      linear_combination -(L : ℤ) * P * hq
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).2 hmod
    simp only [towerCorner, Pi.add_apply]
    simp only [hP, hr] at h ⊢
    push_cast at h ⊢
    exact h

omit [Fintype ι] in
/-- The corners of a plaquette are its site plus `ε` with `ε ν ∈ {0, 1}`. -/
theorem exists_eq_add_of_mem_corners {T : ℕ} (p : LatticePlaquette (ι → ZMod T) ι)
    {x : ι → ZMod T} (hx : x ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod T))) :
    ∃ ε : ι → ℤ, (∀ ν, 0 ≤ ε ν ∧ ε ν ≤ 1) ∧ x = p.site + fun ν ↦ (ε ν : ZMod T) := by
  have hne : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
  have hs (μ : ι) : (Pi.single μ 1 : ι → ZMod T) =
      fun ν ↦ (((Pi.single μ (1 : ℤ) : ι → ℤ) ν : ℤ) : ZMod T) := by
    funext ν
    by_cases h : ν = μ
    · subst h
      simp
    · simp [h]
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨0, fun ν ↦ by simp, by funext ν; simp⟩
  · refine ⟨Pi.single p.dir1 1, fun ν ↦ ?_, by rw [hs]⟩
    by_cases h : ν = p.dir1 <;> simp [h]
  · refine ⟨Pi.single p.dir2 1, fun ν ↦ ?_, by rw [hs]⟩
    by_cases h : ν = p.dir2 <;> simp [h]
  · refine ⟨Pi.single p.dir1 1 + Pi.single p.dir2 1, fun ν ↦ ?_, ?_⟩
    · by_cases h1 : ν = p.dir1
      · subst h1
        simp [hne]
      · by_cases h2 : ν = p.dir2
        · subst h2
          simp [Ne.symm hne]
        · simp [h1, h2]
    · rw [hs, hs, add_assoc]
      congr 1
      funext ν
      simp

omit [Fintype ι] in
/-- Two corners of a plaquette differ by at most `1` in every coordinate. -/
theorem exists_eq_add_of_mem_corners_of_mem_corners {T : ℕ} (p : LatticePlaquette (ι → ZMod T) ι)
    {x x' : ι → ZMod T}
    (hx : x ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod T)))
    (hx' : x' ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod T))) :
    ∃ δ : ι → ℤ, (∀ ν, |δ ν| ≤ 1) ∧ x' = x + fun ν ↦ (δ ν : ZMod T) := by
  obtain ⟨ε, hε, rfl⟩ := exists_eq_add_of_mem_corners p hx
  obtain ⟨ε', hε', rfl⟩ := exists_eq_add_of_mem_corners p hx'
  refine ⟨ε' - ε, fun ν ↦ ?_, ?_⟩
  · have := hε ν
    have := hε' ν
    rw [abs_le]
    constructor <;> simp only [Pi.sub_apply] <;> omega
  · funext ν
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    abel

/-- The end points of a link of a plaquette are corners of the plaquette. -/
theorem endpoints_mem_corners {T : ℕ} {p : LatticePlaquette (ι → ZMod T) ι}
    {b : LatticeLink (ι → ZMod T) ι} (hb : b ∈ p.links (Pi.single · 1)) :
    b.site ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod T)) ∧
    b.site + Pi.single b.dir 1 ∈ ({p.site, p.site + Pi.single p.dir1 1,
      p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
        Set (ι → ZMod T)) := by
  rcases LatticePlaquette.mem_links.1 hb with rfl | rfl | rfl | rfl
  · simp
  · simp
  · refine ⟨by simp, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    right; right; right
    abel
  · simp

/-- **The read cone of a bond of a plaquette of `Λ_j` lies in the data** (the hypothesis
`IsMixedCone` of `mixedHolonomy_mixedData`): on a domain sequence with `Ω 0` the torus and
separation `ϱ ≥ 2 d L`, a bond of a plaquette of `Λ_{K-i}` is retained, or its end points lie
outside `Ω_{K-i}` and the links read by the block average on it (inside the blocks of its end
points) start at sites of layer exactly `K - i - 1`, the retained sites of level `i + 1`. -/
theorem isMixedCone_of_isMixedPlaquette (hΩ : IsDomainSequence L N K M ϱ Ω)
    (h0 : Ω 0 = Finset.univ) (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) {i : Fin (K + 1)}
    {p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι} (hp : LargeField.IsMixedPlaquette Ω i p)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : b ∈ p.links (Pi.single · 1)) :
    LargeField.IsMixedCone Ω i b := by
  by_cases hret : b ∈ retainedBonds L N K Ω i
  · exact Or.inl hret
  right
  have hL := NeZero.pos L
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  have hnest : ∀ j, 1 ≤ j → j < K → Ω (j + 1) ⊆ Ω j := fun j _ hj ↦ hΩ.antitone j hj
  obtain ⟨hbs, hbt⟩ := endpoints_mem_corners hb
  -- no corner of `p` is inside `Ω_{K-i+1}`
  have hcorner : ∀ x ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N i))),
      x ∉ levelInnerSites L N K Ω i := by
    intro x hx
    rcases hp.2 with h | ⟨h1, h2, h3, h4⟩
    · rw [levelInnerSites_of_eq_zero h]
      exact Finset.notMem_empty x
    · refine notMem_levelInnerSites_of_notMem_image hΩ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  -- the end points of `b` lie outside `Ω_{K-i}`
  have hout : ∀ x, (x = b.site ∨ x = b.site + Pi.single b.dir 1) →
      x ∉ (Ω (K - i)).image (towerIndex L N K i) := by
    rintro x hx hmem
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hmem
    have hxc : towerIndex L N K i y ∈ ({p.site, p.site + Pi.single p.dir1 1,
        p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
          Set (ι → ZMod (towerSize L N i))) := by
      rcases hx with hx | hx <;> rw [hx]
      · exact hbs
      · exact hbt
    have hlayer : Multiscale.layer K Ω y = K - i := by
      refine le_antisymm ?_ ?_
      · by_contra hlt
        push Not at hlt
        have hy' : y ∈ Ω (K - i + 1) :=
          (Multiscale.mem_iff_le_layer hnest (by omega) (by
            have := Multiscale.layer_le K Ω y; omega)).2 hlt
        rcases hp.2 with h | ⟨h1, h2, h3, h4⟩
        · have := Multiscale.layer_le K Ω y
          omega
        · have himg : towerIndex L N K i y ∈ (Ω (K - i + 1)).image (towerIndex L N K i) :=
            Finset.mem_image_of_mem _ hy'
          rcases hxc with h | h | h | h <;> rw [h] at himg <;> tauto
      · rcases Nat.eq_zero_or_pos (K - i) with h | h
        · rw [h]
          exact Nat.zero_le _
        · exact (Multiscale.mem_iff_le_layer hnest h (Nat.sub_le _ _)).1 hy
    have hls : towerIndex L N K i y ∈ levelSites L N K Ω i :=
      (mem_levelSites_towerIndex_iff hΩ hiK y).2 ⟨h0 ▸ Finset.mem_univ y, hlayer⟩
    refine hret ((mem_retainedBonds).2 ⟨?_, hcorner _ hbs, hcorner _ hbt⟩)
    rcases hx with hx | hx
    · exact Or.inl (by rw [← hx]; exact hls)
    · exact Or.inr (by
        rw [show LatticeLink.target (Pi.single · 1) b = b.site + Pi.single b.dir 1 from rfl, ← hx]
        exact hls)
  -- a corner of `p` in `Ω_{K-i}`
  obtain ⟨c, hcc, hcΩ⟩ : ∃ c ∈ ({p.site, p.site + Pi.single p.dir1 1,
      p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
        Set (ι → ZMod (towerSize L N i))), c ∈ (Ω (K - i)).image (towerIndex L N K i) := by
    rcases hp.1 with h | h | h | h
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
  -- the level is not the finest
  have hj1 : 1 ≤ K - i := by
    by_contra h0'
    have hKi : K - i = 0 := by omega
    refine hout b.site (Or.inl rfl) ?_
    rw [hKi, h0]
    exact Finset.mem_image.2 ⟨towerCorner L N K i b.site, Finset.mem_univ _,
      towerIndex_towerCorner hiK _⟩
  have hi1 : (i : ℕ) + 1 ≤ K := by omega
  -- the sites of level `i + 1` in the blocks of the end points of `b` are retained sites
  have hsite : ∀ t : ι → ZMod (towerSize L N ((i : ℕ) + 1)),
      (torusBlockIndex L (towerSize L N i) t = b.site ∨
        torusBlockIndex L (towerSize L N i) t = b.site + Pi.single b.dir 1) →
      t ∈ levelSites L N K Ω ((i : ℕ) + 1) := by
    intro t hls'
    set s' := torusBlockIndex L (towerSize L N i) t with hs'
    set y := towerCorner L N K ((i : ℕ) + 1) t with hy
    have hyl : towerIndex L N K ((i : ℕ) + 1) y = t := towerIndex_towerCorner hi1 _
    have hyi : towerIndex L N K i y = s' := by
      rw [← LargeField.towerIndex_towerIndex (by omega : (i : ℕ) ≤ (i : ℕ) + 1) hi1, hyl]
      exact (towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl t).trans (towerIndex_self _)
    -- `y` is not in `Ω_{K-i}`
    have hyout : y ∉ Ω (K - i) := fun hyΩ ↦
      hout s' hls' (hyi ▸ Finset.mem_image_of_mem _ hyΩ)
    have hlt : Multiscale.layer K Ω y < K - i := by
      by_contra hge
      push Not at hge
      exact hyout ((Multiscale.mem_iff_le_layer hnest hj1 (Nat.sub_le _ _)).2 hge)
    -- `y` is in `Ω_{K-i-1}`, by the separation from the corner `c`
    have hge : K - i - 1 ≤ Multiscale.layer K Ω y := by
      rcases Nat.eq_zero_or_pos (K - i - 1) with h | h
      · rw [h]
        exact Nat.zero_le _
      refine (Multiscale.mem_iff_le_layer hnest h (by omega)).1 ?_
      by_contra hyΩ
      obtain ⟨x0, hx0, hx0c⟩ := Finset.mem_image.1 hcΩ
      have hx' : towerCorner L N K i c ∈ Ω (K - i - 1 + 1) := by
        rw [Nat.sub_add_cancel hj1]
        refine hΩ.mem_of_blockCorner_eq hL (Nat.sub_le _ _) ?_ hx0
        rw [← towerIndex_eq_iff hiK, hx0c, towerIndex_towerCorner hiK]
      have hsep := hΩ.separated (K - i - 1) (by omega) y hyΩ _ hx'
      obtain ⟨δ, hδ, hcδ⟩ := exists_eq_add_of_mem_corners_of_mem_corners p
        (show s' ∈ _ by rcases hls' with h | h <;> rw [h]; exacts [hbs, hbt]) hcc
      have hdist := dist_towerCorner_le hi1 hδ hcδ
      have hpow : (L : ℝ) ^ (K - i) = L * (L : ℝ) ^ (K - i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hj1]
      have hcast : ((𝕋 (towerSize L N K)).dist y (towerCorner L N K i c) : ℝ) ≤
          Fintype.card ι * (2 * (L : ℝ) ^ (K - i)) := by exact_mod_cast hdist
      have hLp : (0 : ℝ) ≤ (L : ℝ) ^ (K - i - 1) := by positivity
      nlinarith
    have hls : towerIndex L N K ((i : ℕ) + 1) y ∈ levelSites L N K Ω ((i : ℕ) + 1) :=
      (mem_levelSites_towerIndex_iff hΩ hi1 y).2 ⟨h0 ▸ Finset.mem_univ y, by omega⟩
    rw [hyl] at hls
    exact hls
  refine ⟨hi1, fun l hl ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
  have hs₁ := hsite l.site h₁
  have hs₂ := hsite (l.site + Pi.single l.dir 1) h₂
  exact (mem_retainedBonds).2 ⟨Or.inl hs₁, notMem_levelInnerSites_of_mem_levelSites hΩ hi1 hs₁,
    notMem_levelInnerSites_of_mem_levelSites hΩ hi1 hs₂⟩

variable {n : Type*} [Fintype n] [DecidableEq n] in
/-- **(7) for the data of a finest field on a domain sequence** (CMP 102b (1985) (7), RS14 §7
item 5): on a domain sequence with `Ω 0` the torus and separation `ϱ ≥ 2 d L`, the mixed data of
`U` have curvature `< ε₁` iff the averages of `U` on every level have plaquette holonomies within
`ε₁` of `1` on the plaquettes of the `Λ_j`. -/
theorem mixedCurvatureSmall_mixedData_iff_of_isDomainSequence (hΩ : IsDomainSequence L N K M ϱ Ω)
    (h0 : Ω 0 = Finset.univ) (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    {U : LevelField ι n L N K} {ε₁ : ℝ} :
    LargeField.MixedCurvatureSmall Ω ε₁ (LargeField.mixedData Ω U) ↔
      ∀ (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι),
        LargeField.IsMixedPlaquette Ω i p →
          ‖((plaquetteHolonomy (Pi.single · 1) (LargeField.finestAverage L N i U) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ε₁ :=
  LargeField.mixedCurvatureSmall_mixedData_iff fun _ _ hp _ hb ↦
    isMixedCone_of_isMixedPlaquette hΩ h0 hϱ hp hb

end Domains

end LatticeGauge
