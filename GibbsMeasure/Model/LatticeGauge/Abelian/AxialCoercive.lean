/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverage

/-!
# Coercivity of the abelian Maxwell form in axial gauge, uniformly in the torus size

On the torus `(ℤ/LN)^ι` (`d = #ι`) blocked to `(ℤ/N)^ι`, a field `A` vanishing on the axial trees
of an ordering `o` of the directions is controlled by its curl and its block average:

  `‖A‖² ≤ C₁ ‖curl A‖² + 2 L ^ d ‖Q A‖²` (`sum_sq_le_of_axial`),

with `C₁ = axialCurlConstant L d` depending on `d` and `L` only. In matrix form, for
`D = curl ∘ E` and `T = Q ∘ E` (`E` the extension by zero off the axial trees),
`(C₁ + 2 L ^ d)⁻¹ ‖y‖² ≤ ⟨y, (Dᵀ D + Tᵀ T) y⟩` (`mul_dotProduct_le_dotProduct_axialForm_mulVec`):
the quantitative form of `LatticeGauge.Abelian.axial_nondegenerate`.

**Path sums of closed words.** On the torus `(ℤ/M)^ι`, `curlMass M A x r` is the sum of `|curl A|`
over the plaquettes with base within torus distance `r` of `x`. Swapping two steps costs one
plaquette (`abs_pathSum_pair_sub_le`), moving a step past a word of length `k` costs `k` curl masses
(`abs_pathSum_append_singleton_sub_le`), permuting a word of length `k` costs `k²`
(`abs_pathSum_sub_le_of_perm`), and a closed word of length `k` (zero net displacement) has path
sum at most `k²` curl masses (`abs_pathSum_le_of_pathEnd_eq_zero`): it is a permutation of a word
retracing each of its straight pieces.

**The quantitative face field** (`abs_sub_faceField_le`). In axial gauge, a link inside a block is
the path sum of the closed word axial contour, link, reversed axial contour; a link across the face
of a block differs from the straight path between the centres by a closed word, and the block
average differs from the straight path by the average of the closed double-contour loops. All these
words have length at most `R = 2 d L + 2 L + 2` and start within `d L` of the link, so
`|A l - faceField (Q A) l| ≤ 2 R² curlMass A l.site (R + 2 + d L)`: the quantitative form of
`LatticeGauge.Abelian.eq_faceField_of_curl_eq_zero`; the double-contour loops have length at most
`2 d L + 2 L` (`length_blockLoopWord_le`), and the block average is the straight path up to them
(`abs_torusBlockAverage_sub_pathSum_le`). Summing, with the volume bounds of the balls of the
torus (`LatticeGauge.card_filter_torusDist_le`, `card_filter_torusDist_plaquette_le`), gives the
coercivity.

## References

* T. Bałaban, *Propagators and renormalization transformations for lattice gauge theories. I*,
  Comm. Math. Phys. 95 (1984), §A–B (the axial gauge of the blocks).
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]

/-! ### Distances along paths -/

theorem torusDist_stepTarget_le (x : ι → ZMod M) (s : ι × Bool) :
    torusDist (stepTarget (Pi.single · 1) x s) x ≤ 1 := by
  obtain ⟨μ, _ | _⟩ := s
  · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte]
    have h := torusDist_add_single_le (x - Pi.single μ 1) μ
    rwa [sub_add_cancel] at h
  · simp only [stepTarget, ↓reduceIte]
    rw [torusDist_comm]
    exact torusDist_add_single_le x μ

/-! ### The curl mass near a site -/

variable (M) in
/-- The **curl mass** of `A` near `x`: the sum of `|curl A|` over the plaquettes with base within
torus distance `r` of `x`. -/
noncomputable def curlMass (A : LatticeLink (ι → ZMod M) ι → ℝ) (x : ι → ZMod M) (r : ℝ) : ℝ :=
  ∑ p ∈ univ.filter (fun p : LatticePlaquette (ι → ZMod M) ι ↦ torusDist p.site x ≤ r),
    |curl (Pi.single · 1) A p|

theorem curlMass_nonneg (A : LatticeLink (ι → ZMod M) ι → ℝ) (x : ι → ZMod M) (r : ℝ) :
    0 ≤ curlMass M A x r :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem curlMass_mono (A : LatticeLink (ι → ZMod M) ι → ℝ) {x x' : ι → ZMod M} {r r' a : ℝ}
    (hx : torusDist x' x ≤ a) (hr : r + a ≤ r') :
    curlMass M A x' r ≤ curlMass M A x r' := by
  refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hp ⊢
  linarith [torusDist_triangle p.site x' x]

theorem abs_curl_le_curlMass (A : LatticeLink (ι → ZMod M) ι → ℝ) {x : ι → ZMod M} {r : ℝ}
    (p : LatticePlaquette (ι → ZMod M) ι) (hp : torusDist p.site x ≤ r) :
    |curl (Pi.single · 1) A p| ≤ curlMass M A x r :=
  single_le_sum (f := fun p ↦ |curl (Pi.single · 1) A p|) (fun _ _ ↦ abs_nonneg _)
    (mem_filter.2 ⟨mem_univ _, hp⟩)

/-! ### Swapping steps -/

/-- Two steps in the directions `μ < ν` from `x`, in the two orders, differ by the curl of one
plaquette with base within distance `2` of `x`. -/
theorem abs_pathSum_pair_sub_le_of_lt (A : LatticeLink (ι → ZMod M) ι → ℝ) (x : ι → ZMod M)
    {μ ν : ι} (h : μ < ν) (b c : Bool) :
    |pathSum (Pi.single · 1) A x [(μ, b), (ν, c)] - pathSum (Pi.single · 1) A x [(ν, c), (μ, b)]|
      ≤ curlMass M A x 2 := by
  set x' : ι → ZMod M := x - (if b then 0 else Pi.single μ 1) - (if c then 0 else Pi.single ν 1)
  have hd : torusDist x' x ≤ 2 := by
    have h1 : torusDist (x - (if b then 0 else Pi.single μ 1)) x ≤ 1 := by
      cases b
      · exact torusDist_stepTarget_le x (μ, false)
      · simp [torusDist_self]
    have h2 : torusDist x' (x - (if b then 0 else Pi.single μ 1)) ≤ 1 := by
      cases c
      · exact torusDist_stepTarget_le _ (ν, false)
      · simp [x', torusDist_self]
    linarith [torusDist_triangle x' (x - (if b then 0 else Pi.single μ 1)) x]
  refine le_trans (le_of_eq ?_) (abs_curl_le_curlMass A ⟨x', μ, ν, h⟩ hd)
  have key : pathSum (Pi.single · 1) A x [(μ, b), (ν, c)] -
      pathSum (Pi.single · 1) A x [(ν, c), (μ, b)] =
        if b = c then curl (Pi.single · 1) A ⟨x', μ, ν, h⟩
        else -curl (Pi.single · 1) A ⟨x', μ, ν, h⟩ := by
    cases b <;> cases c <;>
      simp only [x', pathSum_cons, pathSum_nil, stepTarget, curl_apply, Bool.false_eq_true,
        ↓reduceIte, sub_zero, add_zero, Bool.true_eq_false] <;> abel_nf
  rw [key]
  split_ifs
  · rfl
  · exact abs_neg _

/-- **Swapping two steps costs at most the curl mass within distance `2`**; steps along the same
direction commute exactly. -/
theorem abs_pathSum_pair_sub_le (A : LatticeLink (ι → ZMod M) ι → ℝ) (x : ι → ZMod M)
    (s t : ι × Bool) :
    |pathSum (Pi.single · 1) A x [s, t] - pathSum (Pi.single · 1) A x [t, s]| ≤
      curlMass M A x 2 := by
  obtain ⟨μ, b⟩ := s
  obtain ⟨ν, c⟩ := t
  rcases lt_trichotomy μ ν with h | rfl | h
  · exact abs_pathSum_pair_sub_le_of_lt A x h b c
  · have h0 := curlMass_nonneg A x 2
    cases b <;> cases c <;> simp [pathSum_cons, pathSum_nil, stepTarget, h0]
  · rw [abs_sub_comm]
    exact abs_pathSum_pair_sub_le_of_lt A x h c b

omit [Fintype ι] [NeZero M] in
theorem stepTarget_comm (x : ι → ZMod M) (s t : ι × Bool) :
    stepTarget (Pi.single · 1) (stepTarget (Pi.single · 1) x s) t =
      stepTarget (Pi.single · 1) (stepTarget (Pi.single · 1) x t) s := by
  obtain ⟨μ, _ | _⟩ := s <;> obtain ⟨ν, _ | _⟩ := t <;>
    simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] <;> abel

/-- **Moving one step past a word of length `k` costs at most `k` curl masses.** -/
theorem abs_pathSum_append_singleton_sub_le (A : LatticeLink (ι → ZMod M) ι → ℝ)
    (s : ι × Bool) (w : List (ι × Bool)) (x : ι → ZMod M) :
    |pathSum (Pi.single · 1) A x (w ++ [s]) - pathSum (Pi.single · 1) A x (s :: w)| ≤
      w.length * curlMass M A x (w.length + 2) := by
  induction w generalizing x with
  | nil => simp
  | cons t w ih =>
    have key : pathSum (Pi.single · 1) A x (t :: w ++ [s]) -
        pathSum (Pi.single · 1) A x (s :: t :: w) =
        (pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x t) (w ++ [s]) -
          pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x t) (s :: w)) +
        (pathSum (Pi.single · 1) A x [t, s] - pathSum (Pi.single · 1) A x [s, t]) := by
      rw [List.cons_append]
      simp only [pathSum_cons, pathSum_nil, add_zero]
      rw [stepTarget_comm x s t]
      ring
    rw [key]
    have h1 := ih (stepTarget (Pi.single · 1) x t)
    have h2 := abs_pathSum_pair_sub_le A x t s
    have m1 : curlMass M A (stepTarget (Pi.single · 1) x t) (w.length + 2) ≤
        curlMass M A x ((w.length : ℝ) + 1 + 2) :=
      curlMass_mono A (torusDist_stepTarget_le x t) (by linarith)
    have hk : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    have m2 : curlMass M A x 2 ≤ curlMass M A x ((w.length : ℝ) + 1 + 2) :=
      curlMass_mono A (by rw [torusDist_self]) (by linarith)
    rw [List.length_cons]
    calc |_ + _| ≤ |pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x t) (w ++ [s]) -
          pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x t) (s :: w)| +
        |pathSum (Pi.single · 1) A x [t, s] - pathSum (Pi.single · 1) A x [s, t]| :=
          abs_add_le _ _
      _ ≤ w.length * curlMass M A (stepTarget (Pi.single · 1) x t) (w.length + 2) +
          curlMass M A x 2 := add_le_add h1 h2
      _ ≤ ((w.length : ℝ) + 1) * curlMass M A x ((w.length : ℝ) + 1 + 2) := by
          have := mul_le_mul_of_nonneg_left m1 hk
          linarith
      _ = _ := by push_cast; ring_nf

/-- **Permuting a word of length `k` costs at most `k²` curl masses.** -/
theorem abs_pathSum_sub_le_of_perm (A : LatticeLink (ι → ZMod M) ι → ℝ)
    {w w' : List (ι × Bool)} (h : w.Perm w') (x : ι → ZMod M) :
    |pathSum (Pi.single · 1) A x w - pathSum (Pi.single · 1) A x w'| ≤
      (w.length : ℝ) ^ 2 * curlMass M A x (w.length + 2) := by
  induction w generalizing x w' with
  | nil =>
    rw [List.nil_perm.1 h]
    simp
  | cons s u ih =>
    obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem (h.subset List.mem_cons_self)
    have hu : u.Perm (v₁ ++ v₂) := (h.trans List.perm_middle).cons_inv
    have hlen : v₁.length + v₂.length = u.length := by
      rw [← List.length_append, hu.length_eq]
    have hend : pathEnd (Pi.single · 1) x (v₁ ++ [s]) = pathEnd (Pi.single · 1) x (s :: v₁) :=
      pathEnd_eq_of_perm (List.perm_append_singleton s v₁) x
    have hsplit : pathSum (Pi.single · 1) A x (v₁ ++ s :: v₂) -
        pathSum (Pi.single · 1) A x (s :: u) =
        (pathSum (Pi.single · 1) A x (v₁ ++ [s]) - pathSum (Pi.single · 1) A x (s :: v₁)) +
        (pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x s) (v₁ ++ v₂) -
          pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x s) u) := by
      have e1 : v₁ ++ s :: v₂ = (v₁ ++ [s]) ++ v₂ := by simp
      have e2 : pathSum (Pi.single · 1) A x (s :: (v₁ ++ v₂)) =
          pathSum (Pi.single · 1) A x (s :: v₁) +
            pathSum (Pi.single · 1) A (pathEnd (Pi.single · 1) x (s :: v₁)) v₂ := by
        rw [← List.cons_append, pathSum_append]
      have e3 : pathSum (Pi.single · 1) A x (s :: (v₁ ++ v₂)) -
          pathSum (Pi.single · 1) A x (s :: u) =
          pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x s) (v₁ ++ v₂) -
            pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x s) u := by
        rw [pathSum_cons, pathSum_cons]
        ring
      rw [e1, pathSum_append, hend]
      linarith
    rw [abs_sub_comm, hsplit]
    have h1 := abs_pathSum_append_singleton_sub_le A s v₁ x
    have h2 := ih hu (stepTarget (Pi.single · 1) x s)
    have hv : (v₁.length : ℝ) ≤ u.length := by exact_mod_cast (by omega : v₁.length ≤ u.length)
    have hu0 : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
    have m1 : curlMass M A x (v₁.length + 2) ≤ curlMass M A x ((u.length : ℝ) + 1 + 2) :=
      curlMass_mono A (by rw [torusDist_self]) (by linarith)
    have m2 : curlMass M A (stepTarget (Pi.single · 1) x s) (u.length + 2) ≤
        curlMass M A x ((u.length : ℝ) + 1 + 2) :=
      curlMass_mono A (torusDist_stepTarget_le x s) (by linarith)
    have hc := curlMass_nonneg A x ((u.length : ℝ) + 1 + 2)
    rw [List.length_cons]
    calc |_ + _| ≤ |pathSum (Pi.single · 1) A x (v₁ ++ [s]) -
          pathSum (Pi.single · 1) A x (s :: v₁)| +
        |pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x s) (v₁ ++ v₂) -
          pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x s) u| := abs_add_le _ _
      _ ≤ v₁.length * curlMass M A x (v₁.length + 2) +
          (u.length : ℝ) ^ 2 * curlMass M A (stepTarget (Pi.single · 1) x s) (u.length + 2) := by
          rw [abs_sub_comm (pathSum (Pi.single · 1) A (stepTarget (Pi.single · 1) x s) (v₁ ++ v₂))]
          exact add_le_add h1 h2
      _ ≤ ((u.length : ℝ) + 1) ^ 2 * curlMass M A x ((u.length : ℝ) + 1 + 2) := by
          have a1 := mul_le_mul_of_nonneg_left m1 (Nat.cast_nonneg (α := ℝ) v₁.length)
          have a2 := mul_le_mul_of_nonneg_left m2 (sq_nonneg (u.length : ℝ))
          have a3 := mul_le_mul_of_nonneg_right hv hc
          nlinarith
      _ = _ := by push_cast; ring_nf

omit [Fintype ι] [LinearOrder ι] in
/-- The net displacement of a word along `μ`: `count (μ, +) - count (μ, -)`. -/
theorem pathEnd_intSingle_apply [DecidableEq ι] (x : ι → ℤ) (w : List (ι × Bool)) (μ : ι) :
    pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) x w μ =
      x μ + w.count (μ, true) - w.count (μ, false) := by
  induction w generalizing x with
  | nil => simp [pathEnd]
  | cons s w ih =>
    rw [pathEnd_cons, ih]
    obtain ⟨ν, _ | _⟩ := s <;> by_cases h : ν = μ
    · subst h; simp [stepTarget]; ring
    · simp [stepTarget, h, Ne.symm h]
    · subst h; simp [stepTarget]; ring
    · simp [stepTarget, h, Ne.symm h]

omit [Fintype ι] [LinearOrder ι] in
theorem invRev_replicate_true (k : ℕ) (ν : ι) :
    FreeGroup.invRev (List.replicate k (ν, true)) = List.replicate k (ν, false) := by
  simp [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]

/-- **A closed word of length `k` has path sum at most `k²` curl masses**: it is a permutation
of a word that retraces each of its straight pieces, whose path sum vanishes. -/
theorem abs_pathSum_le_of_pathEnd_eq_zero (A : LatticeLink (ι → ZMod M) ι → ℝ) (x : ι → ZMod M)
    {w : List (ι × Bool)} (hw : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 w = 0) :
    |pathSum (Pi.single · 1) A x w| ≤ (w.length : ℝ) ^ 2 * curlMass M A x (w.length + 2) := by
  set blk : ι → List (ι × Bool) := fun ν ↦ List.replicate (w.count (ν, true)) (ν, true) ++
    FreeGroup.invRev (List.replicate (w.count (ν, true)) (ν, true))
  have hcount : ∀ ν, w.count (ν, false) = w.count (ν, true) := fun ν ↦ by
    have := congrFun hw ν
    rw [pathEnd_intSingle_apply] at this
    simp only [Pi.zero_apply, zero_add] at this
    omega
  have hblk : ∀ μ ν b, (blk ν).count (μ, b) = if ν = μ then w.count (μ, true) else 0 := by
    intro μ ν b
    simp only [blk, invRev_replicate_true, List.count_append, List.count_replicate]
    by_cases h : ν = μ <;> cases b <;> simp [h]
  have hperm : w.Perm ((Finset.univ : Finset ι).toList.flatMap blk) := by
    rw [List.perm_iff_count]
    rintro ⟨μ, b⟩
    rw [List.count_flatMap, Finset.sum_map_toList]
    simp only [Function.comp_apply, hblk, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases b
    · exact hcount μ
    · rfl
  have hzero : ∀ (l : List ι) (y : ι → ZMod M),
      pathSum (Pi.single · 1) A y (l.flatMap blk) = 0 := by
    intro l
    induction l with
    | nil => intro y; rfl
    | cons ν l ih =>
      intro y
      have hend : pathEnd (Pi.single · 1) y (blk ν) = y := by
        simp only [blk, pathEnd_append, pathEnd_invRev]
      have hsum : pathSum (Pi.single · 1) A y (blk ν) = 0 := by
        simp only [blk, pathSum_append, pathSum_invRev, add_neg_cancel]
      rw [List.flatMap_cons, pathSum_append, hend, hsum, ih, add_zero]
  have h := abs_pathSum_sub_le_of_perm A hperm x
  rwa [hzero, sub_zero] at h

/-! ### Lengths and distances of the axial words -/

omit [Fintype ι] [LinearOrder ι] in
theorem length_axialWord_le [Fintype ι] {o : List ι} (ho : o.Nodup) {L : ℕ} {m : ι → ℤ}
    (hm : ∀ ν, (m ν).natAbs ≤ L) : (axialWord o m).length ≤ Fintype.card ι * L := by
  rw [length_axialWord]
  calc (o.map fun μ ↦ (m μ).natAbs).sum ≤ (o.map fun μ ↦ (m μ).natAbs).length • L :=
        List.sum_le_length_nsmul _ _ fun k hk ↦ by
          obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hk
          exact hm μ
    _ ≤ Fintype.card ι * L := by
        rw [smul_eq_mul, List.length_map]
        exact Nat.mul_le_mul_right _ ho.length_le_card

omit [LinearOrder ι] in
/-- A site displaced by an integer vector `m` is within `∑ |m ν|` of the original site. -/
theorem torusDist_add_intCast_le (c : ι → ZMod M) (m : ι → ℤ) :
    torusDist (c + fun ν ↦ (m ν : ZMod M)) c ≤ ∑ ν, ((m ν).natAbs : ℝ) := by
  unfold torusDist
  refine sum_le_sum fun ν _ ↦ ?_
  exact_mod_cast natAbs_valMinAbs_le_of_intCast_eq (by simp)

/-! ### The quantitative face field -/

section Face

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem natAbs_le_of_mem_box {m : ι → ℤ}
    (hm : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ m ν ∧ m ν < L - (L / 2 : ℕ)) (ν : ι) : (m ν).natAbs ≤ L := by
  have := hm ν
  omega

omit [LinearOrder ι] in
/-- Sums over the links are sums over the sites and the directions. -/
theorem sum_latticeLink_eq {X R : Type*} [Fintype X] [AddCommMonoid R]
    (f : LatticeLink X ι → R) : ∑ l, f l = ∑ μ, ∑ x, f ⟨x, μ⟩ := by
  rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

/-- The number of plaquettes with base within `r` of a site. -/
theorem card_filter_torusDist_plaquette_le (x : ι → ZMod (L * N)) (r : ℝ) :
    (#(univ.filter fun p : LatticePlaquette (ι → ZMod (L * N)) ι ↦ torusDist p.site x ≤ r) : ℝ) ≤
      (Fintype.card ι : ℝ) ^ 2 * (Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι) := by
  have hpairs : (Fintype.card {q : ι × ι // q.1 < q.2} : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have := Fintype.card_subtype_le (fun q : ι × ι ↦ q.1 < q.2)
    rw [Fintype.card_prod] at this
    rw [sq]
    exact_mod_cast this
  have hball : (#(univ.filter fun y : ι → ZMod (L * N) ↦ torusDist y x ≤ r) : ℝ) ≤
      Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι := by
    simpa only [torusDist_comm] using card_filter_torusDist_le x r
  calc (#(univ.filter fun p : LatticePlaquette (ι → ZMod (L * N)) ι ↦ torusDist p.site x ≤ r) : ℝ)
      = ∑ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          if torusDist p.site x ≤ r then (1 : ℝ) else 0 := by rw [sum_boole]
    _ = ∑ _q : {q : ι × ι // q.1 < q.2},
          (#(univ.filter fun y : ι → ZMod (L * N) ↦ torusDist y x ≤ r) : ℝ) := by
        rw [sum_latticePlaquette_eq]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [sum_boole]
    _ ≤ ∑ _q : {q : ι × ι // q.1 < q.2},
          Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι := sum_le_sum fun _ _ ↦ hball
    _ = Fintype.card {q : ι × ι // q.1 < q.2} *
          (Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        have : (0 : ℝ) < 1 - Real.exp (-1) := by
          have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
          linarith
        gcongr

omit [NeZero L] [NeZero N] in
/-- The loops of the double-contour average have length at most `2 d L + 2 L`. -/
theorem length_blockLoopWord_le {m : ι → ℤ} (hm : m ∈ blockOffsets L) {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily m) (hΓ' : Γ' ∈ contourFamily m) (μ : ι) :
    (blockLoopWord L μ Γ Γ').length ≤ 2 * Fintype.card ι * L + 2 * L := by
  obtain ⟨o₁, ho₁, -, rfl⟩ := mem_contourFamily.1 hΓ
  obtain ⟨o₂, ho₂, -, rfl⟩ := mem_contourFamily.1 hΓ'
  have h1 := length_axialWord_le ho₁ (natAbs_le_of_mem_box (L := L) (mem_blockOffsets.1 hm))
  have h2 := length_axialWord_le ho₂ (natAbs_le_of_mem_box (L := L) (mem_blockOffsets.1 hm))
  simp only [blockLoopWord, List.length_append, FreeGroup.invRev_length, List.length_replicate]
  linarith

omit [NeZero N] in
/-- **The block average is the straight path up to the loops**: if every double-contour loop at
the centre has path sum at most `K`, the block average differs from the straight path by at most
`K`. -/
theorem abs_torusBlockAverage_sub_pathSum_le (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (c : LatticeLink (ι → ZMod N) ι) {K : ℝ}
    (hK : ∀ m ∈ blockOffsets L, ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      |pathSum (Pi.single · 1) A (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ')| ≤
        K) :
    |torusBlockAverage L N A c -
      pathSum (Pi.single · 1) A (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))|
        ≤ K := by
  rw [torusBlockAverage_apply, blockAverage, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ blockOffsets L, |((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ Γ ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
          ∑ Γ' ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
            pathSum (Pi.single · 1) A (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ')|
      ≤ ∑ m ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ _Γ ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
          ∑ _Γ' ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ * K := by
        refine sum_le_sum fun m hm ↦ ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Γ hΓ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Γ' hΓ' ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        exact hK m hm Γ hΓ Γ' hΓ'
    _ = K := by
        have hw := sum_blockAverage_weights (ι := ι) (NeZero.pos L)
        calc _ = (∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ *
              ∑ _Γ ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
                ∑ _Γ' ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ * (1 : ℝ)) * K := by
              simp only [sum_mul, mul_assoc, one_mul]
          _ = K := by rw [hw, one_mul]

/-- **The quantitative face field.** For a field `A` vanishing on the axial trees, on every link
`l` the difference between `A l` and the face field of its block average is at most
`2 R² curlMass A l.site (R + 2 + d L)`, `R = 2 d L + 2 L + 2`: the closed words comparing them
have length at most `R` and start within `d L` of `l.site`. -/
theorem abs_sub_faceField_le (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hτ : ∀ x l, torusAxialLink o x = some l → A l = 0) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    |A l - faceField L N (torusBlockAverage L N A) l| ≤
      2 * (2 * Fintype.card ι * L + 2 * L + 2 : ℝ) ^ 2 *
        curlMass (L * N) A l.site
          ((2 * Fintype.card ι * L + 2 * L + 2 : ℝ) + 2 + Fintype.card ι * L) := by
  obtain ⟨y, μ⟩ := l
  set d : ℝ := (Fintype.card ι : ℝ)
  set R : ℝ := 2 * d * L + 2 * L + 2 with hRdef
  set z := torusBlockIndex L N y
  set n := torusBlockOffset L N y
  set c := torusBlockCenter L N z
  set Φ := curlMass (L * N) A y (R + 2 + d * L)
  have hy : c + (fun ν ↦ (n ν : ZMod (L * N))) = y :=
    torusBlockCenter_torusBlockIndex_add_torusBlockOffset y
  have hbox : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ n ν ∧ n ν < L - (L / 2 : ℕ) := torusBlockOffset_mem_box y
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hΦ : 0 ≤ Φ := curlMass_nonneg A y _
  have hlen : ∀ (o' : List ι), o'.Nodup → ∀ m : ι → ℤ,
      (∀ ν, -((L / 2 : ℕ) : ℤ) ≤ m ν ∧ m ν < L - (L / 2 : ℕ)) →
        ((axialWord o' m).length : ℝ) ≤ d * L := fun o' ho'' m hm ↦ by
    simp only [d]
    exact_mod_cast length_axialWord_le ho'' (natAbs_le_of_mem_box hm)
  -- closed words from the centre, of length at most `R`
  have hcy : torusDist c y ≤ d * L := by
    rw [torusDist_comm, ← hy]
    refine (torusDist_add_intCast_le c n).trans ?_
    calc ∑ ν, ((n ν).natAbs : ℝ) ≤ ∑ _ν : ι, (L : ℝ) :=
          sum_le_sum fun ν _ ↦ by exact_mod_cast natAbs_le_of_mem_box hbox ν
      _ = d * L := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hcl : ∀ w : List (ι × Bool), pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 w = 0 →
      (w.length : ℝ) ≤ R → |pathSum (Pi.single · 1) A c w| ≤ R ^ 2 * Φ := fun w hw hl ↦ by
    refine (abs_pathSum_le_of_pathEnd_eq_zero A c hw).trans ?_
    have h2 : curlMass (L * N) A c (w.length + 2) ≤ Φ := curlMass_mono A hcy (by linarith)
    have h0 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    have h3 : (w.length : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hl 2
    have h4 := curlMass_nonneg (M := L * N) A c (w.length + 2)
    nlinarith
  have hendℤ (m : ι → ℤ) :
      pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 (axialWord o m) = m := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one, zero_add]
    rfl
  have hax : pathSum (Pi.single · 1) A c (axialWord o n) = 0 :=
    pathSum_torusAxial_eq_zero ho ho' hτ y
  have hendc : pathEnd (Pi.single · 1) c (axialWord o n) = y := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one, hy]
  have hw₁ : pathSum (Pi.single · 1) A c (axialWord o n ++ [(μ, true)]) = A ⟨y, μ⟩ := by
    rw [pathSum_append, hax, zero_add, hendc, pathSum_cons]
    simp
  have hw₁e : pathEnd (Pi.single · 1) c (axialWord o n ++ [(μ, true)]) = y + Pi.single μ 1 := by
    rw [pathEnd_append, hendc]
    simp [pathEnd, stepTarget]
  have hw₁ℤ : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 (axialWord o n ++ [(μ, true)]) =
      n + Pi.single μ 1 := by
    rw [pathEnd_append, hendℤ]
    simp [pathEnd, stepTarget]
  have hRL : d * L + 1 + d * L + L ≤ R := by rw [hRdef]; linarith
  rw [faceField_apply]
  by_cases hF : n μ = (L : ℤ) - (L / 2 : ℕ) - 1
  · -- a link across the face: compare with the straight path and with the block average
    rw [ite_eq_left hF]
    set n' : ι → ℤ := n + (1 - (L : ℤ)) • Pi.single μ 1
    have hbox' : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ n' ν ∧ n' ν < L - (L / 2 : ℕ) := fun ν ↦ by
      by_cases h : ν = μ
      · subst h; simp only [n', Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one]; have := hbox ν; omega
      · simp only [n', Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]
        exact hbox ν
    obtain ⟨h₁, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L)
      (z + Pi.single μ 1) hbox'
    set c' := torusBlockCenter L N (z + Pi.single μ 1)
    have hc' : c' = c + L • (Pi.single μ 1 : ι → ZMod (L * N)) := torusBlockCenter_add_single z μ
    have hsite : c' + (fun ν ↦ (n' ν : ZMod (L * N))) = y + Pi.single μ 1 := by
      rw [← hy, hc']
      ext ν
      by_cases h : ν = μ
      · subst h; simp [n']; ring
      · simp [n', Pi.single_eq_of_ne h]
    rw [hsite] at h₁ h₂
    have hax' : pathSum (Pi.single · 1) A c' (axialWord o n') = 0 := by
      have := pathSum_torusAxial_eq_zero ho ho' hτ (y + Pi.single μ 1)
      rwa [h₁, h₂] at this
    have hend' : pathEnd (Pi.single · 1) c' (axialWord o n') = y + Pi.single μ 1 := by
      rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one, hsite]
    have hendL : pathEnd (Pi.single · 1) c (List.replicate L (μ, true)) = c' := by
      rw [pathEnd_replicate, hc']
    set S := pathSum (Pi.single · 1) A c (List.replicate L (μ, true))
    set W := (axialWord o n ++ [(μ, true)]) ++ FreeGroup.invRev (axialWord o n') ++
      FreeGroup.invRev (List.replicate L (μ, true))
    have hW : pathSum (Pi.single · 1) A c W = A ⟨y, μ⟩ - S := by
      simp only [W]
      rw [pathSum_append, pathSum_append]
      rw [hw₁, hw₁e, ← hend', pathSum_invRev, hax', pathEnd_append, hw₁e, ← hend',
        pathEnd_invRev, ← hendL, pathSum_invRev]
      ring
    have hWℤ : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 W = 0 := by
      have e1 : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) ((L : ℤ) • Pi.single μ 1)
          (axialWord o n') = n + Pi.single μ 1 := by
        rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
        ext ν
        by_cases h : ν = μ
        · subst h; simp [n']; ring
        · simp [n', Pi.single_eq_of_ne h]
      have e2 : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 (List.replicate L (μ, true)) =
          (L : ℤ) • Pi.single μ 1 := by
        rw [pathEnd_replicate, zero_add, natCast_zsmul]
      simp only [W]
      rw [pathEnd_append, pathEnd_append, hw₁ℤ, ← e1, pathEnd_invRev, ← e2, pathEnd_invRev]
    have hWl : (W.length : ℝ) ≤ R := by
      simp only [W, List.length_append, FreeGroup.invRev_length, List.length_replicate,
        List.length_singleton]
      push_cast
      have := hlen o ho n hbox
      have := hlen o ho n' hbox'
      linarith
    have hA : |A ⟨y, μ⟩ - S| ≤ R ^ 2 * Φ := hW ▸ hcl W hWℤ hWl
    have hloop : ∀ m ∈ blockOffsets L, ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
        |pathSum (Pi.single · 1) A c (blockLoopWord L μ Γ Γ')| ≤ R ^ 2 * Φ :=
      fun m hm Γ hΓ Γ' hΓ' ↦ hcl _ (pathEnd_blockLoopWord hΓ hΓ' 0) (by
        have h1 : ((blockLoopWord L μ Γ Γ').length : ℝ) ≤ 2 * d * L + 2 * L := by
          have := length_blockLoopWord_le hm hΓ hΓ' μ
          simp only [d]
          exact_mod_cast this
        linarith)
    have hQ : |torusBlockAverage L N A ⟨torusBlockIndex L N y, μ⟩ - S| ≤ R ^ 2 * Φ :=
      abs_torusBlockAverage_sub_pathSum_le A ⟨torusBlockIndex L N y, μ⟩ hloop
    calc |A ⟨y, μ⟩ - torusBlockAverage L N A ⟨torusBlockIndex L N y, μ⟩|
        = |(A ⟨y, μ⟩ - S) - (torusBlockAverage L N A ⟨torusBlockIndex L N y, μ⟩ - S)| := by
          ring_nf
      _ ≤ |A ⟨y, μ⟩ - S| + |torusBlockAverage L N A ⟨torusBlockIndex L N y, μ⟩ - S| :=
          abs_sub _ _
      _ ≤ R ^ 2 * Φ + R ^ 2 * Φ := add_le_add hA hQ
      _ = 2 * R ^ 2 * Φ := by ring
  · -- a link inside the block: compare with the axial contour to its end
    rw [ite_eq_right hF]
    set n' : ι → ℤ := n + Pi.single μ 1
    have hbox' : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ n' ν ∧ n' ν < L - (L / 2 : ℕ) := fun ν ↦ by
      by_cases h : ν = μ
      · subst h; simp only [n', Pi.add_apply, Pi.single_eq_same]; have := hbox ν; omega
      · simp only [n', Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
        exact hbox ν
    obtain ⟨h₁, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z hbox'
    have hsite : c + (fun ν ↦ (n' ν : ZMod (L * N))) = y + Pi.single μ 1 := by
      rw [← hy]
      ext ν
      by_cases h : ν = μ
      · subst h; simp [n', add_assoc]
      · simp [n', Pi.single_eq_of_ne h]
    rw [hsite] at h₁ h₂
    have hax' : pathSum (Pi.single · 1) A c (axialWord o n') = 0 := by
      have := pathSum_torusAxial_eq_zero ho ho' hτ (y + Pi.single μ 1)
      rwa [h₁, h₂] at this
    have hend' : pathEnd (Pi.single · 1) c (axialWord o n') = y + Pi.single μ 1 := by
      rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one, hsite]
    set W := (axialWord o n ++ [(μ, true)]) ++ FreeGroup.invRev (axialWord o n')
    have hW : pathSum (Pi.single · 1) A c W = A ⟨y, μ⟩ := by
      simp only [W]
      rw [pathSum_append, hw₁, hw₁e, ← hend', pathSum_invRev, hax', neg_zero, add_zero]
    have hWℤ : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 W = 0 := by
      simp only [W]
      rw [pathEnd_append, hw₁ℤ]
      have e := pathEnd_invRev (e := fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 0 (axialWord o n')
      rwa [hendℤ n'] at e
    have hWl : (W.length : ℝ) ≤ R := by
      simp only [W, List.length_append, FreeGroup.invRev_length, List.length_singleton]
      push_cast
      have := hlen o ho n hbox
      have := hlen o ho n' hbox'
      linarith
    rw [sub_zero, ← hW]
    have := hcl W hWℤ hWl
    nlinarith [sq_nonneg R]

/-! ### Coercivity in axial gauge -/

variable (L) in
/-- The radius of the comparisons: `R + 2 + d L`, `R = 2 d L + 2 L + 2`. -/
noncomputable def axialRadius (d : ℕ) : ℝ := (2 * d * L + 2 * L + 2 : ℝ) + 2 + d * L

variable (L) in
/-- **The constant of the axial-gauge coercivity**: `8 R⁴ d³ V²`, with
`V = e^{axialRadius} (2 / (1 - e^{-1}))^d` the bound on the volumes of the balls of radius
`axialRadius`. -/
noncomputable def axialCurlConstant (d : ℕ) : ℝ :=
  8 * (2 * d * L + 2 * L + 2 : ℝ) ^ 4 * (d : ℝ) ^ 3 *
    (Real.exp (axialRadius L d) * (2 / (1 - Real.exp (-1))) ^ d) ^ 2

theorem sum_sq_faceField_le (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∑ l, faceField L N B l ^ 2 ≤ (L : ℝ) ^ Fintype.card ι * ∑ c, B c ^ 2 := by
  have h1 : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      faceField L N B l ^ 2 ≤ B ⟨torusBlockIndex L N l.site, l.dir⟩ ^ 2 := fun l ↦ by
    rw [faceField_apply]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  refine (sum_le_sum fun l _ ↦ h1 l).trans (le_of_eq ?_)
  rw [← LatticeLink.equivProd.symm.sum_comp, ← LatticeLink.equivProd.symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_sum_sum_torusBlockSite]
  simp only [LatticeLink.equivProd_symm_apply, torusBlockIndex_torusBlockSite, sum_const,
    card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, mul_sum]
  push_cast
  rfl

/-- **Coercivity in axial gauge, uniformly in the torus size**: a field `A` vanishing on the axial
trees has `‖A‖² ≤ C₁ ‖curl A‖² + 2 L ^ d ‖Q A‖²`, `C₁ = axialCurlConstant L d`. -/
theorem sum_sq_le_of_axial (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hτ : ∀ x l, torusAxialLink o x = some l → A l = 0) :
    ∑ l, A l ^ 2 ≤ axialCurlConstant L (Fintype.card ι) * ∑ p, curl (Pi.single · 1) A p ^ 2 +
      2 * (L : ℝ) ^ Fintype.card ι * ∑ c, torusBlockAverage L N A c ^ 2 := by
  set d := Fintype.card ι
  set r := axialRadius L d
  set V := Real.exp r * (2 / (1 - Real.exp (-1))) ^ d
  set R : ℝ := 2 * d * L + 2 * L + 2
  set F := faceField L N (torusBlockAverage L N A)
  have hV0 : 0 ≤ V := by
    have : (0 : ℝ) < 1 - Real.exp (-1) := by
      have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
      linarith
    positivity
  set P : (ι → ZMod (L * N)) → Finset (LatticePlaquette (ι → ZMod (L * N)) ι) :=
    fun x ↦ univ.filter fun p ↦ torusDist p.site x ≤ r
  have hP : ∀ x, (#(P x) : ℝ) ≤ (d : ℝ) ^ 2 * V := fun x ↦
    card_filter_torusDist_plaquette_le x r
  -- the number of links near a site
  have hlinks : ∀ x : ι → ZMod (L * N),
      (#(univ.filter fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ torusDist x l.site ≤ r) : ℝ) ≤
        d * V := fun x ↦ by
    calc (#(univ.filter fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ torusDist x l.site ≤ r) : ℝ)
        = ∑ l : LatticeLink (ι → ZMod (L * N)) ι,
            if torusDist x l.site ≤ r then (1 : ℝ) else 0 := by rw [sum_boole]
      _ = ∑ _μ : ι, (#(univ.filter fun y : ι → ZMod (L * N) ↦ torusDist x y ≤ r) : ℝ) := by
          rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
          refine sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.natCast_card_filter]
          rfl
      _ ≤ ∑ _μ : ι, V := sum_le_sum fun _ _ ↦ card_filter_torusDist_le x r
      _ = d * V := by rw [sum_const, card_univ, nsmul_eq_mul]
  -- the pointwise bound
  have hpt : ∀ l : LatticeLink (ι → ZMod (L * N)) ι, (A l - F l) ^ 2 ≤
      (2 * R ^ 2) ^ 2 * ((d : ℝ) ^ 2 * V) *
        ∑ p ∈ P l.site, curl (Pi.single · 1) A p ^ 2 := fun l ↦ by
    have h := abs_sub_faceField_le ho ho' hτ l
    have hcs : (∑ p ∈ P l.site, |curl (Pi.single · 1) A p|) ^ 2 ≤
        #(P l.site) * ∑ p ∈ P l.site, curl (Pi.single · 1) A p ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := P l.site)
        (f := fun p ↦ |curl (Pi.single · 1) A p|)
      simp only [sq_abs] at this
      exact this
    have hm := curlMass_nonneg (M := L * N) A l.site r
    have hR : 0 ≤ 2 * R ^ 2 := by positivity
    have hs0 : 0 ≤ ∑ p ∈ P l.site, curl (Pi.single · 1) A p ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (A l - F l) ^ 2 = |A l - F l| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * R ^ 2 * curlMass (L * N) A l.site r) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = (2 * R ^ 2) ^ 2 * curlMass (L * N) A l.site r ^ 2 := by ring
      _ ≤ (2 * R ^ 2) ^ 2 * (#(P l.site) * ∑ p ∈ P l.site, curl (Pi.single · 1) A p ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (2 * R ^ 2) ^ 2 * ((d : ℝ) ^ 2 * V * ∑ p ∈ P l.site, curl (Pi.single · 1) A p ^ 2) := by
          gcongr
          exact hP l.site
      _ = _ := by ring
  -- summing the pointwise bound
  have hsum : ∑ l : LatticeLink (ι → ZMod (L * N)) ι,
      ∑ p ∈ P l.site, curl (Pi.single · 1) A p ^ 2 ≤
        d * V * ∑ p, curl (Pi.single · 1) A p ^ 2 := by
    calc ∑ l : LatticeLink (ι → ZMod (L * N)) ι, ∑ p ∈ P l.site, curl (Pi.single · 1) A p ^ 2
        = ∑ p, curl (Pi.single · 1) A p ^ 2 *
            #(univ.filter fun l : LatticeLink (ι → ZMod (L * N)) ι ↦
              torusDist p.site l.site ≤ r) := by
          simp only [P, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← sum_boole, mul_sum]
          refine sum_congr rfl fun l _ ↦ ?_
          split_ifs <;> simp
      _ ≤ ∑ p, curl (Pi.single · 1) A p ^ 2 * (d * V) :=
          sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hlinks p.site) (sq_nonneg _)
      _ = d * V * ∑ p, curl (Pi.single · 1) A p ^ 2 := by rw [← sum_mul, mul_comm]
  have hF := sum_sq_faceField_le (L := L) (torusBlockAverage L N A)
  calc ∑ l, A l ^ 2 ≤ ∑ l, (2 * (A l - F l) ^ 2 + 2 * F l ^ 2) :=
        sum_le_sum fun l _ ↦ by nlinarith [sq_nonneg (A l - 2 * F l)]
    _ = 2 * ∑ l, (A l - F l) ^ 2 + 2 * ∑ l, F l ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * ∑ l : LatticeLink (ι → ZMod (L * N)) ι, (2 * R ^ 2) ^ 2 * ((d : ℝ) ^ 2 * V) *
          ∑ p ∈ P l.site, curl (Pi.single · 1) A p ^ 2 +
        2 * ((L : ℝ) ^ d * ∑ c, torusBlockAverage L N A c ^ 2) := by
        gcongr with l
        exact hpt l
    _ ≤ 2 * ((2 * R ^ 2) ^ 2 * ((d : ℝ) ^ 2 * V) *
          (d * V * ∑ p, curl (Pi.single · 1) A p ^ 2)) +
        2 * ((L : ℝ) ^ d * ∑ c, torusBlockAverage L N A c ^ 2) := by
        rw [← mul_sum]
        gcongr
    _ = axialCurlConstant L d * ∑ p, curl (Pi.single · 1) A p ^ 2 +
        2 * (L : ℝ) ^ d * ∑ c, torusBlockAverage L N A c ^ 2 := by
        simp only [axialCurlConstant, V, R, r]
        ring

omit [NeZero L] in
theorem axialCurlConstant_nonneg (d : ℕ) : 0 ≤ axialCurlConstant L d := by
  have : (0 : ℝ) < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith
  unfold axialCurlConstant
  positivity

/-- **The axial-gauge form is coercive, uniformly in the torus size**: with `D = curl ∘ E`,
`T = Q ∘ E`, `(C₁ + 2 L ^ d)⁻¹ ‖y‖² ≤ ⟨y, (Dᵀ D + Tᵀ T) y⟩`, `C₁ = axialCurlConstant L d`. -/
theorem mul_dotProduct_le_dotProduct_axialForm_mulVec (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (y : AxialLink L N o → ℝ) :
    (axialCurlConstant L (Fintype.card ι) + 2 * (L : ℝ) ^ Fintype.card ι)⁻¹ * (y ⬝ᵥ y) ≤
      y ⬝ᵥ (((curlMatrix ι (L * N) * axialExtendMatrix L N o)ᵀ *
          (curlMatrix ι (L * N) * axialExtendMatrix L N o) +
        (axialBlockAverage L N o)ᵀ * axialBlockAverage L N o) *ᵥ y) := by
  set A := axialExtend L N o y
  have hτ : ∀ x l, torusAxialLink o x = some l → A l = 0 := fun _ _ hl ↦
    axialExtend_of_torusAxialLink y hl
  have hyy : y ⬝ᵥ y = ∑ l, A l ^ 2 := by
    rw [dotProduct]
    have h1 : ∑ a : AxialLink L N o, y a * y a = ∑ a : AxialLink L N o, A a.1 ^ 2 :=
      sum_congr rfl fun a _ ↦ by simp only [A, axialExtend_apply_val, sq]
    rw [h1, ← sum_subtype (univ.filter fun l ↦ l ∉ treeLinks L N o) (by simp)
      (fun l ↦ A l ^ 2)]
    refine sum_filter_of_ne fun l _ hl ↦ ?_
    by_contra h
    exact hl (by simp [A, axialExtend, h])
  have hform : y ⬝ᵥ (((curlMatrix ι (L * N) * axialExtendMatrix L N o)ᵀ *
        (curlMatrix ι (L * N) * axialExtendMatrix L N o) +
      (axialBlockAverage L N o)ᵀ * axialBlockAverage L N o) *ᵥ y) =
      ∑ p, curl (Pi.single · 1) A p ^ 2 + ∑ c, torusBlockAverage L N A c ^ 2 := by
    have hq : ∀ {κ : Type _} [Fintype κ] (K : Matrix κ (AxialLink L N o) ℝ),
        y ⬝ᵥ ((Kᵀ * K) *ᵥ y) = (K *ᵥ y) ⬝ᵥ (K *ᵥ y) := fun K ↦ by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [add_mulVec, dotProduct_add, hq, hq, mul_axialExtendMatrix_mulVec, curlMatrix_mulVec,
      axialBlockAverage_mulVec]
    simp only [dotProduct, sq]
    rfl
  rw [hyy, hform]
  have h := sum_sq_le_of_axial (L := L) (N := N) ho ho' hτ
  have hC := axialCurlConstant_nonneg (L := L) (Fintype.card ι)
  have hL : (0 : ℝ) ≤ 2 * (L : ℝ) ^ Fintype.card ι := by positivity
  have hpos : 0 < axialCurlConstant L (Fintype.card ι) + 2 * (L : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := by
      have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
      positivity
    linarith
  rw [inv_mul_le_iff₀ hpos]
  have h1 : 0 ≤ ∑ p, curl (Pi.single · 1) A p ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ c, torusBlockAverage L N A c ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

end Face

end LatticeGauge.Abelian
