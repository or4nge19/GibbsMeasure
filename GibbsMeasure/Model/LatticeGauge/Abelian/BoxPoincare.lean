/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage
public import GibbsMeasure.Model.LatticeGauge.BoxCollarTree

/-!
# The axial slice of a box and its Poincaré inequality

Research note RS11 `solution.md` Definition 3.1, clause 5 (the axial slice `P₀` of the frame tree
`T₀` of the fixed-exterior box and its Poincaré inequality (3.1a)), for real fields on the links of
an integer box `a ≤ x ≤ b` of `ℤ^ι` and a frame family `tw` of the box rooted at `r` with words of
length at most `R` (`IsBoxPathFamily`).

**The abelian loop estimate** (`abs_pathSum_le_of_mem_integerBox`). If every plaquette with its
corners in the box has `|curl A| ≤ δ`, the path sum around a closed path of length `m` with its
vertices in the box is at most `m² δ`: rearranging a word of length `m` costs `m² δ`
(`abs_pathSum_sub_le_of_perm_of_abs_curl_le`, one curl per exchange of two steps), and the field
extended by `0` off the links of the box (`fieldBoxExtend`) has every curl a curl of the box or
`0`.

**The axial slice** (`axialSlice E`): the fields with values in `E` vanishing on the links of the
words, the range of the coordinate projection `axialSliceProj` (`P₀`, `‖P₀ A‖ ≤ ‖A‖` on every
link). On the slice the
frame potential vanishes, a link of the box is the path sum around the loop of its two words, and

* `abs_le_of_mem_axialSlice`: `|A l| ≤ (2 R + 1)² δ`;
* `sum_sq_le_of_mem_axialSlice` (the Poincaré inequality): `∑_S A² ≤ #S (2 R + 1)⁴ ∑_P (curl A)²`
  for real fields, and `sum_norm_sq_le_of_mem_axialSlice` for fields with values in a
  finite-dimensional real inner product space (the Lie-algebra-valued fields of (H), `linkCurl`),
  for every set `S` of links of the box and every set `P` of plaquettes containing those of the
  box. RS11 (3.1a) states `d D⁵` for its axial tree; the constant here is that of the loop
  estimate along the words.

**Gauge fixing** (for a frame tree, `IsBoxTree`). Every field is a gradient away from the slice
(`gradient_add_mem_axialSlice`, with the potential `-∑_{tw x} A`), and a gradient in the slice
vanishing at the root vanishes on the box (`eq_zero_of_gradient_mem_axialSlice`): the slice is a
complete gauge fixing of the linear gauge action, the abelian form of RS11 Lemma 3.3.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [LinearOrder ι]

/-! ### Rearranging the steps of a word -/

section Rearrange

variable {X : Type*} [AddCommGroup X] {e : ι → X} {A : LatticeLink X ι → ℝ} {δ : ℝ}

/-- **Exchanging two steps changes the path sum by at most one curl.** -/
theorem abs_pathSum_pair_sub_le_of_abs_curl_le (hA : ∀ p, |curl e A p| ≤ δ) (hδ : 0 ≤ δ)
    (x : X) (s t : ι × Bool) :
    |pathSum e A x [s, t] - pathSum e A x [t, s]| ≤ δ := by
  have key : ∀ (μ ν : ι) (h : μ < ν) (b c : Bool),
      |pathSum e A x [(μ, b), (ν, c)] - pathSum e A x [(ν, c), (μ, b)]| ≤ δ := by
    intro μ ν h b c
    obtain ⟨x', hx'⟩ : ∃ x', x' = x - (if b then 0 else e μ) - (if c then 0 else e ν) :=
      ⟨_, rfl⟩
    have hk : pathSum e A x [(μ, b), (ν, c)] - pathSum e A x [(ν, c), (μ, b)] =
        if b = c then curl e A ⟨x', μ, ν, h⟩ else -curl e A ⟨x', μ, ν, h⟩ := by
      subst hx'
      cases b <;> cases c <;>
        simp only [pathSum_cons, pathSum_nil, stepTarget, curl_apply, Bool.false_eq_true,
          ↓reduceIte, sub_zero, add_zero, Bool.true_eq_false] <;> abel_nf
    rw [hk]
    split_ifs
    · exact hA _
    · rw [abs_neg]
      exact hA _
  obtain ⟨μ, b⟩ := s
  obtain ⟨ν, c⟩ := t
  rcases lt_trichotomy μ ν with h | rfl | h
  · exact key μ ν h b c
  · cases b <;> cases c <;> simp [pathSum_cons, pathSum_nil, stepTarget, hδ]
  · rw [abs_sub_comm]
    exact key ν μ h c b

/-- **Moving one step past a word** of length `k` changes the path sum by at most `k δ`. -/
theorem abs_pathSum_cons_sub_append_le (hA : ∀ p, |curl e A p| ≤ δ) (hδ : 0 ≤ δ)
    (s : ι × Bool) (w : List (ι × Bool)) (x : X) :
    |pathSum e A x (s :: w) - pathSum e A x (w ++ [s])| ≤ w.length * δ := by
  induction w generalizing x with
  | nil => simp
  | cons t w ih =>
    have hend : pathEnd e x [s, t] = pathEnd e x [t, s] :=
      pathEnd_eq_of_perm (List.Perm.swap t s []) x
    have h₁ : pathSum e A x (s :: t :: w) - pathSum e A x (t :: s :: w) =
        pathSum e A x [s, t] - pathSum e A x [t, s] := by
      rw [show s :: t :: w = [s, t] ++ w from rfl, show t :: s :: w = [t, s] ++ w from rfl,
        pathSum_append, pathSum_append, hend]
      ring
    have h₂ : pathSum e A x (t :: s :: w) - pathSum e A x (t :: (w ++ [s])) =
        pathSum e A (stepTarget e x t) (s :: w) -
          pathSum e A (stepTarget e x t) (w ++ [s]) := by
      rw [pathSum_cons A x t (s :: w), pathSum_cons A x t (w ++ [s])]
      ring
    have hsplit : pathSum e A x (s :: t :: w) - pathSum e A x ((t :: w) ++ [s]) =
        (pathSum e A x [s, t] - pathSum e A x [t, s]) +
          (pathSum e A (stepTarget e x t) (s :: w) -
            pathSum e A (stepTarget e x t) (w ++ [s])) := by
      rw [List.cons_append]
      linarith
    rw [hsplit, List.length_cons]
    refine (abs_add_le _ _).trans ?_
    have h1 := abs_pathSum_pair_sub_le_of_abs_curl_le hA hδ x s t
    have h2 := ih (stepTarget e x t)
    push_cast
    linarith

/-- **Rearranging a word of length `k` changes the path sum by at most `k² δ`** (the abelian form
of `norm_pathHolonomy_sub_le_of_perm`). -/
theorem abs_pathSum_sub_le_of_perm_of_abs_curl_le (hA : ∀ p, |curl e A p| ≤ δ) (hδ : 0 ≤ δ)
    {w w' : List (ι × Bool)} (h : w.Perm w') (x : X) :
    |pathSum e A x w - pathSum e A x w'| ≤ (w.length : ℝ) ^ 2 * δ := by
  induction w generalizing x w' with
  | nil =>
    rw [List.nil_perm.1 h]
    simp
  | cons s u ih =>
    obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem (h.subset List.mem_cons_self)
    have hu : u.Perm (v₁ ++ v₂) := (h.trans List.perm_middle).cons_inv
    have hlen : v₁.length + v₂.length = u.length := by
      rw [← List.length_append, hu.length_eq]
    have hend : pathEnd e x (v₁ ++ [s]) = pathEnd e x (s :: v₁) :=
      pathEnd_eq_of_perm (List.perm_append_singleton s v₁) x
    have hsplit : pathSum e A x (v₁ ++ s :: v₂) - pathSum e A x (s :: u) =
        (pathSum e A x (v₁ ++ [s]) - pathSum e A x (s :: v₁)) +
        (pathSum e A (stepTarget e x s) (v₁ ++ v₂) - pathSum e A (stepTarget e x s) u) := by
      have e1 : v₁ ++ s :: v₂ = (v₁ ++ [s]) ++ v₂ := by simp
      have e2 : pathSum e A x (s :: (v₁ ++ v₂)) =
          pathSum e A x (s :: v₁) + pathSum e A (pathEnd e x (s :: v₁)) v₂ := by
        rw [← List.cons_append, pathSum_append]
      have e3 : pathSum e A x (s :: (v₁ ++ v₂)) - pathSum e A x (s :: u) =
          pathSum e A (stepTarget e x s) (v₁ ++ v₂) - pathSum e A (stepTarget e x s) u := by
        rw [pathSum_cons A x s (v₁ ++ v₂), pathSum_cons A x s u]
        ring
      rw [e1, pathSum_append, hend]
      linarith
    rw [abs_sub_comm, hsplit]
    have h1 := abs_pathSum_cons_sub_append_le hA hδ s v₁ x
    have h2 := ih hu (stepTarget e x s)
    have hv : (v₁.length : ℝ) ≤ u.length := by exact_mod_cast (by omega : v₁.length ≤ u.length)
    have hu0 : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
    rw [List.length_cons]
    calc |_ + _| ≤ |pathSum e A x (v₁ ++ [s]) - pathSum e A x (s :: v₁)| +
          |pathSum e A (stepTarget e x s) (v₁ ++ v₂) -
            pathSum e A (stepTarget e x s) u| := abs_add_le _ _
      _ ≤ v₁.length * δ + (u.length : ℝ) ^ 2 * δ := by
          rw [abs_sub_comm (pathSum e A x (v₁ ++ [s])),
            abs_sub_comm (pathSum e A (stepTarget e x s) (v₁ ++ v₂))]
          exact add_le_add h1 h2
      _ ≤ ((u.length + 1 : ℕ) : ℝ) ^ 2 * δ := by
          have a3 := mul_le_mul_of_nonneg_right hv hδ
          push_cast
          nlinarith [mul_nonneg hu0 hδ]

end Rearrange

/-! ### The loop estimate in a box -/

section Box

variable {a b : ι → ℤ}

/-- **The extension by `0` of a field from the links of the box**: a link along `μ` whose
`μ`-coordinate lies in `[a μ, b μ)` carries the field at the clamped site, the others `0`. -/
def fieldBoxExtend (a b : ι → ℤ) (A : LatticeLink (ι → ℤ) ι → ℝ) :
    LatticeLink (ι → ℤ) ι → ℝ :=
  fun l ↦ if a l.dir ≤ l.site l.dir ∧ l.site l.dir < b l.dir then A ⟨boxClamp a b l.site, l.dir⟩
    else 0

/-- **The extension agrees with the field on the links of the box.** -/
theorem fieldBoxExtend_of_mem (A : LatticeLink (ι → ℤ) ι → ℝ) {l : LatticeLink (ι → ℤ) ι}
    (hl : l.site ∈ integerBox a b) (hl' : l.site + Pi.single l.dir 1 ∈ integerBox a b) :
    fieldBoxExtend a b A l = A l := by
  have h1 := (hl' l.dir).2
  simp only [Pi.add_apply, Pi.single_eq_same] at h1
  have h : a l.dir ≤ l.site l.dir ∧ l.site l.dir < b l.dir := ⟨(hl l.dir).1, by omega⟩
  simp only [fieldBoxExtend, h, and_self, ↓reduceIte, boxClamp_of_mem hl]

/-- **The curls of the extension** are curls of plaquettes of the box or `0`. -/
theorem abs_curl_fieldBoxExtend_le (hab : a ≤ b) {A : LatticeLink (ι → ℤ) ι → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hA : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        |curl (Pi.single · 1) A p| ≤ δ)
    (p : LatticePlaquette (ι → ℤ) ι) :
    |curl (Pi.single · 1) (fieldBoxExtend a b A) p| ≤ δ := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  have hne : μ ≠ ν := hμν.ne
  have hμ' : (x + Pi.single ν (1 : ℤ) : ι → ℤ) μ = x μ := by simp [Pi.single_eq_of_ne hne]
  have hν' : (x + Pi.single μ (1 : ℤ) : ι → ℤ) ν = x ν := by
    simp [Pi.single_eq_of_ne hne.symm]
  simp only [curl_apply, fieldBoxExtend, hμ', hν']
  by_cases cμ : a μ ≤ x μ ∧ x μ < b μ
  · by_cases cν : a ν ≤ x ν ∧ x ν < b ν
    · simp only [cμ, cν, and_self, ↓reduceIte, boxClamp_add_single_of_lt cμ,
        boxClamp_add_single_of_lt cν]
      rw [← curl_apply (e := (Pi.single · 1)) A ⟨boxClamp a b x, μ, ν, hμν⟩]
      refine hA ⟨boxClamp a b x, μ, ν, hμν⟩ (boxClamp_mem hab x) fun κ ↦ ?_
      have hκ := hab κ
      by_cases h1 : κ = μ
      · subst h1
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, boxClamp]
        omega
      · by_cases h2 : κ = ν
        · subst h2
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1, boxClamp]
          omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero]
          exact boxClamp_mem hab x κ
    · simp only [cμ, cν, and_self, ↓reduceIte, boxClamp_add_single_of_not hab cν, add_zero,
        sub_self, abs_zero]
      exact hδ
  · simp only [cμ, ↓reduceIte, boxClamp_add_single_of_not hab cμ, zero_add, sub_zero]
    split_ifs <;> simp [hδ]

/-- **Along a path in the box the extension has the path sum of the field.** -/
theorem pathSum_fieldBoxExtend_of_mem (A : LatticeLink (ι → ℤ) ι → ℝ) {x : ι → ℤ}
    {w : List (ι × Bool)}
    (hw : ∀ k ≤ w.length, pathEnd (Pi.single · 1) x (w.take k) ∈ integerBox a b) :
    pathSum (Pi.single · 1) (fieldBoxExtend a b A) x w = pathSum (Pi.single · 1) A x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    have h0 : x ∈ integerBox a b := by simpa using hw 0 (Nat.zero_le _)
    have h1 : stepTarget (Pi.single · 1) x s ∈ integerBox a b := by
      simpa [pathEnd_cons] using hw 1 (by simp)
    rw [pathSum_cons, pathSum_cons, ih fun k hk ↦ by
      simpa [pathEnd_cons] using hw (k + 1) (by simpa using hk)]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [fieldBoxExtend_of_mem A h1 (by simpa using h0)]
    · simp only [stepTarget, ↓reduceIte] at h1 ⊢
      rw [fieldBoxExtend_of_mem A h0 h1]

/-- **The abelian loop estimate in a box** (RS11 Lemma 3.2 for real fields): if every plaquette
with its corners in the box has `|curl A| ≤ δ`, the path sum around a closed path of length `m`
with its vertices in the box is at most `m² δ`. -/
theorem abs_pathSum_le_of_mem_integerBox (hab : a ≤ b) {A : LatticeLink (ι → ℤ) ι → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hA : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        |curl (Pi.single · 1) A p| ≤ δ)
    {x : ι → ℤ} {w : List (ι × Bool)}
    (hw : ∀ k ≤ w.length, pathEnd (Pi.single · 1) x (w.take k) ∈ integerBox a b)
    (hclosed : pathEnd (Pi.single · 1) x w = x) :
    |pathSum (Pi.single · 1) A x w| ≤ (w.length : ℝ) ^ 2 * δ := by
  have hperm := perm_filter_append_invRev_of_pathEnd_eq hclosed
  have hzero : pathSum (Pi.single · 1) (fieldBoxExtend a b A) x
      (w.filter (·.2) ++ FreeGroup.invRev (w.filter (·.2))) = 0 := by
    rw [pathSum_append, pathSum_invRev, add_neg_cancel]
  have h := abs_pathSum_sub_le_of_perm_of_abs_curl_le (abs_curl_fieldBoxExtend_le hab hδ hA) hδ
    hperm x
  rwa [hzero, sub_zero, pathSum_fieldBoxExtend_of_mem A hw] at h

end Box

/-! ### The axial slice and its Poincaré inequality -/

section Slice

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

variable {a b r : ι → ℤ} {tw : (ι → ℤ) → List (ι × Bool)} {R : ℕ}

variable (a b r tw) in
/-- **The axial slice of a frame family** (RS11 Definition 3.1, clause 5): the fields with values
in `E` vanishing on the links traversed by the words of the sites of the box. -/
def axialSlice : Submodule ℝ (LatticeLink (ι → ℤ) ι → E) where
  carrier := {A | ∀ x ∈ integerBox a b, ∀ l ∈ pathLinks (Pi.single · 1) r (tw x), A l = 0}
  add_mem' hA hB x hx l hl := by simp [hA x hx l hl, hB x hx l hl]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c A hA x hx l hl := by simp [hA x hx l hl]

variable {E}

theorem mem_axialSlice {A : LatticeLink (ι → ℤ) ι → E} :
    A ∈ axialSlice E a b r tw ↔
      ∀ x ∈ integerBox a b, ∀ l ∈ pathLinks (Pi.single · 1) r (tw x), A l = 0 :=
  Iff.rfl

open Classical in
variable (E a b r tw) in
/-- **The axial projection** `P₀`: the coordinate projection onto the axial slice, setting the
field to `0` on the links of the words. -/
noncomputable def axialSliceProj :
    (LatticeLink (ι → ℤ) ι → E) →ₗ[ℝ] LatticeLink (ι → ℤ) ι → E where
  toFun A l := if ∃ x ∈ integerBox a b, l ∈ pathLinks (Pi.single · 1) r (tw x) then 0 else A l
  map_add' A B := by ext l; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c A := by
    ext l
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem axialSliceProj_mem (A : LatticeLink (ι → ℤ) ι → E) :
    axialSliceProj E a b r tw A ∈ axialSlice E a b r tw :=
  fun x hx l hl ↦ by
    simp only [axialSliceProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ite_eq_left ⟨x, hx, hl⟩]

theorem axialSliceProj_of_mem {A : LatticeLink (ι → ℤ) ι → E}
    (hA : A ∈ axialSlice E a b r tw) : axialSliceProj E a b r tw A = A := by
  ext l
  simp only [axialSliceProj, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · obtain ⟨x, hx, hl⟩ := h
    exact (hA x hx l hl).symm
  · rfl

/-- **The axial projection is a contraction on every link.** -/
theorem norm_axialSliceProj_apply_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : LatticeLink (ι → ℤ) ι → F) (l : LatticeLink (ι → ℤ) ι) :
    ‖axialSliceProj F a b r tw A l‖ ≤ ‖A l‖ := by
  simp only [axialSliceProj, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · simp
  · exact le_rfl

/-- **On the slice a link of the box is bounded by the curls of the box** (the abelian loop half
of RS11 Lemma 3.3): `|A l| ≤ (2 R + 1)² δ`. -/
theorem abs_le_of_mem_axialSlice (hab : a ≤ b) (hT : IsBoxPathFamily a b r tw R)
    {A : LatticeLink (ι → ℤ) ι → ℝ} (hA : A ∈ axialSlice ℝ a b r tw) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        |curl (Pi.single · 1) A p| ≤ δ)
    {l : LatticeLink (ι → ℤ) ι} (hl : l.site ∈ integerBox a b)
    (hl' : l.site + Pi.single l.dir 1 ∈ integerBox a b) :
    |A l| ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 2 * δ := by
  have h1 := hT.end_eq _ hl
  have h2 := hT.end_eq _ hl'
  have h3 : stepTarget (Pi.single · 1) l.site (l.dir, true) = l.site + Pi.single l.dir 1 := by
    simp [stepTarget]
  have h3' : pathEnd (Pi.single · 1) l.site [(l.dir, true)] = l.site + Pi.single l.dir 1 := h3
  have hclosed : pathEnd (Pi.single · 1) r
      (tw l.site ++ [(l.dir, true)] ++ FreeGroup.invRev (tw (l.site + Pi.single l.dir 1))) = r := by
    rw [pathEnd_append, pathEnd_append, h1, h3']
    have h5 := pathEnd_invRev (e := fun μ : ι ↦ (Pi.single μ (1 : ℤ) : ι → ℤ)) r
      (tw (l.site + Pi.single l.dir 1))
    rwa [h2] at h5
  have hlen : (tw l.site ++ [(l.dir, true)] ++
      FreeGroup.invRev (tw (l.site + Pi.single l.dir 1))).length ≤ 2 * R + 1 := by
    have := hT.length_le _ hl
    have := hT.length_le _ hl'
    simp only [List.length_append, List.length_singleton, FreeGroup.invRev_length]
    omega
  have hw := pathEnd_take_loop_mem (fun μ ↦ Pi.single μ (1 : ℤ)) h1 h2 h3 (hT.mem _ hl)
    (hT.mem _ hl')
  have hz : ∀ y ∈ integerBox a b, pathSum (Pi.single · 1) A r (tw y) = 0 := fun y hy ↦ by
    rw [pathSum_congr (B := 0) fun l hl ↦ hA y hy l hl, pathSum_zero]
  have hsum : pathSum (Pi.single · 1) A r
      (tw l.site ++ [(l.dir, true)] ++ FreeGroup.invRev (tw (l.site + Pi.single l.dir 1))) =
        A l := by
    have h4 := pathSum_invRev (e := fun μ : ι ↦ (Pi.single μ (1 : ℤ) : ι → ℤ)) A r
      (tw (l.site + Pi.single l.dir 1))
    rw [h2, hz _ hl', neg_zero] at h4
    rw [pathSum_append, pathSum_append, pathEnd_append, h1, h3', h4, hz _ hl]
    simp [pathSum_cons]
  have h := abs_pathSum_le_of_mem_integerBox hab hδ hc hw hclosed
  rw [hsum] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlen) 2

/-- **The Poincaré inequality of the axial slice** (RS11 (3.1a), with the constant of the loop
estimate along the words): for a set `S` of links of the box and a set `P` of plaquettes
containing those of the box, `∑_S A² ≤ #S (2 R + 1)⁴ ∑_P (curl A)²` on the slice. -/
theorem sum_sq_le_of_mem_axialSlice (hab : a ≤ b) (hT : IsBoxPathFamily a b r tw R)
    {A : LatticeLink (ι → ℤ) ι → ℝ} (hA : A ∈ axialSlice ℝ a b r tw)
    (S : Finset (LatticeLink (ι → ℤ) ι))
    (hS : ∀ l ∈ S, l.site ∈ integerBox a b ∧ l.site + Pi.single l.dir 1 ∈ integerBox a b)
    (P : Finset (LatticePlaquette (ι → ℤ) ι))
    (hP : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b → p ∈ P) :
    ∑ l ∈ S, A l ^ 2 ≤
      #S * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * ∑ p ∈ P, curl (Pi.single · 1) A p ^ 2 := by
  set Q := ∑ p ∈ P, curl (Pi.single · 1) A p ^ 2
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        |curl (Pi.single · 1) A p| ≤ √Q := fun p hp hp' ↦
    Real.abs_le_sqrt (single_le_sum (f := fun p ↦ curl (Pi.single · 1) A p ^ 2)
      (fun _ _ ↦ sq_nonneg _) (hP p hp hp'))
  have hl : ∀ l ∈ S, A l ^ 2 ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Q := fun l hlS ↦ by
    have h := abs_le_of_mem_axialSlice hab hT hA (Real.sqrt_nonneg Q) hc (hS l hlS).1
      (hS l hlS).2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hQ, ← pow_mul] at h2
    exact h2
  calc ∑ l ∈ S, A l ^ 2 ≤ ∑ _l ∈ S, ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Q := sum_le_sum hl
    _ = #S * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Q := by rw [sum_const, nsmul_eq_mul]; ring

/-! ### Vector-valued fields -/

/-- **The curl of a field with values in an additive group**:
`A(x, μ) + A(x + e μ, ν) - A(x + e ν, μ) - A(x, ν)` on the plaquette `(x; μ < ν)`. -/
noncomputable def linkCurl {F : Type*} [AddCommGroup F]
    (A : LatticeLink (ι → ℤ) ι → F) (p : LatticePlaquette (ι → ℤ) ι) : F :=
  LatticeGauge.curl (Pi.single · 1) A p

theorem linkCurl_apply {F : Type*} [AddCommGroup F]
    (A : LatticeLink (ι → ℤ) ι → F) (p : LatticePlaquette (ι → ℤ) ι) :
    linkCurl A p = A ⟨p.site, p.dir1⟩ + A ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
      A ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - A ⟨p.site, p.dir2⟩ :=
  LatticeGauge.curl_apply (Pi.single · 1) A p

open scoped RealInnerProductSpace in
/-- The curl of a coordinate of a field is the coordinate of its curl. -/
theorem curl_inner_eq_inner_linkCurl {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : F) (A : LatticeLink (ι → ℤ) ι → F) (p : LatticePlaquette (ι → ℤ) ι) :
    curl (Pi.single · 1) (fun l ↦ ⟪v, A l⟫) p = ⟪v, linkCurl A p⟫ := by
  simp only [curl_apply, linkCurl_apply, inner_add_right, inner_sub_right]

open scoped RealInnerProductSpace in
/-- **The Poincaré inequality of the axial slice for fields with values in a finite-dimensional
real inner product space** (the Lie-algebra-valued fields of RS11 (H), (3.1a)):
`∑_S ‖A‖² ≤ #S (2 R + 1)⁴ ∑_P ‖curl A‖²`, coordinatewise in an orthonormal basis. -/
theorem sum_norm_sq_le_of_mem_axialSlice {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hab : a ≤ b)
    (hT : IsBoxPathFamily a b r tw R) {A : LatticeLink (ι → ℤ) ι → F}
    (hA : A ∈ axialSlice F a b r tw) (S : Finset (LatticeLink (ι → ℤ) ι))
    (hS : ∀ l ∈ S, l.site ∈ integerBox a b ∧ l.site + Pi.single l.dir 1 ∈ integerBox a b)
    (P : Finset (LatticePlaquette (ι → ℤ) ι))
    (hP : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b → p ∈ P) :
    ∑ l ∈ S, ‖A l‖ ^ 2 ≤ #S * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * ∑ p ∈ P, ‖linkCurl A p‖ ^ 2 := by
  set B := stdOrthonormalBasis ℝ F
  have hnorm : ∀ v : F, ‖v‖ ^ 2 = ∑ i, ⟪B i, v⟫ ^ 2 := fun v ↦ by
    rw [← B.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    simp only [B.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i, (fun l ↦ ⟪B i, A l⟫) ∈ axialSlice ℝ a b r tw := fun i x hx l hl ↦ by
    simp only [hA x hx l hl, inner_zero_right]
  calc ∑ l ∈ S, ‖A l‖ ^ 2 = ∑ i, ∑ l ∈ S, ⟪B i, A l⟫ ^ 2 := by
        simp_rw [hnorm]
        exact sum_comm
    _ ≤ ∑ i, #S * ((2 * R + 1 : ℕ) : ℝ) ^ 4 *
          ∑ p ∈ P, curl (Pi.single · 1) (fun l ↦ ⟪B i, A l⟫) p ^ 2 :=
        sum_le_sum fun i _ ↦ sum_sq_le_of_mem_axialSlice hab hT (hcoord i) S hS P hP
    _ = #S * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * ∑ p ∈ P, ‖linkCurl A p‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp_rw [curl_inner_eq_inner_linkCurl, hnorm]

/-! ### Gauge fixing to the slice -/

/-- The path sum along one step is the field on its link, with the sign of the step. -/
theorem pathSum_singleton (A : LatticeLink (ι → ℤ) ι → ℝ) (x : ι → ℤ) (s : ι × Bool) :
    pathSum (Pi.single · 1) A x [s] =
      if s.2 then A (stepLink (Pi.single · 1) x s) else -A (stepLink (Pi.single · 1) x s) := by
  obtain ⟨μ, _ | _⟩ := s <;> simp [pathSum_cons, stepLink]

/-- **Every field is a gradient away from the slice of a frame tree**: with the potential
`χ y = -∑_{tw y} A`, `A + ∇χ` vanishes on the links of the words. -/
theorem gradient_add_mem_axialSlice (hT : IsBoxTree a b r tw R)
    (A : LatticeLink (ι → ℤ) ι → ℝ) :
    A + gradient (Pi.single · 1) (fun y ↦ -pathSum (Pi.single · 1) A r (tw y)) ∈
      axialSlice ℝ a b r tw := by
  intro x hx
  suffices key : ∀ j ≤ (tw x).length, ∀ l ∈ pathLinks (Pi.single · 1) r ((tw x).take j),
      (A + gradient (Pi.single · 1) (fun y ↦ -pathSum (Pi.single · 1) A r (tw y))) l = 0 by
    intro l hl
    exact key _ le_rfl l (by rwa [List.take_length])
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj l hl
    have hj' : j < (tw x).length := hj
    rw [List.take_succ_eq_append_getElem hj', pathLinks_append] at hl
    rcases List.mem_append.1 hl with hl | hl
    · exact ih hj'.le l hl
    simp only [pathLinks_cons, pathLinks_nil, List.mem_singleton] at hl
    subst hl
    set y := pathEnd (Pi.single · 1) r ((tw x).take j)
    set s := (tw x)[j]
    have hpre := hT.prefix_closed x hx j hj'.le
    have hpre' := hT.prefix_closed x hx (j + 1) hj
    rw [List.take_succ_eq_append_getElem hj', pathEnd_append] at hpre'
    have hzero : pathSum (Pi.single · 1)
        (A + gradient (Pi.single · 1) (fun y ↦ -pathSum (Pi.single · 1) A r (tw y))) y [s] =
          0 := by
      rw [pathSum_add, pathSum_gradient]
      have hend : pathEnd (Pi.single · 1) y [s] =
          pathEnd (Pi.single · 1) (pathEnd (Pi.single · 1) r ((tw x).take j)) [s] := rfl
      rw [hend, hpre', hpre, pathSum_append]
      ring
    rw [pathSum_singleton] at hzero
    split_ifs at hzero
    · exact hzero
    · exact neg_eq_zero.1 hzero

/-- **The slice fixes the gauge**: a gradient in the slice of a frame tree, vanishing at the
root, vanishes on the box. -/
theorem eq_zero_of_gradient_mem_axialSlice (hT : IsBoxPathFamily a b r tw R) {χ : (ι → ℤ) → ℝ}
    (hχ : gradient (Pi.single · 1) χ ∈ axialSlice ℝ a b r tw) (hr : χ r = 0) {x : ι → ℤ}
    (hx : x ∈ integerBox a b) : χ x = 0 := by
  have h := pathSum_gradient (e := fun μ : ι ↦ (Pi.single μ (1 : ℤ) : ι → ℤ)) χ r (tw x)
  rw [pathSum_congr (B := 0) fun l hl ↦ hχ x hx l hl, pathSum_zero, hT.end_eq x hx, hr,
    sub_zero] at h
  exact h.symm

end Slice

end LatticeGauge.Abelian
