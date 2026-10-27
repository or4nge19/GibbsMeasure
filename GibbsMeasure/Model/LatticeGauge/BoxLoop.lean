/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallField

/-!
# Closed loops in an integer box

A discrete non-abelian Stokes bound **localized to a box** (research note RS11 `solution.md`
Lemma 3.2, the cubical loop estimate of the fixed-exterior box): on `ℤ^ι`, if every plaquette with
its corners in the box `∏_μ [a μ, b μ]` is within `δ` of `1`, the transport around a closed path
of length `m` whose vertices stay in the box is within `m² δ` of `1`
(`norm_pathHolonomy_sub_one_le_of_mem_integerBox`).

The proof extends the field from the links of the box to all of `ℤ^ι` (`boxExtend`): a link
along `μ` whose `μ`-coordinate lies in `[a μ, b μ)` carries the field at the coordinatewise clamp
of its site (`boxClamp`), the other links carry `1`. Every plaquette of the extension is a
plaquette of the box or has holonomy `1` (`norm_plaquetteHolonomy_boxExtend_sub_one_le`), and the
extension agrees with the field on the links of the box (`boxExtend_of_mem`). A closed word is a
rearrangement of `v ++ v⁻¹` with `v` its forward steps
(`perm_filter_append_invRev_of_pathEnd_eq`), so the global bound
`norm_pathHolonomy_sub_le_of_perm` applies to the extension.

The box must be a box of `ℤ^ι`: on a torus a flat field can have a non-trivial holonomy around a
cycle.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [LinearOrder ι] [CStarAlgebra A]

section Box

/-- **The integer box** `∏_μ [a μ, b μ]`. -/
def integerBox (a b : ι → ℤ) : Set (ι → ℤ) :=
  {x | ∀ μ, a μ ≤ x μ ∧ x μ ≤ b μ}

/-- **The coordinatewise clamp** of `ℤ^ι` onto the box. -/
def boxClamp (a b : ι → ℤ) (x : ι → ℤ) : ι → ℤ :=
  fun μ ↦ max (a μ) (min (b μ) (x μ))

/-- **The extension of a field from the links of the box**: a link along `μ` whose `μ`-coordinate
lies in `[a μ, b μ)` carries the field at the clamped site, the others carry `1`. -/
def boxExtend (a b : ι → ℤ) (U : LatticeLink (ι → ℤ) ι → unitary A) :
    LatticeLink (ι → ℤ) ι → unitary A :=
  fun l ↦ if a l.dir ≤ l.site l.dir ∧ l.site l.dir < b l.dir then U ⟨boxClamp a b l.site, l.dir⟩
    else 1

variable {a b : ι → ℤ}

omit [LinearOrder ι] in
theorem boxClamp_of_mem {x : ι → ℤ} (hx : x ∈ integerBox a b) : boxClamp a b x = x := by
  funext μ
  simp [boxClamp, (hx μ).1, (hx μ).2]

omit [LinearOrder ι] in
theorem boxClamp_mem (hab : a ≤ b) (x : ι → ℤ) : boxClamp a b x ∈ integerBox a b := fun μ ↦
  ⟨le_max_left _ _, max_le (hab μ) (min_le_left _ _)⟩

theorem boxClamp_add_single_of_lt {x : ι → ℤ} {μ : ι} (h : a μ ≤ x μ ∧ x μ < b μ) :
    boxClamp a b (x + Pi.single μ 1) = boxClamp a b x + Pi.single μ 1 := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [boxClamp, Pi.add_apply, Pi.single_eq_same]
    rw [min_eq_right (by omega), min_eq_right (by omega), max_eq_right (by omega),
      max_eq_right (by omega)]
  · simp [boxClamp, Pi.single_eq_of_ne hν]

theorem boxClamp_add_single_of_not (hab : a ≤ b) {x : ι → ℤ} {μ : ι}
    (h : ¬(a μ ≤ x μ ∧ x μ < b μ)) : boxClamp a b (x + Pi.single μ 1) = boxClamp a b x := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    have hb := hab ν
    simp only [boxClamp, Pi.add_apply, Pi.single_eq_same]
    rcases not_and_or.1 h with h | h <;> push Not at h <;> omega
  · simp [boxClamp, Pi.single_eq_of_ne hν]

/-- **The extension agrees with the field on the links of the box.** -/
theorem boxExtend_of_mem (U : LatticeLink (ι → ℤ) ι → unitary A) {l : LatticeLink (ι → ℤ) ι}
    (hl : l.site ∈ integerBox a b) (hl' : l.site + Pi.single l.dir 1 ∈ integerBox a b) :
    boxExtend a b U l = U l := by
  have h1 := (hl' l.dir).2
  simp only [Pi.add_apply, Pi.single_eq_same] at h1
  have h : a l.dir ≤ l.site l.dir ∧ l.site l.dir < b l.dir := ⟨(hl l.dir).1, by omega⟩
  simp only [boxExtend, h, and_self, ↓reduceIte, boxClamp_of_mem hl]

/-- **The plaquettes of the extension** are plaquettes of the box or have holonomy `1`. -/
theorem norm_plaquetteHolonomy_boxExtend_sub_one_le (hab : a ≤ b)
    {U : LatticeLink (ι → ℤ) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (p : LatticePlaquette (ι → ℤ) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (boxExtend a b U) p : unitary A) : A) - 1‖ ≤ δ := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  have hne : μ ≠ ν := hμν.ne
  have hμ' : (x + Pi.single ν (1 : ℤ) : ι → ℤ) μ = x μ := by simp [Pi.single_eq_of_ne hne]
  have hν' : (x + Pi.single μ (1 : ℤ) : ι → ℤ) ν = x ν := by
    simp [Pi.single_eq_of_ne hne.symm]
  simp only [plaquetteHolonomy, squareHolonomy, boxExtend, hμ', hν']
  by_cases cμ : a μ ≤ x μ ∧ x μ < b μ
  · by_cases cν : a ν ≤ x ν ∧ x ν < b ν
    · simp only [cμ, cν, and_self, ↓reduceIte, boxClamp_add_single_of_lt cμ,
        boxClamp_add_single_of_lt cν]
      refine hU ⟨boxClamp a b x, μ, ν, hμν⟩ (boxClamp_mem hab x) fun κ ↦ ?_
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
    · simp only [cμ, cν, and_self, ↓reduceIte, boxClamp_add_single_of_not hab cν,
        mul_one, inv_one, mul_inv_cancel, OneMemClass.coe_one, sub_self, norm_zero]
      exact hδ
  · simp only [cμ, ↓reduceIte, boxClamp_add_single_of_not hab cμ, one_mul, inv_one, mul_one,
      mul_inv_cancel, OneMemClass.coe_one, sub_self, norm_zero]
    exact hδ

variable (U : LatticeLink (ι → ℤ) ι → unitary A)

/-- **Along a path in the box the extension has the transport of the field.** -/
theorem pathHolonomy_boxExtend_of_mem {x : ι → ℤ} {w : List (ι × Bool)}
    (hw : ∀ k ≤ w.length, pathEnd (Pi.single · 1) x (w.take k) ∈ integerBox a b) :
    pathHolonomy (Pi.single · 1) (boxExtend a b U) x w = pathHolonomy (Pi.single · 1) U x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    have h0 : x ∈ integerBox a b := by simpa using hw 0 (Nat.zero_le _)
    have h1 : stepTarget (Pi.single · 1) x s ∈ integerBox a b := by
      simpa [pathEnd_cons] using hw 1 (by simp)
    rw [pathHolonomy_cons, pathHolonomy_cons, ih fun k hk ↦ by
      simpa [pathEnd_cons] using hw (k + 1) (by simpa using hk)]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [stepTransport, Bool.false_eq_true, ↓reduceIte]
      rw [boxExtend_of_mem U h1 (by simpa using h0)]
    · simp only [stepTarget, ↓reduceIte] at h1
      simp only [stepTransport, ↓reduceIte]
      rw [boxExtend_of_mem U h0 h1]

end Box

/-! ### Closed words -/

section Closed

/-- The `μ`-coordinate of the displacement of a word is the number of its forward minus the
number of its backward steps along `μ`. -/
theorem sum_map_step_apply (w : List (ι × Bool)) (μ : ι) :
    (w.map fun s ↦ if s.2 then (Pi.single s.1 1 : ι → ℤ) else -Pi.single s.1 1).sum μ =
      (w.count (μ, true) : ℤ) - w.count (μ, false) := by
  induction w with
  | nil => simp
  | cons s w ih =>
    obtain ⟨ν, β⟩ := s
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons, List.count_cons]
    by_cases hν : ν = μ
    · subst hν
      cases β <;> simp <;> ring
    · have h1 : ((ν, β) == (μ, true)) = false := by simp [hν]
      have h2 : ((ν, β) == (μ, false)) = false := by simp [hν]
      cases β <;> simp [Pi.single_eq_of_ne' hν, h1, h2]

/-- **A closed word is a rearrangement of `v ++ v⁻¹`**, `v` its forward steps. -/
theorem perm_filter_append_invRev_of_pathEnd_eq {x : ι → ℤ} {w : List (ι × Bool)}
    (hw : pathEnd (Pi.single · 1) x w = x) :
    w.Perm (w.filter (·.2) ++ FreeGroup.invRev (w.filter (·.2))) := by
  have hsum : ∀ μ, w.count (μ, true) = w.count (μ, false) := by
    intro μ
    have h := congrFun (pathEnd_eq_add_sum (e := fun ν ↦ Pi.single ν (1 : ℤ)) x w) μ
    rw [hw, Pi.add_apply, sum_map_step_apply] at h
    omega
  refine List.perm_iff_count.2 fun ⟨μ, β⟩ ↦ ?_
  have hf : Function.Injective fun p : ι × Bool ↦ (p.1, !p.2) := fun p q h ↦ by
    simp only [Prod.mk.injEq, Bool.not_inj_iff] at h
    exact Prod.ext h.1 h.2
  have hinv : (FreeGroup.invRev (w.filter (·.2))).count (μ, β) =
      (w.filter (·.2)).count (μ, !β) := by
    rw [FreeGroup.invRev, List.count_reverse]
    have h := List.count_map_of_injective (w.filter (·.2)) _ hf (μ, !β)
    simp only [Bool.not_not] at h
    exact h
  have hfalse : (w.filter (·.2)).count (μ, false) = 0 :=
    List.count_eq_zero.2 fun h ↦ by simp at h
  have htrue : (w.filter (·.2)).count (μ, true) = w.count (μ, true) :=
    List.count_filter (by rfl)
  rw [List.count_append, hinv]
  rcases β with _ | _
  · rw [hfalse, Bool.not_false, htrue, hsum μ, zero_add]
  · rw [htrue, Bool.not_true, hfalse, add_zero]

end Closed

/-! ### The loop estimate -/

variable {a b : ι → ℤ}

/-- **The cubical loop estimate** (RS11 `solution.md` Lemma 3.2, with the constant `m²` of
`norm_pathHolonomy_sub_le_of_perm`): if every plaquette with its corners in the box is within `δ`
of `1`, the transport around a closed path of length `m` with its vertices in the box is within
`m² δ` of `1`. -/
theorem norm_pathHolonomy_sub_one_le_of_mem_integerBox (hab : a ≤ b)
    {U : LatticeLink (ι → ℤ) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    {x : ι → ℤ} {w : List (ι × Bool)}
    (hw : ∀ k ≤ w.length, pathEnd (Pi.single · 1) x (w.take k) ∈ integerBox a b)
    (hclosed : pathEnd (Pi.single · 1) x w = x) :
    ‖((pathHolonomy (Pi.single · 1) U x w : unitary A) : A) - 1‖ ≤ w.length ^ 2 * δ := by
  set v := w.filter (·.2)
  have hperm := perm_filter_append_invRev_of_pathEnd_eq hclosed
  have hone : pathHolonomy (Pi.single · 1) (boxExtend a b U) x (v ++ FreeGroup.invRev v) = 1 := by
    rw [pathHolonomy_append_invRev _ rfl, mul_inv_cancel]
  have h := norm_pathHolonomy_sub_le_of_perm (e := fun μ ↦ Pi.single μ (1 : ℤ))
    (norm_plaquetteHolonomy_boxExtend_sub_one_le hab hδ hU) hδ hperm x
  rw [hone, pathHolonomy_boxExtend_of_mem U hw] at h
  simpa using h

end LatticeGauge
