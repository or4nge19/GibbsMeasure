/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Pulling a gauge field back along a fold

A map of lattices that sends each unit step to a unit step, to the reverse of a unit step, or to a
point, pulls a gauge field back (`stepPullback`): a forward step reads the field on the image link,
a backward step its inverse, a collapsed step `1`. If the sign of a direction does not change along
the other directions, every square of the pull-back has the holonomy of a unit square of the target
(up to conjugation and orientation) or holonomy `1` (`squareHolonomy_stepPullback`, any group).

The fold of the torus `(ℤ/n)^ι` onto a rectangle `a + ∏_ν [0, q ν]`, `2 q ν < n` (`rectFold`,
signs `rectFoldSign`), is such a map, coordinate by coordinate a tent `t ↦ min t (2 q ν - t)`; it
is the identity on the rectangle. Hence:

* `plaquetteHolonomy_foldRect`: every plaquette of the folded field has holonomy `1` or a conjugate
  of an internal plaquette of the rectangle or of its inverse (any group);
* `exists_periodicExtension_norm_plaquette_le`: a unitary field whose internal plaquettes are
  within `δ` of `1` agrees on the internal links of the rectangle with a field of the whole torus
  ALL of whose plaquettes are within `δ` of `1` (in a C⋆-ring);
* witnesses: `plaquetteHolonomy_foldRect_witness` (the hypothesis at a nonempty rectangle),
  `exists_periodicExtension_norm_plaquette_le_witness` (the hypotheses at a curved field).

The clamp extension of a box (`boxExtend`, `torusBoxExtend`) uses the signs `{0, 1}` only; on a
torus it controls the plaquettes away from the seam only. The fold has no seam.
-/

@[expose] public section

namespace LatticeGauge

section StepPullback

variable {X Y ι G : Type*} [Group G]

/-- **The pullback of a gauge field along a map of lattices with signed steps.** Let
`Φ : X → Y` move each unit step `x → x + e ν` of `X` to `Φ x → Φ x + σ ν x • e' ν` of `Y`, with a
sign `σ ν x ∈ {1, -1, 0}` (a step forward, a step backward, or no step). The pulled-back field
carries on the link `⟨x, ν⟩` the transport of `U` along the image step: `U ⟨Φ x, ν⟩` for `σ = 1`,
`U ⟨Φ x - e' ν, ν⟩⁻¹` for `σ = -1` and `1` for `σ = 0`. Only the values of `σ` and `Φ` enter the
definition; the step condition is a hypothesis of the theorems. -/
def stepPullback [Sub Y] (e' : ι → Y) (Φ : X → Y) (σ : ι → X → SignType)
    (U : LatticeLink Y ι → G) : LatticeLink X ι → G :=
  fun l ↦ if σ l.dir l.site = 1 then U ⟨Φ l.site, l.dir⟩
    else if σ l.dir l.site = -1 then (U ⟨Φ l.site - e' l.dir, l.dir⟩)⁻¹ else 1

/-- On a forward step the pulled-back field is the field at the image link. -/
theorem stepPullback_of_eq_one [Sub Y] {e' : ι → Y} {Φ : X → Y} {σ : ι → X → SignType}
    (U : LatticeLink Y ι → G) {x : X} {ν : ι} (h : σ ν x = 1) :
    stepPullback e' Φ σ U ⟨x, ν⟩ = U ⟨Φ x, ν⟩ := by
  simp [stepPullback, h]

/-- On a backward step the pulled-back field is the inverse of the field at the image link. -/
theorem stepPullback_of_eq_neg_one [Sub Y] {e' : ι → Y} {Φ : X → Y} {σ : ι → X → SignType}
    (U : LatticeLink Y ι → G) {x : X} {ν : ι} (h : σ ν x = -1) :
    stepPullback e' Φ σ U ⟨x, ν⟩ = (U ⟨Φ x - e' ν, ν⟩)⁻¹ := by
  simp [stepPullback, h]

/-- On a collapsed step the pulled-back field is `1`. -/
theorem stepPullback_of_eq_zero [Sub Y] {e' : ι → Y} {Φ : X → Y} {σ : ι → X → SignType}
    (U : LatticeLink Y ι → G) {x : X} {ν : ι} (h : σ ν x = 0) :
    stepPullback e' Φ σ U ⟨x, ν⟩ = 1 := by
  simp [stepPullback, h]

variable [AddCommGroup X] [AddCommGroup Y]

/-- **The holonomy of a pulled-back field around a square, in every group** (the nine cases of
the signs). Let `Φ (x + e ν) = Φ x + σ ν x • e' ν`, and let the sign of a direction not change
along the other directions, `σ ν (x + e μ) = σ ν x` for `μ ≠ ν`. Then the holonomy of
`stepPullback e' Φ σ U` around the square at `x` spanned by `μ ≠ ν` is a conjugate of the
`(σ μ x σ ν x)`-th power of the holonomy of `U` around the square of `Y` at the lower corner
`Φ x - [σ μ x = -1] e' μ - [σ ν x = -1] e' ν` of the image square. If one sign is `0` the power
is `0` and the holonomy is `1`; otherwise it is the holonomy of a unit square of `Y` or its
inverse, as the two signs agree or differ (a change of base point along at most two links and a
reversal of the orientation). Proof: the image of the boundary is
`y, y + σ μ e' μ, y + σ μ e' μ + σ ν e' ν, y + σ ν e' ν` (the two parallel steps have the same
sign by the second hypothesis); in each of the nine cases the four transports are rotated
cyclically. -/
theorem squareHolonomy_stepPullback {e : ι → X} {e' : ι → Y} {Φ : X → Y}
    {σ : ι → X → SignType} (hΦ : ∀ x ν, Φ (x + e ν) = Φ x + (σ ν x : ℤ) • e' ν)
    (hσ : ∀ x μ ν, μ ≠ ν → σ ν (x + e μ) = σ ν x) (U : LatticeLink Y ι → G) (x : X)
    {μ ν : ι} (hμν : μ ≠ ν) :
    ∃ g : G, squareHolonomy e (stepPullback e' Φ σ U) x μ ν =
      g⁻¹ * squareHolonomy e' U (Φ x - (if σ μ x = -1 then e' μ else 0) -
        (if σ ν x = -1 then e' ν else 0)) μ ν ^ ((σ μ x : ℤ) * σ ν x) * g := by
  have hm := hΦ x μ
  have hn := hΦ x ν
  have sm : σ μ (x + e ν) = σ μ x := hσ x ν μ (Ne.symm hμν)
  have sn : σ ν (x + e μ) = σ ν x := hσ x μ ν hμν
  unfold squareHolonomy stepPullback
  simp only [hm, hn, sm, sn]
  generalize Φ x = y
  generalize σ μ x = a
  generalize σ ν x = b
  cases a <;> cases b <;>
    simp (config := { decide := true }) only [SignType.zero_eq_zero, SignType.neg_eq_neg_one,
      SignType.pos_eq_one, SignType.coe_zero, SignType.coe_one, SignType.coe_neg_one, zero_smul,
      one_smul, neg_smul, add_zero, sub_zero, mul_zero, mul_one, one_mul, zpow_zero, zpow_one,
      mul_neg, neg_neg, zpow_neg, ite_true, ite_false, inv_one]
  · exact ⟨1, by group⟩
  · exact ⟨1, by group⟩
  · exact ⟨1, by group⟩
  · exact ⟨1, by group⟩
  · exact ⟨U ⟨y - e' μ - e' ν, ν⟩ * U ⟨y - e' μ, μ⟩, by abel_nf; group⟩
  · exact ⟨U ⟨y - e' μ, μ⟩, by abel_nf; group⟩
  · exact ⟨1, by group⟩
  · exact ⟨U ⟨y - e' ν, ν⟩, by abel_nf; group⟩
  · exact ⟨1, by group⟩

end StepPullback

section RectFold

variable {ι : Type*} {n : ℕ}

/-- **The fold of the torus `(ℤ/n)^ι` onto a rectangle** with lowest corner `a` and sides
`q ν` (in links): coordinate `ν` of `x` is `a ν + f (t)`, `t = (x ν - a ν).val`, with the tent
`f t = min t (2 q ν - t)`, which goes up from `0` to `q ν` on `[0, q ν]`, back down to `0` on
`[q ν, 2 q ν]`, and stays at `0` up to `n - 1` (a step of the torus moves it by at most one in the
one coordinate it changes when `2 q ν < n`: `rectFold_add_single`). -/
def rectFold (a : ι → ZMod n) (q : ι → ℕ) (x : ι → ZMod n) : ι → ZMod n :=
  fun ν ↦ a ν + ((min (x ν - a ν).val (2 * q ν - (x ν - a ν).val) : ℕ) : ZMod n)

/-- **The step signs of the rectangle fold**: in direction `ν` at `x`, `1` on the way up
(`t < q ν`), `-1` on the way down (`q ν ≤ t < 2 q ν`) and `0` after (`t = (x ν - a ν).val`). -/
def rectFoldSign (a : ι → ZMod n) (q : ι → ℕ) (ν : ι) (x : ι → ZMod n) : SignType :=
  if (x ν - a ν).val < q ν then 1 else if (x ν - a ν).val < 2 * q ν then -1 else 0

/-- The step of the fold in direction `ν` is forward iff `t < q ν`. -/
theorem rectFoldSign_eq_one_iff {a : ι → ZMod n} {q : ι → ℕ} {ν : ι} {x : ι → ZMod n} :
    rectFoldSign a q ν x = 1 ↔ (x ν - a ν).val < q ν := by
  unfold rectFoldSign
  split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

/-- The step of the fold in direction `ν` is backward iff `q ν ≤ t < 2 q ν`. -/
theorem rectFoldSign_eq_neg_one_iff {a : ι → ZMod n} {q : ι → ℕ} {ν : ι} {x : ι → ZMod n} :
    rectFoldSign a q ν x = -1 ↔ q ν ≤ (x ν - a ν).val ∧ (x ν - a ν).val < 2 * q ν := by
  unfold rectFoldSign
  split_ifs with h1 h2
  · exact iff_of_false (by decide) (fun h ↦ by omega)
  · exact iff_of_true rfl ⟨by omega, h2⟩
  · exact iff_of_false (by decide) (fun h ↦ by omega)

/-- **The tent moves by its sign**: for `2 q < n` and `u : ZMod n`,
`f ((u + 1).val) = f (u.val) + s`, `f t = min t (2 q - t)`, `s = 1` for `u.val < q`, `-1` for
`q ≤ u.val < 2 q` and `0` otherwise, in `ZMod n`. Across the seam (`u.val = n - 1`) both values of
`f` are `0` since `n - 1 ≥ 2 q`. -/
theorem natCast_min_val_add_one {q : ℕ} (hq : 2 * q < n) (u : ZMod n) :
    ((min (u + 1).val (2 * q - (u + 1).val) : ℕ) : ZMod n) =
      ((min u.val (2 * q - u.val) : ℕ) : ZMod n) +
        (((if u.val < q then 1 else if u.val < 2 * q then -1 else 0 : SignType) : ℤ) :
          ZMod n) := by
  have hn : NeZero n := ⟨by omega⟩
  have ht := u.val_lt
  have h1 : (u + 1).val = if u.val + 1 < n then u.val + 1 else 0 := by
    have e : u + 1 = ((u.val + 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_succ, ZMod.natCast_zmod_val]
    rw [e, ZMod.val_natCast]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show u.val + 1 = n by omega, Nat.mod_self]
  rw [h1]
  have key : ((min (if u.val + 1 < n then u.val + 1 else 0)
      (2 * q - if u.val + 1 < n then u.val + 1 else 0) : ℕ) : ℤ) =
      ((min u.val (2 * q - u.val) : ℕ) : ℤ) +
        ((if u.val < q then 1 else if u.val < 2 * q then -1 else 0 : SignType) : ℤ) := by
    split_ifs <;> simp only [SignType.coe_one, SignType.coe_neg_one, SignType.coe_zero] <;> omega
  have e2 := congrArg (fun z : ℤ ↦ (z : ZMod n)) key
  simp only [Int.cast_add, Int.cast_natCast] at e2
  exact e2

/-- **A step of the torus is a signed step of the fold**: for `2 q ν < n` for every `ν`,
`rectFold a q (x + e μ) = rectFold a q x + σ μ x • e μ`, `σ = rectFoldSign a q`. -/
theorem rectFold_add_single [DecidableEq ι] {a : ι → ZMod n} {q : ι → ℕ}
    (hq : ∀ ν, 2 * q ν < n) (x : ι → ZMod n) (μ : ι) :
    rectFold a q (x + Pi.single μ 1) =
      rectFold a q x + ((rectFoldSign a q μ x : ℤ) • Pi.single μ 1) := by
  funext κ
  by_cases h : κ = μ
  · subst h
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one]
    simp only [rectFold, rectFoldSign, Pi.add_apply, Pi.single_eq_same]
    rw [show x κ + 1 - a κ = (x κ - a κ) + 1 by ring, natCast_min_val_add_one (hq κ), add_assoc]
  · simp [rectFold, Pi.single_eq_of_ne h]

/-- The sign of the fold in direction `ν` does not change along another direction. -/
theorem rectFoldSign_add_single_of_ne [DecidableEq ι] (a : ι → ZMod n) (q : ι → ℕ)
    (x : ι → ZMod n) {μ ν : ι} (h : μ ≠ ν) :
    rectFoldSign a q ν (x + Pi.single μ 1) = rectFoldSign a q ν x := by
  simp [rectFoldSign, Pi.single_eq_of_ne h.symm]

/-- **The fold is the identity on the rectangle**: at `a + j`, `j κ ≤ q κ`. -/
theorem rectFold_add_natCast {a : ι → ZMod n} {q : ι → ℕ} (hq : ∀ ν, 2 * q ν < n)
    {j : ι → ℕ} (hj : ∀ κ, j κ ≤ q κ) :
    rectFold a q (a + fun κ ↦ (j κ : ZMod n)) = a + fun κ ↦ (j κ : ZMod n) := by
  funext κ
  have hv : ((j κ : ZMod n)).val = j κ :=
    ZMod.val_natCast_of_lt (by have := hj κ; have := hq κ; omega)
  simp only [rectFold, Pi.add_apply, add_sub_cancel_left, hv]
  rw [min_eq_left (by have := hj κ; omega)]

/-- **The steps of the fold inside the rectangle are forward**: at `a + j` with
`j κ ≤ q κ` for every `κ` and `j ν < q ν`, the sign in direction `ν` is `1`. -/
theorem rectFoldSign_add_natCast {a : ι → ZMod n} {q : ι → ℕ} (hq : ∀ ν, 2 * q ν < n)
    {j : ι → ℕ} (hj : ∀ κ, j κ ≤ q κ) {ν : ι} (hjν : j ν < q ν) :
    rectFoldSign a q ν (a + fun κ ↦ (j κ : ZMod n)) = 1 := by
  have hv : ((j ν : ZMod n)).val = j ν :=
    ZMod.val_natCast_of_lt (by have := hj ν; have := hq ν; omega)
  rw [rectFoldSign_eq_one_iff, Pi.add_apply, add_sub_cancel_left, hv]
  exact hjν

/-- **The plaquettes of the folded field, in every group.** For `2 q ν < n` for every
`ν`, every plaquette of the pull-back `V` of a field `U` along the fold of the torus `(ℤ/n)^ι` onto
the rectangle `a + ∏_ν [0, q ν]` has holonomy `1`, or a conjugate of the holonomy of `U` around a
plaquette INTERNAL to the rectangle (its lowest corner `a + j` with `j κ ≤ q κ` for every `κ` and
`j < q` in its two directions, so that its four corners lie in the rectangle), or of its inverse.
No gauge and no bound on the curvature is used. Proof: `squareHolonomy_stepPullback` with the
signs of the fold (`rectFold_add_single`, `rectFoldSign_add_single_of_ne`); the lower corner of a
nondegenerate image square is internal because the tent takes values in `[0, q ν]` and a backward
step starts at a value at least `1`. -/
theorem plaquetteHolonomy_foldRect [LinearOrder ι] {G : Type*} [Group G] {a : ι → ZMod n}
    {q : ι → ℕ} (hq : ∀ ν, 2 * q ν < n) (U : LatticeLink (ι → ZMod n) ι → G)
    (p : LatticePlaquette (ι → ZMod n) ι) :
    plaquetteHolonomy (Pi.single · 1)
        (stepPullback (Pi.single · 1) (rectFold a q) (rectFoldSign a q) U) p = 1 ∨
      ∃ (j : ι → ℕ) (g : G), (∀ κ, j κ ≤ q κ) ∧ j p.dir1 < q p.dir1 ∧ j p.dir2 < q p.dir2 ∧
        (plaquetteHolonomy (Pi.single · 1)
            (stepPullback (Pi.single · 1) (rectFold a q) (rectFoldSign a q) U) p =
            g⁻¹ * plaquetteHolonomy (Pi.single · 1) U
              ⟨a + fun κ ↦ (j κ : ZMod n), p.dir1, p.dir2, p.dir1_lt_dir2⟩ * g ∨
          plaquetteHolonomy (Pi.single · 1)
            (stepPullback (Pi.single · 1) (rectFold a q) (rectFoldSign a q) U) p =
            g⁻¹ * (plaquetteHolonomy (Pi.single · 1) U
              ⟨a + fun κ ↦ (j κ : ZMod n), p.dir1, p.dir2, p.dir1_lt_dir2⟩)⁻¹ * g) := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  have hne : μ ≠ ν := hμν.ne
  obtain ⟨g, hg⟩ := squareHolonomy_stepPullback (e := fun κ ↦ (Pi.single κ (1 : ZMod n)))
    (e' := fun κ ↦ (Pi.single κ (1 : ZMod n))) (fun y κ ↦ rectFold_add_single hq y κ)
    (fun y _ _ h ↦ rectFoldSign_add_single_of_ne a q y h) U x hne
  simp only [plaquetteHolonomy]
  rw [hg]
  have key : ∀ s : SignType, s ≠ 0 → s = 1 ∨ s = -1 := by decide
  by_cases h0 : rectFoldSign a q μ x = 0 ∨ rectFoldSign a q ν x = 0
  · left
    rcases h0 with h | h <;> simp [h]
  · right
    obtain ⟨h1, h2⟩ := not_or.1 h0
    obtain ⟨d, hd⟩ : ∃ d : ι → ℕ, ∀ κ, d κ = if (κ = μ ∧ rectFoldSign a q μ x = -1) ∨
        (κ = ν ∧ rectFoldSign a q ν x = -1) then 1 else 0 := ⟨_, fun _ ↦ rfl⟩
    have hdle : ∀ κ, d κ ≤ min (x κ - a κ).val (2 * q κ - (x κ - a κ).val) := by
      intro κ
      rw [hd κ]
      split_ifs with h
      · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · have := rectFoldSign_eq_neg_one_iff.1 h
          omega
        · have := rectFoldSign_eq_neg_one_iff.1 h
          omega
      · exact Nat.zero_le _
    obtain ⟨j, hj⟩ : ∃ j : ι → ℕ, ∀ κ,
        j κ = min (x κ - a κ).val (2 * q κ - (x κ - a κ).val) - d κ := ⟨_, fun _ ↦ rfl⟩
    have hdμ : d μ = if rectFoldSign a q μ x = -1 then 1 else 0 := by
      rw [hd μ]
      simp [hne]
    have hdν : d ν = if rectFoldSign a q ν x = -1 then 1 else 0 := by
      rw [hd ν]
      simp [hne.symm]
    have hz : rectFold a q x - (if rectFoldSign a q μ x = -1 then Pi.single μ 1 else 0) -
        (if rectFoldSign a q ν x = -1 then Pi.single ν 1 else 0) =
        a + fun κ ↦ (j κ : ZMod n) := by
      funext κ
      have hsum :
          (if rectFoldSign a q μ x = -1 then Pi.single μ 1 else 0 : ι → ZMod n) κ +
            (if rectFoldSign a q ν x = -1 then Pi.single ν 1 else 0 : ι → ZMod n) κ =
          ((d κ : ℕ) : ZMod n) := by
        by_cases hκμ : κ = μ
        · rw [hκμ, hdμ]
          by_cases hs : rectFoldSign a q μ x = -1 <;> simp [hs, hne, ite_apply]
        · by_cases hκν : κ = ν
          · rw [hκν, hdν]
            by_cases hs : rectFoldSign a q ν x = -1 <;>
              simp [hs, hne.symm, ite_apply]
          · rw [hd κ]
            simp [hκμ, hκν, ite_apply]
      simp only [Pi.sub_apply, Pi.add_apply, rectFold, hj κ, Nat.cast_sub (hdle κ)]
      rw [← hsum]
      ring
    have hjq : ∀ κ, j κ ≤ q κ := fun κ ↦ by
      rw [hj κ]
      omega
    have hjμ : j μ < q μ := by
      rw [hj μ, hdμ]
      rcases key _ h1 with h | h
      · rw [ite_eq_right (by rw [h]; decide)]
        have := rectFoldSign_eq_one_iff.1 h
        omega
      · rw [ite_eq_left h]
        have := rectFoldSign_eq_neg_one_iff.1 h
        omega
    have hjν : j ν < q ν := by
      rw [hj ν, hdν]
      rcases key _ h2 with h | h
      · rw [ite_eq_right (by rw [h]; decide)]
        have := rectFoldSign_eq_one_iff.1 h
        omega
      · rw [ite_eq_left h]
        have := rectFoldSign_eq_neg_one_iff.1 h
        omega
    refine ⟨j, g, hjq, hjμ, hjν, ?_⟩
    rw [hz]
    rcases key _ h1 with h | h <;> rcases key _ h2 with h' | h' <;> simp [h, h']

/-- **Extension of a field from a rectangle to the whole torus with the same plaquette
bound.** Let `2 q ν < n` for every `ν` and let every plaquette of `U : LatticeLink (ι → ZMod n) ι
→ unitary A` internal to the rectangle `a + ∏_ν [0, q ν]` be within `δ ≥ 0` of `1`. Then some
field `V` has EVERY plaquette of the torus within `δ` of `1` and agrees with `U` on every link
internal to the rectangle (from `a + j`, `j κ ≤ q κ`, in a direction `ν` with `j ν < q ν`).
Proof: `V` is the pull-back of `U` along the fold (`plaquetteHolonomy_foldRect`); conjugation by a
unitary and inversion keep the distance of a unitary to `1`. Unlike the clamp extension
(`torusBoxExtend`), whose plaquettes are controlled only away from the seam of the torus, the
fold has no seam: across `t = n - 1` both values of the tent are `0`. -/
theorem exists_periodicExtension_norm_plaquette_le [LinearOrder ι] {A : Type*} [NormedRing A]
    [StarRing A] [CStarRing A]
    {a : ι → ZMod n} {q : ι → ℕ} (hq : ∀ ν, 2 * q ν < n) {δ : ℝ} (hδ : 0 ≤ δ)
    (U : LatticeLink (ι → ZMod n) ι → unitary A)
    (hU : ∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν), (∀ κ, j κ ≤ q κ) → j μ < q μ → j ν < q ν →
      ‖((plaquetteHolonomy (Pi.single · 1) U ⟨a + fun κ ↦ (j κ : ZMod n), μ, ν, h⟩ :
        unitary A) : A) - 1‖ ≤ δ) :
    ∃ V : LatticeLink (ι → ZMod n) ι → unitary A,
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ) ∧
      ∀ (j : ι → ℕ) (ν : ι), (∀ κ, j κ ≤ q κ) → j ν < q ν →
        V ⟨a + fun κ ↦ (j κ : ZMod n), ν⟩ = U ⟨a + fun κ ↦ (j κ : ZMod n), ν⟩ := by
  refine ⟨stepPullback (Pi.single · 1) (rectFold a q) (rectFoldSign a q) U, fun p ↦ ?_,
    fun j ν hj hjν ↦ ?_⟩
  · rcases plaquetteHolonomy_foldRect hq U p with h | ⟨j, g, hj, h1, h2, h | h⟩
    · rw [h]
      simpa using hδ
    · rw [h, CStarRing.norm_coe_unitary_inv_mul_mul_sub_one]
      exact hU j _ _ _ hj h1 h2
    · rw [h, CStarRing.norm_coe_unitary_inv_mul_mul_sub_one,
        CStarRing.norm_coe_unitary_inv_sub_one]
      exact hU j _ _ _ hj h1 h2
  · rw [stepPullback_of_eq_one U (rectFoldSign_add_natCast hq hj hjν),
      rectFold_add_natCast hq hj]

/-- **Witness of the hypothesis of `plaquetteHolonomy_foldRect`**: `2 q ν < n` holds at
`n = 3`, `q = 1` on `(ℤ/3)²` (the square `[0, 1]²` of the torus `(ℤ/3)²`).

Exercises: (i) premise satisfiability only, at a nonempty rectangle (`q = 1`). Not (ii), not (iii);
a curved field satisfying the hypotheses of the norm form is
`exists_periodicExtension_norm_plaquette_le_witness`. -/
theorem plaquetteHolonomy_foldRect_witness :
    ∀ ν : Fin 2, 2 * (fun _ ↦ 1 : Fin 2 → ℕ) ν < 3 := fun _ ↦ by norm_num

/-- **Joint witness of the hypotheses of `exists_periodicExtension_norm_plaquette_le`** on the
torus `(ℤ/3)²`, the rectangle `[0, 1]²` (`a = 0`, `q = 1`), `δ = 2` and the `unitary ℝ` field equal
to `-1` on the link `⟨0, 0⟩` and `1` elsewhere: `2 q < n`, `0 ≤ δ`, the internal plaquette bound
(every unitary is within `2` of `1`), and the internal plaquette at `0` has holonomy `≠ 1`.

Exercises: (i) premise satisfiability (all hypotheses jointly); (iii) the field is curved (the
curvature conjunct is the last one). Not (ii). -/
theorem exists_periodicExtension_norm_plaquette_le_witness :
    ∃ U : LatticeLink (Fin 2 → ZMod 3) (Fin 2) → unitary ℝ,
      (∀ ν : Fin 2, 2 * (fun _ ↦ 1 : Fin 2 → ℕ) ν < 3) ∧ (0 : ℝ) ≤ 2 ∧
      (∀ (j : Fin 2 → ℕ) (μ ν : Fin 2) (h : μ < ν), (∀ κ, j κ ≤ 1) → j μ < 1 → j ν < 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U ⟨0 + fun κ ↦ (j κ : ZMod 3), μ, ν, h⟩ :
          unitary ℝ) : ℝ) - 1‖ ≤ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 := by
  refine ⟨fun l ↦ if l = ⟨0, 0⟩ then -1 else 1, fun _ ↦ by norm_num, zero_le_two,
    fun j μ ν h _ _ _ ↦ ?_, ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [CStarRing.norm_coe_unitary, norm_one]
    norm_num
  · have h1 : (⟨Pi.single 0 1, 1⟩ : LatticeLink (Fin 2 → ZMod 3) (Fin 2)) ≠ ⟨0, 0⟩ := by
      decide
    have h2 : (⟨Pi.single 1 1, 0⟩ : LatticeLink (Fin 2 → ZMod 3) (Fin 2)) ≠ ⟨0, 0⟩ := by
      decide
    have h3 : (⟨0, 1⟩ : LatticeLink (Fin 2 → ZMod 3) (Fin 2)) ≠ ⟨0, 0⟩ := by decide
    intro h
    have e := congrArg (fun u : unitary ℝ ↦ (u : ℝ)) h
    simp only [plaquetteHolonomy, squareHolonomy, zero_add, h1, h2, h3, ite_true, ite_false,
      inv_one, mul_one] at e
    rw [Unitary.coe_neg, OneMemClass.coe_one] at e
    norm_num at e

end RectFold

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.stepPullback' depends on
axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepPullback

/-- info:
'LatticeGauge.stepPullback_of_eq_one' depends on
axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepPullback_of_eq_one

/-- info:
'LatticeGauge.stepPullback_of_eq_neg_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepPullback_of_eq_neg_one

/-- info:
'LatticeGauge.stepPullback_of_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepPullback_of_eq_zero

/-- info:
'LatticeGauge.squareHolonomy_stepPullback' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.squareHolonomy_stepPullback

/-- info:
'LatticeGauge.rectFold' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.rectFold

/-- info:
'LatticeGauge.rectFoldSign' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.rectFoldSign

/-- info:
'LatticeGauge.rectFoldSign_eq_one_iff' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.rectFoldSign_eq_one_iff

/-- info:
'LatticeGauge.rectFoldSign_eq_neg_one_iff' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.rectFoldSign_eq_neg_one_iff

/-- info:
'LatticeGauge.natCast_min_val_add_one' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.natCast_min_val_add_one

/-- info:
'LatticeGauge.rectFold_add_single' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.rectFold_add_single

/-- info:
'LatticeGauge.rectFoldSign_add_single_of_ne' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.rectFoldSign_add_single_of_ne

/-- info:
'LatticeGauge.rectFold_add_natCast' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.rectFold_add_natCast

/-- info:
'LatticeGauge.rectFoldSign_add_natCast' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.rectFoldSign_add_natCast

/-- info:
'LatticeGauge.plaquetteHolonomy_foldRect' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteHolonomy_foldRect

/-- info:
'LatticeGauge.exists_periodicExtension_norm_plaquette_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_periodicExtension_norm_plaquette_le

/-- info:
'LatticeGauge.plaquetteHolonomy_foldRect_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteHolonomy_foldRect_witness

/-- info:
'LatticeGauge.exists_periodicExtension_norm_plaquette_le_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_periodicExtension_norm_plaquette_le_witness

end LatticeGauge
