/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.AccumulatedDeterminant

/-!
# Analyticity and locality of the accumulated determinant activities

QED3.tex 31a47c5 l.17963–17969: "Then `𝔓_j(X, ·)` is analytic on `𝔛_j`, vanishes at zero, and
depends only on bonds meeting `X`. To see locality under reblocking, a bond meeting `X` has, after
division by `L`, an endpoint in `Y` whenever `X̄^L = LY`. Analyticity follows from `C_L ∈ 𝔛_j`."
At the family `Extraction.accumulatedDeterminant` (QED3.tex 31a47c5 eq:interacting-P-recursion):

* `Extraction.analyticOnNhd_accumulatedDeterminant`: if every `E_j^d(X, ·)` with `X ∈ 𝒳_j` is
  analytic on a set `𝔛_j` and every scaling `C ↦ C_L` is analytic on `𝔛_{j+1}` and maps it into
  `𝔛_j`, then every `𝔓_j(X, ·)` is analytic on `𝔛_j`.
* `Extraction.accumulatedDeterminant_congr_of_local`: if `E_j^d(X, ·)` depends only on the
  restriction to a relation `agree j X` ("the connections agree on the bonds meeting `X`") and the
  scaling carries agreement at `cls_j X` to agreement at `X` (the print's sentence on reblocking),
  then `𝔓_j(Y, ·)` depends only on that restriction.

Vanishing at zero is `Extraction.accumulatedDeterminant_apply_zero`. The analyticity, locality
and the reblocking sentence for the chamber activities `chamberDeterminantTerm` at the level family
are premises here; the bound eq:interacting-determinant-input (l.17951–17955) at the chamber
term, at real characters, is `exists_chargeCeiling_norm_chamberDeterminantTerm_le`.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace AbelianGauge.Extraction

variable {C A : ℕ → Type*} [∀ j, DecidableEq (C j)] [∀ j, NormedAddCommGroup (A j)]

/-- **The accumulated activities are analytic** (QED3.tex 31a47c5 l.17963–17964, l.17968–17969):
if every `E_j^d(X, ·)`, `X ∈ 𝒳_j`, is analytic on `𝔛_j` and every scaling `C ↦ C_L` is analytic on
`𝔛_{j+1}` with image in `𝔛_j`, then every `𝔓_j(X, ·)` is analytic on `𝔛_j`. -/
theorem analyticOnNhd_accumulatedDeterminant [∀ j, NormedSpace ℂ (A j)]
    (𝒳 : ∀ j, Finset (Finset (C j))) (cls : ∀ j, Finset (C j) → Finset (C (j + 1)))
    (scale : ∀ j, A (j + 1) → A j) (Ed : ∀ j, Finset (C j) → A j → ℂ) (𝔛 : ∀ j, Set (A j))
    (hEd : ∀ j, ∀ X ∈ 𝒳 j, AnalyticOnNhd ℂ (Ed j X) (𝔛 j))
    (hs : ∀ j, AnalyticOnNhd ℂ (scale j) (𝔛 (j + 1)))
    (hmaps : ∀ j, MapsTo (scale j) (𝔛 (j + 1)) (𝔛 j)) :
    ∀ j X, AnalyticOnNhd ℂ (accumulatedDeterminant 𝒳 cls scale Ed j X) (𝔛 j) := by
  intro j
  induction j with
  | zero => exact fun _ ↦ analyticOnNhd_const
  | succ j ih =>
    intro Y
    rw [accumulatedDeterminant_succ]
    exact Finset.analyticOnNhd_fun_sum _ fun X hX ↦
      ((ih X).comp (hs j) (hmaps j)).fun_add
        (((hEd j X (mem_filter.1 hX).1).comp (hs j) (hmaps j)).fun_sub analyticOnNhd_const)

/-- **The accumulated activities are local** (QED3.tex 31a47c5 l.17964–17967): if `E_j^d(X, ·)`
takes equal values at connections related by `agree j X` ("equal on the bonds meeting `X`") and
the scaling carries `agree (j + 1) (cls_j X)` to `agree j X` ("a bond meeting `X` has, after
division by `L`, an endpoint in `Y` whenever `X̄^L = LY`"), then `𝔓_j(Y, ·)` takes equal values at
connections related by `agree j Y`. -/
theorem accumulatedDeterminant_congr_of_local (𝒳 : ∀ j, Finset (Finset (C j)))
    (cls : ∀ j, Finset (C j) → Finset (C (j + 1))) (scale : ∀ j, A (j + 1) → A j)
    (Ed : ∀ j, Finset (C j) → A j → ℂ) (agree : ∀ j, Finset (C j) → A j → A j → Prop)
    (hEd : ∀ j X c c', agree j X c c' → Ed j X c = Ed j X c')
    (hscale : ∀ j X c c', agree (j + 1) (cls j X) c c' → agree j X (scale j c) (scale j c')) :
    ∀ j Y c c', agree j Y c c' →
      accumulatedDeterminant 𝒳 cls scale Ed j Y c =
        accumulatedDeterminant 𝒳 cls scale Ed j Y c' := by
  intro j
  induction j with
  | zero => exact fun _ _ _ _ ↦ rfl
  | succ j ih =>
    intro Y c c' h
    rw [accumulatedDeterminant_succ]
    refine sum_congr rfl fun X hX ↦ ?_
    have hX' : agree j X (scale j c) (scale j c') := by
      refine hscale j X c c' ?_
      rw [(mem_filter.1 hX).2]
      exact h
    rw [ih X _ _ hX']
    simp only [externalDeterminant]
    rw [hEd j X _ _ hX']

end AbelianGauge.Extraction
