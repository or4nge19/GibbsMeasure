/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSum
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry

/-!
# The cubical symmetries of path sums and contour averages

A bijection `φ` of the sites with directions `σ` and signs `s`, cubical in the sense
`φ (x + e i) = φ x + s i e (σ i)`, moves links by `linkMap` and real link fields by
`fieldAct` (the field changes sign on the links whose edge is reversed). It moves the words of
lattice paths step by step (`stepMap`: the direction by `σ`, the orientation reversed where
`s = -1`).

* `pathSum_fieldAct_map`: the path sum of the moved field along the moved path from the moved
  site is the path sum.
* `map_axialWord`, `contourFamily_signedPerm`: the coordinate-order contours with offset `n` go to
  those with offset `r n` (`σ = r.right`, `s μ = r.left (σ μ)`).
* `contourSumₗ_fieldAct`: the contour average is invariant.

These are the facts behind the lattice covariance of the pair transports of [RN1, §2.1]
(`AbelianGauge.Extraction.pairTransport`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.1–2.2.
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge.Abelian

variable {X ι : Type*} [AddCommGroup X] (e : ι → X)

/-- **The moved step**: the direction `σ μ`, the orientation reversed where `s μ = -1`. -/
def stepMap (σ : Equiv.Perm ι) (s : ι → ℤˣ) (st : ι × Bool) : ι × Bool :=
  (σ st.1, if s st.1 = 1 then st.2 else !st.2)

theorem stepMap_injective (σ : Equiv.Perm ι) (s : ι → ℤˣ) :
    Function.Injective (stepMap σ s) := by
  rintro ⟨μ, b⟩ ⟨ν, c⟩ h
  simp only [stepMap, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain rfl := σ.injective h1
  by_cases hs : s μ = 1 <;> simp_all

/-- **The moved real link field**: `(φ A)(l) = s A(φ⁻¹ l)` on the moved links, the sign `s` of
the direction of `l` (an oriented field is antisymmetric under reversal). -/
def fieldAct (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ) (A : LatticeLink X ι → ℝ) :
    LatticeLink X ι → ℝ :=
  fun l ↦ ((s (σ.symm l.dir) : ℤ) : ℝ) * A ((linkMap e φ σ s).symm l)

variable {e}

/-- **One moved step**: the moved field read along the moved step from the moved site is the
field read along the step, and the step ends at the moved target. -/
theorem fieldAct_step {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (A : LatticeLink X ι → ℝ) (x : X)
    (st : ι × Bool) :
    ((if (stepMap σ s st).2 then fieldAct e φ σ s A ⟨φ x, (stepMap σ s st).1⟩
        else -fieldAct e φ σ s A ⟨φ x - e (stepMap σ s st).1, (stepMap σ s st).1⟩) =
      if st.2 then A ⟨x, st.1⟩ else -A ⟨x - e st.1, st.1⟩) ∧
      stepTarget e (φ x) (stepMap σ s st) = φ (stepTarget e x st) := by
  obtain ⟨μ, b⟩ := st
  have hback : φ (x - e μ) = φ x - (s μ : ℤ) • e (σ μ) := by
    have := hφ (x - e μ) μ
    rw [sub_add_cancel] at this
    rw [this]
    abel
  have hlm : ∀ y, linkMap e φ σ s ⟨y, μ⟩ = edgeLink e (φ y) (σ μ) (s μ) := fun y ↦ rfl
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or (s μ) with hs | hs <;> cases b
  · -- backward step, s = 1
    have h1 : (linkMap e φ σ s).symm ⟨φ x - e (σ μ), σ μ⟩ = ⟨x - e μ, μ⟩ := by
      rw [Equiv.symm_apply_eq, hlm]
      simp only [edgeLink, hs, ↓reduceIte, hback]
      simp
    simp [stepMap, fieldAct, hs, h1, stepTarget, hback]
  · -- forward step, s = 1
    have h1 : (linkMap e φ σ s).symm ⟨φ x, σ μ⟩ = ⟨x, μ⟩ := by
      rw [Equiv.symm_apply_eq, hlm]
      simp only [edgeLink, hs, ↓reduceIte]
    simp [stepMap, fieldAct, hs, h1, stepTarget, hφ]
  · -- backward step, s = -1
    have h1 : (linkMap e φ σ s).symm ⟨φ x, σ μ⟩ = ⟨x - e μ, μ⟩ := by
      rw [Equiv.symm_apply_eq, hlm]
      simp only [edgeLink, hs, hne, ↓reduceIte, hback]
      simp
    simp [stepMap, fieldAct, hs, h1, stepTarget, hback]
  · -- forward step, s = -1
    have h1 : (linkMap e φ σ s).symm ⟨φ x - e (σ μ), σ μ⟩ = ⟨x, μ⟩ := by
      rw [Equiv.symm_apply_eq, hlm]
      simp only [edgeLink, hs, hne, ↓reduceIte]
    simp only [stepMap, fieldAct, hs, hne, ↓reduceIte, Bool.not_true, h1, stepTarget, hφ]
    simp [sub_eq_add_neg, hs]

/-- **The path sum is invariant**: the path sum of the moved field along the moved word from the
moved site is the path sum of the field. -/
theorem pathSum_fieldAct_map {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (A : LatticeLink X ι → ℝ) (x : X)
    (w : List (ι × Bool)) :
    pathSum e (fieldAct e φ σ s A) (φ x) (w.map (stepMap σ s)) = pathSum e A x w := by
  induction w generalizing x with
  | nil => rfl
  | cons st w ih =>
    rw [List.map_cons, pathSum_cons, pathSum_cons, (fieldAct_step hφ A x st).1,
      (fieldAct_step hφ A x st).2, ih]

/-- **The moved axial words**: the axial word in the order `o` with offset `n` goes to the axial
word in the order `σ o` with offset `n'`, `n' (σ μ) = s μ n μ`. -/
theorem map_axialWord (σ : Equiv.Perm ι) (s : ι → ℤˣ) (o : List ι) (n : ι → ℤ) :
    (axialWord o n).map (stepMap σ s) =
      axialWord (o.map σ) fun ν ↦ (s (σ.symm ν) : ℤ) * n (σ.symm ν) := by
  simp only [axialWord, List.map_flatMap, List.flatMap_map, Equiv.symm_apply_apply,
    List.map_replicate]
  congr 1
  funext μ
  have habs : ((s μ : ℤ) * n μ).natAbs = (n μ).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_of_isUnit (Units.isUnit _), one_mul]
  rw [habs]
  rcases eq_or_ne (n μ) 0 with h0 | h0
  · simp [h0]
  congr 1
  simp only [stepMap, Prod.mk.injEq, true_and]
  rcases Int.units_eq_one_or (s μ) with hs | hs
  · simp [hs]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [hs, hne, ↓reduceIte, Units.val_neg, Units.val_one, neg_mul, one_mul,
      Left.nonneg_neg_iff]
    rcases lt_or_gt_of_ne h0 with h | h
    · simp [h.le, not_le.2 h]
    · simp [h.le, not_le.2 h]

variable [Fintype ι] [DecidableEq ι]

/-- **The moved contour family**: the coordinate-order contours with offset `n` go to those with
offset `n'`, `n' (σ μ) = s μ n μ`. -/
theorem contourFamily_signedPerm (σ : Equiv.Perm ι) (s : ι → ℤˣ) (n : ι → ℤ) :
    contourFamily (fun ν ↦ (s (σ.symm ν) : ℤ) * n (σ.symm ν)) =
      (contourFamily n).image (List.map (stepMap σ s)) := by
  ext w
  rw [mem_contourFamily, Finset.mem_image]
  constructor
  · rintro ⟨o', ho', ho'', rfl⟩
    refine ⟨axialWord (o'.map σ.symm) n, mem_contourFamily.2 ⟨_, ho'.map σ.symm.injective,
      fun μ ↦ List.mem_map.2 ⟨σ μ, ho'' _, by simp⟩, rfl⟩, ?_⟩
    rw [map_axialWord, List.map_map]
    simp
  · rintro ⟨w₀, hw₀, rfl⟩
    obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hw₀
    exact ⟨o.map σ, ho.map σ.injective, fun ν ↦ List.mem_map.2 ⟨σ.symm ν, ho' _, by simp⟩,
      (map_axialWord σ s o n).symm⟩

/-- **The contour average is invariant** under a cubical bijection: the average of the moved
field over the contours from the moved site with the moved offset is the average of the field. -/
theorem contourSumₗ_fieldAct {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) (A : LatticeLink X ι → ℝ) (x : X)
    (n : ι → ℤ) :
    contourSumₗ e (φ x) (fun ν ↦ (s (σ.symm ν) : ℤ) * n (σ.symm ν)) (fieldAct e φ σ s A) =
      contourSumₗ e x n A := by
  have hinj : Function.Injective (List.map (stepMap σ s)) :=
    List.map_injective_iff.2 (stepMap_injective σ s)
  rw [contourSumₗ_apply, contourSumₗ_apply, contourFamily_signedPerm,
    card_image_of_injective _ hinj, sum_image fun _ _ _ _ h ↦ hinj h]
  simp only [pathSum_fieldAct_map hφ]

end LatticeGauge.Abelian
