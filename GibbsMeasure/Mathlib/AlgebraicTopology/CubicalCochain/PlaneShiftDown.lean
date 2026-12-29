/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.PlaneShift
import Mathlib.Tactic.Abel

/-!
# Removing a 1-cochain from a plane by a downward coexact correction

The mirror image of `CubicalCochain.planeShift`: the **downward plane shift**
`planeShiftDown e H μ₀ j δ` moves the spatial part of `δ` on the plane `H = j` to the plane
`H = j - 1`. If `δ` has no link `x → x + e μ₀` leaving the plane `j` upwards and zero divergence on
the plane `j` (a gauge invariant exponent with no charge on the plane and nothing above it), then
`δ + d* d u`, `u` the downward plane shift, vanishes on every link of the plane `j` and on the links
`x → x + e μ₀` entering it from the plane `j - 1` (`add_codiff_coboundary_planeShiftDown_eq_zero`).
This is the cancellation for the elimination of the highest plane in [LP1, §8.3], whose incoming
temporal exponent is `-d_s^* δ_j`; the correction lives on the planes `j - 2, j - 1, j`
(`codiff_coboundary_planeShiftDown_eq_zero`). For the upward shift, the correction has no
temporal component leaving the plane `j + 2` (`codiff_coboundary_planeShift_top_eq_zero`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3.
-/

@[expose] public section

open Finset CubicalCell

namespace CubicalCochain

variable {X ι R : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [CommRing R] {e : ι → X}

section PlaneShiftDown

variable {G : Type*} [AddCommGroupWithOne G] [DecidableEq G]

variable (e) in
/-- **The downward plane shift** of a 1-cochain `δ` for a height `H` and a normal direction `μ₀`:
the cochain on the spatial links of the plane `H = j - 1` whose value over `x` is the value of `δ`
on the spatial link over `x + e μ₀` in the plane `H = j`. -/
noncomputable def planeShiftDown (H : X → G) (μ₀ : ι) (j : G) (δ : CubicalCell X ι 1 → R) :
    CubicalCell X ι 1 → R := fun c ↦
  if H (linkEquiv.symm c).1 = j - 1 ∧ (linkEquiv.symm c).2 ≠ μ₀ then
    δ (linkEquiv ((linkEquiv.symm c).1 + e μ₀, (linkEquiv.symm c).2)) else 0

omit [Fintype ι] in
theorem planeShiftDown_apply (H : X → G) (μ₀ : ι) (j : G) (δ : CubicalCell X ι 1 → R) (x : X)
    (μ : ι) : planeShiftDown e H μ₀ j δ (linkEquiv (x, μ)) =
      if H x = j - 1 ∧ μ ≠ μ₀ then δ (linkEquiv (x + e μ₀, μ)) else 0 := by
  simp only [planeShiftDown, Equiv.symm_apply_apply]

variable {H : X →+ G} {μ₀ : ι} (hH0 : H (e μ₀) = 1) (hHs : ∀ μ, μ ≠ μ₀ → H (e μ) = 0)
  {j : G} {δ : CubicalCell X ι 1 → R}

include hHs in
/-- The divergence of the downward plane shift vanishes off the plane `H = j - 1`. -/
theorem codiff_planeShiftDown_eq_zero {y : X} (hy : H y ≠ j - 1) :
    codiff e 0 (planeShiftDown e H μ₀ j δ) (vertexEquiv y) = 0 := by
  rw [codiff_zero_apply]
  refine sum_eq_zero fun ν _ ↦ ?_
  rw [planeShiftDown_apply, planeShiftDown_apply]
  by_cases hν : ν = μ₀
  · simp [hν]
  · rw [map_sub, hHs ν hν, sub_zero]
    simp [hy]

include hH0 hHs in
/-- **The highest plane `j` is removed** ([LP1, §8.3]): if `δ` vanishes on the links
`x → x + e μ₀` leaving the plane `H = j` and has zero divergence on it, then `δ + d* d u`, `u` the
downward plane shift of `δ`, vanishes on every link of the plane `H = j` and on the links
`x → x + e μ₀` from the plane `H = j - 1`. -/
theorem add_codiff_coboundary_planeShiftDown_eq_zero (h2 : (2 : G) ≠ 0)
    (hδ : ∀ x, H x = j → δ (linkEquiv (x, μ₀)) = 0)
    (hdiv : ∀ x, H x = j → codiff e 0 δ (vertexEquiv x) = 0) {x : X} (μ : ι)
    (hx : H x = j ∨ H x = j - 1 ∧ μ = μ₀) :
    δ (linkEquiv (x, μ)) +
      codiff e 1 (coboundary e 1 (planeShiftDown e H μ₀ j δ)) (linkEquiv (x, μ)) = 0 := by
  have h1' : (1 : G) ≠ 0 := fun h ↦ h2 (by rw [← one_add_one_eq_two, h, add_zero])
  have hj1 : j ≠ j - 1 := fun h ↦ h1' (by
    calc (1 : G) = j - (j - 1) := by abel
      _ = 0 := by rw [← h, sub_self])
  have hj2 : j + 1 ≠ j - 1 := fun h ↦ h2 (by
    calc (2 : G) = (j + 1) - (j - 1) := by rw [← one_add_one_eq_two]; abel
      _ = 0 := by rw [h, sub_self])
  rw [codiff_coboundary_one, Pi.sub_apply, hodgeLaplacian_one_apply, coboundary_zero_apply]
  rcases hx with hx | ⟨hx, rfl⟩
  · rw [codiff_planeShiftDown_eq_zero (y := x) hHs (by rw [hx]; exact hj1)]
    by_cases hμ : μ = μ₀
    · subst hμ
      have hΔ : ∑ ν, (2 * planeShiftDown e H μ j δ (linkEquiv (x, μ)) -
          planeShiftDown e H μ j δ (linkEquiv (x + e ν, μ)) -
            planeShiftDown e H μ j δ (linkEquiv (x - e ν, μ))) = 0 :=
        sum_eq_zero fun ν _ ↦ by
          simp only [planeShiftDown_apply, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
            mul_zero, sub_zero]
      rw [hΔ, codiff_planeShiftDown_eq_zero (y := x + e μ) hHs
        (by rw [map_add, hx, hH0]; exact hj2), hδ x hx]
      ring
    · have hΔ : ∑ ν, (2 * planeShiftDown e H μ₀ j δ (linkEquiv (x, μ)) -
          planeShiftDown e H μ₀ j δ (linkEquiv (x + e ν, μ)) -
            planeShiftDown e H μ₀ j δ (linkEquiv (x - e ν, μ))) = -δ (linkEquiv (x, μ)) := by
        rw [Finset.sum_eq_single μ₀]
        · rw [planeShiftDown_apply, planeShiftDown_apply, planeShiftDown_apply, map_add, map_sub,
            hx, hH0, sub_add_cancel]
          simp only [hj1, hj2, hμ, ne_eq, not_false_eq_true, and_true, ↓reduceIte, mul_zero,
            zero_sub]
          ring
        · intro ν _ hν
          rw [planeShiftDown_apply, planeShiftDown_apply, planeShiftDown_apply, map_add, map_sub,
            hx, hHs ν hν, add_zero, sub_zero]
          simp only [hj1, false_and, ↓reduceIte, mul_zero, sub_zero]
        · simp
      have hx' : H (x + e μ) ≠ j - 1 := by rw [map_add, hHs μ hμ, add_zero, hx]; exact hj1
      rw [hΔ, codiff_planeShiftDown_eq_zero (y := x + e μ) hHs hx']
      ring
  · have hΔ : ∑ ν, (2 * planeShiftDown e H μ j δ (linkEquiv (x, μ)) -
        planeShiftDown e H μ j δ (linkEquiv (x + e ν, μ)) -
          planeShiftDown e H μ j δ (linkEquiv (x - e ν, μ))) = 0 :=
      sum_eq_zero fun ν _ ↦ by
        simp only [planeShiftDown_apply, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
          mul_zero, sub_zero]
    have hup : H (x + e μ) = j := by rw [map_add, hx, hH0, sub_add_cancel]
    have hdu : codiff e 0 (planeShiftDown e H μ j δ) (vertexEquiv x) = -δ (linkEquiv (x, μ)) := by
      have hc := hdiv (x + e μ) hup
      rw [codiff_zero_apply] at hc ⊢
      rw [← Finset.add_sum_erase _ _ (mem_univ μ)] at hc ⊢
      rw [add_sub_cancel_right, hδ (x + e μ) hup, sub_zero] at hc
      have hrest : ∑ ν ∈ univ.erase μ, (planeShiftDown e H μ j δ (linkEquiv (x - e ν, ν)) -
          planeShiftDown e H μ j δ (linkEquiv (x, ν))) =
          ∑ ν ∈ univ.erase μ, (δ (linkEquiv (x + e μ - e ν, ν)) -
            δ (linkEquiv (x + e μ, ν))) := by
        refine sum_congr rfl fun ν hν ↦ ?_
        have hνμ : ν ≠ μ := ne_of_mem_erase hν
        rw [planeShiftDown_apply, planeShiftDown_apply, map_sub, hx, hHs ν hνμ, sub_zero]
        simp only [hνμ, ne_eq, not_false_eq_true, ↓reduceIte, and_self]
        congr 3
        abel_nf
      rw [hrest]
      simp only [planeShiftDown_apply, ne_eq, not_true_eq_false, and_false, ↓reduceIte, sub_self,
        zero_add]
      linear_combination hc
    rw [hΔ, codiff_planeShiftDown_eq_zero (y := x + e μ) hHs (by rw [hup]; exact hj1), hdu]
    ring

include hH0 hHs in
/-- **The downward plane shift changes `δ + d*d u` only on the planes `j - 2`, `j - 1`, `j`.** -/
theorem codiff_coboundary_planeShiftDown_eq_zero {x : X} (h0 : H x ≠ j) (h1 : H x ≠ j - 1)
    (h2 : H x ≠ j - 2) (μ : ι) :
    codiff e 1 (coboundary e 1 (planeShiftDown e H μ₀ j δ)) (linkEquiv (x, μ)) = 0 := by
  rw [codiff_coboundary_one, Pi.sub_apply, hodgeLaplacian_one_apply, coboundary_zero_apply,
    codiff_planeShiftDown_eq_zero (y := x) hHs h1,
    codiff_planeShiftDown_eq_zero (y := x + e μ) hHs ?_, sub_zero, sub_zero]
  · refine sum_eq_zero fun ν _ ↦ ?_
    rw [planeShiftDown_apply, planeShiftDown_apply, planeShiftDown_apply, map_add, map_sub]
    have hp : H x + H (e ν) ≠ j - 1 := by
      by_cases hν : ν = μ₀
      · rw [hν, hH0]
        intro h
        exact h2 (by rw [← add_sub_cancel_right (H x) 1, h, sub_sub, one_add_one_eq_two])
      · rwa [hHs ν hν, add_zero]
    have hm : H x - H (e ν) ≠ j - 1 := by
      by_cases hν : ν = μ₀
      · rw [hν, hH0]
        intro h
        exact h0 (by rw [← sub_add_cancel (H x) 1, h, sub_add_cancel])
      · rwa [hHs ν hν, sub_zero]
    simp [h1, hp, hm]
  · rw [map_add]
    by_cases hμ : μ = μ₀
    · rw [hμ, hH0]
      intro h
      exact h2 (by rw [← add_sub_cancel_right (H x) 1, h, sub_sub, one_add_one_eq_two])
    · rwa [hHs μ hμ, add_zero]

end PlaneShiftDown

section PlaneShiftTop

variable {G : Type*} [AddCommGroupWithOne G] [DecidableEq G] {H : X →+ G} {μ₀ : ι}
  (hH0 : H (e μ₀) = 1) (hHs : ∀ μ, μ ≠ μ₀ → H (e μ) = 0) {j : G} {δ : CubicalCell X ι 1 → R}

include hH0 hHs in
/-- **The plane shift has no temporal correction leaving the plane `j + 2`**: `d*d u` vanishes on
the links `x → x + e μ₀` from the plane `H = j + 2`. -/
theorem codiff_coboundary_planeShift_top_eq_zero (h2 : (2 : G) ≠ 0) {x : X} (hx : H x = j + 2) :
    codiff e 1 (coboundary e 1 (planeShift e H μ₀ j δ)) (linkEquiv (x, μ₀)) = 0 := by
  have h1' : (1 : G) ≠ 0 := fun h ↦ h2 (by rw [← one_add_one_eq_two, h, add_zero])
  have hne1 : H x ≠ j + 1 := by
    rw [hx, ← one_add_one_eq_two]
    intro h
    exact h1' (add_eq_left.1 (add_left_cancel h))
  have hne2 : H (x + e μ₀) ≠ j + 1 := by
    rw [map_add, hx, hH0, add_assoc]
    intro h
    exact h2 (add_eq_right.1 (add_left_cancel h))
  rw [codiff_coboundary_one, Pi.sub_apply, hodgeLaplacian_one_apply, coboundary_zero_apply,
    codiff_planeShift_eq_zero (y := x) hHs hne1, codiff_planeShift_eq_zero (y := x + e μ₀) hHs hne2,
    sub_zero, sub_zero]
  refine sum_eq_zero fun ν _ ↦ ?_
  simp only [planeShift_apply, ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero,
    sub_zero]

end PlaneShiftTop


end CubicalCochain
