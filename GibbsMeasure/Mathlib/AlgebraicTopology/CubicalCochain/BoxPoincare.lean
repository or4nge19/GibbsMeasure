/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Poincare

/-!
# The Poincaré lemma on a box of `ℤᵈ`

The box `∏ᵢ [aᵢ, bᵢ]` of `ℤᵈ` contains the cells `x + [0,1]^I` with `aᵢ ≤ xᵢ` and
`xᵢ + [i ∈ I] ≤ bᵢ` in every direction `i`. A `1`-cochain whose coboundary vanishes on the
plaquettes of the box is, on the links of the box, the coboundary of a `0`-cochain
(`exists_coboundary_eq_on_box`): the box Poincaré argument of [LP1, §4.1, §7.1], by which two local
lifts of a configuration differ by an integer coboundary on the box.

The proof pulls the cochain back along the coordinatewise clamp `x ↦ max a (min b x)` onto the
box, with the value `0` on the links that the clamp collapses. The pullback is closed on all of
`ℤᵈ`, hence exact (`exists_coboundary_eq`), and it is the cochain itself on the links of the box.

## Main results

* `CubicalCochain.exists_coboundary_eq_on_box`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.1 (subsec:slab-local, uniqueness of the local lift), §7.1 (the box Poincaré argument).
-/

@[expose] public section

open Finset CubicalCell

namespace CubicalCochain

variable {ι R : Type*} [LinearOrder ι] [Fintype ι] [CommRing R]

omit [LinearOrder ι] [Fintype ι] in
theorem mem_dirs_linkEquiv {X : Type*} (x : X) (μ ν : ι) :
    ν ∈ ((linkEquiv (x, μ) : CubicalCell X ι 1).dirs : Finset ι) ↔ ν = μ := by
  simp [linkEquiv_apply]

omit [Fintype ι] in
theorem mem_dirs_plaquetteEquiv {X : Type*} (x : X) {μ ν : ι} (h : μ < ν) (ρ : ι) :
    ρ ∈ ((plaquetteEquiv (x, ⟨(μ, ν), h⟩) : CubicalCell X ι 2).dirs : Finset ι) ↔
      ρ = μ ∨ ρ = ν := by
  simp [plaquetteEquiv]

/-- **The Poincaré lemma on a box of `ℤᵈ`** ([LP1, §7.1], the box Poincaré argument): a
`1`-cochain whose coboundary vanishes on the plaquettes of the box `∏ᵢ [aᵢ, bᵢ]` is the coboundary
of a `0`-cochain on the links of the box. -/
theorem exists_coboundary_eq_on_box (a b : ι → ℤ) {u : CubicalCell (ι → ℤ) ι 1 → R}
    (hu : ∀ c : CubicalCell (ι → ℤ) ι 2, (∀ i, a i ≤ c.site i ∧
      c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i) →
        coboundary (fun i ↦ Pi.single i 1) 1 u c = 0) :
    ∃ v : CubicalCell (ι → ℤ) ι 0 → R, ∀ c : CubicalCell (ι → ℤ) ι 1, (∀ i, a i ≤ c.site i ∧
      c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i) →
        coboundary (fun i ↦ Pi.single i 1) 0 v c = u c := by
  classical
  by_cases hab : ∀ i, a i ≤ b i
  swap
  · simp only [not_forall, not_le] at hab
    obtain ⟨i, hi⟩ := hab
    refine ⟨0, fun c hc ↦ absurd (hc i) fun h ↦ ?_⟩
    have := h.2
    split_ifs at this <;> omega
  set cl : (ι → ℤ) → ι → ℤ := fun x i ↦ max (a i) (min (b i) (x i)) with hcl
  set u' : CubicalCell (ι → ℤ) ι 1 → R := fun c ↦
    if a (linkEquiv.symm c).2 ≤ (linkEquiv.symm c).1 (linkEquiv.symm c).2 ∧
      (linkEquiv.symm c).1 (linkEquiv.symm c).2 < b (linkEquiv.symm c).2
    then u (linkEquiv (cl (linkEquiv.symm c).1, (linkEquiv.symm c).2)) else 0 with hu'
  have hu'_apply : ∀ x μ, u' (linkEquiv (x, μ)) =
      if a μ ≤ x μ ∧ x μ < b μ then u (linkEquiv (cl x, μ)) else 0 := by
    intro x μ
    simp only [hu', Equiv.symm_apply_apply]
  have hcl_in : ∀ x μ, a μ ≤ x μ → x μ < b μ →
      cl (x + Pi.single μ 1) = cl x + Pi.single μ 1 := by
    intro x μ h1 h2
    funext i
    by_cases hi : i = μ
    · subst hi
      simp only [hcl, Pi.add_apply, Pi.single_eq_same]
      omega
    · simp only [hcl, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
  have hcl_out : ∀ x μ, ¬(a μ ≤ x μ ∧ x μ < b μ) → cl (x + Pi.single μ 1) = cl x := by
    intro x μ h
    funext i
    by_cases hi : i = μ
    · subst hi
      have := hab i
      simp only [hcl, Pi.add_apply, Pi.single_eq_same]
      omega
    · simp only [hcl, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
  have hclosed : coboundary (fun i ↦ Pi.single i 1) 1 u' = 0 := by
    funext c
    obtain ⟨⟨x, ⟨⟨μ, ν⟩, h⟩⟩, rfl⟩ := plaquetteEquiv.surjective c
    rw [coboundary_one_apply _ x h, hu'_apply, hu'_apply, hu'_apply, hu'_apply, Pi.zero_apply]
    have hνμ : ν ≠ μ := h.ne'
    simp only [Pi.add_apply, Pi.single_eq_of_ne hνμ, Pi.single_eq_of_ne h.ne, add_zero]
    by_cases hμ : a μ ≤ x μ ∧ x μ < b μ <;> by_cases hν : a ν ≤ x ν ∧ x ν < b ν
    · rw [ite_eq_left hμ, ite_eq_left hν, ite_eq_left hμ, ite_eq_left hν,
        hcl_in x μ hμ.1 hμ.2, hcl_in x ν hν.1 hν.2]
      have hbox := hu (plaquetteEquiv (cl x, ⟨(μ, ν), h⟩)) fun i ↦ by
        have := hab i
        have hsite : (plaquetteEquiv (cl x, ⟨(μ, ν), h⟩) : CubicalCell (ι → ℤ) ι 2).site = cl x :=
          rfl
        simp only [hsite, mem_dirs_plaquetteEquiv]
        refine ⟨le_max_left _ _, ?_⟩
        by_cases hiμ : i = μ
        · subst hiμ
          simp only [true_or, ite_true, hcl]
          omega
        · by_cases hiν : i = ν
          · subst hiν
            simp only [or_true, ite_true, hcl]
            omega
          · simp only [hiμ, hiν, or_self, ite_false, add_zero, hcl]
            omega
      rw [coboundary_one_apply _ _ h] at hbox
      exact hbox
    · rw [ite_eq_left hμ, ite_eq_right hν, ite_eq_left hμ, ite_eq_right hν,
        hcl_out x ν hν]
      ring
    · rw [ite_eq_right hμ, ite_eq_left hν, ite_eq_right hμ, ite_eq_left hν,
        hcl_out x μ hμ]
      ring
    · rw [ite_eq_right hμ, ite_eq_right hν, ite_eq_right hμ, ite_eq_right hν]
      ring
  obtain ⟨v, hv⟩ := exists_coboundary_eq hclosed
  refine ⟨v, fun c hc ↦ ?_⟩
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective c
  have hc' : ∀ i, a i ≤ x i ∧ x i + (if i = μ then 1 else 0) ≤ b i := fun i ↦ by
    have := hc i
    have hsite : (linkEquiv (x, μ) : CubicalCell (ι → ℤ) ι 1).site = x := rfl
    simpa only [hsite, mem_dirs_linkEquiv] using this
  have hx : cl x = x := funext fun i ↦ by
    have := hc' i
    simp only [hcl]
    split_ifs at this <;> omega
  have hμ : a μ ≤ x μ ∧ x μ < b μ := by
    have := hc' μ
    simp only [ite_true] at this
    omega
  rw [hv, hu'_apply, ite_eq_left hμ, hx]

end CubicalCochain
