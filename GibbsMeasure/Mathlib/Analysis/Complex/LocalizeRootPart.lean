/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.LocalizationExpansion
public import GibbsMeasure.Mathlib.Analysis.Complex.Localize

/-!
# NL1's localization as the root-part expansion

The localization operator `Localization.localize` of NL1 (`Analysis/Complex/Localize`) interpolates
the parameters outside `P₀ X` of a polymer `X` at the vertex `1_{P₀ X}`. For polymers whose
parameters set to `1` are their own cubes, `P₀ X = X`, it is the special case of Bałaban's
localization expansion (CMP 116 (6.9)–(6.10), `sum_powerset_filter_rootPart_mixedFwdDiff`) with
the unparametrized cubes and the root both equal to `X`:

* `Localization.interpolate_eq_zero_of_rootPart_ne`: if `G` only sees the parameters joined to `X`
  through `X` and the active parameters, an interpolated term `T_P G` with `P` not joined to `X`
  vanishes;
* `Localization.sum_interpolate_rootPart`: `G 1 = ∑_{P joined to X} T_P G` (the expansion);
* `Localization.localize_eq_sum_rootPart`: `Loc G (Y)` is the sum of the terms joined to their
  polymers;
* `Localization.sum_localize_of_rootPart`: **NL1's localization sum** `∑_{Y ∈ 𝒴} Loc G (Y) =
  ∑_X G X 1` whenever `𝒴` contains every block set reached by a term joined to its polymer,
  derived from the root-part expansion.

The connectedness of `X` is not needed. The root-part form is the general one: CMP 122 (1.61)–
(1.63) localize with the unparametrized cubes `Λ` and a root (a boundary layer) different from
them.
-/

@[expose] public section

noncomputable section

open Finset

namespace Localization

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] {Gr : SimpleGraph ι}

/-- **The terms not joined to the polymer vanish**: if at the vertices `1_X + 1_u`, `u ⊆ Xᶜ`, the
family only sees the parameters of `u` joined to `X` through `X ∪ u`, an interpolated term `T_P G`
with `P` not joined to `X` vanishes. -/
theorem interpolate_eq_zero_of_rootPart_ne {X P : Finset ι} (hP : P ⊆ univ \ X)
    {G : (ι → ℂ) → E}
    (hG : ∀ u ⊆ univ \ X, G (vertex X + ∑ j ∈ u, Pi.single j 1) =
      G (vertex X + ∑ j ∈ Gr.rootPart X X u, Pi.single j 1))
    (hne : Gr.rootPart X X P ≠ P) : interpolate X P G = 0 :=
  mixedFwdDiff_eq_zero_of_rootPart_ne _ G hP _ hG hne

/-- **Bałaban's localization expansion at a polymer** (CMP 116 (6.10) with `N = ρ = X`):
`G 1 = ∑_{P ⊆ Xᶜ joined to X} T_P G`. -/
theorem sum_interpolate_rootPart {X : Finset ι} {G : (ι → ℂ) → E}
    (hG : ∀ u ⊆ univ \ X, G (vertex X + ∑ j ∈ u, Pi.single j 1) =
      G (vertex X + ∑ j ∈ Gr.rootPart X X u, Pi.single j 1)) :
    ∑ P ∈ (univ \ X).powerset with Gr.rootPart X X P = P, interpolate X P G = G 1 := by
  have h := sum_powerset_filter_rootPart_mixedFwdDiff (G := Gr) (N := X) (ρ := X)
    (fun p => Pi.single p (1 : ℂ)) G (univ \ X) (vertex X) hG
  rw [show vertex X + ∑ i ∈ univ \ X, Pi.single i (1 : ℂ) = 1 by
    funext p
    by_cases hp : p ∈ X <;> simp [vertex, hp, Finset.sum_apply, Pi.single_apply]] at h
  exact h

variable (𝒳 : Finset (Finset ι)) (Y' : Finset ι → Finset ι → Finset ι)
  (G : Finset ι → (ι → ℂ) → E)

/-- **NL1's localization is the root-part expansion**: for polymers whose parameters set to `1`
are their own cubes, `Loc G (Y)` is the sum of the interpolated terms joined to their polymers that
reach `Y`. -/
theorem localize_eq_sum_rootPart
    (hG : ∀ X ∈ 𝒳, ∀ u ⊆ univ \ X, G X (vertex X + ∑ j ∈ u, Pi.single j 1) =
      G X (vertex X + ∑ j ∈ Gr.rootPart X X u, Pi.single j 1)) (Y : Finset ι) :
    localize 𝒳 (fun X => X) Y' G Y = ∑ X ∈ 𝒳, ∑ P ∈ (univ \ X).powerset with
      Y' X P = Y ∧ Gr.rootPart X X P = P, interpolate X P (G X) := by
  refine sum_congr rfl fun X hX => ?_
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun P hP => ?_
  by_cases hY : Y' X P = Y <;> by_cases hr : Gr.rootPart X X P = P
  · simp [hY, hr]
  · simp only [hY, hr, and_false, ↓reduceIte]
    exact interpolate_eq_zero_of_rootPart_ne (mem_powerset.1 hP) (hG X hX) hr
  · simp [hY]
  · simp [hY]

/-- **NL1's localization sum, from the root-part expansion** ([NL1, eq:rgnl-localization-sum]):
if `𝒴` contains every block set `Y' X P` reached by a term joined to its polymer, then
`∑_{Y ∈ 𝒴} Loc G (Y) = ∑_{X ∈ 𝒳} G X 1`. -/
theorem sum_localize_of_rootPart (𝒴 : Finset (Finset ι))
    (hG : ∀ X ∈ 𝒳, ∀ u ⊆ univ \ X, G X (vertex X + ∑ j ∈ u, Pi.single j 1) =
      G X (vertex X + ∑ j ∈ Gr.rootPart X X u, Pi.single j 1))
    (h𝒴 : ∀ X ∈ 𝒳, ∀ P ⊆ univ \ X, Gr.rootPart X X P = P → Y' X P ∈ 𝒴) :
    ∑ Y ∈ 𝒴, localize 𝒳 (fun X => X) Y' G Y = ∑ X ∈ 𝒳, G X 1 := by
  unfold localize
  rw [sum_comm]
  refine sum_congr rfl fun X hX => ?_
  rw [← sum_interpolate_rootPart (Gr := Gr) (hG X hX)]
  have hfib : ∑ Y ∈ 𝒴, ∑ P ∈ (univ \ X).powerset with Y' X P = Y, interpolate X P (G X) =
      ∑ P ∈ (univ \ X).powerset with Y' X P ∈ 𝒴, interpolate X P (G X) := by
    rw [← sum_fiberwise_of_maps_to (t := 𝒴) (g := Y' X) fun P hP => (mem_filter.1 hP).2]
    refine sum_congr rfl fun Y hY => ?_
    rw [filter_filter]
    exact sum_congr (filter_congr fun P _ => ⟨fun h => ⟨h ▸ hY, h⟩, fun h => h.2⟩)
      fun _ _ => rfl
  rw [hfib, sum_filter, sum_filter]
  refine sum_congr rfl fun P hP => ?_
  by_cases hr : Gr.rootPart X X P = P
  · simp [hr, h𝒴 X hX P (mem_powerset.1 hP) hr]
  · simp only [hr, ↓reduceIte,
      interpolate_eq_zero_of_rootPart_ne (mem_powerset.1 hP) (hG X hX) hr, ite_self]

end Localization
