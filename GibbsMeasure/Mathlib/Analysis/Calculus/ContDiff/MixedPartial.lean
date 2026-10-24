/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Finset.Card

/-!
# Mixed partial derivatives along coordinates

For a `C^∞` function `E : (ι → ℝ) → F` on a finite product, the mixed derivative
`D^n E (z) (e_{c 0}, …, e_{c (n-1)})` along the coordinate vectors `e_i = Pi.single i 1` of an
injective enumeration `c` depends only on the set of coordinates
(`ContDiff.iteratedFDeriv_single_eq_of_range_eq`, from the symmetry
`ContDiff.iteratedFDeriv_comp_perm`), and one coordinate can be peeled off as a first derivative:
`∂^{D \ ℓ} (∂_ℓ E) = ∂^D E` (`ContDiff.iteratedFDeriv_single_erase`, through
`ContDiff.iteratedFDeriv_fderiv_apply`: `D^n (∂_w E) (z) v = D^{n+1} E (z) (v, w)`).

## Searches

Mathlib `d13f23b7` has `iteratedFDeriv_succ_apply_right` and
`ContinuousLinearMap.iteratedFDeriv_comp_left`; the symmetry of `iteratedFDeriv` for `C^∞` maps is
the carrier's `ContDiff.iteratedFDeriv_comp_perm` (`Calculus/ContDiff/Symmetric.lean`). No mixed
derivative along a set of coordinates.
-/

@[expose] public section

open Function Finset
open scoped ContDiff

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two injective enumerations of the same coordinates give the same mixed derivative of a smooth
function. -/
theorem ContDiff.iteratedFDeriv_single_eq_of_range_eq {E : (ι → ℝ) → F} (hE : ContDiff ℝ ∞ E)
    {m n : ℕ} {c : Fin m → ι} {c' : Fin n → ι} (hc : Injective c) (hc' : Injective c')
    (h : Set.range c = Set.range c') (z : ι → ℝ) :
    iteratedFDeriv ℝ m E z (fun l ↦ Pi.single (c l) 1) =
      iteratedFDeriv ℝ n E z (fun l ↦ Pi.single (c' l) 1) := by
  have hmn : m = n := by
    have h1 := Nat.card_range_of_injective hc
    have h2 := Nat.card_range_of_injective hc'
    rw [h] at h1
    simpa using h1.symm.trans h2
  subst hmn
  let σ : Fin m ≃ Fin m :=
    (Equiv.ofInjective c' hc').trans ((Set.equivOfEq h.symm).trans (Equiv.ofInjective c hc).symm)
  have hσ : ∀ l, c (σ l) = c' l := fun l ↦ by
    have := Equiv.apply_ofInjective_symm hc ⟨c' l, h ▸ Set.mem_range_self l⟩
    simpa [σ] using this
  rw [← hE.iteratedFDeriv_comp_perm z _ σ]
  congr 1
  ext1 l
  simp [hσ]

omit [DecidableEq ι] in
/-- `D^n (∂_w E) (z) (v) = D^{n+1} E (z) (v, w)`. -/
theorem ContDiff.iteratedFDeriv_fderiv_apply {E : (ι → ℝ) → F} (hE : ContDiff ℝ ∞ E) (n : ℕ)
    (z w : ι → ℝ) (v : Fin n → ι → ℝ) :
    iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ E y w) z v =
      iteratedFDeriv ℝ (n + 1) E z (Fin.snoc v w) := by
  have hd : ContDiffAt ℝ n (fderiv ℝ E) z :=
    (hE.fderiv_right (m := n) (by exact_mod_cast le_top)).contDiffAt
  have hc := (ContinuousLinearMap.apply ℝ F w).iteratedFDeriv_comp_left hd le_rfl
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  exact congrArg (fun T ↦ T v) hc

/-- **Peeling one coordinate off a mixed derivative**: for `ℓ ∈ D` and an enumeration of
`D' = D \ {ℓ}`, `∂^{D'} (∂_ℓ E) = ∂^D E`, for any enumerations. -/
theorem ContDiff.iteratedFDeriv_single_erase {E : (ι → ℝ) → F} (hE : ContDiff ℝ ∞ E)
    {D D' : Finset ι} {ℓ : ι} (hℓ : ℓ ∈ D) (hD' : ∀ m, m ∈ D' ↔ m ∈ D ∧ m ≠ ℓ)
    (e : Fin #D ≃ D) (e' : Fin #D' ≃ D') (z : ι → ℝ) :
    iteratedFDeriv ℝ #D' (fun y ↦ fderiv ℝ E y (Pi.single ℓ 1)) z
        (fun l ↦ Pi.single (e' l : ι) 1) =
      iteratedFDeriv ℝ #D E z (fun l ↦ Pi.single (e l : ι) 1) := by
  rw [hE.iteratedFDeriv_fderiv_apply]
  have hℓD' : ℓ ∉ D' := fun h ↦ ((hD' ℓ).1 h).2 rfl
  let c : Fin (#D' + 1) → ι := Fin.snoc (fun l ↦ (e' l : ι)) ℓ
  have hsnoc : (Fin.snoc (fun l ↦ Pi.single (e' l : ι) (1 : ℝ)) (Pi.single ℓ 1) :
      Fin (#D' + 1) → ι → ℝ) = fun l ↦ Pi.single (c l) 1 := by
    ext1 l
    induction l using Fin.lastCases with
    | last => simp [c]
    | cast l => simp [c]
  rw [hsnoc]
  refine hE.iteratedFDeriv_single_eq_of_range_eq ?_ (fun a b h ↦ e.injective
    (Subtype.val_injective h)) ?_ z
  · intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [c, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd (hab ▸ (e' b).2) hℓD'
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [c, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd (hab ▸ (e' a).2) hℓD'
      | cast b =>
        simp only [c, Fin.snoc_castSucc] at hab
        rw [e'.injective (Subtype.val_injective hab)]
  · ext m
    simp only [Set.mem_range]
    constructor
    · rintro ⟨l, rfl⟩
      refine ⟨e.symm ⟨c l, ?_⟩, by simp⟩
      induction l using Fin.lastCases with
      | last => simpa [c] using hℓ
      | cast l => simpa [c] using ((hD' _).1 (e' l).2).1
    · rintro ⟨l, rfl⟩
      by_cases hl : (e l : ι) = ℓ
      · exact ⟨Fin.last _, by simp [c, hl]⟩
      · obtain ⟨k, hk⟩ := e'.surjective ⟨e l, (hD' _).2 ⟨(e l).2, hl⟩⟩
        exact ⟨k.castSucc, by simp [c, hk]⟩
