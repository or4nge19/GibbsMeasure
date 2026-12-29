/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The chessboard estimate for a family of folds

Words `α : X → A` over a finite alphabet `A` on a finite set `X` of cells, a family of **folding
pairs** `(F i, F' i)` of maps of words, and a **reference word** `ref a` for every letter `a`.
For a nonnegative functional `D` of the words with

* the Cauchy–Schwarz inequality at every fold, `D α ^ 2 ≤ D (F i α) * D (F' i α)`;
* the reference products multiplicative at every fold,
  `∏_z D (ref (F i α z)) * ∏_z D (ref (F' i α z)) = (∏_z D (ref (α z))) ^ 2`;
* the reference words normalised, `∏_z D (ref (ref a z)) = D (ref a) ^ |X|`;
* the reference word of every letter of a word reachable from the word by the folds `F i`
  (`Relation.ReflTransGen`),

every word is dominated by the reference words of its letters (`pow_card_le_prod_of_folds`):

`D α ^ |X| ≤ ∏_z D (ref (α z))`.

The proof is the extremal-word argument of Georgii's Lemma (17.9), once. Positivity of `D` is
carried along the folds (`pos_of_reflTransGen_folds`), so a letter of reference value `0` forces
`D α = 0`; otherwise the normalised functional `D β ^ |X| / ∏_z D (ref (β z))` attains its
maximum on the words of positive reference values, the maximum is carried along the folds, so it
is attained at a reference word, where the functional is `1`.

**The Cauchy–Schwarz inequality at a reflection** (`sq_le_mul_of_reflection_split`) is the step
from reflection positivity to the hypothesis at a fold, once. For letters `P z a` placed in the
cells of a commutative monoid, a multiplicative `Θ` with `Θ (P z a) = P (σ z) (t a)`, `σ` an
involution of the cells exchanging a half `{z | p z}` with its complement and `t` an involution of
the letters, the product of the placed letters of a word splits as the reflection of a product over
the half times a product over the half (`prod_eq_map_prod_filter_mul_prod_filter`), so the
Cauchy–Schwarz inequality `Φ (Θ y * x) ^ 2 ≤ Φ (Θ x * x) * Φ (Θ y * y)` of a function `Φ` on the
products over the half is the inequality `D α ^ 2 ≤ D (F α) * D (F' α)` for
`D α = Φ (∏_z P z (α z))` and the folding pair of the reflection (`F α` keeps `α` on the half and
reflects it onto the complement, `F' α` keeps it on the complement). The slab placements of the
translation chessboard (`norm_pow_prod_le_prod_slabFold`), the moved contents of the wall
chessboard (`prod_wallPlace_eq`, `norm_pow_prod_le_prod_wallPlace`, and through it the cell and
face forms), and the wall copies of a content (`prod_wallCopy_eq_reflect_mul`) are its instances.

Georgii's Lemma (17.9) (`MeasureTheory.GibbsMeasure.pow_le_prod_of_chessboard`: the cyclic shift
and the folding pair `foldPos`, `foldNeg`, the alternating reference words `altConfig`) and the
chessboard estimate from the walls of a circle
(`MeasureTheory.GibbsMeasure.pow_le_prod_of_wallFold`: the folds at every wall, the constant
reference words) are its instances.

## References

* [Geo] H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., Lemma (17.9).
* [FILS78] J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, *Phase transitions and reflection
  positivity. I*, Comm. Math. Phys. 62 (1978), §4.
-/

@[expose] public section

open Finset

namespace MeasureTheory.GibbsMeasure

variable {ι X A : Type*} {D : (X → A) → ℝ}

/-- **Positivity is carried along the folds**: if `D α ^ 2 ≤ D (F i α) * D (F' i α)` for every
fold, then `D` is positive at every word reachable by the folds `F i` from a word where it is
positive. -/
theorem pos_of_reflTransGen_folds (F F' : ι → (X → A) → X → A) (hD : ∀ α, 0 ≤ D α)
    (hCS : ∀ i α, D α ^ 2 ≤ D (F i α) * D (F' i α)) {α β : X → A}
    (h : Relation.ReflTransGen (fun β γ ↦ ∃ i, γ = F i β) α β) (hα : 0 < D α) : 0 < D β := by
  induction h with
  | refl => exact hα
  | @tail γ δ _ hstep ih =>
    obtain ⟨i, rfl⟩ := hstep
    by_contra hcon
    rw [not_lt] at hcon
    have h0 : D (F i γ) = 0 := le_antisymm hcon (hD _)
    have h := hCS i γ
    rw [h0, zero_mul] at h
    nlinarith [ih]

/-- **The chessboard estimate for a family of folds.** For a nonnegative functional `D` of the
words `X → A` over a finite alphabet, a family of folding pairs `(F i, F' i)` and reference words
`ref a`, with the Cauchy–Schwarz inequality `D α ^ 2 ≤ D (F i α) * D (F' i α)` at every fold, the
reference products multiplicative at every fold, the reference words normalised, and the
reference word of every letter of `α` reachable from `α` by the folds `F i`,
`D α ^ |X| ≤ ∏_z D (ref (α z))`. -/
theorem pow_card_le_prod_of_folds [Fintype X] [Finite A] (ref : A → X → A)
    (F F' : ι → (X → A) → X → A) (hD : ∀ α, 0 ≤ D α)
    (hCS : ∀ i α, D α ^ 2 ≤ D (F i α) * D (F' i α))
    (hprod : ∀ i α, (∏ z, D (ref (F i α z))) * (∏ z, D (ref (F' i α z))) =
      (∏ z, D (ref (α z))) ^ 2)
    (href : ∀ a, ∏ z, D (ref (ref a z)) = D (ref a) ^ Fintype.card X)
    (hreach : ∀ α z, Relation.ReflTransGen (fun β γ ↦ ∃ i, γ = F i β) α (ref (α z)))
    (α : X → A) :
    D α ^ Fintype.card X ≤ ∏ z, D (ref (α z)) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  have hn : 0 < Fintype.card X := Fintype.card_pos
  set n := Fintype.card X with hndef
  set Q : A → ℝ := fun a ↦ D (ref a) with hQdef
  have hQ0 : ∀ a, 0 ≤ Q a := fun _ ↦ hD _
  have hprodQ : ∀ i β, (∏ z, Q (F i β z)) * (∏ z, Q (F' i β z)) = (∏ z, Q (β z)) ^ 2 := hprod
  have hrefQ : ∀ a, ∏ z, Q (ref a z) = Q a ^ n := href
  change D α ^ n ≤ ∏ z, Q (α z)
  -- a letter of reference value `0` forces `D α = 0`
  by_cases hzero : ∃ z, Q (α z) = 0
  · obtain ⟨z₀, hz₀⟩ := hzero
    have hprod0 : ∏ z, Q (α z) = 0 := prod_eq_zero (mem_univ z₀) hz₀
    have hDα : D α = 0 := by
      by_contra hne
      exact absurd hz₀ (pos_of_reflTransGen_folds F F' hD hCS (hreach α z₀)
        (lt_of_le_of_ne (hD α) (Ne.symm hne))).ne'
    rw [hprod0, hDα, zero_pow hn.ne']
  -- all letters have positive reference value: maximise the normalised functional
  simp only [not_exists] at hzero
  have hQpos : ∀ z, 0 < Q (α z) := fun z ↦ lt_of_le_of_ne (hQ0 _) (Ne.symm (hzero z))
  set Spos : Set (X → A) := {β | ∀ z, 0 < Q (β z)} with hSdef
  have hαS : α ∈ Spos := hQpos
  have hprodpos : ∀ β ∈ Spos, 0 < ∏ z, Q (β z) := fun β hβ ↦ prod_pos fun z _ ↦ hβ z
  set G : (X → A) → ℝ := fun β ↦ D β ^ n / ∏ z, Q (β z) with hGdef
  rcases eq_or_lt_of_le (hD α) with hDα | hDα
  · rw [← hDα, zero_pow hn.ne']
    exact (hprodpos α hαS).le
  obtain ⟨α₀, hα₀S, hα₀max⟩ := Set.exists_max_image Spos G (Set.toFinite _) ⟨α, hαS⟩
  set c := G α₀ with hcdef
  have hcpos : 0 < c :=
    lt_of_lt_of_le (div_pos (pow_pos hDα _) (hprodpos α hαS)) (hα₀max α hαS)
  -- both maps of a folding pair keep the reference values positive
  have hfoldS : ∀ i, ∀ β ∈ Spos, F i β ∈ Spos ∧ F' i β ∈ Spos := by
    intro i β hβ
    have h1 : 0 ≤ ∏ z, Q (F i β z) := prod_nonneg fun z _ ↦ hQ0 _
    have h2 : 0 ≤ ∏ z, Q (F' i β z) := prod_nonneg fun z _ ↦ hQ0 _
    have hpos : 0 < (∏ z, Q (F i β z)) * (∏ z, Q (F' i β z)) := by
      rw [hprodQ]
      exact pow_pos (hprodpos β hβ) 2
    have hp1 : 0 < ∏ z, Q (F i β z) :=
      lt_of_le_of_ne h1 fun e ↦ by rw [← e, zero_mul] at hpos; exact lt_irrefl _ hpos
    have hp2 : 0 < ∏ z, Q (F' i β z) :=
      lt_of_le_of_ne h2 fun e ↦ by rw [← e, mul_zero] at hpos; exact lt_irrefl _ hpos
    exact ⟨fun z ↦ lt_of_le_of_ne (hQ0 _) fun e ↦ hp1.ne' (prod_eq_zero (mem_univ z) e.symm),
      fun z ↦ lt_of_le_of_ne (hQ0 _) fun e ↦ hp2.ne' (prod_eq_zero (mem_univ z) e.symm)⟩
  -- the Cauchy–Schwarz inequality carries over to the normalised functional
  have hkey : ∀ i, ∀ β ∈ Spos, G β ^ 2 ≤ G (F i β) * G (F' i β) := by
    intro i β hβ
    have hnum : (D β ^ n) ^ 2 ≤ D (F i β) ^ n * D (F' i β) ^ n := by
      calc (D β ^ n) ^ 2 = (D β ^ 2) ^ n := by ring
        _ ≤ (D (F i β) * D (F' i β)) ^ n := pow_le_pow_left₀ (sq_nonneg _) (hCS i β) _
        _ = _ := mul_pow _ _ _
    simp only [hGdef]
    rw [div_pow, div_mul_div_comm, hprodQ i β]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  -- the maximum is carried along the folds
  have hfoldmax : ∀ i β, (β ∈ Spos ∧ G β = c) → (F i β ∈ Spos ∧ G (F i β) = c) := by
    rintro i β ⟨hβS, hβc⟩
    obtain ⟨hfp, hfn⟩ := hfoldS i β hβS
    refine ⟨hfp, le_antisymm (hα₀max _ hfp) ?_⟩
    have h1 : c ^ 2 ≤ G (F i β) * G (F' i β) := hβc ▸ hkey i β hβS
    have h2 : G (F' i β) ≤ c := hα₀max _ hfn
    have h3 : 0 ≤ G (F i β) := div_nonneg (pow_nonneg (hD _) _) (hprodpos _ hfp).le
    nlinarith [h1, h2, h3, hcpos]
  -- so it is attained at a reference word, where the normalised functional is `1`
  have z₁ : X := Classical.arbitrary X
  have hmaxref : ∀ γ, Relation.ReflTransGen (fun β γ ↦ ∃ i, γ = F i β) α₀ γ →
      γ ∈ Spos ∧ G γ = c := by
    intro γ h
    induction h with
    | refl => exact ⟨hα₀S, rfl⟩
    | @tail γ δ _ hstep ih =>
      obtain ⟨i, rfl⟩ := hstep
      exact hfoldmax i γ ih
  obtain ⟨hbS, hbc⟩ := hmaxref _ (hreach α₀ z₁)
  have hQa : 0 < Q (α₀ z₁) := hα₀S z₁
  have hone : G (ref (α₀ z₁)) = 1 := by
    simp only [hGdef]
    rw [hrefQ]
    exact div_self (pow_ne_zero _ hQa.ne')
  rw [hone] at hbc
  have hfinal : G α ≤ 1 := hbc ▸ hα₀max α hαS
  simp only [hGdef] at hfinal
  rwa [div_le_one (hprodpos α hαS)] at hfinal

/-! ### The Cauchy–Schwarz inequality at a reflection -/

section ReflectionSplit

variable {𝒜 F : Type*} [Fintype X] [CommMonoid 𝒜] [FunLike F 𝒜 𝒜] [MonoidHomClass F 𝒜 𝒜]

/-- **The reflection split of a product of placed letters.** Let `P z a` be the letter `a` placed
in the cell `z`, `σ` an involution of the cells exchanging `{z | p z}` with its complement, `t` an
involution of the letters and `Θ` multiplicative with `Θ (P z a) = P (σ z) (t a)`. The product of
the placed letters of a word `α` is the reflection of the placed letters on `{z | p z}` of the
reflected word `t ∘ α ∘ σ` times the placed letters of `α` on `{z | p z}`:
`∏_z P z (α z) = Θ (∏_{p z} P z (t (α (σ z)))) * ∏_{p z} P z (α z)`. -/
theorem prod_eq_map_prod_filter_mul_prod_filter (p : X → Prop) [DecidablePred p] {σ : X → X}
    {t : A → A} {Θ : F} {P : X → A → 𝒜} (hσ : Function.Involutive σ)
    (hσp : ∀ z, p (σ z) ↔ ¬p z) (ht : Function.Involutive t)
    (hP : ∀ z a, Θ (P z a) = P (σ z) (t a)) (α : X → A) :
    ∏ z, P z (α z) =
      Θ (∏ z ∈ univ.filter p, P z (t (α (σ z)))) * ∏ z ∈ univ.filter p, P z (α z) := by
  rw [← prod_filter_mul_prod_filter_not univ p, mul_comm, map_prod]
  congr 1
  refine prod_nbij' σ σ (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z _ ↦ hσ z) (fun z _ ↦ hσ z)
    fun z _ ↦ by rw [hP, hσ z, ht (α z)]
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact (hσp z).2 hz
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact fun h ↦ (hσp z).1 h hz

/-- **The Cauchy–Schwarz inequality at a reflection, for the folded words.** For placed letters as
in `prod_eq_map_prod_filter_mul_prod_filter` and a function `Φ` with the Cauchy–Schwarz inequality
`Φ (Θ y * x) ^ 2 ≤ Φ (Θ x * x) * Φ (Θ y * y)` for the products `x`, `y` of placed letters on
`{z | p z}`, every word `α` satisfies
`Φ (∏_z P z (α z)) ^ 2 ≤ Φ (∏_z P z (F α z)) * Φ (∏_z P z (F' α z))`, where the fold `F α`
keeps `α` on `{z | p z}` and is `t (α (σ z))` on the complement, and `F' α` keeps `α` on the
complement and is `t (α (σ z))` on `{z | p z}`: the hypothesis of the chessboard estimate
(`pow_card_le_prod_of_folds`) at the folding pair of the reflection. -/
theorem sq_le_mul_of_reflection_split (Φ : 𝒜 → ℝ) (p : X → Prop) [DecidablePred p]
    {σ : X → X} {t : A → A} {Θ : F} {P : X → A → 𝒜} (hσ : Function.Involutive σ)
    (hσp : ∀ z, p (σ z) ↔ ¬p z) (ht : Function.Involutive t)
    (hP : ∀ z a, Θ (P z a) = P (σ z) (t a))
    (hCS : ∀ a b : X → A,
      Φ (Θ (∏ z ∈ univ.filter p, P z (b z)) * ∏ z ∈ univ.filter p, P z (a z)) ^ 2 ≤
        Φ (Θ (∏ z ∈ univ.filter p, P z (a z)) * ∏ z ∈ univ.filter p, P z (a z)) *
          Φ (Θ (∏ z ∈ univ.filter p, P z (b z)) * ∏ z ∈ univ.filter p, P z (b z)))
    (α : X → A) :
    Φ (∏ z, P z (α z)) ^ 2 ≤
      Φ (∏ z, P z (if p z then α z else t (α (σ z)))) *
        Φ (∏ z, P z (if p z then t (α (σ z)) else α z)) := by
  have hpσ : ∀ z ∈ univ.filter p, ¬p (σ z) := fun z hz h ↦ (hσp z).1 h (mem_filter.1 hz).2
  have split := prod_eq_map_prod_filter_mul_prod_filter p hσ hσp ht hP
  have e1 : ∏ z, P z (if p z then α z else t (α (σ z))) =
      Θ (∏ z ∈ univ.filter p, P z (α z)) * ∏ z ∈ univ.filter p, P z (α z) := by
    refine (split _).trans ?_
    congr 1
    · exact congrArg (⇑Θ) (prod_congr rfl fun z hz ↦ by
        simp only [ite_eq_right (hpσ z hz), hσ z, ht (α z)])
    · exact prod_congr rfl fun z hz ↦ by simp only [ite_eq_left (mem_filter.1 hz).2]
  have e2 : ∏ z, P z (if p z then t (α (σ z)) else α z) =
      Θ (∏ z ∈ univ.filter p, P z (t (α (σ z)))) * ∏ z ∈ univ.filter p, P z (t (α (σ z))) := by
    refine (split _).trans ?_
    congr 1
    · exact congrArg (⇑Θ) (prod_congr rfl fun z hz ↦ by simp only [ite_eq_right (hpσ z hz)])
    · exact prod_congr rfl fun z hz ↦ by simp only [ite_eq_left (mem_filter.1 hz).2]
  rw [split α, e1, e2]
  exact hCS α fun z ↦ t (α (σ z))

end ReflectionSplit

end MeasureTheory.GibbsMeasure
