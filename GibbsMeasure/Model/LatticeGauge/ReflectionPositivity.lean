/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Data.ZMod.Basic
public import GibbsMeasure.Mathlib.LinearAlgebra.UnitaryGroup
public import GibbsMeasure.Mathlib.MeasureTheory.Group.Prod
public import GibbsMeasure.Mathlib.MeasureTheory.ReflectionPositivity.Pi
public import GibbsMeasure.Specification.PeriodicGibbs
import Mathlib.Tactic.Group

/-!
# Reflection positivity of the Wilson weight

A gauge field on a finite link set `ι` is `ω : ι → G` under a product prior `Measure.pi ν`; a
plaquette `p` has a holonomy `hol p ω : G`, and the Wilson weight is
`exp (β * ∑ₚ re tr ρ (hol p ω))` for a unitary representation `ρ` and `β ≥ 0` (the action
`β ∑ₚ (n - re tr ρ (hol p ω))` changes it by a positive constant). A reflection permutes the links
(`r`, `ν ∘ r = ν`) and the plaquettes (`s`); `P` holds one of `i`, `r i` for each moved link and
`Q` one of `p`, `s p` for each moved plaquette. If the plaquettes of `Q` see only `P`, the
reflected ones have the character of their mirror image on `ω ∘ r`, and each plaquette fixed by
`s` outside `Q` is cut, with the character of `g ω * (g (ω ∘ r))⁻¹` for a path `g` in `P`, then
the Wilson weight is reflection positive for every bounded observable of `P`
(`LatticeGauge.integral_pi_conj_comp_mul_mul_exp_re_trace_nonneg`, Osterwalder–Seiler). For
unitary `ρ`, `tr ρ (g₊ g₋⁻¹) = ∑ᵢⱼ ρ(g₊)ᵢⱼ conj ρ(g₋)ᵢⱼ` makes a cut plaquette a Gram term, and
the weight has the form of `MeasureTheory.integral_pi_conj_comp_mul_mul_exp_nonneg`. No invariance
of the prior beyond `ν ∘ r = ν`, no gauge invariance and no compactness of `G` is used. The
condition on `P` is where a reflection can fail: on cubic tori the diagonal reflection glides its
second invariant plane, moving links of the closed half inside it.

On the cubic torus `(ℤ/2N)ᵈ`, with links `LatticeLink (Fin d → ZMod (2 * N)) (Fin d)` and unit
steps `Pi.single · 1`, the reflection `gaugeReflAt N k` across `x_k = -1/2` reverses the links
crossing the plane in place, so it is not a permutation of the link variables. Splitting every
link at its midpoint into two independent Haar half-links, `U l = a⁻¹ * b`, turns it into the
fixed-point-free permutation `halfLinkReflAt`, under which the plaquettes across the plane are
cut (`re_trace_squareHolonomy_of_cut`): this gives link reflection positivity for every bounded
observable of the closed half `0 ≤ x_k ≤ N - 1`
(`LatticeGauge.integral_conj_gaugeReflAt_mul_mul_exp_re_trace_nonneg`).
-/

public section

open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate

namespace LatticeGauge

variable {G 𝕜 n : Type*} [Group G] [RCLike 𝕜] [Fintype n] [DecidableEq n]

section Wilson

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace G]

/-- **Osterwalder–Seiler reflection positivity of the Wilson weight** on any finite link set,
under the plaquette classification of the module docstring: positive plaquettes see only `P`,
reflected ones match on `ω ∘ r`, cut ones are `g ω * (g (ω ∘ r))⁻¹` with `g` in `P`. The weight is
`exp (A ω + A (ω ∘ r) + β * re ∑ ρ(g ω)ᵢⱼ conj ρ(g (ω ∘ r))ᵢⱼ)`, `A` the positive plaquettes with
those fixed by `s` (plane plaquettes) at weight `1 / 2`. -/
theorem integral_pi_conj_comp_mul_mul_exp_re_trace_nonneg {ν : ι → Measure G}
    [∀ i, IsFiniteMeasure (ν i)] (r : ι ≃ ι) (hν : ∀ i, ν (r i) = ν i) {P : Set ι}
    (hP : ∀ i, r i ≠ i → (i ∈ P ↔ r i ∉ P)) (ρ : G →* unitaryGroup n 𝕜)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j) {hol : κ → (ι → G) → G}
    (hhol : ∀ p, Measurable (hol p)) (s : κ ≃ κ) {Q : Set κ}
    (hs : ∀ p, s p ≠ p → (p ∈ Q ↔ s p ∉ Q)) (hQ : ∀ p ∈ Q, DependsOn (hol p) P)
    (hsQ : ∀ p ∈ Q, ∀ ω, RCLike.re (trace (ρ (hol (s p) ω) : Matrix n n 𝕜)) =
      RCLike.re (trace (ρ (hol p (ω ∘ r)) : Matrix n n 𝕜)))
    {g : κ → (ι → G) → G} (hg : ∀ p, s p = p → p ∉ Q → Measurable (g p))
    (hgP : ∀ p, s p = p → p ∉ Q → DependsOn (g p) P)
    (hcut : ∀ p, s p = p → p ∉ Q → ∀ ω, RCLike.re (trace (ρ (hol p ω) : Matrix n n 𝕜)) =
      RCLike.re (trace (ρ (g p ω * (g p (ω ∘ r))⁻¹) : Matrix n n 𝕜)))
    {β : ℝ} (hβ : 0 ≤ β) {F : (ι → G) → 𝕜} (hF : Measurable F) (hFP : DependsOn F P)
    {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) :
    0 ≤ ∫ ω, conj (F (ω ∘ r)) * F ω *
      Real.exp (β * ∑ p, RCLike.re (trace (ρ (hol p ω) : Matrix n n 𝕜))) ∂Measure.pi ν := by
  classical
  let χ : κ → (ι → G) → ℝ := fun p ω ↦ RCLike.re (trace (ρ (hol p ω) : Matrix n n 𝕜))
  have hsQ' : ∀ p ∈ Q, ∀ ω, χ (s p) ω = χ p (ω ∘ r) := hsQ
  -- a cut plaquette is a Gram term
  have htr (x y : G) : trace (ρ (x * y⁻¹) : Matrix n n 𝕜) =
      ∑ i, ∑ j, (ρ x : Matrix n n 𝕜) i j * conj ((ρ y : Matrix n n 𝕜) i j) := by
    rw [map_mul, map_inv, UnitaryGroup.trace_mul_inv]
    rfl
  let a : κ × n × n → (ι → G) → 𝕜 := fun x ω ↦
    if s x.1 = x.1 ∧ x.1 ∉ Q then (ρ (g x.1 ω) : Matrix n n 𝕜) x.2.1 x.2.2 else 0
  have hgram (ω : ι → G) : RCLike.re (∑ x, a x ω * conj (a x (ω ∘ r))) =
      ∑ p, if s p = p ∧ p ∉ Q then χ p ω else 0 := by
    rw [Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : s p = p ∧ p ∉ Q
    · rw [ite_eq_left hp, show χ p ω = _ from hcut p hp.1 hp.2 ω, htr, Fintype.sum_prod_type]
      simp only [a, ite_eq_left hp]
    · simp only [a, ite_eq_right hp, zero_mul, Finset.sum_const_zero, map_zero]
  -- the positive plaquettes, plane plaquettes counted with weight `1 / 2`
  let c : κ → ℝ := fun p ↦ if s p = p then 2⁻¹ else 1
  let A : (ι → G) → ℝ := fun ω ↦ β * ∑ p, if p ∈ Q then c p * χ p ω else 0
  have hsplit (ω : ι → G) : ∑ p, χ p ω = ∑ p, (if p ∈ Q then c p * (χ p ω + χ p (ω ∘ r)) else 0)
      + ∑ p, if s p = p ∧ p ∉ Q then χ p ω else 0 := by
    have h₁ : ∑ p, χ p ω = ∑ p, (if p ∈ Q then χ p ω else 0) +
        ∑ p, (if p ∉ Q ∧ s p ≠ p then χ p ω else 0) +
        ∑ p, if s p = p ∧ p ∉ Q then χ p ω else 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hQp : p ∈ Q <;> by_cases hsp : s p = p <;> simp [hQp, hsp]
    have h₂ : ∑ p, (if p ∉ Q ∧ s p ≠ p then χ p ω else 0) =
        ∑ p, if p ∈ Q ∧ s p ≠ p then χ p (ω ∘ r) else 0 := by
      rw [← Equiv.sum_comp s]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hsp : s p = p
      · simp [hsp]
      have h' : s (s p) ≠ s p := fun h ↦ hsp (s.injective h)
      by_cases hQp : p ∈ Q
      · simp [hsp, h', hQp, (hs p hsp).1 hQp, hsQ' p hQp ω]
      · have hQsp : s p ∈ Q := by_contra fun h ↦ hQp ((hs p hsp).2 h)
        simp [hsp, h', hQp, hQsp]
    have h₃ : ∑ p, (if p ∈ Q then c p * (χ p ω + χ p (ω ∘ r)) else 0) =
        ∑ p, (if p ∈ Q then χ p ω else 0) + ∑ p, if p ∈ Q ∧ s p ≠ p then χ p (ω ∘ r) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hQp : p ∈ Q
      · by_cases hsp : s p = p
        · have h := hsQ' p hQp ω
          rw [hsp] at h
          simp only [c, hQp, hsp, ite_true, ne_eq, not_true_eq_false, and_false, ite_false, ← h]
          ring
        · simp [c, hQp, hsp]
      · simp [hQp]
    rw [h₁, h₂, h₃]
  have hw (ω : ι → G) : β * ∑ p, χ p ω =
      A ω + A (ω ∘ r) + β * RCLike.re (∑ x, a x ω * conj (a x (ω ∘ r))) := by
    have hAA : A ω + A (ω ∘ r) = β * ∑ p, if p ∈ Q then c p * (χ p ω + χ p (ω ∘ r)) else 0 := by
      simp only [A, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    rw [hgram, hsplit, hAA, mul_add]
  -- the hypotheses of `integral_pi_conj_comp_mul_mul_exp_nonneg`
  have hχm (p : κ) : Measurable (χ p) := RCLike.continuous_re.measurable.comp
    (Finset.measurable_sum _ fun i _ ↦ (hρ i i).comp (hhol p))
  have hχC (p : κ) (ω : ι → G) : |χ p ω| ≤ Fintype.card n :=
    UnitaryGroup.abs_re_trace_le_card _
  have hAm : Measurable A := by
    refine measurable_const.mul (Finset.measurable_sum _ fun p _ ↦ ?_)
    by_cases hp : p ∈ Q
    · simp only [ite_eq_left hp]
      exact (hχm p).const_mul (c p)
    · simp only [ite_eq_right hp]
      exact measurable_const
  have hAP : DependsOn A P := fun ω ω' h ↦ by
    simp only [A]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ Q
    · simp only [ite_eq_left hp, χ, hQ p hp h]
    · simp [hp]
  have hAC (ω : ι → G) : A ω ≤ β * (Fintype.card κ * Fintype.card n) := by
    refine mul_le_mul_of_nonneg_left ?_ hβ
    refine (Finset.sum_le_sum (g := fun _ ↦ (Fintype.card n : ℝ)) fun p _ ↦ ?_).trans (by simp)
    have h := abs_le.1 (hχC p ω)
    have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
    by_cases hp : p ∈ Q
    · by_cases hsp : s p = p
      · simp only [c, ite_eq_left hp, ite_eq_left hsp]
        linarith
      · simp only [c, ite_eq_left hp, ite_eq_right hsp, one_mul]
        linarith
    · simp [hp]
  have ham (x : κ × n × n) : Measurable (a x) := by
    by_cases hx : s x.1 = x.1 ∧ x.1 ∉ Q
    · simp only [a, ite_eq_left hx]
      exact (hρ x.2.1 x.2.2).comp (hg x.1 hx.1 hx.2)
    · simp only [a, ite_eq_right hx]
      exact measurable_const
  have haP (x : κ × n × n) : DependsOn (a x) P := fun ω ω' h ↦ by
    by_cases hx : s x.1 = x.1 ∧ x.1 ∉ Q
    · simp only [a, ite_eq_left hx, hgP x.1 hx.1 hx.2 h]
    · simp only [a, ite_eq_right hx]
  have haC (x : κ × n × n) (ω : ι → G) : ‖a x ω‖ ≤ 1 := by
    by_cases hx : s x.1 = x.1 ∧ x.1 ∉ Q
    · simpa [a, hx] using entry_norm_bound_of_unitary (ρ (g x.1 ω)).2 x.2.1 x.2.2
    · simp [a, hx]
  have h := integral_pi_conj_comp_mul_mul_exp_nonneg r hν hP hAm hAP hAC ham haP haC hβ hF hFP hC
  simp only [← hw] at h
  exact h

end Wilson

/-! ### The cubic torus and the plane `x_k = -1/2` -/

section CubicTorus

/-! The reflection `x_k ↦ -1 - x_k` of `(ℤ/2N)ᵈ` across the plane `x_k = -1/2` is GibbsMeasure's
`torusReflAt N k` (Georgii (17.5)). It fixes no site (`torusReflAt_ne_self`) and exchanges the
halves `x_k < N` and `x_k ≥ N` (`torusReflAt_mem_filter_iff`); the links of direction `k` between
the layers `N - 1, N` and `-1, 0` cross the plane and are reversed in place. -/

open MeasureTheory.GibbsMeasure

variable {d N : ℕ}

/-- The reflection of a gauge field on the links `⟨x, μ⟩ : x → x + e_μ` across `x_k = -1/2`:
`⟨x, μ⟩`, `μ ≠ k`, goes to `⟨R x, μ⟩`, and `⟨x, k⟩` to `⟨R x - e_k, k⟩` reversed. -/
@[expose]
def gaugeReflAt {G : Type*} [Inv G] (N : ℕ) (k : Fin d)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G := fun l ↦
  if l.dir = k then (U ⟨torusReflAt N k l.site - Pi.single k 1, k⟩)⁻¹
  else U ⟨torusReflAt N k l.site, l.dir⟩

/-- The permutation of the links under the reflection across `x_k = -1/2`: `⟨x, μ⟩`, `μ ≠ k`, goes
to `⟨R x, μ⟩`; `⟨x, k⟩`, which the plane reverses, goes to the link `⟨R x - e_k, k⟩` joining the
reflected endpoints. -/
@[expose]
def linkReflAt (N : ℕ) (k : Fin d) :
    LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ≃ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) :=
  Function.Involutive.toPerm (fun l ↦ if l.dir = k then ⟨torusReflAt N k l.site - Pi.single k 1, k⟩
      else ⟨torusReflAt N k l.site, l.dir⟩) <| by
    rintro ⟨x, μ⟩
    by_cases h : μ = k
    · subst h
      simp [torusReflAt_sub_single_self, torusReflAt_torusReflAt]
    · simp [h, torusReflAt_torusReflAt]

variable (G) in
/-- **The link reflection of gauge fields as a transformation** of the link configurations
(Georgii (5.1)): the links move by `linkReflAt` and those of direction `k` are inverted. It acts
on configurations as `gaugeReflAt` (`gaugeReflectionAt_toFun`). -/
@[expose]
def gaugeReflectionAt [MeasurableSpace G] [MeasurableInv G] (N : ℕ) (k : Fin d) :
    GibbsMeasure.Transformation (LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) G where
  sites := linkReflAt N k
  spin l := if l.dir = k then MeasurableEquiv.inv G else MeasurableEquiv.refl G

theorem gaugeReflectionAt_toFun [MeasurableSpace G] [MeasurableInv G] (k : Fin d)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    (gaugeReflectionAt G N k).toFun U = gaugeReflAt N k U := by
  funext ⟨x, σ⟩
  by_cases h : σ = k
  · subst h
    simp [GibbsMeasure.Transformation.toFun, gaugeReflectionAt, linkReflAt, gaugeReflAt]
  · simp [GibbsMeasure.Transformation.toFun, gaugeReflectionAt, linkReflAt, gaugeReflAt, h]

theorem squareHolonomy_gaugeReflAt_of_ne {k μ ν : Fin d} (hμ : μ ≠ k) (hν : ν ≠ k)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) (x : Fin d → ZMod (2 * N)) :
    squareHolonomy (Pi.single · 1) (gaugeReflAt N k U) x μ ν =
      squareHolonomy (Pi.single · 1) U (torusReflAt N k x) μ ν := by
  simp only [squareHolonomy, gaugeReflAt, hμ, hν, ite_false, torusReflAt_add_single_of_ne hμ,
    torusReflAt_add_single_of_ne hν]

/-- A square spanning direction `k` is reflected onto the reversed square based at `R x - e_k`, up
to conjugation. -/
theorem squareHolonomy_gaugeReflAt_self {k σ : Fin d} (hσ : σ ≠ k)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) (x : Fin d → ZMod (2 * N)) :
    squareHolonomy (Pi.single · 1) (gaugeReflAt N k U) x k σ =
      (U ⟨torusReflAt N k x - Pi.single k 1, k⟩)⁻¹ *
        (squareHolonomy (Pi.single · 1) U (torusReflAt N k x - Pi.single k 1) k σ)⁻¹ *
          U ⟨torusReflAt N k x - Pi.single k 1, k⟩ := by
  simp only [squareHolonomy, gaugeReflAt, hσ, ite_true, ite_false,
    torusReflAt_add_single_self, torusReflAt_add_single_of_ne hσ, sub_add_cancel,
    add_sub_right_comm]
  group

theorem measurable_gaugeReflAt [MeasurableSpace G] [MeasurableInv G] (k : Fin d) :
    Measurable (gaugeReflAt (G := G) N k) :=
  Measurable.of_eval fun l ↦ by
    unfold gaugeReflAt
    split_ifs
    exacts [(measurable_pi_apply _).inv, measurable_pi_apply _]

/-- The character of a reflected square is that of its mirror image, based at `R x`, or at
`R x - e_k` if the square spans direction `k` (then it is also reversed). -/
theorem re_trace_squareHolonomy_gaugeReflAt (ρ : G →* unitaryGroup n 𝕜) (k : Fin d)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) (x : Fin d → ZMod (2 * N)) {μ ν : Fin d}
    (h : μ ≠ ν) :
    RCLike.re (trace (ρ (squareHolonomy (Pi.single · 1) (gaugeReflAt N k U) x μ ν) :
      Matrix n n 𝕜)) =
      RCLike.re (trace (ρ (squareHolonomy (Pi.single · 1) U (if μ = k ∨ ν = k then
        torusReflAt N k x - Pi.single k 1 else torusReflAt N k x) μ ν) : Matrix n n 𝕜)) := by
  have hinv (y : G) : RCLike.re (trace (ρ y⁻¹ : Matrix n n 𝕜)) =
      RCLike.re (trace (ρ y : Matrix n n 𝕜)) := by
    rw [map_inv, UnitaryGroup.trace_inv, RCLike.star_def, RCLike.conj_re]
  have hconj (c y : G) : RCLike.re (trace (ρ (c⁻¹ * y * c) : Matrix n n 𝕜)) =
      RCLike.re (trace (ρ y : Matrix n n 𝕜)) := by
    have h := UnitaryGroup.trace_mul_mul_inv (ρ c)⁻¹ (ρ y)
    rw [inv_inv] at h
    rw [map_mul, map_mul, map_inv, h]
  by_cases hμ : μ = k
  · subst hμ
    rw [ite_eq_left (Or.inl rfl), squareHolonomy_gaugeReflAt_self (Ne.symm h), hconj, hinv]
  by_cases hν : ν = k
  · subst hν
    rw [ite_eq_left (Or.inr rfl), squareHolonomy_swap, squareHolonomy_swap _ U, hinv, hinv,
      squareHolonomy_gaugeReflAt_self hμ, hconj, hinv]
  · rw [ite_eq_right (by tauto), squareHolonomy_gaugeReflAt_of_ne hμ hν]

/-- The reflection of half-links across `x_k = -1/2`. The link `l = ⟨x, μ⟩` is split at its
midpoint into `.inl l`, ending at `x`, and `.inr l`, ending at `x + e_μ`; the reflection maps them
onto the halves of the reflected link, exchanging the two kinds on the links of direction `k`,
which it reverses. It fixes no half-link, and it maps far ends by `R` (`halfLinkReflAt_end`). -/
@[expose]
def halfLinkReflAt (N : ℕ) (k : Fin d) :
    LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ≃
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) :=
  Function.Involutive.toPerm
    (Sum.elim (fun l ↦ if l.dir = k then .inr ⟨torusReflAt N k l.site - Pi.single k 1, k⟩
        else .inl ⟨torusReflAt N k l.site, l.dir⟩)
      fun l ↦ if l.dir = k then .inl ⟨torusReflAt N k l.site - Pi.single k 1, k⟩
        else .inr ⟨torusReflAt N k l.site, l.dir⟩) <| by
    rintro (⟨x, μ⟩ | ⟨x, μ⟩) <;> by_cases hμ : μ = k <;>
      simp [hμ, torusReflAt_sub_single_self, torusReflAt_torusReflAt]

theorem halfLinkReflAt_inl_self (k : Fin d) (x : Fin d → ZMod (2 * N)) :
    halfLinkReflAt N k (.inl ⟨x, k⟩) = .inr ⟨torusReflAt N k x - Pi.single k 1, k⟩ := by
  simp [halfLinkReflAt, Function.Involutive.coe_toPerm]

theorem halfLinkReflAt_inr_self (k : Fin d) (x : Fin d → ZMod (2 * N)) :
    halfLinkReflAt N k (.inr ⟨x, k⟩) = .inl ⟨torusReflAt N k x - Pi.single k 1, k⟩ := by
  simp [halfLinkReflAt, Function.Involutive.coe_toPerm]

theorem halfLinkReflAt_inl_of_ne {k μ : Fin d} (h : μ ≠ k) (x : Fin d → ZMod (2 * N)) :
    halfLinkReflAt N k (.inl ⟨x, μ⟩) = .inl ⟨torusReflAt N k x, μ⟩ := by
  simp [halfLinkReflAt, Function.Involutive.coe_toPerm, h]

theorem halfLinkReflAt_inr_of_ne {k μ : Fin d} (h : μ ≠ k) (x : Fin d → ZMod (2 * N)) :
    halfLinkReflAt N k (.inr ⟨x, μ⟩) = .inr ⟨torusReflAt N k x, μ⟩ := by
  simp [halfLinkReflAt, Function.Involutive.coe_toPerm, h]

/-- The far end of a reflected half-link is the reflected far end. -/
theorem halfLinkReflAt_end (k : Fin d)
    (z : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) :
    Sum.elim LatticeLink.site (fun l ↦ l.site + Pi.single l.dir 1) (halfLinkReflAt N k z) =
      torusReflAt N k (Sum.elim LatticeLink.site (fun l ↦ l.site + Pi.single l.dir 1) z) := by
  rcases z with ⟨x, μ⟩ | ⟨x, μ⟩ <;> by_cases hμ : μ = k
  · subst hμ
    simp [halfLinkReflAt_inl_self]
  · simp [halfLinkReflAt_inl_of_ne hμ]
  · subst hμ
    simp [halfLinkReflAt_inr_self, torusReflAt_add_single_self]
  · simp [halfLinkReflAt_inr_of_ne hμ, torusReflAt_add_single_of_ne hμ]

/-- Gluing half-links commutes with the reflections: `Φ (V ∘ r) = Θ (Φ V)` for
`Φ V l = (V (.inl l))⁻¹ * V (.inr l)`. -/
theorem inv_mul_comp_halfLinkReflAt (k : Fin d)
    (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) →
      G) :
    (fun l ↦ ((V ∘ halfLinkReflAt N k) (.inl l))⁻¹ * (V ∘ halfLinkReflAt N k) (.inr l)) =
      gaugeReflAt N k fun l ↦ (V (.inl l))⁻¹ * V (.inr l) := by
  funext ⟨x, μ⟩
  by_cases hμ : μ = k
  · subst hμ
    simp [halfLinkReflAt_inl_self, halfLinkReflAt_inr_self, gaugeReflAt, _root_.mul_inv_rev]
  · simp [halfLinkReflAt_inl_of_ne hμ, halfLinkReflAt_inr_of_ne hμ, gaugeReflAt, hμ]

/-- The reflection of the plaquettes `⟨x, μ, ν⟩`, `μ < ν`, across `x_k = -1/2`: the image is
based at `R x - e_k` if the plaquette spans direction `k` (it is then reversed), else at `R x`.
The fixed plaquettes are those cut by the plane (`plaquetteReflAt_eq_self`). -/
@[expose]
def plaquetteReflAt (N : ℕ) (k : Fin d) :
    LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d) ≃
      LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d) :=
  Function.Involutive.toPerm (fun p ↦ ⟨if p.dir1 = k ∨ p.dir2 = k then
    torusReflAt N k p.site - Pi.single k 1 else torusReflAt N k p.site, p.dir1, p.dir2,
      p.dir1_lt_dir2⟩) <| by
    rintro ⟨x, μ, ν, h⟩
    by_cases hμν : μ = k ∨ ν = k <;>
      simp [hμν, torusReflAt_sub_single_self, torusReflAt_torusReflAt]

theorem plaquetteReflAt_apply (k : Fin d) (x : Fin d → ZMod (2 * N)) {μ ν : Fin d} (h : μ < ν) :
    plaquetteReflAt N k ⟨x, μ, ν, h⟩ = ⟨if μ = k ∨ ν = k then
      torusReflAt N k x - Pi.single k 1 else torusReflAt N k x, μ, ν, h⟩ :=
  rfl

/-- A plaquette fixed by the reflection spans direction `k` and has `R x - e_k = x`: it is cut
by the plane. -/
theorem plaquetteReflAt_eq_self [NeZero N] {k : Fin d} {x : Fin d → ZMod (2 * N)} {μ ν : Fin d}
    {h : μ < ν} (hp : plaquetteReflAt N k ⟨x, μ, ν, h⟩ = ⟨x, μ, ν, h⟩) :
    (μ = k ∨ ν = k) ∧ torusReflAt N k x - Pi.single k 1 = x := by
  have h' := congrArg LatticePlaquette.site hp
  rw [plaquetteReflAt_apply] at h'
  by_cases hμν : μ = k ∨ ν = k
  · simp only [ite_eq_left hμν] at h'
    exact ⟨hμν, h'⟩
  · simp only [ite_eq_right hμν] at h'
    have h'' := torusReflAt_mem_filter_iff (k := k) (i := x)
    rw [h'] at h''
    exact absurd h'' iff_not_self

/-- Off the plane, the reflection exchanges the plaquettes with both extreme corners in the half
`x_k < N` and those with neither. -/
theorem val_lt_and_iff_of_plaquetteReflAt_ne [NeZero N] {k : Fin d} {x : Fin d → ZMod (2 * N)}
    {μ ν : Fin d} {h : μ < ν} (hp : plaquetteReflAt N k ⟨x, μ, ν, h⟩ ≠ ⟨x, μ, ν, h⟩) :
    ((x k).val < N ∧ ((x + Pi.single μ 1 + Pi.single ν 1 : Fin d → ZMod (2 * N)) k).val < N) ↔
      ¬(((plaquetteReflAt N k ⟨x, μ, ν, h⟩).site k).val < N ∧
        (((plaquetteReflAt N k ⟨x, μ, ν, h⟩).site + Pi.single μ 1 + Pi.single ν 1 :
          Fin d → ZMod (2 * N)) k).val < N) := by
  have hk {σ : Fin d} (hσ : σ ≠ k) (y : Fin d → ZMod (2 * N)) :
      (y + Pi.single σ 1 : Fin d → ZMod (2 * N)) k = y k := by
    simp [Ne.symm hσ]
  rw [plaquetteReflAt_apply]
  by_cases hμν : μ = k ∨ ν = k
  · have hk₁ (y : Fin d → ZMod (2 * N)) : (y + Pi.single μ 1 + Pi.single ν 1 :
        Fin d → ZMod (2 * N)) k = (y + Pi.single k 1 : Fin d → ZMod (2 * N)) k := by
      rcases hμν with rfl | rfl
      · exact hk h.ne' _
      · rw [add_right_comm]
        exact hk h.ne _
    -- not cut, else fixed
    have hc : (x k).val < N ↔ ((x + Pi.single k 1 : Fin d → ZMod (2 * N)) k).val < N := by
      by_contra hc
      refine hp ?_
      rw [plaquetteReflAt_apply, ite_eq_left hμν]
      have h₂ := ZMod.two_mul_add_one_eq_zero_of_not_iff (N := N) (z := x k)
        (by rwa [Pi.add_apply, Pi.single_eq_same] at hc)
      congr 1
      funext i
      by_cases hi : i = k
      · subst hi
        simp only [Pi.sub_apply, torusReflAt_apply_self, Pi.single_eq_same]
        linear_combination -h₂
      · simp [torusReflAt_apply_of_ne hi, hi]
    simp only
    rw [ite_eq_left hμν, hk₁, hk₁, sub_add_cancel, ← torusReflAt_add_single_self,
      torusReflAt_mem_filter_iff, torusReflAt_mem_filter_iff]
    tauto
  · have hμ : μ ≠ k := fun hμ ↦ hμν (.inl hμ)
    have hν : ν ≠ k := fun hν ↦ hμν (.inr hν)
    simp only
    rw [ite_eq_right hμν, hk hν, hk hμ, hk hν, hk hμ, torusReflAt_mem_filter_iff]
    tauto

/-- The path through the positive half of a plaquette `⟨x, k, σ⟩` cut by the plane, in
half-link variables (`U l = (a l)⁻¹ * b l`, `a = V ∘ .inl`, `b = V ∘ .inr`):
`a ⟨x, k⟩ U ⟨x, σ⟩ a ⟨x + e_σ, k⟩⁻¹` if `x` is in the half `x_k < N`, else
`b ⟨x, k⟩ U ⟨x + e_k, σ⟩ b ⟨x + e_σ, k⟩⁻¹`. -/
@[expose]
def cutPath (N : ℕ) (k : Fin d) (x : Fin d → ZMod (2 * N)) (σ : Fin d)
    (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) →
      G) : G :=
  if (x k).val < N then
    V (.inl ⟨x, k⟩) * ((V (.inl ⟨x, σ⟩))⁻¹ * V (.inr ⟨x, σ⟩)) * (V (.inl ⟨x + Pi.single σ 1, k⟩))⁻¹
  else V (.inr ⟨x, k⟩) * ((V (.inl ⟨x + Pi.single k 1, σ⟩))⁻¹ * V (.inr ⟨x + Pi.single k 1, σ⟩)) *
    (V (.inr ⟨x + Pi.single σ 1, k⟩))⁻¹

theorem measurable_cutPath [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (k : Fin d)
    (x : Fin d → ZMod (2 * N)) (σ : Fin d) : Measurable (cutPath (G := G) N k x σ) := by
  unfold cutPath
  split_ifs <;> fun_prop

/-- The cut path runs in the positive half: it sees only half-links ending in `x_k < N`. -/
theorem dependsOn_cutPath [NeZero N] {k σ : Fin d} (hσ : σ ≠ k) {x : Fin d → ZMod (2 * N)}
    (hx : torusReflAt N k x - Pi.single k 1 = x) :
    DependsOn (cutPath (G := G) N k x σ)
      {z | (Sum.elim LatticeLink.site (fun l ↦ l.site + Pi.single l.dir 1) z k).val < N} := by
  intro V V' h
  have hk {τ : Fin d} (hτ : τ ≠ k) (y : Fin d → ZMod (2 * N)) :
      (y + Pi.single τ 1 : Fin d → ZMod (2 * N)) k = y k := by
    simp [Ne.symm hτ]
  have hpos := torusReflAt_mem_filter_iff (k := k) (i := x + Pi.single k 1)
  rw [torusReflAt_add_single_self, hx] at hpos
  unfold cutPath
  by_cases hx₀ : (x k).val < N
  · have h₁ : ((x + Pi.single σ 1 : Fin d → ZMod (2 * N)) k).val < N := by rwa [hk hσ]
    rw [ite_eq_left hx₀, ite_eq_left hx₀, h (.inl ⟨x, k⟩) hx₀, h (.inl ⟨x, σ⟩) hx₀,
      h (.inr ⟨x, σ⟩) h₁, h (.inl ⟨x + Pi.single σ 1, k⟩) h₁]
  · have h₁ : ((x + Pi.single k 1 : Fin d → ZMod (2 * N)) k).val < N := by tauto
    have h₂ : ((x + Pi.single k 1 + Pi.single σ 1 : Fin d → ZMod (2 * N)) k).val < N := by
      rwa [hk hσ]
    have h₃ : ((x + Pi.single σ 1 + Pi.single k 1 : Fin d → ZMod (2 * N)) k).val < N := by
      rwa [add_right_comm]
    rw [ite_eq_right hx₀, ite_eq_right hx₀, h (.inr ⟨x, k⟩) h₁,
      h (.inl ⟨x + Pi.single k 1, σ⟩) h₁, h (.inr ⟨x + Pi.single k 1, σ⟩) h₂,
      h (.inr ⟨x + Pi.single σ 1, k⟩) h₃]

/-- **A square across the plane is a Gram term.** If `⟨x, k, σ⟩` is cut (`R x - e_k = x`), its
holonomy in half-link variables is conjugate to `g V * (g (V ∘ r))⁻¹` or to its inverse, for the
cut path `g = cutPath N k x σ`; the characters agree. -/
theorem re_trace_squareHolonomy_of_cut (ρ : G →* unitaryGroup n 𝕜) {k σ : Fin d} (hσ : σ ≠ k)
    {x : Fin d → ZMod (2 * N)} (hx : torusReflAt N k x - Pi.single k 1 = x)
    (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) →
      G) :
    RCLike.re (trace (ρ (squareHolonomy (Pi.single · 1) (fun l ↦ (V (.inl l))⁻¹ * V (.inr l))
      x k σ) : Matrix n n 𝕜)) = RCLike.re (trace (ρ (cutPath N k x σ V *
        (cutPath N k x σ (V ∘ halfLinkReflAt N k))⁻¹) : Matrix n n 𝕜)) := by
  have hinv (y : G) : RCLike.re (trace (ρ y⁻¹ : Matrix n n 𝕜)) =
      RCLike.re (trace (ρ y : Matrix n n 𝕜)) := by
    rw [map_inv, UnitaryGroup.trace_inv, RCLike.star_def, RCLike.conj_re]
  have hconj (c y : G) : RCLike.re (trace (ρ (c⁻¹ * y * c) : Matrix n n 𝕜)) =
      RCLike.re (trace (ρ y : Matrix n n 𝕜)) := by
    have h := UnitaryGroup.trace_mul_mul_inv (ρ c)⁻¹ (ρ y)
    rw [inv_inv] at h
    rw [map_mul, map_mul, map_inv, h]
  have hRx : torusReflAt N k x = x + Pi.single k 1 := eq_add_of_sub_eq hx
  have hRx' : torusReflAt N k (x + Pi.single k 1) = x := by
    rw [torusReflAt_add_single_self, hx]
  have hxσ : torusReflAt N k (x + Pi.single σ 1) - Pi.single k 1 = x + Pi.single σ 1 := by
    rw [torusReflAt_add_single_of_ne hσ, add_sub_right_comm, hx]
  by_cases hx₀ : (x k).val < N
  · have key : cutPath N k x σ V * (cutPath N k x σ (V ∘ halfLinkReflAt N k))⁻¹ =
        (V (.inl ⟨x, k⟩))⁻¹⁻¹ * (squareHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) x k σ)⁻¹ * (V (.inl ⟨x, k⟩))⁻¹ := by
      simp only [cutPath, ite_eq_left hx₀, Function.comp_apply, halfLinkReflAt_inl_self,
        halfLinkReflAt_inl_of_ne hσ, halfLinkReflAt_inr_of_ne hσ, hxσ, hRx, add_sub_cancel_right,
        squareHolonomy]
      group
    rw [key, hconj, hinv]
  · have key : cutPath N k x σ V * (cutPath N k x σ (V ∘ halfLinkReflAt N k))⁻¹ =
        (V (.inl ⟨x, k⟩))⁻¹⁻¹ * squareHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) x k σ * (V (.inl ⟨x, k⟩))⁻¹ := by
      simp only [cutPath, ite_eq_right hx₀, Function.comp_apply, halfLinkReflAt_inr_self,
        halfLinkReflAt_inl_of_ne hσ, halfLinkReflAt_inr_of_ne hσ, hxσ, hx, hRx',
        squareHolonomy]
      group
    rw [key, hconj]

/-- **Link reflection positivity in half-link variables.** Split every link of `(ℤ/2N)ᵈ` at its
midpoint, `U l = (V (.inl l))⁻¹ * V (.inr l)`, with independent half-links of a finite law `ν`.
Then `0 ≤ ∫ conj (F (V ∘ r)) * F V * exp (β * ∑ₚ re tr ρ (U_p))` for `β ≥ 0`,
`r = halfLinkReflAt N k`, and every bounded `F` of the half-links ending in `x_k < N`: the
plaquettes across the plane are cut (`re_trace_squareHolonomy_of_cut`) and
`integral_pi_conj_comp_mul_mul_exp_re_trace_nonneg` applies. No invariance of `ν` is used. -/
theorem integral_conj_halfLinkReflAt_mul_mul_exp_re_trace_nonneg [NeZero N] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {ν : Measure G} [IsFiniteMeasure ν] (k : Fin d)
    (ρ : G →* unitaryGroup n 𝕜) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j)
    {β : ℝ} (hβ : 0 ≤ β)
    {F : (LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d)
      → G) → 𝕜} (hF : Measurable F)
    (hFP : DependsOn F
      {z | (Sum.elim LatticeLink.site (fun l ↦ l.site + Pi.single l.dir 1) z k).val < N})
    {C : ℝ} (hC : ∀ V, ‖F V‖ ≤ C) :
    0 ≤ ∫ V, conj (F (V ∘ halfLinkReflAt N k)) * F V *
      Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜))) ∂Measure.pi fun _ ↦ ν := by
  have hk {σ : Fin d} (hσ : σ ≠ k) (y : Fin d → ZMod (2 * N)) :
      (y + Pi.single σ 1 : Fin d → ZMod (2 * N)) k = y k := by
    simp [Ne.symm hσ]
  -- the positive half of the half-links
  have hΦm : Measurable fun (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G)
      (l : LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ↦ (V (.inl l))⁻¹ * V (.inr l) :=
    Measurable.of_eval fun l ↦ (measurable_pi_apply _).inv.mul (measurable_pi_apply _)
  let P' : Set (LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) :=
    {z | (Sum.elim LatticeLink.site (fun l ↦ l.site + Pi.single l.dir 1) z k).val < N}
  have hP' : ∀ z, halfLinkReflAt N k z ≠ z → (z ∈ P' ↔ halfLinkReflAt N k z ∉ P') := fun z _ ↦ by
    simp only [P', Set.mem_ofPred_eq, halfLinkReflAt_end, torusReflAt_mem_filter_iff, not_not]
  have hΦP (l : LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) (h₁ : (l.site k).val < N)
      (h₂ : ((l.site + Pi.single l.dir 1 : Fin d → ZMod (2 * N)) k).val < N)
      {V V' : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
        LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G}
      (h : ∀ z ∈ P', V z = V' z) :
      (V (.inl l))⁻¹ * V (.inr l) = (V' (.inl l))⁻¹ * V' (.inr l) := by
    rw [h (.inl l) h₁, h (.inr l) h₂]
  -- the plaquettes of the closed positive half see only positive half-links
  let Q : Set (LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d)) :=
    {p | (p.site k).val < N ∧
      ((p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 : Fin d → ZMod (2 * N)) k).val < N}
  have hs : ∀ p, plaquetteReflAt N k p ≠ p → (p ∈ Q ↔ plaquetteReflAt N k p ∉ Q) := by
    rintro ⟨x, μ, ν, hμν⟩ hp
    exact val_lt_and_iff_of_plaquetteReflAt_ne hp
  have hQ : ∀ p ∈ Q,
      DependsOn (fun V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
        LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G ↦
          plaquetteHolonomy (Pi.single · 1) (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) P' := by
    rintro ⟨x, μ, ν, hμν⟩ ⟨h₁, h₂⟩ V V' h
    have h₃ : ((x + Pi.single μ 1 : Fin d → ZMod (2 * N)) k).val < N := by
      by_cases hμ : μ = k
      · rwa [hk (hμ ▸ hμν.ne')] at h₂
      · rwa [hk hμ]
    have h₄ : ((x + Pi.single ν 1 : Fin d → ZMod (2 * N)) k).val < N := by
      by_cases hν : ν = k
      · rwa [add_right_comm, hk (hν ▸ hμν.ne)] at h₂
      · rwa [hk hν]
    have h₅ : ((x + Pi.single ν 1 + Pi.single μ 1 : Fin d → ZMod (2 * N)) k).val < N := by
      rwa [add_right_comm]
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hΦP ⟨x, μ⟩ h₁ h₃ h, hΦP ⟨x + Pi.single μ 1, ν⟩ h₃ h₂ h,
      hΦP ⟨x + Pi.single ν 1, μ⟩ h₄ h₅ h, hΦP ⟨x, ν⟩ h₁ h₄ h]
  -- off the plane, plaquettes are reflected; on it, they are cut
  have hsQ : ∀ p ∈ Q,
      ∀ V, RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) (plaquetteReflAt N k p)) : Matrix n n 𝕜)) =
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ ((V ∘ halfLinkReflAt N k) (.inl l))⁻¹ * (V ∘ halfLinkReflAt N k) (.inr l)) p) :
          Matrix n n 𝕜)) := by
    rintro ⟨x, μ, ν, hμν⟩ - V
    rw [inv_mul_comp_halfLinkReflAt]
    exact (re_trace_squareHolonomy_gaugeReflAt ρ k _ x hμν.ne).symm
  have hcut : ∀ p, plaquetteReflAt N k p = p → ∀ V,
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) : Matrix n n 𝕜)) =
      RCLike.re (trace (ρ (cutPath N k p.site (if p.dir1 = k then p.dir2 else p.dir1) V *
        (cutPath N k p.site (if p.dir1 = k then p.dir2 else p.dir1)
          (V ∘ halfLinkReflAt N k))⁻¹) : Matrix n n 𝕜)) := by
    rintro ⟨x, μ, ν, hμν⟩ hp V
    obtain ⟨hμν', hx⟩ := plaquetteReflAt_eq_self hp
    by_cases hμ : μ = k
    · subst hμ
      rw [ite_eq_left rfl]
      exact re_trace_squareHolonomy_of_cut ρ hμν.ne' hx V
    · obtain rfl := hμν'.resolve_left hμ
      rw [ite_eq_right hμ]
      change RCLike.re (trace (ρ (squareHolonomy _ _ x μ ν) : Matrix n n 𝕜)) = _
      rw [squareHolonomy_swap, map_inv, UnitaryGroup.trace_inv, RCLike.star_def, RCLike.conj_re]
      exact re_trace_squareHolonomy_of_cut ρ hμ hx V
  have hholm (p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d)) :
      Measurable fun V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
        LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G ↦
          plaquetteHolonomy (Pi.single · 1) (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p :=
    (measurable_plaquetteHolonomy _ p).comp hΦm
  have hgP : ∀ p, plaquetteReflAt N k p = p → p ∉ Q →
      DependsOn (cutPath (G := G) N k p.site (if p.dir1 = k then p.dir2 else p.dir1)) P' := by
    rintro ⟨x, μ, ν, hμν⟩ hp -
    obtain ⟨hμν', hx⟩ := plaquetteReflAt_eq_self hp
    refine dependsOn_cutPath ?_ hx
    split_ifs with hμ
    · exact hμ ▸ hμν.ne'
    · exact hμ
  have h := integral_pi_conj_comp_mul_mul_exp_re_trace_nonneg (ν := fun _ ↦ ν)
    (halfLinkReflAt N k) (fun _ ↦ rfl) hP' ρ hρ
    (hol := fun p V ↦ plaquetteHolonomy (Pi.single · 1) (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p)
    hholm (plaquetteReflAt N k) (Q := Q) hs hQ
  replace h := h hsQ (g := fun p ↦ cutPath N k p.site (if p.dir1 = k then p.dir2 else p.dir1))
    (fun p _ _ ↦ measurable_cutPath k _ _) hgP (fun p hp _ ↦ hcut p hp) hβ
    hF hFP hC
  exact h

/-- **Link reflection positivity of the Wilson weight on the cubic torus** (Osterwalder–Seiler).
On `(ℤ/2N)ᵈ` with independent links of law `ν`, a left-invariant probability (Haar measure of a
compact group), `0 ≤ ∫ conj (F (Θ U)) * F U * exp (β * ∑ₚ re tr ρ (U_p))` for `β ≥ 0`,
`Θ = gaugeReflAt N k`, and every bounded `F` of the links of the closed half `0 ≤ x_k ≤ N - 1`.
`Θ` reverses the links crossing `x_k = -1/2` in place, so it is not a permutation of coordinates;
splitting each link at its midpoint, `U l = a⁻¹ * b` with `a`, `b` independent of law `ν`
(`measurePreserving_pi_sum_inv_mul`), it becomes the fixed-point-free permutation
`halfLinkReflAt`, the plaquettes across the plane are cut
(`re_trace_squareHolonomy_of_cut`), and
`integral_conj_halfLinkReflAt_mul_mul_exp_re_trace_nonneg` applies. -/
theorem integral_conj_gaugeReflAt_mul_mul_exp_re_trace_nonneg [NeZero N] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (k : Fin d) (ρ : G →* unitaryGroup n 𝕜)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j) {β : ℝ} (hβ : 0 ≤ β)
    {F : (LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) → 𝕜} (hF : Measurable F)
    (hFP : DependsOn F
      {l | (l.site k).val < N ∧ ((l.site + Pi.single l.dir 1 : Fin d → ZMod (2 * N)) k).val < N})
    {C : ℝ} (hC : ∀ U, ‖F U‖ ≤ C) :
    0 ≤ ∫ U, conj (F (gaugeReflAt N k U)) * F U *
      Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n n 𝕜)))
          ∂Measure.pi fun _ ↦ ν := by
  have hΦ := measurePreserving_pi_sum_inv_mul (ι := LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ν
  have hΦm := hΦ.measurable
  have h := integral_conj_halfLinkReflAt_mul_mul_exp_re_trace_nonneg (ν := ν) k ρ hρ hβ
    (F := fun V ↦ F fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) (hF.comp hΦm)
    (fun V V' h ↦ hFP fun l hl ↦ by rw [h (.inl l) hl.1, h (.inr l) hl.2]) fun V ↦ hC _
  have hfm : Measurable fun U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G ↦
      conj (F (gaugeReflAt N k U)) * F U *
        (Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n n 𝕜))) : 𝕜) := by
    have hc : Measurable (starRingEnd 𝕜) := RCLike.continuous_conj.measurable
    exact ((hc.comp (hF.comp (measurable_gaugeReflAt k))).mul hF).mul
      (RCLike.continuous_ofReal.measurable.comp (Real.measurable_exp.comp (measurable_const.mul
        (Finset.measurable_sum _ fun p _ ↦ RCLike.continuous_re.measurable.comp
          (Finset.measurable_sum _ fun i _ ↦ (hρ i i).comp
            (measurable_plaquetteHolonomy _ p))))))
  rw [← hΦ.map_eq, integral_map hΦm.aemeasurable hfm.aestronglyMeasurable]
  simpa only [inv_mul_comp_halfLinkReflAt] using h

end CubicTorus

end LatticeGauge
