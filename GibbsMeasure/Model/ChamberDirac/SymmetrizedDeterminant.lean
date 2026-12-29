/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalDeterminant
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import GibbsMeasure.Mathlib.Analysis.Complex.BranchLogRoot

/-!
# The symmetrized determinant terms at complex connections

FBM1 Propositions 6.1 and 6.2 for the symmetrized terms
`E^d(A) = ¼ (Ẽ(A) + Ẽ(-A) + conj Ẽ(Ā) + conj Ẽ(-Ā))` of a function `Ẽ` of complex connections
`A : E → ℂ` (`symmetrizedTerm`, through `fourTermMean`):

* `symmetrizedTerm_neg`, `conj_symmetrizedTerm_star`: `E^d` is even, `E^d(-A) = E^d(A)`, and real
  in the analytic sense, `conj E^d(Ā) = E^d(A)`; at a real connection it is real
  (`symmetrizedTerm_of_star_eq`).
* `differentiableOn_symmetrizedTerm`: along a holomorphic curve `t ↦ A(t)` on a conjugation
  invariant open set, `E^d(A(t))` is holomorphic if `Ẽ` is along the four curves `±A(t)`,
  `±conj A(conj t)` (`conj ∘ f ∘ conj` is holomorphic, `differentiableAt_conj_conj_iff`).
* `norm_symmetrizedTerm_add_sub_le`: FBM1 Proposition 6.2 for `f(t) = E^d(t B + 𝒞)`: if
  `|E^d(𝒞)|, |E^d(B + 𝒞)| ≤ C e^{-(κ+1) d}` and, when `d ≤ v/4`, `Ẽ` is holomorphic and bounded by
  `C e^{-(κ+1) d}` along the four curves `±(t B + 𝒞)`, `±(t B̄ + 𝒞̄)` on the disc
  `|t| < e^{-1/4}/4`, then `|E^d(B + 𝒞) - E^d(𝒞)| ≤ 8 C e^{1/4} e^{-κ d}`
  (`norm_sub_le_eight_mul_rpow_quarter_mul_exp`).
* `symmetrizedTerm_sub_symmetrizedTerm_zero`, `div_eq_exp_sum_symmetrizedTerm_sub`: FBM1's signed
  quotient (local-determinant-quotient, second identity). If `δZ(A) = c₀ exp L(A)` on a
  preconnected set `V ∋ 0` closed under `A ↦ -A`, `A ↦ Ā`, with `c₀ ≠ 0` real, `L` continuous on
  `V`, `δZ(-A) = δZ(A)` and `conj δZ(Ā) = δZ(A)`, then
  `δZ(A)/δZ(0) = exp (∑_X (E^d(X, A) - E^d(X, 0)))` for `L = ∑_X Ẽ(X, ·)`: the differences
  `L(-A) - L(A)`, `conj L(Ā) - L(A)` are continuous with values in `2πiℤ`
  (`Complex.exp_eq_one_iff`), hence constant (`IsPreconnected.constant_of_mapsTo`), and cancel.
  No branch of the logarithm of the complex determinant is chosen.
  `symmetrizedTerm_sub_symmetrizedTerm_zero_of_segment`,
  `div_eq_exp_sum_symmetrizedTerm_sub_of_segment`: the same on a star-shaped set with
  continuity of `L` only along the rays `t ↦ L(t A)`, `t ∈ [0, 1]` (the differences are
  constant on the segment); the chamber instance is `coarseDetC_div_eq_exp` of
  `Model/ChamberDirac/NestedPhase`.

The chamber instances of the hypotheses are `Model/ChamberDirac/BlockedComplex` (holomorphy and
the bound along curves of complex connections near a real one) and
`det_coarse_eq_mul_exp_sum_localDeterminantC` (the first identity at complex connections).

Also here (homes of inputs): `not_div_eq_exp_symmetrizedTerm_of_ne` (the symmetrized quotient fails
at `A` or `-A` when `δZ(A) ≠ δZ(-A)`).

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Propositions 6.1 and 6.2.
-/

@[expose] public section

noncomputable section

open Finset Complex Metric Set Filter

namespace AffineSignedPerm

variable {E : Type*}

/-- **FBM1's symmetrized term** `E^d(A) = ¼ (Ẽ(A) + Ẽ(-A) + conj Ẽ(Ā) + conj Ẽ(-Ā))` of a function
`Ẽ` of complex connections `A : E → ℂ`. -/
def symmetrizedTerm (e : (E → ℂ) → ℂ) (A : E → ℂ) : ℂ :=
  fourTermMean (e A) (e (-A)) (e (star A)) (e (-star A))

/-- **`E^d` is even** (FBM1 Proposition 6.1). -/
theorem symmetrizedTerm_neg (e : (E → ℂ) → ℂ) (A : E → ℂ) :
    symmetrizedTerm e (-A) = symmetrizedTerm e A := by
  simp only [symmetrizedTerm, fourTermMean, neg_neg, star_neg]
  ring

/-- **`E^d` is real in the analytic sense** (FBM1 Proposition 6.1): `conj E^d(Ā) = E^d(A)`. -/
theorem conj_symmetrizedTerm_star (e : (E → ℂ) → ℂ) (A : E → ℂ) :
    starRingEnd ℂ (symmetrizedTerm e (star A)) = symmetrizedTerm e A := by
  simp only [symmetrizedTerm, fourTermMean, star_star, map_div₀, map_add, Complex.conj_conj,
    map_ofNat]
  ring

/-- At a real connection (`Ā = A`) `E^d` is real. -/
theorem symmetrizedTerm_of_star_eq (e : (E → ℂ) → ℂ) {A : E → ℂ} (hA : star A = A) :
    symmetrizedTerm e A = (((e A).re + (e (-A)).re) / 2 : ℝ) := by
  rw [symmetrizedTerm, hA]
  exact fourTermMean_self_self _ _

/-- **`E^d` is additive** in `Ẽ`: the symmetrized term of `∑_X Ẽ(X, ·)` is `∑_X E^d(X, ·)`. -/
theorem symmetrizedTerm_sum {ι : Type*} (s : Finset ι) (e : ι → (E → ℂ) → ℂ) (A : E → ℂ) :
    symmetrizedTerm (fun A ↦ ∑ X ∈ s, e X A) A = ∑ X ∈ s, symmetrizedTerm (e X) A := by
  simp only [symmetrizedTerm, fourTermMean, map_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]

/-! ### Holomorphy and the small-field gain -/

/-- **`E^d` is holomorphic along holomorphic curves** (FBM1 Proposition 6.1): on a conjugation
invariant open set `U`, if `Ẽ` is holomorphic along the curves `t ↦ ±A(t)` and
`t ↦ ±conj A(conj t)`, then `t ↦ E^d(A(t))` is holomorphic. -/
theorem differentiableOn_symmetrizedTerm {e : (E → ℂ) → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : ∀ t ∈ U, starRingEnd ℂ t ∈ U) {A : ℂ → E → ℂ}
    (h₁ : DifferentiableOn ℂ (fun t ↦ e (A t)) U) (h₂ : DifferentiableOn ℂ (fun t ↦ e (-A t)) U)
    (h₃ : DifferentiableOn ℂ (fun t ↦ e (star (A (starRingEnd ℂ t)))) U)
    (h₄ : DifferentiableOn ℂ (fun t ↦ e (-star (A (starRingEnd ℂ t)))) U) :
    DifferentiableOn ℂ (fun t ↦ symmetrizedTerm e (A t)) U := by
  have hcc : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g U →
      DifferentiableOn ℂ (fun t ↦ starRingEnd ℂ (g (starRingEnd ℂ t))) U := fun {g} hg t ht ↦ by
    have h := (hg _ (hUc t ht)).differentiableAt (hU.mem_nhds (hUc t ht))
    exact (differentiableAt_conj_conj_iff.2 h).differentiableWithinAt
  have h₃' := hcc h₃
  have h₄' := hcc h₄
  simp only [Complex.conj_conj] at h₃' h₄'
  simp only [symmetrizedTerm, fourTermMean]
  exact (((h₁.add h₂).add h₃').add h₄').div_const 4

/-- **FBM1 Proposition 6.2 for the symmetrized term**: let `0 < ε`, `256 ε < 1`, `0 ≤ d` and
`|E^d(𝒞)|, |E^d(B + 𝒞)| ≤ C e^{-(κ+1) d}`. If, when `d ≤ -log ε / 4`, `Ẽ` is holomorphic and
bounded by `C e^{-(κ+1) d}` along the four curves `t ↦ ±(t B + 𝒞)`, `t ↦ ±(t B̄ + 𝒞̄)` on the
disc `|t| < e^{-1/4}/4`, then `|E^d(B + 𝒞) - E^d(𝒞)| ≤ 8 C ε^{1/4} e^{-κ d}`: the case
`f(t) = E^d(t B + 𝒞)` of `norm_sub_le_eight_mul_rpow_quarter_mul_exp`. -/
theorem norm_symmetrizedTerm_add_sub_le {e : (E → ℂ) → ℂ} {B 𝒞 : E → ℂ} {ε C κ d : ℝ}
    (hε : 0 < ε) (hε1 : 256 * ε < 1) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (h0 : ‖symmetrizedTerm e 𝒞‖ ≤ C * Real.exp (-((κ + 1) * d)))
    (h1 : ‖symmetrizedTerm e (B + 𝒞)‖ ≤ C * Real.exp (-((κ + 1) * d)))
    (hsmall : d ≤ -Real.log ε / 4 →
      (DifferentiableOn ℂ (fun t : ℂ ↦ e (t • B + 𝒞)) (ball 0 (4 * ε ^ (1 / 4 : ℝ))⁻¹) ∧
        DifferentiableOn ℂ (fun t : ℂ ↦ e (-(t • B + 𝒞))) (ball 0 (4 * ε ^ (1 / 4 : ℝ))⁻¹) ∧
        DifferentiableOn ℂ (fun t : ℂ ↦ e (t • star B + star 𝒞))
          (ball 0 (4 * ε ^ (1 / 4 : ℝ))⁻¹) ∧
        DifferentiableOn ℂ (fun t : ℂ ↦ e (-(t • star B + star 𝒞)))
          (ball 0 (4 * ε ^ (1 / 4 : ℝ))⁻¹)) ∧
      ∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹,
        ‖e (t • B + 𝒞)‖ ≤ C * Real.exp (-((κ + 1) * d)) ∧
        ‖e (-(t • B + 𝒞))‖ ≤ C * Real.exp (-((κ + 1) * d)) ∧
        ‖e (t • star B + star 𝒞)‖ ≤ C * Real.exp (-((κ + 1) * d)) ∧
        ‖e (-(t • star B + star 𝒞))‖ ≤ C * Real.exp (-((κ + 1) * d))) :
    ‖symmetrizedTerm e (B + 𝒞) - symmetrizedTerm e 𝒞‖ ≤
      8 * C * ε ^ (1 / 4 : ℝ) * Real.exp (-(κ * d)) := by
  have hstar : ∀ t : ℂ, star ((starRingEnd ℂ t) • B + 𝒞) = t • star B + star 𝒞 := fun t ↦ by
    rw [star_add, star_smul]
    simp
  have h := norm_sub_le_eight_mul_rpow_quarter_mul_exp (f := fun t : ℂ ↦
    symmetrizedTerm e (t • B + 𝒞)) hε hε1 hC hd (by simpa using h0) (by simpa using h1)
    fun hdv ↦ ?_
  · simpa using h
  obtain ⟨⟨hd₁, hd₂, hd₃, hd₄⟩, hb⟩ := hsmall hdv
  have hball : ∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹,
      starRingEnd ℂ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹ := fun t ht ↦ by
    simpa only [mem_ball, dist_zero_right, Complex.norm_conj] using ht
  refine ⟨differentiableOn_symmetrizedTerm isOpen_ball hball hd₁ hd₂ ?_ ?_, fun t ht ↦ ?_⟩
  · simpa only [hstar] using hd₃
  · simpa only [hstar] using hd₄
  · obtain ⟨b₁, b₂, -, -⟩ := hb t ht
    obtain ⟨-, -, b₃, b₄⟩ := hb (starRingEnd ℂ t) (hball t ht)
    have e₃ : star (t • B + 𝒞) = (starRingEnd ℂ t) • star B + star 𝒞 := by
      rw [← hstar, Complex.conj_conj]
    refine norm_fourTermMean_le b₁ b₂ ?_ ?_
    · rw [e₃]
      exact b₃
    · rw [e₃]
      exact b₄

/-- **The Cauchy step for the symmetrized term**: if `Ẽ` is holomorphic and bounded by `S` along
the four curves `t ↦ ±(t B + 𝒞)`, `t ↦ ±(t B̄ + 𝒞̄)` on the disc `|t| < e^{-1/4}/4`
(`0 < ε`, `256 ε < 1`), then `|E^d(B + 𝒞) - E^d(𝒞)| ≤ 8 ε^{1/4} S`
(`norm_sub_le_eight_mul_rpow_quarter`). -/
theorem norm_symmetrizedTerm_add_sub_le_of_bound {e : (E → ℂ) → ℂ} {B 𝒞 : E → ℂ} {ε S : ℝ}
    (hε : 0 < ε) (hε1 : 256 * ε < 1)
    (hd : ∀ B₀ C₀ : E → ℂ, (B₀ = B ∧ C₀ = 𝒞) ∨ (B₀ = -B ∧ C₀ = -𝒞) ∨
        (B₀ = star B ∧ C₀ = star 𝒞) ∨ (B₀ = -star B ∧ C₀ = -star 𝒞) →
      DifferentiableOn ℂ (fun t : ℂ ↦ e (t • B₀ + C₀)) (ball 0 (4 * ε ^ (1 / 4 : ℝ))⁻¹) ∧
        ∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹, ‖e (t • B₀ + C₀)‖ ≤ S) :
    ‖symmetrizedTerm e (B + 𝒞) - symmetrizedTerm e 𝒞‖ ≤ 8 * ε ^ (1 / 4 : ℝ) * S := by
  have hball : ∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹,
      starRingEnd ℂ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹ := fun t ht ↦ by
    simpa only [mem_ball, dist_zero_right, Complex.norm_conj] using ht
  have hneg : ∀ (t : ℂ) (B₀ C₀ : E → ℂ), -(t • B₀ + C₀) = t • (-B₀) + -C₀ := fun t B₀ C₀ ↦ by
    rw [neg_add, smul_neg]
  have hstar : ∀ t : ℂ, star ((starRingEnd ℂ t) • B + 𝒞) = t • star B + star 𝒞 := fun t ↦ by
    rw [star_add, star_smul]
    simp
  obtain ⟨d₁, b₁⟩ := hd B 𝒞 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨d₂, b₂⟩ := hd (-B) (-𝒞) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨d₃, b₃⟩ := hd (star B) (star 𝒞) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  obtain ⟨d₄, b₄⟩ := hd (-star B) (-star 𝒞) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hf : DifferentiableOn ℂ (fun t : ℂ ↦ symmetrizedTerm e (t • B + 𝒞))
      (ball 0 (4 * ε ^ (1 / 4 : ℝ))⁻¹) := by
    refine differentiableOn_symmetrizedTerm isOpen_ball hball d₁ ?_ ?_ ?_
    · simpa only [hneg] using d₂
    · simpa only [hstar] using d₃
    · simpa only [hstar, hneg] using d₄
  have hS : ∀ t ∈ ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹,
      ‖symmetrizedTerm e (t • B + 𝒞)‖ ≤ S := fun t ht ↦ by
    have e₃ : star (t • B + 𝒞) = (starRingEnd ℂ t) • star B + star 𝒞 := by
      rw [← hstar, Complex.conj_conj]
    refine norm_fourTermMean_le (b₁ t ht) ?_ ?_ ?_
    · rw [hneg]
      exact b₂ t ht
    · rw [e₃]
      exact b₃ _ (hball t ht)
    · rw [e₃, hneg]
      exact b₄ _ (hball t ht)
  have h := norm_sub_le_eight_mul_rpow_quarter hε hε1 hf hS
  simpa using h

/-! ### The signed quotient -/

section Quotient

/-- A continuous function on a preconnected set whose exponential is `1` is constant: the
uniqueness of continuous logarithms `Complex.eqOn_of_exp_comp_eqOn` against a constant. -/
theorem eq_of_exp_eq_one {V : Set (E → ℂ)} (hV : IsPreconnected V) {k : (E → ℂ) → ℂ}
    (hk : ContinuousOn k V) (hk1 : ∀ A ∈ V, exp (k A) = 1) {A A' : E → ℂ} (hA : A ∈ V)
    (hA' : A' ∈ V) : k A = k A' :=
  Complex.eqOn_of_exp_comp_eqOn hV hk continuousOn_const
    (fun B hB ↦ by simp only [Function.comp_apply, hk1 B hB, hk1 A' hA']) hA' rfl hA

/-- **The symmetrized sum differs from `L` by a constant** (FBM1, proof of Proposition 6.1): on a
preconnected set `V ∋ 0` closed under `A ↦ -A` and `A ↦ Ā`, if `L` is continuous on `V` with
`exp L(-A) = exp L(A)` and `exp (conj L(Ā)) = exp L(A)`, then
`E^d_L(A) - E^d_L(0) = L(A) - L(0)`. -/
theorem symmetrizedTerm_sub_symmetrizedTerm_zero {V : Set (E → ℂ)} (hV : IsPreconnected V)
    (h0 : 0 ∈ V) (hVneg : ∀ A ∈ V, -A ∈ V) (hVstar : ∀ A ∈ V, star A ∈ V)
    {L : (E → ℂ) → ℂ} (hL : ContinuousOn L V) (hneg : ∀ A ∈ V, exp (L (-A)) = exp (L A))
    (hstar : ∀ A ∈ V, exp (starRingEnd ℂ (L (star A))) = exp (L A)) {A : E → ℂ} (hA : A ∈ V) :
    symmetrizedTerm L A - symmetrizedTerm L 0 = L A - L 0 := by
  have hLn : ContinuousOn (fun A ↦ L (-A)) V := hL.comp continuous_neg.continuousOn hVneg
  have hLs : ContinuousOn (fun A ↦ starRingEnd ℂ (L (star A))) V :=
    Complex.continuous_conj.comp_continuousOn (hL.comp continuous_star.continuousOn hVstar)
  have hLns : ContinuousOn (fun A ↦ starRingEnd ℂ (L (-star A))) V :=
    Complex.continuous_conj.comp_continuousOn (hL.comp
      (continuous_neg.comp continuous_star).continuousOn fun A hA ↦ hVneg _ (hVstar A hA))
  have hexp : ∀ {a b : ℂ}, exp a = exp b → exp (a - b) = 1 := fun h ↦ by
    rw [exp_sub, h, div_self (exp_ne_zero _)]
  have k₁ := eq_of_exp_eq_one hV (hLn.sub hL) (fun A hA ↦ hexp (hneg A hA)) hA h0
  have k₂ := eq_of_exp_eq_one hV (hLs.sub hL) (fun A hA ↦ hexp (hstar A hA)) hA h0
  have k₃ := eq_of_exp_eq_one hV (hLns.sub hL) (fun A hA ↦ hexp (by
    change exp (starRingEnd ℂ (L (-star A))) = exp (L A)
    rw [← star_neg, hstar _ (hVneg A hA), hneg A hA])) hA h0
  simp only [Pi.sub_apply, neg_zero, star_zero] at k₁ k₂ k₃
  simp only [symmetrizedTerm, fourTermMean, neg_zero, star_zero]
  linear_combination (k₁ + k₂ + k₃) / 4

/-- **FBM1 (local-determinant-quotient), the signed quotient**: if `δZ(A) = c₀ exp (∑_X Ẽ(X, A))`
on a preconnected set `V ∋ 0` closed under `A ↦ -A`, `A ↦ Ā`, with `c₀ ≠ 0` real, the local
terms continuous on `V`, `δZ(-A) = δZ(A)` and `conj δZ(Ā) = δZ(A)`, then
`δZ(A) / δZ(0) = exp (∑_X (E^d(X, A) - E^d(X, 0)))`. -/
theorem div_eq_exp_sum_symmetrizedTerm_sub {V : Set (E → ℂ)} (hV : IsPreconnected V)
    (h0 : 0 ∈ V) (hVneg : ∀ A ∈ V, -A ∈ V) (hVstar : ∀ A ∈ V, star A ∈ V) {ι : Type*}
    (s : Finset ι) {e : ι → (E → ℂ) → ℂ} (he : ∀ X ∈ s, ContinuousOn (e X) V)
    {δZ : (E → ℂ) → ℂ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hc₀r : starRingEnd ℂ c₀ = c₀)
    (hδZ : ∀ A ∈ V, δZ A = c₀ * exp (∑ X ∈ s, e X A))
    (hneg : ∀ A ∈ V, δZ (-A) = δZ A) (hstar : ∀ A ∈ V, starRingEnd ℂ (δZ (star A)) = δZ A)
    {A : E → ℂ} (hA : A ∈ V) :
    δZ A / δZ 0 = exp (∑ X ∈ s, (symmetrizedTerm (e X) A - symmetrizedTerm (e X) 0)) := by
  set L : (E → ℂ) → ℂ := fun A ↦ ∑ X ∈ s, e X A with hLdef
  have hL : ContinuousOn L V := continuousOn_finsetSum _ he
  have hexpL : ∀ A ∈ V, exp (L A) = δZ A / c₀ := fun A hA ↦ by
    rw [hδZ A hA, mul_div_cancel_left₀ _ hc₀]
  have hq := symmetrizedTerm_sub_symmetrizedTerm_zero hV h0 hVneg hVstar hL
    (fun A hA ↦ by rw [hexpL _ (hVneg A hA), hexpL A hA, hneg A hA])
    (fun A hA ↦ by
      rw [exp_conj, hexpL _ (hVstar A hA), map_div₀, hc₀r, hstar A hA, hexpL A hA]) hA
  rw [Finset.sum_sub_distrib, ← symmetrizedTerm_sum, ← symmetrizedTerm_sum, hq, exp_sub,
    hexpL A hA, hexpL 0 h0, div_div_div_cancel_right₀ hc₀]

/-- A function on `[0, 1]`, continuous, with values in `2πiℤ` where `exp = 1`, is constant: the
uniqueness of continuous logarithms `Complex.eqOn_of_exp_comp_eqOn` against a constant. -/
theorem eq_of_exp_eq_one_Icc {k : ℝ → ℂ} (hk : ContinuousOn k (Icc 0 1))
    (hk1 : ∀ t ∈ Icc (0 : ℝ) 1, exp (k t) = 1) : k 1 = k 0 :=
  Complex.eqOn_of_exp_comp_eqOn isPreconnected_Icc hk continuousOn_const
    (fun t ht ↦ by simp only [Function.comp_apply, hk1 t ht, hk1 0 (left_mem_Icc.2 zero_le_one)])
    (left_mem_Icc.2 zero_le_one) rfl (right_mem_Icc.2 zero_le_one)

/-- **The symmetrized sum differs from `L` by a constant, along segments**: on a set `V`
star-shaped at `0` (`t A ∈ V` for `A ∈ V`, `t ∈ [0, 1]`) and closed under `A ↦ -A`, `A ↦ Ā`, if
`L` is continuous along the segments `t ↦ L(t A)` with `exp L(-A) = exp L(A)` and
`exp (conj L(Ā)) = exp L(A)`, then `E^d_L(A) - E^d_L(0) = L(A) - L(0)`. Only continuity along the
rays through `0` is used (FBM1's analytic dependence on one complex parameter). -/
theorem symmetrizedTerm_sub_symmetrizedTerm_zero_of_segment {V : Set (E → ℂ)}
    (hVseg : ∀ A ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, t • A ∈ V) (hVneg : ∀ A ∈ V, -A ∈ V)
    (hVstar : ∀ A ∈ V, star A ∈ V) {L : (E → ℂ) → ℂ}
    (hL : ∀ A ∈ V, ContinuousOn (fun t : ℝ ↦ L (t • A)) (Icc 0 1))
    (hneg : ∀ A ∈ V, exp (L (-A)) = exp (L A))
    (hstar : ∀ A ∈ V, exp (starRingEnd ℂ (L (star A))) = exp (L A)) {A : E → ℂ} (hA : A ∈ V) :
    symmetrizedTerm L A - symmetrizedTerm L 0 = L A - L 0 := by
  have hexp : ∀ {a b : ℂ}, exp a = exp b → exp (a - b) = 1 := fun h ↦ by
    rw [exp_sub, h, div_self (exp_ne_zero _)]
  have hsmul_neg : ∀ t : ℝ, -(t • A) = t • (-A) := fun t ↦ (smul_neg t A).symm
  have hsmul_star : ∀ t : ℝ, star (t • A) = t • star A := fun t ↦ by
    rw [star_smul, star_trivial]
  have hA0 : (0 : ℝ) • A = 0 := zero_smul ℝ A
  have hA1 : (1 : ℝ) • A = A := one_smul ℝ A
  have c₀ := hL A hA
  have c₁ := hL (-A) (hVneg A hA)
  have c₂ := hL (star A) (hVstar A hA)
  have c₃ := hL (-star A) (hVneg _ (hVstar A hA))
  have d₁ : ContinuousOn (fun t : ℝ ↦ L (-(t • A)) - L (t • A)) (Icc 0 1) := by
    simp only [hsmul_neg]
    exact c₁.sub c₀
  have d₂ : ContinuousOn (fun t : ℝ ↦ starRingEnd ℂ (L (star (t • A))) - L (t • A))
      (Icc 0 1) := by
    simp only [hsmul_star]
    exact (Complex.continuous_conj.comp_continuousOn c₂).sub c₀
  have d₃ : ContinuousOn (fun t : ℝ ↦ starRingEnd ℂ (L (-star (t • A))) - L (t • A))
      (Icc 0 1) := by
    simp only [hsmul_star, ← smul_neg]
    exact (Complex.continuous_conj.comp_continuousOn c₃).sub c₀
  have k₁ := eq_of_exp_eq_one_Icc d₁ (fun t ht ↦ hexp (hneg _ (hVseg A hA t ht)))
  have k₂ := eq_of_exp_eq_one_Icc d₂ (fun t ht ↦ hexp (hstar _ (hVseg A hA t ht)))
  have k₃ := eq_of_exp_eq_one_Icc d₃
    (fun t ht ↦ hexp (by
      have h := hVseg A hA t ht
      change exp (starRingEnd ℂ (L (-star (t • A)))) = exp (L (t • A))
      rw [← star_neg, hstar _ (hVneg _ h), hneg _ h]))
  simp only [hA0, hA1, neg_zero, star_zero] at k₁ k₂ k₃
  simp only [symmetrizedTerm, fourTermMean, neg_zero, star_zero]
  linear_combination (k₁ + k₂ + k₃) / 4

/-- **FBM1 (local-determinant-quotient), the signed quotient, along segments**: as
`div_eq_exp_sum_symmetrizedTerm_sub` with continuity of the local terms only along the rays
`t ↦ Ẽ(X, t A)`, `t ∈ [0, 1]`, on a star-shaped set. -/
theorem div_eq_exp_sum_symmetrizedTerm_sub_of_segment {V : Set (E → ℂ)}
    (hVseg : ∀ A ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, t • A ∈ V) (hVneg : ∀ A ∈ V, -A ∈ V)
    (hVstar : ∀ A ∈ V, star A ∈ V) {ι : Type*} (s : Finset ι) {e : ι → (E → ℂ) → ℂ}
    (he : ∀ X ∈ s, ∀ A ∈ V, ContinuousOn (fun t : ℝ ↦ e X (t • A)) (Icc 0 1))
    {δZ : (E → ℂ) → ℂ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hc₀r : starRingEnd ℂ c₀ = c₀)
    (hδZ : ∀ A ∈ V, δZ A = c₀ * exp (∑ X ∈ s, e X A))
    (hneg : ∀ A ∈ V, δZ (-A) = δZ A) (hstar : ∀ A ∈ V, starRingEnd ℂ (δZ (star A)) = δZ A)
    {A : E → ℂ} (hA : A ∈ V) :
    δZ A / δZ 0 = exp (∑ X ∈ s, (symmetrizedTerm (e X) A - symmetrizedTerm (e X) 0)) := by
  have h0 : (0 : E → ℂ) ∈ V := by simpa using hVseg A hA 0 (left_mem_Icc.2 zero_le_one)
  set L : (E → ℂ) → ℂ := fun A ↦ ∑ X ∈ s, e X A with hLdef
  have hL : ∀ A ∈ V, ContinuousOn (fun t : ℝ ↦ L (t • A)) (Icc 0 1) := fun A hA ↦
    continuousOn_finsetSum _ fun X hX ↦ he X hX A hA
  have hexpL : ∀ A ∈ V, exp (L A) = δZ A / c₀ := fun A hA ↦ by
    rw [hδZ A hA, mul_div_cancel_left₀ _ hc₀]
  have hq := symmetrizedTerm_sub_symmetrizedTerm_zero_of_segment hVseg hVneg hVstar hL
    (fun A hA ↦ by rw [hexpL _ (hVneg A hA), hexpL A hA, hneg A hA])
    (fun A hA ↦ by
      rw [exp_conj, hexpL _ (hVstar A hA), map_div₀, hc₀r, hstar A hA, hexpL A hA]) hA
  rw [Finset.sum_sub_distrib, ← symmetrizedTerm_sum, ← symmetrizedTerm_sum, hq, exp_sub,
    hexpL A hA, hexpL 0 h0, div_div_div_cancel_right₀ hc₀]

end Quotient

/-- **The negated quotient**: if `δZ(A + A_χ) ≠ δZ(-A + A_χ)`, then no family `Ẽ` of local terms
satisfies the fixed-character quotient
`δZ(B + A_χ) / δZ(A_χ) = exp (∑_X (E^d_χ(X, B) - E^d_χ(X, 0)))`
at both `B = A` and `B = -A`, `E^d_χ(X, ·)` the four-term average of `Ẽ(X, · + A_χ)` (even in
`B`, `symmetrizedTerm_neg`). -/
theorem not_div_eq_exp_symmetrizedTerm_of_ne {E ι : Type*} (P : Finset ι)
    (Et : ι → (E → ℂ) → ℂ) (δZ : (E → ℂ) → ℂ) {A Aχ : E → ℂ}
    (h : δZ (A + Aχ) ≠ δZ (-A + Aχ)) :
    ¬(δZ (A + Aχ) / δZ Aχ = Complex.exp (∑ X ∈ P,
        (symmetrizedTerm (fun B ↦ Et X (B + Aχ)) A - symmetrizedTerm (fun B ↦ Et X (B + Aχ)) 0)) ∧
      δZ (-A + Aχ) / δZ Aχ = Complex.exp (∑ X ∈ P,
        (symmetrizedTerm (fun B ↦ Et X (B + Aχ)) (-A) -
          symmetrizedTerm (fun B ↦ Et X (B + Aχ)) 0))) := by
  rintro ⟨h1, h2⟩
  simp only [symmetrizedTerm_neg] at h2
  have h3 := h1.trans h2.symm
  by_cases h0 : δZ Aχ = 0
  · rw [h0, div_zero] at h1
    exact Complex.exp_ne_zero _ h1.symm
  · exact h ((div_left_inj' h0).1 h3)

end AffineSignedPerm
