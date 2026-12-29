/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.InductiveClass

/-!
# The merged remainder family

T. Bałaban, CMP 119 (1988) 243, (2.23), (2.30)–(2.33), pp. 259–260 and p. 271. The effective
action of level `k` is `-g_k⁻² A + E_k + R_k + B_k - ℰ_k`; the terms of the `𝐑`-operations of the
levels `j ≤ k` form

  `R_k(U_k) = ∑_{j ≤ k} [R^{(j)}(U_k) - R^{(j)}(1)]` (2.30),
  `R^{(j)}(U) = ∑_{X ∈ 𝒟_j} R^{(j)}(X, U)` (2.33),

renormalised for the vacuum energy only (no coupling counterterm, p. 260), each term local,
analytic and gauge invariant as the terms of `E_k` ((i)–(iii) after (2.27)), with the stronger
bound (2.31) `|R^{(j)}(X, (U, J))| ≤ g_j^{κ₀} e^{-κ d_j(X)}`. At p. 271 they are merged into the
regular family ("we include it into `E_k`"); [CA] (4.7:eq-kernel-families-2):
`𝐑'_{i-1} = ∑_{j ≤ k₁} 𝐑^{(j)}` is merged into `𝐄_{i-1}`, so that `𝐄^{(j)} = 𝔈_j + 𝔐_j` and the
increment splits as `β_j = β^𝔄_j + β^ℜ_j` ((4.7:eq-kernel-families-4)–(4.7:eq-kernel-families-6),
Proposition 4.7:prop-coupling-increment (a)).

* `RemainderTerms`: the local terms `R^{(j)}(X, g, (𝐔, 𝐉))`, of the type of the carrier's
  `EffectiveActionData.term`.
* `EffectiveActionData.mergeRemainder D R`: the merged family, with the run (couplings and `β`) of
  `D` and the terms `E^{(j)} + R^{(j)}`; its `termSum`, `action` and every kernel read off it
  (`couplingKernelOnTorus`) are those of the merged family.
* `EffectiveActionData.withTerm D R`: the run of `D` with the terms `R` alone, whose `termSum` is
  `R^{(j)}(g, ·)` of (2.33).
* `EffectiveActionData.largeFieldRemainderAction`: **(2.30)**,
  `R_k(U) = ∑_{j < k} [R^{(j+1)}(g_j, (U, J_{j+1}(U))) - R^{(j+1)}(g_j, (1, J_{j+1}(1)))]`.
* `EffectiveActionData.termSum_mergeRemainder`, `EffectiveActionData.action_mergeRemainder`: the
  merged sum is the sum of the two families, and the merged effective action is
  `A_k + R_k` (**[CA] I:3595–3601, L9788**: the action of the whole-lattice construction `𝒮₀`
  into which the remainders of earlier steps are merged).
* `RemainderTerms.IsBoundedAt`: the bound (2.31) at the coupling of the term,
  `‖R^{(j)}(X, g, P)‖ ≤ g^{κ₀} e^{-κ d_j(X)}` on `𝒰_j(X)`; locality, analyticity and gauge
  invariance are the predicates of `EffectiveActionData` on `D.withTerm R`.
* `EffectiveActionData.mergeRemainder_zero`, `RemainderTerms.isBoundedAt_zero`: witnesses.

**What is not here.** The terms `R^{(j)}(X)` of Bałaban's construction are the localised
logarithm `𝐑′(X)` of CMP 122 (1989) 355, (1.98) (`LargeField.exp_regionExponentiation`) of the
activities (1.91), which are built from `𝐓′_k(X_j)` and the old terms and are not carrier objects
(the status note of `LargeField.RegionExponentiation`; [CA] clause (i), Divergences D1 and D3).
The predicate reading Theorem 0's run off the merged family (`IsBalabanRepresentation` with
`couplingKernelOnTorus (D.mergeRemainder R)`) is Divergences D1 (SPEC-SRC, with
`BalabanRepresentation`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] {n M L : ℕ}

variable (ι A n M L) in
/-- **The large-field remainder terms** `R^{(j)}(X, g, (𝐔, 𝐉))` of level `j`, localisation domain
`X ∈ 𝒟_j` (a set of cubes of side `M L^j`), coupling `g` and pair `(𝐔, 𝐉)` (T. Bałaban, CMP 119
(1988), (2.30)–(2.33)), of the type of `EffectiveActionData.term`. -/
abbrev RemainderTerms : Type _ :=
  (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → ℝ → ConfigPair (ι → ZMod n) ι A → ℂ

namespace EffectiveActionData

variable (D : EffectiveActionData ι A n M L) (R : RemainderTerms ι A n M L)

/-- **The merged family** (CMP 119, p. 271, "we include it into `E_k`"; [CA]
(4.7:eq-kernel-families-2), (4.7:eq-kernel-families-4)): the run of `D` with the terms
`E^{(j)}(X) + R^{(j)}(X)`. -/
@[simps]
def mergeRemainder : EffectiveActionData ι A n M L where
  coupling := D.coupling
  beta := D.beta
  term j Xc g P := D.term j Xc g P + R j Xc g P

/-- The run of `D` with the remainder terms `R` alone: `(D.withTerm R).termSum j g` is
`R^{(j)}(g, ·)` of CMP 119 (2.33). -/
@[simps]
def withTerm : EffectiveActionData ι A n M L where
  coupling := D.coupling
  beta := D.beta
  term := R

omit [DecidableEq ι] in
@[simp]
theorem mergeRemainder_zero : D.mergeRemainder 0 = D := by
  cases D
  simp [mergeRemainder]

variable [LinearOrder ι] [NeZero n] (proj : A →L[ℂ] A)

/-- **The remainder action** (T. Bałaban, CMP 119 (1988), (2.30)):
`R_k(U) = ∑_{j < k} [R^{(j+1)}(g_j, U) - R^{(j+1)}(g_j, 1)]`, the terms evaluated at the pairs
`(U, J_{j+1}(U))` as in `EffectiveActionData.action`. -/
noncomputable def largeFieldRemainderAction (k : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) : ℂ :=
  ∑ j ∈ range k, ((D.withTerm R).termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1) U) -
    (D.withTerm R).termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1) 1))

omit [LinearOrder ι] [NeZero n] in
/-- The sum of the merged terms over the localisation domains is the sum of the two families. -/
theorem termSum_mergeRemainder (j : ℕ) [NeZero (cubeCount n M L j)] (g : ℝ)
    (P : ConfigPair (ι → ZMod n) ι A) :
    (D.mergeRemainder R).termSum j g P = D.termSum j g P + (D.withTerm R).termSum j g P := by
  classical
  have h (F : Finset (ι → ZMod (cubeCount n M L j)) → ℂ) :
      ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount n M L j))) (_ : IsLocalizationDomain _ Xc), F Xc =
        ∑ Xc ∈ univ.filter (IsLocalizationDomain (ι := ι) (cubeCount n M L j)), F Xc :=
    finsum_cond_eq_sum_of_cond_iff _ fun {Xc} _ ↦ by
      rw [mem_filter]
      exact ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩
  simp only [termSum, h, mergeRemainder, withTerm, sum_add_distrib]

/-- **The merged effective action** ([CA] I:3595–3601, L9788; CMP 119 (2.23), (2.30), p. 271):
the action of the merged family is `A_k(U) + R_k(U)`, when the levels `1, …, k` have cubes. -/
theorem action_mergeRemainder (f : unitary A → ℝ) (k : ℕ)
    (hk : ∀ j < k, cubeCount n M L (j + 1) ≠ 0) (U : LatticeLink (ι → ZMod n) ι → unitary A) :
    (D.mergeRemainder R).action proj f k U =
      D.action proj f k U + D.largeFieldRemainderAction R proj k U := by
  have hj (j : ℕ) (hj : j ∈ range k) (g : ℝ) (P : ConfigPair (ι → ZMod n) ι A) :
      (D.mergeRemainder R).termSum (j + 1) g P =
        D.termSum (j + 1) g P + (D.withTerm R).termSum (j + 1) g P := by
    have : NeZero (cubeCount n M L (j + 1)) := ⟨hk j (mem_range.1 hj)⟩
    exact D.termSum_mergeRemainder R (j + 1) g P
  unfold action largeFieldRemainderAction
  rw [add_assoc, ← sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j hjk ↦ ?_)
  rw [hj j hjk, hj j hjk, mergeRemainder_coupling, mergeRemainder_beta]
  ring

end EffectiveActionData

namespace RemainderTerms

variable (R : RemainderTerms ι A n M L)
  (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A))

/-- **The remainder bound** (T. Bałaban, CMP 119 (1988), (2.31); [CA] (4.7:eq-kernel-families-3)):
for every coupling `g ∈ [0, γ]`, `‖R^{(j)}(X, g, P)‖ ≤ g^{κ₀} e^{-κ d_j(X)}` on `𝒰_j(X)`, with the
linear size `d_j` (`linearSize`). -/
def IsBoundedAt (κ₀ κ γ : ℝ) (j : ℕ) : Prop :=
  ∀ Xc, IsLocalizationDomain _ Xc → ∀ g ∈ Set.Icc (0 : ℝ) γ, ∀ P ∈ 𝒰 j Xc,
    ‖R j Xc g P‖ ≤ g ^ κ₀ * Real.exp (-κ * linearSize _ Xc)

/-- The bound (2.31) holds for the empty remainder. -/
theorem isBoundedAt_zero (κ₀ κ γ : ℝ) (j : ℕ) :
    (0 : RemainderTerms ι A n M L).IsBoundedAt 𝒰 κ₀ κ γ j := fun _ _ g hg _ _ ↦ by
  simp only [Pi.zero_apply, norm_zero]
  exact mul_nonneg (Real.rpow_nonneg hg.1 _) (Real.exp_pos _).le

end RemainderTerms

end LatticeGauge
