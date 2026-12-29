/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm

/-!
# Set-weighted coefficient norms and the tree norms of a Grassmann element

For an element `x = ∑ₛ xₛ bₛ` of the Grassmann algebra in the ordered-monomial basis and a weight
`W` on the sets of generators, `setWeightedCoeffNorm b W x = ∑ₛ ‖xₛ‖ W(s)`. The weighted
coefficient norm `weightedCoeffNorm b w` is the product weight `W(s) = ∏_{i ∈ s} w i`
(`weightedCoeffNorm_eq_setWeightedCoeffNorm`, definitional): one object.

QED3.tex 31a47c5 eq:interacting-tree-norms (L18440–18447) writes an even element as
`F = ∑_{p ≥ 2} (p!)⁻¹ ∑ F_p(u₁, …, u_p) Ψ(u₁) ⋯ Ψ(u_p)` with antisymmetric kernels and a symmetric
weight `w ≥ 1`. On the ordered monomials the kernel at an injective tuple listing `s` is `±xₛ`, so
the `p!` orderings of `s` give
* `treeSumNorm b h W x = ∑ₛ |s| h^{|s|} ‖xₛ‖ W(s)` for `N_G(F; w)` (`(p!)/(p - 1)! = p`), and
* `treeRootNorm b h W x = ∑_p h^p sup_i ∑_{|s| = p, i ∈ s} ‖xₛ‖ W(s)` for `ρ_G(F; w)` (the
  `(p - 1)!` orderings of `s \ {i}`, the supremum taken separately at each degree).

These are the closed formulas on the monomial coefficients, NOT a theorem about kernels: the
carrier has no antisymmetric-kernel object for Grassmann elements, so the identification with the
source's kernel sums is a reading of the definition (Divergences QED3-ORDERED-CALIBRATION item 3).
`treeRootNorm_le_treeSumNorm`: `ρ_G ≤ N_G` for `h, W ≥ 0`. The weights of L18453–18455 are
`diamWeight` (`w_δ(s) = e^{ϑ max_{i, j ∈ s} d(i, j)}`) and `setDistWeight`
(`w_P(s) = e^{ϑ max_{i ∈ s} d(i, P)}`), both `≥ 1` for `ϑ ≥ 0`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

variable {R M I : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [Fintype I] [LinearOrder I]

/-- The **set-weighted coefficient norm** `∑ₛ ‖xₛ‖ W(s)` of `x = ∑ₛ xₛ bₛ` in the ordered-monomial
basis `b.ExteriorAlgebra`. -/
def setWeightedCoeffNorm (b : Basis I R M) (W : Finset I → ℝ) (x : ExteriorAlgebra R M) : ℝ :=
  ∑ s : Finset I, ‖b.ExteriorAlgebra.repr x s‖ * W s

/-- **The weighted coefficient norm is the product weight**: `weightedCoeffNorm b w` is the
set-weighted norm of `W(s) = ∏_{i ∈ s} w i`. -/
theorem weightedCoeffNorm_eq_setWeightedCoeffNorm (b : Basis I R M) (w : I → ℝ)
    (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w x = setWeightedCoeffNorm b (fun s ↦ ∏ i ∈ s, w i) x :=
  rfl

theorem setWeightedCoeffNorm_nonneg (b : Basis I R M) {W : Finset I → ℝ} (hW : 0 ≤ W)
    (x : ExteriorAlgebra R M) : 0 ≤ setWeightedCoeffNorm b W x :=
  sum_nonneg fun s _ ↦ mul_nonneg (norm_nonneg _) (hW s)

/-- **The tree sum norm** `N_G(F; w) = ∑ₛ |s| h^{|s|} ‖xₛ‖ W(s)` (QED3.tex 31a47c5 L18444–18446,
in the ordered-monomial basis). -/
def treeSumNorm (b : Basis I R M) (h : ℝ) (W : Finset I → ℝ) (x : ExteriorAlgebra R M) : ℝ :=
  setWeightedCoeffNorm b (fun s ↦ s.card * h ^ s.card * W s) x

/-- **The tree root norm** `ρ_G(F; w) = ∑_p h^p sup_i ∑_{|s| = p, i ∈ s} ‖xₛ‖ W(s)` (QED3.tex
31a47c5 L18441–18443 and L18448: the supremum at each degree, in the ordered-monomial basis). -/
def treeRootNorm (b : Basis I R M) (h : ℝ) (W : Finset I → ℝ) (x : ExteriorAlgebra R M) : ℝ :=
  ∑ p ∈ range (Fintype.card I + 1), h ^ p * ⨆ i : I,
    ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s), ‖b.ExteriorAlgebra.repr x s‖ * W s

theorem treeSumNorm_nonneg (b : Basis I R M) {h : ℝ} (hh : 0 ≤ h) {W : Finset I → ℝ}
    (hW : 0 ≤ W) (x : ExteriorAlgebra R M) : 0 ≤ treeSumNorm b h W x :=
  setWeightedCoeffNorm_nonneg b
    (fun s ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh _)) (hW s)) x

/-- **`ρ_G ≤ N_G`** for `h ≥ 0` and `W ≥ 0`: at each degree the rooted sum is at most the full
sum, and `N_G` carries the extra factor `|s| ≥ 1` on the nonempty sets. -/
theorem treeRootNorm_le_treeSumNorm (b : Basis I R M) {h : ℝ} (hh : 0 ≤ h) {W : Finset I → ℝ}
    (hW : 0 ≤ W) (x : ExteriorAlgebra R M) : treeRootNorm b h W x ≤ treeSumNorm b h W x := by
  set c : Finset I → ℝ := fun s ↦ ‖b.ExteriorAlgebra.repr x s‖ * W s with hc
  have hc0 : ∀ s, 0 ≤ c s := fun s ↦ mul_nonneg (norm_nonneg _) (hW s)
  have hdeg : ∀ p, (⨆ i : I, ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s), c s) ≤
      p * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p), c s := fun p ↦ by
    rcases isEmpty_or_nonempty I with hI | hI
    · rw [Real.iSup_of_isEmpty]
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun s _ ↦ hc0 s)
    refine ciSup_le fun i ↦ ?_
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · refine le_of_eq_of_le (sum_eq_zero fun s hs ↦ ?_) (by simp)
      obtain ⟨h0, hi⟩ := (mem_filter.1 hs).2
      exact absurd (card_pos.2 ⟨i, hi⟩) (by omega)
    · calc ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s), c s
          ≤ ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p), c s :=
            sum_le_sum_of_subset_of_nonneg (fun s hs ↦ by
              simp only [mem_filter, mem_univ, true_and] at hs ⊢
              exact hs.1) fun s _ _ ↦ hc0 s
        _ ≤ p * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p), c s :=
            le_mul_of_one_le_left (sum_nonneg fun s _ ↦ hc0 s) (by exact_mod_cast hp)
  have hsplit : treeSumNorm b h W x = ∑ p ∈ range (Fintype.card I + 1),
      h ^ p * (p * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p), c s) := by
    rw [treeSumNorm, setWeightedCoeffNorm]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (Fintype.card I + 1))
      (g := fun s : Finset I ↦ s.card) (fun s _ ↦ mem_range.2 (Nat.lt_succ_of_le
        (card_le_univ s)))]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [(mem_filter.1 hs).2, hc]
    ring
  rw [hsplit, treeRootNorm]
  exact sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hdeg p) (pow_nonneg hh p)

end ExteriorAlgebra

namespace ExteriorAlgebra

variable {I : Type*}

/-- **The diameter weight** `w_δ(s) = e^{ϑ max_{i, j ∈ s} d(i, j)}` (QED3.tex 31a47c5 L18453). -/
def diamWeight (ϑ : ℝ) (d : I → I → ℕ) (s : Finset I) : ℝ :=
  Real.exp (ϑ * (s.sup fun i ↦ s.sup fun j ↦ d i j : ℕ))

/-- **The set-distance weight** `w_P(s) = e^{ϑ max_{i ∈ s} d(i, P)}` (QED3.tex 31a47c5 L18454). -/
def setDistWeight (ϑ : ℝ) (dP : I → ℕ) (s : Finset I) : ℝ :=
  Real.exp (ϑ * (s.sup dP : ℕ))

theorem one_le_diamWeight {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (d : I → I → ℕ) (s : Finset I) :
    1 ≤ diamWeight ϑ d s :=
  Real.one_le_exp (mul_nonneg hϑ (Nat.cast_nonneg _))

theorem one_le_setDistWeight {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (dP : I → ℕ) (s : Finset I) :
    1 ≤ setDistWeight ϑ dP s :=
  Real.one_le_exp (mul_nonneg hϑ (Nat.cast_nonneg _))

end ExteriorAlgebra
