/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusPressure
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Eigenvalues

/-!
# The spectral family of the two-step transfer operator of a Wilson torus

For the Wilson weight with `β ≥ 0` and the zero source, fix a direction `μ` and a cross-section
`m` (the sides of the torus in the other directions). The partition functions of all the tori
with that cross-section and an even side `2N` in the direction `μ` are the power sums of ONE
nonnegative summable family (`LatticeGauge.exists_torusPartition_eq_tsum_pow`):

  `Z_𝔫 = ∑ₓ lₓ^N`  for every torus `𝔫` with `𝔫_μ = 2N`, `N ≥ 1`, and cross-section `m`.

The family is that of the TWO-step transfer operator: on the torus of side `2` in the direction
`μ`, the trace formula `Z = Tr (Y K⁰ Y† K⁰)^N` (`torusPartition_eq_tsum_inner_pow_of_cross`, with
`Y` the slab operator and `K⁰ = T T†` the face operator, `T` Hilbert–Schmidt) is the trace of the
`N`-th power of the positive operator `𝒮 = A A†`, `A = T† Y T`, and `l` is the sequence of
singular values of `𝒮` (`ContinuousLinearMap.exists_tsum_inner_pow_eq_tsum_pow_of_eq_comp_adjoint`).
The exponent is half the side; odd sides are not covered. No bound on any quantity built from `Z`
is proved here.

## References

* [L] M. Lüscher, *Construction of a selfadjoint, strictly positive transfer matrix for Euclidean
  lattice gauge theories*, Comm. Math. Phys. 54 (1977) 283–292.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace LatticeGauge

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ) (β : ℝ) {d : ℕ}
  [MeasurableSpace G] (ε : ℝ) (ν : Measure G)
  [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace.CountablyGenerated G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

include hρ in
/-- **One spectral family for all the tori over a cross-section; the family is that of the
two-step transfer operator.** In the proof, `l` is the sequence of singular values of the
positive two-step operator `𝒮 = A A†`, `A = T† Y T`, of the torus of side `2` in the direction `μ`
(`Y` its slab operator, `K⁰ = T T†` its face operator), so the exponent `N` is half the side and
only even sides are covered. For the Wilson weight with `β ≥ 0` and the zero source, every
direction `μ` and every cross-section `m`, there is one nonnegative summable family
`l : ℕ → ℝ`, all of whose powers `l^N`, `N ≥ 1`, are summable, with `Z_𝔫 = ∑ₓ lₓ^N` on every
torus `𝔫` with `𝔫_μ = 2N`, `N ≥ 1`, and cross-section `m`. No bound on any quantity built from `Z`
is proved here. -/
theorem exists_torusPartition_eq_tsum_pow (hβ : 0 ≤ β) (μ : Fin (d + 1)) (m : Fin d → ℕ)
    [∀ j, NeZero (m j)] :
    ∃ l : ℕ → ℝ, (∀ x, 0 ≤ l x) ∧ Summable l ∧ (∀ N : ℕ, N ≠ 0 → Summable fun x ↦ l x ^ N) ∧
      ∀ (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)] (N : ℕ), N ≠ 0 → 𝔫 μ = 2 * N →
        (∀ j, 𝔫 (μ.succAbove j) = m j) →
        torusPartition ρ β ε 0 ν 𝔫 = ((∑' x, l x ^ N : ℝ) : ℂ) := by
  obtain ⟨𝔫₀, h𝔫₀, hm⟩ : ∃ 𝔫₀ : Fin (d + 1) → ℕ, 𝔫₀ μ = 0 + 2 ∧
      ∀ j, 𝔫₀ (μ.succAbove j) = m j :=
    ⟨Fin.insertNth μ 2 m, by simp, fun j ↦ by simp⟩
  have : ∀ k, NeZero (𝔫₀ k) := fun k ↦ by
    rcases Fin.eq_self_or_eq_succAbove μ k with rfl | ⟨j, rfl⟩
    · exact ⟨by omega⟩
    · exact ⟨by rw [hm j]; exact NeZero.ne _⟩
  obtain ⟨hM1, hM2⟩ := zero_M1_M2 (d := d) ε 0
  obtain ⟨w, b, _⟩ := exists_countable_hilbertBasis_cross ν m
  obtain ⟨T, hT, hK, -⟩ := exists_torusPartition_eq_tsum_inner_pow ρ β ε 0 ν hρ hβ 𝔫₀ μ m h𝔫₀
    hm (r := 0) (N := 1) (by norm_num) (hM1 μ) (hM2 μ 𝔫₀) b
  obtain ⟨w', c, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (Measure.pi fun _ :
    LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ stdGaussianPi ((n' × n') ⊕ (n' × n'))))
  obtain ⟨l, hl0, hl, hlp, hZ⟩ :=
    ContinuousLinearMap.exists_tsum_inner_pow_eq_tsum_pow_of_eq_comp_adjoint b c (hT c) hK
      (torusSlabOp ρ β hρ 𝔫₀ μ m h𝔫₀ hm ε 0 ν 0)
  refine ⟨l, hl0, hl, hlp, fun 𝔫 _ N hN h𝔫 hcross ↦ ?_⟩
  rw [torusPartition_eq_tsum_inner_pow_of_cross ρ β ε 0 ν hρ 𝔫₀ 𝔫 μ m h𝔫₀ hm hcross (r := 0)
    (N := 1) (by norm_num) hN (by rw [h𝔫]; ring) (hM1 μ) (hM2 μ 𝔫) b]
  exact hZ N hN

end LatticeGauge
