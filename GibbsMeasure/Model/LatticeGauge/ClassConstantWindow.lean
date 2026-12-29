/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOfAt

/-!
# The window of the class constant in the order of choice

In the order of choice with the class constant `εᵥ` (`EventuallyChosenAt`), the letter `εᵥ` is
chosen after the exponents `m₁′` of the big blocks `M₁ = L^{m₁′}` and `r₁′` of `R₁`, and before
`m′` and the radii `α₁, α₀`. So a positive constant depending on `L` and `m₁′` is fixed before
`εᵥ`, and `εᵥ` is fixed before the radii:

* `EventuallyChosenAt.radii_lt_and_lt`: for positive `a`, `c` depending on `L` and `m₁′` only,
  far enough along the order, `0 < εᵥ < a(L, m₁′)` and `c(L, m₁′) (α₀ + α₁) < εᵥ`;
* `EventuallyChosenAt.radii_le_and_le`: the window of CMP 102b Theorem 1 at data whose curvature
  (7) is of the order of the radii, `ε₁ = c (α₀ + α₁)`: `B₃ ε₁ ≤ εᵥ ≤ a₀` and `ε₁ ≤ a₁`, for
  positive `a₀, a₁, B₃, c` depending on `L` and `m₁′` only (the leaf
  `exists_minimalOrbit_and_unique_criticalOrbit` fixes `a₀, a₁, B₃` after `M₁`; [CA] I L1509–1511).

`EventuallyChosenAt.radii_lt` is the lower half at constants depending on `L` only. These are
properties of the order; that the minimisers exist in the window is CMP 102b Theorem 1 (at the
double-contour average `LargeField.exists_isDomainMinimiser_of_mixedCurvatureSmall`; a step of
the owed existence of the axial continuations, CMP 102b Proposition 9, extract G.md:175: the minimal
configuration "has an extension to an analytic function of `G^c`-valued small configurations `V'`").
The print's class constant read as a letter chosen before `M` and the radii is INFERRED from CMP
102b Introduction L52–62 (its constants `a₀, a₁, B₃` depend on `d` and `L` only, `ε₀ ≤ a₀`) and CMP
109 p. 263 (the small-field `ε₀` is chosen small, below the radii).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace LatticeGauge

namespace EventuallyChosenAt

/-- **The window of the class constant** (CMP 102b Theorem 1: a constant `ε₀` with
`B₃ ε₁ ≤ ε₀ ≤ a₀`, its constants depending on `d` and `L`; [CA] I L1509–1511 fixes them after
`M₁`): for positive `a`, `c` depending on `L` and on the exponent `m₁′` of `M₁` only, far enough
along the order with the class constant, `0 < εᵥ < a(L, m₁′)` and `c(L, m₁′) (α₀ + α₁) < εᵥ`. In
`EventuallyChosenAt` the letter `m₁` precedes `εᵥ`, and the radii follow it. -/
theorem radii_lt_and_lt (a c : ℕ → ℕ → ℝ) (ha : ∀ L m, 0 < a L m) (hc : ∀ L m, 0 < c L m) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦
      0 < εᵥ ∧ εᵥ < a L 𝔭.m₁' ∧ c L 𝔭.m₁' * (𝔭.α₀ + 𝔭.α₁) < εᵥ := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun L _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun m₁ ↦ Eventually.of_forall fun _ ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (ha L m₁)] with εᵥ hεᵥ
  iterate 3 refine Eventually.of_forall fun _ ↦ ?_
  have hcL := hc L m₁
  have hε : (0 : ℝ) < εᵥ := hεᵥ.1
  have hδ : 0 < εᵥ / (2 * c L m₁) := div_pos hε (by linarith)
  have hδe : 2 * c L m₁ * (εᵥ / (2 * c L m₁)) = εᵥ := by field_simp
  filter_upwards [Ioo_mem_nhdsGT hδ] with α₁ hα₁
  filter_upwards [Ioo_mem_nhdsGT hδ] with α₀ hα₀
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  show 0 < εᵥ ∧ εᵥ < a L m₁ ∧ c L m₁ * (α₀ + α₁) < εᵥ
  refine ⟨hε, hεᵥ.2, ?_⟩
  have h₀ := mul_lt_mul_of_pos_left hα₀.2 hcL
  have h₁ := mul_lt_mul_of_pos_left hα₁.2 hcL
  nlinarith

/-- **The window of CMP 102b Theorem 1 at data of the order of the radii**: for positive
`a₀, a₁, B₃, c` depending on `L` and `m₁′` only, far enough along the order with the class
constant, with `ε₁ = c (α₀ + α₁)`: `0 < εᵥ`, `εᵥ ≤ a₀`, `B₃ ε₁ ≤ εᵥ` and `ε₁ ≤ a₁`
(`radii_lt_and_lt` at `a = min a₀ (B₃ a₁)` and `B₃ c`). -/
theorem radii_le_and_le (a₀ a₁ B₃ c : ℕ → ℕ → ℝ) (ha₀ : ∀ L m, 0 < a₀ L m) (ha₁ : ∀ L m, 0 < a₁ L m)
    (hB₃ : ∀ L m, 0 < B₃ L m) (hc : ∀ L m, 0 < c L m) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ 0 < εᵥ ∧ εᵥ ≤ a₀ L 𝔭.m₁' ∧
      B₃ L 𝔭.m₁' * (c L 𝔭.m₁' * (𝔭.α₀ + 𝔭.α₁)) ≤ εᵥ ∧
      c L 𝔭.m₁' * (𝔭.α₀ + 𝔭.α₁) ≤ a₁ L 𝔭.m₁' :=
  (radii_lt_and_lt (fun L m ↦ min (a₀ L m) (B₃ L m * a₁ L m)) (fun L m ↦ B₃ L m * c L m)
    (fun L m ↦ lt_min (ha₀ L m) (mul_pos (hB₃ L m) (ha₁ L m)))
    (fun L m ↦ mul_pos (hB₃ L m) (hc L m))).mono fun L 𝔭 εᵥ _ h ↦ by
    obtain ⟨h0, h1, h2⟩ := h
    have hB := hB₃ L 𝔭.m₁'
    have h2' : B₃ L 𝔭.m₁' * (c L 𝔭.m₁' * (𝔭.α₀ + 𝔭.α₁)) < εᵥ := by
      rw [← mul_assoc]
      exact h2
    have h3 : B₃ L 𝔭.m₁' * (c L 𝔭.m₁' * (𝔭.α₀ + 𝔭.α₁)) < B₃ L 𝔭.m₁' * a₁ L 𝔭.m₁' :=
      h2'.trans (h1.trans_le (min_le_right _ _))
    exact ⟨h0, (h1.trans_le (min_le_left _ _)).le, h2'.le,
      (lt_of_mul_lt_mul_left h3 hB.le).le⟩

end EventuallyChosenAt

end LatticeGauge
