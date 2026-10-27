/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SecondMoment
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineIterate

/-!
# The constant curvature field under the straight-line block average

For an antisymmetric `f` the symmetric-gauge field `a_f(x, μ) = ½ ∑_κ f_{κμ} x_κ` on the links of
`ℤ^ι` (`affineField`) is the linear potential of the constant curvature `f`:

* its curl is `f_{μν}` on every plaquette (`curl_affineField`), so it is annihilated by the
  codifferential of the curl;
* its divergence vanishes, `∑_μ (a_f(x, μ) − a_f(x − e_μ, μ)) = 0`
  (`sum_affineField_sub_affineField`): it is in the Landau gauge;
* the sum along `L` links from `y` along `μ` is `L a_f(y, μ)` (`pathSum_affineField_replicate`),
  and for odd `L` the straight-line block average over the block of side `L` centred at `L y`
  (the average `Q` of CMP 95 (1.11), `torusLineAverage` on a torus) reproduces it on the coarse
  lattice with the curvature scaled by `L²`, `Q a_f = L² a_f` (`lineAverage_affineField`): the odd
  block is symmetric about its centre (`sum_blockOffsets_apply_of_odd`).

Together with the zero-multiplier form of the Euler system of the Landau minimiser
(`Matrix.IsAveragedComplex.eq_landauMinimizer_of_transpose_mulVec_eq_zero`) these are the
Bałaban-free content of "a linear potential is annihilated by `∂*∂` and, since `L` is odd,
reproduces itself under the symmetric averages; it is therefore the minimiser with zero
multiplier".

## References

- T. Bałaban, Propagators and renormalization transformations for lattice gauge theories I, II,
  Commun. Math. Phys. 95, 96 (1984)
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The symmetric-gauge field of a constant curvature shifts by `½ ∑_κ f_{κμ} v_κ`. -/
theorem affineField_add (f : ι → ι → ℝ) (x v : ι → ℤ) (μ : ι) :
    affineField f ⟨x + v, μ⟩ = affineField f ⟨x, μ⟩ + 1 / 2 * ∑ κ, f κ μ * (v κ : ℝ) := by
  simp only [affineField, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]

omit [DecidableEq ι] in
theorem affineField_smul_site (f : ι → ι → ℝ) (L : ℕ) (y : ι → ℤ) (μ : ι) :
    affineField f ⟨(L : ℤ) • y, μ⟩ = L * affineField f ⟨y, μ⟩ := by
  simp only [affineField, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_sum]
  exact sum_congr rfl fun κ _ ↦ by ring

/-- **The divergence of the symmetric-gauge field vanishes** (Landau gauge), for `f` with zero
diagonal. -/
theorem sum_affineField_sub_affineField (f : ι → ι → ℝ) (hf : ∀ κ, f κ κ = 0) (x : ι → ℤ) :
    ∑ μ, (affineField f ⟨x, μ⟩ - affineField f ⟨x - unitVec μ, μ⟩) = 0 := by
  refine sum_eq_zero fun μ _ ↦ ?_
  rw [sub_eq_add_neg x, affineField_add]
  simp [unitVec, Pi.single_apply, hf]

/-- **The sum along a straight path**: for `f_{μμ} = 0`, the sum of the symmetric-gauge field along
`L` links from `y` along `μ` is `L a_f(y, μ)`. -/
theorem pathSum_affineField_replicate (f : ι → ι → ℝ) {μ : ι} (hf : f μ μ = 0) (y : ι → ℤ)
    (L : ℕ) :
    pathSum unitVec (affineField f) y (List.replicate L (μ, true)) =
      L * affineField f ⟨y, μ⟩ := by
  have h (j : ℕ) : affineField f ⟨y + j • unitVec μ, μ⟩ = affineField f ⟨y, μ⟩ := by
    rw [affineField_add]
    simp [unitVec, Pi.single_apply, hf]
  rw [pathSum_replicate, sum_congr rfl fun j _ ↦ h j, sum_const, card_range, nsmul_eq_mul]

/-- **The odd block is symmetric about its centre**: `∑_{n ∈ blockOffsets L} n_κ = 0` for odd
`L`. -/
theorem sum_blockOffsets_apply_of_odd {L : ℕ} (hL : Odd L) (κ : ι) :
    ∑ n ∈ (blockOffsets L : Finset (ι → ℤ)), ((n κ : ℤ) : ℝ) = 0 := by
  have hmem : ∀ n : ι → ℤ, n ∈ (blockOffsets L : Finset (ι → ℤ)) →
      -n ∈ (blockOffsets L : Finset (ι → ℤ)) := fun n hn ↦ by
    rw [mem_blockOffsets_of_odd hL] at hn ⊢
    exact fun σ ↦ ⟨by simp only [Pi.neg_apply]; linarith [(hn σ).2],
      by simp only [Pi.neg_apply]; linarith [(hn σ).1]⟩
  have h : ∑ n ∈ (blockOffsets L : Finset (ι → ℤ)), ((n κ : ℤ) : ℝ) =
      ∑ n ∈ (blockOffsets L : Finset (ι → ℤ)), (((-n) κ : ℤ) : ℝ) :=
    sum_nbij' (fun n ↦ -n) (fun n ↦ -n) hmem hmem (fun n _ ↦ neg_neg n) (fun n _ ↦ neg_neg n)
      (fun n _ ↦ by simp)
  simp only [Pi.neg_apply, Int.cast_neg, sum_neg_distrib] at h
  linarith

/-- **The constant curvature field reproduces itself under the straight-line block average**: for
odd `L` and `f` with zero diagonal, the average over the block of side `L` centred at `L y` of the
sums along `L` links along `μ` is `L² a_f(y, μ)`, the symmetric-gauge field of `L² f` on the
coarse lattice. -/
theorem lineAverage_affineField (f : ι → ι → ℝ) (hf : ∀ κ, f κ κ = 0) {L : ℕ} (hL : Odd L)
    (y : ι → ℤ) (μ : ι) :
    ∑ n ∈ (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        pathSum unitVec (affineField f) ((L : ℤ) • y + n) (List.replicate L (μ, true)) =
      (L : ℝ) ^ 2 * affineField f ⟨y, μ⟩ := by
  have hL0 : (L : ℝ) ≠ 0 := by
    have : 0 < L := hL.pos
    positivity
  have hterm (n : ι → ℤ) :
      pathSum unitVec (affineField f) ((L : ℤ) • y + n) (List.replicate L (μ, true)) =
        (L : ℝ) ^ 2 * affineField f ⟨y, μ⟩ + L * (1 / 2) * ∑ κ, f κ μ * (n κ : ℝ) := by
    rw [pathSum_affineField_replicate f (hf μ), affineField_add, affineField_smul_site]
    ring
  simp only [hterm, mul_add, sum_add_distrib, sum_const, card_blockOffsets, nsmul_eq_mul]
  have hz : ∑ n ∈ (blockOffsets L : Finset (ι → ℤ)),
      ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L * (1 / 2) * ∑ κ, f κ μ * ((n κ : ℤ) : ℝ)) = 0 := by
    simp only [← mul_sum]
    rw [sum_comm]
    simp only [← mul_sum, sum_blockOffsets_apply_of_odd hL, mul_zero, sum_const_zero]
  rw [hz, add_zero]
  push_cast
  field_simp

variable [LinearOrder ι]

/-- **The curl of the symmetric-gauge field is the constant curvature**, for antisymmetric `f`. -/
theorem curl_affineField (f : ι → ι → ℝ) (hf : ∀ a b, f b a = -f a b)
    (p : LatticePlaquette (ι → ℤ) ι) :
    curl unitVec (affineField f) p = f p.dir1 p.dir2 := by
  have h := symGauge_square f hf p.site p.dir1 p.dir2
  simp only [← affineField_eq_symGauge] at h
  rw [curl_apply]
  linarith

end LatticeGauge.Abelian
