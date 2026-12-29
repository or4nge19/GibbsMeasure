/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.LaplacianDeterminant
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticLogDet
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# The scalar lattice Laplacian: bridges between its encodings

The nearest-neighbour Laplacian `Δ f(x) = ∑_j (2 f(x) - f(x + e_j) - f(x - e_j))` of the discrete
torus `(ℤ/N)^ι` appears as the Hodge Laplacian on `0`-cochains (`CubicalCochain.hodgeLaplacian e 0`,
kernel `CubicalCochain.laplacianKernel`), as the graph Laplacian of the cube wall graph (Mathlib's
`SimpleGraph.lapMatrix`) and as the matrix-valued kernel of `ℤ^ι` (`MagneticKernel.laplaceKernel`).
This file proves that they agree. (Its eigenvalues `CubicalCochain.laplacianEigenvalue m p` are
by definition the symbol `latticeLaplaceSymbol` at the torus momentum `2π p / m`.)

* `MagneticKernel.mapDomain_laplaceKernel_apply`: the periodisation of `laplaceKernel` to
  `(ℤ/N)^ι` is `laplacianKernel ℂ e` times the identity, for every `N`.
* `SimpleGraph.lapMatrix_cubeWallGraph_apply`, `SimpleGraph.lapMatrix_cubeWallGraph_mulVec_apply`:
  for `N ≥ 3`, `lapMatrix ℝ (cubeWallGraph ι (ZMod N)) x y = laplacianKernel ℝ e (y - x)`, and
  `lapMatrix` acts as `hodgeLaplacian e 0`. The hypothesis `3 ≤ N` is forced: for `N = 2` the
  steps `± e_j` coincide, the graph is `d`-regular and `lapMatrix = Δ / 2`.

The objects differ in generality (cochains of every degree with module coefficients on a group
with any steps; graphs; Fourier kernels on `ℤ^ι`), so these are bridges, not one definition.
-/

@[expose] public section

open Finset Real Matrix

namespace MagneticKernel

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [DecidableEq n] {N : ℕ}

omit [LinearOrder ι] in
/-- **The kernel of `ℤ^ι`, periodised to the torus, is the cochain kernel**: pushing
`laplaceKernel ι n = 2d δ₀ - ∑_μ (δ_{e_μ} + δ_{-e_μ})` (times `1`) forward to `(ℤ/N)^ι` gives
`laplacianKernel ℂ e` times `1`, for every `N`. -/
theorem mapDomain_laplaceKernel_apply (z : ι → ZMod N) :
    Finsupp.mapDomain (fun k : ι → ℤ ↦ fun μ ↦ (k μ : ZMod N)) (laplaceKernel ι n) z =
      CubicalCochain.laplacianKernel ℂ (fun μ ↦ (Pi.single μ 1 : ι → ZMod N)) z • 1 := by
  have hcast : ∀ μ : ι, (fun ν ↦ (((Pi.single μ (1 : ℤ) : ι → ℤ) ν : ℤ) : ZMod N)) =
      Pi.single μ 1 := fun μ ↦ by
    funext ν
    by_cases h : ν = μ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hcast' : ∀ μ : ι, (fun ν ↦ ((((-Pi.single μ (1 : ℤ)) : ι → ℤ) ν : ℤ) : ZMod N)) =
      -Pi.single μ 1 := fun μ ↦ by
    funext ν
    by_cases h : ν = μ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have h0 : (fun ν ↦ (((0 : ι → ℤ) ν : ℤ) : ZMod N)) = 0 := by funext ν; simp
  have hK : CubicalCochain.laplacianKernel ℂ (fun μ ↦ (Pi.single μ 1 : ι → ZMod N)) z =
      ((2 * Fintype.card ι : ℕ) : ℂ) * (if (0 : ι → ZMod N) = z then 1 else 0) -
        ∑ μ, ((if (Pi.single μ 1 : ι → ZMod N) = z then 1 else 0) +
          if (-Pi.single μ 1 : ι → ZMod N) = z then 1 else 0) := by
    rw [CubicalCochain.laplacianKernel]
    simp only [eq_comm (b := z), sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hK, laplaceKernel]
  simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_add, Finsupp.mapDomain_single, hcast, hcast', h0, Finsupp.coe_sub,
    Finsupp.coe_smul, Finsupp.coe_finsetSum, Finsupp.coe_add, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, Pi.add_apply, Finsupp.single_apply, sub_smul, sum_smul, add_smul,
    ite_smul, one_smul, zero_smul, mul_smul, smul_ite, smul_zero]

end MagneticKernel

namespace SimpleGraph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {N : ℕ} [NeZero N]

omit [LinearOrder ι] [NeZero N] in
/-- For `N ≥ 3` the `2 d` steps `± e_j` of `(ℤ/N)^ι` are distinct and nonzero:
`∑_j ([v = e_j] + [v = -e_j]) = [∃ j, v = e_j ∨ v = -e_j]`. -/
theorem sum_ite_eq_single_add_ite_eq_neg_single (hN : 3 ≤ N) (v : ι → ZMod N) :
    ∑ j, ((if v = Pi.single j 1 then (1 : ℝ) else 0) + if v = -Pi.single j 1 then 1 else 0) =
      if ∃ j, v = Pi.single j 1 ∨ v = -Pi.single j 1 then 1 else 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  have : Fact (2 < N) := ⟨by omega⟩
  have h10 : (1 : ZMod N) ≠ 0 := one_ne_zero
  have hn1 : (-1 : ZMod N) ≠ 1 := ZMod.neg_one_ne_one
  have hn0 : (-1 : ZMod N) ≠ 0 := neg_ne_zero.2 h10
  split_ifs with h
  · obtain ⟨j₀, hj₀⟩ := h
    rw [sum_eq_single j₀]
    · rcases hj₀ with rfl | rfl
      · have : (Pi.single j₀ (1 : ZMod N) : ι → ZMod N) ≠ -Pi.single j₀ 1 := fun h ↦
          hn1 (by simpa using (congrFun h j₀).symm)
        simp [this]
      · have : (-Pi.single j₀ (1 : ZMod N) : ι → ZMod N) ≠ Pi.single j₀ 1 := fun h ↦
          hn1 (by simpa using congrFun h j₀)
        simp [this]
    · intro j _ hj
      have hne : ∀ s t : ZMod N, s ≠ 0 → t ≠ 0 →
          (s • Pi.single j₀ (1 : ZMod N) : ι → ZMod N) ≠ t • Pi.single j 1 := fun s t hs _ h ↦
        hs (by simpa [Pi.single_eq_of_ne (Ne.symm hj)] using congrFun h j₀)
      rcases hj₀ with rfl | rfl
      · have h1 := hne 1 1 h10 h10
        have h2 := hne 1 (-1) h10 hn0
        simp only [one_smul, neg_smul] at h1 h2
        simp [h1, h2]
      · have h1 := hne (-1) 1 hn0 h10
        have h2 := hne (-1) (-1) hn0 hn0
        simp only [one_smul, neg_smul] at h1 h2
        simp [h1, h2]
    · simp
  · push Not at h
    refine sum_eq_zero fun j _ ↦ ?_
    simp [(h j).1, (h j).2]

omit [LinearOrder ι] in
/-- **Mathlib's graph Laplacian of the cube wall graph is the cochain Laplacian kernel**: for
`N ≥ 3`, `lapMatrix ℝ (cubeWallGraph ι (ZMod N)) x y = laplacianKernel ℝ e (y - x)`. The
hypothesis is forced: for `N = 2`, `e_j = -e_j` and the graph is only `d`-regular. -/
theorem lapMatrix_cubeWallGraph_apply (hN : 3 ≤ N) (x y : ι → ZMod N) :
    (cubeWallGraph ι (ZMod N)).lapMatrix ℝ x y =
      CubicalCochain.laplacianKernel ℝ (fun μ ↦ (Pi.single μ 1 : ι → ZMod N)) (y - x) := by
  have : Fact (1 < N) := ⟨by omega⟩
  have : Fact (2 < N) := ⟨by omega⟩
  have hs0 : ∀ j, (Pi.single j (1 : ZMod N) : ι → ZMod N) ≠ 0 := fun j h ↦
    (one_ne_zero : (1 : ZMod N) ≠ 0) (by simpa using congrFun h j)
  have hdeg := degree_addCayley_range_single (R := ZMod N) (ι := ι) ZMod.neg_one_ne_one x
  have hadj : (cubeWallGraph ι (ZMod N)).Adj x y ↔
      ∃ j, y - x = Pi.single j 1 ∨ y - x = -Pi.single j 1 := by
    rw [cubeWallGraph_adj_iff]
    constructor
    · rintro ⟨-, j, h | h⟩
      · exact ⟨j, Or.inl (by rw [← h]; abel)⟩
      · exact ⟨j, Or.inr (by rw [h]; abel)⟩
    · rintro ⟨j, h | h⟩
      · refine ⟨fun hxy ↦ ?_, j, Or.inl (by rw [← h]; abel)⟩
        subst hxy
        exact hs0 j (by rw [← h, sub_self])
      · refine ⟨fun hxy ↦ ?_, j, Or.inr (by rw [sub_eq_iff_eq_add'] at h; rw [h]; abel)⟩
        subst hxy
        exact hs0 j (by rw [← neg_eq_zero, ← h, sub_self])
  have hsum := sum_ite_eq_single_add_ite_eq_neg_single hN (y - x)
  rw [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, adjMatrix_apply,
    CubicalCochain.laplacianKernel]
  simp only [sub_sub, sum_sub_distrib] at hsum ⊢
  rw [hsum, sum_const, card_univ, nsmul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    have hn : ¬ ∃ j, x - x = Pi.single j 1 ∨ x - x = -Pi.single j 1 := by
      rintro ⟨j, h | h⟩
      · exact hs0 j (by rw [← h, sub_self])
      · exact hs0 j (by rw [← neg_eq_zero, ← h, sub_self])
    have hn' : ¬ (cubeWallGraph ι (ZMod N)).Adj x x := fun h ↦ hn (hadj.1 h)
    simp only [hn, hn', ite_false]
    simp [hdeg]
    ring
  · have hyx : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    simp only [hxy, hyx, ite_false, mul_zero, zero_sub, if_congr hadj (rfl : (1 : ℝ) = 1) rfl]

/-- **Mathlib's graph Laplacian acts as the Hodge Laplacian on `0`-cochains** of `(ℤ/N)^ι`,
`N ≥ 3`: `(lapMatrix ℝ *ᵥ f)(x) = Δ₀ (f ∘ site)(x)`. -/
theorem lapMatrix_cubeWallGraph_mulVec_apply (hN : 3 ≤ N) (f : (ι → ZMod N) → ℝ)
    (x : ι → ZMod N) :
    ((cubeWallGraph ι (ZMod N)).lapMatrix ℝ *ᵥ f) x =
      CubicalCochain.hodgeLaplacian (fun μ ↦ (Pi.single μ 1 : ι → ZMod N)) 0
        (f ∘ CubicalCell.vertexEquiv.symm) (CubicalCell.vertexEquiv x) := by
  rw [CubicalCochain.hodgeLaplacian_apply]
  simp only [Matrix.mulVec, dotProduct]
  simp only [lapMatrix_cubeWallGraph_apply hN, CubicalCochain.laplacianKernel, sum_mul,
    sub_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [sum_sub_distrib, mul_ite, mul_one, mul_zero, sub_eq_iff_eq_add', sum_ite_eq',
    mem_univ, ite_true, add_zero]
  simp [CubicalCell.vertexEquiv, sub_eq_add_neg]

end SimpleGraph
