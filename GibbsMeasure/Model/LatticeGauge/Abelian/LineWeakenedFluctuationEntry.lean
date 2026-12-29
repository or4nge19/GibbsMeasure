/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuation

/-!
# A nonzero entry of the weakened fluctuation field

The weakened photon fluctuation field `𝒵(s, s') = H(s) C C^{1/2}(s')` (MBM1
(photon-domain-preservation), NLM1 eq:rgnl-weakened-photon) has, at the row parameters `s = 1`, a
nonzero entry in every column `Υ` whose own root parameters `P''(Υ, Υ)` are all active: the row
factor is then the real straight-line minimiser `H`, which has the left inverse `Q` (`Q H = 1`);
the coordinate map `C E` does not shrink the fluctuation space and `Eᵀ E = 1`, so the real matrix
`H C E` is injective; and the diagonal entry of the weakened root, `R(Υ, Υ) ∏_{a ∈ P''(Υ, Υ)} s'_a`,
is nonzero because `R = Eᵀ C^{1/2} E` is positive definite.

* `weakenedFluctuation_one_left`: at `s = 1` the row factor is the real matrix of `H`, for every
  odd side `n` (at `n = 1` the diagonal family is the identity);
* `eq_zero_of_lineLandauMinimizer_mul_sliceCoordinate_mulVec_eq_zero`: `H C E` is injective;
* `exists_weakenedFluctuation_apply_ne_zero`: a nonzero entry in every column with active root
  parameters;
* `exists_weakenedFluctuation_one_one_apply_ne_zero`: at `s = 1`, `s' = 1` every column of the
  field has a nonzero entry.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable {n L N M K M' K' : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K] [NeZero K']
  {κ : Type*} [Fintype κ]

/-- **The row factor at `s = 1`**: at the row parameters `s = 1` the weakened fluctuation field is
`H C E C^{1/2}(s')` with the real matrix of the straight-line minimiser `H`, for every side `n` (at
`n = 1` the diagonal family is the identity, `weakenedDiagonal_one`; at `n ≠ 1` the weakened
minimiser at `s = 1` is `H`, `weakenedLineMinimizer_one`, under `M K = L N`, `2 ≤ n M`,
`2 ≤ K`). -/
theorem weakenedFluctuation_one_left (hN : M * K = L * N) (h2 : 2 ≤ n * M) (hK : 2 ≤ K)
    (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s' : (ι → ZMod K') → ℂ) :
    weakenedFluctuation n L M K M' K' k b 1 s' =
      (LinearMap.toMatrix' (lineLandauMinimizer n (L * N) 1) : Matrix
          (LatticeLink (ι → ZMod (n * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ).map
          ((↑) : ℝ → ℂ) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        weakenedSliceCovarianceRoot L M' K' k b s' := by
  rw [weakenedFluctuation]
  split_ifs with hn
  · rw [weakenedDiagonal_one, Matrix.one_mul]
  · refine congrArg (· * weakenedSliceCovarianceRoot L M' K' k b s')
      (congrArg (· * (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ)) ?_)
    ext b₁ b₂
    exact weakenedLineMinimizer_one hN h2 hK b₁ b₂

/-- **`H C E` is injective** (odd `L`): if `H C E w = 0` for the straight-line minimiser `H` of side
`n` and the coordinate map `C E` of the basis `E = sliceBasis N b`, then `w = 0`. Indeed `Q H = 1`
gives `C E w = 0`; `E w` lies in the fluctuation space (`Π_c E = Π_c P E = 0`), where `C` does not
shrink the norm, so `E w = 0`; and `Eᵀ E = 1`. -/
theorem eq_zero_of_lineLandauMinimizer_mul_sliceCoordinate_mulVec_eq_zero (hL : Odd L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    {w : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ}
    (hw : ((LinearMap.toMatrix' (lineLandauMinimizer n (L * N) 1) : Matrix
          (LatticeLink (ι → ZMod (n * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ) *
        (sliceCoordinate ι L N * sliceBasis N b)) *ᵥ w = 0) : w = 0 := by
  classical
  have h1 :
      lineLandauMinimizer n (L * N) 1 ((sliceCoordinate ι L N * sliceBasis N b) *ᵥ w) = 0 :=
    (LinearMap.toMatrix'_mulVec (lineLandauMinimizer n (L * N) 1)
      ((sliceCoordinate ι L N * sliceBasis N b) *ᵥ w)).symm.trans
      ((Matrix.mulVec_mulVec _ _ _).trans hw)
  have h2 : (sliceCoordinate ι L N * sliceBasis N b) *ᵥ w = 0 := by
    have := congrArg (iterLineAverage n (L * N) 1) h1
    rwa [iterLineAverage_lineLandauMinimizer, map_zero] at this
  have hv : sliceCoordinate ι L N *ᵥ (sliceBasis N b *ᵥ w) = 0 := by
    rw [Matrix.mulVec_mulVec]
    exact h2
  have hP : centralProjection ι L N *ᵥ (sliceBasis N b *ᵥ w) = 0 := by
    rw [Matrix.mulVec_mulVec, ← sliceProjection_mul_sliceBasis hL b, ← Matrix.mul_assoc,
      centralProjection_mul_sliceProjection hL, Matrix.zero_mul, Matrix.zero_mulVec]
  have hsq := sum_sq_le_sum_sq_sliceCoordinate_mulVec hL hP
  have hz : ∑ l, ((0 : LatticeLink (ι → ZMod (L * N)) ι → ℝ) l) ^ 2 = 0 := by simp
  rw [hv, hz] at hsq
  have h0 : ∑ l, (sliceBasis N b *ᵥ w) l ^ 2 = 0 :=
    le_antisymm hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hE : sliceBasis N b *ᵥ w = 0 := funext fun l ↦
    (pow_eq_zero_iff two_ne_zero).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h0 l (Finset.mem_univ l))
  calc w = ((sliceBasis N b)ᵀ * sliceBasis N b) *ᵥ w := by
        rw [transpose_sliceBasis_mul_self, Matrix.one_mulVec]
    _ = (sliceBasis N b)ᵀ *ᵥ (sliceBasis N b *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hE, Matrix.mulVec_zero]

/-- **A nonzero entry of the weakened fluctuation field** (odd `L`; MBM1
(photon-domain-preservation), NLM1 eq:rgnl-weakened-photon): at the row parameters `s = 1`, every
column `Υ` whose root parameters `P''(Υ, Υ)` are all nonzero (`∏_{a ∈ P''(Υ, Υ)} s'_a ≠ 0`) has a
nonzero entry `𝒵(1, s')(l, Υ)`, under `M K = L N`, `2 ≤ n M`, `2 ≤ K` (the hypotheses of
`weakenedLineMinimizer_one`). It does not say which row `l` carries it. -/
theorem exists_weakenedFluctuation_apply_ne_zero (hL : Odd L)
    (hN : M * K = L * N) (h2 : 2 ≤ n * M) (hK : 2 ≤ K) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s' : (ι → ZMod K') → ℂ)
    (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
    (hΥ : ∏ a ∈ rootParams L M' K' Υ Υ, s' a ≠ 0) :
    ∃ l, weakenedFluctuation n L M K M' K' k b 1 s' l Υ ≠ 0 := by
  classical
  by_contra hcon
  have h0 : ∀ l, weakenedFluctuation n L M K M' K' k b 1 s' l Υ = 0 := fun l ↦
    not_not.1 fun h ↦ hcon ⟨l, h⟩
  have hZ := weakenedFluctuation_one_left (M' := M') (K' := K') hN h2 hK k b s'
  rw [← map_ofReal_mul] at hZ
  obtain ⟨A, hA⟩ : ∃ A : Matrix (LatticeLink (ι → ZMod (n * (L * N))) ι)
      ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ℝ,
      A = (LinearMap.toMatrix' (lineLandauMinimizer n (L * N) 1) : Matrix
          (LatticeLink (ι → ZMod (n * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ) *
        (sliceCoordinate ι L N * sliceBasis N b) := ⟨_, rfl⟩
  rw [← hA] at hZ
  have hinj : ∀ w, A *ᵥ w = 0 → w = 0 := fun w hw ↦
    eq_zero_of_lineLandauMinimizer_mul_sliceCoordinate_mulVec_eq_zero hL b (by rw [← hA]; exact hw)
  have hcol : ∀ l, ∑ j, ((A l j : ℝ) : ℂ) * weakenedSliceCovarianceRoot L M' K' k b s' j Υ = 0 :=
    fun l ↦ by simpa only [hZ, Matrix.mul_apply, Matrix.map_apply] using h0 l
  have hre := hinj (fun j ↦ (weakenedSliceCovarianceRoot L M' K' k b s' j Υ).re)
    (funext fun l ↦ by
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Complex.re_sum, Complex.re_ofReal_mul,
        Complex.zero_re] using congrArg Complex.re (hcol l))
  have him := hinj (fun j ↦ (weakenedSliceCovarianceRoot L M' K' k b s' j Υ).im)
    (funext fun l ↦ by
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Complex.im_sum, Complex.im_ofReal_mul,
        Complex.zero_im] using congrArg Complex.im (hcol l))
  have hΥΥ : weakenedSliceCovarianceRoot L M' K' k b s' Υ Υ = 0 :=
    Complex.ext (by rw [congrFun hre Υ, Pi.zero_apply, Complex.zero_re])
      (by rw [congrFun him Υ, Pi.zero_apply, Complex.zero_im])
  simp only [weakenedSliceCovarianceRoot] at hΥΥ
  rcases mul_eq_zero.1 hΥΥ with h | h
  · exact ((sliceCovarianceRoot_conj_sliceBasis_eq_sqrt_inv hL k b).2.1.diag_pos (i := Υ)).ne'
      (Complex.ofReal_eq_zero.1 h)
  · exact hΥ h

/-- **Every column of the full-strength fluctuation field has a nonzero entry** (odd `L`): at
`s = 1`, `s' = 1`, under `M K = L N`, `2 ≤ n M`, `2 ≤ K`. -/
theorem exists_weakenedFluctuation_one_one_apply_ne_zero (hL : Odd L)
    (hN : M * K = L * N) (h2 : 2 ≤ n * M) (hK : 2 ≤ K) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    ∃ l, weakenedFluctuation n L M K M' K' k b 1 1 l Υ ≠ 0 :=
  exists_weakenedFluctuation_apply_ne_zero hL hN h2 hK k b 1 Υ (by simp)

end LatticeGauge.Abelian
