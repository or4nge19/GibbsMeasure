/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCovariance
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Box

/-!
# The exact Gaussian block decomposition of one straight-line block step

On the torus `(ℤ/L N)^ι` blocked to `(ℤ/N)^ι` with blocks of odd side `L`, the `k`-step coarse
form `Δ_k` (`lineCoarseForm L (L N) k`, `⟨A, Δ_k A⟩ = ‖curl H_k A‖²`) restricted to the affine
slice `{Q A = A', τ A = 0}` splits exactly into the block minimum and a standard Gaussian part
(MBM1 §3.4):

* **The block minimiser is orthogonal to the slice** (`dotProduct_blockMinimizer_lineCoarseForm`):
  `⟨A^min (A'), Δ_k Z⟩ = 0` for `Q Z = 0`, `τ Z = 0`, the Euler equation of
  `isLeast_blockMinimizer`.
* **The square root map** `Sq_k = √s C C_k^{1/2}` (`sliceSqrt`, `s = L^{(4-d)k}` the physical
  normalisation of `Δ_k`) maps every field `ζ` on the links into the slice
  (`sliceSqrt_mulVec_mem_slice`) with `⟨Sq_k ζ, Δ_k Sq_k ζ'⟩ = ⟨ζ, P ζ'⟩`
  (`dotProduct_sliceSqrt_mulVec`), `P` the orthogonal projection onto the coordinate space `W`.
* **The exact decomposition** (`dotProduct_blockMinimizer_add_sliceSqrt`):
  `⟨A^min + Sq_k ζ, Δ_k (A^min + Sq_k ζ)⟩ = ‖curl H_{k+1} A'‖² + ‖P ζ‖²`.

The coordinates `ζ` run over all links; the standard Gaussian on them projects by `P` to the
standard Gaussian on `W`, and its small-field box `{|ζ(l)| ≤ q}` has the mass
`P(|g| ≤ q)^{#links} = e^{-#links δ}`, `0 ≤ δ ≤ 2 e^{-q²/2}`
(`ProbabilityTheory.pi_gaussianReal_box_toReal`).
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

section Orthogonal

/-- **The Euler equation of the block minimiser**: `⟨A^min (A'), Δ_k Z⟩ = 0` on the slice. -/
theorem dotProduct_blockMinimizer_lineCoarseForm (k : ℕ) (A' : LatticeLink (ι → ZMod N) ι → ℝ)
    {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hQ : torusLineAverage L N Z = 0)
    (hτ : torusAxialAverage L N Z = 0) :
    blockMinimizer L N k A' ⬝ᵥ (lineCoarseForm L (L * N) k *ᵥ Z) = 0 := by
  set B := blockMinimizer L N k A'
  set Δ := lineCoarseForm (ι := ι) L (L * N) k
  obtain ⟨hB, hτB⟩ := torusLineAverage_blockMinimizer (L := L) k A'
  have hmin := (isLeast_blockMinimizer (L := L) (N := N) k A').2
  have hval := sum_sq_curl_lineLandauMinimizer_blockMinimizer (L := L) (N := N) k A'
  have hq : ∀ A, ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L (L * N) k A) p ^ 2 =
      A ⬝ᵥ (Δ *ᵥ A) := fun A ↦ by
    rw [dotProduct_lineCoarseForm_mulVec]
    simp only [sq]
  have hsymm : ∀ x y, x ⬝ᵥ (Δ *ᵥ y) = y ⬝ᵥ (Δ *ᵥ x) := fun x y ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_lineCoarseForm, dotProduct_comm]
  -- the quadratic `t ↦ ⟨B + t Z, Δ (B + t Z)⟩` is minimal at `t = 0`
  have hle : ∀ t : ℝ, B ⬝ᵥ (Δ *ᵥ B) ≤ (B + t • Z) ⬝ᵥ (Δ *ᵥ (B + t • Z)) := fun t ↦ by
    have hmem : B + t • Z ∈ {A | torusLineAverage L N A = A' ∧ torusAxialAverage L N A = 0} := by
      refine ⟨?_, ?_⟩
      · rw [map_add, map_smul, hQ, smul_zero, add_zero, hB]
      · rw [map_add, map_smul, hτ, smul_zero, add_zero, hτB]
    have h := hmin ⟨_, hmem, rfl⟩
    rw [← hq, ← hq, hval]
    exact h
  have hexp : ∀ t : ℝ, (B + t • Z) ⬝ᵥ (Δ *ᵥ (B + t • Z)) =
      B ⬝ᵥ (Δ *ᵥ B) + 2 * t * (B ⬝ᵥ (Δ *ᵥ Z)) + t ^ 2 * (Z ⬝ᵥ (Δ *ᵥ Z)) := fun t ↦ by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [hsymm Z B]
    ring
  set c := B ⬝ᵥ (Δ *ᵥ Z)
  set e := Z ⬝ᵥ (Δ *ᵥ Z)
  have he : 0 ≤ e := by
    have := hle 0
    have h1 := hle 1
    have h2 := hle (-1)
    rw [hexp] at h1 h2
    nlinarith
  by_contra hc
  have h := hle (-c / (e + 1))
  rw [hexp] at h
  have hpos : 0 < e + 1 := by linarith
  have key : 2 * (-c / (e + 1)) * c + (-c / (e + 1)) ^ 2 * e < 0 := by
    have hc2 : 0 < c ^ 2 := by positivity
    rw [div_pow, neg_sq]
    field_simp
    nlinarith
  linarith

end Orthogonal

section Sqrt

variable (ι L N) in
/-- **The square root map** `Sq_k = √s C C_k^{1/2}`, `s = L^{(4-d)k}`. -/
noncomputable def sliceSqrt (k : ℕ) :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  √(((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι) •
    (sliceCoordinate ι L N * sliceCovarianceRoot ι L N k)

/-- `C_k^{1/2} ζ` lies in the coordinate space `W`. -/
theorem sliceProjection_mulVec_sliceCovarianceRoot (hL : Odd L) (k : ℕ)
    (ζ : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceProjection ι L N *ᵥ (sliceCovarianceRoot ι L N k *ᵥ ζ) =
      sliceCovarianceRoot ι L N k *ᵥ ζ := by
  rw [mulVec_mulVec, sliceCovarianceRoot_eq hL, ← Matrix.mul_assoc, sliceProjection_mul_self hL]

/-- **`Sq_k` maps into the slice**: `Q (Sq_k ζ) = 0`, `τ (Sq_k ζ) = 0`. -/
theorem sliceSqrt_mulVec_mem_slice (hL : Odd L) (k : ℕ)
    (ζ : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    torusLineAverage L N (sliceSqrt ι L N k *ᵥ ζ) = 0 ∧
      torusAxialAverage L N (sliceSqrt ι L N k *ᵥ ζ) = 0 := by
  have hW := (sliceProjection_mulVec_eq_self_iff hL _).1
    (sliceProjection_mulVec_sliceCovarianceRoot hL k ζ)
  obtain ⟨hQ, hτ⟩ := sliceCoordinate_mulVec_mem_slice hL hW.2
  rw [sliceSqrt, smul_mulVec, ← mulVec_mulVec, map_smul, map_smul, hQ, hτ, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

/-- **`Sq_k` is a square root of the covariance on `W`**: `⟨Sq_k ζ, Δ_k Sq_k ζ'⟩ = ⟨ζ, P ζ'⟩`. -/
theorem dotProduct_sliceSqrt_mulVec (hL : Odd L) (k : ℕ)
    (ζ ζ' : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    (sliceSqrt ι L N k *ᵥ ζ) ⬝ᵥ (lineCoarseForm L (L * N) k *ᵥ (sliceSqrt ι L N k *ᵥ ζ')) =
      ζ ⬝ᵥ (sliceProjection ι L N *ᵥ ζ') := by
  set s : ℝ := ((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have hs : 0 < s := by positivity
  set R := sliceCovarianceRoot ι L N k
  set P := sliceProjection ι L N
  set A := sliceForm ι L N k
  have hc := sliceCurlConstant_nonneg (L := L) (Fintype.card ι)
  have hRAR : R * A * R = P := by
    have h := compressionInvSqrt_mul_mul_conj (transpose_sliceProjection (L := L) (N := N))
      (sliceProjection_mul_self hL) (transpose_sliceForm (L := L) (N := N) k)
      (t₀ := (sliceCurlConstant L (Fintype.card ι) + 1)⁻¹) (by positivity)
      (inv_mul_dotProduct_le_dotProduct_sliceForm_mulVec hL k)
    exact h
  have hRt : Rᵀ = R := by
    simp only [R, sliceCovarianceRoot, transpose_mul, transpose_compressionInvSqrt,
      transpose_sliceProjection]
    exact (sliceCovarianceRoot_eq hL k).symm
  have hform : ∀ x y : LatticeLink (ι → ZMod (L * N)) ι → ℝ,
      (sliceCoordinate ι L N *ᵥ x) ⬝ᵥ (lineCoarseForm L (L * N) k *ᵥ
        (sliceCoordinate ι L N *ᵥ y)) = s⁻¹ * (x ⬝ᵥ (A *ᵥ y)) := fun x y ↦ by
    simp only [A, sliceForm, ← mulVec_mulVec, smul_mulVec, dotProduct_mulVec x,
      vecMul_transpose, dotProduct_smul, smul_eq_mul]
    simp only [s]
    field_simp
  rw [sliceSqrt, smul_mulVec, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, hform, ← mul_assoc,
    Real.mul_self_sqrt hs.le, mul_inv_cancel_left₀ hs.ne']
  calc (R *ᵥ ζ) ⬝ᵥ (A *ᵥ (R *ᵥ ζ')) = (ζ ᵥ* Rᵀ) ⬝ᵥ (A *ᵥ (R *ᵥ ζ')) := by
        rw [vecMul_transpose]
    _ = ζ ⬝ᵥ (Rᵀ *ᵥ (A *ᵥ (R *ᵥ ζ'))) := (dotProduct_mulVec _ _ _).symm
    _ = ζ ⬝ᵥ ((Rᵀ * A * R) *ᵥ ζ') := by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = ζ ⬝ᵥ (P *ᵥ ζ') := by rw [hRt, hRAR]

/-- **The exact Gaussian block decomposition**:
`⟨A^min (A') + Sq_k ζ, Δ_k (A^min (A') + Sq_k ζ)⟩ = ‖curl H_{k+1} A'‖² + ‖P ζ‖²`. -/
theorem dotProduct_blockMinimizer_add_sliceSqrt (hL : Odd L) (k : ℕ)
    (A' : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    (blockMinimizer L N k A' + sliceSqrt ι L N k *ᵥ ζ) ⬝ᵥ
        (lineCoarseForm L (L * N) k *ᵥ (blockMinimizer L N k A' + sliceSqrt ι L N k *ᵥ ζ)) =
      ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N (k + 1) A') p ^ 2 +
        (sliceProjection ι L N *ᵥ ζ) ⬝ᵥ (sliceProjection ι L N *ᵥ ζ) := by
  set B := blockMinimizer L N k A'
  set Z := sliceSqrt ι L N k *ᵥ ζ
  set Δ := lineCoarseForm (ι := ι) L (L * N) k
  obtain ⟨hQ, hτ⟩ := sliceSqrt_mulVec_mem_slice hL k ζ
  have h0 := dotProduct_blockMinimizer_lineCoarseForm k A' hQ hτ
  have hsymm : Z ⬝ᵥ (Δ *ᵥ B) = B ⬝ᵥ (Δ *ᵥ Z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_lineCoarseForm, dotProduct_comm]
  have hBB : B ⬝ᵥ (Δ *ᵥ B) =
      ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N (k + 1) A') p ^ 2 := by
    rw [dotProduct_lineCoarseForm_mulVec]
    simp only [← sq]
    exact sum_sq_curl_lineLandauMinimizer_blockMinimizer k A'
  have hZZ : Z ⬝ᵥ (Δ *ᵥ Z) = (sliceProjection ι L N *ᵥ ζ) ⬝ᵥ (sliceProjection ι L N *ᵥ ζ) := by
    rw [dotProduct_sliceSqrt_mulVec hL k ζ ζ]
    have hPt := transpose_sliceProjection (ι := ι) (L := L) (N := N)
    have hPP := sliceProjection_mul_self (ι := ι) (N := N) hL
    symm
    calc (sliceProjection ι L N *ᵥ ζ) ⬝ᵥ (sliceProjection ι L N *ᵥ ζ)
        = (ζ ᵥ* (sliceProjection ι L N)ᵀ) ⬝ᵥ (sliceProjection ι L N *ᵥ ζ) := by
          rw [vecMul_transpose]
      _ = ζ ⬝ᵥ ((sliceProjection ι L N)ᵀ *ᵥ (sliceProjection ι L N *ᵥ ζ)) :=
          (dotProduct_mulVec _ _ _).symm
      _ = ζ ⬝ᵥ (sliceProjection ι L N *ᵥ ζ) := by rw [hPt, mulVec_mulVec, hPP]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm, h0, hBB, hZZ]
  ring

end Sqrt

end LatticeGauge.Abelian
