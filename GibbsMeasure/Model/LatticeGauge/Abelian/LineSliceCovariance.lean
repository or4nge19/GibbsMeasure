/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCoordinates
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceForm

/-!
# The fluctuation covariance of one straight-line block step and its square root

On the torus `(ℤ/L N)^ι` blocked to `(ℤ/N)^ι` with blocks of odd side `L`, the fluctuations of a
block step at level `k` live on the slice `{Z | Q Z = 0, τ Z = 0}`, parametrised by
`W = {w | Π_c w = 0, τ w = 0}` through the slice coordinate `C` (`sliceCoordinate`); `P`
(`sliceProjection`) is the orthogonal projection onto `W`. With the normalised coarse form
`L^{(4-d)k} Δ_k` of the `k`-step straight-line minimiser:

* **The fluctuation form** `Δ̃_k = Cᵀ (L^{(4-d)k} Δ_k) C` (`sliceForm`) is symmetric, coercive and
  bounded on `W`, uniformly in `k` and `N`: `‖w‖² ≤ c ⟨w, Δ̃_k w⟩ ≤ c' ‖w‖²`
  (`sum_sq_le_dotProduct_sliceForm_mulVec`, `dotProduct_sliceForm_mulVec_le`), from the slice
  coercivity and the coordinate bounds `‖w‖² ≤ ‖C w‖² ≤ (1 + L^d) ‖w‖²`.
* **Its inverse square root on `W`** `C_k^{1/2} = T^{-1/2} P` (`sliceCovarianceRoot`,
  `T = P Δ̃_k P + (1 - P)`) satisfies `C_k^{1/2} (P Δ̃_k P) C_k^{1/2} = P`
  (`sliceCovarianceRoot_mul_conj`): on `W` it is `Δ̃_k^{-1/2}`, the square root of the covariance
  `C_k = Δ̃_k⁻¹` of the Gaussian with density `exp (-⟨Z, Δ_k Z⟩ / 2)` on the slice.
* **It decays exponentially, uniformly in `k` and `N`** (`exists_isExpLocal_sliceCovarianceRoot`):
  `|C_k^{1/2}(l, l')| ≤ C e^{-γ d(l, l')}`, `C, γ` depending on `d, L` only. The proof is MBM1
  Lemma 3.1 for the local positive matrix `T`: `Δ̃_k` is local through the decay of `Δ_k`
  uniform in `k` (`exists_isExpLocal_lineCoarseForm`) and the locality of `C` and `P`.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Form

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (ι L N) in
/-- **The fluctuation form** `Δ̃_k = Cᵀ (L^{(4-d)k} Δ_k) C` on the slice coordinates. -/
noncomputable def sliceForm (k : ℕ) :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  (sliceCoordinate ι L N)ᵀ * ((((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι) •
    lineCoarseForm L (L * N) k) * sliceCoordinate ι L N

theorem transpose_sliceForm (k : ℕ) : (sliceForm ι L N k)ᵀ = sliceForm ι L N k := by
  simp only [sliceForm, transpose_mul, transpose_smul, transpose_lineCoarseForm,
    transpose_transpose, Matrix.mul_assoc]

theorem dotProduct_sliceForm_mulVec (k : ℕ) (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    w ⬝ᵥ (sliceForm ι L N k *ᵥ w) = (sliceCoordinate ι L N *ᵥ w) ⬝ᵥ
      (((((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι) • lineCoarseForm L (L * N) k) *ᵥ
        (sliceCoordinate ι L N *ᵥ w)) := by
  rw [sliceForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem dotProduct_sliceForm_mulVec_nonneg (k : ℕ) (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    0 ≤ w ⬝ᵥ (sliceForm ι L N k *ᵥ w) := by
  rw [dotProduct_sliceForm_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_lineCoarseForm_mulVec]
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ mul_self_nonneg _)

theorem dotProduct_self_eq_sum_sq (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    w ⬝ᵥ w = ∑ l, w l ^ 2 := by
  simp [dotProduct, sq]

/-- **The fluctuation form is coercive on `W`, uniformly in `k` and `N`**:
`‖w‖² ≤ c ⟨w, Δ̃_k w⟩` for `P w = w`, `c = sliceCurlConstant L d`. -/
theorem sum_sq_le_dotProduct_sliceForm_mulVec (hL : Odd L) (k : ℕ)
    {w : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hw : sliceProjection ι L N *ᵥ w = w) :
    w ⬝ᵥ w ≤ sliceCurlConstant L (Fintype.card ι) * (w ⬝ᵥ (sliceForm ι L N k *ᵥ w)) := by
  obtain ⟨hc, hτ⟩ := (sliceProjection_mulVec_eq_self_iff hL w).1 hw
  obtain ⟨hQ, hτ'⟩ := sliceCoordinate_mulVec_mem_slice hL hτ
  have h1 := sum_sq_le_sum_sq_sliceCoordinate_mulVec hL hc
  have h2 := sum_sq_le_dotProduct_smul_lineCoarseForm_mulVec k hQ hτ'
  rw [dotProduct_sliceForm_mulVec, dotProduct_self_eq_sum_sq]
  rw [dotProduct_self_eq_sum_sq] at h2
  exact h1.trans h2

/-- **The fluctuation form is bounded on `W`, uniformly in `k` and `N`**. -/
theorem dotProduct_sliceForm_mulVec_le (hL : Odd L) (k : ℕ)
    {w : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hw : centralProjection ι L N *ᵥ w = 0) :
    w ⬝ᵥ (sliceForm ι L N k *ᵥ w) ≤ 16 * Fintype.card ι * (Real.pi / 2) ^ (2 * Fintype.card ι + 4) *
      (1 + (L : ℝ) ^ Fintype.card ι) * (w ⬝ᵥ w) := by
  rw [dotProduct_sliceForm_mulVec]
  refine (dotProduct_smul_lineCoarseForm_mulVec_le k _).trans ?_
  rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
  have hK : (0 : ℝ) ≤ 16 * Fintype.card ι * (Real.pi / 2) ^ (2 * Fintype.card ι + 4) := by
    have := Real.pi_pos
    positivity
  calc 16 * Fintype.card ι * (Real.pi / 2) ^ (2 * Fintype.card ι + 4) *
        ∑ l, (sliceCoordinate ι L N *ᵥ w) l ^ 2
      ≤ 16 * Fintype.card ι * (Real.pi / 2) ^ (2 * Fintype.card ι + 4) *
          ((1 + (L : ℝ) ^ Fintype.card ι) * ∑ l, w l ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_sq_sliceCoordinate_mulVec_le hL hw) hK
    _ = _ := by ring

end Form

section Root

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (ι L N) in
/-- **The square root of the fluctuation covariance** `C_k^{1/2} = T^{-1/2} P`,
`T = P Δ̃_k P + (1 - P)`. -/
noncomputable def sliceCovarianceRoot (k : ℕ) :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  compressionInvSqrt (sliceProjection ι L N) (sliceForm ι L N k) * sliceProjection ι L N

/-- The coercivity of `Δ̃_k` on `W` with the constant `(c + 1)⁻¹`. -/
theorem inv_mul_dotProduct_le_dotProduct_sliceForm_mulVec (hL : Odd L) (k : ℕ)
    (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) (hw : sliceProjection ι L N *ᵥ w = w) :
    (sliceCurlConstant L (Fintype.card ι) + 1)⁻¹ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (sliceForm ι L N k *ᵥ w) := by
  have h := sum_sq_le_dotProduct_sliceForm_mulVec hL k hw
  have hc := sliceCurlConstant_nonneg (L := L) (Fintype.card ι)
  have hA := dotProduct_sliceForm_mulVec_nonneg (L := L) (N := N) k w
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- **`C_k^{1/2}` is the inverse square root of `Δ̃_k` on `W`**:
`C_k^{1/2} (P Δ̃_k P) C_k^{1/2} = P`. -/
theorem sliceCovarianceRoot_mul_conj (hL : Odd L) (k : ℕ) :
    sliceCovarianceRoot ι L N k *
        (sliceProjection ι L N * sliceForm ι L N k * sliceProjection ι L N) *
      sliceCovarianceRoot ι L N k = sliceProjection ι L N := by
  have hc := sliceCurlConstant_nonneg (L := L) (Fintype.card ι)
  have h := compressionInvSqrt_mul_conj (transpose_sliceProjection (L := L) (N := N))
    (sliceProjection_mul_self hL) (transpose_sliceForm (L := L) (N := N) k)
    (t₀ := (sliceCurlConstant L (Fintype.card ι) + 1)⁻¹) (by positivity)
    (inv_mul_dotProduct_le_dotProduct_sliceForm_mulVec hL k)
  unfold sliceCovarianceRoot
  exact h

/-- `C_k^{1/2}` commutes with `P`. -/
theorem sliceCovarianceRoot_eq (hL : Odd L) (k : ℕ) :
    sliceCovarianceRoot ι L N k =
      sliceProjection ι L N * compressionInvSqrt (sliceProjection ι L N) (sliceForm ι L N k) :=
  (commute_compressionInvSqrt (sliceProjection_mul_self hL)).eq

/-- **The square root of the fluctuation covariance decays exponentially, uniformly in `k` and the
torus**: `|C_k^{1/2}(l, l')| ≤ C e^{-γ d(l, l')}`, `C, γ` depending on `d` and `L` only. -/
theorem exists_isExpLocal_sliceCovarianceRoot (L : ℕ) [NeZero L] (hL : Odd L) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (k N : ℕ) [NeZero N],
      IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) (fun l ↦ l.site)
        (sliceCovarianceRoot ι L N k) C γ := by
  obtain ⟨aP, αP, hαP, hP⟩ := exists_isExpLocal_sliceProjection ι L
  obtain ⟨aD, αD, haD, hαD, hD⟩ := exists_isExpLocal_lineCoarseForm (ι := ι)
  set d := Fintype.card ι
  set κ : ℝ → ℝ := fun r ↦ d * (2 / (1 - Real.exp (-r))) ^ d with hκ
  have hκ0 : ∀ r, 0 < r → 0 ≤ κ r := fun r hr ↦ by
    have := two_div_one_sub_exp_neg_pos hr
    simp only [hκ]; positivity
  set aC : ℝ := (1 + (L : ℝ) ^ d / L) * Real.exp (d * L + 2 * L)
  have haC : 0 ≤ aC := by positivity
  set r1 := min 1 αD / 2
  have hr1 : 0 < r1 := by positivity
  set a1 := aC * aD * κ r1
  have ha1 : 0 ≤ a1 := by have := hκ0 r1 hr1; positivity
  set r2 := min r1 1 / 2
  have hr2 : 0 < r2 := by positivity
  set aA := a1 * aC * κ r2
  have haA : 0 ≤ aA := by have := hκ0 r2 hr2; positivity
  set c := sliceCurlConstant L d
  have hc : 0 ≤ c := sliceCurlConstant_nonneg d
  obtain ⟨C', γ', hC', hγ', hroot⟩ := exists_isExpLocal_compressionInvSqrt_mul (ι := ι)
    (t₀ := (c + 1)⁻¹) (a := aA) (α := r2) (c := max aP 0) (γ := αP) (by positivity) haA hr2
    (le_max_right _ _) hαP
  refine ⟨C', γ', hC', hγ', fun k N _ ↦ ?_⟩
  have hPl : IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) (fun l ↦ l.site)
      (sliceProjection ι L N) (max aP 0) αP := fun l l' ↦
    (hP N l l').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hCl : IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) (fun l ↦ l.site)
      (sliceCoordinate ι L N) aC 1 := isExpLocal_sliceCoordinate hL
  have hDl := hD L hL k (L * N)
  have h1 := hCl.transpose.mul_link hDl haC haD one_pos hαD
  have hAl := h1.mul_link hCl ha1 haC hr1 one_pos
  exact hroot (L * N) (sliceProjection ι L N) (sliceForm ι L N k) transpose_sliceProjection
    (sliceProjection_mul_self hL) (transpose_sliceForm k)
    (inv_mul_dotProduct_le_dotProduct_sliceForm_mulVec hL k) hPl hAl

end Root

end LatticeGauge.Abelian
