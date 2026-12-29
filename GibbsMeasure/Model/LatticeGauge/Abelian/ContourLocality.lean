/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LoopCurvature
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity

/-!
# Locality of the nested contour sums

The nested contour sum `τ_k A (x)` (FBM1's averaging phase) reads the link field `A` only on the
links based in the block of side `L^k` of `x`: the contour from each nested centre to the next lies
in the box of its two ends (`exists_eq_of_mem_pathLinks_of_mem_contourFamily`), and both ends lie
in that block (`blockIndex_pow_blockCenter`).

* `blockIndex_eq_of_min_le_of_le_max`: a site between two sites of one block lies in the block.
* `abs_contourSumₗ_le_of_pathLinks`: the contour average is bounded by the field on the links of
  its contours.
* `abs_nestedContourSumₗ_le_of_block`: if `|A| ≤ ε` on the links based in the block of `x`, then
  `|τ_k A (x)| ≤ d (L^k - 1) / 2 · ε`, `d = |ι|` (the local form of `norm_nestedContourSumₗ_le`);
  `norm_complexExtend_nestedContourSumₗ_le_of_block` at complex link fields.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (the averaging phases).
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A site between two sites of one block of `ℤ^ι` lies in that block. -/
theorem blockIndex_eq_of_min_le_of_le_max {L : ℕ} {a b z : ι → ℤ}
    (hab : blockIndex L a = blockIndex L b)
    (h : ∀ ν, min (a ν) (b ν) ≤ z ν ∧ z ν ≤ max (a ν) (b ν)) :
    blockIndex L z = blockIndex L a := by
  funext ν
  have hν := congrFun hab ν
  simp only [blockIndex] at hν ⊢
  rcases Nat.eq_zero_or_pos L with hL | hL
  · simp [hL]
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  obtain ⟨h1, h2⟩ := h ν
  have l1 := Int.ediv_le_ediv hL' h1
  have l2 := Int.ediv_le_ediv hL' h2
  rcases le_total (a ν) (b ν) with hle | hle
  · rw [min_eq_left hle] at l1
    rw [max_eq_right hle] at l2
    omega
  · rw [min_eq_right hle] at l1
    rw [max_eq_left hle] at l2
    omega

/-- **The contour average is read on its contours**: if `|A| ≤ ε` on every link of every contour
of offset `m` from `x`, then `|τ A| ≤ |m|₁ ε`. -/
theorem abs_contourSumₗ_le_of_pathLinks (e : ι → X) (x : X) (m : ι → ℤ)
    {A : LatticeLink X ι → ℝ} {ε : ℝ}
    (hA : ∀ w ∈ contourFamily m, ∀ l ∈ pathLinks e x w, ‖A l‖ ≤ ε) :
    ‖contourSumₗ e x m A‖ ≤ (∑ ν, (m ν).natAbs : ℕ) * ε := by
  rw [contourSumₗ_apply, norm_mul, norm_inv, Real.norm_natCast]
  calc
    (#(contourFamily m) : ℝ)⁻¹ * ‖∑ w ∈ contourFamily m, pathSum e A x w‖
        ≤ (#(contourFamily m) : ℝ)⁻¹ *
          ∑ w ∈ contourFamily m, ((∑ ν, (m ν).natAbs : ℕ) : ℝ) * ε := by
      gcongr
      exact (norm_sum_le _ _).trans (sum_le_sum fun w hw ↦ by
        simpa only [length_of_mem_contourFamily hw] using
          (norm_pathSum_le (e := e) (x := x) (w := w) fun l hl ↦ hA w hw l hl))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast (card_contourFamily_pos m).ne'), one_mul]

/-- **Locality of the nested contour sums**: if `|A| ≤ ε` on the links based in the block of side
`L^k` of `x` (pulled back to `ℤ^ι` by `p`), then `|τ_k A (x)| ≤ d (L^k - 1) / 2 · ε`. -/
theorem abs_nestedContourSumₗ_le_of_block (p : (ι → ℤ) →+ X) {L : ℕ} (hL : Odd L) (k : ℕ)
    (x : ι → ℤ) {A : LatticeLink X ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ (z : ι → ℤ) (μ : ι), blockIndex (L ^ k) z = blockIndex (L ^ k) x →
      |A ⟨p z, μ⟩| ≤ ε) :
    |nestedContourSumₗ p L k x A| ≤ Fintype.card ι * ((L : ℝ) ^ k - 1) / 2 * ε := by
  rw [nestedContourSumₗ_apply_eq]
  set c := fun j ↦ blockCenter (L ^ j) (blockIndex (L ^ j) x) with hcdef
  have hc : ∀ j ≤ k, blockIndex (L ^ k) (c j) = blockIndex (L ^ k) x := fun j hj ↦
    blockIndex_pow_blockCenter hL.pos hj x
  have hlen (ν : ι) : ∑ j ∈ range k, |((c j ν - c (j + 1) ν : ℤ) : ℝ)| ≤
      ((L : ℝ) ^ k - 1) / 2 := by
    have h := two_mul_sum_abs_blockCenter_sub_le hL k x ν
    have h' : 2 * ∑ j ∈ range k, |((c j ν - c (j + 1) ν : ℤ) : ℝ)| ≤
        (L : ℝ) ^ k - 1 := by exact_mod_cast h
    linarith
  have hloc : ∀ j ∈ range k, ‖contourSumₗ (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) (c (j + 1))
      (c j - c (j + 1)) (fun l ↦ A ⟨p l.site, l.dir⟩)‖ ≤
        ((∑ ν, ((c j - c (j + 1)) ν).natAbs : ℕ) : ℝ) * ε := fun j hj ↦ by
    have hjk : j + 1 ≤ k := mem_range.1 hj
    refine abs_contourSumₗ_le_of_pathLinks _ _ _ fun w hw l hl ↦ ?_
    obtain ⟨q, hq, -, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hw hl
    rw [sum_zsmul_single_one] at hsite
    have hb : blockIndex (L ^ k) l.site = blockIndex (L ^ k) x := by
      rw [← hc (j + 1) hjk]
      refine blockIndex_eq_of_min_le_of_le_max (b := c j)
        ((hc (j + 1) hjk).trans (hc j (by omega)).symm) fun ν ↦ ?_
      have hν := hq ν
      rw [hsite]
      simp only [Pi.add_apply, Int.cast_id, Pi.sub_apply] at hν ⊢
      constructor <;> omega
    rw [Real.norm_eq_abs]
    exact hA l.site l.dir hb
  calc |∑ j ∈ range k, contourSumₗ (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) (c (j + 1))
        (c j - c (j + 1)) (fun l ↦ A ⟨p l.site, l.dir⟩)|
      ≤ ∑ j ∈ range k, ((∑ ν, ((c j - c (j + 1)) ν).natAbs : ℕ) : ℝ) * ε :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hloc)
    _ = (∑ ν, ∑ j ∈ range k, |((c j ν - c (j + 1) ν : ℤ) : ℝ)|) * ε := by
      rw [← sum_mul, sum_comm]
      simp only [Nat.cast_sum, Pi.sub_apply, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ (∑ _ν : ι, ((L : ℝ) ^ k - 1) / 2) * ε :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun ν _ ↦ hlen ν) hε
    _ = _ := by simp [mul_div_assoc]

/-- **Locality of the nested contour sums at complex link fields**: if `|A| ≤ ε` on the links
based in the block of side `L^k` of `x`, then `|τ_k A (x)| ≤ d (L^k - 1) / 2 · ε` for the
complex-linear extension. -/
theorem norm_complexExtend_nestedContourSumₗ_le_of_block (p : (ι → ℤ) →+ X) {L : ℕ}
    (hL : Odd L) (k : ℕ) (x : ι → ℤ) {A : LatticeLink X ι → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ (z : ι → ℤ) (μ : ι), blockIndex (L ^ k) z = blockIndex (L ^ k) x →
      ‖A ⟨p z, μ⟩‖ ≤ ε) :
    ‖(nestedContourSumₗ p L k x).complexExtend A‖ ≤
      Fintype.card ι * ((L : ℝ) ^ k - 1) / 2 * ε := by
  set J := {j : (ι → ℤ) × ι // blockIndex (L ^ k) j.1 = blockIndex (L ^ k) x}
  refine LinearMap.norm_complexExtend_le_of_abs_le (nestedContourSumₗ p L k x)
    (fun j : J ↦ LinearMap.proj (R := ℝ) (φ := fun _ : LatticeLink X ι ↦ ℝ) ⟨p j.1.1, j.1.2⟩)
    (fun B hB ↦ abs_nestedContourSumₗ_le_of_block p hL k x hε fun z μ hz ↦ hB ⟨(z, μ), hz⟩) A
    fun j ↦ ?_
  rw [LinearMap.complexExtend_apply]
  simp only [LinearMap.proj_apply]
  rw [mul_comm Complex.I, Complex.re_add_im]
  exact hA j.1.1 j.1.2 j.2

end LatticeGauge.Abelian
