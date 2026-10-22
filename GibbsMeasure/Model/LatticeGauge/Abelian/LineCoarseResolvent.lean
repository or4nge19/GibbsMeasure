/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceForm

/-!
# The coarse resolvent of the `k`-step form

For the normalised coarse form `s Δ_k`, `s = L^{(4-d)k}`, of the straight-line block step
(`lineCoarseForm`) and a coupling `a > 0`, the resolvent `(s Δ_k + a)⁻¹` on the unit lattice is
exponentially local, uniformly in the odd side `L`, the level `k` and the torus
(`exists_isExpLocal_inv_smul_lineCoarseForm_add`). It is the coarse factor of the `k`-step
propagator `G_k = H_k (Δ_k + a)⁻¹ H_kᵀ + (fine fluctuation part)` (CMP 95 (1.110) for the coarse
part; `Matrix.constrainedMinimizer_mul_mul_transpose_add` is the decomposition). The fine
fluctuation part is not treated here.

* `abs_inv_apply_le_of_isExpLocal`: a matrix on the links with `T ≥ t₀ > 0` and entries at most
  `C e^{-g d}` has an inverse with entries at most `(t₀ / 2)⁻¹ e^{-θ d}`, uniformly in the torus
  (the Combes–Thomas form of `Matrix.abs_inv_smul_one_add_apply_le_and_abs_cfc_inv_sqrt_apply_le`).
* `posSemidef_lineCoarseForm`: `Δ_k ≥ 0`.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The inverse of an exponentially local positive matrix on the links decays**, uniformly in
the torus size: if `T ≥ t₀ > 0` and `|T (l, l')| ≤ C e^{-g d(l, l')}`, then
`|T⁻¹ (l, l')| ≤ (t₀ / 2)⁻¹ e^{-θ d(l, l')}`, `θ = min (g/2) (t₀ / (2 C S))`, for every
`S ≥ (4/g) d (2 / (1 - e^{-g/4}))^d`. -/
theorem abs_inv_apply_le_of_isExpLocal {M : ℕ} [NeZero M]
    {T : Matrix (LatticeLink (ι → ZMod M) ι) (LatticeLink (ι → ZMod M) ι) ℝ} {t₀ C g S : ℝ}
    (ht₀ : 0 < t₀) (hT : (T - t₀ • 1).PosSemidef) (hC : 0 ≤ C) (hg : 0 < g)
    (hloc : IsExpLocal (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) (fun l ↦ l.site)
      T C g)
    (hS : 4 / g * (Fintype.card ι * (2 / (1 - Real.exp (-(g / 4)))) ^ Fintype.card ι) ≤ S)
    (l l' : LatticeLink (ι → ZMod M) ι) :
    |T⁻¹ l l'| ≤
      (t₀ / 2)⁻¹ * Real.exp (-(min (g / 2) (t₀ / (2 * C * S)) * torusDist l.site l'.site)) := by
  have hS0 : 0 ≤ S := by
    have := two_div_one_sub_exp_neg_pos (show 0 < g / 4 by positivity)
    exact le_trans (by positivity) hS
  have hsum : ∀ a : LatticeLink (ι → ZMod M) ι, Real.exp (g * 0 / 2) *
      ∑ b : LatticeLink (ι → ZMod M) ι,
        (torusDist a.site b.site + 0) * Real.exp (-(g * torusDist a.site b.site / 2)) ≤ S := by
    intro a
    have h := sum_torusDist_mul_exp_neg_link_le (ι := ι) a.site (show 0 < g / 2 by positivity)
    have e1 : g / 2 / 2 = g / 4 := by ring
    have e2 : 2 / (g / 2) = 4 / g := by field_simp; ring
    rw [e1, e2] at h
    simp only [mul_zero, zero_div, Real.exp_zero, one_mul, add_zero]
    refine le_trans (le_of_eq ?_) (h.trans hS)
    refine sum_congr rfl fun b _ ↦ ?_
    ring_nf
  have key := abs_inv_smul_one_add_apply_le_and_abs_cfc_inv_sqrt_apply_le
    (d := fun a b : LatticeLink (ι → ZMod M) ι ↦ torusDist a.site b.site) (φ := 0)
    ht₀ hT (fun a ↦ torusDist_self _) (fun a b ↦ torusDist_comm _ _)
    (fun a b c ↦ by simpa using torusDist_triangle a.site b.site c.site) hg (fun a b ↦ hloc a b)
    hsum (mul_nonneg hC hS0) l l'
  have h := key.1 0 le_rfl
  rwa [zero_smul, zero_add, add_zero] at h

/-- **The coarse form is positive semidefinite**: `⟨B, Δ_k B⟩ = ‖curl H_k B‖² ≥ 0`. -/
theorem posSemidef_lineCoarseForm {L N : ℕ} [NeZero L] [NeZero N] (k : ℕ) :
    (lineCoarseForm (ι := ι) L N k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_lineCoarseForm]
  · rw [star_trivial, dotProduct_lineCoarseForm_mulVec]
    exact sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- **The coarse resolvent is exponentially local, uniformly in `L`, `k` and the torus**: for
`a > 0` there are `C, γ > 0` with `|(L^{(4-d)k} Δ_k + a)⁻¹ (l, l')| ≤ C e^{-γ d(l, l')}` for every
odd `L`, every `k` and every torus. -/
theorem exists_isExpLocal_inv_smul_lineCoarseForm_add {a : ℝ} (ha : 0 < a) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (L : ℕ) [NeZero L], Odd L → ∀ (k N : ℕ) [NeZero N],
      IsExpLocal (M := N) (fun l : LatticeLink (ι → ZMod N) ι ↦ l.site) (fun l ↦ l.site)
        ((((((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι) • lineCoarseForm L N k) +
          a • 1)⁻¹) C γ := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_isExpLocal_lineCoarseForm (ι := ι)
  set S := 4 / γ * (Fintype.card ι * (2 / (1 - Real.exp (-(γ / 4)))) ^ Fintype.card ι) + 1
  have hS : 0 < S := by
    have := two_div_one_sub_exp_neg_pos (show 0 < γ / 4 by positivity)
    positivity
  refine ⟨(a / 2)⁻¹, min (γ / 2) (a / (2 * (C + a) * S)), by positivity,
    lt_min (half_pos hγ) (by positivity), fun L _ hL k N _ l l' ↦ ?_⟩
  set s := ((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι
  have hs : 0 ≤ s := by positivity
  have hloc : IsExpLocal (M := N) (fun l : LatticeLink (ι → ZMod N) ι ↦ l.site) (fun l ↦ l.site)
      (s • lineCoarseForm L N k + a • 1) (C + a) γ := by
    intro l l'
    have h1 := h L hL k N l l'
    have h2 := (isExpLocal_one (fun l : LatticeLink (ι → ZMod N) ι ↦ l.site) γ) l l'
    rw [Matrix.add_apply]
    change |(s • lineCoarseForm L N k) l l' + a * (1 : Matrix _ _ ℝ) l l'| ≤ _
    calc |(s • lineCoarseForm L N k) l l' + a * (1 : Matrix _ _ ℝ) l l'|
        ≤ |(s • lineCoarseForm L N k) l l'| + |a * (1 : Matrix _ _ ℝ) l l'| := abs_add_le _ _
      _ = |(s • lineCoarseForm L N k) l l'| + a * |(1 : Matrix _ _ ℝ) l l'| := by
          rw [abs_mul, abs_of_pos ha]
      _ ≤ C * Real.exp (-(γ * torusDist l.site l'.site)) +
          a * (1 * Real.exp (-(γ * torusDist l.site l'.site))) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha.le)
      _ = (C + a) * Real.exp (-(γ * torusDist l.site l'.site)) := by ring
  have hT : (s • lineCoarseForm L N k + a • 1 -
      a • (1 : Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ)).PosSemidef := by
    rw [add_sub_cancel_right]
    exact (posSemidef_lineCoarseForm k).smul hs
  exact abs_inv_apply_le_of_isExpLocal ha hT (by positivity) hγ hloc
    (le_add_of_nonneg_right zero_le_one) l l'

end LatticeGauge.Abelian
