/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellInverse

/-!
# The unit-cell operator on a complex strip

[TP1] §4, proof of Proposition 4.2: for a real quasi-momentum `p` and a complex shift `i t` of one
coordinate `p_ν`, the unit-cell operator `𝒯(p + i t e_ν)` (`AffineSignedPerm.cellOperator`)

* moves by `‖𝒯(p + i t e_ν) - 𝒯(p)‖ ≤ (2 h + 4 e b) |t|` for `|t| ≤ 1`, `h` a bound of the
  external hop blocks (`l2_opNorm_cellOperator_update_sub_le`): the hop curve has rate `1/N` and
  is multiplied by `N`, the block curve has rate at most `1` and `‖Π(p)‖ ≤ 1`;
* is invertible with `‖𝒯(p + i t e_ν)⁻¹‖ ≤ 2 C_iv` for `|t| ≤ γ_Σ`
  (`exists_isUnit_cellOperator_strip`, the Neumann series of [TP1]);
* has derivatives in `p_ν` bounded by `‖𝒯_j‖ ≤ N^{1-j} e h + 2^j e² b` for `|Im p_ν| ≤ 1`
  (`l2_opNorm_cellOperatorDeriv_le`, [TP1] eq:term-Bloch-derivatives).

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §4, proof of Proposition 4.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- A bound of the external hop blocks, independent of the torus. -/
def hopBound : ℝ :=
  ∑ r : SignedPerm (Fin (n + 1)), ‖bondHopping γ w ρ r (Fin.last (n + 1))‖

theorem hopBound_nonneg : 0 ≤ hopBound γ w ρ :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

/-- **The external hop is bounded independently of the torus**: `‖H‖ ≤ ∑_r ‖B_r‖`. -/
theorem l2_opNorm_chamberHopLast_le : ‖chamberHopLast pN γ w ρ‖ ≤ hopBound γ w ρ :=
  l2_opNorm_hoppingMatrix_le (chamberNeighbor_involutive pN _).bijective _
    (hopBound_nonneg γ w ρ) fun x ↦ single_le_sum (f := fun r ↦
      ‖bondHopping γ w ρ r (Fin.last (n + 1))‖) (fun _ _ ↦ norm_nonneg _) (mem_univ x.2)

omit [NeZero N] [DecidableEq s] [Fintype s] in
theorem norm_momentumPhase_ofReal (q : Fin (n + 1) → ℝ) (r : SignedPerm (Fin (n + 1))) :
    ‖momentumPhase (fun μ ↦ (q μ : ℂ)) r‖ = 1 := by
  rw [momentumPhase, Complex.norm_exp]
  simp

/-- At a real momentum the hop coefficient is bounded by the hop bound. -/
theorem l2_opNorm_cellHopCoeff_le (p : Fin (n + 1) → ℝ) (ν : Fin (n + 1)) :
    ‖cellHopCoeff pN γ w ρ (fun μ ↦ (p μ : ℂ)) ν‖ ≤ hopBound γ w ρ := by
  rw [cellHopCoeff]
  refine (l2_opNorm_mul _ _).trans ?_
  have hd : ‖(diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      momentumPhase (fun μ ↦ update (fun μ ↦ (p μ : ℂ)) ν 0 μ / N) a.1.2)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦ ?_
    have h : (fun μ ↦ update (fun μ ↦ (p μ : ℂ)) ν 0 μ / N) =
        fun μ ↦ ((update p ν 0 μ / N : ℝ) : ℂ) := by
      funext μ
      by_cases hμ : μ = ν
      · subst hμ
        simp
      · simp [update_of_ne hμ]
    rw [h, norm_momentumPhase_ofReal]
  calc _ ≤ 1 * ‖chamberHopLast pN γ w ρ‖ :=
        mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ hopBound γ w ρ := by rw [one_mul]; exact l2_opNorm_chamberHopLast_le pN γ w ρ

omit [Fintype s] in
theorem cellBlockCoeff_ofReal (p : Fin (n + 1) → ℝ) (ν : Fin (n + 1)) :
    cellBlockCoeff (s := s) N (fun μ ↦ (p μ : ℂ)) ν =
      blockMean (fun _ ↦ ()) (cellPhaseCircle N (update p ν 0)) := by
  rw [cellBlockCoeff]
  have h : update (fun μ ↦ (p μ : ℂ)) ν 0 = fun μ ↦ (update p ν 0 μ : ℂ) := by
    funext μ
    by_cases hμ : μ = ν
    · subst hμ
      simp
    · simp [update_of_ne hμ]
  rw [h, cellPhase_ofReal]
  rfl

/-- At a real momentum the block coefficient is an orthogonal projection, of norm at most one. -/
theorem l2_opNorm_cellBlockCoeff_le (p : Fin (n + 1) → ℝ) (ν : Fin (n + 1)) :
    ‖cellBlockCoeff (s := s) N (fun μ ↦ (p μ : ℂ)) ν‖ ≤ 1 := by
  rw [cellBlockCoeff_ofReal]
  exact l2_opNorm_le_one_of_isHermitian_of_mul_self (isHermitian_blockMean _ _)
    (blockMean_mul_self _ _)

/-! ### The increment along a complex shift -/

/-- **The increment of the cell operator along an imaginary shift** of one coordinate:
`‖𝒯(p + i t e_ν) - 𝒯(p)‖ ≤ (2 h + 4 e b) |t|` for real `p` and `|t| ≤ 1`. -/
theorem l2_opNorm_cellOperator_update_sub_le (μ b : ℝ) (hb : 0 ≤ b) (p : Fin (n + 1) → ℝ)
    (ν : Fin (n + 1)) (t : ℝ) (ht : |t| ≤ 1) :
    ‖cellOperator pN γ w ρ μ b (update (fun μ ↦ (p μ : ℂ)) ν (p ν + t * Complex.I)) -
        cellOperator pN γ w ρ μ b (fun μ ↦ (p μ : ℂ))‖ ≤
      (2 * hopBound γ w ρ + 4 * Real.exp 1 * b) * |t| := by
  set P : Fin (n + 1) → ℂ := fun μ ↦ (p μ : ℂ)
  have hP : cellOperator pN γ w ρ μ b P = cellOperator pN γ w ρ μ b (update P ν (P ν)) := by
    rw [update_eq_self]
  rw [hP, cellOperator_update_eq, cellOperator_update_eq]
  set a := cellHopRate (s := s) N ν
  set lam := cellBlockRate (s := s) N ν
  set C₁ := cellHopCoeff pN γ w ρ P ν
  set C₂ := cellBlockCoeff (s := s) N P ν
  have hdiff : (N : ℂ) • chamberDiracInternal pN γ w ρ (ρ / 2 * ∑ i, w i) + (μ : ℂ) • 1 -
        (N : ℂ) • cexpCurve a 0 C₁ 0 (P ν + t * Complex.I) +
        (b : ℂ) • cexpCurve (-lam) lam C₂ 0 (P ν + t * Complex.I) -
      ((N : ℂ) • chamberDiracInternal pN γ w ρ (ρ / 2 * ∑ i, w i) + (μ : ℂ) • 1 -
        (N : ℂ) • cexpCurve a 0 C₁ 0 (P ν) + (b : ℂ) • cexpCurve (-lam) lam C₂ 0 (P ν)) =
      -((N : ℂ) • (cexpCurve a 0 C₁ 0 (P ν + t * Complex.I) - cexpCurve a 0 C₁ 0 (P ν))) +
        (b : ℂ) • (cexpCurve (-lam) lam C₂ 0 (P ν + t * Complex.I) -
          cexpCurve (-lam) lam C₂ 0 (P ν)) := by
    simp only [smul_sub]
    abel
  rw [hdiff]
  have hy : ‖(t : ℂ) * Complex.I‖ = |t| := by simp
  have ha : ‖a‖ ≤ (N : ℝ)⁻¹ := norm_cellHopRate_le ν
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hlam : ‖lam‖ ≤ 1 := norm_cellBlockRate_le ν
  have hlam' : ‖-lam‖ ≤ 1 := by rw [norm_neg]; exact hlam
  have hz0 : (P ν).im = 0 := by simp [P]
  -- the curves at the real point
  have hT₁ : ‖cexpCurve a 0 C₁ 0 (P ν)‖ ≤ hopBound γ w ρ := by
    refine (l2_opNorm_cexpCurve_zero_le a 0 (re_cellHopRate ν) (fun _ ↦ rfl) C₁ _).trans ?_
    rw [hz0, abs_zero, mul_zero, Real.exp_zero, one_mul]
    exact l2_opNorm_cellHopCoeff_le pN γ w ρ p ν
  have hT₂ : ‖cexpCurve (-lam) lam C₂ 0 (P ν)‖ ≤ 1 := by
    refine (l2_opNorm_cexpCurve_zero_le (-lam) lam (fun i ↦ by
      simp [lam, re_cellBlockRate]) (re_cellBlockRate ν) C₂ _).trans ?_
    rw [hz0, abs_zero, mul_zero, Real.exp_zero, one_mul]
    exact l2_opNorm_cellBlockCoeff_le p ν
  -- the increments
  have hI₁ := l2_opNorm_cexpCurve_zero_add_sub_le a 0 C₁ (P ν) ((t : ℂ) * Complex.I)
    (by rw [hy]; exact (mul_le_of_le_one_left (abs_nonneg t) (ha.trans hN1)).trans ht) (by simp)
  have hI₂ := l2_opNorm_cexpCurve_zero_add_sub_le (-lam) lam C₂ (P ν) ((t : ℂ) * Complex.I)
    (by rw [hy]; exact (mul_le_of_le_one_left (abs_nonneg t) hlam').trans ht)
    (by rw [hy]; exact (mul_le_of_le_one_left (abs_nonneg t) hlam).trans ht)
  rw [norm_zero, add_zero, zero_mul, Real.exp_zero, mul_one, hy] at hI₁
  rw [hy, norm_neg] at hI₂
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hb]
  have hh := hopBound_nonneg γ w ρ
  have hT10 := norm_nonneg (cexpCurve a 0 C₁ 0 (P ν))
  have hT20 := norm_nonneg (cexpCurve (-lam) lam C₂ 0 (P ν))
  have ht0 := abs_nonneg t
  have hexp : Real.exp (‖lam‖ * |t|) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 ((mul_le_of_le_one_left (abs_nonneg t) hlam).trans ht)
  have h1 : (N : ℝ) * ‖cexpCurve a 0 C₁ 0 (P ν + t * Complex.I) - cexpCurve a 0 C₁ 0 (P ν)‖ ≤
      2 * hopBound γ w ρ * |t| := by
    calc (N : ℝ) * ‖cexpCurve a 0 C₁ 0 (P ν + t * Complex.I) - cexpCurve a 0 C₁ 0 (P ν)‖
        ≤ N * (2 * ‖a‖ * |t| * ‖cexpCurve a 0 C₁ 0 (P ν)‖) :=
          mul_le_mul_of_nonneg_left hI₁ hN0.le
      _ ≤ N * (2 * (N : ℝ)⁻¹ * |t| * hopBound γ w ρ) := by gcongr
      _ = 2 * hopBound γ w ρ * |t| := by field_simp
  have h2 : b * ‖cexpCurve (-lam) lam C₂ 0 (P ν + t * Complex.I) -
      cexpCurve (-lam) lam C₂ 0 (P ν)‖ ≤ 4 * Real.exp 1 * b * |t| := by
    calc b * ‖cexpCurve (-lam) lam C₂ 0 (P ν + t * Complex.I) - cexpCurve (-lam) lam C₂ 0 (P ν)‖
        ≤ b * (2 * (‖lam‖ + ‖lam‖) * |t| * Real.exp (‖lam‖ * |t|) *
            ‖cexpCurve (-lam) lam C₂ 0 (P ν)‖) := mul_le_mul_of_nonneg_left hI₂ hb
      _ ≤ b * (2 * (1 + 1) * |t| * Real.exp 1 * 1) := by
          apply mul_le_mul_of_nonneg_left _ hb
          exact mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add hlam hlam) (by norm_num)) ht0)
            hexp (Real.exp_pos _).le (by positivity)) hT₂ hT20 (by positivity)
      _ = 4 * Real.exp 1 * b * |t| := by ring
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- **[TP1] proof of Prop. 4.2, the strip**: there are `C_iv > 0` and `0 < γ_Σ ≤ 1` such that for
every real quasi-momentum `p`, every coordinate `ν` and `|t| ≤ γ_Σ`, the cell operator
`𝒯(p + i t e_ν)` is invertible with `‖𝒯(p + i t e_ν)⁻¹‖ ≤ 2 C_iv`, uniformly in `N`, `μ ≥ 0` and
`b ∈ [b₋, b₊]` (the Neumann series around `𝒯(p)`). -/
theorem exists_isUnit_cellOperator_strip (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (N : ℕ) [NeZero N]
      (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) → ∀ (p : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ →
      bl ≤ b → b ≤ bu → ∀ (ν : Fin (n + 1)) (t : ℝ), |t| ≤ g →
        IsUnit (cellOperator pN γ w ρ μ b
          (update (fun μ ↦ (p μ : ℂ)) ν (p ν + t * Complex.I))) ∧
        ‖(cellOperator pN γ w ρ μ b
          (update (fun μ ↦ (p μ : ℂ)) ν (p ν + t * Complex.I)))⁻¹‖ ≤ 2 * K := by
  obtain ⟨K, hK, hbound⟩ := exists_cellOperator_inverse_bound (s := s) (bu := bu) hγ hγγ hw hρ
    hw0 hbl
  set c := 2 * hopBound γ w ρ + 4 * Real.exp 1 * max bu 0 with hc
  have hc0 : 0 ≤ c := by have := hopBound_nonneg γ w ρ; positivity
  refine ⟨K, hK, min 1 (1 / (2 * K * c + 1)), lt_min one_pos (by positivity), min_le_left _ _,
    ?_⟩
  intro N _ pN hp p μ b hμ hb hb' ν t ht
  have hb0 : 0 ≤ b := hbl.le.trans hb
  set A := cellOperator pN γ w ρ μ b (fun μ ↦ (p μ : ℂ))
  have hsq : ∀ v, ∑ a, ‖v a‖ ^ 2 ≤ K ^ 2 * ∑ a, ‖(A *ᵥ v) a‖ ^ 2 := fun v ↦ by
    have h := hbound N pN hp p μ b hμ hb hb' v
    have h0 : 0 ≤ ∑ a, ‖v a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
    have h1 : 0 ≤ ∑ a, ‖(A *ᵥ v) a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt h0, mul_pow, Real.sq_sqrt h1] at h2
  have ht1 : |t| ≤ 1 := ht.trans (min_le_left _ _)
  have ht2 : |t| * (2 * K * c + 1) ≤ 1 := by
    have := ht.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hdiff := l2_opNorm_cellOperator_update_sub_le pN γ w ρ μ b hb0 p ν t ht1
  have hcb : 2 * hopBound γ w ρ + 4 * Real.exp 1 * b ≤ c := by
    have : b ≤ max bu 0 := hb'.trans (le_max_left _ _)
    have he := Real.exp_pos 1
    rw [hc]
    nlinarith
  refine isUnit_and_l2_opNorm_inv_le_of_l2_opNorm_sub_le hK.le hsq ?_
  have ht0 := abs_nonneg t
  calc ‖_ - A‖ * K ≤ (2 * hopBound γ w ρ + 4 * Real.exp 1 * b) * |t| * K :=
        mul_le_mul_of_nonneg_right hdiff hK.le
    _ ≤ c * |t| * K := by gcongr
    _ ≤ 1 / 2 := by nlinarith

/-! ### The derivatives on the strip -/

/-- Each hopping derivative gains a power of the fine mesh. -/
theorem l2_opNorm_cellHopCurve_le (p : Fin (n + 1) → ℝ) (ν : Fin (n + 1)) (z : ℂ)
    (hz : |z.im| ≤ 1) (j : ℕ) :
    ‖cexpCurve (cellHopRate N ν) 0 (cellHopCoeff pN γ w ρ (fun μ ↦ (p μ : ℂ)) ν) j z‖ ≤
      (N : ℝ)⁻¹ ^ j * Real.exp 1 * hopBound γ w ρ := by
  set a := cellHopRate (s := s) N ν
  set C := cellHopCoeff pN γ w ρ (fun μ ↦ (p μ : ℂ)) ν
  have ha : ‖a‖ ≤ (N : ℝ)⁻¹ := norm_cellHopRate_le ν
  have ha1 : ‖a‖ ≤ 1 := ha.trans (inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le))
  have h0 : ‖cexpCurve a 0 C 0 z‖ ≤ Real.exp 1 * hopBound γ w ρ := by
    have h := l2_opNorm_cexpCurve_zero_le a 0 (re_cellHopRate ν) (fun _ ↦ rfl) C z
    rw [norm_zero, add_zero] at h
    exact h.trans (mul_le_mul (Real.exp_le_exp.2
      ((mul_le_mul ha1 hz (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))
      (l2_opNorm_cellHopCoeff_le pN γ w ρ p ν) (norm_nonneg _) (Real.exp_pos _).le)
  have h := l2_opNorm_cexpCurve_le a 0 C j z
  rw [norm_zero, add_zero] at h
  exact h.trans ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha j) h0
    (norm_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _).symm)

/-- **[TP1] eq:term-Bloch-derivatives**: along the coordinate `ν`, at a quasi-momentum real off
`ν` with `|Im p_ν| ≤ 1`, the derivatives of the cell operator satisfy
`‖𝒯_j‖ ≤ N (1/N)^j e h + 2^j e² b`; the first term is the hop part (`N^{1-j}`), the second the
block part. -/
theorem l2_opNorm_cellOperatorDeriv_le (b : ℝ) (hb : 0 ≤ b) (p : Fin (n + 1) → ℝ)
    (ν : Fin (n + 1)) (z : ℂ) (hz : |z.im| ≤ 1) (j : ℕ) :
    ‖cellOperatorDeriv (s := s) pN γ w ρ b ν j (update (fun μ ↦ (p μ : ℂ)) ν z)‖ ≤
      N * (N : ℝ)⁻¹ ^ j * Real.exp 1 * hopBound γ w ρ + 2 ^ j * Real.exp 2 * b := by
  set P : Fin (n + 1) → ℂ := fun μ ↦ (p μ : ℂ)
  rw [cellOperatorDeriv, cellHopCoeff_update, cellBlockCoeff_update, update_self]
  set a := cellHopRate (s := s) N ν
  set lam := cellBlockRate (s := s) N ν
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hlam : ‖lam‖ ≤ 1 := norm_cellBlockRate_le ν
  have hz0 := abs_nonneg z.im
  have h₁ : ‖cexpCurve a 0 (cellHopCoeff pN γ w ρ P ν) j z‖ ≤
      (N : ℝ)⁻¹ ^ j * Real.exp 1 * hopBound γ w ρ :=
    l2_opNorm_cellHopCurve_le pN γ w ρ p ν z hz j
  have h₂ : ‖cexpCurve (-lam) lam (cellBlockCoeff (s := s) N P ν) j z‖ ≤ 2 ^ j * Real.exp 2 := by
    refine (l2_opNorm_cexpCurve_le _ _ _ j z).trans ?_
    rw [norm_neg]
    have h0 : ‖cexpCurve (-lam) lam (cellBlockCoeff (s := s) N P ν) 0 z‖ ≤
        Real.exp 2 * 1 :=
      (l2_opNorm_cexpCurve_zero_le (-lam) lam (fun i ↦ by simp [lam, re_cellBlockRate])
      (re_cellBlockRate ν) (cellBlockCoeff (s := s) N P ν) z).trans (mul_le_mul
        (Real.exp_le_exp.2 (by rw [norm_neg]; nlinarith [norm_nonneg lam]))
        (l2_opNorm_cellBlockCoeff_le p ν) (norm_nonneg _) (Real.exp_pos _).le)
    calc (‖lam‖ + ‖lam‖) ^ j * ‖cexpCurve (-lam) lam (cellBlockCoeff (s := s) N P ν) 0 z‖
        ≤ 2 ^ j * (Real.exp 2 * 1) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) j) h0 (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hb]
  have := mul_le_mul_of_nonneg_left h₁ hN0.le
  have := mul_le_mul_of_nonneg_left h₂ hb
  nlinarith

end AffineSignedPerm
