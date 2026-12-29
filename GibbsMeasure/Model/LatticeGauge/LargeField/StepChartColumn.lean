/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartDerivative

/-!
# The column bound of the derivative of the composite of normalised steps (T2-5)

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985) 17, §D,
(143)–(157), Proposition 5, at the flat background (`U₀ = 1`; the §F use of CMP 102b; the
regular-background form is owed as T2′).

* `IsStepChart.sum_norm_fderiv_towerStepChart_le` — **T2-5 at the flat background**: for a field
  `Y` of the finest torus with `‖Y‖ ≤ e` and the smallness `8 K₂ L^{K-j} e ≤ L²`,
  `2 L^{K-j-1} e ≤ r / 4`, `C₃ L^{K-j-1} e ≤ 1` (`K₂ = 8 B / r²`, `C₃ = 16 d K₂ L^d / L²`), every
  level `m ∈ [j, K]` of the logarithmic composite has, for every fine field `δ`,
  `∑_c ‖D_m(0) δ (c)‖ ≤ ρ^{K-m} ∑_l ‖δ l‖` (the linear composite, `ρ = L^{1-d}`: (146)–(147)) and
  `∑_c ‖(D_m(Y) − D_m(0)) δ (c)‖ ≤ C₃ (L^{K-m} e) ρ^{K-m} ∑_l ‖δ l‖` ((149), (157) in column
  form). Proof: decreasing induction with `sum_norm_comp_sub_comp_apply_le` (the one-level form
  of (153)–(154) at `ε = 0`), the chain rule `fderiv_towerStepChart_of_lt`, (148) for the whole
  chart, and the closing of the constants: `C₃ ρ L = 16 d K₂`, `C₃ ρ ≤ 8 d K₂` for `L ≥ 2`, so the
  recursion factor of the remainder is `L^{-1}` (the print's is `(2 − L^{-1}) L^{-1}`, (154)).
  ALTERNATIVE PROOF of (149)/(157): column sums (`ℓ¹` over the rows) instead of the pointwise
  `Q_j″` weights of the print; the counts are (125) and (140) (`StepChartLevel`).
-/

@[expose] public section

open Complex Metric Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChart

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **T2-5 at the flat background: the column bound of the derivative of the composite** (CMP 98
(143)–(157), Proposition 5, at `U₀ = 1`): let `M₀ ≤ N`, `‖Y‖ ≤ e`, `K₂ = 8 B / r²`,
`ρ = L^{-d} L`, `C₃ = 16 d K₂ L^d / L²`, and `8 K₂ L^{K-j} e ≤ L²`, `2 L^{K-j-1} e ≤ r / 4`,
`C₃ L^{K-j-1} e ≤ 1`. Then for every level `m ∈ [j, K]` and fine field `δ`,
`∑_c ‖D_m(0) δ c‖ ≤ ρ^{K-m} ∑_l ‖δ l‖` and
`∑_c ‖(D_m(Y) − D_m(0)) δ c‖ ≤ C₃ (L^{K-m} e) (ρ^{K-m} ∑_l ‖δ l‖)`, `D_m` the derivative of the
logarithmic composite of level `m`. -/
theorem sum_norm_fderiv_towerStepChart_le (hS : IsStepChart L M₀ S r B) (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] (hN : M₀ ≤ N) {j : ℕ}
    {Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {e K₂ ρ C₃ : ℝ}
    (hK₂ : K₂ = 8 * B / r ^ 2) (hρ : ρ = ((L : ℝ) ^ Fintype.card ι)⁻¹ * L)
    (hC₃ : C₃ = 16 * Fintype.card ι * K₂ * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (hY : ‖Y‖ ≤ e) (h1 : 8 * K₂ * (L : ℝ) ^ (K - j) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (L : ℝ) ^ (K - j - 1) * e ≤ r / 4) (h3 : C₃ * ((L : ℝ) ^ (K - j - 1) * e) ≤ 1)
    (δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) :
    ∑ c, ‖fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
          towerStepChart S Y' m) 0 δ c‖ ≤ ρ ^ (K - m) * ∑ l, ‖δ l‖ ∧
      ∑ c, ‖(fderiv ℂ (fun Y' ↦ towerStepChart S Y' m) Y -
          fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y' m) 0) δ c‖ ≤
        C₃ * ((L : ℝ) ^ (K - m) * e) * (ρ ^ (K - m) * ∑ l, ‖δ l‖) := by
  have hr := hS.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.norm_le N hN)
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact div_nonneg (by linarith) (by positivity)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL0 _
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact mul_nonneg (inv_nonneg.2 hLd.le) hL0.le
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hK₂0) hLd.le)
      (by positivity)
  have he0 : 0 ≤ e := (norm_nonneg _).trans hY
  have hW0 : 0 ≤ ∑ l, ‖δ l‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hvi : C₃ * ρ * L = 16 * Fintype.card ι * K₂ := by
    rw [hC₃, hρ]
    field_simp
  have hv : C₃ * ρ ≤ 8 * Fintype.card ι * K₂ := by
    refine le_of_mul_le_mul_right ?_ hL0
    rw [hvi]
    nlinarith [mul_nonneg hd0 hK₂0]
  have h1' : 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - j) * e ≤ (L : ℝ) ^ 2 := by
    rw [← hK₂]
    exact h1
  have hsize (m' : ℕ) (hjm' : j ≤ m') (hm'K : m' ≤ K) :
      ‖towerStepChart S Y m'‖ ≤ 2 * (L : ℝ) ^ (K - m') * e :=
    (hS.norm_towerStepChart_le hL hN hY h1' h2 hjm' hm'K).2
  have hball (m' : ℕ) (hjm' : j < m') (hm'K : m' ≤ K) : towerStepChart S Y m' ∈ ball 0 r := by
    refine mem_ball_zero_iff.2 ((hsize m' hjm'.le hm'K).trans_lt ?_)
    have hpow : (L : ℝ) ^ (K - m') ≤ (L : ℝ) ^ (K - j - 1) := pow_le_pow_right₀ hL1 (by omega)
    nlinarith [mul_le_mul_of_nonneg_right hpow he0]
  have hball0 (m' : ℕ) (hm'K : m' ≤ K) :
      towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) m' ∈ ball 0 r := by
    rw [hS.towerStepChart_zero hN hm'K]
    exact mem_ball_self hr
  revert hjm
  induction hmK using Nat.decreasingInduction with
  | self =>
    intro _
    refine ⟨?_, ?_⟩
    · rw [fderiv_towerStepChart_self]
      simp
    · rw [fderiv_towerStepChart_self, fderiv_towerStepChart_self, sub_self]
      simp only [_root_.zero_apply, Pi.zero_apply, norm_zero, sum_const_zero]
      exact mul_nonneg (mul_nonneg hC₃0 (mul_nonneg (pow_nonneg hL0.le _) he0))
        (mul_nonneg (pow_nonneg hρ0 _) hW0)
  | of_succ m hmK ih =>
    intro hjm
    obtain ⟨ihl, ihg⟩ := ih (by omega)
    have hM : M₀ ≤ towerSize L N m := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
    have hYb : ∀ m', m < m' → m' ≤ K → towerStepChart S Y m' ∈ ball 0 r :=
      fun m' h h' ↦ hball m' (by omega) h'
    have h0b : ∀ m', m < m' → m' ≤ K →
        towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) m' ∈ ball 0 r :=
      fun m' _ h' ↦ hball0 m' h'
    rw [hS.fderiv_towerStepChart_of_lt hN hmK hYb, hS.fderiv_towerStepChart_of_lt hN hmK h0b]
    have hpow : (L : ℝ) ^ (K - (m + 1)) ≤ (L : ℝ) ^ (K - j - 1) :=
      pow_le_pow_right₀ hL1 (by omega)
    have hs0 : 0 ≤ 2 * (L : ℝ) ^ (K - (m + 1)) * e :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL0.le _)) he0
    have hs : 2 * (L : ℝ) ^ (K - (m + 1)) * e ≤ r / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hpow he0]
    have hz : ‖towerStepChart S Y (m + 1)‖ ≤ 2 * (L : ℝ) ^ (K - (m + 1)) * e :=
      hsize (m + 1) (by omega) hmK
    have hP0 : ∀ (w : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → A)
        (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
        ‖fderiv ℂ (stepChart S (towerSize L N m))
            (towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (m + 1))
            w c‖ ≤
          ((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c.site),
              ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
          0 * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖w l‖) := by
      intro w c
      rw [hS.towerStepChart_zero hN (i := m + 1) hmK]
      exact hS.norm_fderiv_zero_apply_le hM w c
    have h148 : ∀ (w : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → A)
        (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
        ‖(fderiv ℂ (stepChart S (towerSize L N m)) (towerStepChart S Y (m + 1)) -
            fderiv ℂ (stepChart S (towerSize L N m))
              (towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (m + 1)))
            w c‖ ≤
          8 * B / r ^ 2 * (2 * (L : ℝ) ^ (K - (m + 1)) * e) *
            ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖w l‖ := by
      intro w c
      rw [hS.towerStepChart_zero hN (i := m + 1) hmK]
      exact hS.norm_fderiv_stepChart_sub_apply_le hM hs0 hs hz w c
    have hκ : 0 ≤ 8 * B / r ^ 2 * (2 * (L : ℝ) ^ (K - (m + 1)) * e) := by
      rw [← hK₂]
      exact mul_nonneg hK₂0 hs0
    have hstep := sum_norm_comp_sub_comp_apply_le hκ le_rfl h148 hP0
      (Dz := fderiv ℂ (fun Y' ↦ towerStepChart S Y' (m + 1)) Y)
      (D0 := fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y' (m + 1)) 0) δ
    rw [mul_zero, add_zero, ← hρ, ← hK₂] at hstep
    have hstep' : ∑ c, ‖((fderiv ℂ (stepChart S (towerSize L N m))
          (towerStepChart S Y (m + 1))).comp
          (fderiv ℂ (fun Y' ↦ towerStepChart S Y' (m + 1)) Y) -
        (fderiv ℂ (stepChart S (towerSize L N m))
          (towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (m + 1))).comp
          (fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y' (m + 1)) 0)) δ c‖ ≤
        2 * Fintype.card ι * (K₂ * (2 * (L : ℝ) ^ (K - (m + 1)) * e)) *
          (∑ c, ‖fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y' (m + 1)) 0 δ c‖ +
            ∑ c, ‖(fderiv ℂ (fun Y' ↦ towerStepChart S Y' (m + 1)) Y -
              fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y' (m + 1)) 0) δ c‖) +
        ρ * ∑ c, ‖(fderiv ℂ (fun Y' ↦ towerStepChart S Y' (m + 1)) Y -
              fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y' (m + 1)) 0) δ c‖ := hstep
    have hlam' := sum_norm_le_of_lineSumKernelBound le_rfl
      (hP0 (fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y' (m + 1)) 0 δ))
    rw [mul_zero, add_zero, ← hρ] at hlam'
    have hlam : ∑ c, ‖((fderiv ℂ (stepChart S (towerSize L N m))
          (towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (m + 1))).comp
          (fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y' (m + 1)) 0)) δ c‖ ≤
        ρ * ∑ c, ‖fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y' (m + 1)) 0 δ c‖ := hlam'
    have hk : K - m = K - (m + 1) + 1 := by omega
    rw [hk, pow_succ, pow_succ]
    refine ⟨?_, ?_⟩
    · calc _ ≤ ρ * ∑ c, ‖fderiv ℂ (fun Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y' (m + 1)) 0 δ c‖ := hlam
        _ ≤ ρ * (ρ ^ (K - (m + 1)) * ∑ l, ‖δ l‖) := mul_le_mul_of_nonneg_left ihl hρ0
        _ = ρ ^ (K - (m + 1)) * ρ * ∑ l, ‖δ l‖ := by ring
    · have hiv : C₃ * ((L : ℝ) ^ (K - (m + 1)) * e) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow he0) hC₃0).trans h3
      have hXG : 0 ≤ (L : ℝ) ^ (K - (m + 1)) * e * (ρ ^ (K - (m + 1)) * ∑ l, ‖δ l‖) :=
        mul_nonneg (mul_nonneg (pow_nonneg hL0.le _) he0) (mul_nonneg (pow_nonneg hρ0 _) hW0)
      have hκ' : 0 ≤ 2 * (Fintype.card ι : ℝ) * (K₂ * (2 * (L : ℝ) ^ (K - (m + 1)) * e)) :=
        mul_nonneg (mul_nonneg (by norm_num) hd0) (mul_nonneg hK₂0 hs0)
      have i1 := mul_le_mul_of_nonneg_left ihl hκ'
      have i2 := mul_le_mul_of_nonneg_left ihg hκ'
      have i3 := mul_le_mul_of_nonneg_left ihg hρ0
      have i4 := mul_le_mul_of_nonneg_right hiv
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hK₂0) hXG :
          (0 : ℝ) ≤ 4 * Fintype.card ι * K₂ *
            ((L : ℝ) ^ (K - (m + 1)) * e * (ρ ^ (K - (m + 1)) * ∑ l, ‖δ l‖)))
      have i5 := mul_le_mul_of_nonneg_right hv hXG
      have i6 : C₃ * ρ * L * ((L : ℝ) ^ (K - (m + 1)) * e * (ρ ^ (K - (m + 1)) * ∑ l, ‖δ l‖)) =
          16 * Fintype.card ι * K₂ *
            ((L : ℝ) ^ (K - (m + 1)) * e * (ρ ^ (K - (m + 1)) * ∑ l, ‖δ l‖)) := by
        rw [hvi]
      linarith [hstep', i1, i2, i3, i4, i5, i6]

end IsStepChart

end LatticeGauge
