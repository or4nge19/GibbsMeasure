/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistSupply

/-!
# A witness of the coarse logarithm bound at a complex twist on the carrier strip

The bound `exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip` (the logarithmic series of
the insertion at a complex twist, QED3.tex 31a47c5 l.18353–18368, with the terminal input at the
real twists supplied) at a fully displayed datum: the doubled Pauli spins, the standard weights,
`ρ = 1/2`, a twist with non-zero imaginary part inside the strip, a non-zero insertion on one link
and a non-zero phase direction at one site. Every hypothesis of the theorem is a conjunct of the
statement; the right side of the bound is shown positive; the left side is not shown non-zero.

* `AffineSignedPerm.exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip_witness`.

## References

* QED3.tex 31a47c5: l.732–733, l.949–951, l.17440, l.17676–17678, l.18169–18193,
  l.18353–18368.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

open scoped Matrix.Norms.L2Operator in
/-- WHAT IT DOES NOT SHOW, first: the left side (the trace of the logarithmic series) is not shown
non-zero; the bound is paid on all `J³` blocks (`P` is every block, `p₀ = J³`), not on one cell;
one twist; the constants `C^F ≥ 1`, `0 < γ^F ≤ 1` are bound by this statement itself (the second
form of a witness of a theorem with existential constants): they are those of the block torus
operator by the proof only. The theorem's constants enter its hypotheses only through the bounds
`146 (c + ε) 𝒮 ≤ 1/2` and `2 g_1 C_K' x ≤ 1/2`, which the displayed datum meets for every `𝒮 ≥ 1`
by its choice `c = (584 𝒮)⁻¹`, `ε = x = (26560 𝒮²)⁻¹`.

**A witness of `exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip`** (QED3.tex 31a47c5
l.18353–18368 on the carrier strip). At the doubled Pauli spins `diag(σ_μ, -σ_μ)`, the standard
weights `(6, 6√2, 6√2, 6)`, `ρ = 1/2` and `b₋ = 1/2` (l.732–733, l.949–951) the hypotheses of
that statement on these data hold (the first conjuncts). For every odd `L`, every `k`, every
`J ≠ 0` and
every `p` sending unit vectors to unit vectors, at the datum `b = μ = 1`, hop rows `h = h' = 9/2`,
`g_1 = 5`, `c = (584 𝒮)⁻¹`, `ε = (26560 𝒮²)⁻¹`, the twist `θ = (i c J/2, 0, 0)` (imaginary part
`c J/2 ≠ 0`, inside the strip `|Im θ_μ| ≤ c J`), the insertion `(L^k)⁻¹ ε` on the link from the
origin in direction `0` and `0` on every other link, the phase direction `d = ε` at the origin and
`0` elsewhere, `U_r = e^{r d}`, `P` every block, `T = 1`, `p₀ = J³` and `x = ε`: every remaining
hypothesis of the theorem holds (a conjunct each), its conclusion holds, the insertion is seen by
the charge of the bond of the last type at `(0, 1)`, and the right side
`16 g_1 (1328 𝒮²) p₀ x` is positive. -/
theorem exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip_witness :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      (∀ ν, (fromBlocks (pauli ν) 0 0 (-pauli ν)).IsHermitian) ∧
      (∀ ν ξ, fromBlocks (pauli ν) 0 0 (-pauli ν) * fromBlocks (pauli ξ) 0 0 (-pauli ξ) +
          fromBlocks (pauli ξ) 0 0 (-pauli ξ) * fromBlocks (pauli ν) 0 0 (-pauli ν) =
        if ν = ξ then 2 else 0) ∧
      (∀ r, ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i • bondDirection r i = 0) ∧
      (0 : ℝ) < 1 / 2 ∧ (∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) ∧
      Fintype.card (Fin 2 ⊕ Fin 2) ≤ 4 ∧ (0 : ℝ) < 1 / 2 ∧
      ∀ {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) → Odd L →
      ∀ (cs ε : ℝ) (θ : Fin 3 → ℂ) (c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ)
        (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ) (U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ),
      cs = 1 / (584 * responseScaleConst CF γF) →
      ε = 1 / (26560 * responseScaleConst CF γF ^ 2) →
      θ = Pi.single 0 (⟨0, cs * J / 2⟩ : ℂ) →
      c = (fun l ↦ if linkEquiv.symm l = (0, 0) then ((((L ^ k : ℕ) : ℝ)⁻¹ * ε : ℝ) : ℂ)
        else 0) →
      d = (fun y ↦ if y = 0 then (ε : ℂ) else 0) →
      U = (fun r y ↦ Units.mk0 (Complex.exp (r * d y)) (Complex.exp_ne_zero _)) →
      ((1 / 2 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 9 / 2 ∧
        (0 : ℝ) ≤ 9 / 2 ∧
        (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
          ‖bondHopping (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) r (Fin.last 3) α α'‖ ≤ 9 / 2) ∧
        (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
          ‖bondHopping (fun ν ↦ -(fromBlocks (pauli ν) 0 0 (-pauli ν))ᵀ)
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) r (Fin.last 3) α α'‖ ≤ 9 / 2) ∧
        0 < cs ∧ cs ≤ 1 / 8 ∧ cs * (2 * √(9 / 2 * (9 / 2)) + 6) ≤ 1 / 2 ∧ 0 ≤ ε ∧
        cs + ε ≤ 1 / 4 ∧ Real.exp (cs + ε) * (9 / 2) ≤ 8 ∧
        146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2 ∧
        (∀ ν, |(θ ν).im| ≤ cs * J) ∧ (1 : ℝ)⁻¹ + 4 / 1 ≤ 5 ∧
        (∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
          torusBlockIndex (L ^ k) J x.1 ∈ (univ : Finset (Fin 3 → ZMod J)) ∧
            torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈
              (univ : Finset (Fin 3 → ZMod J))) ∧
        (∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε) ∧
        (∀ r x, (U r x : ℂ) = Complex.exp (r * d x)) ∧
        (∀ x, ‖d x‖ ≤ 3 / 2 * ε *
          (if torusBlockIndex (L ^ k) J x ∈ (univ : Finset (Fin 3 → ZMod J)) then 1 else 0)) ∧
        (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        ((univ : Finset (Fin 3 → ZMod J)).card : ℝ) ≤ (J : ℝ) ^ 3 ∧ ε ≤ ε ∧
        2 * 5 * (1328 * responseScaleConst CF γF ^ 2) * ε ≤ 1 / 2) ∧
      (‖∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ 1 1 θ)⁻¹ *
            (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
                ((L ^ k : ℕ) : ℝ)⁻¹ 1 1
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (((1 : ℝ) : ℂ) * c l))
                (twistBlockPhase L k J θ * U ((1 : ℝ) : ℂ)) -
              twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ 1 1 θ)) ^
                  i).trace / i‖ ≤
          16 * 5 * (1328 * responseScaleConst CF γF ^ 2) * (J : ℝ) ^ 3 * ε ∧
        Complex.exp
            (∑' i : ℕ, (-1) ^ (i + 1) *
              (((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                  (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ 1 1 θ)⁻¹ *
                (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                    (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
                    ((L ^ k : ℕ) : ℝ)⁻¹ 1 1
                    (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                      Complex.exp (((1 : ℝ) : ℂ) * c l))
                    (twistBlockPhase L k J θ * U ((1 : ℝ) : ℂ)) -
                  twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                    (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ 1 1
                    θ)) ^ i).trace / i) =
          (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
              ((L ^ k : ℕ) : ℝ)⁻¹ 1 1
              (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (((1 : ℝ) : ℂ) * c l))
              (twistBlockPhase L k J θ * U ((1 : ℝ) : ℂ))).det /
            (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ 1 1 θ).det) ∧
      (θ 0).im ≠ 0 ∧ c (linkEquiv (0, 0)) ≠ 0 ∧ d 0 ≠ 0 ∧
      bondChargeC p c ((0 : Fin 3 → ZMod (L ^ k * J)), (1 : SignedPerm (Fin 3))) (Fin.last 3) ≠ 0 ∧
      0 < 16 * 5 * (1328 * responseScaleConst CF γF ^ 2) * (J : ℝ) ^ 3 * ε := by
  have hΓh : ∀ ν, (fromBlocks (pauli ν) 0 0 (-pauli ν)).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hΓγ : ∀ ν ξ, fromBlocks (pauli ν) 0 0 (-pauli ν) * fromBlocks (pauli ξ) 0 0 (-pauli ξ) +
      fromBlocks (pauli ξ) 0 0 (-pauli ξ) * fromBlocks (pauli ν) 0 0 (-pauli ν) =
        if ν = ξ then 2 else 0 :=
    Matrix.fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  have hs : Fintype.card (Fin 2 ⊕ Fin 2) ≤ 4 := by simp
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip hΓh hΓγ
      sum_smul_bondDirection_standard (by norm_num : (0 : ℝ) < 1 / 2) standardWeights_pos hs
      (bl := 1 / 2) (by norm_num)
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hΓh, hΓγ, sum_smul_bondDirection_standard, by norm_num,
    standardWeights_pos, hs, by norm_num, ?_⟩
  intro L k J _ _ p hp hL cs ε θ c d U hcs hε hθ hc hd hU
  have hS0 : 0 < responseScaleConst CF γF := by linarith
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hcsS : cs * responseScaleConst CF γF = 1 / 584 := by
    rw [hcs, div_mul_eq_mul_div, one_mul,
      div_eq_div_iff (mul_pos (by norm_num) hS0).ne' (by norm_num)]
    ring
  have hεS : ε * responseScaleConst CF γF ^ 2 = 1 / 26560 := by
    rw [hε, div_mul_eq_mul_div, one_mul,
      div_eq_div_iff (mul_pos (by norm_num) (pow_pos hS0 2)).ne' (by norm_num)]
    ring
  have hcs0 : 0 < cs := by
    rw [hcs]
    exact one_div_pos.2 (by linarith)
  have hε0 : 0 < ε := by
    rw [hε]
    exact one_div_pos.2 (mul_pos (by norm_num) (pow_pos hS0 2))
  have hcs1 : cs ≤ 1 / 584 := by
    rw [hcs]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 26560 := by
    rw [hε]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hcs8 : cs ≤ 1 / 8 := by linarith
  have hH : √((9 / 2 : ℝ) * (9 / 2)) = 9 / 2 := Real.sqrt_mul_self (by norm_num)
  have hcsμ : cs * (2 * √(9 / 2 * (9 / 2)) + 6) ≤ 1 / 2 := by
    rw [hH]
    linarith
  have hsum : cs + ε ≤ 1 / 4 := by linarith
  have hexp : Real.exp (cs + ε) * (9 / 2) ≤ 8 := by
    have hpos : (0 : ℝ) < cs + ε := by linarith
    have h := Real.abs_exp_sub_one_le (x := cs + ε) (by rw [abs_of_pos hpos]; linarith)
    rw [abs_of_pos hpos] at h
    have h' := le_abs_self (Real.exp (cs + ε) - 1)
    linarith
  have hεS1 : ε * responseScaleConst CF γF ≤ 1 / 26560 := by
    nlinarith [mul_nonneg (mul_nonneg hε0.le hS0.le) (sub_nonneg.2 h𝒮)]
  have hsmall : 146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2 := by
    nlinarith
  have hcond : 2 * 5 * (1328 * responseScaleConst CF γF ^ 2) * ε ≤ 1 / 2 := by
    nlinarith
  have him : (θ 0).im = cs * J / 2 := by
    simp [hθ]
  have hθ' : ∀ ν, |(θ ν).im| ≤ cs * J := by
    intro ν
    rcases eq_or_ne ν 0 with rfl | hν
    · rw [him, abs_of_nonneg (by have := mul_pos hcs0 hJ; linarith)]
      linarith [mul_pos hcs0 hJ]
    · rw [hθ, Pi.single_eq_of_ne hν, Complex.zero_im, abs_zero]
      exact (mul_pos hcs0 hJ).le
  have hκ0 : 0 ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε := mul_nonneg (inv_nonneg.2 hLk.le) hε0.le
  have hcx : ∀ l, c l = if linkEquiv.symm l = (0, 0) then ((((L ^ k : ℕ) : ℝ)⁻¹ * ε : ℝ) : ℂ)
      else 0 := fun l ↦ by
    rw [hc]
  have hdx : ∀ y, d y = if y = 0 then (ε : ℂ) else 0 := fun y ↦ by
    rw [hd]
  have hcn : ∀ l, ‖c l‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε := fun l ↦ by
    rw [hcx l]
    split_ifs
    · exact le_of_eq (by rw [Complex.norm_real, Real.norm_of_nonneg hκ0])
    · rw [norm_zero]
      exact hκ0
  have hcε : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε := fun x ↦ by
    rw [bondChargeC, ite_eq_left rfl]
    split_ifs
    · exact hcn _
    · rw [norm_neg]
      exact hcn _
  have hcP : ∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ (univ : Finset (Fin 3 → ZMod J)) ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈
          (univ : Finset (Fin 3 → ZMod J)) := fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩
  have hU' : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x) := fun r x ↦ by
    simp [hU]
  have hd' : ∀ x, ‖d x‖ ≤ 3 / 2 * ε *
      (if torusBlockIndex (L ^ k) J x ∈ (univ : Finset (Fin 3 → ZMod J)) then 1 else 0) :=
    fun x ↦ by
    rw [ite_eq_left (mem_univ _), mul_one, hdx x]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hε0.le]
      linarith
    · rw [norm_zero]
      linarith
  have hP : ((univ : Finset (Fin 3 → ZMod J)).card : ℝ) ≤ (J : ℝ) ^ 3 := by simp
  have hw3 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3)| / 2 *
      (|(1 / 2 : ℝ)| + 1) = 9 / 2 := by
    norm_num [Fin.last]
  have hhop : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) r (Fin.last 3) α α'‖ ≤ 9 / 2 :=
    fun r α ↦ (sum_norm_bondHopping_last_le_of_rows
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ _ r α).trans hw3.le
  have hhop' : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping (fun ν ↦ -(fromBlocks (pauli ν) 0 0 (-pauli ν))ᵀ)
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) r (Fin.last 3) α α'‖ ≤ 9 / 2 :=
    fun r α ↦ (sum_norm_bondHopping_last_le_of_rows
      (fun μ a ↦ (sum_norm_neg_transpose_fromBlocks_pauli_apply μ a).le) _ _ r α).trans hw3.le
  have hT1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key := hT p hp hL (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl one_pos le_rfl
    (by norm_num : (0 : ℝ) ≤ 9 / 2) (by norm_num : (0 : ℝ) ≤ 9 / 2) hhop hhop' hcs0 hcs8 hcsμ
    hε0.le hsum hexp hsmall θ hθ' (by norm_num : (1 : ℝ)⁻¹ + 4 / 1 ≤ 5) hcP hcε d hU' hd' hT1
    hP le_rfl hcond
  have hc00 : c (linkEquiv (0, 0)) ≠ 0 := by
    rw [hcx, Equiv.symm_apply_apply, ite_eq_left rfl]
    exact Complex.ofReal_ne_zero.2 (mul_pos (inv_pos.2 hLk) hε0).ne'
  have hq : bondChargeC p c ((0 : Fin 3 → ZMod (L ^ k * J)), (1 : SignedPerm (Fin 3)))
      (Fin.last 3) = c (linkEquiv (0, 0)) := by
    simp [bondChargeC]
  refine ⟨⟨by norm_num, le_rfl, one_pos, le_rfl, by norm_num, by norm_num, hhop, hhop', hcs0, hcs8,
    hcsμ, hε0.le, hsum, hexp, hsmall, hθ', by norm_num, hcP, hcε, hU', hd', hT1, hP, le_rfl,
    hcond⟩, key, ?_, hc00, ?_, ?_, ?_⟩
  · rw [him]
    exact (half_pos (mul_pos hcs0 hJ)).ne'
  · rw [hdx, ite_eq_left rfl]
    exact Complex.ofReal_ne_zero.2 hε0.ne'
  · rw [hq]
    exact hc00
  · exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos (by norm_num) (pow_pos hS0 2)))
      (pow_pos hJ 3)) hε0

end AffineSignedPerm
