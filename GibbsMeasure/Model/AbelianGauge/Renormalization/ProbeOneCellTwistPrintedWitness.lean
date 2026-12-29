/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistPrinted

/-!
# A witness of the coarse logarithm at a complex twist at the print's formulas

The statement `exists_norm_tsum_trace_log_twistCoarseOperatorC_le_pauli` (the logarithmic series
of the insertion at a complex twist at the print's formulas at existential `C^F`, `γ^F`, with its
convergent branch; QED3.tex 31a47c5 l.18220–18231, l.18353–18368) at a fully displayed datum.
THE KERNEL QUESTION, first: the matrix `X = D(c_θ)⁻¹ (D(curve) - D(c_θ))` is NOT shown non-zero at
the datum (an entry of the coarse operator needs an entry of the inverse of the fine blocked
operator), so the clauses on the series (its summability, the bound on its sum, its exponential)
are not shown non-trivial there. Shown: the twist has non-zero imaginary part inside the strip,
the insertion is non-zero and seen by the charge of one bond, both right sides are positive.

* `AffineSignedPerm.exists_norm_tsum_trace_log_twistCoarseOperatorC_le_pauli_witness`.

## References

* QED3.tex 31a47c5: l.732–734, l.949–951, l.17440, l.17677–17678, l.17784, l.18180–18193,
  l.18220–18231, l.18353–18368.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

open scoped Matrix.Norms.L2Operator in
/-- THE KERNEL QUESTION, first: `X = D(c_θ)⁻¹ (D(c_θ e^{c}, ψ_θ e^{d}) - D(c_θ)) ≠ 0` is NOT shown
at this datum (no carrier statement gives an entry of the coarse operator, which needs the
inverse of the fine blocked operator); at `X = 0` the summability, the bound on the sum and the
exponential identity are trivial, so this statement does not show them non-trivial. What it does
not show further: the left sides non-zero; the bound is paid on all `J³` blocks (`P` is every
block, `p₀ = J³`); one twist. The constants `C^F ≥ 1`, `0 < γ^F ≤ 1` are bound by this statement
itself (the second form of a witness of a theorem with existential constants); they enter the
hypotheses only through `c + ε ≤ c_τ` and `2 g_1 C_K' x ≤ 1/2`, which the displayed datum meets
for every `𝒮 ≥ 1` by its choice `c = (584 𝒮)⁻¹`, `ε = x = (29216 𝒮²)⁻¹`.
**A witness of `exists_norm_tsum_trace_log_twistCoarseOperatorC_le_pauli`** (QED3.tex 31a47c5
l.18220–18231, l.18353–18368 at the print's formulas l.17440, l.17677–17678, l.17784, at
existential `C^F`, `γ^F`, on the closed strip). For every odd `L > 1`, every `k ≥ 1`, every
`J ≠ 0` and every `p` sending unit vectors to unit vectors, at the datum `μ = μ₋ = 1`,
`c = (584 𝒮)⁻¹`, `ε = (29216 𝒮²)⁻¹`, the twist `θ = (i c J/2, 0, 0)` (imaginary part
`c J/2 ≠ 0`, inside the strip `|Im θ_μ| ≤ c J`), the insertion `(L^k)⁻¹ ε` on the link from the
origin in direction `0` and `0` on every other link, the phase direction `d = ε` at the origin and
`0` elsewhere, `U_r = e^{r d}`, `P` every block, `T = 1`, `p₀ = J³` and `x = ε`: every
hypothesis of the theorem holds (a conjunct each), its conclusion holds, the insertion is seen by
the charge of the bond of the last type at `(0, 1)`, and the right sides `2 g_1 C_K' x` and
`16 g_1 C_K' p₀ x` are positive (`g_1 = (1 - L⁻¹)⁻¹ + 4`, `C_K' = 1328 𝒮²`). -/
theorem exists_norm_tsum_trace_log_twistCoarseOperatorC_le_pauli_witness :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      1 < L → Odd L → 1 ≤ k → (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (cs ε : ℝ) (θ : Fin 3 → ℂ) (c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ)
        (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ) (U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ),
      cs = 1 / (584 * responseScaleConst CF γF) →
      ε = 1 / (29216 * responseScaleConst CF γF ^ 2) →
      θ = Pi.single 0 (⟨0, cs * J / 2⟩ : ℂ) →
      c = (fun l ↦ if linkEquiv.symm l = (0, 0) then ((((L ^ k : ℕ) : ℝ)⁻¹ * ε : ℝ) : ℂ)
        else 0) →
      d = (fun y ↦ if y = 0 then (ε : ℂ) else 0) →
      U = (fun r y ↦ Units.mk0 (Complex.exp (r * d y)) (Complex.exp_ne_zero _)) →
      ((0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ 0 < cs ∧ 0 ≤ ε ∧
        cs + ε ≤ enlargedRadiusConst 1 (responseScaleConst CF γF) ∧
        (∀ ν, |(θ ν).im| ≤ cs * J) ∧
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
        2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * responseScaleConst CF γF ^ 2) * ε ≤ 1 / 2) ∧
      (‖(twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
            ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1 θ)⁻¹ *
          (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
              ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1
              (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (((1 : ℝ) : ℂ) * c l)) (twistBlockPhase L k J θ * U ((1 : ℝ) : ℂ)) -
            twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1 θ)‖ ≤
          2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * responseScaleConst CF γF ^ 2) * ε ∧
        Summable (fun i : ℕ ↦ (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1 θ)⁻¹ *
            (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
                ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (((1 : ℝ) : ℂ) * c l)) (twistBlockPhase L k J θ * U ((1 : ℝ) : ℂ)) -
              twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
                ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1 θ)) ^ i).trace / i) ∧
        ‖∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1 θ)⁻¹ *
            (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
                ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (((1 : ℝ) : ℂ) * c l)) (twistBlockPhase L k J θ * U ((1 : ℝ) : ℂ)) -
              twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
                ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1 θ)) ^ i).trace / i‖ ≤
          16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * responseScaleConst CF γF ^ 2) *
            (J : ℝ) ^ 3 * ε ∧
        Complex.exp (∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1 θ)⁻¹ *
            (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
                ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (((1 : ℝ) : ℂ) * c l)) (twistBlockPhase L k J θ * U ((1 : ℝ) : ℂ)) -
              twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
                ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1 θ)) ^ i).trace / i) =
          (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
              ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1
              (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (((1 : ℝ) : ℂ) * c l))
                  (twistBlockPhase L k J θ * U ((1 : ℝ) : ℂ))).det /
            (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) 1 θ).det) ∧
      (θ 0).im ≠ 0 ∧ c (linkEquiv (0, 0)) ≠ 0 ∧ d 0 ≠ 0 ∧
      bondChargeC p c ((0 : Fin 3 → ZMod (L ^ k * J)), (1 : SignedPerm (Fin 3))) (Fin.last 3) ≠ 0 ∧
      0 < 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * responseScaleConst CF γF ^ 2) * ε ∧
      0 < 16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * responseScaleConst CF γF ^ 2) *
        (J : ℝ) ^ 3 * ε := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_norm_tsum_trace_log_twistCoarseOperatorC_le_pauli
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L k J _ _ p hL1 hL hk hp cs ε θ c d U hcs hε hθ hc hd hU
  have hS0 : 0 < responseScaleConst CF γF := by linarith
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hL3 : (3 : ℝ) ≤ L := by
    have h3 : 3 ≤ L := by
      rcases hL with ⟨m, hm⟩
      omega
    exact_mod_cast h3
  have hinv3 : (L : ℝ)⁻¹ ≤ 1 / 3 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL3
  have hg32 : (1 - (L : ℝ)⁻¹)⁻¹ ≤ 3 / 2 :=
    calc (1 - (L : ℝ)⁻¹)⁻¹ ≤ (2 / 3)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 3 / 2 := by norm_num
  have hg0 : 0 < (1 - (L : ℝ)⁻¹)⁻¹ := inv_pos.2 (by linarith)
  have hg : 0 < (1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1 := add_pos hg0 (by norm_num)
  have hcsS : cs * responseScaleConst CF γF = 1 / 584 := by
    rw [hcs, div_mul_eq_mul_div, one_mul,
      div_eq_div_iff (mul_pos (by norm_num) hS0).ne' (by norm_num)]
    ring
  have hεS : ε * responseScaleConst CF γF ^ 2 = 1 / 29216 := by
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
  have hε1 : ε ≤ 1 / 29216 := by
    rw [hε]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hεcs : ε ≤ cs := by
    rw [hε, hcs]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) hS0)
      (by nlinarith [mul_le_mul_of_nonneg_left h𝒮 hS0.le])
  have hτ : cs + ε ≤ enlargedRadiusConst 1 (responseScaleConst CF γF) := by
    unfold enlargedRadiusConst
    refine le_min (by linarith) (le_min (by linarith) ?_)
    rw [← one_div, le_div_iff₀ (mul_pos (by norm_num) hS0)]
    nlinarith [mul_le_mul_of_nonneg_right hεcs hS0.le]
  have hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * responseScaleConst CF γF ^ 2) * ε ≤
      1 / 2 := by
    have e : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * responseScaleConst CF γF ^ 2) * ε =
        ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (2656 * (ε * responseScaleConst CF γF ^ 2)) := by ring
    rw [e, hεS]
    linarith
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
  have hT1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key := hT p hL1 hL hk hp one_pos le_rfl le_rfl hcs0 hε0.le hτ θ hθ' hcP hcε d hU' hd' hT1 hP
    le_rfl hcond
  have hc00 : c (linkEquiv (0, 0)) ≠ 0 := by
    rw [hcx, Equiv.symm_apply_apply, ite_eq_left rfl]
    exact Complex.ofReal_ne_zero.2 (mul_pos (inv_pos.2 hLk) hε0).ne'
  have hq : bondChargeC p c ((0 : Fin 3 → ZMod (L ^ k * J)), (1 : SignedPerm (Fin 3)))
      (Fin.last 3) = c (linkEquiv (0, 0)) := by
    simp [bondChargeC]
  refine ⟨⟨one_pos, le_rfl, le_rfl, hcs0, hε0.le, hτ, hθ', hcP, hcε, hU', hd', hT1, hP, le_rfl,
    hcond⟩, key, ?_, hc00, ?_, ?_, ?_, ?_⟩
  · rw [him]
    exact (half_pos (mul_pos hcs0 hJ)).ne'
  · rw [hdx, ite_eq_left rfl]
    exact Complex.ofReal_ne_zero.2 hε0.ne'
  · rw [hq]
    exact hc00
  · exact mul_pos (mul_pos (mul_pos two_pos hg) (mul_pos (by norm_num) (pow_pos hS0 2))) hε0
  · exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hg) (mul_pos (by norm_num)
      (pow_pos hS0 2))) (pow_pos hJ 3)) hε0

end AffineSignedPerm
