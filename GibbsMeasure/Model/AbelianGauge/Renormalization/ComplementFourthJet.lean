/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorJet
public import GibbsMeasure.Mathlib.Analysis.Complex.TwoConstants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ComplementJetRatio

/-!
# The fourth jet of the normalized complement

QED3.tex 31a47c5, prop:interacting-complement (l.19085–19088, proof l.19209–19259): the jet of
the normalized complement `L`, obtained by retaining Taylor exponents at most four in every mark,
has coefficient norm at radius `r` at most `λ_L^{N_*}`. The two-constants estimate at `R = t_2`,
`n = N_*` bounds `|L|` by `ϖ_L^{1/3} M_L^{2/3}` on the polydisc of radius `t_2/(2N_*)`; Cauchy's
estimate there bounds the truncated jet by `ϖ_L^{1/3} M_L^{2/3} (1 + y + ⋯ + y⁴)^{N_*}`,
`y = 2N_* r / t_2`; and `y ≥ 1` gives `≤ λ_L^{N_*}`.

* `weightedCoeffNorm_complementJet_le_pow`.

## References

* QED3.tex 31a47c5 prop:interacting-complement l.19067–19088, l.19204–19259.
-/

@[expose] public section

open Finset MvPolynomial

namespace AbelianGauge

/-- REDUCTION, premises first: `hLa`, `L` holomorphic on the polydisc `|t_c| < t_2`; `hM`,
`|L| ≤ M_L` there (l.19204–19207); `hδ`, `|L| ≤ ϖ_L` at its real points
(eq:interacting-real-complement, l.19172–19176); `ϖ_L ≤ M_L`. Weaker than the print, said next:
"`L` is entire" (l.19085) is not stated, and only its holomorphy on the `t_2`-polydisc is used;
`ϖ_L` and `M_L` are any reals with `ϖ_L ≤ M_L`, `t_2 > 0`, `r = t_x/4` (l.17924) and
`8 N_* t_2 ≤ t_x` (eq:interacting-jet-conditions, l.19076).
**The fourth jet of the normalized complement** (QED3.tex 31a47c5 prop:interacting-complement
l.19085–19088, proof l.19209–19259): the truncation of the Taylor polynomial of `L` of order
`4 N_*` to the exponents at most four in every mark has coefficient norm at radius `r` at most
`λ_L^{N_*}`, `λ_L` by its equation (l.19059–19060). This is the jet premise `hL4` of
`rpow_abs_centeredMixedDeriv_le_of_smallFieldMeasure_of_stop` at `ν = λ_L`. -/
theorem weightedCoeffNorm_complementJet_le_pow {σ' : Type*} [Fintype σ'] [DecidableEq σ']
    {Lc : (σ' → ℂ) → ℂ} {r tx t₂ ϖL ML lamL : ℝ}
    (hLa : DifferentiableOn ℂ Lc (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) t₂))
    (hM : ∀ z : σ' → ℂ, (∀ i, ‖z i‖ < t₂) → ‖Lc z‖ ≤ ML)
    (hδ : ∀ x : σ' → ℝ, (∀ i, |x i| < t₂) → ‖Lc (fun i ↦ (x i : ℂ))‖ ≤ ϖL) (hϖM : ϖL ≤ ML)
    (hN : 1 ≤ Fintype.card σ') (hr : r = tx / 4) (ht₂ : 0 < t₂)
    (h8 : 8 * (Fintype.card σ' : ℝ) * t₂ ≤ tx)
    (hlamL : lamL = (ϖL ^ (1 / 3 : ℝ) * ML ^ (2 / 3 : ℝ)) ^ (1 / Fintype.card σ' : ℝ) * 5 *
      (2 * Fintype.card σ' * r / t₂) ^ 4) :
    weightedCoeffNorm r (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ' ↦ 4),
      monomial β ((∑ n ∈ range (4 * Fintype.card σ' + 1), ∑ v : Fin n → σ',
        C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n Lc 0 (fun l ↦ Pi.single (v l) 1)) *
          ∏ l, X (v l)).coeff β)) ≤ lamL ^ Fintype.card σ' := by
  have hn0 : (0 : ℝ) < Fintype.card σ' := Nat.cast_pos.2 (by omega)
  have hn1 : (1 : ℝ) ≤ Fintype.card σ' := by exact_mod_cast hN
  have hρ0 : 0 < t₂ / (2 * Fintype.card σ') := div_pos ht₂ (by linarith)
  have hρlt : t₂ / (2 * Fintype.card σ') < t₂ := div_lt_self ht₂ (by linarith)
  have htx : 0 < tx := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hn0) ht₂) h8
  have hr0 : 0 ≤ r := by
    rw [hr]
    linarith
  have hset : (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) t₂) = {z | ∀ i, ‖z i‖ < t₂} := by
    ext z
    simp
  have hLa' : DifferentiableOn ℂ Lc {z : σ' → ℂ | ∀ i, ‖z i‖ < t₂} := by
    rw [← hset]
    exact hLa
  have hδ0 : 0 ≤ ϖL := (norm_nonneg _).trans (hδ 0 fun i ↦ by simpa using ht₂)
  have hK : ∀ z : σ' → ℂ, (∀ i, ‖z i‖ = t₂ / (2 * Fintype.card σ')) →
      ‖Lc z‖ ≤ ϖL ^ (1 / 3 : ℝ) * ML ^ (2 / 3 : ℝ) := fun z hz ↦
    Complex.norm_le_pow_mul_pow_of_norm_le_on_real ht₂ hLa' hM hδ hϖM fun i ↦ (hz i).le
  have hsub : (Set.univ.pi fun _ : σ' ↦ Metric.closedBall (0 : ℂ) (t₂ / (2 * Fintype.card σ'))) ⊆
      Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) t₂ :=
    Set.pi_mono fun _ _ ↦ Metric.closedBall_subset_ball hρlt
  have hy : r / (t₂ / (2 * (Fintype.card σ' : ℝ))) = 2 * (Fintype.card σ' : ℝ) * r / t₂ := by
    rw [div_div_eq_mul_div]
    ring
  refine (weightedCoeffNorm_sum_Icc_monomial_coeff_taylor_le
    (r := fun _ ↦ t₂ / (2 * Fintype.card σ')) (fun _ ↦ hρ0)
    (hLa.mono (Set.pi_mono fun _ _ ↦ Metric.ball_subset_ball hρlt.le))
    (hLa.continuousOn.mono hsub) hK (4 * Fintype.card σ') 4 hr0).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, hy]
  exact (one_le_jetRatio_and_mul_sum_range_pow_le_pow hN hr ht₂ h8 hδ0 (hδ0.trans hϖM)
    hlamL).2.2

end AbelianGauge
