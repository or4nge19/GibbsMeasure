/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.MultiplicationOperator

/-!
# The norm of a multiplication operator

For a measure positive on open sets and locally finite, the multiplication operator of a bounded
continuous field of operators `T : α →ᵇ (F →L[𝕜] F)` on `Lp F p μ` has the sup norm of its field:
`‖M_T‖ = ‖T‖ = sup_x ‖T x‖`. In the language of direct integrals: a decomposable operator with
norm-continuous fibres has the supremum of the fibre norms as its norm. This is the last step of
the proof of [LP1, prop:diag-local-norm] (the fibres `(α_{-p} X)_Ξ` of the Fourier-transformed
tensor product).

## Main results

* `MeasureTheory.Lp.norm_apply_le_norm_mulL`: `‖T x₀‖ ≤ ‖M_T‖` at every point.
* `MeasureTheory.Lp.norm_mulL_eq`: `‖M_T‖ = ‖T‖`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §7.1, proof of prop:diag-local-norm.
-/

@[expose] public section

open MeasureTheory BoundedContinuousFunction Filter
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α} [TopologicalSpace α]
  [BorelSpace α] [SecondCountableTopology α]

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fact (1 ≤ p)]

/-- **A multiplication operator is at least as large as its field at every point** of a measure
charging every open set and finite on small neighbourhoods: `‖T x₀‖ ≤ ‖M_T‖`. -/
theorem norm_apply_le_norm_mulL [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]
    (T : α →ᵇ (F →L[𝕜] F)) (x₀ : α) : ‖T x₀‖ ≤ ‖mulL p μ T‖ := by
  refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
  set ε := ε' / 2
  have hε : 0 < ε := half_pos hε'
  obtain ⟨v, hv1, hv⟩ := (T x₀).exists_lt_apply_of_lt_opNorm
    (show ‖T x₀‖ - ε < ‖T x₀‖ by linarith)
  -- an open neighbourhood of `x₀` of finite positive measure where `T` is `ε`-close to `T x₀`
  obtain ⟨s₀, hs₀, hμs₀⟩ := (μ.finiteAt_nhds x₀).exists_mem_basis (nhds_basis_opens x₀)
  set s := interior s₀ ∩ {x | ‖T x - T x₀‖ < ε}
  have hso : IsOpen s := isOpen_interior.inter
    (isOpen_lt (continuous_norm.comp (T.continuous.sub continuous_const)) continuous_const)
  have hx₀ : x₀ ∈ s := ⟨hs₀.2.interior_eq.symm ▸ hs₀.1, by simpa using hε⟩
  have hμs : μ s ≠ ∞ := (measure_mono (Set.inter_subset_left.trans interior_subset)).trans_lt
    hμs₀ |>.ne
  have hμs0 : 0 < μ.real s := ENNReal.toReal_pos (hso.measure_ne_zero μ ⟨x₀, hx₀⟩) hμs
  set c := max (‖T x₀‖ - 2 * ε) 0
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcl : ‖T x₀‖ - 2 * ε ≤ c := le_max_left _ _
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  set f := indicatorConstLp p hso.measurableSet hμs v
  set g := indicatorConstLp p hso.measurableSet hμs (c : ℝ)
  have hpt : ∀ x ∈ s, c ≤ ‖T x v‖ := fun x hx ↦ by
    refine max_le ?_ (norm_nonneg _)
    have h1 : ‖(T x - T x₀) v‖ ≤ ε := by
      have h3 : ‖T x - T x₀‖ < ε := hx.2
      refine ((T x - T x₀).le_opNorm v).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hv1.le (norm_nonneg (T x - T x₀))]
    have h2 : ‖T x₀ v‖ ≤ ‖T x v‖ + ‖(T x - T x₀) v‖ := by
      calc ‖T x₀ v‖ = ‖T x v - (T x - T x₀) v‖ := by
            rw [show (T x - T x₀) v = T x v - T x₀ v from rfl, sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith [show ε' = 2 * ε by ring]
  have hgf : ‖g‖ ≤ ‖mulL p μ T f‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hso.measurableSet) (hμs := hμs)
      (c := (c : ℝ)), indicatorConstLp_coeFn (p := p) (hs := hso.measurableSet) (hμs := hμs)
      (c := v), coeFn_mulL (p := p) (μ := μ) T f] with x hg hf hTf
    rw [hg, hTf, hf]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg hc0]
      exact hpt x hx
    · simp [Set.indicator_of_notMem hx]
  have hf : ‖f‖ ≤ μ.real s ^ (1 / p.toReal) := by
    rw [norm_indicatorConstLp' hp0 (hso.measure_ne_zero μ ⟨x₀, hx₀⟩)]
    exact mul_le_of_le_one_left (by positivity) hv1.le
  rw [norm_indicatorConstLp' hp0 (hso.measure_ne_zero μ ⟨x₀, hx₀⟩), Real.norm_eq_abs,
    abs_of_nonneg hc0] at hgf
  have hm : 0 < μ.real s ^ (1 / p.toReal) := Real.rpow_pos_of_pos hμs0 _
  have key : c * μ.real s ^ (1 / p.toReal) ≤ ‖mulL p μ T‖ * μ.real s ^ (1 / p.toReal) :=
    hgf.trans (((mulL p μ T).le_opNorm f).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _)))
  have hc := le_of_mul_le_mul_right key hm
  linarith [show ε' = 2 * ε by ring]

/-- **The norm of a multiplication operator is the sup norm of its field**, for a measure
charging every open set and finite on small neighbourhoods. -/
theorem norm_mulL_eq [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] (T : α →ᵇ (F →L[𝕜] F)) :
    ‖mulL p μ T‖ = ‖T‖ :=
  le_antisymm (norm_mulL_le T)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ norm_apply_le_norm_mulL T x)

end MeasureTheory.Lp
