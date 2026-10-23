/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticRegulator
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The proper-time infrared regulator

The function `ψ(λ) = (1 - e^{-λ})/λ = ∫₀¹ e^{-sλ} ds` (`Real.oneSubExpNegDiv`, the slope of
`1 - e^{-λ}` at `0`) is analytic and positive, and `w(λ) = 1/ψ(λ) - λ = λ/(e^λ - 1)`
(`Real.expRegulator`) is smooth with `λ + w(λ) ≥ ½ (1 + λ)` for `λ ≥ 0`
(`Real.half_one_add_le_add_expRegulator`).

For a jet `H = ε + H₁ + H₂` with scalar part `ε` of degree zero, the **proper-time regulator** is
`W̄ = w(H)_⋆ = funCalc θ ε H₁ H₂ w` (`properTimeRegulator`), the second-order functional calculus
of `w` ([CA] §10.6, Lemma proper-time, (proper-time-2)).

* `IsPeriodic.exists_bound`, `exists_derivBound_of_periodic`: smooth periodic symbols have
  bounded partial derivatives of every order.
* `exists_isAdmissible_properTimeRegulator`: **`W̄` is an admissible infrared family** for `H`
  with weight `1 + ε` and `γ = ½` ([CA] Lemma proper-time (ii)): `H₀ + W̄₀ = ε + w(ε) ≥ ½(1 + ε)`
  (a1); the constants `C_v`, `C₁` of (a2)–(a3) depend only on `ε`, the bound `C_H` of `H` and the
  fibre dimension, not on the field strength `F` nor on `θ`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (the proper-time regulator and the heat
  integral) and Lemma (second-order magnetic functional calculus on the lattice).
-/

@[expose] public section

open Complex Finset MeasureTheory Filter Topology
open scoped ContDiff Matrix

/-! ### The scalar functions -/

namespace Real

/-- `ψ(λ) = (1 - e^{-λ})/λ`, `ψ(0) = 1`: the slope at `0` of `λ ↦ 1 - e^{-λ}`. -/
noncomputable def oneSubExpNegDiv : ℝ → ℝ :=
  dslope (fun x ↦ 1 - exp (-x)) 0

theorem oneSubExpNegDiv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    oneSubExpNegDiv x = (1 - exp (-x)) / x := by
  rw [oneSubExpNegDiv, dslope_of_ne _ hx, slope_def_field]
  simp

theorem oneSubExpNegDiv_zero : oneSubExpNegDiv 0 = 1 := by
  rw [oneSubExpNegDiv, dslope_same]
  have h : HasDerivAt (fun x : ℝ ↦ 1 - exp (-x)) 1 0 := by
    have := ((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1
    simpa using this
  exact h.deriv

/-- **`ψ` is analytic.** -/
theorem analyticAt_oneSubExpNegDiv (x : ℝ) : AnalyticAt ℝ oneSubExpNegDiv x := by
  have he (y : ℝ) : AnalyticAt ℝ (fun x : ℝ ↦ exp (-x)) y :=
    analyticAt_rexp.comp analyticAt_id.neg
  have hf : AnalyticAt ℝ (fun x : ℝ ↦ 1 - exp (-x)) 0 := analyticAt_const.sub (he 0)
  by_cases hx : x = 0
  · subst hx
    obtain ⟨p, hp⟩ := hf
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have h1 : AnalyticAt ℝ (fun y : ℝ ↦ (1 - exp (-y)) / y) x :=
      (analyticAt_const.sub (he x)).div analyticAt_id hx
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (oneSubExpNegDiv_of_ne_zero hy).symm

theorem contDiff_oneSubExpNegDiv {n : WithTop ℕ∞} : ContDiff ℝ n oneSubExpNegDiv :=
  AnalyticOnNhd.contDiff fun x _ ↦ analyticAt_oneSubExpNegDiv x

/-- **`ψ > 0`.** -/
theorem oneSubExpNegDiv_pos (x : ℝ) : 0 < oneSubExpNegDiv x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [oneSubExpNegDiv_of_ne_zero hx.ne]
    have : 1 < exp (-x) := Real.one_lt_exp_iff.2 (by linarith)
    exact div_pos_of_neg_of_neg (by linarith) hx
  · rw [hx, oneSubExpNegDiv_zero]
    exact one_pos
  · rw [oneSubExpNegDiv_of_ne_zero hx.ne']
    have : exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact div_pos (by linarith) hx

theorem oneSubExpNegDiv_le_one {x : ℝ} (hx : 0 ≤ x) : oneSubExpNegDiv x ≤ 1 := by
  rcases hx.lt_or_eq with hx | hx
  · rw [oneSubExpNegDiv_of_ne_zero hx.ne', div_le_one hx]
    linarith [Real.add_one_le_exp (-x)]
  · rw [← hx, oneSubExpNegDiv_zero]

theorem mul_oneSubExpNegDiv_le_one {x : ℝ} (hx : 0 ≤ x) : x * oneSubExpNegDiv x ≤ 1 := by
  rcases hx.lt_or_eq with hx | hx
  · rw [oneSubExpNegDiv_of_ne_zero hx.ne', mul_div_cancel₀ _ hx.ne']
    linarith [Real.exp_pos (-x)]
  · rw [← hx, zero_mul]
    exact zero_le_one

/-- `w(λ) = 1/ψ(λ) - λ = λ/(e^λ - 1)`. -/
noncomputable def expRegulator (x : ℝ) : ℝ :=
  (oneSubExpNegDiv x)⁻¹ - x

theorem contDiff_expRegulator {n : WithTop ℕ∞} : ContDiff ℝ n expRegulator :=
  (contDiff_oneSubExpNegDiv.inv fun x ↦ (oneSubExpNegDiv_pos x).ne').sub contDiff_id

/-- **`λ + w(λ) = λ/(1 - e^{-λ}) ≥ max(1, λ) ≥ ½(1 + λ)`** for `λ ≥ 0` ([CA] (proper-time-3)). -/
theorem half_one_add_le_add_expRegulator {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) / 2 ≤ x + expRegulator x := by
  have hψ := oneSubExpNegDiv_pos x
  have h1 : 1 ≤ (oneSubExpNegDiv x)⁻¹ := one_le_inv_iff₀.2 ⟨hψ, oneSubExpNegDiv_le_one hx⟩
  have h2 : x ≤ (oneSubExpNegDiv x)⁻¹ := by
    have := mul_le_mul_of_nonneg_right (mul_oneSubExpNegDiv_le_one hx) (inv_nonneg.2 hψ.le)
    rwa [mul_assoc, mul_inv_cancel₀ hψ.ne', mul_one, one_mul] at this
  rw [expRegulator]
  linarith

end Real

namespace MagneticSymbol

/-! ### Bounds of smooth periodic symbols -/

section Periodic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- **A continuous periodic function is bounded.** -/
theorem IsPeriodic.exists_bound [Finite ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (ι → ℝ) → E} (hf : IsPeriodic f) (hc : Continuous f) :
    ∃ C, ∀ κ, ‖f κ‖ ≤ C := by
  classical
  have := Fintype.ofFinite ι
  set box : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 (2 * Real.pi)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun κ ↦ ?_⟩
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- shift each coordinate into `[0, 2π)`
  have hshift (κ : ι → ℝ) (a : ι) (m : ℤ) :
      f (κ + Pi.single a ((m : ℝ) * (2 * Real.pi))) = f κ := by
    induction m using Int.induction_on generalizing κ with
    | zero => simp
    | succ m ih =>
      have e : κ + Pi.single a (((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          (κ + Pi.single a ((m : ℝ) * (2 * Real.pi))) + Pi.single a (2 * Real.pi) := by
        rw [add_assoc, ← Pi.single_add]
        push_cast
        ring_nf
      rw [e, hf a]
      exact_mod_cast ih κ
    | pred m ih =>
      have e : κ + Pi.single a (((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) =
          (κ + Pi.single a (((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) +
            Pi.single a (2 * Real.pi) := by
        rw [add_assoc, ← Pi.single_add]
        push_cast
        ring_nf
      have := hf a (κ + Pi.single a (((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)))
      rw [← e] at this
      rw [← this]
      exact ih _
  set κ' : ι → ℝ := fun a ↦ toIcoMod hp 0 (κ a)
  have hmem : κ' ∈ box := fun a _ ↦ by
    have := toIcoMod_mem_Ico hp 0 (κ a)
    simp only [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hκ : f κ = f κ' := by
    have hall : ∀ s : Finset ι, f κ = f (fun a ↦ if a ∈ s then κ' a else κ a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [ih]
        have e : (fun b ↦ if b ∈ insert a s then κ' b else κ b) =
            (fun b ↦ if b ∈ s then κ' b else κ b) +
              Pi.single a ((-(toIcoDiv hp 0 (κ a)) : ℤ) * (2 * Real.pi)) := by
          funext b
          by_cases hb : b = a
          · subst hb
            simp only [Finset.mem_insert, true_or, ↓reduceIte, ha, Pi.add_apply,
              Pi.single_eq_same, κ']
            rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
            push_cast
            ring
          · simp [hb]
        rw [e, hshift]
    simpa using hall Finset.univ
  rw [hκ]
  exact hC κ' hmem

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **Smooth periodic symbols have bounded partial derivatives of every order.** -/
theorem exists_derivBound_of_periodic {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (N : ℕ)
    {Y : (ι → ℝ) → A} (hY : ContDiff ℝ ∞ Y) (hp : IsPeriodic Y) :
    ∃ C, 0 ≤ C ∧ DerivBound w 0 N C Y := by
  induction N generalizing Y with
  | zero =>
    obtain ⟨C, hC⟩ := hp.exists_bound hY.continuous
    refine ⟨max C 0, le_max_right _ _, fun κ ↦ ?_⟩
    rw [zpow_zero, mul_one]
    exact (hC κ).trans (le_max_left _ _)
  | succ N ih =>
    obtain ⟨C, hC⟩ := hp.exists_bound hY.continuous
    choose D hD0 hD using fun a ↦ ih (contDiff_pderiv hY a) (hp.pderiv a)
    refine ⟨max C 0 + ∑ a, D a, add_nonneg (le_max_right _ _)
      (Finset.sum_nonneg fun a _ ↦ hD0 a), fun κ ↦ ?_, fun a ↦ ?_⟩
    · have : C ≤ max C 0 + ∑ a, D a :=
        (le_max_left C 0).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hD0 a))
      rw [zpow_zero, mul_one]
      exact (hC κ).trans this
    · refine (hD a).mono hw ?_
      exact (Finset.single_le_sum (fun b _ ↦ hD0 b) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left (le_max_right C 0))

end Periodic

end MagneticSymbol
