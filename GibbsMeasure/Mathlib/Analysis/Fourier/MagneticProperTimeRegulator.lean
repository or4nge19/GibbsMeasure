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
  bounded partial derivatives of every order; `DerivBound.mono_zpow`: raising the weight exponent.
* `Jet3.ofFun`, `smooth_funCalc_ofFun`, `periodic_funCalc`: the functional calculus of a smooth
  function is smooth, and periodic for periodic `ε`, `H₁`, `H₂`.
* `traceNorm_integral_le_of_norm_le`: `(2π)^{-d} ∫ ‖X‖₁ / w ≤ n c` from `‖X‖ ≤ c w`.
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

omit [Fintype ι] in
/-- **Raising the weight exponent** of a bound, for a weight `w ≥ 1`. -/
theorem DerivBound.mono_zpow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {w : (ι → ℝ) → ℝ} {k k' : ℤ} {N : ℕ} {C : ℝ} {Y : (ι → ℝ) → A} (hw : ∀ κ, 1 ≤ w κ)
    (hC : 0 ≤ C) (hk : k ≤ k') (h : DerivBound w k N C Y) : DerivBound w k' N C Y := by
  have key (κ : ι → ℝ) : C * w κ ^ k ≤ C * w κ ^ k' :=
    mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (hw κ) hk) hC
  induction N generalizing Y with
  | zero => exact fun κ ↦ (h κ).trans (key κ)
  | succ N ih => exact ⟨fun κ ↦ (h.1 κ).trans (key κ), fun a ↦ ih (h.2 a)⟩

end Periodic

/-! ### The functional calculus of a smooth function -/

namespace Jet3

/-- The jet `(f, f', f'', f''')` of a real function. -/
noncomputable def ofFun (f : ℝ → ℝ) : Jet3 :=
  ⟨f, deriv f, deriv (deriv f), deriv (deriv (deriv f))⟩

theorem hasDerivs_ofFun {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : Set ℝ) :
    (ofFun f).HasDerivs s := by
  have h₁ : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have h₂ : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 h₁).2
  intro x _
  exact ⟨(hf.differentiable (by simp) x).hasDerivAt, (h₁.differentiable (by simp) x).hasDerivAt,
    (h₂.differentiable (by simp) x).hasDerivAt⟩

end Jet3

section FunCalc

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {θ : ι → ι → ℝ} {ε : (ι → ℝ) → ℝ} {H₁ H₂ : (ι → ℝ) → A}

theorem contDiff_curvS (hε : ContDiff ℝ ∞ ε) : ContDiff ℝ ∞ (curvS θ ε) := by
  unfold curvS
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun c _ ↦
    ContDiff.sum fun d _ ↦ ?_
  exact (contDiff_const.mul (contDiff_pderiv (contDiff_pderiv hε a) c)).mul
    ((contDiff_pderiv hε b).mul (contDiff_pderiv hε d))

theorem contDiff_curvR (hε : ContDiff ℝ ∞ ε) : ContDiff ℝ ∞ (curvR θ ε) := by
  unfold curvR
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun c _ ↦
    ContDiff.sum fun d _ ↦ ?_
  exact (contDiff_const.mul (contDiff_pderiv (contDiff_pderiv hε a) c)).mul
    (contDiff_pderiv (contDiff_pderiv hε b) d)

/-- **`f(H)_⋆` is smooth** for smooth `f`, `ε`, `H₁`, `H₂`. -/
theorem smooth_funCalc_ofFun {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hε : ContDiff ℝ ∞ ε)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₂ : ContDiff ℝ ∞ H₂) :
    (funCalc θ ε H₁ H₂ (Jet3.ofFun f)).Smooth := by
  have h₁ : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have h₂ : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 h₁).2
  have h₃ : ContDiff ℝ ∞ (deriv (deriv (deriv f))) := (contDiff_infty_iff_deriv.1 h₂).2
  have hof {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun κ ↦ (g κ : ℂ) :=
    ofRealCLM.contDiff.comp hg
  have hS := contDiff_curvS (θ := θ) hε
  have hR := contDiff_curvR (θ := θ) hε
  have hT : ContDiff ℝ ∞ (curvatureTerm θ ε (Jet3.ofFun f)) := by
    unfold curvatureTerm
    simp only [Jet3.ofFun]
    have := h₃.comp hε
    have := h₂.comp hε
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · exact (hof (hf.comp hε)).smul contDiff_const
  · exact (hof (h₁.comp hε)).smul hH₁
  · exact (((hof (h₁.comp hε)).smul hH₂).add
      ((hof ((h₂.comp hε).div_const 2)).smul (hH₁.mul hH₁))).sub ((hof hT).smul contDiff_const)

theorem IsPeriodic.curvS (hε : IsPeriodic ε) : IsPeriodic (curvS θ ε) := by
  intro a κ
  have h₁ (b : ι) := (hε.pderiv b) a κ
  have h₂ (b c : ι) := ((hε.pderiv b).pderiv c) a κ
  simp only [MagneticSymbol.curvS, h₁, h₂]

theorem IsPeriodic.curvR (hε : IsPeriodic ε) : IsPeriodic (curvR θ ε) := by
  intro a κ
  have h₂ (b c : ι) := ((hε.pderiv b).pderiv c) a κ
  simp only [MagneticSymbol.curvR, h₂]

/-- **`φ(H)_⋆` is periodic** for periodic `ε`, `H₁`, `H₂`. -/
theorem periodic_funCalc (φ : Jet3) (hε : IsPeriodic ε) (hH₁ : IsPeriodic H₁)
    (hH₂ : IsPeriodic H₂) : (funCalc θ ε H₁ H₂ φ).Periodic := by
  refine ⟨fun a κ ↦ ?_, fun a κ ↦ ?_, fun a κ ↦ ?_⟩ <;>
    simp only [funCalc, curvatureTerm, hε a κ, hH₁ a κ, hH₂ a κ, hε.curvS a κ, hε.curvR a κ]

end FunCalc

/-! ### The proper-time regulator -/

section ProperTime

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **The proper-time regulator** `W̄ = w(H)_⋆`, `w(λ) = λ/(e^λ - 1)`, of `H = ε + H₁ + H₂`
([CA] (proper-time-2)). -/
noncomputable def properTimeRegulator (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ) (H₁ H₂ : (ι → ℝ) → A) :
    Jet ι A :=
  funCalc θ ε H₁ H₂ (Jet3.ofFun Real.expRegulator)

variable {θ : ι → ι → ℝ} {ε : (ι → ℝ) → ℝ} {H₁ H₂ : (ι → ℝ) → A}

theorem smooth_properTimeRegulator (hε : ContDiff ℝ ∞ ε) (hH₁ : ContDiff ℝ ∞ H₁)
    (hH₂ : ContDiff ℝ ∞ H₂) : (properTimeRegulator θ ε H₁ H₂).Smooth :=
  smooth_funCalc_ofFun Real.contDiff_expRegulator hε hH₁ hH₂

theorem periodic_properTimeRegulator (hε : IsPeriodic ε) (hH₁ : IsPeriodic H₁)
    (hH₂ : IsPeriodic H₂) : (properTimeRegulator θ ε H₁ H₂).Periodic :=
  periodic_funCalc _ hε hH₁ hH₂

omit [DecidableEq ι] in
theorem abs_sum_le_card_mul {f : ι → ℝ} {M : ℝ} (h : ∀ a, |f a| ≤ M) :
    |∑ a, f a| ≤ Fintype.card ι * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun a _ ↦ h a).trans (by simp))

omit [DecidableEq ι] in
theorem abs_sum_sum_sum_sum_le {f : ι → ι → ι → ι → ℝ} {M : ℝ}
    (h : ∀ a b c d, |f a b c d| ≤ M) :
    |∑ a, ∑ b, ∑ c, ∑ d, f a b c d| ≤ (Fintype.card ι : ℝ) ^ 4 * M := by
  have := abs_sum_le_card_mul fun a ↦ abs_sum_le_card_mul fun b ↦ abs_sum_le_card_mul fun c ↦
    abs_sum_le_card_mul fun d ↦ h a b c d
  exact this.trans_eq (by ring)

theorem abs_curvS_le {F B : ℝ} (hθ : ∀ a b, |θ a b| ≤ F) (hB₁ : ∀ a κ, |pderiv a ε κ| ≤ B)
    (hB₂ : ∀ a c κ, |pderiv c (pderiv a ε) κ| ≤ B) (κ : ι → ℝ) :
    |curvS θ ε κ| ≤ (Fintype.card ι : ℝ) ^ 4 * (F ^ 2 * B ^ 3) := by
  refine abs_sum_sum_sum_sum_le fun a b c d ↦ ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hB₁ a κ)
  have hF : 0 ≤ F := (abs_nonneg _).trans (hθ a b)
  calc |θ a b * θ c d * pderiv c (pderiv a ε) κ * (pderiv b ε κ * pderiv d ε κ)|
      = |θ a b| * |θ c d| * |pderiv c (pderiv a ε) κ| * (|pderiv b ε κ| * |pderiv d ε κ|) := by
        simp only [abs_mul]
    _ ≤ F * F * B * (B * B) :=
        mul_le_mul (mul_le_mul (mul_le_mul (hθ a b) (hθ c d) (abs_nonneg _) hF) (hB₂ a c κ)
          (abs_nonneg _) (mul_nonneg hF hF)) (mul_le_mul (hB₁ b κ) (hB₁ d κ) (abs_nonneg _) hB)
          (by positivity) (mul_nonneg (mul_nonneg hF hF) hB)
    _ = F ^ 2 * B ^ 3 := by ring

theorem abs_curvR_le {F B : ℝ} (hθ : ∀ a b, |θ a b| ≤ F)
    (hB₂ : ∀ a c κ, |pderiv c (pderiv a ε) κ| ≤ B) (κ : ι → ℝ) :
    |curvR θ ε κ| ≤ (Fintype.card ι : ℝ) ^ 4 * (F ^ 2 * B ^ 2) := by
  refine abs_sum_sum_sum_sum_le fun a b c d ↦ ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hB₂ a c κ)
  have hF : 0 ≤ F := (abs_nonneg _).trans (hθ a b)
  calc |θ a b * θ c d * pderiv c (pderiv a ε) κ * pderiv d (pderiv b ε) κ|
      = |θ a b| * |θ c d| * |pderiv c (pderiv a ε) κ| * |pderiv d (pderiv b ε) κ| := by
        simp only [abs_mul]
    _ ≤ F * F * B * B :=
        mul_le_mul (mul_le_mul (mul_le_mul (hθ a b) (hθ c d) (abs_nonneg _) hF) (hB₂ a c κ)
          (abs_nonneg _) (mul_nonneg hF hF)) (hB₂ b d κ) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hF hF) hB)
    _ = F ^ 2 * B ^ 2 := by ring

end ProperTime

section Admissible

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq ι] in
/-- **(a3) from a pointwise bound**: `(2π)^{-d} ∫_{[-π, π]^d} ‖X‖₁ / w ≤ n c` when
`‖X‖ ≤ c w`. -/
theorem traceNorm_integral_le_of_norm_le {X : (ι → ℝ) → Matrix n n ℂ} (hX : Continuous X)
    {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (hwc : Continuous w) {c : ℝ}
    (h : ∀ κ, ‖X κ‖ ≤ c * w κ) :
    ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
      ∫ κ in brillouinZone ι, Matrix.traceNorm (X κ) / w κ ≤ Fintype.card n * c := by
  have hle (κ : ι → ℝ) : Matrix.traceNorm (X κ) / w κ ≤ Fintype.card n * c := by
    rw [div_le_iff₀ (hw κ)]
    calc Matrix.traceNorm (X κ) ≤ Fintype.card n * ‖X κ‖ := Matrix.traceNorm_le_card_mul_norm _
      _ ≤ Fintype.card n * (c * w κ) := by gcongr; exact h κ
      _ = Fintype.card n * c * w κ := by ring
  have hint : ∫ κ in brillouinZone ι, Matrix.traceNorm (X κ) / w κ ≤
      ∫ _κ in brillouinZone ι, (Fintype.card n * c : ℝ) :=
    setIntegral_mono (integrableOn_brillouinZone
      ((Matrix.continuous_traceNorm hX).div hwc fun κ ↦ (hw κ).ne'))
      (integrableOn_brillouinZone continuous_const) hle
  have hBZ : brillouinZone ι = Set.Icc (fun _ ↦ -Real.pi) (fun _ ↦ Real.pi) :=
    Set.pi_univ_Icc _ _
  have hvol : volume.real (brillouinZone ι) = (2 * Real.pi) ^ Fintype.card ι := by
    rw [measureReal_def, hBZ,
      Real.volume_Icc_pi_toReal fun _ ↦ by linarith [Real.pi_pos]]
    simp only [Finset.prod_const, Finset.card_univ]
    ring
  rw [setIntegral_const, hvol, smul_eq_mul] at hint
  have hp : (0 : ℝ) < (2 * Real.pi) ^ Fintype.card ι := by positivity
  calc ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
        ∫ κ in brillouinZone ι, Matrix.traceNorm (X κ) / w κ
      ≤ ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
          ((2 * Real.pi) ^ Fintype.card ι * (Fintype.card n * c)) := by gcongr
    _ = Fintype.card n * c := by field_simp

/-- **The proper-time regulator is admissible** ([CA] Lemma proper-time (ii)). For a smooth
periodic `ε ≥ 0` and a bound `C_H`, there are `C_v`, `C₁` such that for every phase `θ` and field
strength `F ≥ |θ|`, and every smooth `H = ε + H₁ + H₂` bounded with weight `1 + ε` and constant
`C_H`, the family `W̄ = w(H)_⋆` is admissible for `H` with weight `1 + ε`, `γ = ½` and constants
`(C_v, C₁)`: (a1) is `ε + w(ε) ≥ ½(1 + ε)`; (a2) follows from the bounds of the smooth periodic
symbols `w^{(m)}(ε)` and `∂ε`, `∂²ε`, with `‖H₁‖² ≤ C_H² F² (1 + sup ε) (1 + ε)`; (a3) from (a2)
and `‖·‖₁ ≤ n ‖·‖`. The constants depend on `ε`, `C_H`, `d` and the fibre dimension `n` only. -/
theorem exists_isAdmissible_properTimeRegulator {ε : (ι → ℝ) → ℝ} (hε : ContDiff ℝ ∞ ε)
    (hεp : IsPeriodic ε) (hε0 : ∀ κ, 0 ≤ ε κ) (CH : ℝ) :
    ∃ Cv C₁ : ℝ, ∀ (θ : ι → ι → ℝ) (F : ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ), 0 ≤ F →
      (∀ a b, |θ a b| ≤ F) → ContDiff ℝ ∞ H₁ → ContDiff ℝ ∞ H₂ →
      (ofScalar ε H₁ H₂).Bounded (fun κ ↦ 1 + ε κ) F 1 CH →
      IsAdmissible (fun κ ↦ 1 + ε κ) F (1 / 2) Cv C₁ (ofScalar ε H₁ H₂)
        (properTimeRegulator θ ε H₁ H₂) := by
  classical
  set w : (ι → ℝ) → ℝ := fun κ ↦ 1 + ε κ with hw_def
  have hw1 (κ : ι → ℝ) : 1 ≤ w κ := le_add_of_nonneg_right (hε0 κ)
  have hw (κ : ι → ℝ) : 0 < w κ := zero_lt_one.trans_le (hw1 κ)
  have hwc : Continuous w := continuous_const.add hε.continuous
  set f := Real.expRegulator with hf_def
  have hf : ContDiff ℝ ∞ f := Real.contDiff_expRegulator
  have hf₁ : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf₂ : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 hf₁).2
  have hf₃ : ContDiff ℝ ∞ (deriv (deriv (deriv f))) := (contDiff_infty_iff_deriv.1 hf₂).2
  -- bounds of continuous periodic real functions
  have hbd {g : (ι → ℝ) → ℝ} (hg : Continuous g) (hgp : IsPeriodic g) :
      ∃ M, 0 ≤ M ∧ ∀ κ, |g κ| ≤ M := by
    obtain ⟨M, hM⟩ := hgp.exists_bound hg
    refine ⟨max M 0, le_max_right _ _, fun κ ↦ ?_⟩
    have := hM κ
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hper (g : ℝ → ℝ) : IsPeriodic fun κ ↦ g (ε κ) := fun a κ ↦ by simp only [hεp a κ]
  obtain ⟨E, -, hE⟩ := hbd hε.continuous hεp
  obtain ⟨M₁, hM₁0, hM₁⟩ : ∃ M, 0 ≤ M ∧ ∀ κ, |deriv f (ε κ)| ≤ M :=
    hbd (hf₁.continuous.comp hε.continuous) (hper _)
  obtain ⟨M₂, hM₂0, hM₂⟩ : ∃ M, 0 ≤ M ∧ ∀ κ, |deriv (deriv f) (ε κ)| ≤ M :=
    hbd (hf₂.continuous.comp hε.continuous) (hper _)
  obtain ⟨M₃, hM₃0, hM₃⟩ : ∃ M, 0 ≤ M ∧ ∀ κ, |deriv (deriv (deriv f)) (ε κ)| ≤ M :=
    hbd (hf₃.continuous.comp hε.continuous) (hper _)
  choose B₁ hB₁0 hB₁ using fun a ↦ hbd (contDiff_pderiv hε a).continuous (hεp.pderiv a)
  choose B₂ hB₂0 hB₂ using fun a c ↦
    hbd (contDiff_pderiv (contDiff_pderiv hε a) c).continuous ((hεp.pderiv a).pderiv c)
  set B := ∑ a, B₁ a + ∑ a, ∑ c, B₂ a c
  have hB₁' (a : ι) (κ : ι → ℝ) : |pderiv a ε κ| ≤ B :=
    (hB₁ a κ).trans ((Finset.single_le_sum (fun b _ ↦ hB₁0 b) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦
        hB₂0 b c)))
  have hB₂' (a c : ι) (κ : ι → ℝ) : |pderiv c (pderiv a ε) κ| ≤ B :=
    (hB₂ a c κ).trans (((Finset.single_le_sum (fun b _ ↦ hB₂0 a b) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hB₂0 b c)
        (Finset.mem_univ a))).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun b _ ↦ hB₁0 b)))
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun b _ ↦ hB₁0 b)
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hB₂0 b c)
  -- the matrix symbols `w(ε) 1` and `w'(ε) 1`
  have hof {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun κ ↦ (g κ : ℂ) :=
    ofRealCLM.contDiff.comp hg
  set Y₀ : (ι → ℝ) → Matrix n n ℂ := fun κ ↦ (f (ε κ) : ℂ) • 1
  set Y₁ : (ι → ℝ) → Matrix n n ℂ := fun κ ↦ ((deriv f (ε κ) : ℝ) : ℂ) • 1
  have hY₀ : ContDiff ℝ ∞ Y₀ := (hof (hf.comp hε)).smul contDiff_const
  have hY₁ : ContDiff ℝ ∞ Y₁ := (hof (hf₁.comp hε)).smul contDiff_const
  obtain ⟨D₀, hD₀0, hD₀⟩ := exists_derivBound_of_periodic hw 2 hY₀
    (fun a κ ↦ by simp only [Y₀, hεp a κ])
  obtain ⟨D₁, hD₁0, hD₁⟩ := exists_derivBound_of_periodic hw 1 hY₁
    (fun a κ ↦ by simp only [Y₁, hεp a κ])
  set d : ℝ := (Fintype.card ι : ℝ)
  set K : ℝ := 1 / 2 * (M₃ / 3 * (d ^ 4 * B ^ 3) + M₂ / 2 * (d ^ 4 * B ^ 2))
  have hK0 : 0 ≤ K := by positivity
  set X₂ : ℝ := M₁ * CH + M₂ * CH ^ 2 * (1 + E) + K
  set Cv : ℝ := D₀ + 2 * D₁ * CH + X₂
  refine ⟨Cv, Fintype.card n * Cv, fun θ F H₁ H₂ hF hθ hH₁ hH₂ hHb ↦ ?_⟩
  obtain ⟨hHb₀, hHb₁, hHb₂⟩ := hHb
  have hCH : 0 ≤ CH := hHb₀.nonneg hw
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
  have hX₂ : 0 ≤ X₂ := by positivity
  have hDC : 0 ≤ 2 * D₁ * CH := by positivity
  have hCv₀ : D₀ ≤ Cv := by linarith
  have hCv₁ : 2 * D₁ * CH ≤ Cv := by linarith
  have hCv₂ : X₂ ≤ Cv := by linarith
  set W := properTimeRegulator θ ε H₁ H₂
  have hWs : W.Smooth := smooth_properTimeRegulator hε hH₁ hH₂
  -- (a2)
  have hb₀ : DerivBound w 1 2 Cv W.c₀ :=
    ((hD₀.mono_zpow hw1 hD₀0 zero_le_one).mono hw hCv₀)
  have hb₁ : DerivBound w 1 1 (Cv * F) W.c₁ := by
    have h := DerivBound.mul hw hY₁ hH₁ (k₁ := 0) (k₂ := 1) (k := 1) (by norm_num) hD₁ hHb₁
    have e : W.c₁ = fun κ ↦ Y₁ κ * H₁ κ := funext fun κ ↦ by
      simp [W, properTimeRegulator, funCalc, Jet3.ofFun, Y₁, ← hf_def]
    rw [e]
    refine h.mono hw ?_
    calc 2 ^ 1 * (D₁ * (CH * F)) = (2 * D₁ * CH) * F := by ring
      _ ≤ Cv * F := by gcongr
  have hT (κ : ι → ℝ) : |curvatureTerm θ ε (Jet3.ofFun f) κ| ≤ K * F ^ 2 := by
    have hS := abs_curvS_le hθ hB₁' hB₂' κ
    have hR := abs_curvR_le hθ hB₂' κ
    calc |curvatureTerm θ ε (Jet3.ofFun f) κ|
        = 1 / 2 * |deriv (deriv (deriv f)) (ε κ) / 3 * curvS θ ε κ +
            deriv (deriv f) (ε κ) / 2 * curvR θ ε κ| := by
          rw [curvatureTerm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          rfl
      _ ≤ 1 / 2 * (|deriv (deriv (deriv f)) (ε κ)| / 3 * |curvS θ ε κ| +
            |deriv (deriv f) (ε κ)| / 2 * |curvR θ ε κ|) := by
          gcongr
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_div, abs_div]
          norm_num
      _ ≤ 1 / 2 * (M₃ / 3 * (d ^ 4 * (F ^ 2 * B ^ 3)) + M₂ / 2 * (d ^ 4 * (F ^ 2 * B ^ 2))) := by
          gcongr
          · exact hM₃ κ
          · exact hM₂ κ
      _ = K * F ^ 2 := by ring
  have hb₂ : DerivBound w 1 0 (Cv * F ^ 2) W.c₂ := by
    intro κ
    have hH₁κ : ‖H₁ κ‖ ≤ CH * F * w κ := by
      have := hHb₁.le κ
      rw [zpow_one] at this
      exact this
    have hH₂κ : ‖H₂ κ‖ ≤ CH * F ^ 2 * w κ := by
      have := hHb₂.le κ
      rw [zpow_one] at this
      exact this
    have hww : w κ * w κ ≤ (1 + E) * w κ := by
      have : w κ ≤ 1 + E := by
        have := (le_abs_self (ε κ)).trans (hE κ)
        simp only [w]
        linarith
      exact mul_le_mul_of_nonneg_right this (hw κ).le
    have pa : ‖((deriv f (ε κ) : ℝ) : ℂ) • H₂ κ‖ ≤ M₁ * (CH * F ^ 2 * w κ) := by
      refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hM₁ κ) hH₂κ (norm_nonneg _) hM₁0
    have pb : ‖((deriv (deriv f) (ε κ) / 2 : ℝ) : ℂ) • (H₁ κ * H₁ κ)‖ ≤
        M₂ * ((CH * F * w κ) * (CH * F * w κ)) := by
      refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      refine mul_le_mul ?_ ((norm_mul_le _ _).trans
        (mul_le_mul hH₁κ hH₁κ (norm_nonneg _) ((norm_nonneg _).trans hH₁κ))) (norm_nonneg _)
        hM₂0
      have := hM₂ κ
      have := abs_nonneg (deriv (deriv f) (ε κ))
      linarith
    have pc : ‖(curvatureTerm θ ε (Jet3.ofFun f) κ : ℂ) • (1 : Matrix n n ℂ)‖ ≤ K * F ^ 2 := by
      refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |curvatureTerm θ ε (Jet3.ofFun f) κ| * ‖(1 : Matrix n n ℂ)‖
          ≤ |curvatureTerm θ ε (Jet3.ofFun f) κ| * 1 :=
            mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (abs_nonneg _)
        _ ≤ K * F ^ 2 := by rw [mul_one]; exact hT κ
    have e : W.c₂ κ = ((deriv f (ε κ) : ℝ) : ℂ) • H₂ κ +
        ((deriv (deriv f) (ε κ) / 2 : ℝ) : ℂ) • (H₁ κ * H₁ κ) -
        (curvatureTerm θ ε (Jet3.ofFun f) κ : ℂ) • 1 := rfl
    rw [e, zpow_one]
    have h1 : M₂ * CH ^ 2 * F ^ 2 * (w κ * w κ) ≤ M₂ * CH ^ 2 * F ^ 2 * ((1 + E) * w κ) :=
      mul_le_mul_of_nonneg_left hww (by positivity)
    have h2 : K * F ^ 2 * 1 ≤ K * F ^ 2 * w κ :=
      mul_le_mul_of_nonneg_left (hw1 κ) (by positivity)
    have h3 : X₂ * (F ^ 2 * w κ) ≤ Cv * (F ^ 2 * w κ) :=
      mul_le_mul_of_nonneg_right hCv₂ (mul_nonneg (sq_nonneg F) (hw κ).le)
    calc ‖_‖ ≤ ‖((deriv f (ε κ) : ℝ) : ℂ) • H₂ κ‖ +
          ‖((deriv (deriv f) (ε κ) / 2 : ℝ) : ℂ) • (H₁ κ * H₁ κ)‖ +
          ‖(curvatureTerm θ ε (Jet3.ofFun f) κ : ℂ) • (1 : Matrix n n ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ M₁ * (CH * F ^ 2 * w κ) + M₂ * ((CH * F * w κ) * (CH * F * w κ)) + K * F ^ 2 := by
          gcongr
      _ ≤ X₂ * (F ^ 2 * w κ) := by simp only [X₂]; nlinarith [h1, h2]
      _ ≤ Cv * F ^ 2 * w κ := by linarith
  have hbd' : W.Bounded w F 1 Cv := ⟨hb₀, hb₁, hb₂⟩
  refine
    { coercive := fun κ v ↦ ?_
      bounded := hbd'
      traceNorm_c₀ := ?_
      traceNorm_c₁ := ?_
      traceNorm_c₂ := ?_ }
  · have e : ((ofScalar ε H₁ H₂).c₀ κ + W.c₀ κ) *ᵥ v = ((ε κ + f (ε κ) : ℝ) : ℂ) • v := by
      funext i
      simp only [W, properTimeRegulator, ofScalar, funCalc, Jet3.ofFun, Matrix.mulVec,
        dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Pi.smul_apply]
      simp [add_mul, Finset.sum_add_distrib, ← hf_def]
    rw [e, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, RCLike.re_to_complex,
      re_ofReal_mul]
    have h0 : 0 ≤ (Star.star v ⬝ᵥ v).re := by
      have := Matrix.re_star_dotProduct_self v
      rw [RCLike.re_to_complex] at this
      rw [this]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have := Real.half_one_add_le_add_expRegulator (hε0 κ)
    refine mul_le_mul_of_nonneg_right ?_ h0
    simp only [w]
    linarith
  · exact traceNorm_integral_le_of_norm_le hWs.1.continuous hw hwc fun κ ↦ by
      simpa using hb₀.le κ
  · have := traceNorm_integral_le_of_norm_le hWs.2.1.continuous hw hwc fun κ ↦ by
      simpa using hb₁.le κ
    exact this.trans_eq (by ring)
  · have := traceNorm_integral_le_of_norm_le hWs.2.2.continuous hw hwc fun κ ↦ by
      simpa using hb₂.le κ
    exact this.trans_eq (by ring)

end Admissible

end MagneticSymbol
