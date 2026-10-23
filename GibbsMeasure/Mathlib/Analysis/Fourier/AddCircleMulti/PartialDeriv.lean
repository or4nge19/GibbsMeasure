/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.SingularDecay
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.Coeff
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMultiSeries

/-!
# Fourier coefficients of a partial derivative on the torus

If `f` and `g` are continuous on the torus `(ℝ/ℤ)^d` and lift to `F` and `G` on `ℝ^d`, with `G`
the partial derivative of `F` in the direction `μ`, then

  `ĝ(c) = 2πi c_μ f̂(c)`

(`UnitAddTorus.mFourierCoeff_eq_mul_of_hasDerivAt`). The proof takes the limit `h → 0` in the
identity `((f(· + h e_μ) - f)/h)^(c) = ((e^{2πi c_μ h} - 1)/h) f̂(c)`
(`UnitAddTorus.mFourierCoeff_comp_add_right`) by dominated convergence: the difference quotients
are bounded by `sup |g|` (mean value inequality) and converge to `g`.

Searched (pin `d13f23b7`): `Mathlib/Analysis/Fourier/AddCircle.lean` has the one-variable
`fourierCoeffOn_of_hasDerivAt` on an interval; there is no torus version.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Complex

/-- As in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, the measure on `ℝ / ℤ` is the Haar
probability measure, so that `volume` on `UnitAddTorus d` is the one used by `mFourierCoeff`. -/
local instance measureSpaceUnitAddCirclePartialDeriv : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance isProbabilityMeasureUnitAddCirclePartialDeriv :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace UnitAddTorus

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **The Fourier coefficients of a partial derivative**: if `f`, `g` are continuous on the torus
and lift to `F`, `G` on `ℝ^d` with `∂_μ F = G`, then `ĝ(c) = 2πi c_μ f̂(c)`. -/
theorem mFourierCoeff_eq_mul_of_hasDerivAt (μ : d) {F G : (d → ℝ) → ℂ}
    {f g : UnitAddTorus d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfF : ∀ y, f (fun i ↦ (y i : UnitAddCircle)) = F y)
    (hgG : ∀ y, g (fun i ↦ (y i : UnitAddCircle)) = G y)
    (hF : ∀ y, HasDerivAt (fun t : ℝ ↦ F (Function.update y μ t)) (G y) (y μ)) (c : d → ℤ) :
    mFourierCoeff g c = (2 * Real.pi * I * c μ) * mFourierCoeff f c := by
  -- the shift by `h e_μ`
  set v : ℝ → UnitAddTorus d := fun h i ↦ ((Pi.single μ h : d → ℝ) i : UnitAddCircle) with hvdef
  have hlift : ∀ x : UnitAddTorus d, ∃ y : d → ℝ, (fun i ↦ (y i : UnitAddCircle)) = x := fun x ↦
    ⟨fun i ↦ (x i).out, funext fun i ↦ QuotientAddGroup.out_eq' (x i)⟩
  have hshift : ∀ (y : d → ℝ) (h : ℝ),
      (fun i ↦ (y i : UnitAddCircle)) + v h = fun i ↦ ((Function.update y μ (y μ + h) i : ℝ) :
        UnitAddCircle) := fun y h ↦ by
    funext i
    simp only [Pi.add_apply, hvdef, Function.update_apply]
    by_cases hi : i = μ
    · subst hi
      simp
    · simp [hi]
  -- the bound of `g`
  obtain ⟨B, hB⟩ := (isCompact_univ.image hg).isBounded.exists_norm_le
  have hB' : ∀ y, ‖G y‖ ≤ B := fun y ↦ by
    rw [← hgG]
    exact hB _ ⟨_, Set.mem_univ _, rfl⟩
  -- the difference quotients
  set Q : ℝ → UnitAddTorus d → ℂ := fun h x ↦ (h : ℂ)⁻¹ • (f (x + v h) - f x) with hQdef
  have hQlim : ∀ x, Tendsto (fun h ↦ Q h x) (𝓝[≠] 0) (𝓝 (g x)) := fun x ↦ by
    obtain ⟨y, rfl⟩ := hlift x
    have hs := (hF y).tendsto_slope_zero
    rw [hgG]
    refine hs.congr' (Eventually.of_forall fun h ↦ ?_)
    simp only [hQdef, hshift, hfF, smul_eq_mul, Function.update_eq_self, Complex.real_smul,
      Complex.ofReal_inv]
  have hQbd : ∀ h, h ≠ 0 → ∀ x, ‖Q h x‖ ≤ B := fun h hh x ↦ by
    obtain ⟨y, rfl⟩ := hlift x
    simp only [hQdef, hshift, hfF, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hmv : ‖F (Function.update y μ (y μ + h)) - F y‖ ≤ B * |h| := by
      have hd : ∀ t, HasDerivAt (fun t : ℝ ↦ F (Function.update y μ t))
          (G (Function.update y μ t)) t := fun t ↦ by
        have := hF (Function.update y μ t)
        simp only [Function.update_idem, Function.update_self] at this
        exact this
      have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ ↦
        F (Function.update y μ t)) (f' := fun t ↦ G (Function.update y μ t))
        (a := min (y μ) (y μ + h)) (b := max (y μ) (y μ + h))
        (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hB' _)
      rcases le_total 0 h with h0 | h0
      · have := h1 (y μ + h) ⟨min_le_right _ _, le_max_right _ _⟩
        rw [min_eq_left (by linarith), Function.update_eq_self] at this
        simpa [abs_of_nonneg h0] using this
      · have := h1 (y μ) ⟨min_le_left _ _, le_max_left _ _⟩
        rw [min_eq_right (by linarith), Function.update_eq_self] at this
        rw [norm_sub_rev, abs_of_nonpos h0]
        have e : y μ - (y μ + h) = -h := by ring
        rw [e] at this
        exact this
    have hh' : 0 < |h| := abs_pos.2 hh
    rw [inv_mul_le_iff₀ hh', mul_comm]
    exact hmv
  -- dominated convergence
  have hcont : ∀ h, Continuous (Q h) := fun h ↦ by
    simp only [hQdef]
    fun_prop
  have hDCT : Tendsto (fun h ↦ mFourierCoeff (Q h) c) (𝓝[≠] 0) (𝓝 (mFourierCoeff g c)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun h ↦
        ((map_continuous (mFourier (-c))).smul (hcont h)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Eventually.of_forall fun x ↦ by
        rw [norm_smul, ← one_mul B]
        refine mul_le_mul ?_ (hQbd h hh x) (norm_nonneg _) zero_le_one
        exact (ContinuousMap.norm_coe_le_norm _ _).trans (by
          simp [mFourier_norm])
    · exact integrable_const B
    · exact Eventually.of_forall fun x ↦ (hQlim x).const_smul _
  -- the coefficients of the difference quotients
  have hint : Integrable f :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hQcoeff : ∀ h, mFourierCoeff (Q h) c =
      (h : ℂ)⁻¹ * (mFourier c (v h) - 1) * mFourierCoeff f c := fun h ↦ by
    have hs : Integrable fun x ↦ f (x + v h) :=
      (hf.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hQdef, mFourierCoeff_const_smul,
      show (fun x ↦ f (x + v h) - f x) = (fun x ↦ f (x + v h)) - f from rfl,
      mFourierCoeff_sub hs hint, mFourierCoeff_comp_add_right, smul_eq_mul, smul_eq_mul]
    ring
  have hchar : ∀ h, mFourier c (v h) = Complex.exp (2 * Real.pi * I * c μ * h) := fun h ↦ by
    rw [hvdef, mFourier_coe, Finset.sum_eq_single μ (fun i _ hi ↦ by
      simp [Pi.single_eq_of_ne hi]) (by simp)]
    simp
  have hexp : HasDerivAt (fun h : ℝ ↦ Complex.exp (2 * Real.pi * I * c μ * h))
      (2 * Real.pi * I * c μ) 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ (2 * Real.pi * I * c μ * h : ℂ)) (2 * Real.pi * I * c μ) 0 :=
      by simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (2 * Real.pi * I * c μ)
    simpa using h1.cexp
  have hlim2 : Tendsto (fun h ↦ mFourierCoeff (Q h) c) (𝓝[≠] 0)
      (𝓝 ((2 * Real.pi * I * c μ) * mFourierCoeff f c)) := by
    have hs := hexp.tendsto_slope_zero
    simp only [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hs
    refine (hs.mul_const (mFourierCoeff f c)).congr' (Eventually.of_forall fun h ↦ ?_)
    show _ = mFourierCoeff (Q h) c
    rw [hQcoeff, hchar]
    simp [Complex.real_smul]
  exact tendsto_nhds_unique hDCT hlim2

end UnitAddTorus
