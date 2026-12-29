/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexDomain
public import GibbsMeasure.Model.LatticeGauge.CoarsePlaquette
public import GibbsMeasure.Model.LatticeGauge.CovariantStep
public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder

/-!
# One step of the new average, holomorphic in the background and the field jointly, on a ball
uniform in the torus

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed
(the statements here are at the fields `e^{iY}` with `Y` small and complex, the holomorphic
extension of those backgrounds). Part (a) of the witness chain of D3 (the background bundle
`IsStepChartAt`, compiled in `LargeField/StepChartAt` with its witness
`isStepChartAt_stepNewAverageUnits`). T. Bałaban, CMP 98 (1985) 17, (63), (89), (105),
(121)–(122): the new average `S(V₀, V)_c = n(c₋)⁻¹ M(V)_c n(c₊)` of one step at the background
`V₀` (`stepNewAverageUnits`) reads the background only through the relative contour variables
`V(Γ) V₀(Γ)⁻¹`; the carrier's `analyticAt_coe_stepNewAverageUnits_of_analyticAt_localLog` keeps
the background fixed. Here both move.

* `analyticAt_coe_stepNewAverageUnits_pair`: for holomorphic families `G₀ p` (backgrounds) and
  `G p` (fields) in the units, `p ↦ S(G₀ p, G p)_c` is holomorphic at every point where `log` is
  holomorphic at the loops of the block average and at the relative contour variables.
* `analyticAt_stepNewAverageUnits_pairChart_zero`: the pair chart of D3 (a),
  `(Y, z) ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹)`, is holomorphic at the
  origin of the product, on every torus, for every choice of contours.
* `stepNewAverageUnits_estimates_of_links`: for a background and a field of units whose links are
  near `1`, the loops, the relative contour variables and `S(V₀, V)_c S(V₀, V₀)_c⁻¹` are near `1`
  at explicit rates.
* `exists_analyticOnNhd_norm_le_stepNewAverageUnits_pairChart`: WEAKER THAN THE PRINT IN THE
  CONSTANTS (the radius depends on the algebra through the ball of the local logarithm, a READING
  of "depend on d and L only", review RV117 B2): for a contour choice with at most `K` steps per
  contour there is `r > 0`, depending on `d`, `L`, `K` and `A`, such that on every torus and at
  every coarse link the pair chart is holomorphic on the ball of radius `r` of the product and
  bounded by `1` there.
* `exists_norm_fderiv_stepNewAverageUnits_pairChart_sub_le`: the Cauchy estimate in `Y` of the
  derivative in `z` at `0`, `≤ (8 / r²) ‖Y‖` for `‖Y‖ ≤ r / 4`, in the sup norm of `Y` on the whole
  torus (WEAKER than its localised form on the double block).

NOT reached: the localised form of the Cauchy estimate; the kernel bound (139) through the
covariance `stepNewAverageUnits_gaugeTransform` and part (c); D3 itself.
-/
@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
  (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- **The new average of one step is holomorphic in the background and the field jointly**
(CMP 98 (63), (89), (105) on complexified configurations): for holomorphic families `G₀ p` and
`G p` of fields in the units, `p ↦ S(G₀ p, G p)_c` is holomorphic at `p₀` where `log` is
holomorphic at every loop of the block average of `G p₀` at `c` and at every relative contour
variable `G p₀(Γ) G₀ p₀(Γ)⁻¹` read by the step. -/
theorem analyticAt_coe_stepNewAverageUnits_pair
    {G₀ G : P → LatticeLink (ι → ZMod (L * M)) ι → Aˣ} {p₀ : P}
    (hG₀ : ∀ l, AnalyticAt ℂ (fun p ↦ (G₀ p l : A)) p₀)
    (hG : ∀ l, AnalyticAt ℂ (fun p ↦ (G p l : A)) p₀) (c : LatticeLink (ι → ZMod M) ι)
    (hloops : ∀ t ∈ loopIndex L, AnalyticAt ℂ (localLog ℂ A)
      ((pathHolonomy (Pi.single · 1) (G p₀) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A))
    (hrel : ∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, AnalyticAt ℂ (localLog ℂ A)
      ((pathHolonomy (Pi.single · 1) (G p₀) (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) (G₀ p₀) (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A)) :
    AnalyticAt ℂ (fun p ↦ (stepNewAverageUnits F L M (G₀ p) (G p) c : A)) p₀ := by
  have hrel' (z : ι → ZMod M) : AnalyticAt ℂ (fun p ↦ relativeLogAverageUnits (Pi.single · 1) F L
      (G₀ p) (G p) (torusBlockCenter L M z)) p₀ := by
    simp only [relativeLogAverageUnits, contourAverage]
    refine Finset.analyticAt_fun_sum _ fun n hn ↦ AnalyticAt.fun_const_smul
      (Finset.analyticAt_fun_sum _ fun Γ hΓ ↦ AnalyticAt.fun_const_smul ?_)
    refine (hrel z n hn Γ hΓ).comp_of_eq ?_ rfl
    simp only [Units.val_mul]
    refine (analyticAt_coe_pathHolonomy_units _ hG _ _).mul ?_
    simp only [← Ring.inverse_unit]
    exact (analyticAt_inverse (𝕜 := ℂ) (pathHolonomy (Pi.single · 1) (G₀ p₀)
      (torusBlockCenter L M z) Γ)).comp_of_eq (analyticAt_coe_pathHolonomy_units _ hG₀ _ _) rfl
  have hM : AnalyticAt ℂ (fun p ↦ (unitBlockAverage (Pi.single · 1) L (G p)
      (torusBlockCenter L M c.site) c.dir : A)) p₀ := by
    simp only [unitBlockAverage, Units.val_mul, coe_expUnit]
    refine AnalyticAt.mul ?_ (analyticAt_coe_pathHolonomy_units _ hG _ _)
    refine AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _) ?_
    refine Finset.analyticAt_fun_sum _ fun t ht ↦ AnalyticAt.fun_const_smul ?_
    exact (hloops t ht).comp_of_eq (analyticAt_coe_pathHolonomy_units _ hG _ _) rfl
  simp only [stepNewAverageUnits, Units.val_mul, coe_expUnit]
  exact ((AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _) (hrel' _).neg).mul hM).mul
    (AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _) (hrel' _))

/-- **The step at the flat pair is `1`**: `S(1, 1)_c = 1` (the relative contour variables vanish
and every loop of the block average is `1`). -/
theorem stepNewAverageUnits_one_one (c : LatticeLink (ι → ZMod M) ι) :
    stepNewAverageUnits F L M (1 : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) 1 c = 1 := by
  simp only [stepNewAverageUnits, relativeLogAverageUnits_self, neg_zero, expUnit_zero,
    unitBlockAverage, pathHolonomy_one, Units.val_one, (localLog_spec ℂ A).2.1, smul_zero,
    Finset.sum_const_zero, mul_one]

section Zero

variable [NeZero L] [NeZero M]

/-- **The pair chart of D3 (a) is holomorphic at the origin of the product** (CMP 98 (63), (89),
(105), the step at a complex background `e^{iY}`): on every torus of side `L M`, the map
`(Y, z) ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹)` of complex link fields is
holomorphic at `(0, 0)`, for every choice of contours. The radius of holomorphy is not
controlled here; for a contour choice with contours of bounded length, a radius uniform in the
torus with the bound `1` is `exists_analyticOnNhd_norm_le_stepNewAverageUnits_pairChart`, and the
Cauchy estimate in `Y` is `exists_norm_fderiv_stepNewAverageUnits_pairChart_sub_le`. -/
theorem analyticAt_stepNewAverageUnits_pairChart_zero (c : LatticeLink (ι → ZMod M) ι) :
    AnalyticAt ℂ (fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A) ↦
      -(I • localLog ℂ A ((stepNewAverageUnits F L M (expField Yz.1)
        (expField Yz.2 * expField Yz.1) c *
        (stepNewAverageUnits F L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) : A))) 0 := by
  have h1 : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, AnalyticAt ℂ
      (fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A) ↦ (expField Yz.1 l : A)) 0 := fun l ↦ by
    simp only [coe_expField]
    exact (exp_analytic (𝕂 := ℂ) _).comp
      ((analyticAt_apply_link l _).comp analyticAt_fst).fun_const_smul
  have h2 : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, AnalyticAt ℂ
      (fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A) ↦ ((expField Yz.2 * expField Yz.1) l : A)) 0 :=
    fun l ↦ by
      simp only [Pi.mul_apply, Units.val_mul, coe_expField]
      exact ((exp_analytic (𝕂 := ℂ) _).comp
        ((analyticAt_apply_link l _).comp analyticAt_snd).fun_const_smul).mul
        ((exp_analytic (𝕂 := ℂ) _).comp
          ((analyticAt_apply_link l _).comp analyticAt_fst).fun_const_smul)
  have hz₁ : expField ((0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A)).1) = 1 := by
    rw [Prod.fst_zero, expField_zero]
  have hz₂ : expField ((0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A)).2) *
      expField ((0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A)).1) = 1 := by
    rw [Prod.fst_zero, Prod.snd_zero, expField_zero, mul_one]
  have hlog : AnalyticAt ℂ (localLog ℂ A) 1 := (localLog_spec ℂ A).1
  have hS₁ := analyticAt_coe_stepNewAverageUnits_pair F L M
    (G₀ := fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A) ↦ expField Yz.1)
    (G := fun Yz ↦ expField Yz.2 * expField Yz.1) h1 h2 c
    (fun t _ ↦ by simpa only [hz₂, pathHolonomy_one, Units.val_one] using hlog)
    (fun z n _ Γ _ ↦ by
      simpa only [Prod.fst_zero, Prod.snd_zero, expField_zero, mul_one, pathHolonomy_one, inv_one,
        Units.val_one] using hlog)
  have hS₂ := analyticAt_coe_stepNewAverageUnits_pair F L M
    (G₀ := fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A) ↦ expField Yz.1)
    (G := fun Yz ↦ expField Yz.1) h1 h1 c
    (fun t _ ↦ by simpa only [hz₁, pathHolonomy_one, Units.val_one] using hlog)
    (fun z n _ Γ _ ↦ by
      simpa only [hz₁, pathHolonomy_one, inv_one, mul_one, Units.val_one] using hlog)
  have hval : ((stepNewAverageUnits F L M (expField ((0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A)).1))
        (expField (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
          (LatticeLink (ι → ZMod (L * M)) ι → A)).2 *
          expField (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
            (LatticeLink (ι → ZMod (L * M)) ι → A)).1) c *
      (stepNewAverageUnits F L M (expField (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A)).1)
        (expField (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
          (LatticeLink (ι → ZMod (L * M)) ι → A)).1) c)⁻¹ : Aˣ) : A) = 1 := by
    rw [hz₂, hz₁, stepNewAverageUnits_one_one, inv_one, mul_one, Units.val_one]
  have hprod : AnalyticAt ℂ (fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A) ↦ ((stepNewAverageUnits F L M (expField Yz.1)
        (expField Yz.2 * expField Yz.1) c *
        (stepNewAverageUnits F L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) : A)) 0 := by
    simp only [Units.val_mul, ← Ring.inverse_unit]
    exact hS₁.mul ((analyticAt_inverse (𝕜 := ℂ) _).comp_of_eq hS₂ rfl)
  exact (hlog.comp_of_eq hprod hval).fun_const_smul.neg

end Zero

/-! ### A radius and a bound uniform in the torus -/

section Uniform

variable [NeZero L]

omit [Fintype ι] [LinearOrder ι] in
/-- **The links of `exp (i Y)` and `exp (i z) exp (i Y)` stay near `1`**: if every link of `Y`
and of `z` has norm at most `r`, the links of `exp (i Y)` and of `exp (i z) exp (i Y)`, and their
inverses, are within `e^r e^r - 1` of `1`. -/
theorem norm_coe_expField_pair_sub_one_le {X : Type*} {Y z : LatticeLink X ι → A} {r : ℝ}
    (hY : ∀ l, ‖Y l‖ ≤ r) (hz : ∀ l, ‖z l‖ ≤ r) (l : LatticeLink X ι) :
    (‖(expField Y l : A) - 1‖ ≤ Real.exp r * Real.exp r - 1 ∧
      ‖(↑(expField Y l)⁻¹ : A) - 1‖ ≤ Real.exp r * Real.exp r - 1) ∧
    (‖((expField z * expField Y) l : A) - 1‖ ≤ Real.exp r * Real.exp r - 1 ∧
      ‖(↑((expField z * expField Y) l)⁻¹ : A) - 1‖ ≤ Real.exp r * Real.exp r - 1) := by
  have hY₁ : ∀ l, ‖(expField Y l : A) - 1‖ ≤ Real.exp r - 1 ∧
      ‖(↑(expField Y l)⁻¹ : A) - 1‖ ≤ Real.exp r - 1 := fun l ↦ by
    have h := norm_coe_expField_mul_sub_one_le (W := 1) (δ := 0) (fun _ ↦ by simp) hY l
    simpa using h
  have hr : Real.exp r - 1 ≤ Real.exp r * Real.exp r - 1 := by
    have h1 : 1 ≤ Real.exp r := Real.one_le_exp ((norm_nonneg _).trans (hY l))
    nlinarith
  have hzY := norm_coe_expField_mul_sub_one_le hY₁ hz l
  have he : Real.exp r * (1 + (Real.exp r - 1)) - 1 = Real.exp r * Real.exp r - 1 := by ring
  rw [he] at hzY
  exact ⟨⟨(hY₁ l).1.trans hr, (hY₁ l).2.trans hr⟩, hzY⟩

omit [Fintype ι] [LinearOrder ι] in
/-- **A transport of bounded length stays near `1`**: if the links of `W` and their inverses are
within `δ ≥ 0` of `1`, the transport along a word of length at most `D` and its inverse are within
`(1 + δ)^D - 1` of `1`. -/
theorem norm_coe_pathHolonomy_units_sub_one_le_of_length_le {X : Type*} [AddCommGroup X]
    (e : ι → X) (W : LatticeLink X ι → Aˣ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ l, ‖(W l : A) - 1‖ ≤ δ ∧ ‖(↑(W l)⁻¹ : A) - 1‖ ≤ δ) (x : X) {w : List (ι × Bool)}
    {D : ℕ} (hw : w.length ≤ D) :
    ‖((pathHolonomy e W x w : Aˣ) : A) - 1‖ ≤ (1 + δ) ^ D - 1 ∧
      ‖(↑(pathHolonomy e W x w)⁻¹ : A) - 1‖ ≤ (1 + δ) ^ D - 1 := by
  have h := norm_coe_pathHolonomy_units_sub_one_le e W hW x w
  have hm : (1 + δ) ^ w.length - 1 ≤ (1 + δ) ^ D - 1 :=
    sub_le_sub_right (pow_le_pow_right₀ (by linarith) hw) 1
  exact ⟨h.1.trans hm, h.2.trans hm⟩

/-- **The loop average of the block average is bounded by its terms**: the weights of the loops
are positive with sum `1` (`sum_loopWeight`). -/
theorem norm_sum_loopWeight_smul_le {f : (Σ _ : ι → ℤ, List (ι × Bool) ×
    List (ι × Bool)) → A} {B : ℝ} (h : ∀ t ∈ loopIndex (ι := ι) L, ‖f t‖ ≤ B) :
    ‖∑ t ∈ loopIndex (ι := ι) L, (loopWeight L t : ℂ) • f t‖ ≤ B := by
  have hL : 0 < L := NeZero.pos L
  refine (norm_sum_le _ _).trans ?_
  have hle : ∀ t ∈ loopIndex (ι := ι) L, ‖(loopWeight L t : ℂ) • f t‖ ≤ loopWeight L t * B :=
    fun t ht ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (loopWeight_pos hL t).le]
      exact mul_le_mul_of_nonneg_left (h t ht) (loopWeight_pos hL t).le
  refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_loopWeight hL, one_mul]

omit [Fintype ι] [LinearOrder ι] in
/-- **Six factors near `1`** (the shape of `S(V₀, V)_c S(V₀, V₀)_c⁻¹`): if four factors are within
`s` and two within `t` of `1`, the product `x₁ (x₂ x₃) x₄ (x₅ x₆)` is within
`(1 + s)^4 (1 + t)^2 - 1` of `1`. -/
theorem norm_stepFactors_sub_one_le {x₁ x₂ x₃ x₄ x₅ x₆ : A} {s t : ℝ} (h₁ : ‖x₁ - 1‖ ≤ s)
    (h₂ : ‖x₂ - 1‖ ≤ s) (h₃ : ‖x₃ - 1‖ ≤ t) (h₄ : ‖x₄ - 1‖ ≤ s) (h₅ : ‖x₅ - 1‖ ≤ t)
    (h₆ : ‖x₆ - 1‖ ≤ s) :
    ‖x₁ * (x₂ * x₃) * x₄ * (x₅ * x₆) - 1‖ ≤ (1 + s) ^ 4 * (1 + t) ^ 2 - 1 := by
  have k₂₃ := norm_mul_sub_one_le_mul_one_add h₂ h₃
  have k₁ := norm_mul_sub_one_le_mul_one_add h₁ k₂₃
  have k₄ := norm_mul_sub_one_le_mul_one_add k₁ h₄
  have k₅₆ := norm_mul_sub_one_le_mul_one_add h₅ h₆
  exact (norm_mul_sub_one_le_mul_one_add k₄ k₅₆).trans (le_of_eq (by ring))

/-- **The step at a nearby pair stays near `1`, with its loops and contour variables** (CMP 98
(63), (89), (105) on complexified configurations). AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`,
`Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed — here the background `V₀` is any field of units near `1`. Let `log`
satisfy `‖log a‖ ≤ (2 / ρ) ‖a - 1‖` on `‖a - 1‖ < ρ`, let the contours of `F` have at most `K`
steps, and let the links of `V₀` and `V` and their inverses be within `δ ≥ 0` of `1`, with
`ε = (1 + δ)^D - 1`, `D = 2 (d + 1) L + 2 K + L`, and `e^{8 ε / ρ} (1 + ε)² - 1 < ρ / 2`. Then the
loops of the block averages of `V` and `V₀` at `c` and every relative contour variable
`V(Γ) V₀(Γ)⁻¹` are within `ρ` of `1`, and `S(V₀, V)_c S(V₀, V₀)_c⁻¹` is within `ρ / 2` of `1`. -/
theorem stepNewAverageUnits_estimates_of_links (hF : IsContourChoice F) {K : ℕ}
    (hK : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ K) {ρ : ℝ} (hρ : 0 < ρ)
    (hlog : ∀ a : A, ‖a - 1‖ < ρ → ‖localLog ℂ A a‖ ≤ 2 / ρ * ‖a - 1‖)
    {V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hV₀ : ∀ l, ‖(V₀ l : A) - 1‖ ≤ δ ∧ ‖(↑(V₀ l)⁻¹ : A) - 1‖ ≤ δ)
    (hV : ∀ l, ‖(V l : A) - 1‖ ≤ δ ∧ ‖(↑(V l)⁻¹ : A) - 1‖ ≤ δ)
    (hf : Real.exp (2 / ρ * ((1 + δ) ^ (2 * (Fintype.card ι + 1) * L + 2 * K + L) - 1)) ^ 4 *
      (1 + ((1 + δ) ^ (2 * (Fintype.card ι + 1) * L + 2 * K + L) - 1)) ^ 2 - 1 < ρ / 2)
    (c : LatticeLink (ι → ZMod M) ι) :
    (∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ) ∧
    (∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ) ∧
    (∀ (z : ι → ZMod M), ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ) ∧
    ‖((stepNewAverageUnits F L M V₀ V c * (stepNewAverageUnits F L M V₀ V₀ c)⁻¹ : Aˣ) : A) -
      1‖ < ρ / 2 := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2 * (Fintype.card ι + 1) * L + 2 * K + L := ⟨_, rfl⟩
  rw [← hD] at hf
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 + δ) ^ D - 1 := ⟨_, rfl⟩
  rw [← hε] at hf
  have h1δ : 1 ≤ 1 + δ := by linarith
  have hε0 : 0 ≤ ε := by rw [hε, sub_nonneg]; exact one_le_pow₀ h1δ
  have hεf : ε < ρ / 2 := by
    have hE : 1 ≤ Real.exp (2 / ρ * ε) ^ 4 := one_le_pow₀ (Real.one_le_exp (by positivity))
    have h2 : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
    have h3 : (1 + ε) ^ 2 ≤ Real.exp (2 / ρ * ε) ^ 4 * (1 + ε) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hE
    linarith
  have hερ : ε < ρ := hεf.trans (half_lt_self hρ)
  have hlen : ∀ (W : LatticeLink (ι → ZMod (L * M)) ι → Aˣ),
      (∀ l, ‖(W l : A) - 1‖ ≤ δ ∧ ‖(↑(W l)⁻¹ : A) - 1‖ ≤ δ) → ∀ x w,
      w.length ≤ D → ‖((pathHolonomy (Pi.single · 1) W x w : Aˣ) : A) - 1‖ ≤ ε ∧
        ‖(↑(pathHolonomy (Pi.single · 1) W x w)⁻¹ : A) - 1‖ ≤ ε := fun W hW x w hw ↦ by
    rw [hε]
    exact norm_coe_pathHolonomy_units_sub_one_le_of_length_le _ W hδ hW x hw
  have hloopD : ∀ t ∈ loopIndex (ι := ι) L, (blockLoopWord L c.dir t.2.1 t.2.2).length ≤ D :=
    fun t ht ↦ (length_blockLoopWord_le_of_mem ht c.dir).trans (by omega)
  have hloop : ∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) V
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ ≤ ε :=
    fun t ht ↦ (hlen V hV _ _ (hloopD t ht)).1
  have hloop₀ : ∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) V₀
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ ≤ ε :=
    fun t ht ↦ (hlen V₀ hV₀ _ _ (hloopD t ht)).1
  have hrel : ∀ (z : ι → ZMod M), ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A) - 1‖ ≤ ε :=
    fun z n hn Γ hΓ ↦ by
      have hK' := norm_coe_pathHolonomy_units_sub_one_le_of_length_le (Pi.single · 1) V hδ hV
        (torusBlockCenter L M z) (hK n hn Γ hΓ)
      have hK₀ := norm_coe_pathHolonomy_units_sub_one_le_of_length_le (Pi.single · 1) V₀ hδ hV₀
        (torusBlockCenter L M z) (hK n hn Γ hΓ)
      rw [Units.val_mul, hε]
      refine (norm_mul_sub_one_le_mul_one_add hK'.1 hK₀.2).trans ?_
      refine le_of_eq_of_le (by ring : (1 + ((1 + δ) ^ K - 1)) * (1 + ((1 + δ) ^ K - 1)) - 1 =
        (1 + δ) ^ (K + K) - 1) (sub_le_sub_right (pow_le_pow_right₀ h1δ (by omega)) 1)
  have hst := hlen V hV (torusBlockCenter L M c.site) (List.replicate L (c.dir, true))
    (by rw [List.length_replicate]; omega)
  have hst₀ := hlen V₀ hV₀ (torusBlockCenter L M c.site) (List.replicate L (c.dir, true))
    (by rw [List.length_replicate]; omega)
  refine ⟨fun t ht ↦ (hloop t ht).trans_lt hερ, fun t ht ↦ (hloop₀ t ht).trans_lt hερ,
    fun z n hn Γ hΓ ↦ (hrel z n hn Γ hΓ).trans_lt hερ, lt_of_le_of_lt ?_ hf⟩
  have hlogb : ∀ a : A, ‖a - 1‖ ≤ ε → ‖localLog ℂ A a‖ ≤ 2 / ρ * ε := fun a ha ↦
    (hlog a (ha.trans_lt hερ)).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have hexp : ∀ a : A, ‖a‖ ≤ 2 / ρ * ε →
      ‖NormedSpace.exp a - 1‖ ≤ Real.exp (2 / ρ * ε) - 1 := fun a ha ↦
    (NormedSpace.norm_exp_sub_one_le a).trans (sub_le_sub_right (Real.exp_le_exp.2 ha) 1)
  have hrelavg : ∀ z : ι → ZMod M, ‖relativeLogAverageUnits (Pi.single · 1) F L V₀ V
      (torusBlockCenter L M z)‖ ≤ 2 / ρ * ε := fun z ↦
    norm_contourAverage_le hF fun n hn Γ hΓ ↦ hlogb _ (hrel z n hn Γ hΓ)
  have hs := norm_sum_loopWeight_smul_le (L := L) fun t ht ↦ hlogb _ (hloop t ht)
  have hs₀ := norm_sum_loopWeight_smul_le (L := L) fun t ht ↦ hlogb _ (hloop₀ t ht)
  have hS₂ : stepNewAverageUnits F L M V₀ V₀ c =
      unitBlockAverage (Pi.single · 1) L V₀ (torusBlockCenter L M c.site) c.dir := by
    simp only [stepNewAverageUnits, relativeLogAverageUnits_self, neg_zero, expUnit_zero,
      one_mul, mul_one]
  rw [hS₂]
  simp only [stepNewAverageUnits, unitBlockAverage, mul_inv_rev, Units.val_mul, coe_expUnit,
    coe_expUnit_inv]
  refine (norm_stepFactors_sub_one_le (hexp _ (by rw [norm_neg]; exact hrelavg _)) (hexp _ hs)
    hst.1 (hexp _ (hrelavg _)) hst₀.2 (hexp _ (by rw [norm_neg]; exact hs₀))).trans
      (le_of_eq ?_)
  ring

variable (A) in
/-- **The pair chart of D3 (a) on a ball of radius uniform in the torus, bounded by `1`** (CMP 98
(63), (89), (105), (121)–(122): the function `Q(V₀, A)` with `V₀ = e^{iY}`, `V₁ = e^{iz}`, read on
COMPLEX `Y` and `z`; the uniform radius and the bound of the D3 witness, r36 list item 2). AT
LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds
are all `V₀` with the plaquette bound (109); the regular-background form is owed — the backgrounds
here are the fields `e^{iY}` with `Y` small (complex), not the regular backgrounds of the print.
WEAKER THAN THE PRINT IN THE CONSTANTS: the radius `r` depends on `d`, `L`, the length bound `K` of
the contours and on the algebra `A` (through the ball of the local logarithm,
`exists_ball_localLog`: a READING of "depend on d and L only", as in review RV117 B2). For a contour
choice `F` whose contours have at most `K` steps there is `r > 0` such that on every torus of side
`L M` and at every coarse link `c`, the map
`(Y, z) ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹)` of pairs of complex link fields
is holomorphic on the ball of radius `r` of the product and bounded by `1` there. The Cauchy
estimate in `Y` is `exists_norm_fderiv_stepNewAverageUnits_pairChart_sub_le`; the kernel bound (139)
is NOT reached. -/
theorem exists_analyticOnNhd_norm_le_stepNewAverageUnits_pairChart
    (hF : IsContourChoice F) {K : ℕ} (hK : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ K) :
    ∃ r > 0, ∀ (M : ℕ) [NeZero M] (c : LatticeLink (ι → ZMod M) ι),
      AnalyticOnNhd ℂ (fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
          (LatticeLink (ι → ZMod (L * M)) ι → A) ↦
        -(I • localLog ℂ A ((stepNewAverageUnits F L M (expField Yz.1)
          (expField Yz.2 * expField Yz.1) c *
          (stepNewAverageUnits F L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) : A)))
        (Metric.ball 0 r) ∧
      ∀ Yz ∈ Metric.ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
          (LatticeLink (ι → ZMod (L * M)) ι → A)) r,
        ‖-(I • localLog ℂ A ((stepNewAverageUnits F L M (expField Yz.1)
          (expField Yz.2 * expField Yz.1) c *
          (stepNewAverageUnits F L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) : A))‖ ≤ 1 := by
  obtain ⟨ρ, hρ, han, hlog⟩ := exists_ball_localLog A
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2 * (Fintype.card ι + 1) * L + 2 * K + L := ⟨_, rfl⟩
  obtain ⟨r, hr, hfr⟩ := exists_pos_lt_of_continuous
    (f := fun r : ℝ ↦ Real.exp (2 / ρ * ((1 + (Real.exp r * Real.exp r - 1)) ^ D - 1)) ^ 4 *
      (1 + ((1 + (Real.exp r * Real.exp r - 1)) ^ D - 1)) ^ 2 - 1)
    (by fun_prop) (by simp) (half_pos hρ)
  refine ⟨r, hr, fun M _ c ↦ ?_⟩
  have key : ∀ Yz ∈ Metric.ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A)) r,
      (∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) (expField Yz.2 * expField Yz.1)
        (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ) ∧
      (∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) (expField Yz.1)
        (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ) ∧
      (∀ (z : ι → ZMod M), ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((pathHolonomy (Pi.single · 1) (expField Yz.2 * expField Yz.1) (torusBlockCenter L M z)
          Γ * (pathHolonomy (Pi.single · 1) (expField Yz.1) (torusBlockCenter L M z) Γ)⁻¹ :
            Aˣ) : A) - 1‖ < ρ) ∧
      ‖((stepNewAverageUnits F L M (expField Yz.1) (expField Yz.2 * expField Yz.1) c *
        (stepNewAverageUnits F L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) : A) - 1‖ <
          ρ / 2 := fun Yz hYz ↦ by
    have hYz' : ‖Yz‖ < r := mem_ball_zero_iff.1 hYz
    have hY : ∀ l, ‖Yz.1 l‖ ≤ r := fun l ↦
      ((norm_le_pi_norm Yz.1 l).trans (norm_fst_le Yz)).trans hYz'.le
    have hz : ∀ l, ‖Yz.2 l‖ ≤ r := fun l ↦
      ((norm_le_pi_norm Yz.2 l).trans (norm_snd_le Yz)).trans hYz'.le
    have hδ : 0 ≤ Real.exp r * Real.exp r - 1 := by
      have h1 : 1 ≤ Real.exp r := Real.one_le_exp hr.le
      nlinarith
    have hlinks := norm_coe_expField_pair_sub_one_le hY hz
    exact stepNewAverageUnits_estimates_of_links F L M hF hK hρ (fun a ha ↦ (hlog a ha).2) hδ
      (fun l ↦ (hlinks l).1) (fun l ↦ (hlinks l).2) (by rw [← hD]; exact hfr) c
  refine ⟨fun Yz hYz ↦ ?_, fun Yz hYz ↦ ?_⟩
  · obtain ⟨hloop, hloop₀, hrel, hx⟩ := key Yz hYz
    have h1 : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, AnalyticAt ℂ
        (fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
          (LatticeLink (ι → ZMod (L * M)) ι → A) ↦ (expField Yz.1 l : A)) Yz := fun l ↦ by
      simp only [coe_expField]
      exact (exp_analytic (𝕂 := ℂ) _).comp
        ((analyticAt_apply_link l _).comp analyticAt_fst).fun_const_smul
    have h2 : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, AnalyticAt ℂ
        (fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
          (LatticeLink (ι → ZMod (L * M)) ι → A) ↦ ((expField Yz.2 * expField Yz.1) l : A))
          Yz := fun l ↦ by
      simp only [Pi.mul_apply, Units.val_mul, coe_expField]
      exact ((exp_analytic (𝕂 := ℂ) _).comp
        ((analyticAt_apply_link l _).comp analyticAt_snd).fun_const_smul).mul
        ((exp_analytic (𝕂 := ℂ) _).comp
          ((analyticAt_apply_link l _).comp analyticAt_fst).fun_const_smul)
    have hball : ∀ a : A, ‖a - 1‖ < ρ → AnalyticAt ℂ (localLog ℂ A) a := fun a ha ↦
      han a (by rw [Metric.mem_ball, dist_eq_norm]; exact ha)
    have hS₁ := analyticAt_coe_stepNewAverageUnits_pair F L M
      (G₀ := fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A) ↦ expField Yz.1)
      (G := fun Yz ↦ expField Yz.2 * expField Yz.1) h1 h2 c
      (fun t ht ↦ hball _ (hloop t ht)) (fun z n hn Γ hΓ ↦ hball _ (hrel z n hn Γ hΓ))
    have hS₂ := analyticAt_coe_stepNewAverageUnits_pair F L M
      (G₀ := fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A) ↦ expField Yz.1)
      (G := fun Yz ↦ expField Yz.1) h1 h1 c (fun t ht ↦ hball _ (hloop₀ t ht))
      (fun z n _ Γ _ ↦ by
        rw [mul_inv_cancel, Units.val_one]
        exact (localLog_spec ℂ A).1)
    have hprod : AnalyticAt ℂ (fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A) ↦ ((stepNewAverageUnits F L M (expField Yz.1)
          (expField Yz.2 * expField Yz.1) c *
          (stepNewAverageUnits F L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) : A)) Yz := by
      simp only [Units.val_mul, ← Ring.inverse_unit]
      exact hS₁.mul ((analyticAt_inverse (𝕜 := ℂ) _).comp_of_eq hS₂ rfl)
    exact ((hball _ (hx.trans (half_lt_self hρ))).comp_of_eq hprod rfl).fun_const_smul.neg
  · obtain ⟨-, -, -, hx⟩ := key Yz hYz
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    refine ((hlog _ (hx.trans (half_lt_self hρ))).2).trans ?_
    calc 2 / ρ * ‖((stepNewAverageUnits F L M (expField Yz.1) (expField Yz.2 * expField Yz.1) c *
          (stepNewAverageUnits F L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) : A) - 1‖ ≤
        2 / ρ * (ρ / 2) := mul_le_mul_of_nonneg_left hx.le (by positivity)
      _ = 1 := by
        rw [div_mul_div_comm, mul_comm 2 ρ, div_self (by positivity)]

variable (A) in
/-- **Witness: the pair chart of the (0.4) step** (`contourFamily`, the contours of CMP 98 (78) and
CMP 109 (0.4), at most `d L` steps each). AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y`
Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed. The hypotheses of
`exists_analyticOnNhd_norm_le_stepNewAverageUnits_pairChart` hold, so its radius `r > 0` exists for
the step of the print's contours. -/
theorem exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart :
    ∃ r > 0, ∀ (M : ℕ) [NeZero M] (c : LatticeLink (ι → ZMod M) ι),
      AnalyticOnNhd ℂ (fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
          (LatticeLink (ι → ZMod (L * M)) ι → A) ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Yz.1)
          (expField Yz.2 * expField Yz.1) c *
          (stepNewAverageUnits contourFamily L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) :
            A)))
        (Metric.ball 0 r) ∧
      ∀ Yz ∈ Metric.ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
          (LatticeLink (ι → ZMod (L * M)) ι → A)) r,
        ‖-(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Yz.1)
          (expField Yz.2 * expField Yz.1) c *
          (stepNewAverageUnits contourFamily L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) :
            A))‖ ≤ 1 :=
  exists_analyticOnNhd_norm_le_stepNewAverageUnits_pairChart A contourFamily L
    isContourChoice_contourFamily fun _ hn _ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hn hΓ

variable (A) in
/-- **The Cauchy estimate in the background of the linear part of the pair chart** (the Cauchy step
of D3 (a) toward the kernel bound (139)–(140) of CMP 98 §D: the linear part at the background
`e^{iY}` differs from the flat one by `O(‖Y‖)`). AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`,
`Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed. WEAKER THAN THE r36 LIST ITEM AND THE PRINT: the bound is in the
sup norm of `Y` on the WHOLE torus, not in its restriction to the double block of `c` (the localised
form needs the locality of the step in both arguments), the derivative is measured in the operator
norm for the sup norm of `w` (not as `∑_{db} ‖w‖`), and the constant `8 / r²` depends on `A` through
the radius `r` of `exists_analyticOnNhd_norm_le_stepNewAverageUnits_pairChart` (a READING of "depend
on d and L only", review RV117 B2). For a contour choice with at most `K` steps per contour there is
`r > 0` such that on every torus, at every coarse link `c` and for `‖Y‖ ≤ r / 4`, the derivatives at
`z = 0` of `z ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹)` at `Y` and at `0` differ
by at most `(8 / r²) ‖Y‖`. -/
theorem exists_norm_fderiv_stepNewAverageUnits_pairChart_sub_le (hF : IsContourChoice F) {K : ℕ}
    (hK : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ K) :
    ∃ r > 0, ∀ (M : ℕ) [NeZero M] (c : LatticeLink (ι → ZMod M) ι)
      (Y : LatticeLink (ι → ZMod (L * M)) ι → A), ‖Y‖ ≤ r / 4 →
      ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits F L M (expField Y) (expField z * expField Y) c *
            (stepNewAverageUnits F L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A))) 0 -
        fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits F L M (expField 0) (expField z * expField 0) c *
            (stepNewAverageUnits F L M (expField 0) (expField 0) c)⁻¹ : Aˣ) : A))) 0‖ ≤
        8 / r ^ 2 * ‖Y‖ := by
  obtain ⟨r, hr, H⟩ := exists_analyticOnNhd_norm_le_stepNewAverageUnits_pairChart A F L hF hK
  refine ⟨r, hr, fun M _ c Y hY ↦ ?_⟩
  obtain ⟨hf, hb⟩ := H M c
  have hcomp : ∀ Y' : LatticeLink (ι → ZMod (L * M)) ι → A, ‖Y'‖ ≤ r / 4 →
      fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((stepNewAverageUnits F L M (expField Y') (expField z * expField Y') c *
          (stepNewAverageUnits F L M (expField Y') (expField Y') c)⁻¹ : Aˣ) : A))) 0 =
      (fderiv ℂ (fun Yz : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
          (LatticeLink (ι → ZMod (L * M)) ι → A) ↦
        -(I • localLog ℂ A ((stepNewAverageUnits F L M (expField Yz.1)
          (expField Yz.2 * expField Yz.1) c *
          (stepNewAverageUnits F L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) : A))) (Y', 0)).comp
        (ContinuousLinearMap.inr ℂ _ _) := fun Y' hY' ↦ by
    have hmem : (Y', (0 : LatticeLink (ι → ZMod (L * M)) ι → A)) ∈ Metric.ball 0 r := by
      rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      linarith
    exact ((hf _ hmem).differentiableAt.hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right Y' 0)).fderiv
  have h0 : ‖(0 : LatticeLink (ι → ZMod (L * M)) ι → A)‖ ≤ r / 4 := by
    rw [norm_zero]
    positivity
  rw [hcomp Y hY, hcomp 0 h0, ← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hC := norm_fderiv_sub_fderiv_le_of_ball_zero hr hf hb
    (x := (Y, (0 : LatticeLink (ι → ZMod (L * M)) ι → A)))
    (y := ((0 : LatticeLink (ι → ZMod (L * M)) ι → A), (0 : LatticeLink (ι → ZMod (L * M)) ι → A)))
    (by rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]; exact hY)
    (by rw [Prod.norm_mk, norm_zero, max_self]; positivity)
  have hn : ‖((Y, (0 : LatticeLink (ι → ZMod (L * M)) ι → A)) -
      ((0 : LatticeLink (ι → ZMod (L * M)) ι → A), (0 : LatticeLink (ι → ZMod (L * M)) ι → A)) :
        (LatticeLink (ι → ZMod (L * M)) ι → A) × (LatticeLink (ι → ZMod (L * M)) ι → A))‖ =
      ‖Y‖ := by
    rw [Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  rw [hn, mul_one] at hC
  have hinr := ContinuousLinearMap.norm_inr_le_one ℂ (LatticeLink (ι → ZMod (L * M)) ι → A)
    (LatticeLink (ι → ZMod (L * M)) ι → A)
  calc _ ≤ ‖_‖ * 1 := mul_le_mul_of_nonneg_left hinr (norm_nonneg _)
    _ ≤ 8 / r ^ 2 * ‖Y‖ := by rw [mul_one]; exact hC

end Uniform

end LatticeGauge
