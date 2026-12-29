/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.PositiveDefiniteKernel
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Reflection positivity from a positive semidefinite weight

On `X₀ × X × X` with `ν₀ ⊗ ν ⊗ ν` reweighted by `ρ (x₀, x, y)`, positive semidefinite as a kernel
in `(x, y)` for each `x₀`, the reflection `θ (x₀, x, y) = (x₀, y, x)` satisfies
`0 ≤ ∫ conj (F ∘ θ) * F` (in `ComplexOrder`: real part nonnegative, imaginary part zero) for every
observable `F` of `(x₀, x)`. This is the mechanism of Osterwalder–Seiler link reflection
positivity and of diagonal reflection positivity for Wilson's lattice gauge theory: `x₀` collects
the variables fixed by the reflection, `x` and `y` the two halves; a plaquette cut by the
reflection plane contributes `exp (β * re tr (g₊ * star g₋))`
(`Matrix.posSemidef_exp_mul_re_sum_mul_conj`), the plaquettes of the halves a Schur factor
`w (x₀, x) * w (x₀, y)` (`Matrix.posSemidef_vecMulVec_self_star'`).

The core is `MeasureTheory.integral_conj_mul_mul_nonneg_of_posSemidef`: a positive semidefinite
kernel defines a positive integral operator. Sampling `n` independent points turns the finite
Gram inequality into `n² I + n (D - I) ≥ 0`, with `I` the double integral and `D` its diagonal;
divide by `n²` and let `n → ∞`. Fubini over `x₀` gives
`integral_prod_conj_mul_mul_nonneg_of_posSemidef`; truncation and dominated convergence give
`integral_withDensity_conj_swap_mul_nonneg_of_posSemidef`, the shape of
`Measure.IsReflectionPositive` (mrdouglasny/reflection-positivity) with complex observables.
-/

public section

open scoped ComplexOrder ComplexConjugate ENNReal NNReal
open Filter Topology ProbabilityTheory

namespace MeasureTheory

variable {X₀ X 𝕜 : Type*} [MeasurableSpace X₀] [MeasurableSpace X] [RCLike 𝕜]

/-- The sampling step of `integral_conj_mul_mul_nonneg_of_posSemidef`: for `n` independent
`ν`-points (the first `n` coordinates of `Measure.infinitePi`) the finite Gram inequality
integrates to `n² I + n (D - I) ≥ 0`. -/
theorem integral_conj_mul_mul_nonneg_of_posSemidef_of_isProbabilityMeasure {ν : Measure X}
    [IsProbabilityMeasure ν] {K : Matrix X X 𝕜} (hK : K.PosSemidef) {f : X → 𝕜}
    (hg : Integrable (fun p : X × X ↦ conj (f p.2) * f p.1 * K p.1 p.2) (ν.prod ν))
    (hd : Integrable (fun x ↦ conj (f x) * f x * K x x) ν) :
    0 ≤ ∫ p, conj (f p.2) * f p.1 * K p.1 p.2 ∂ν.prod ν := by
  set g : X × X → 𝕜 := fun p ↦ conj (f p.2) * f p.1 * K p.1 p.2
  set I := ∫ p, g p ∂ν.prod ν
  set D := ∫ x, g (x, x) ∂ν
  set P := Measure.infinitePi fun _ : ℕ ↦ ν
  have he (i : ℕ) : MeasurePreserving (fun v : ℕ → X ↦ v i) P ν :=
    measurePreserving_eval_infinitePi _ i
  have hp {i j : ℕ} (hij : i ≠ j) :
      MeasurePreserving (fun v : ℕ → X ↦ (v i, v j)) P (ν.prod ν) :=
    ⟨by fun_prop, Measure.infinitePi_map_eval_prod hij⟩
  have hint (i j : ℕ) : Integrable (fun v : ℕ → X ↦ g (v i, v j)) P := by
    obtain rfl | hij := eq_or_ne i j
    · exact (he i).integrable_comp_of_integrable hd
    · exact (hp hij).integrable_comp_of_integrable hg
  have hval (i j : ℕ) : ∫ v, g (v i, v j) ∂P = I + if i = j then D - I else 0 := by
    split_ifs with hij
    · subst hij
      rw [add_sub_cancel]
      exact (integral_map (f := fun x ↦ g (x, x)) (he i).aemeasurable
        (by rw [(he i).map_eq]; exact hd.aestronglyMeasurable)).symm.trans
        (by rw [(he i).map_eq])
    · rw [add_zero]
      exact (integral_map (f := g) (hp hij).aemeasurable
        (by rw [(hp hij).map_eq]; exact hg.aestronglyMeasurable)).symm.trans
        (by rw [(hp hij).map_eq])
  have hpt (n : ℕ) (v : ℕ → X) : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, g (v i, v j) := by
    have h := (hK.submatrix fun i : Fin n ↦ v i).transpose.dotProduct_mulVec_nonneg
      fun i ↦ f (v i)
    rw [Finset.sum_comm]
    simpa [g, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
      using h
  have hS (n : ℕ) : 0 ≤ n • (n • I + (D - I)) := by
    have h := integral_nonneg (μ := P) (hpt n)
    rw [integral_finsetSum _ fun (i : Fin n) _ ↦ integrable_finsetSum _ fun (j : Fin n) _ ↦
      hint i j] at h
    simp_rw [integral_finsetSum _ fun (j : Fin n) _ ↦ hint _ j, hval, Fin.val_inj] at h
    simpa [Finset.sum_add_distrib] using h
  have ht : Tendsto (fun n : ℕ ↦ I + (n : ℝ)⁻¹ • (D - I)) atTop (𝓝 I) := by
    have h := (tendsto_const_nhds (x := I)).add
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const (D - I))
    rwa [zero_smul, add_zero] at h
  refine ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hn' : (n : 𝕜) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  convert smul_nonneg (inv_nonneg.2 (sq_nonneg (n : ℝ))) (hS n) using 1
  simp only [nsmul_eq_mul, RCLike.real_smul_eq_coe_mul]
  push_cast
  field_simp

/-- A positive semidefinite kernel `K` defines a positive integral operator:
`∫∫ conj (f y) * f x * K x y ≥ 0`. Integrability of the diagonal `conj (f x) * f x * K x x` is
what the sampling proof consumes. -/
theorem integral_conj_mul_mul_nonneg_of_posSemidef {ν : Measure X} [SigmaFinite ν]
    {K : Matrix X X 𝕜} (hK : K.PosSemidef) {f : X → 𝕜}
    (hg : Integrable (fun p : X × X ↦ conj (f p.2) * f p.1 * K p.1 p.2) (ν.prod ν))
    (hd : Integrable (fun x ↦ conj (f x) * f x * K x x) ν) :
    0 ≤ ∫ p, conj (f p.2) * f p.1 * K p.1 p.2 ∂ν.prod ν := by
  wlog hν : IsFiniteMeasure ν generalizing ν
  · have hs := monotone_spanningSets ν
    have hU : ⋃ k, spanningSets ν k ×ˢ spanningSets ν k = Set.univ := by
      simp [Set.iUnion_prod_of_monotone hs hs, iUnion_spanningSets]
    have ht := tendsto_setIntegral_of_monotone (μ := ν.prod ν)
      (fun k ↦ (measurableSet_spanningSets ν k).prod (measurableSet_spanningSets ν k))
      (fun _ _ hab ↦ Set.prod_mono (hs hab) (hs hab)) (by rw [hU]; exact hg.integrableOn)
    rw [hU, Measure.restrict_univ] at ht
    refine ge_of_tendsto' ht fun k ↦ ?_
    rw [← Measure.prod_restrict]
    exact this (by rw [Measure.prod_restrict]; exact hg.restrict) hd.restrict
      (isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top ν k).ne)
  rcases eq_zero_or_neZero ν with rfl | _
  · simp
  have hc0 : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 (NeZero.ne ν)
  have hc : (ν Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hc0
  have : IsProbabilityMeasure ((ν Set.univ)⁻¹ • ν) :=
    ⟨by simp [ENNReal.inv_mul_cancel hc0 (measure_ne_top ν _)]⟩
  rw [← one_smul ℝ≥0∞ ν, ← ENNReal.mul_inv_cancel hc0 (measure_ne_top ν _), ← smul_smul,
    Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure,
    integral_smul_measure]
  refine smul_nonneg ENNReal.toReal_nonneg (smul_nonneg ENNReal.toReal_nonneg ?_)
  refine integral_conj_mul_mul_nonneg_of_posSemidef_of_isProbabilityMeasure hK ?_
    (hd.smul_measure hc)
  rw [Measure.prod_smul_left, Measure.prod_smul_right]
  exact (hg.smul_measure hc).smul_measure hc

/-- **Reflection positivity of a product measure with a positive semidefinite weight.** On
`X₀ × X × X` with `ν₀ ⊗ ν ⊗ ν`, a weight `K x₀ x y` positive semidefinite in `(x, y)` for each
`x₀` makes `∫ conj (F (x₀, y)) * F (x₀, x) * K x₀ x y` nonnegative for every observable `F` of the
plane field `x₀` and one half `x`: by Fubini it is an integral over `x₀` of
`integral_conj_mul_mul_nonneg_of_posSemidef`. -/
theorem integral_prod_conj_mul_mul_nonneg_of_posSemidef {ν₀ : Measure X₀} [SigmaFinite ν₀]
    {ν : Measure X} [SigmaFinite ν] {K : X₀ → Matrix X X 𝕜} (hK : ∀ x₀, (K x₀).PosSemidef)
    {F : X₀ × X → 𝕜}
    (hg : Integrable (fun ω : X₀ × X × X ↦
      conj (F (ω.1, ω.2.2)) * F (ω.1, ω.2.1) * K ω.1 ω.2.1 ω.2.2) (ν₀.prod (ν.prod ν)))
    (hd : Integrable (fun p : X₀ × X ↦ conj (F p) * F p * K p.1 p.2 p.2) (ν₀.prod ν)) :
    0 ≤ ∫ ω, conj (F (ω.1, ω.2.2)) * F (ω.1, ω.2.1) * K ω.1 ω.2.1 ω.2.2 ∂ν₀.prod (ν.prod ν) := by
  rw [integral_prod _ hg]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hg.prod_right_ae, hd.prod_right_ae] with x₀ h₁ h₂ using
    integral_conj_mul_mul_nonneg_of_posSemidef (hK x₀) h₁ h₂

/-- **Reflection positivity** of `μ = ρ • (ν₀ ⊗ ν ⊗ ν)` for bounded observables `G` of the plane
field and one half, when `ρ (x₀, ·, ·)` is a positive semidefinite kernel for each `x₀`: the
integrability hypotheses of `integral_prod_conj_mul_mul_nonneg_of_posSemidef` reduce to those of
`ρ` and of its diagonal. -/
theorem integral_withDensity_conj_mul_nonneg_of_posSemidef {ν₀ : Measure X₀} [SigmaFinite ν₀]
    {ν : Measure X} [SigmaFinite ν] {ρ : X₀ × X × X → ℝ≥0} (hρ : Measurable ρ)
    (hρK : ∀ x₀, (Matrix.of fun x y ↦ ((ρ (x₀, x, y) : ℝ) : 𝕜)).PosSemidef)
    (hρi : Integrable (fun ω ↦ (ρ ω : ℝ)) (ν₀.prod (ν.prod ν)))
    (hρd : Integrable (fun p : X₀ × X ↦ (ρ (p.1, p.2, p.2) : ℝ)) (ν₀.prod ν))
    {G : X₀ × X → 𝕜} (hG : Measurable G) {C : ℝ} (hGC : ∀ p, ‖G p‖ ≤ C) :
    0 ≤ ∫ ω, conj (G (ω.1, ω.2.2)) * G (ω.1, ω.2.1)
      ∂(ν₀.prod (ν.prod ν)).withDensity fun ω ↦ ρ ω := by
  have hc : Measurable (starRingEnd 𝕜) := RCLike.continuous_conj.measurable
  have hρ' : Measurable fun ω ↦ ((ρ ω : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.measurable.comp hρ.coe_nnreal_real
  have hb (a b : X₀ × X) (r : ℝ≥0) : ‖conj (G a) * G b * ((r : ℝ) : 𝕜)‖ ≤ C * C * r := by
    simp only [norm_mul, RCLike.norm_conj, RCLike.norm_ofReal, NNReal.abs_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hGC a) (hGC b) (norm_nonneg _) ((norm_nonneg _).trans (hGC a))) r.2
  have hg : Integrable (fun ω : X₀ × X × X ↦
      conj (G (ω.1, ω.2.2)) * G (ω.1, ω.2.1) * ((ρ ω : ℝ) : 𝕜)) (ν₀.prod (ν.prod ν)) :=
    (hρi.const_mul _).mono' (by fun_prop) (ae_of_all _ fun ω ↦ hb _ _ _)
  have hd : Integrable (fun p : X₀ × X ↦
      conj (G p) * G p * ((ρ (p.1, p.2, p.2) : ℝ) : 𝕜)) (ν₀.prod ν) :=
    (hρd.const_mul _).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p ↦ hb _ _ _)
  rw [integral_withDensity_eq_integral_smul hρ]
  convert integral_prod_conj_mul_mul_nonneg_of_posSemidef hρK hg hd using 3 with ω
  simp [NNReal.smul_def, RCLike.real_smul_eq_coe_mul, mul_comm]

/-- **Reflection positivity** in the shape of `Measure.IsReflectionPositive μ θ mPos`
(mrdouglasny/reflection-positivity) for `𝕜`-valued observables: `μ = ρ • (ν₀ ⊗ ν ⊗ ν)`,
`θ (x₀, x, y) = (x₀, y, x)`, `mPos` the σ-algebra of `(x₀, x)`, and `ρ (x₀, ·, ·)` a positive
semidefinite kernel. Truncations of `F` reduce it to
`integral_withDensity_conj_mul_nonneg_of_posSemidef`; dominated convergence removes them. -/
theorem integral_withDensity_conj_swap_mul_nonneg_of_posSemidef {ν₀ : Measure X₀}
    [SigmaFinite ν₀] {ν : Measure X} [SigmaFinite ν] {ρ : X₀ × X × X → ℝ≥0} (hρ : Measurable ρ)
    (hρK : ∀ x₀, (Matrix.of fun x y ↦ ((ρ (x₀, x, y) : ℝ) : 𝕜)).PosSemidef)
    (hρi : Integrable (fun ω ↦ (ρ ω : ℝ)) (ν₀.prod (ν.prod ν)))
    (hρd : Integrable (fun p : X₀ × X ↦ (ρ (p.1, p.2, p.2) : ℝ)) (ν₀.prod ν))
    {F : X₀ × X × X → 𝕜}
    (hF : Measurable[MeasurableSpace.comap (fun ω : X₀ × X × X ↦ (ω.1, ω.2.1)) inferInstance] F)
    (hFi : Integrable (fun ω ↦ conj (F (ω.1, ω.2.swap)) * F ω)
      ((ν₀.prod (ν.prod ν)).withDensity fun ω ↦ ρ ω)) :
    0 ≤ ∫ ω, conj (F (ω.1, ω.2.swap)) * F ω ∂(ν₀.prod (ν.prod ν)).withDensity fun ω ↦ ρ ω := by
  obtain ⟨G, hG, rfl⟩ := hF.exists_eq_measurable_comp
  let T (N : ℕ) : X₀ × X → 𝕜 := {p | ‖G p‖ ≤ N}.indicator G
  have hT (N : ℕ) (p : X₀ × X) : ‖T N p‖ ≤ N := by
    by_cases hp : ‖G p‖ ≤ N <;> simp [T, hp]
  have hc : Measurable (starRingEnd 𝕜) := RCLike.continuous_conj.measurable
  have hTm (N : ℕ) : Measurable (T N) := hG.indicator (measurableSet_le hG.norm measurable_const)
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence _ (fun N ↦ by fun_prop)
    hFi.norm (fun N ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)) fun N ↦
    integral_withDensity_conj_mul_nonneg_of_posSemidef hρ hρK hρi hρd (hTm N) (hT N)
  · simp only [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (norm_indicator_le_norm_self _ _) (norm_indicator_le_norm_self _ _)
      (norm_nonneg _) (norm_nonneg _)
  · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max ‖G (ω.1, ω.2.2)‖ ‖G (ω.1, ω.2.1)‖)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N₀, fun N hN ↦ ?_⟩)
    have h₁ : ‖G (ω.1, ω.2.2)‖ ≤ N := (le_max_left _ _).trans (hN₀.trans (Nat.cast_le.2 hN))
    have h₂ : ‖G (ω.1, ω.2.1)‖ ≤ N := (le_max_right _ _).trans (hN₀.trans (Nat.cast_le.2 hN))
    simp [T, h₁, h₂]

end MeasureTheory
