/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockDensity
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.PolynomialModuleCompact

/-!
# The block transformation of a polynomial family of densities

A family `ζ ↦ p ζ` of polynomials with values in the even Grassmann algebra, all of whose
coefficients vanish from degree `d` on and whose values at `d` distinct parameters are
continuous on a compact set `S`, has a block transformation over `S` that is again such a
polynomial, at EVERY parameter, for every measure finite on compact sets. The block integral is
a fixed linear map; no integrability is assumed.

* `ExteriorAlgebra.WeightedEven.exists_blockTransform_eval_eq`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace ExteriorAlgebra.WeightedEven

variable {κ μ : Type*} [Fintype κ] [LinearOrder κ] [Fintype μ] [LinearOrder μ]
  (w : κ ×ₗ Fin 2 → ℝ) (w₂ : μ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] [Fact (∀ q, 0 < w₂ q)]
  {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [T2Space Ω]

/-- **The block transformation of a polynomial family of densities is a polynomial**: if every
coefficient of `p ζ` vanishes from degree `d` on and the values of `p` at `d` distinct
parameters are continuous on the compact set `S`, there is one polynomial `q`, whose
coefficients vanish from degree `d` on, such that for EVERY parameter `r` the block
transformation over `S` of the family `ζ ↦ eval r (p ζ)` is `eval r q`; for every measure
finite on compact sets, block maps, coefficient and coarse fields. -/
theorem exists_blockTransform_eval_eq (c : ℂ) (ν : Measure Ω) [IsFiniteMeasureOnCompacts ν]
    {S : Set Ω} (hS : IsCompact S) (𝒜 𝒜' : Matrix μ κ ℂ) (b : ℂ) (φ φ' : μ → μ ×ₗ Fin 2 → ℂ)
    {d : ℕ} {t : Fin d → ℂ} (ht : Function.Injective t)
    {p : Ω → PolynomialModule ℂ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w)}
    (hp : ∀ ζ n, d ≤ n → (p ζ).coeff n = 0)
    (hc : ∀ i, ContinuousOn (fun ζ ↦ PolynomialModule.eval (t i) (p ζ)) S) :
    ∃ q : PolynomialModule ℂ (WeightedEven (Pi.basisFun ℂ (μ ×ₗ Fin 2)) w₂),
      (∀ n, d ≤ n → q.coeff n = 0) ∧ ∀ r : ℂ,
        blockTransform w w₂ c ν S 𝒜 𝒜' b φ φ' (fun ζ ↦ PolynomialModule.eval r (p ζ)) =
          PolynomialModule.eval r q := by
  obtain ⟨f, hf_eq⟩ : ∃ f, f = blockIntegral w w₂ 𝒜 𝒜' b φ φ' := ⟨_, rfl⟩
  have hf : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have hev (q : PolynomialModule ℂ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w)) (r : ℂ) :
      PolynomialModule.eval r (PolynomialModule.map ℂ f q) = f (PolynomialModule.eval r q) := by
    simpa using PolynomialModule.eval_map ℂ f q r
  have hq : ∀ ζ n, d ≤ n → (PolynomialModule.map ℂ f (p ζ)).coeff n = 0 := fun ζ n hn ↦ by
    rw [PolynomialModule.coeff_map, hp ζ n hn, map_zero]
  have hcq (i : Fin d) :
      ContinuousOn (fun ζ ↦ PolynomialModule.eval (t i) (PolynomialModule.map ℂ f (p ζ))) S := by
    simp only [hev]
    exact hf.comp_continuousOn (hc i)
  refine ⟨∑ n ∈ range d, PolynomialModule.single ℂ n
      (c • ∫ ζ in S, (PolynomialModule.map ℂ f (p ζ)).coeff n ∂ν),
    fun n hn ↦ PolynomialModule.coeff_sum_range_single_eq_zero hn _, fun r ↦ ?_⟩
  have key := PolynomialModule.setIntegral_eval_eq (μ := ν) hS ht hq hcq r
  simp only [hev] at key
  rw [blockTransform, ← hf_eq, key]
  simp only [map_sum, PolynomialModule.eval_single, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ smul_comm _ _ _

end ExteriorAlgebra.WeightedEven

/-- info:
'ExteriorAlgebra.WeightedEven.exists_blockTransform_eval_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.exists_blockTransform_eval_eq
