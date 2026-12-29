/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WickComparison
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PartialBerezin
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogGauge
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Exponentials with an external summand under a partial Berezin integral

For an exterior map `σ : M → P × N` and an even exponent `y` whose image splits as
`σ_* y = x + (inr ∘ φ)_* y_T` (an element `x` of the even algebra of `P × N` and the image of an
even `y_T` under a map `φ : M → N` of the external generators), the exponential splits as
`σ_* (exp y) = exp x · inr_* (exp u)` with `u = φ_* y_T` (`exp` of the weighted even Banach
algebras; the exterior maps restrict to algebra maps of the even parts). Under the partial Berezin
integral over `P` the external factor comes out on the right, and under a set integral a constant
exponential factor comes out on the right. These are the algebraic steps of QED3.tex 31a47c5
l.12807–12817: `R(Ψ^f) = I(Ψ^c) + V_k^x`, so `∫ dμ_I(W) dμ̂_k(ζ) e^{R(Ψ^f)} = e^{I(Ψ^c)} Ξ_k^x`.

* `ExteriorAlgebra.WeightedEven.map_val_exp_eq_val_exp_mul_map_inr`
* `ExteriorAlgebra.WeightedEven.berezinPartial_mul_map_val_exp_eq`
* `ExteriorAlgebra.WeightedEven.setIntegral_eq_setIntegral_mul_exp`
* `ExteriorAlgebra.WeightedEven.smul_setIntegral_eq_mul_exp_of_forall`
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ExteriorAlgebra.WeightedEven

variable {M P N I J K L : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup N] [Module ℂ N] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  [Fintype K] [LinearOrder K] [Fintype L] [LinearOrder L]

/-- **The exponential of an exponent with an external summand**: if `σ_* y = x + (inr ∘ φ)_* y_T`
and `u = φ_* y_T`, then `σ_* (exp y) = exp x · inr_* (exp u)`. -/
theorem map_val_exp_eq_val_exp_mul_map_inr (bM : Module.Basis I ℂ M) (wM : I → ℝ)
    [Fact (∀ i, 0 < wM i)] (bPN : Module.Basis L ℂ (P × N)) (wPN : L → ℝ)
    [Fact (∀ i, 0 < wPN i)] (bN : Module.Basis K ℂ N) (wN : K → ℝ) [Fact (∀ i, 0 < wN i)]
    (σ : M →ₗ[ℂ] P × N) (φ : M →ₗ[ℂ] N) {y yT : WeightedEven bM wM}
    {x : WeightedEven bPN wPN} {u : WeightedEven bN wN}
    (h : map σ (val bM wM y) = val bPN wPN x + map (LinearMap.inr ℂ P N ∘ₗ φ) (val bM wM yT))
    (hu : val bN wN u = map φ (val bM wM yT)) :
    map σ (val bM wM (NormedSpace.exp y)) =
      val bPN wPN (NormedSpace.exp x) *
        map (LinearMap.inr ℂ P N) (val bN wN (NormedSpace.exp u)) := by
  let ψ : WeightedEven bM wM →ₐ[ℂ] WeightedEven bPN wPN :=
    ((map (LinearMap.inr ℂ P N ∘ₗ φ)).comp (val bM wM)).codRestrict
      (CliffordAlgebra.even (0 : QuadraticForm ℂ (P × N))) fun z ↦ map_mem_even _ z.2
  have hψ : val bPN wPN (ψ yT) = map (LinearMap.inr ℂ P N ∘ₗ φ) (val bM wM yT) := rfl
  have h1 : val bPN wPN (x + ψ yT) = map σ (val bM wM y) := by
    rw [map_add, hψ, h]
  have h5 : NormedSpace.exp (x + ψ yT) = NormedSpace.exp x * NormedSpace.exp (ψ yT) := by
    let _ : NormedAlgebra ℚ (WeightedEven bPN wPN) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.exp_add
  rw [← val_exp_eq_map_val_exp bM wM bPN wPN σ h1, h5, map_mul,
    val_exp_eq_map_val_exp bM wM bPN wPN _ hψ, val_exp_eq_map_val_exp bM wM bN wN φ hu,
    ← map_comp_map, AlgHom.comp_apply]

/-- **The external exponential factor under the partial Berezin integral**: under the hypotheses of
`map_val_exp_eq_val_exp_mul_map_inr`, `∫_P (a · σ_* (exp y)) = (∫_P (a · exp x)) · exp u`. -/
theorem berezinPartial_mul_map_val_exp_eq (bM : Module.Basis I ℂ M) (wM : I → ℝ)
    [Fact (∀ i, 0 < wM i)] (bP : Module.Basis J ℂ P) (bPN : Module.Basis L ℂ (P × N))
    (wPN : L → ℝ) [Fact (∀ i, 0 < wPN i)] (bN : Module.Basis K ℂ N) (wN : K → ℝ)
    [Fact (∀ i, 0 < wN i)] (σ : M →ₗ[ℂ] P × N) (φ : M →ₗ[ℂ] N) {y yT : WeightedEven bM wM}
    {x : WeightedEven bPN wPN} {u : WeightedEven bN wN}
    (h : map σ (val bM wM y) = val bPN wPN x + map (LinearMap.inr ℂ P N ∘ₗ φ) (val bM wM yT))
    (hu : val bN wN u = map φ (val bM wM yT)) (a : ExteriorAlgebra ℂ (P × N)) :
    berezinPartial bP (a * map σ (val bM wM (NormedSpace.exp y))) =
      berezinPartial bP (a * val bPN wPN (NormedSpace.exp x)) * val bN wN (NormedSpace.exp u) := by
  rw [map_val_exp_eq_val_exp_mul_map_inr bM wM bPN wPN bN wN σ φ h hu, ← mul_assoc,
    berezinPartial_mul_map_inr]

/-- **A constant exponential factor under a set integral**: if `Φ = Φ' · exp u` on `S`, then
`∫_S Φ = (∫_S Φ') · exp u`; no integrability is needed (`exp u` is a unit, so its right
multiplication is a continuous linear equivalence). -/
theorem setIntegral_eq_setIntegral_mul_exp (bN : Module.Basis K ℂ N) (wN : K → ℝ)
    [Fact (∀ i, 0 < wN i)] {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {S : Set Ω}
    (hS : MeasurableSet S) (u : WeightedEven bN wN) (Φ Φ' : Ω → WeightedEven bN wN)
    (h : ∀ z ∈ S, Φ z = Φ' z * NormedSpace.exp u) :
    ∫ z in S, Φ z ∂ν = (∫ z in S, Φ' z ∂ν) * NormedSpace.exp u := by
  let _ : NormedAlgebra ℚ (WeightedEven bN wN) := NormedAlgebra.restrictScalars ℚ ℂ _
  obtain ⟨v, hv⟩ := NormedSpace.isUnit_exp u
  let E : WeightedEven bN wN ≃L[ℂ] WeightedEven bN wN :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.mul ℂ _).flip (v : WeightedEven bN wN))
      ((ContinuousLinearMap.mul ℂ _).flip ((v⁻¹ : (WeightedEven bN wN)ˣ) : WeightedEven bN wN))
      (fun x ↦ by simp) (fun x ↦ by simp)
  have key := E.integral_comp_comm (μ := ν.restrict S) Φ'
  simp only [E, ContinuousLinearEquiv.equivOfInverse_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply'] at key
  rw [setIntegral_congr_fun hS h, ← hv, key]

/-- **The normalised set integral of a partial Berezin integral with an external exponential
summand** (the algebra of QED3.tex 31a47c5 l.12807–12817 with an abstract fluctuation identity):
if `Φ = ∫_P (a · σ_* (exp y))` on `S`, `u = φ_* y_T`, and every `x` with
`x + (inr ∘ φ)_* y_T = σ_* y` on `S` gives `c ∫_S ∫_P (a · exp x) = E`, then
`c ∫_S Φ = E · exp u`. The element `x = σ̃ y - ψ̃ y_T` (the lifts of the exterior maps to the
even algebras) is constructed, not assumed. -/
theorem smul_setIntegral_eq_mul_exp_of_forall (bM : Module.Basis I ℂ M) (wM : I → ℝ)
    [Fact (∀ i, 0 < wM i)] (bP : Module.Basis J ℂ P) (bPN : Module.Basis L ℂ (P × N))
    (wPN : L → ℝ) [Fact (∀ i, 0 < wPN i)] (bN : Module.Basis K ℂ N) (wN : K → ℝ)
    [Fact (∀ i, 0 < wN i)] (σ : M →ₗ[ℂ] P × N) (φ : M →ₗ[ℂ] N) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {S : Set Ω} (hS : MeasurableSet S) (a : ExteriorAlgebra ℂ (P × N))
    (y : Ω → WeightedEven bM wM) (yT : WeightedEven bM wM) (u : WeightedEven bN wN)
    (hu : val bN wN u = map φ (val bM wM yT)) (Φ : Ω → WeightedEven bN wN)
    (hΦ : ∀ z ∈ S, val bN wN (Φ z) =
      berezinPartial bP (a * map σ (val bM wM (NormedSpace.exp (y z)))))
    (c : ℝ) (E : WeightedEven bN wN)
    (H : ∀ x : Ω → WeightedEven bPN wPN, (∀ z ∈ S, val bPN wPN (x z) +
        map (LinearMap.inr ℂ P N ∘ₗ φ) (val bM wM yT) = map σ (val bM wM (y z))) →
      ∀ Φ' : Ω → WeightedEven bN wN, (∀ z ∈ S, val bN wN (Φ' z) =
        berezinPartial bP (a * val bPN wPN (NormedSpace.exp (x z)))) →
      c • ∫ z in S, Φ' z ∂ν = E) :
    c • ∫ z in S, Φ z ∂ν = E * NormedSpace.exp u := by
  let σ' : WeightedEven bM wM →ₐ[ℂ] WeightedEven bPN wPN :=
    ((map σ).comp (val bM wM)).codRestrict
      (CliffordAlgebra.even (0 : QuadraticForm ℂ (P × N))) fun z ↦ map_mem_even _ z.2
  let ψ : WeightedEven bM wM →ₐ[ℂ] WeightedEven bPN wPN :=
    ((map (LinearMap.inr ℂ P N ∘ₗ φ)).comp (val bM wM)).codRestrict
      (CliffordAlgebra.even (0 : QuadraticForm ℂ (P × N))) fun z ↦ map_mem_even _ z.2
  have hψ : val bPN wPN (ψ yT) = map (LinearMap.inr ℂ P N ∘ₗ φ) (val bM wM yT) := rfl
  have hx : ∀ z ∈ S, val bPN wPN (σ' (y z) - ψ yT) +
      map (LinearMap.inr ℂ P N ∘ₗ φ) (val bM wM yT) = map σ (val bM wM (y z)) := fun z _ ↦ by
    have hσ : val bPN wPN (σ' (y z)) = map σ (val bM wM (y z)) := rfl
    rw [map_sub, hψ, hσ, sub_add_cancel]
  have hΦ' : ∀ z ∈ S, val bN wN (Φ z * NormedSpace.exp (-u)) =
      berezinPartial bP (a * val bPN wPN (NormedSpace.exp (σ' (y z) - ψ yT))) := fun z hz ↦ by
    rw [map_mul, hΦ z hz, berezinPartial_mul_map_val_exp_eq bM wM bP bPN wPN bN wN σ φ
      (hx z hz).symm hu a, mul_assoc, ← map_mul, NormedSpace.exp_mul_exp_neg, map_one, mul_one]
  have hE := H (fun z ↦ σ' (y z) - ψ yT) hx (fun z ↦ Φ z * NormedSpace.exp (-u)) hΦ'
  have hI := setIntegral_eq_setIntegral_mul_exp bN wN ν hS u Φ
    (fun z ↦ Φ z * NormedSpace.exp (-u)) fun z _ ↦ by
      rw [mul_assoc, mul_comm (NormedSpace.exp (-u)), NormedSpace.exp_mul_exp_neg, mul_one]
  rw [hI, ← smul_mul_assoc, hE]

end ExteriorAlgebra.WeightedEven
