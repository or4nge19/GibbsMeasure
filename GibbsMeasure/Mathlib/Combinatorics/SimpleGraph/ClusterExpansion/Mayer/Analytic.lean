/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.IntegralCExp
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Mayer

/-!
# The Mayer activities are entire in the sources

Let the local terms be affine in sources `λ ∈ ℂ^ι`, `V_λ t = a t + ∑_j λ_j g j t`, with bounded
measurable `a t`, `g j t`. Then every integral `λ ↦ ∫ ∑_{C ∈ 𝒮} ∏_{t ∈ C} (e^{V_λ t} - 1)` over a
finite measure is an entire function of `λ`
(`MeasureTheory.analyticOnNhd_integral_sum_prod_cexp_sub_one`), and so are the integrated Mayer
activities of the weights `e^{V_λ t} - 1` over a product of probability measures
(`SimpleGraph.analyticOnNhd_integral_mayerActivity_cexp_sub_one`).

Proof: expanding,
`∏_{t ∈ C} (e^{V t} - 1) = ∑_{A ⊆ C} (-1)^{#(C \ A)} e^{∑_{t ∈ A} a t} e^{∑_j λ_j ∑_{t ∈ A} g j t}`,
and each exponential moment is entire (`MeasureTheory.analyticOnNhd_integral_mul_exp`).

## Provenance

The statement strengthens `analyticOnNhd_mayerK_marks` of scottnarmstrong/balaban-lean
`ed64dadd`, `Balaban/Polymer/MayerAnalytic.lean`, from a polydisc on which `‖V_λ‖ ≤ q < 1` to all
of `ℂ^ι`. The proof is not ported: the origin's inductive predicate `LamPoly` and truncated
exponentials are replaced by the expansion into exponential moments.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] {T ι : Type*}
  [Fintype ι]

/-- **Products of the weights `e^{V_λ t} - 1` are entire in the sources** `λ`, for local terms
`V_λ t = a t + ∑_j λ_j g j t` with bounded measurable coefficients, after integration against a
finite measure. -/
theorem analyticOnNhd_integral_sum_prod_cexp_sub_one (𝒮 : Finset (Finset T))
    {a : T → X → ℂ} {g : ι → T → X → ℂ} (ha : ∀ t, Measurable (a t))
    (hab : ∀ t, ∃ C, ∀ x, ‖a t x‖ ≤ C) (hg : ∀ j t, Measurable (g j t))
    (hgb : ∀ j t, ∃ C, ∀ x, ‖g j t x‖ ≤ C) :
    AnalyticOnNhd ℂ (fun l : ι → ℂ => ∫ x, ∑ C ∈ 𝒮,
      ∏ t ∈ C, (Complex.exp (a t x + ∑ j, l j * g j t x) - 1) ∂ν) Set.univ := by
  classical
  choose Ca hCa using hab
  choose Cg hCg using hgb
  -- the weights and sources of a family `A` of terms
  have hwm : ∀ A : Finset T, Measurable fun x => Complex.exp (∑ t ∈ A, a t x) := fun A =>
    Complex.measurable_exp.comp (Finset.measurable_sum _ fun t _ => ha t)
  have hwb : ∀ (A : Finset T) x, ‖Complex.exp (∑ t ∈ A, a t x)‖ ≤
      Real.exp (∑ t ∈ A, |Ca t|) := fun A x =>
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((norm_sum_le _ _).trans
      (sum_le_sum fun t _ => (hCa t x).trans (le_abs_self _))))
  have hw : ∀ A : Finset T, Integrable (fun x => Complex.exp (∑ t ∈ A, a t x)) ν := fun A =>
    Integrable.of_bound (hwm A).aestronglyMeasurable _ (ae_of_all _ (hwb A))
  have hVm : ∀ (A : Finset T) j, Measurable fun x => ∑ t ∈ A, g j t x := fun A j =>
    Finset.measurable_sum _ fun t _ => hg j t
  have hVb : ∀ (A : Finset T) j x, ‖∑ t ∈ A, g j t x‖ ≤ ∑ j', ∑ t ∈ A, |Cg j' t| :=
    fun A j x => (norm_sum_le _ _).trans ((sum_le_sum fun t _ => (hCg j t x).trans
      (le_abs_self _)).trans (single_le_sum (f := fun j' => ∑ t ∈ A, |Cg j' t|)
        (fun j' _ => sum_nonneg fun t _ => abs_nonneg _) (mem_univ j)))
  have hmom : ∀ A : Finset T, AnalyticOnNhd ℂ (fun l : ι → ℂ => ∫ x,
      Complex.exp (∑ t ∈ A, a t x) * Complex.exp (∑ j, l j * ∑ t ∈ A, g j t x) ∂ν) Set.univ :=
    fun A => analyticOnNhd_integral_mul_exp (hw A) (fun j => (hVm A j).aestronglyMeasurable)
      (hVb A)
  -- integrability of the moments at a fixed source
  have hint : ∀ (l : ι → ℂ) (A : Finset T), Integrable (fun x =>
      Complex.exp (∑ t ∈ A, a t x) * Complex.exp (∑ j, l j * ∑ t ∈ A, g j t x)) ν := by
    intro l A
    refine (hw A).mul_bdd (Complex.measurable_exp.comp (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (hVm A j))).aestronglyMeasurable (c := Real.exp (∑ j, ‖l j‖ *
        ∑ j', ∑ t ∈ A, |Cg j' t|)) (ae_of_all _ fun x => ?_)
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((norm_sum_le _ _).trans
      (sum_le_sum fun j _ => ?_)))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hVb A j x) (norm_nonneg _)
  -- the expansion of the products of `e^{V} - 1`
  have hprod : ∀ (l : ι → ℂ) (C : Finset T) (x : X),
      ∏ t ∈ C, (Complex.exp (a t x + ∑ j, l j * g j t x) - 1) =
        ∑ A ∈ C.powerset, (-1 : ℂ) ^ #(C \ A) *
          (Complex.exp (∑ t ∈ A, a t x) * Complex.exp (∑ j, l j * ∑ t ∈ A, g j t x)) := by
    intro l C x
    simp_rw [sub_eq_add_neg]
    rw [prod_add]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_const, mul_comm, ← Complex.exp_add, ← Complex.exp_sum]
    congr 2
    rw [sum_add_distrib, sum_comm]
    simp_rw [mul_sum]
  have heq : (fun l : ι → ℂ => ∫ x, ∑ C ∈ 𝒮,
      ∏ t ∈ C, (Complex.exp (a t x + ∑ j, l j * g j t x) - 1) ∂ν) =
      fun l => ∑ C ∈ 𝒮, ∑ A ∈ C.powerset, (-1 : ℂ) ^ #(C \ A) * ∫ x,
        Complex.exp (∑ t ∈ A, a t x) * Complex.exp (∑ j, l j * ∑ t ∈ A, g j t x) ∂ν := by
    funext l
    simp_rw [hprod l]
    rw [integral_finsetSum _ fun C _ => integrable_finsetSum _ fun A _ => (hint l A).const_mul _]
    refine sum_congr rfl fun C _ => ?_
    rw [integral_finsetSum _ fun A _ => (hint l A).const_mul _]
    simp_rw [integral_const_mul]
  rw [heq]
  exact Finset.analyticOnNhd_fun_sum _ fun C _ => Finset.analyticOnNhd_fun_sum _ fun A _ =>
    analyticOnNhd_const.mul (hmom A)

end MeasureTheory

namespace SimpleGraph

variable {B T : Type*} [DecidableEq B] [Fintype B] [Fintype T] (H : SimpleGraph B)
  (sup : T → Finset B)

/-- **The integrated Mayer activities are entire in the sources**: for local terms
`V_λ t = a t + ∑_j λ_j g j t` with bounded measurable coefficients, the integrated Mayer
activity of `Y` for the weights `e^{V_λ t} - 1` is an entire function of `λ ∈ ℂ^ι`. -/
theorem analyticOnNhd_integral_mayerActivity_cexp_sub_one {Ω : B → Type*}
    [∀ b, MeasurableSpace (Ω b)] (μ : ∀ b, Measure (Ω b)) [∀ b, IsProbabilityMeasure (μ b)]
    {ι : Type*} [Fintype ι] {a : T → (∀ b, Ω b) → ℂ} {g : ι → T → (∀ b, Ω b) → ℂ}
    (ha : ∀ t, Measurable (a t)) (hab : ∀ t, ∃ C, ∀ Φ, ‖a t Φ‖ ≤ C)
    (hg : ∀ j t, Measurable (g j t)) (hgb : ∀ j t, ∃ C, ∀ Φ, ‖g j t Φ‖ ≤ C) (Y : Finset B) :
    AnalyticOnNhd ℂ (fun l : ι → ℂ => ∫ Φ, H.mayerActivity sup
      (fun t => Complex.exp (a t Φ + ∑ j, l j * g j t Φ) - 1) Y ∂(Measure.pi μ)) Set.univ := by
  unfold mayerActivity
  exact analyticOnNhd_integral_sum_prod_cexp_sub_one (Measure.pi μ) _ ha hab hg hgb

end SimpleGraph
