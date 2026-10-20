/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# A probability measure which is a product measure is the product of its marginals

If a probability measure `ρ` on `α × β` is of the form `μ.prod ν` for *some* finite measures
`μ`, `ν`, then `ρ = ρ.fst.prod ρ.snd`: the two marginals are `ρ.fst = ν(univ) • μ` and
`ρ.snd = μ(univ) • ν`, and `μ(univ) ν(univ) = ρ(univ) = 1`. This is the statement behind
"`X` and `Y` are independent iff the law of `(X, Y)` is a product measure".

The lemma sits next to `MeasureTheory.Measure.prod_smul_right`, which lives in Mathlib's
`WithDensity` file because the instance `SFinite (c • ν)` is defined there.

Exchanging the middle factors, `((a, b), (c, d)) ↦ ((a, c), (b, d))`
(`MeasurableEquiv.prodProdProdComm`), preserves products of s-finite measures
(`measurePreserving_prodProdProdComm`). On countable spaces with measurable singletons the product
of counting measures is counting measure (`count_prod_count`).
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A probability measure on a product which is *some* product measure is the product of its two
marginals. -/
theorem eq_fst_prod_snd_of_eq_prod {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {μ : Measure α} {ν : Measure β} [SFinite ν] (h : ρ = μ.prod ν) : ρ = ρ.fst.prod ρ.snd := by
  have hmass : μ Set.univ * ν Set.univ = 1 := by
    rw [← prod_prod, Set.univ_prod_univ, ← h, measure_univ]
  subst h
  rw [fst, snd, map_fst_prod, map_snd_prod, prod_smul_left, prod_smul_right, smul_smul,
    mul_comm, hmass, one_smul]


/-- **Counting measure on a product of countable spaces is the product of the counting
measures**: both give mass one to every point. -/
theorem count_prod_count [Countable α] [Countable β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] : (count : Measure α).prod (count : Measure β) = count := by
  refine ext_iff_singleton.2 fun p ↦ ?_
  rw [← Set.singleton_prod_singleton, prod_prod, count_singleton, count_singleton, one_mul,
    Set.singleton_prod_singleton, count_singleton]

end MeasureTheory.Measure

/-! ### Exchanging the middle factors of a product of products -/

namespace MeasurableEquiv

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- `((a, b), (c, d)) ↦ ((a, c), (b, d))` as a measurable equivalence. -/
def prodProdProdComm : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) where
  toEquiv := Equiv.prodProdProdComm α β γ δ
  measurable_toFun := by
    change Measurable fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
    fun_prop
  measurable_invFun := by
    change Measurable fun p : (α × γ) × (β × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
    fun_prop

@[simp]
theorem prodProdProdComm_apply (p : (α × β) × (γ × δ)) :
    prodProdProdComm p = ((p.1.1, p.2.1), (p.1.2, p.2.2)) :=
  rfl

end MeasurableEquiv

namespace MeasureTheory

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- **Exchanging the middle factors preserves product measures**:
`((a, b), (c, d)) ↦ ((a, c), (b, d))` carries `(μa ⊗ μb) ⊗ (μc ⊗ μd)` to `(μa ⊗ μc) ⊗ (μb ⊗ μd)`. -/
theorem measurePreserving_prodProdProdComm (μa : Measure α) (μb : Measure β) (μc : Measure γ)
    (μd : Measure δ) [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving MeasurableEquiv.prodProdProdComm ((μa.prod μb).prod (μc.prod μd))
      ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd).symm
  have h3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have h4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  exact (h5.comp (h4.comp (h3.comp (h2.comp h1)))).congr
    MeasurableEquiv.prodProdProdComm.measurable (ae_of_all _ fun p ↦ rfl)

end MeasureTheory
