/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Products of measures over sigma types and of pairs of dependent functions

Two measure-preserving reorganizations of finite products of `σ`-finite measures, in the dependent
form needed for families of blocks of different sizes:

* `MeasureTheory.measurePreserving_piCurry_pi`: currying identifies `ν^{Σ i, κ i}` with
  `∏ᵢ ν^{κ i}` (`MeasurableEquiv.piCurry`); the non-dependent case `ν^{J × ι} = (ν^ι)^J` is
  `measurePreserving_curry_pi` (`AbelianGauge` time slices);
* `MeasurableEquiv.piProdEquivProdPi`, `MeasureTheory.measurePreserving_piProdEquivProdPi`: a family
  of pairs is a pair of families, `∏ᵢ (μᵢ ⊗ νᵢ) = (∏ᵢ μᵢ) ⊗ (∏ᵢ νᵢ)` for dependent `μᵢ`, `νᵢ`
  (Mathlib's `measurePreserving_arrowProdEquivProdArrow` is the non-dependent case).
-/

@[expose] public section

open Set

namespace MeasurableEquiv

/-- **A family of pairs is a pair of families**, `((i : ι) → α i × β i) ≃ᵐ ((i : ι) → α i) ×
((i : ι) → β i)`, as a measurable equivalence. -/
def piProdEquivProdPi {ι : Type*} {α : ι → Type*} (β : ι → Type*) [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] :
    ((i : ι) → α i × β i) ≃ᵐ ((i : ι) → α i) × ((i : ι) → β i) where
  __ := Equiv.arrowProdEquivProdArrow ι α β
  measurable_toFun := by
    dsimp [Equiv.arrowProdEquivProdArrow]
    fun_prop
  measurable_invFun := by
    dsimp [Equiv.arrowProdEquivProdArrow]
    fun_prop

end MeasurableEquiv

namespace MeasureTheory

/-- **`∏ᵢ (μᵢ ⊗ νᵢ) = (∏ᵢ μᵢ) ⊗ (∏ᵢ νᵢ)`**, for `σ`-finite measures on dependent types. -/
theorem measurePreserving_piProdEquivProdPi {ι : Type*} [Fintype ι] {α : ι → Type*}
    (β : ι → Type*) [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : (i : ι) → Measure (α i)) (ν : (i : ι) → Measure (β i)) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (MeasurableEquiv.piProdEquivProdPi β) (.pi fun i ↦ (μ i).prod (ν i))
      ((Measure.pi fun i ↦ μ i).prod (Measure.pi fun i ↦ ν i)) where
  measurable := (MeasurableEquiv.piProdEquivProdPi β).measurable
  map_eq := by
    refine (Measure.FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((Measure.FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn).prod
      (Measure.FiniteSpanningSetsIn.pi (fun i ↦ (ν i).toFiniteSpanningSetsIn))) ?_).symm
    · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
      · exact (Measure.FiniteSpanningSetsIn.pi
          (fun i ↦ (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
      · exact (Measure.FiniteSpanningSetsIn.pi
          (fun i ↦ (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
    · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
      rw [MeasurableEquiv.map_apply]
      rw [show ⇑(MeasurableEquiv.piProdEquivProdPi β) ⁻¹' (univ.pi s ×ˢ univ.pi t) =
          (univ.pi fun i ↦ s i ×ˢ t i) by
          ext; simp [MeasurableEquiv.piProdEquivProdPi, Set.mem_pi, forall_and]]
      simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

/-- **Currying a product of copies of a `σ`-finite measure over a sigma type**: under
`ν^{Σ i, κ i}` the blocks `j ↦ x ⟨i, j⟩` are independent with laws `ν^{κ i}`. -/
theorem measurePreserving_piCurry_pi {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (κ : ι → Type*) [∀ i, Fintype (κ i)] (ν : Measure E) [SigmaFinite ν] :
    MeasurePreserving (MeasurableEquiv.piCurry fun i (_ : κ i) ↦ E)
      (Measure.pi fun _ : (Σ i, κ i) ↦ ν) (Measure.pi fun i ↦ Measure.pi fun _ : κ i ↦ ν) := by
  classical
  have hmeas : Measurable fun x : (Σ i, κ i) → E ↦ fun i (j : κ i) ↦ x ⟨i, j⟩ :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (⟨i, j⟩ : Σ i, κ i)
  refine ⟨(MeasurableEquiv.piCurry fun i (_ : κ i) ↦ E).measurable, ?_⟩
  have hspan : ∀ i, (Measure.pi fun _ : κ i ↦ ν).FiniteSpanningSetsIn
      (Set.pi univ '' Set.pi univ fun _ : κ i ↦ {s : Set E | MeasurableSet s}) := fun i ↦
    Measure.FiniteSpanningSetsIn.pi fun _ ↦ ν.toFiniteSpanningSetsIn
  refine (Measure.pi_eq_generateFrom
    (C := fun i ↦ Set.pi univ '' Set.pi univ fun _ : κ i ↦ {s : Set E | MeasurableSet s})
    (fun _ ↦ generateFrom_pi) (fun _ ↦ isPiSystem_pi) hspan fun S hS ↦ ?_).symm
  choose B hB hSB using hS
  have hBmeas : ∀ i j, MeasurableSet (B i j) := fun i j ↦ hB i j (mem_univ j)
  have hpre : (fun x : (Σ i, κ i) → E ↦ fun i (j : κ i) ↦ x ⟨i, j⟩) ⁻¹' (univ.pi S)
      = univ.pi fun p : (Σ i, κ i) ↦ B p.1 p.2 := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Sigma.forall]
    constructor
    · intro h i j
      have hi := h i
      rw [← hSB i, mem_univ_pi] at hi
      exact hi j
    · intro h i
      rw [← hSB i, mem_univ_pi]
      exact fun j ↦ h i j
  change (Measure.pi fun _ : (Σ i, κ i) ↦ ν).map (fun x i (j : κ i) ↦ x ⟨i, j⟩) (univ.pi S) = _
  rw [Measure.map_apply hmeas
      (MeasurableSet.univ_pi fun i ↦ hSB i ▸ MeasurableSet.univ_pi (hBmeas i)),
    hpre, Measure.pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← hSB i, Measure.pi_pi]

end MeasureTheory
