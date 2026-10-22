/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Loop coordinates and leg permutations on products of an invariant measure

Let `G` be an additive commutative group with an s-finite measure `μ` invariant under translation
and negation (e.g. `volume` on a finite-dimensional real inner product space, once
`Mathlib.MeasureTheory.Measure.Haar.Unique` provides `IsNegInvariant`).

* **Loop coordinates.** `MeasurableEquiv.loopCoords : G × G × G × G ≃ᵐ G × G × G × G` is
  `(v, a, b, c) ↦ (v, v - a, v - a - b, v - a - b - c)`, with inverse
  `(ξ₁, ξ₂, ξ₃, ξ₄) ↦ (ξ₁, ξ₁ - ξ₂, ξ₂ - ξ₃, ξ₃ - ξ₄)` (`MeasurableEquiv.loopCoords_symm_apply`).
  It preserves `μ ⊗ μ ⊗ μ ⊗ μ` (`MeasureTheory.measurePreserving_loopCoords`): it is a tower of
  skew products of the maps `a ↦ v - a`. Hence `MeasureTheory.integral_comp_loopCoords` and
  `MeasureTheory.integrable_comp_loopCoords_iff`.
* **Conserved legs.** `conservedLegs z = ![a, b, c, -(a + b + c)]` for `z = (a, b, c)`; the legs
  sum to zero (`sum_conservedLegs`). For `σ : Equiv.Perm (Fin 4)`, the relabelling
  `MeasurableEquiv.conservedLegsPerm σ` satisfies
  `conservedLegs (conservedLegsPerm σ z) = conservedLegs z ∘ σ`
  (`MeasurableEquiv.conservedLegs_conservedLegsPerm`), is contravariant in `σ`
  (`MeasurableEquiv.conservedLegsPerm_mul`), and preserves `μ ⊗ μ ⊗ μ`
  (`MeasureTheory.measurePreserving_conservedLegsPerm`): it does so for the adjacent
  transpositions, which generate `Equiv.Perm (Fin 4)` as a monoid
  (`Equiv.Perm.mclosure_swap_castSucc_succ`). Hence, with no integrability hypothesis,
  `∫ z, f (conservedLegs z ∘ σ) = ∫ z, f (conservedLegs z)`
  (`MeasureTheory.integral_comp_conservedLegs_perm`), and the matching integrability statement
  `MeasureTheory.integrable_comp_conservedLegs_perm_iff`.

For `volume` on a finite-dimensional real inner product space `V`, the product `volume` on
`V × V × V × V` is definitionally `volume.prod (volume.prod (volume.prod volume))`, so every
statement applies with `μ := volume`.

## Searches

Mathlib `d13f23b7` has the two-variable shears (`MeasurableEquiv.shearAddRight`,
`MeasureTheory.measurePreserving_prod_add`, `measurePreserving_prod_sub`,
`measurePreserving_sub_left`), skew products (`MeasureTheory.MeasurePreserving.skew_product`) and
`measurePreserving_prodAssoc`, but no iterated difference map on `G × G × G × G` and no
relabelling of the legs of a sum-zero quadruple. Searched Mathlib and the carrier for
`loopCoords`, `conservedLegs`, `prodLeftComm`, `prodProdProdComm`: absent. The carrier's
`MeasureTheory.measurePreserving_pi_sum_inv_mul` (`GibbsMeasure/Mathlib/MeasureTheory/Group/Prod`)
is a different (Pi-indexed, multiplicative) shear.
-/

@[expose] public section

open MeasureTheory Measure

section Defs

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]

namespace MeasurableEquiv

/-- The loop change of variables `(v, a, b, c) ↦ (v, v - a, v - a - b, v - a - b - c)`, with
inverse `(ξ₁, ξ₂, ξ₃, ξ₄) ↦ (ξ₁, ξ₁ - ξ₂, ξ₂ - ξ₃, ξ₃ - ξ₄)`. -/
def loopCoords : G × G × G × G ≃ᵐ G × G × G × G where
  toFun z := (z.1, z.1 - z.2.1, z.1 - z.2.1 - z.2.2.1, z.1 - z.2.1 - z.2.2.1 - z.2.2.2)
  invFun ξ := (ξ.1, ξ.1 - ξ.2.1, ξ.2.1 - ξ.2.2.1, ξ.2.2.1 - ξ.2.2.2)
  left_inv z := by simp
  right_inv ξ := by simp
  measurable_toFun := by
    change Measurable fun z : G × G × G × G ↦
      (z.1, z.1 - z.2.1, z.1 - z.2.1 - z.2.2.1, z.1 - z.2.1 - z.2.2.1 - z.2.2.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun ξ : G × G × G × G ↦
      (ξ.1, ξ.1 - ξ.2.1, ξ.2.1 - ξ.2.2.1, ξ.2.2.1 - ξ.2.2.2)
    fun_prop

@[simp]
theorem loopCoords_apply (z : G × G × G × G) :
    loopCoords z = (z.1, z.1 - z.2.1, z.1 - z.2.1 - z.2.2.1, z.1 - z.2.1 - z.2.2.1 - z.2.2.2) :=
  rfl

@[simp]
theorem loopCoords_symm_apply (ξ : G × G × G × G) :
    loopCoords.symm ξ = (ξ.1, ξ.1 - ξ.2.1, ξ.2.1 - ξ.2.2.1, ξ.2.2.1 - ξ.2.2.2) :=
  rfl

end MeasurableEquiv

end Defs

section Legs

variable {G : Type*} [AddCommGroup G]

/-- The four legs `(a, b, c, -(a + b + c))` of a quadruple with zero sum, parametrized by its
first three legs. -/
def conservedLegs (z : G × G × G) : Fin 4 → G := ![z.1, z.2.1, z.2.2, -(z.1 + z.2.1 + z.2.2)]

@[simp] theorem conservedLegs_zero (z : G × G × G) : conservedLegs z 0 = z.1 := rfl

@[simp] theorem conservedLegs_one (z : G × G × G) : conservedLegs z 1 = z.2.1 := rfl

@[simp] theorem conservedLegs_two (z : G × G × G) : conservedLegs z 2 = z.2.2 := rfl

@[simp] theorem conservedLegs_three (z : G × G × G) :
    conservedLegs z 3 = -(z.1 + z.2.1 + z.2.2) := rfl

/-- The legs of `conservedLegs z` sum to zero. -/
theorem sum_conservedLegs (z : G × G × G) : ∑ i, conservedLegs z i = 0 := by
  simp [Fin.sum_univ_four]

theorem conservedLegs_injective : Function.Injective (conservedLegs : G × G × G → Fin 4 → G) :=
  fun _ _ h ↦ Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

/-- Relabelling the legs by `σ` keeps the sum zero, so the relabelled legs are again of the form
`conservedLegs`, with first three legs `conservedLegs z (σ 0)`, `conservedLegs z (σ 1)`,
`conservedLegs z (σ 2)`. -/
theorem conservedLegs_comp_perm (σ : Equiv.Perm (Fin 4)) (z : G × G × G) :
    conservedLegs (conservedLegs z (σ 0), conservedLegs z (σ 1), conservedLegs z (σ 2)) =
      conservedLegs z ∘ σ := by
  have h : ∑ i, conservedLegs z (σ i) = 0 := by
    rw [Equiv.sum_comp σ (conservedLegs z)]; exact sum_conservedLegs z
  rw [Fin.sum_univ_four] at h
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact neg_eq_of_add_eq_zero_right h

theorem measurable_conservedLegs [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] :
    Measurable (conservedLegs : G × G × G → Fin 4 → G) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  fin_cases i
  exacts [measurable_fst, measurable_snd.fst, measurable_snd.snd,
    (by fun_prop : Measurable fun z : G × G × G ↦ -(z.1 + z.2.1 + z.2.2))]

end Legs

namespace MeasurableEquiv

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]

/-- Relabelling the legs of `conservedLegs` by a permutation `σ`, as a measurable equivalence of
`G × G × G`: `conservedLegs (conservedLegsPerm σ z) = conservedLegs z ∘ σ`. -/
def conservedLegsPerm (σ : Equiv.Perm (Fin 4)) : G × G × G ≃ᵐ G × G × G where
  toFun z := (conservedLegs z (σ 0), conservedLegs z (σ 1), conservedLegs z (σ 2))
  invFun z := (conservedLegs z (σ⁻¹ 0), conservedLegs z (σ⁻¹ 1), conservedLegs z (σ⁻¹ 2))
  left_inv z := conservedLegs_injective <| by
    rw [conservedLegs_comp_perm, conservedLegs_comp_perm]; ext; simp
  right_inv z := conservedLegs_injective <| by
    rw [conservedLegs_comp_perm, conservedLegs_comp_perm]; ext; simp
  measurable_toFun := by
    have := measurable_conservedLegs (G := G)
    exact ((measurable_pi_apply _).comp this).prodMk
      (((measurable_pi_apply _).comp this).prodMk ((measurable_pi_apply _).comp this))
  measurable_invFun := by
    have := measurable_conservedLegs (G := G)
    exact ((measurable_pi_apply _).comp this).prodMk
      (((measurable_pi_apply _).comp this).prodMk ((measurable_pi_apply _).comp this))

theorem conservedLegsPerm_apply (σ : Equiv.Perm (Fin 4)) (z : G × G × G) :
    conservedLegsPerm σ z =
      (conservedLegs z (σ 0), conservedLegs z (σ 1), conservedLegs z (σ 2)) :=
  rfl

@[simp]
theorem conservedLegsPerm_symm (σ : Equiv.Perm (Fin 4)) :
    (conservedLegsPerm σ).symm = conservedLegsPerm (G := G) σ⁻¹ :=
  rfl

@[simp]
theorem conservedLegs_conservedLegsPerm (σ : Equiv.Perm (Fin 4)) (z : G × G × G) :
    conservedLegs (conservedLegsPerm σ z) = conservedLegs z ∘ σ :=
  conservedLegs_comp_perm σ z

theorem conservedLegsPerm_mul (σ τ : Equiv.Perm (Fin 4)) :
    conservedLegsPerm (G := G) (σ * τ) = (conservedLegsPerm σ).trans (conservedLegsPerm τ) :=
  MeasurableEquiv.ext <| funext fun _ ↦ conservedLegs_injective (by simp [Function.comp_assoc])

@[simp]
theorem conservedLegsPerm_one : conservedLegsPerm (G := G) 1 = MeasurableEquiv.refl _ :=
  MeasurableEquiv.ext <| funext fun _ ↦ conservedLegs_injective (by simp)

end MeasurableEquiv

open MeasurableEquiv

namespace MeasureTheory

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The loop coordinates preserve `μ ⊗ μ ⊗ μ ⊗ μ`. -/
theorem measurePreserving_loopCoords :
    MeasurePreserving loopCoords (μ.prod (μ.prod (μ.prod μ))) (μ.prod (μ.prod (μ.prod μ))) := by
  have h₃ (w : G) : MeasurePreserving (fun p : G × G ↦ (w - p.1, w - p.1 - p.2))
      (μ.prod μ) (μ.prod μ) :=
    (measurePreserving_sub_left μ w).skew_product (g := fun b c ↦ w - b - c) (by fun_prop)
      (ae_of_all _ fun b ↦ (measurePreserving_sub_left μ (w - b)).map_eq)
  have h₂ (v : G) : MeasurePreserving
      (fun p : G × G × G ↦ (v - p.1, v - p.1 - p.2.1, v - p.1 - p.2.1 - p.2.2))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (measurePreserving_sub_left μ v).skew_product
      (g := fun (a : G) (r : G × G) ↦ (v - a - r.1, v - a - r.1 - r.2)) (by fun_prop)
      (ae_of_all _ fun a ↦ (h₃ (v - a)).map_eq)
  exact (MeasurePreserving.id μ).skew_product
    (g := fun (v : G) (r : G × G × G) ↦ (v - r.1, v - r.1 - r.2.1, v - r.1 - r.2.1 - r.2.2))
    (by fun_prop) (ae_of_all _ fun v ↦ (h₂ v).map_eq)

/-- Change of variables to loop coordinates, with no integrability hypothesis. -/
theorem integral_comp_loopCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G × G × G × G → E) :
    ∫ z, f (loopCoords z) ∂(μ.prod (μ.prod (μ.prod μ))) =
      ∫ ξ, f ξ ∂(μ.prod (μ.prod (μ.prod μ))) :=
  (measurePreserving_loopCoords μ).integral_comp' f

theorem integrable_comp_loopCoords_iff {E : Type*} [NormedAddCommGroup E]
    {f : G × G × G × G → E} :
    Integrable (f ∘ loopCoords) (μ.prod (μ.prod (μ.prod μ))) ↔
      Integrable f (μ.prod (μ.prod (μ.prod μ))) :=
  (measurePreserving_loopCoords μ).integrable_comp_emb loopCoords.measurableEmbedding

/-- Relabelling the legs of `conservedLegs` preserves `μ ⊗ μ ⊗ μ`. -/
theorem measurePreserving_conservedLegsPerm (σ : Equiv.Perm (Fin 4)) :
    MeasurePreserving (conservedLegsPerm σ) (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 ↦ Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | one => rw [conservedLegsPerm_one]; exact MeasurePreserving.id _
  | mul σ τ _ _ hσ hτ =>
    rw [conservedLegsPerm_mul]
    exact hτ.comp hσ
  | mem σ hσ =>
    obtain ⟨i, rfl⟩ := hσ
    fin_cases i
    · change MeasurePreserving (conservedLegsPerm (Equiv.swap 0 1)) _ _
      have : ⇑(conservedLegsPerm (G := G) (Equiv.swap 0 1)) = fun z ↦ (z.2.1, z.1, z.2.2) :=
        funext fun z ↦ by simp [conservedLegsPerm_apply, Equiv.swap_apply_def]
      rw [this]
      exact (measurePreserving_prodAssoc μ μ μ).comp
        ((measurePreserving_swap.prod (MeasurePreserving.id μ)).comp
          ((measurePreserving_prodAssoc μ μ μ).symm MeasurableEquiv.prodAssoc))
    · change MeasurePreserving (conservedLegsPerm (Equiv.swap 1 2)) _ _
      have : ⇑(conservedLegsPerm (G := G) (Equiv.swap 1 2)) = fun z ↦ (z.1, z.2.2, z.2.1) :=
        funext fun z ↦ by simp [conservedLegsPerm_apply, Equiv.swap_apply_def]
      rw [this]
      exact (MeasurePreserving.id μ).prod measurePreserving_swap
    · change MeasurePreserving (conservedLegsPerm (Equiv.swap 2 3)) _ _
      have : ⇑(conservedLegsPerm (G := G) (Equiv.swap 2 3)) =
          fun z ↦ (z.1, z.2.1, -(z.1 + z.2.1) - z.2.2) :=
        funext fun z ↦ by
          simp only [conservedLegsPerm_apply, Equiv.swap_apply_def]
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, conservedLegs_zero, conservedLegs_one,
            conservedLegs_three, Prod.mk.injEq, true_and]
          abel
      rw [this]
      refine (MeasurePreserving.id μ).skew_product
        (g := fun (a : G) (r : G × G) ↦ (r.1, -(a + r.1) - r.2)) (by fun_prop)
        (ae_of_all _ fun a ↦ ?_)
      exact ((MeasurePreserving.id μ).skew_product (g := fun b c ↦ -(a + b) - c) (by fun_prop)
        (ae_of_all _ fun b ↦ (measurePreserving_sub_left μ (-(a + b))).map_eq)).map_eq

/-- **Leg permutation invariance**: for every `f` and every `σ : Equiv.Perm (Fin 4)`,
`∫ z, f (conservedLegs z ∘ σ) = ∫ z, f (conservedLegs z)`, with no integrability hypothesis. -/
theorem integral_comp_conservedLegs_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm (Fin 4)) (f : (Fin 4 → G) → E) :
    ∫ z, f (conservedLegs z ∘ σ) ∂(μ.prod (μ.prod μ)) =
      ∫ z, f (conservedLegs z) ∂(μ.prod (μ.prod μ)) := by
  simpa using (measurePreserving_conservedLegsPerm μ σ).integral_comp' (f ∘ conservedLegs)

theorem integrable_comp_conservedLegs_perm_iff {E : Type*} [NormedAddCommGroup E]
    (σ : Equiv.Perm (Fin 4)) {f : (Fin 4 → G) → E} :
    Integrable (fun z ↦ f (conservedLegs z ∘ σ)) (μ.prod (μ.prod μ)) ↔
      Integrable (fun z ↦ f (conservedLegs z)) (μ.prod (μ.prod μ)) := by
  have := (measurePreserving_conservedLegsPerm μ σ).integrable_comp_emb
    (conservedLegsPerm σ).measurableEmbedding (g := f ∘ conservedLegs)
  simpa [Function.comp_def] using this

end MeasureTheory
