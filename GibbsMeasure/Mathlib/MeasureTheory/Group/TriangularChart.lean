/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.CommonFibre
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Common-fibre charts of triangular averages

A group-valued average `M : (C → G) × (Fr → G) → (C → G)` is **triangular**
(`triangularAverage A B`) if the value on the coarse link `c` is `A_c(f) · u_c · B_c(f)`: one
distinguished fine link `u_c` per coarse link, entering once, the other (free) links `f` entering
through `A_c`, `B_c` and no distinguished link entering any other coarse value. For a measure `ν`
on `G` invariant under left and right translations (the Haar measure of a compact group), the
chart `Θ(V, f) = (A(f)⁻¹ V B(f)⁻¹, f)` (`triangularChart`)
* solves the constraint: `M (Θ (V, f)) = V` (`triangularAverage_triangularChart`);
* preserves the product measure `ν^C ⊗ λ` (`measurePreserving_triangularChart`): translating
  the distinguished links by the free ones does not change Haar measure;
* hence is a common-fibre chart in the sense of `MeasureTheory.Measure.fibreKernel`: the
  constrained integrals at every coarse field `V` are integrals over the same skeleton `λ` of the
  free links, with the full mass on the exact fibre `M⁻¹{V}`
  (`fibreKernel_triangularChart_apply_preimage_singleton`,
  `lintegral_eq_lintegral_fibreKernel_triangularChart`). This is the common-fibre chart of the
  constraint `δ(M(U) V⁻¹)` of CMP 119 (1988) 243, (2.21) (research note RS5 `kernels.md`
  Theorem 4.2) for triangular averages, global in `V`.

**Scope.** The transport along the straight path of each coarse link (the factor `U(c)` of the
carrier's `torusSpecialUnitaryBlockAverageMap`) is triangular. The full block average
`exp(i Y₀(U)) U(c)` is not: the generator `Y₀` of the double-contour average reads the
distinguished link too. For it no chart into the small-plaquette support can be global in `V`
(research note RS12 `notes_measure_bridge.md` Theorem 2.1); its chart is local, with a positive
Jacobian, and is consumed in that form by `MeasureTheory.Measure.lintegral_restrict_eq_of_chart`.

**Exterior-independent cutoffs** (`IsFibreCutoff`): a cutoff `E` of the fine fields whose
pull-back by the chart is `univ × S` restricts every fibre kernel to the same skeleton `λ|_S`
(`fibreKernel_restrict_of_isFibreCutoff`); cutoffs reading only the free links are such
(`isFibreCutoff_triangularChart`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {G C Fr : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-! ### Triangular averages and their charts -/

/-- **A triangular average**: the coarse value on `c` is `A_c(f) · u_c · B_c(f)`. -/
def triangularAverage (A B : C → (Fr → G) → G) (q : (C → G) × (Fr → G)) : C → G :=
  fun c ↦ A c q.2 * q.1 c * B c q.2

/-- **The chart of a triangular average**: `Θ(V, f) = (A(f)⁻¹ V B(f)⁻¹, f)`. -/
def triangularChart (A B : C → (Fr → G) → G) (p : (C → G) × (Fr → G)) : (C → G) × (Fr → G) :=
  (fun c ↦ (A c p.2)⁻¹ * p.1 c * (B c p.2)⁻¹, p.2)

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **The chart solves the constraint**: `M (Θ (V, f)) = V`. -/
theorem triangularAverage_triangularChart (A B : C → (Fr → G) → G) (p : (C → G) × (Fr → G)) :
    triangularAverage A B (triangularChart A B p) = p.1 := by
  funext c
  simp [triangularAverage, triangularChart, mul_assoc]

theorem measurable_triangularChart {A B : C → (Fr → G) → G} (hA : ∀ c, Measurable (A c))
    (hB : ∀ c, Measurable (B c)) : Measurable (triangularChart A B) := by
  refine Measurable.prodMk (Measurable.of_eval fun c ↦ ?_) measurable_snd
  exact (((hA c).comp measurable_snd).inv.mul
    ((measurable_pi_apply c).comp measurable_fst)).mul ((hB c).comp measurable_snd).inv

omit [MeasurableInv G] in
theorem measurable_triangularAverage {A B : C → (Fr → G) → G} (hA : ∀ c, Measurable (A c))
    (hB : ∀ c, Measurable (B c)) : Measurable (triangularAverage A B) :=
  Measurable.of_eval fun c ↦ (((hA c).comp measurable_snd).mul
    ((measurable_pi_apply c).comp measurable_fst)).mul ((hB c).comp measurable_snd)

variable (ν : Measure G) [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

omit [MeasurableInv G] in
/-- **Two-sided translations preserve a bi-invariant measure.** -/
theorem map_mul_mul_eq_self (a b : G) : ν.map (fun x ↦ a * x * b) = ν := by
  have h : (fun x ↦ a * x * b) = (· * b) ∘ (a * ·) := rfl
  rw [h, ← Measure.map_map (measurable_mul_const b) (measurable_const_mul a),
    map_mul_left_eq_self, map_mul_right_eq_self]

variable [Fintype C] [SigmaFinite ν]

/-- **The chart preserves the product measure** `ν^C ⊗ λ`. -/
theorem measurePreserving_triangularChart {A B : C → (Fr → G) → G}
    (hA : ∀ c, Measurable (A c)) (hB : ∀ c, Measurable (B c)) (lam : Measure (Fr → G))
    [SFinite lam] :
    MeasurePreserving (triangularChart A B) ((Measure.pi fun _ : C ↦ ν).prod lam)
      ((Measure.pi fun _ : C ↦ ν).prod lam) := by
  -- in the order (free, distinguished) the chart is a skew product over the identity
  have hg : Measurable (Function.uncurry fun (f : Fr → G) (u : C → G) ↦
      fun c ↦ (A c f)⁻¹ * u c * (B c f)⁻¹) :=
    Measurable.of_eval fun c ↦ (((hA c).comp measurable_fst).inv.mul
      ((measurable_pi_apply c).comp measurable_snd)).mul ((hB c).comp measurable_fst).inv
  have hskew : MeasurePreserving (fun p : (Fr → G) × (C → G) ↦
      (p.1, fun c ↦ (A c p.1)⁻¹ * p.2 c * (B c p.1)⁻¹))
      (lam.prod (Measure.pi fun _ : C ↦ ν)) (lam.prod (Measure.pi fun _ : C ↦ ν)) := by
    refine (MeasurePreserving.id lam).skew_product hg (Filter.Eventually.of_forall fun f ↦ ?_)
    exact (measurePreserving_pi (fun _ : C ↦ ν) (fun _ : C ↦ ν) fun c ↦
      ⟨(measurable_const_mul _).mul_const _, map_mul_mul_eq_self ν _ _⟩).map_eq
  have hcomp : triangularChart A B = Prod.swap ∘ (fun p : (Fr → G) × (C → G) ↦
      (p.1, fun c ↦ (A c p.1)⁻¹ * p.2 c * (B c p.1)⁻¹)) ∘ Prod.swap := rfl
  rw [hcomp]
  exact (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap

/-! ### The common-fibre kernel of a triangular average -/

omit [Fintype C] in
/-- **The constrained kernel of a triangular average has full mass on every fibre**: at every
coarse field `V`, the kernel `λ.map (Θ (V, ·))` gives the exact fibre `M⁻¹{V}` the mass
`λ(univ)`. -/
theorem fibreKernel_triangularChart_apply_preimage_singleton [Countable C]
    [MeasurableSingletonClass G] {A B : C → (Fr → G) → G} (hA : ∀ c, Measurable (A c)) (hB : ∀ c, Measurable (B c))
    (lam : Measure (Fr → G)) [SFinite lam] (V : C → G) :
    Measure.fibreKernel (triangularChart A B) lam V (triangularAverage A B ⁻¹' {V}) =
      lam univ :=
  Measure.fibreKernel_apply_preimage_singleton (measurable_triangularChart hA hB) lam
    (measurable_triangularAverage hA hB)
    (fun V f ↦ triangularAverage_triangularChart A B (V, f)) V

/-- **Constrained integrals of a triangular average over the common skeleton**: for the product
measure `ν^C ⊗ λ` of the fine fields, `∫ h = ∫ ν^C(dV) ∫ λ(df) h(Θ(V, f))`. -/
theorem lintegral_eq_lintegral_fibreKernel_triangularChart {A B : C → (Fr → G) → G}
    (hA : ∀ c, Measurable (A c)) (hB : ∀ c, Measurable (B c)) (lam : Measure (Fr → G))
    [SFinite lam] {h : (C → G) × (Fr → G) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂(Measure.pi fun _ : C ↦ ν).prod lam =
      ∫⁻ V, ∫⁻ f, h (triangularChart A B (V, f)) ∂lam ∂Measure.pi fun _ : C ↦ ν :=
  (Measure.lintegral_eq_lintegral_fibreKernel (measurable_triangularChart hA hB)
    (Measure.pi fun _ : C ↦ ν) lam
    (measurePreserving_triangularChart ν hA hB lam).map_eq.symm hh).2

/-! ### Exterior-independent cutoffs -/

variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace F]

/-- **An exterior-independent cutoff** for a chart `Θ`: `Θ (y, ξ) ∈ E` iff `ξ ∈ S`, for every
exterior `y`. -/
def IsFibreCutoff (Θ : Y × F → X) (E : Set X) (S : Set F) : Prop :=
  ∀ y ξ, Θ (y, ξ) ∈ E ↔ ξ ∈ S

/-- **An exterior-independent cutoff restricts every fibre kernel to the same skeleton**
`λ|_S`. -/
theorem fibreKernel_restrict_of_isFibreCutoff {Θ : Y × F → X} (hΘ : Measurable Θ)
    (lam : Measure F) [SFinite lam] {E : Set X} (hE : MeasurableSet E) {S : Set F}
    (hS : IsFibreCutoff Θ E S) (y : Y) :
    (Measure.fibreKernel Θ lam y).restrict E = Measure.fibreKernel Θ (lam.restrict S) y := by
  have hm : Measurable fun ξ ↦ Θ (y, ξ) := hΘ.comp measurable_prodMk_left
  rw [Measure.fibreKernel_apply hΘ, Measure.fibreKernel_apply hΘ, Measure.restrict_map hm hE]
  congr 2
  ext ξ
  exact hS y ξ

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Fintype C] in
/-- **Cutoffs reading only the free links are exterior-independent** for a triangular chart. -/
theorem isFibreCutoff_triangularChart (A B : C → (Fr → G) → G) (S : Set (Fr → G)) :
    IsFibreCutoff (triangularChart A B) {x | x.2 ∈ S} S :=
  fun _ _ ↦ Iff.rfl

end MeasureTheory
