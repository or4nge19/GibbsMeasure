/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Integration by parts along one-parameter groups of measure-preserving maps

Let `ϕ : ℝ → α → α` be a one-parameter group of maps preserving a finite measure `μ`
(`ϕ (s + t) = ϕ s ∘ ϕ t`). If `f` is integrable and `t ↦ f (ϕ t x)` has derivative `f' x` at
`0` for every `x`, with `f'` bounded, then `∫ f' dμ = 0`
(`MeasureTheory.integral_eq_zero_of_hasDerivAt_flow`): `t ↦ ∫ f ∘ ϕ t dμ` is constant, and it may
be differentiated under the integral because the group law moves the derivative at `0` to every
time, `d/ds f (ϕ s x) = f' (ϕ s x)`, bounded by the bound of `f'`. The derivative `f'` is
measurable without hypothesis, as a limit of slopes (`aestronglyMeasurable_of_hasDerivAt_flow`).

On a group with a left-invariant finite measure (a Haar probability on a compact group), left
multiplication by a one-parameter subgroup `γ : AddChar ℝ G` is such a group of maps. This is
**integration by parts on a compact group**: the derivation `(X f) g = d/dt f (γ t * g)|₀`
integrates to zero (`integral_eq_zero_of_hasDerivAt_mul_left`) and is antisymmetric,
`∫ (X f) h = -∫ f (X h)` (`integral_deriv_mul_eq_neg_of_mul_left`). With right multiplication
and a right-invariant measure (every Haar measure on a compact group) the same holds for
`d/dt f (g * γ t)|₀` (`integral_eq_zero_of_hasDerivAt_mul_right`,
`integral_deriv_mul_eq_neg_of_mul_right`). It is the Schwinger–Dyson identity of a lattice gauge
theory once `h` is the Boltzmann weight of the Haar prior.
-/

public section

open Filter Topology

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The derivative at `0` along a family of measure-preserving maps is measurable: it is the limit
of the slopes `t⁻¹ • (f (ϕ t x) - f (ϕ 0 x))`. -/
theorem aestronglyMeasurable_of_hasDerivAt_flow {ϕ : ℝ → α → α}
    (hμ : ∀ t, MeasurePreserving (ϕ t) μ μ) {f f' : α → E} (hf : AEStronglyMeasurable f μ)
    (hf' : ∀ x, HasDerivAt (fun t ↦ f (ϕ t x)) (f' x) 0) : AEStronglyMeasurable f' μ := by
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
    (f := fun t x ↦ slope (fun s ↦ f (ϕ s x)) 0 t) (fun t ↦ ?_)
    (ae_of_all _ fun x ↦ hasDerivAt_iff_tendsto_slope.1 (hf' x))
  simp only [slope_def_module]
  exact ((hf.comp_measurePreserving (hμ t)).sub (hf.comp_measurePreserving (hμ 0))).const_smul _

/-- **The generator of a measure-preserving one-parameter group integrates to zero.** For a finite
measure `μ` preserved by every `ϕ t`, `ϕ (s + t) = ϕ s ∘ ϕ t`, an integrable `f` whose orbits
`t ↦ f (ϕ t x)` have derivative `f' x` at `0`, with `f'` bounded, `∫ f' dμ = 0`. -/
theorem integral_eq_zero_of_hasDerivAt_flow [IsFiniteMeasure μ] {ϕ : ℝ → α → α}
    (hϕ : ∀ s t x, ϕ (s + t) x = ϕ s (ϕ t x)) (hμ : ∀ t, MeasurePreserving (ϕ t) μ μ)
    {f f' : α → E} (hf : Integrable f μ) (hf' : ∀ x, HasDerivAt (fun t ↦ f (ϕ t x)) (f' x) 0)
    {C : ℝ} (hC : ∀ x, ‖f' x‖ ≤ C) : ∫ x, f' x ∂μ = 0 := by
  have hm := aestronglyMeasurable_of_hasDerivAt_flow hμ hf.aestronglyMeasurable hf'
  have hcomp (t : ℝ) {g : α → E} (hg : AEStronglyMeasurable g μ) :
      ∫ x, g (ϕ t x) ∂μ = ∫ x, g x ∂μ := by
    have hg' : AEStronglyMeasurable g (Measure.map (ϕ t) μ) := by rwa [(hμ t).map_eq]
    rw [← integral_map (hμ t).measurable.aemeasurable hg', (hμ t).map_eq]
  have hd (x : α) (t : ℝ) : HasDerivAt (fun s ↦ f (ϕ s x)) (f' (ϕ t x)) t := by
    have h := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hf' (ϕ t x))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [← hϕ, sub_add_cancel]
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ))
    (F := fun t x ↦ f (ϕ t x)) (F' := fun t x ↦ f' (ϕ t x)) (bound := fun _ ↦ C) univ_mem
    (Eventually.of_forall fun t ↦ hf.aestronglyMeasurable.comp_measurePreserving (hμ t))
    ((hμ 0).integrable_comp_of_integrable hf) (hm.comp_measurePreserving (hμ 0))
    (ae_of_all _ fun x t _ ↦ hC _) (integrable_const C) (ae_of_all _ fun x t _ ↦ hd x t)
  have hconst : (fun t ↦ ∫ x, f (ϕ t x) ∂μ) = fun _ ↦ ∫ x, f x ∂μ :=
    funext fun t ↦ hcomp t hf.aestronglyMeasurable
  rw [hconst] at h
  rw [← hcomp 0 hm]
  exact h.unique (hasDerivAt_const _ _)

/-- **Antisymmetry of the generator** of a measure-preserving one-parameter group (`ϕ 0 = id`):
for bounded `f`, `g` with bounded derivatives `f'`, `g'` at `0` along the orbits,
`∫ f' * g dμ = -∫ f * g' dμ`. -/
theorem integral_deriv_mul_eq_neg_of_hasDerivAt_flow [IsFiniteMeasure μ] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {ϕ : ℝ → α → α}
    (hϕ : ∀ s t x, ϕ (s + t) x = ϕ s (ϕ t x)) (hϕ₀ : ∀ x, ϕ 0 x = x)
    (hμ : ∀ t, MeasurePreserving (ϕ t) μ μ) {f f' g g' : α → 𝔸}
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf' : ∀ x, HasDerivAt (fun t ↦ f (ϕ t x)) (f' x) 0)
    (hg' : ∀ x, HasDerivAt (fun t ↦ g (ϕ t x)) (g' x) 0) {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C)
    (hg : ∀ x, ‖g x‖ ≤ C) (hfC : ∀ x, ‖f' x‖ ≤ C) (hgC : ∀ x, ‖g' x‖ ≤ C) :
    ∫ x, f' x * g x ∂μ = -∫ x, f x * g' x ∂μ := by
  have hf'm := aestronglyMeasurable_of_hasDerivAt_flow hμ hfm hf'
  have hg'm := aestronglyMeasurable_of_hasDerivAt_flow hμ hgm hg'
  have hb {u v : α → 𝔸} (hu : ∀ x, ‖u x‖ ≤ C) (hv : ∀ x, ‖v x‖ ≤ C) (x : α) :
      ‖u x * v x‖ ≤ C * C :=
    (norm_mul_le _ _).trans
      (mul_le_mul (hu x) (hv x) (norm_nonneg _) ((norm_nonneg _).trans (hu x)))
  have h1 : Integrable (fun x ↦ f' x * g x) μ :=
    .of_bound (hf'm.mul hgm) _ (ae_of_all _ (hb hfC hg))
  have h2 : Integrable (fun x ↦ f x * g' x) μ :=
    .of_bound (hfm.mul hg'm) _ (ae_of_all _ (hb hf hgC))
  have h := integral_eq_zero_of_hasDerivAt_flow hϕ hμ (f := fun x ↦ f x * g x)
    (.of_bound (hfm.mul hgm) _ (ae_of_all _ (hb hf hg)))
    (fun x ↦ by simpa only [hϕ₀] using (hf' x).fun_mul (hg' x))
    (C := C * C + C * C) fun x ↦ (norm_add_le _ _).trans (add_le_add (hb hfC hg x) (hb hf hgC x))
  rw [integral_add h1 h2] at h
  exact eq_neg_of_add_eq_zero_left h

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
  [IsFiniteMeasure μ]

/-- **Haar integration by parts.** For a left-invariant finite measure (a Haar probability on a
compact group) and a one-parameter subgroup `γ`, the derivation `d/dt f (γ t * g)|₀` of an
integrable `f`, when it exists and is bounded, integrates to zero. -/
theorem integral_eq_zero_of_hasDerivAt_mul_left [μ.IsMulLeftInvariant] (γ : AddChar ℝ G)
    {f f' : G → E} (hf : Integrable f μ) (hf' : ∀ g, HasDerivAt (fun t ↦ f (γ t * g)) (f' g) 0)
    {C : ℝ} (hC : ∀ g, ‖f' g‖ ≤ C) : ∫ g, f' g ∂μ = 0 :=
  integral_eq_zero_of_hasDerivAt_flow (ϕ := fun t g ↦ γ t * g)
    (fun s t g ↦ by simp only [AddChar.map_add_eq_mul, mul_assoc])
    (fun t ↦ measurePreserving_mul_left μ (γ t)) hf hf' hC

/-- **Haar integration by parts** for the derivation `d/dt f (g * γ t)|₀`, against a
right-invariant finite measure (every Haar measure on a compact group). -/
theorem integral_eq_zero_of_hasDerivAt_mul_right [μ.IsMulRightInvariant] (γ : AddChar ℝ G)
    {f f' : G → E} (hf : Integrable f μ) (hf' : ∀ g, HasDerivAt (fun t ↦ f (g * γ t)) (f' g) 0)
    {C : ℝ} (hC : ∀ g, ‖f' g‖ ≤ C) : ∫ g, f' g ∂μ = 0 :=
  integral_eq_zero_of_hasDerivAt_flow (ϕ := fun t g ↦ g * γ t)
    (fun s t g ↦ by simp only [mul_assoc, ← AddChar.map_add_eq_mul, add_comm])
    (fun t ↦ measurePreserving_mul_right μ (γ t)) hf hf' hC

/-- **Antisymmetry of the Haar derivation** `X f = d/dt f (γ t * ·)|₀`:
`∫ (X f) * h dμ = -∫ f * (X h) dμ` for bounded `f`, `h` with bounded derivations. -/
theorem integral_deriv_mul_eq_neg_of_mul_left [μ.IsMulLeftInvariant] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] (γ : AddChar ℝ G) {f f' h h' : G → 𝔸} (hfm : AEStronglyMeasurable f μ)
    (hhm : AEStronglyMeasurable h μ) (hf' : ∀ g, HasDerivAt (fun t ↦ f (γ t * g)) (f' g) 0)
    (hh' : ∀ g, HasDerivAt (fun t ↦ h (γ t * g)) (h' g) 0) {C : ℝ} (hf : ∀ g, ‖f g‖ ≤ C)
    (hh : ∀ g, ‖h g‖ ≤ C) (hfC : ∀ g, ‖f' g‖ ≤ C) (hhC : ∀ g, ‖h' g‖ ≤ C) :
    ∫ g, f' g * h g ∂μ = -∫ g, f g * h' g ∂μ :=
  integral_deriv_mul_eq_neg_of_hasDerivAt_flow (ϕ := fun t g ↦ γ t * g)
    (fun s t g ↦ by simp only [AddChar.map_add_eq_mul, mul_assoc]) (fun g ↦ by simp)
    (fun t ↦ measurePreserving_mul_left μ (γ t)) hfm hhm hf' hh' hf hh hfC hhC

/-- **Antisymmetry of the Haar derivation** `d/dt f (· * γ t)|₀` against a right-invariant
finite measure. -/
theorem integral_deriv_mul_eq_neg_of_mul_right [μ.IsMulRightInvariant] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (γ : AddChar ℝ G) {f f' h h' : G → 𝔸}
    (hfm : AEStronglyMeasurable f μ) (hhm : AEStronglyMeasurable h μ)
    (hf' : ∀ g, HasDerivAt (fun t ↦ f (g * γ t)) (f' g) 0)
    (hh' : ∀ g, HasDerivAt (fun t ↦ h (g * γ t)) (h' g) 0) {C : ℝ} (hf : ∀ g, ‖f g‖ ≤ C)
    (hh : ∀ g, ‖h g‖ ≤ C) (hfC : ∀ g, ‖f' g‖ ≤ C) (hhC : ∀ g, ‖h' g‖ ≤ C) :
    ∫ g, f' g * h g ∂μ = -∫ g, f g * h' g ∂μ :=
  integral_deriv_mul_eq_neg_of_hasDerivAt_flow (ϕ := fun t g ↦ g * γ t)
    (fun s t g ↦ by simp only [mul_assoc, ← AddChar.map_add_eq_mul, add_comm]) (fun g ↦ by simp)
    (fun t ↦ measurePreserving_mul_right μ (γ t)) hfm hhm hf' hh' hf hh hfC hhC

end Group

end MeasureTheory
