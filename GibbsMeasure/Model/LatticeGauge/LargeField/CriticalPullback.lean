/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit

/-!
# Criticality along a local map of the fibres

T. Bałaban, CMP 102 (1985) 277–309, p. 299, (141): to see that `U_k` is critical one applies the
procedure at `U_k` instead of `U₀`, so the critical configuration of the new functional is `0`.
This file owns the abstract step. A map `r`, defined near `x'` on the class and fibre of a second
chart, differentiable within them at `x'`, with values in the class and fibre of the first chart
and the same action there, carries criticality of `r x'` to criticality of `x'`.

* `IsCriticalConfiguration.of_eventually_comp_coordinates`: the transport, into a class with
  coordinates `j`;
* `IsCriticalConfiguration.of_eventually_comp`: the case of the identity coordinates.
* `isCriticalConfiguration_of_eventually_comp_witness`: its premises together at a non-constant
  map and a non-constant action.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

/-- **Criticality pulls back along a local map of the fibres.** Let `x` be critical for `S` in
the class `R` with the data `V`, in the coordinates `j`. Let `r` send the points of the class
`R'` with the data `V'` near `x'` into `R` with the data `V`, with `S ∘ r = S'` there, `r x' = x`,
and `j ∘ r` differentiable within that set at `x'`. Then `x'` is critical for `S'` in `R'` with the
data `V'`. A curve of the second class and fibre through `x'` is sent to a curve of the first one
through `x`, with coordinates differentiable at `0` by the chain rule within the set. -/
theorem IsCriticalConfiguration.of_eventually_comp_coordinates {C E E' D D' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {j : C → E} {S : C → ℝ} {S' : E' → ℝ} {M : C → D} {M' : E' → D'} {R : Set C} {R' : Set E'}
    {V : D} {V' : D'} {x : C} {x' : E'} {r : E' → C}
    (h : IsCriticalConfiguration j S M R V x) (hx' : x' ∈ R') (hM' : M' x' = V')
    (hr : r x' = x)
    (hd : DifferentiableWithinAt ℝ (fun y ↦ j (r y)) {y | y ∈ R' ∧ M' y = V'} x')
    (he : ∀ᶠ y in 𝓝[{y | y ∈ R' ∧ M' y = V'}] x',
      r y ∈ R ∧ M (r y) = V ∧ S (r y) = S' y) :
    IsCriticalConfiguration id S' M' R' V' x' := by
  refine ⟨hx', hM', fun γ hγ hB hγd ↦ ?_⟩
  change DifferentiableAt ℝ γ 0 at hγd
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ {y | y ∈ R' ∧ M' y = V'} := hB
  have ht : Tendsto γ (𝓝 0) (𝓝[{y | y ∈ R' ∧ M' y = V'}] x') :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ ▸ hγd.continuousAt.tendsto, hm⟩
  have hc := hd.hasFDerivWithinAt.comp_hasDerivAt_of_eq 0 hγd.hasDerivAt hm hγ.symm
  have hh := h.2.2 (r ∘ γ) (by rw [Function.comp_apply, hγ, hr])
    ((ht.eventually he).mono fun _ hy ↦ ⟨hy.1, hy.2.1⟩) hc.differentiableAt
  exact hh.congr_of_eventuallyEq ((ht.eventually he).mono fun _ hy ↦ hy.2.2.symm)

/-- `IsCriticalConfiguration.of_eventually_comp_coordinates` for the identity coordinates: `r` is
differentiable within the class and fibre of the second chart at `x'`. -/
theorem IsCriticalConfiguration.of_eventually_comp {E E' D D' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {S : E → ℝ} {S' : E' → ℝ} {M : E → D} {M' : E' → D'} {R : Set E} {R' : Set E'}
    {V : D} {V' : D'} {x : E} {x' : E'} {r : E' → E}
    (h : IsCriticalConfiguration id S M R V x) (hx' : x' ∈ R') (hM' : M' x' = V')
    (hr : r x' = x) (hd : DifferentiableWithinAt ℝ r {y | y ∈ R' ∧ M' y = V'} x')
    (he : ∀ᶠ y in 𝓝[{y | y ∈ R' ∧ M' y = V'}] x',
      r y ∈ R ∧ M (r y) = V ∧ S (r y) = S' y) :
    IsCriticalConfiguration id S' M' R' V' x' := by
  exact h.of_eventually_comp_coordinates hx' hM' hr hd he

/-- **Witness of `IsCriticalConfiguration.of_eventually_comp`**, all its premises together at a
non-constant map and a non-constant action: `0` is critical for `x ↦ x²` on `ℝ` with the trivial
data (it is minimal), and `r y = 2 y` sends the class `(-1, 1)` into `ℝ` with
`(r y)² = 4 y²`; so `0` is critical for `y ↦ 4 y²` in `(-1, 1)`.
Exercises: (i) PREMISE SATISFIABILITY only; nothing is claimed about the lattice charts. -/
theorem isCriticalConfiguration_of_eventually_comp_witness :
    IsCriticalConfiguration id (fun y : ℝ ↦ 4 * y ^ 2) (fun _ ↦ ()) (Set.Ioo (-1) 1) () 0 := by
  have hmin : IsMinimalConfiguration (fun x : ℝ ↦ x ^ 2) (fun _ ↦ ()) Set.univ () 0 :=
    ⟨Set.mem_univ _, rfl, fun W _ _ ↦ by
      change (0 : ℝ) ^ 2 ≤ W ^ 2
      nlinarith [sq_nonneg W]⟩
  have h0 : IsCriticalConfiguration id (fun x : ℝ ↦ x ^ 2) (fun _ ↦ ()) Set.univ () 0 :=
    hmin.isCriticalConfiguration (S' := fun x ↦ x ^ 2) (fun _ ↦ rfl) (by fun_prop)
  refine h0.of_eventually_comp (r := fun y ↦ 2 * y) ⟨by norm_num, by norm_num⟩ rfl
    (by norm_num) ((differentiableAt_id.const_mul 2).differentiableWithinAt)
    (Eventually.of_forall fun y ↦ ⟨Set.mem_univ _, rfl, by ring⟩)

end LatticeGauge

/-- info:
'LatticeGauge.IsCriticalConfiguration.of_eventually_comp_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsCriticalConfiguration.of_eventually_comp_coordinates

/-- info:
'LatticeGauge.IsCriticalConfiguration.of_eventually_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsCriticalConfiguration.of_eventually_comp

/-- info:
'LatticeGauge.isCriticalConfiguration_of_eventually_comp_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_of_eventually_comp_witness
