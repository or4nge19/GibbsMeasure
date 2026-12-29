/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit

/-!
# Criticality in a larger class near the configuration

T. Bałaban, CMP 102 (1985) 277–309, Theorem 1, p. 279: the minimal orbit of the space (8) is the
unique critical orbit of the space (6) for every `ε₀` with `B₃ ε₁ ≤ ε₀ ≤ a₀`. Criticality in the
class (6) at `ε₀` is stationarity along the curves that stay in that class and in the fibre of the
data (`IsCriticalConfiguration`); it passes DOWN to smaller classes containing the configuration
(`IsCriticalConfiguration.mono`). This file proves the passage UP to a larger class when, near the
configuration in the coordinates, the larger class and the fibre lie in the smaller class (for a
strict class, which is open, at a configuration inside it).

* `IsCriticalConfiguration.of_subset_of_mem_nhds`: criticality in `R` gives criticality in every
  `R' ⊇ R` such that, on a neighbourhood of the coordinates of the configuration, the fields of `R'`
  in the fibre lie in `R`.
* `isCriticalConfiguration_univ_sq_witness`: its premises together, at `x ↦ x²` on `ℝ` with
  `R = (-1, 1) ≠ R' = ℝ`.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge
/-- **Criticality passes to a larger class that agrees with the smaller one near the
configuration** (the criticality clause of CMP 102b Theorem 1, p. 279, at every `ε₀ ≥ B₃ ε₁`):
if `U` is critical for `S` in the class `R` with the data `V` (in the coordinates `j`), `R ⊆ R'`,
and on a neighbourhood `O` of `j U` every field of `R'` with the data `V` lies in `R`, then `U` is
critical in `R'`. A curve through `U` differentiable at `0` in the coordinates is continuous there,
so near `0` its coordinates stay in `O`; if it stays in `R'` and in the fibre, it stays in `R`. -/
theorem IsCriticalConfiguration.of_subset_of_mem_nhds {C D E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {j : C → E} {S : C → ℝ} {M : C → D} {R R' : Set C} {V : D} {U : C}
    (h : IsCriticalConfiguration j S M R V U) (hR : R ⊆ R') {O : Set E} (hO : O ∈ 𝓝 (j U))
    (hOR : ∀ W, j W ∈ O → W ∈ R' → M W = V → W ∈ R) :
    IsCriticalConfiguration j S M R' V U := by
  refine ⟨hR h.1, h.2.1, fun γ hγ hev hd ↦ h.2.2 γ hγ ?_ hd⟩
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), j (γ t) ∈ O :=
    hd.continuousAt.preimage_mem_nhds (by simpa only [hγ] using hO)
  filter_upwards [hev, hc] with t ht hct
  exact ⟨hOR (γ t) hct ht.1 ht.2, ht.2⟩
/-- **Witness of `IsCriticalConfiguration.of_subset_of_mem_nhds`**, all its premises together at a
non-constant action and a proper smaller class: on `ℝ` with the identity coordinates, the action
`x ↦ x²` and the trivial data, `0` is minimal, hence critical, in `R = (-1, 1)`; `R ⊆ ℝ`, and on the
neighbourhood `O = (-1, 1)` of `0` every point lies in `R`; so `0` is critical in `R' = ℝ`.
Exercises: (i) PREMISE SATISFIABILITY only (with `R ≠ R'` and a non-constant action); nothing is
claimed about the lattice classes. -/
theorem isCriticalConfiguration_univ_sq_witness :
    IsCriticalConfiguration (fun x : ℝ ↦ x) (fun x ↦ x ^ 2) (fun _ ↦ ()) Set.univ () 0 ∧
      Set.Ioo (-1 : ℝ) 1 ≠ Set.univ := by
  have hmin : IsMinimalConfiguration (fun x : ℝ ↦ x ^ 2) (fun _ ↦ ()) (Set.Ioo (-1) 1) () 0 :=
    ⟨Set.mem_Ioo.2 ⟨by norm_num, by norm_num⟩, rfl, fun W _ _ ↦ by
      change (0 : ℝ) ^ 2 ≤ W ^ 2
      nlinarith [sq_nonneg W]⟩
  have hcrit : IsCriticalConfiguration (fun x : ℝ ↦ x) (fun x ↦ x ^ 2) (fun _ ↦ ())
      (Set.Ioo (-1) 1) () 0 :=
    hmin.isCriticalConfiguration (S' := fun x ↦ x ^ 2) (fun _ ↦ rfl) (by fun_prop)
  refine ⟨hcrit.of_subset_of_mem_nhds (Set.subset_univ _) (Ioo_mem_nhds (by norm_num)
    (by norm_num)) fun W hW _ _ ↦ hW, fun h ↦ ?_⟩
  have h2 : (2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [h]
    exact Set.mem_univ _
  norm_num at h2

end LatticeGauge

/-- info:
'LatticeGauge.IsCriticalConfiguration.of_subset_of_mem_nhds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsCriticalConfiguration.of_subset_of_mem_nhds

/-- info:
'LatticeGauge.isCriticalConfiguration_univ_sq_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.isCriticalConfiguration_univ_sq_witness
