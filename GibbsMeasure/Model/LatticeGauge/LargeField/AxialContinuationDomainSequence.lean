/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialContinuationAt

/-!
# The witness W2 on compiled domain sequences

The witness W2 of the continuation predicate at the class constant `εᵥ` (`AxialContinuationAt`) is
stated on sequences of sets whose deeper members are empty. Here such
sequences are domain sequences of CMP 99 (1985), 75, (1.3)–(1.4) (`IsDomainSequence`):

* `LargeField.isDomainSequence_iff_of_forall_eq_empty`: a sequence with `Ω k = ∅` for `k ≥ 1` is
  a domain sequence, at every separation, iff `Ω 0` is a union of cubes of side `M`;
* `LargeField.isDomainSequence_maximalDomainsUpTo_and_eq_empty_of_forall_dist_le`: the maximal
  subsequences of the tower condition (iv) of a union `Ξ` of cubes of side `M₁` every site of
  which lies within `ϱ` of a site outside `Ξ` are such domain sequences, at every truncation `m`;
* `EventuallyChosenAt.isDomainSequence_and_not_exists_isAxialContinuationOf_ε₀_and_exists_cube`:
  the contrast of `AxialContinuationAt` (at each fixed level, far enough along the order, no axial
  continuation through `U = 1` at the class constant `𝔭.ε₀`, one at `εᵥ`) on a compiled domain
  sequence: `Ω 0` the cube of side `M ≥ 2` at the origin and `Ω k = ∅` for `k ≥ 1`.

These are witnesses of the predicate `IsAxialContinuationOf`, not of the owed existence leaf (CMP
102b Proposition 9, extract G.md:175: the minimal configuration "has an extension to an analytic
function of `G^c`-valued small configurations `V'`"): at the domains of that leaf the cubes have
side `L^{m'+j}`, large against `R₁ M₁`, so `Ω 1 ≠ ∅`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace LargeField

section Iff

variable {ι : Type*} [LinearOrder ι] {L N K : ℕ}

/-- **A sequence whose domains `Ω k`, `k ≥ 1`, are empty is a domain sequence iff `Ω 0` is a union
of cubes of side `M`** (`IsDomainSequence`, CMP 99 (1985), 75, (1.3)–(1.4)), at every separation
`ϱ`: the inclusions and the separation hold vacuously, the cube condition is vacuous at the levels
`j ≥ 1` and is the right side at the level `0`. See also `isDomainSequence_univ_empty`
(`DomainCubePartition`), the case `Ω 0 = univ` stated directly. -/
theorem isDomainSequence_iff_of_forall_eq_empty {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : ∀ k, 1 ≤ k → Ω k = ∅) :
    IsDomainSequence L N K M ϱ Ω ↔
      ∀ x y : ι → ZMod (towerSize L N K), (∀ μ, (x μ).val / M = (y μ).val / M) →
        x ∈ Ω 0 → y ∈ Ω 0 := by
  refine ⟨fun h x y hxy hx ↦ h.cubes 0 (Nat.zero_le K) x y (by simpa using hxy) hx,
    fun h ↦ ⟨fun j _ ↦ ?_, fun j _ x y hxy hx ↦ ?_, fun j _ x _ y hy ↦ ?_⟩⟩
  · rw [hΩ (j + 1) (Nat.le_add_left 1 j)]
    exact Finset.empty_subset _
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact h x y (by simpa using hxy) hx
    · rw [hΩ j hj] at hx
      exact absurd hx (Finset.notMem_empty x)
  · rw [hΩ (j + 1) (Nat.le_add_left 1 j)] at hy
    exact absurd hy (Finset.notMem_empty y)

end Iff

section Maximal

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The maximal subsequences of (iv) of an all-collar union of cubes are domain sequences with
empty deeper domains**, at every truncation `m`: for `Ξ` a union of cubes of side `M₁`, `ϱ ≥ 0`
and every site of `Ξ` within graph distance `ϱ` of a site outside `Ξ`,
`maximalDomainsUpTo L N K M₁ ϱ Ξ m` is an `IsDomainSequence` with `Ω 0 = Ξ` and `Ω k = ∅` for
`k ≥ 1` (`isDomainSequence_maximalDomainsUpTo`, `coe_maximalDomainsUpTo_zero`,
`maximalDomainsUpTo_eq_empty_of_forall_dist_le`): the sequences of W2
(`isAxialContinuationOf_maximalDomainsUpTo_of_forall_dist_le`). -/
theorem isDomainSequence_maximalDomainsUpTo_and_eq_empty_of_forall_dist_le {M₁ : ℕ} {ϱ : ℝ}
    (hϱ : 0 ≤ ϱ) {Ξ : Set (ι → ZMod (towerSize L N K))}
    (hΞc : ∀ x y : ι → ZMod (towerSize L N K), (∀ μ, (x μ).val / M₁ = (y μ).val / M₁) →
      x ∈ Ξ → y ∈ Ξ)
    (hΞ : ∀ x ∈ Ξ, ∃ z ∉ Ξ, ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist z x : ℝ) ≤ ϱ) (m : ℕ) :
    IsDomainSequence L N K M₁ ϱ (maximalDomainsUpTo L N K M₁ ϱ Ξ m) ∧
      (maximalDomainsUpTo L N K M₁ ϱ Ξ m 0 : Set (ι → ZMod (towerSize L N K))) = Ξ ∧
      ∀ k, 1 ≤ k → maximalDomainsUpTo L N K M₁ ϱ Ξ m k = ∅ :=
  ⟨isDomainSequence_maximalDomainsUpTo hϱ hΞc, coe_maximalDomainsUpTo_zero M₁ ϱ Ξ m,
    maximalDomainsUpTo_eq_empty_of_forall_dist_le hϱ hΞ m⟩

end Maximal

end LargeField

namespace EventuallyChosenAt

/-- **The contrast of W1 and W2 on a compiled domain sequence**: at each fixed level `j`, far
enough along the order with the class constant, on every torus `(ℤ/2L^p)⁴`, `N ≥ 2`, for every
`M ≥ 2`, separation `ϱ` and family `A` of one-step maps, the sequence `Ω` with `Ω 0` the cube of
side `M` at the origin (the sites `x` with `⌊x_μ / M⌋ = 0` for every `μ`) and `Ω k = ∅` for
`k ≥ 1` is a domain sequence (`IsDomainSequence`), and on it no axial continuation along
`twistTube … α₁ (Ω 0)` at spacing `L^{-j}` through `U = 1` exists at the class constant `𝔭.ε₀`,
while one exists at `εᵥ` (`not_exists_isAxialContinuationOf_ε₀_and_exists` at the plaquette of
`0` in the directions `0 < 1`, whose corners lie in `Ω 0`). The two equations determine `Ω`. Not
the domains of the existence leaf O6. -/
theorem isDomainSequence_and_not_exists_isAxialContinuationOf_ε₀_and_exists_cube (j : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L] (N p : ℕ) [NeZero N], 2 ≤ N →
      ∀ (M : ℕ), 2 ≤ M → ∀ (ϱ : ℝ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))),
        (∀ k, 1 ≤ k → Ω k = ∅) → Ω 0 = Finset.univ.filter (fun x ↦ ∀ μ, (x μ).val / M = 0) →
      ∀ A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) → LevelField (Fin 4) (Fin N) L 2 k,
        IsDomainSequence L 2 p M ϱ Ω ∧
        (¬ ∃ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j) Ω 1
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (Ω 0 : Set (Fin 4 → ZMod (towerSize L 2 p)))) F A) ∧
        ∃ F, LargeField.IsAxialContinuationOf εᵥ (levelSpacing L j) Ω 1
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (Ω 0 : Set (Fin 4 → ZMod (towerSize L 2 p)))) F A :=
  (not_exists_isAxialContinuationOf_ε₀_and_exists j).mono fun L 𝔭 εᵥ _ h ↦ by
    intro _ N p _ hN M hM ϱ Ω hΩ hΩ0 A
    have hmem : ∀ x : Fin 4 → ZMod (towerSize L 2 p), (∀ μ, x μ = 0 ∨ x μ = 1) → x ∈ Ω 0 := by
      intro x hx
      rw [hΩ0, Finset.mem_filter]
      refine ⟨Finset.mem_univ x, fun μ ↦ Nat.div_eq_of_lt ?_⟩
      rcases hx μ with h0 | h1
      · rw [h0, ZMod.val_zero]
        omega
      · rw [h1, ZMod.val_one_eq_one_mod]
        exact (Nat.mod_le 1 _).trans_lt (by omega)
    refine ⟨(LargeField.isDomainSequence_iff_of_forall_eq_empty hΩ).2 fun x y hxy hx ↦ ?_,
      h N p hN Ω hΩ ⟨0, 0, 1, by decide⟩ (fun x hx ↦ ?_) A⟩
    · rw [hΩ0, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ y, fun μ ↦ (hxy μ).symm.trans (hx.2 μ)⟩
    · refine hmem x ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> intro μ <;> fin_cases μ <;> simp

/-- The hypotheses of `isDomainSequence_and_not_exists_isAxialContinuationOf_ε₀_and_exists_cube`
on `Ω` are met: the cube at the origin as `Ω 0`, the empty set beyond. -/
example {L : ℕ} [NeZero L] (p M : ℕ) :
    ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)), (∀ k, 1 ≤ k → Ω k = ∅) ∧
      Ω 0 = Finset.univ.filter (fun x ↦ ∀ μ, (x μ).val / M = 0) :=
  ⟨fun k ↦ if k = 0 then Finset.univ.filter (fun x ↦ ∀ μ, (x μ).val / M = 0) else ∅,
    fun k hk ↦ by simp [show k ≠ 0 by omega], by simp⟩

end EventuallyChosenAt

end LatticeGauge
