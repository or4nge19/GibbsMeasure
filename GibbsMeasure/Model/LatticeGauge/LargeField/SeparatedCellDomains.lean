/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CellBackground
public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentation

/-!
# The determining sets of the cells are separated domain sequences

The D2 machinery (`continuousOn_mixedData_domainRegularSet`, the window uniqueness, the critical
window) reads a domain sequence with separation `ϱ ≥ (7 d + 9) L` and the smallness of `L² ε₀`.
These are conditions of the argument; this file witnesses them at the source objects (with
`IsDomainSequence.inter`, `…DomainSequencePatch`, for the cell's maximal domains met with the
step's domains).

* `isDomainSequence_maximalDomains_one`: **the maximal domain sequence of ANY set of sites is a
  domain sequence for the blocks** (`M = 1`), with its own separation `ϱ ≥ 0` (CMP 109 (iv)
  p. 262; CMP 99 (1985) (1.3)–(1.4)): the cubes of side `M₁ Lⁿ` are unions of blocks of side `Lⁿ`,
  and `Ω₀` is any set.
* `LargeField.isDomainSequence_cellDomains`: the minimal determining set `B_{t-m}(□~ᵃ)` of a cell
  (CMP 119 p. 256, (2.13), (2.16); `cellDomains`) is a domain sequence with the separation `ϱ` of
  its maximal domains.
* `EventuallyChosen.mul_le_pow_m₁'_succ`: along [CA]'s order every multiple `C L` is at most the
  separation `L M₁ = L^{m'₁ + 1}` of the cells' determining sets (lgt `IsCellBackground`;
  CMP 119 p. 256 prints `≥ Lⁿ ξ M₁`): `L ≥ C` and `m'₁ ≥ 1`. At `C = 7 d + 9` this is the
  separation of the D2 argument.
* `EventuallyChosen.mul_sq_mul_ε₀_lt`: along [CA]'s order `ε₀` is chosen after `L`, so
  `C L² ε₀ < 1` for every constant `C` (the smallness of J2 (a) at `L² ε₀`).
-/

@[expose] public section

open Filter Topology Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k : ℕ} [NeZero L] [NeZero N]

/-- **The maximal domain sequence of any set of sites is a domain sequence for the blocks**
(`M = 1`; CMP 109 (iv) p. 262, CMP 99 (1985) (1.3)–(1.4)): its domains after the first are unions
of cubes of side `M₁ Lⁿ`, hence of blocks of side `Lⁿ`, and its separation is the defining one;
`Ω₀ = X` is any set (cubes of side `1`). -/
theorem isDomainSequence_maximalDomains_one {M : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (X : Finset (ι → ZMod (towerSize L N k))) :
    IsDomainSequence L N k 1 ϱ (maximalDomains L N M ϱ X) where
  antitone j _ y hy := by
    by_contra hny
    have h := (mem_maximalDomains_succ.1 hy) y (fun _ ↦ rfl) y hny
    rw [SimpleGraph.dist_self, Nat.cast_zero] at h
    have : (0 : ℝ) ≤ ϱ * L ^ j := by positivity
    linarith
  cubes j _ x y hxy hx := by
    rcases j with _ | j
    · have e : x = y := funext fun μ ↦ ZMod.val_injective _ (by simpa using hxy μ)
      exact e ▸ hx
    · rw [mem_maximalDomains_succ] at hx ⊢
      intro y' hy'
      refine hx y' fun μ ↦ ?_
      have h := hxy μ
      rw [one_mul] at h
      rw [hy' μ, mul_comm M, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]
  separated j _ x hx y hy := (mem_maximalDomains_succ.1 hy) y (fun _ ↦ rfl) x hx

namespace LargeField

/-- **The minimal determining set of a cell is a domain sequence** (CMP 119 p. 256, (2.13),
(2.16): the maximal domains `□~ᵃ = Ω₀ ⊃ ⋯ ⊃ Ω_{t-m}` of the support, `cellDomains`), for the
blocks (`M = 1`) and with the separation `ϱ ≥ 0` of its maximal domains. -/
theorem isDomainSequence_cellDomains {t : ℕ} (m a s Nc M₁ : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (c : ι → ZMod Nc) :
    IsDomainSequence L N t 1 ϱ (cellDomains L N t m a s Nc M₁ ϱ c) := by
  unfold cellDomains maximalDomainsUpTo
  exact isDomainSequence_truncatedDomains (isDomainSequence_maximalDomains_one hϱ _) _

end LargeField

namespace EventuallyChosen

/-- **The separation `L M₁` of the cells' determining sets dominates every multiple of `L`**
along [CA]'s order (Stage 5: `M₁ = L^{m'₁}` free upward after `L`): `C L ≤ L^{m'₁ + 1}` for
`L ≥ C` and `m'₁ ≥ 1`. -/
theorem mul_le_pow_m₁'_succ (C : ℝ) :
    EventuallyChosen fun L 𝔭 _ ↦ C * L ≤ (L : ℝ) ^ (𝔭.m₁' + 1) := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop ⌈C⌉₊, eventually_ge_atTop 1] with L hLC hL1 _
  iterate 3 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with m₁ hm₁
  iterate 11 refine Eventually.of_forall fun _ ↦ ?_
  have hC : C ≤ (L : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hLC)
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  calc C * L ≤ (L : ℝ) * L := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (L : ℝ) ^ 2 := (sq _).symm
    _ ≤ (L : ℝ) ^ (m₁ + 1) := pow_le_pow_right₀ hL (by omega)

/-- **`L² ε₀` is small along [CA]'s order** (Stage 8: `ε₀` small, chosen after `L`): for every
constant `C`, `C L² ε₀ < 1`, with `ε₀ > 0`. -/
theorem mul_sq_mul_ε₀_lt (C : ℝ) :
    EventuallyChosen fun L 𝔭 _ ↦ C * ((L : ℝ) ^ 2 * 𝔭.ε₀) < 1 ∧ 0 < 𝔭.ε₀ := by
  iterate 4 refine Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun L _ ↦ ?_
  iterate 12 refine Eventually.of_forall fun _ ↦ ?_
  have hc : Continuous fun e : ℝ ↦ C * ((L : ℝ) ^ 2 * e) := by fun_prop
  have h0 : ∀ᶠ e in 𝓝[>] (0 : ℝ), C * ((L : ℝ) ^ 2 * e) < 1 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simp)
  filter_upwards [h0, self_mem_nhdsWithin] with ε₀ h hε₀
  iterate 2 refine Eventually.of_forall fun _ ↦ ?_
  exact ⟨h, hε₀⟩

end EventuallyChosen

end LatticeGauge
