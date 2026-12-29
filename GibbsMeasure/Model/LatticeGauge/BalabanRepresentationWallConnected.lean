/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentation
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularClassWallConnected

/-!
# Finding F3 at the pinned analyticity domains

Review RV114 finding F3 (coordinator ruling 34 item 3) read at the constants of `𝔭`:
`BalabanParameters.analyticityDomains` (Bałaban's spaces `𝒰^c_j(X, α₀, α₁)` of CMP 109
(1.10)–(1.16) on the torus `(ℤ/2L^p)⁴`, class constant `𝔭.ε₀`, separation `L^{r₁'}`, big blocks
`L^{m₁'}`) is the domain on which the owed representation leaf `exists_isBalabanRepresentation`
asserts analyticity, gauge invariance and lattice symmetry of the terms.

* `BalabanParameters.exists_wallConnected_mem_analyticityDomains_not_isAxialContinuation`: at every
  level `j` with `2 ≤ L^{m'} L^j` and `3 L^{m'} L^j ≤ 2 L^p`, positive constants of (1.12)–(1.14),
  `L^{r₁'} ≥ 1` and every `w ∈ SU(N)` with `2 𝔭.ε₀ ≤ ‖w - 1‖`, the five wall-connected cubes of
  `exists_wallConnected_mem_balabanSet_not_isAxialContinuation` (directions `0, 1, 2`) carry a pair
  of `𝔭.analyticityDomains` with a plaquette intersecting the domain of holonomy `w`, and no axial
  continuation and no real axial minimiser at `𝔭.ε₀` on any maximal subsequence.

The representation leaf at these domains: asserted on larger domains at pinch-contact localization
domains; not shown false; by hand implied by the source (review RV117, a sketch, not checked).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace BalabanParameters

/-- **F3 at the pinned analyticity domains** (review RV114 F3; CMP 109 §0, (1.10)–(1.16), p. 250):
on the torus `(ℤ/2L^p)⁴` with cubes of side `L^{m'} L^j ≥ 2` and at least three cubes per
direction, for positive constants of (1.12)–(1.14), `L^{r₁'} ≥ 1` and every `w ∈ SU(N)` with
`2 𝔭.ε₀ ≤ ‖w - 1‖`, there are five cubes of `π_j`, consecutive ones sharing a wall, and a field
`V` such that a plaquette intersecting the domain has holonomy `w`, the pair `(V, 0)` lies in
`𝔭.analyticityDomains N L p j Xc`, and on every maximal subsequence of the domain there is no
axial continuation through `V` and no real axial minimiser at the class constant `𝔭.ε₀`.

F3 AT A WALL-CONNECTED FAMILY (reviews RV114 F3, RV117 A1). COMPILED: the pair lies in the
Lean class (i)–(iii) (plaquettes LYING ON the domain; cube gauge per box) and in `balabanSet`; a
plaquette with a corner in the domain has holonomy `w`; no axial continuation and no real axial
minimiser at `εᵥ ≤ ‖w − 1‖/2`. At this family `X̃^{-2}` is empty: (1.16) bounds nothing and the
tower condition holds for every pair of (i)–(iii), so the witness does not show a pair admitted by
the universal form of (iv) where (1.16) bounds something. NOT COMPILED, INFERRED: that the pair is
outside the print's class. CMP 109 §0 (p. 250) names the plaquettes intersecting `X`, and §1
defines `𝐔` at the bonds intersecting `X` only; on a plaquette of `X` with a bond that does not
intersect `X` the print defines nothing. Under the readings of (1.11), (1.14) on the intersecting
plaquettes (a field on the torus, or an extension off the bonds of `X`) the pair is outside
the class at every representative once `‖w − 1‖ ≥ 2 α₀ ξ² + e^{6 ξ α₁} − 1` (by hand); under the
reading on the plaquettes whose four bonds intersect `X`, the Lean class, it satisfies (i)–(iii).
(Since BAL-RG r39: `w` with `‖w - 1‖ = 2` exists for `N ≥ 2`,
`Matrix.exists_mem_specialUnitaryGroup_norm_sub_one_eq_two`, and the form without the premise on
`w` is `exists_wallConnected_mem_analyticityDomains_forall_gaugeTransform`.) -/
theorem exists_wallConnected_mem_analyticityDomains_not_isAxialContinuation {N L : ℕ}
    [NeZero L] (𝔭 : BalabanParameters) (p j : ℕ) (hs : 2 ≤ L ^ 𝔭.m' * L ^ j)
    (hT : 3 * (L ^ 𝔭.m' * L ^ j) ≤ towerSize L 2 p)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : 1 ≤ (L : ℝ) ^ 𝔭.r₁')
    (w : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (hw : 2 * 𝔭.ε₀ ≤ ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖) :
    ∃ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
      (V : LevelField (Fin 4) (Fin N) L 2 p),
      (∃ c₀ c₁ c₂ c₃ c₄ : Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j),
        Xc = {c₀, c₁, c₂, c₃, c₄} ∧ c₀ = Pi.single 1 1 ∧ c₄ = Pi.single 0 1 ∧
          c₁ = c₀ + Pi.single 2 1 ∧ c₂ = c₁ + Pi.single 0 1 ∧ c₂ = c₃ + Pi.single 1 1 ∧
          c₃ = c₄ + Pi.single 2 1) ∧
      (∃ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        q.Meets (Pi.single · 1) (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) ∧
          plaquetteHolonomy (Pi.single · 1) V q = w) ∧
      (Unitary.toUnits ∘ toUnitaryLevelField V, 0) ∈ 𝔭.analyticityDomains N L p j Xc ∧
      ∀ m, (∀ F, ¬ LargeField.IsAxialContinuation 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m)
          (toUnitaryLevelField V) (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F) ∧
        ∀ V' : LevelField (Fin 4) (Fin N) L 2 p,
          (∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) →
            toUnitaryLevelField V' l = toUnitaryLevelField V l) →
          ∀ W, ¬ LargeField.IsDomainAxialMinimiser 𝔭.ε₀
            (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m)
            (LargeField.mixedData (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁')
              ((L : ℝ) ^ 𝔭.r₁') (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) V') W := by
  obtain ⟨Xc, V, hc, hq, H⟩ :=
    LargeField.exists_wallConnected_mem_balabanSet_not_isAxialContinuation (ι := Fin 4)
      (n := Fin N) (L := L) (N := 2) (K := p) (μ := 0) (ν := 1) (κ := 2) (by decide) (by decide)
      hs hT w
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨hmem, hno⟩ := H 𝔭.ε₀ ((L : ℝ) ^ 𝔭.r₁') (𝔭.cubeGauge * L * (L : ℝ) ^ 𝔭.m' * 𝔭.α₀)
    𝔭.α₀ 𝔭.α₁ (L ^ 𝔭.m₁') (fun i ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ i) hr₁ h𝔭.2.2 h𝔭.2.1
    (mul_pos (mul_pos (mul_pos h𝔭.1 hL) (pow_pos hL _)) h𝔭.2.2) hw
  refine ⟨Xc, V, hc, hq, ?_, hno⟩
  unfold BalabanParameters.analyticityDomains
  rw [LargeField.balabanDomains_apply, Nat.cast_pow]
  exact hmem

end BalabanParameters

end LatticeGauge
