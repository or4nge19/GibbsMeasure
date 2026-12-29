/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentation
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularClassWallConnectedOrbit

/-!
# Finding F3 at the pinned analyticity domains, unconditionally and along the orbit

Review RV114 finding F3 at the constants of `𝔭` (reviews RV114, RV117 A1; coordinator ruling 38).
A READING, INFERRED, not a printed fact: that the pair is outside the print's class (CMP 109 §0,
p. 250, names the plaquettes intersecting `X`; §1 defines `𝐔` at the bonds intersecting `X`
only). `BalabanParameters.analyticityDomains` (Bałaban's spaces `𝒰^c_j(X, α₀, α₁)` of CMP 109
(1.10)–(1.16) read with the Lean class (i)–(iii), on the torus `(ℤ/2L^p)⁴`, class constant
`𝔭.ε₀`) is the domain on which the owed representation leaf `exists_isBalabanRepresentation`
asserts analyticity, gauge invariance and lattice symmetry of the terms: asserted on larger domains
at pinch-contact localization domains; not shown false; by hand implied by the source (review
RV117, a sketch, not checked). `IsLocalizationDomain` for the five cubes is a separate statement
(`isLocalizationDomain_fiveCubes`, if compiled in this round's later slices; else owed).

* `BalabanParameters.exists_wallConnected_mem_analyticityDomains_forall_gaugeTransform`: for every
  `𝔭` with `𝔭.ε₀ ≤ 1` and `N ≥ 2` (no premise on `w`: the element of
  `Matrix.exists_mem_specialUnitaryGroup_norm_sub_one_eq_two`, `‖w - 1‖ = 2`), the five
  wall-connected cubes carry a pair of `𝔭.analyticityDomains` with no axial continuation and no
  real axial minimiser at `𝔭.ε₀`, and a plaquette with a corner in the domain whose holonomy is at
  distance at least `2` from `1` at EVERY representative of the orbit of the pair under the gauge
  transformations with values in the units of `Matrix (Fin N) (Fin N) ℂ` (under the reading R2 of
  review RV117: outside the class at every representative once `𝔭.α₀ ξ_j² ≤ 2`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace BalabanParameters

/-- **F3 at the pinned analyticity domains, without a premise on `w`, along the orbit** (reviews
RV114 F3, RV117 A1; CMP 109 §0, (1.10)–(1.16), p. 250). A READING, INFERRED: that the pair is
outside the print's class (under the reading R2 of review RV117, at every representative once
`𝔭.α₀ ξ_j² ≤ 2`). COMPILED: on the torus `(ℤ/2L^p)⁴` with cubes of side `L^{m'} L^j ≥ 2` and at
least three cubes per direction, for positive constants of (1.12)–(1.14), `L^{r₁'} ≥ 1`,
`𝔭.ε₀ ≤ 1` and `N ≥ 2`, there are `w ∈ SU(N)` with `‖w - 1‖ = 2`, five cubes of `π_j`
(consecutive ones sharing a wall) and a field `V` such that a plaquette `q` with a corner in the
domain has holonomy `w` and `‖∂𝐔^u(q) - 1‖ ≥ 2` for every gauge transformation `u` with values in
the units (a fortiori in `SL(N, ℂ)`), the pair `(V, 0)` lies in `𝔭.analyticityDomains N L p j Xc`
(at this family `X̃^{-2}` is empty: (1.16) bounds nothing), and on every maximal subsequence of
the domain there is no axial continuation through `V` and no real axial minimiser at the class
constant `𝔭.ε₀`. -/
theorem exists_wallConnected_mem_analyticityDomains_forall_gaugeTransform {N L : ℕ}
    [NeZero L] (𝔭 : BalabanParameters) (p j : ℕ) (hs : 2 ≤ L ^ 𝔭.m' * L ^ j)
    (hT : 3 * (L ^ 𝔭.m' * L ^ j) ≤ towerSize L 2 p)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : 1 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hε : 𝔭.ε₀ ≤ 1) (hN : 2 ≤ N) :
    ∃ w : Matrix.specialUnitaryGroup (Fin N) ℂ, ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ = 2 ∧
    ∃ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
      (V : LevelField (Fin 4) (Fin N) L 2 p),
      (∃ c₀ c₁ c₂ c₃ c₄ : Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j),
        Xc = {c₀, c₁, c₂, c₃, c₄} ∧ c₀ = Pi.single 1 1 ∧ c₄ = Pi.single 0 1 ∧
          c₁ = c₀ + Pi.single 2 1 ∧ c₂ = c₁ + Pi.single 0 1 ∧ c₂ = c₃ + Pi.single 1 1 ∧
          c₃ = c₄ + Pi.single 2 1) ∧
      (∃ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        q.Meets (Pi.single · 1) (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) ∧
          plaquetteHolonomy (Pi.single · 1) V q = w ∧
          ∀ u : (Fin 4 → ZMod (towerSize L 2 p)) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            2 ≤ ‖((plaquetteHolonomy (Pi.single · 1)
              (pairGaugeTransform (Pi.single · 1) u
                (Unitary.toUnits ∘ toUnitaryLevelField V, 0)).1 q :
                  (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖) ∧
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
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  obtain ⟨w, hwSU, hw2⟩ := Matrix.exists_mem_specialUnitaryGroup_norm_sub_one_eq_two (n := Fin N)
  obtain ⟨Xc, V, hc, ⟨q, hqM, hqw, hqu⟩, -, H⟩ :=
    LargeField.exists_wallConnected_mem_balabanSet_forall_gaugeTransform (ι := Fin 4)
      (n := Fin N) (L := L) (N := 2) (K := p) (μ := 0) (ν := 1) (κ := 2) (by decide) (by decide)
      hs hT ⟨w, hwSU⟩
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hw : 2 * 𝔭.ε₀ ≤ ‖w - 1‖ := by
    rw [hw2]
    linarith
  obtain ⟨hmem, hno⟩ := H 𝔭.ε₀ ((L : ℝ) ^ 𝔭.r₁') (𝔭.cubeGauge * L * (L : ℝ) ^ 𝔭.m' * 𝔭.α₀)
    𝔭.α₀ 𝔭.α₁ (L ^ 𝔭.m₁') (fun i ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ i) hr₁ h𝔭.2.2 h𝔭.2.1
    (mul_pos (mul_pos (mul_pos h𝔭.1 hL) (pow_pos hL _)) h𝔭.2.2) hw
  refine ⟨⟨w, hwSU⟩, hw2, Xc, V, hc, ⟨q, hqM, hqw, fun u ↦ hw2.symm.trans_le (hqu u)⟩, ?_, hno⟩
  unfold BalabanParameters.analyticityDomains
  rw [LargeField.balabanDomains_apply, Nat.cast_pow]
  exact hmem

end BalabanParameters

end LatticeGauge
