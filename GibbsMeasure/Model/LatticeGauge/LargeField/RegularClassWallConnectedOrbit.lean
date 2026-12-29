/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClassOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularClassWallConnected

/-!
# Finding F3 along the complexified gauge orbit

A READING, not a printed fact (review RV117 A1, coordinator ruling 38 item 1): CMP 109 (1987) §0
(p. 250) names the plaquettes INTERSECTING a union of cubes `X`, and §1 defines `𝐔` at the bonds
intersecting `X` only, so on a plaquette of `X` with a bond off `X` the print defines nothing. Three
readings of (1.11), (1.14): R1 the plaquettes whose four bonds intersect `X` (the Lean class
`IsRegularDecomposition`, in which the pair below IS a member); R2 every intersecting plaquette, the
pair read on the torus; R3 every intersecting plaquette, through an extension off the bonds of `X`.

`exists_wallConnected_mem_balabanSet_forall_gaugeTransform`: the pair of
`exists_wallConnected_mem_balabanSet_not_isAxialContinuation` (five wall-connected cubes, the field
of Example X with `w ∈ SU(n)`; COMPILED there: in the Lean class (i)–(iii) and in `balabanSet`,
where `X̃^{-2}` is empty so that (1.16) bounds nothing) with, in addition,
* (R2) for EVERY gauge transformation `u` with values in the units of `Matrix n n ℂ` (a fortiori
  `SL(n, ℂ)`, CMP 109 (1.10)), the plaquette at `A` in `(μ, ν)`, which intersects the domain, has
  `‖∂𝐔^u - 1‖ ≥ ‖w - 1‖` (`norm_sub_one_le_norm_plaquetteHolonomy_pairGaugeTransform`): under
  reading R2 the pair is outside the class at every representative once `‖w - 1‖ ≥ α₀ ξ²`;
* (R3, at `w = -1` only) for every `u` and every field `E` equal to `𝐔^u` on the links meeting the
  domain, with ANY values in the units on the other links, the plaquettes at `A` in `(μ, κ)` and at
  `B` in `(ν, κ)` intersect the domain and `‖∂E(p₁) - 1‖ + ‖∂E(p₂) - 1‖ ≥ 2`
  (`two_le_norm_plaquetteHolonomy_sub_one_add_of_edge`): through the (1.14) extension, under
  reading R3 the pair is outside the class at every representative once `α₀ ξ² ≤ 1`. For a general
  `w` under R3 the threshold is the review's `2 α₀ ξ² + e^{6 ξ α₁} - 1` through (1.11) (by hand,
  review RV117; NOT compiled here).
Whether the pinned representation leaf FAILS at this pair is not decided (ruling 3 of the brief):
it is asserted on larger domains at pinch-contact localization domains; not shown false; by hand
implied by the source (review RV117, a sketch, not checked).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **Finding F3 along the complexified gauge orbit** (reviews RV114 F3, RV117 A1; CMP 109
(1.10)–(1.16), p. 250). A READING, INFERRED: that the pair is outside the print's class; the
readings R2, R3 of (1.11), (1.14) are those of the module documentation. COMPILED: on the torus
`(ℤ/T)^ι`, `T = towerSize L N K`, with cubes of side `M L^j ≥ 2`, `3 M L^j ≤ T`, directions
`μ < ν < κ` and `w ∈ SU(n)`, there are five cubes `Xc` of `π_j` (consecutive ones sharing a wall)
and a field `V` such that
* a plaquette `p` with a corner in the domain has holonomy `w`, and for every gauge transformation
  `u` with values in the units of `Matrix n n ℂ` the holonomy of the transformed pair around `p`
  satisfies `‖w - 1‖ ≤ ‖∂𝐔^u(p) - 1‖` (under R2: outside the class at every representative once
  `‖w - 1‖ ≥ α₀ ξ²`);
* if `w = -1` and `n` is nonempty, two plaquettes with a corner in the domain satisfy
  `‖∂E(p₁) - 1‖ + ‖∂E(p₂) - 1‖ ≥ 2` for every `u` and every field `E` in the units equal to `𝐔^u`
  on the links meeting the domain (under R3 through the (1.14) extension: outside the class at
  every representative once `α₀ ξ² ≤ 1`);
* everything of `exists_wallConnected_mem_balabanSet_not_isAxialContinuation`: the pair lies in
  the Lean class (i)–(iii) and in `balabanSet` at every class constant `εᵥ ≤ ‖w - 1‖ / 2` (at
  this family `X̃^{-2}` is empty, so (1.16) bounds nothing and the tower condition holds for every
  pair of (i)–(iii)), with no axial continuation and no real axial minimiser. -/
theorem exists_wallConnected_mem_balabanSet_forall_gaugeTransform {μ ν κ : ι} (hμν : μ < ν)
    (hνκ : ν < κ) {M j : ℕ} (hs : 2 ≤ M * L ^ j) (hT : 3 * (M * L ^ j) ≤ towerSize L N K)
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) (V : LevelField ι n L N K),
      (∃ c₀ c₁ c₂ c₃ c₄ : ι → ZMod (cubeCount (towerSize L N K) M L j),
        Xc = {c₀, c₁, c₂, c₃, c₄} ∧ c₀ = Pi.single ν 1 ∧ c₄ = Pi.single μ 1 ∧
          c₁ = c₀ + Pi.single κ 1 ∧ c₂ = c₁ + Pi.single μ 1 ∧ c₂ = c₃ + Pi.single ν 1 ∧
          c₃ = c₄ + Pi.single κ 1) ∧
      (∃ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        p.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) ∧
          plaquetteHolonomy (Pi.single · 1) V p = w ∧
          ∀ u : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ,
            ‖(w : Matrix n n ℂ) - 1‖ ≤ ‖((plaquetteHolonomy (Pi.single · 1)
              (pairGaugeTransform (Pi.single · 1) u
                (Unitary.toUnits ∘ toUnitaryLevelField V, 0)).1 p : (Matrix n n ℂ)ˣ) :
                  Matrix n n ℂ) - 1‖) ∧
      ((w : Matrix n n ℂ) = -1 → Nonempty n →
        ∃ p₁ p₂ : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          p₁.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) ∧
          p₂.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) ∧
          ∀ (u : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ)
            (E : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ),
            (∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
              E l = (pairGaugeTransform (Pi.single · 1) u
                (Unitary.toUnits ∘ toUnitaryLevelField V, 0)).1 l) →
            2 ≤ ‖((plaquetteHolonomy (Pi.single · 1) E p₁ : (Matrix n n ℂ)ˣ) :
                Matrix n n ℂ) - 1‖ +
              ‖((plaquetteHolonomy (Pi.single · 1) E p₂ : (Matrix n n ℂ)ˣ) :
                Matrix n n ℂ) - 1‖) ∧
      ∀ (εᵥ ϱ b α₀ α₁ : ℝ) (M₁ : ℕ) (side : ℕ → ℕ), 1 ≤ ϱ → 0 < α₀ → 0 < α₁ → 0 < b →
        2 * εᵥ ≤ ‖(w : Matrix n n ℂ) - 1‖ →
        (Unitary.toUnits ∘ toUnitaryLevelField V, 0) ∈
            balabanSet L N K εᵥ ϱ b M₁ side M α₀ α₁ j Xc ∧
          ∀ m, (∀ F, ¬ IsAxialContinuation εᵥ (levelSpacing L j)
              (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m)
              (toUnitaryLevelField V) (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁
                (domainSites (towerSize L N K) M L j Xc)) F) ∧
            ∀ V' : LevelField ι n L N K,
              (∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
                toUnitaryLevelField V' l = toUnitaryLevelField V l) →
              ∀ W, ¬ IsDomainAxialMinimiser εᵥ
                (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m)
                (mixedData (maximalDomainsUpTo L N K M₁ ϱ
                  (domainSites (towerSize L N K) M L j Xc) m) V') W := by
  have hμκ : μ < κ := hμν.trans hνκ
  have hs0 : 0 < M * L ^ j := lt_of_lt_of_le (by norm_num) hs
  have hNc3 : 3 ≤ cubeCount (towerSize L N K) M L j := (Nat.le_div_iff_mul_le hs0).2 hT
  have : Fact (1 < towerSize L N K) :=
    ⟨lt_of_lt_of_le (by omega) (le_trans (Nat.mul_le_mul_left 3 hs) hT)⟩
  obtain ⟨hX₁, hX₂⟩ := fiveCubes_index_facts (Nc := cubeCount (towerSize L N K) M L j)
    (by omega) hμν.ne hμκ.ne hνκ.ne
  obtain ⟨z, hzμ, hzν, hz₀⟩ := exists_edge_corner (T := towerSize L N K) hs hT hμν.ne
  obtain ⟨hA, hB, hAκ, hBκ, hz, hy, hzn, hzp, hyp, hyn⟩ := cubeSites_edge_facts
    (T := towerSize L N K) (Nc := cubeCount (towerSize L N K) M L j) hs hT rfl hμν.ne hμκ.ne
    hνκ.ne (fun c hc ↦ hX₁ c (Finset.mem_coe.1 hc)) (fun c hc ↦ hX₂ c (Finset.mem_coe.1 hc))
    (by simp) (by simp) hzμ hzν hz₀
  have hne : ∀ (a b : ι → ZMod (towerSize L N K)) (c : ι), a c = b c + 1 → a ≠ b :=
    fun a b c h hab ↦ by
      rw [hab] at h
      exact one_ne_zero (add_left_cancel (h.symm.trans (add_zero (b c)).symm))
  -- the field of Example X
  obtain ⟨V, hV⟩ : ∃ V : LevelField ι n L N K, V = fun l ↦
      if l = (⟨z + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) then w
      else if l = (⟨z, ν⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) then w⁻¹ else 1 :=
    ⟨_, rfl⟩
  have hV1 : ∀ l, l ≠ ⟨z + Pi.single ν 1, μ⟩ → l ≠ ⟨z, ν⟩ → V l = 1 := fun l h1 h2 ↦ by
    rw [hV]
    exact (ite_eq_right h1).trans (ite_eq_right h2)
  have hVw : V ⟨z + Pi.single ν 1, μ⟩ = w := by
    rw [hV]
    exact ite_eq_left rfl
  have hVw' : V ⟨z, ν⟩ = w⁻¹ := by
    rw [hV]
    exact (ite_eq_right fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)).trans (ite_eq_left rfl)
  have h2 : V ⟨z + Pi.single ν 1 + Pi.single κ 1, μ⟩ = 1 :=
    hV1 _ (fun h ↦ hne _ _ κ (by simp [hνκ.ne']) (congrArg LatticeLink.site h))
      (fun h ↦ hμν.ne (congrArg LatticeLink.dir h))
  have h3 : V ⟨z + Pi.single ν 1, κ⟩ = 1 :=
    hV1 _ (fun h ↦ hμκ.ne' (congrArg LatticeLink.dir h))
      (fun h ↦ hνκ.ne' (congrArg LatticeLink.dir h))
  have h4 : V ⟨z + Pi.single μ 1, ν⟩ = 1 :=
    hV1 _ (fun h ↦ hμν.ne' (congrArg LatticeLink.dir h))
      (fun h ↦ hne _ _ μ (by simp) (congrArg LatticeLink.site h))
  have h5 : V ⟨z + Pi.single μ 1 + Pi.single κ 1, ν⟩ = 1 :=
    hV1 _ (fun h ↦ hμν.ne' (congrArg LatticeLink.dir h))
      (fun h ↦ hne _ _ μ (by simp [hμκ.ne]) (congrArg LatticeLink.site h))
  have h6 : V ⟨z + Pi.single μ 1, κ⟩ = 1 :=
    hV1 _ (fun h ↦ hμκ.ne' (congrArg LatticeLink.dir h))
      (fun h ↦ hνκ.ne' (congrArg LatticeLink.dir h))
  -- the unitary field
  have hUw : toUnitaryLevelField V ⟨z + Pi.single ν 1, μ⟩ =
      Matrix.specialUnitaryGroup.toUnitary w := by
    simp only [toUnitaryLevelField, hVw]
  have hUw' : toUnitaryLevelField V ⟨z, ν⟩ = (Matrix.specialUnitaryGroup.toUnitary w)⁻¹ := by
    simp only [toUnitaryLevelField, hVw', map_inv]
  have hU1 : ∀ l, l ≠ ⟨z + Pi.single ν 1, μ⟩ → l ≠ ⟨z, ν⟩ → toUnitaryLevelField V l = 1 :=
    fun l h₁ h₂ ↦ by simp only [toUnitaryLevelField, hV1 l h₁ h₂, map_one]
  have hP : ∀ l, V l = 1 → (Unitary.toUnits ∘ toUnitaryLevelField V) l = 1 := fun l hl ↦ by
    simp only [Function.comp_apply, toUnitaryLevelField, hl, map_one]
  refine ⟨{Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single κ 1 + Pi.single μ 1,
      Pi.single μ 1}, V,
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, by abel, by abel⟩, ?_, fun hw hn ↦ ?_,
    fun εᵥ ϱ b α₀ α₁ M₁ side hϱ hα₀ hα₁ hb hε ↦ ⟨?_, fun m ↦ ?_⟩⟩
  · obtain ⟨hpM, hpw⟩ := meets_and_plaquetteHolonomy_eq_of_edge (Pi.single · 1) hμν hA hz
      (hne _ _ μ (by simp [hμν.ne])) (fun h ↦ by simpa using congrFun h ν) hVw hV1
    refine ⟨_, hpM, hpw, fun u ↦ ?_⟩
    have h := norm_sub_one_le_norm_plaquetteHolonomy_pairGaugeTransform (Pi.single · 1)
      (toUnitaryLevelField V) 0 u ⟨z + Pi.single ν 1, μ, ν, hμν⟩
    have hhol : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField V)
        ⟨z + Pi.single ν 1, μ, ν, hμν⟩ = Matrix.specialUnitaryGroup.toUnitary w := by
      rw [← hpw]
      simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [hhol] at h
    exact h
  · have : Nonempty n := hn
    refine ⟨⟨z + Pi.single ν 1, μ, κ, hμκ⟩, ⟨z + Pi.single μ 1, ν, κ, hνκ⟩, ?_⟩
    have hP1 : (((Unitary.toUnits ∘ toUnitaryLevelField V) ⟨z + Pi.single ν 1, μ⟩ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = -1 := by
      simp only [Function.comp_apply, Unitary.val_toUnits_apply, hUw,
        Matrix.specialUnitaryGroup.coe_toUnitary, hw]
    exact ⟨Or.inl hA, Or.inl hB, fun u E hE ↦ (two_le_norm_plaquetteHolonomy_sub_one_add_of_edge
      (Pi.single · 1) hμκ hνκ hA hB hAκ hBκ hP1 (hP _ h2) (hP _ h3) (hP _ h4) (hP _ h5) (hP _ h6) u
      (E := E) hE).2.2⟩
  · refine ⟨1, fun _ ↦ Subgroup.one_mem _, toUnitaryLevelField V, 0, ?_,
      towerCondition_of_edge hϱ hμκ hνκ hA hB hAκ hBκ hy (hyp κ) hVw h2 h3 h4 h5 h6 hα₁ hε j _ 0⟩
    rw [pairGaugeTransform_one]
    exact isRegularDecomposition_of_edge (Pi.single · 1) hμν hA hB hz hy hzn hzp hyp hyn
      (fun _ _ _ hsub hAb ↦ notMem_latticeBox_of_edge hμν.ne hy hsub hAb)
      (MonoidHom.mem_range.2 ⟨w, rfl⟩) hUw hUw' hU1
      (mul_pos hα₀ (pow_pos (levelSpacing_pos (NeZero.pos L) j) 2)) hα₁ hα₀ hb
  · exact not_isAxialContinuation_and_not_isDomainAxialMinimiser_of_edge hϱ hμκ hνκ hA hB hAκ hBκ
      hy (hyp κ) hVw h2 h3 h4 h5 h6 hα₁ hε m

end LatticeGauge.LargeField
