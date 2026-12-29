/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClassMeetsOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularClassMeetsWallConnected

/-!
# The five wall-connected cubes of F3: outside the class on the intersecting plaquettes at every
representative, at a general `w`

Review RV117 (A1 (iii), A3; coordinator ruling 38 items 1–2, the brief of BAL-RG r40 order (A)),
at the family of `exists_wallConnected_mem_balabanSet_not_isAxialContinuation`. A READING
throughout: the class `IsRegularDecompositionMeets` is the reading R3 of CMP 109 (1.11)–(1.14) on
the plaquettes intersecting the domain; that the pair is outside the class of the PRINT stays a
reading (ruling 38 item 1). The statement below is about the Lean class.

`exists_wallConnected_mem_balabanSet_forall_not_isRegularDecompositionMeets` (companion 4 of
the class at a general `w ∈ SU(n)`, with the reading R3 of the orbit form at a general `w`): the
pair of F3 lies in `balabanSet` (the Lean class, plaquettes lying on the domain) and its family is a
localization domain with empty `X̃^{-2}`; for every gauge transformation `u` with values in the
units and every decomposition `(U, A′)` of the transformed pair on the links meeting the domain,
`‖w - 1‖ ≤ ‖∂U(p₁) - 1‖ + ‖∂U(p₂) - 1‖ + (e^{6 |ξ| α₁} - 1)` at two plaquettes intersecting the
domain (through (1.11), the route of review RV117); hence no representative of the orbit has a
decomposition in the class once `‖w - 1‖ ≥ 2 α₀ ξ² + e^{6 |ξ| α₁} - 1` (at `ξ ≥ 0` the threshold
of review RV117). The `w = -1` form
`exists_wallConnected_mem_balabanSet_not_isRegularDecompositionMeets` (through (1.14)) stays: at
`w = -1` its hypothesis `α₀ ξ² ≤ 1` is weaker than `2 α₀ ξ² + e^{6 |ξ| α₁} - 1 ≤ 2`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **Companion 4 of the class on the intersecting plaquettes at a GENERAL `w`: the F3 pair is
excluded at every representative and every decomposition** (reviews RV114 F3, RV117 A1 (iii), A3;
coordinator ruling 38). A READING throughout: `IsRegularDecompositionMeets` is the reading R3 of
CMP 109 (1.11)–(1.14) on the intersecting plaquettes; the statement is about the Lean class.
COMPILED, on the torus `(ℤ/T)^ι`, `T = towerSize L N K`, cubes of side `M L^j ≥ 2`,
`3 M L^j ≤ T`, `μ < ν < κ`, `w ∈ SU(n)`: there are five cubes `Xc` of `π_j` (consecutive ones
sharing a wall) and a field `V` such that
* `Xc` is a localization domain with empty `X̃^{-2}` (so (1.16) bounds nothing at this family);
* a plaquette with a corner in the domain has holonomy `w`;
* (R3 of the orbit form, through (1.11)) two plaquettes `p₁`, `p₂` with a corner in the domain
  satisfy, for every gauge `u` with values in the units, every unitary `U` and every `A′` with
  `u · 𝐔 = exp (i ξ A′) U` and `‖A′‖ ≤ α₁` on the links meeting the domain,
  `‖w - 1‖ ≤ ‖∂U(p₁) - 1‖ + ‖∂U(p₂) - 1‖ + (e^{6 |ξ| α₁} - 1)`;
* (companion 4) for all constants with `2 α₀ ξ² + e^{6 |ξ| α₁} - 1 ≤ ‖w - 1‖` NO gauge
  transformation `u` with values in the units and no decomposition `U`, `A′` makes the transformed
  pair a member of `IsRegularDecompositionMeets` (at `ξ ≥ 0` the threshold of review RV117);
* the pair lies in `balabanSet` (the Lean class (i)–(iii), plaquettes lying on the domain; the
  tower condition by vacuity) at every class constant `εᵥ ≤ ‖w - 1‖ / 2`, with no axial
  continuation and no real axial minimiser. -/
theorem exists_wallConnected_mem_balabanSet_forall_not_isRegularDecompositionMeets {μ ν κ : ι}
    (hμν : μ < ν) (hνκ : ν < κ) {M j : ℕ} (hs : 2 ≤ M * L ^ j)
    (hT : 3 * (M * L ^ j) ≤ towerSize L N K) (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) (V : LevelField ι n L N K),
      IsLocalizationDomain (cubeCount (towerSize L N K) M L j) Xc ∧
      cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j))) = ∅ ∧
      (∃ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        p.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) ∧
          plaquetteHolonomy (Pi.single · 1) V p = w) ∧
      (∃ p₁ p₂ : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        p₁.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) ∧
        p₂.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) ∧
        ∀ (u : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) (ξ α₁ : ℝ)
          (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
          (∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
            (pairGaugeTransform (Pi.single · 1) u
              (Unitary.toUnits ∘ toUnitaryLevelField V, 0)).1 l = twistedField ξ A' U l) →
          (∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
            ‖A' l‖ ≤ α₁) →
          ‖(w : Matrix n n ℂ) - 1‖ ≤
            ‖((plaquetteHolonomy (Pi.single · 1) (Unitary.toUnits ∘ U) p₁ :
                (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ +
              ‖((plaquetteHolonomy (Pi.single · 1) (Unitary.toUnits ∘ U) p₂ :
                (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ + (Real.exp (6 * (|ξ| * α₁)) - 1)) ∧
      (∀ (ξ α₀ α₁ γ₀ : ℝ) (side : ℕ) (b : ℝ),
        2 * (α₀ * ξ ^ 2) + (Real.exp (6 * (|ξ| * α₁)) - 1) ≤ ‖(w : Matrix n n ℂ) - 1‖ →
        ∀ (u : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ)
          (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
          ¬ IsRegularDecompositionMeets (Pi.single · 1) (specialUnitarySubgroup n)
            (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc) ξ α₀ α₁
            γ₀ side b U A' (pairGaugeTransform (Pi.single · 1) u
              (Unitary.toUnits ∘ toUnitaryLevelField V, 0))) ∧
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
  have hNc : ({Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single κ 1 + Pi.single μ 1,
      Pi.single μ 1} : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) =
      {Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
        Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single μ 1 + Pi.single κ 1,
        Pi.single μ 1} := by
    rw [show (Pi.single κ 1 + Pi.single μ 1 : ι → ZMod (cubeCount (towerSize L N K) M L j)) =
      Pi.single μ 1 + Pi.single κ 1 from add_comm _ _]
  have h1' : (Unitary.toUnits ∘ toUnitaryLevelField V) ⟨z + Pi.single ν 1, μ⟩ =
      Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary w) := by
    simp only [Function.comp_apply, hUw]
  have hw' : ‖(((Matrix.specialUnitaryGroup.toUnitary w : unitary (Matrix n n ℂ))) :
      Matrix n n ℂ) - 1‖ = ‖(w : Matrix n n ℂ) - 1‖ := by
    rw [Matrix.specialUnitaryGroup.coe_toUnitary]
  refine ⟨{Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single κ 1 + Pi.single μ 1,
      Pi.single μ 1}, V, ?_, ?_, ?_,
    ⟨⟨z + Pi.single ν 1, μ, κ, hμκ⟩, ⟨z + Pi.single μ 1, ν, κ, hνκ⟩, Or.inl hA, Or.inl hB,
      fun u ξ α₁ U A' hdec hA' ↦ ?_⟩, fun ξ α₀ α₁ γ₀ side b hw u U A' ↦ ?_,
    fun εᵥ ϱ b α₀ α₁ M₁ side hϱ hα₀ hα₁ hb hε ↦ ⟨?_, fun m ↦ ?_⟩⟩
  · rw [hNc]
    exact isLocalizationDomain_fiveCubes hNc3 μ ν κ
  · rw [hNc]
    exact cubeInterior_two_fiveCubes_eq_empty hNc3 hμν.ne hμκ.ne hνκ.ne
  · obtain ⟨hpM, hpw⟩ := meets_and_plaquetteHolonomy_eq_of_edge (Pi.single · 1) hμν hA hz
      (hne _ _ μ (by simp [hμν.ne])) (fun h ↦ by simpa using congrFun h ν) hVw hV1
    exact ⟨_, hpM, hpw⟩
  · rw [← hw']
    exact norm_sub_one_le_of_edge_of_twistedField (Pi.single · 1) hμκ hνκ hA hB hAκ hBκ h1'
      (hP _ h2) (hP _ h3) (hP _ h4) (hP _ h5) (hP _ h6) u hdec hA'
  · exact not_isRegularDecompositionMeets_pairGaugeTransform_of_edge (Pi.single · 1) hμκ hνκ hA
      hB hAκ hBκ h1' (hP _ h2) (hP _ h3) (hP _ h4) (hP _ h5) (hP _ h6) (hw.trans_eq hw'.symm) u 0
      U A'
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
