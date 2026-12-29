/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClassMeets
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularClassWallConnectedOrbit

/-!
# The five wall-connected cubes of F3: a localization domain, and outside the class on the
intersecting plaquettes at `w = -1`

Review RV117 (A1, A3; coordinator ruling 38 items 1–3), at the family of
`exists_wallConnected_mem_balabanSet_not_isAxialContinuation`.

* `isLocalizationDomain_fiveCubes`: the five cubes `e_ν, e_ν + e_κ, e_ν + e_κ + e_μ, e_μ + e_κ,
  e_μ` of the torus of cubes `(ℤ/N)^ι` (`N ≥ 3`) form a localization domain (CMP 109 p. 257,
  `IsLocalizationDomain`): consecutive cubes are adjacent in the wall graph.
* `cubeInterior_two_fiveCubes_eq_empty`: their twice-shrunk interior `X̃^{-2}` of (1.16) is empty
  (the shift by `e_μ + e_ν` leaves the family from every cube), so (1.16) bounds nothing there.
* `exists_wallConnected_mem_balabanSet_not_isRegularDecompositionMeets` (companion 4 of the class
  `IsRegularDecompositionMeets`, at `w = -1` only): the pair of F3 lies in `balabanSet` (the Lean
  class) and its family is a localization domain with empty `X̃^{-2}`, while at `w = -1` NO
  representative of its orbit under the gauge transformations with values in the units has a
  decomposition in the class on the intersecting plaquettes once `α₀ ξ² ≤ 1` (through the
  extension clause (1.14)). For a general `w` the review's threshold
  `2 α₀ ξ² + e^{6 ξ α₁} - 1` (through (1.11), by hand) is NOT compiled here.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

section Cubes

variable {Nc : ℕ}

omit [Fintype ι] in
/-- A unit vector of the torus of cubes is not `0` (`N ≥ 2`). -/
theorem single_one_ne_zero_of_two_le (h2 : 2 ≤ Nc) (μ : ι) :
    (Pi.single μ (1 : ZMod Nc) : ι → ZMod Nc) ≠ 0 := fun h ↦ by
  have h1 := congrFun h μ
  rw [Pi.single_eq_same, Pi.zero_apply] at h1
  have hF : Fact (1 < Nc) := ⟨by omega⟩
  exact one_ne_zero h1

/-- **The five cubes of F3 form a localization domain** (CMP 109 p. 257, `𝒟_j`: finite, nonempty,
wall-connected; `IsLocalizationDomain`): on the torus of cubes `(ℤ/N)^ι` with `N ≥ 3`, the cubes
`c₀ = e_ν`, `c₁ = c₀ + e_κ`, `c₂ = c₁ + e_μ`, `c₃ = e_μ + e_κ`, `c₄ = e_μ` are connected in the wall
graph (consecutive ones differ by a unit vector). -/
theorem isLocalizationDomain_fiveCubes (h3 : 3 ≤ Nc) (μ ν κ : ι) :
    IsLocalizationDomain Nc ({Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single μ 1 + Pi.single κ 1,
      Pi.single μ 1} : Finset (ι → ZMod Nc)) := by
  unfold IsLocalizationDomain
  set S : Set (ι → ZMod Nc) := Set.range fun i : ι ↦ Pi.single i (1 : ZMod Nc) with hS
  set X : Set (ι → ZMod Nc) := ↑({Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single μ 1 + Pi.single κ 1,
      Pi.single μ 1} : Finset (ι → ZMod Nc)) with hX
  have hadj : ∀ (a : ι → ZMod Nc) (d : ι) (ha : a ∈ X) (hb : a + Pi.single d 1 ∈ X),
      ((SimpleGraph.addCayley S).induce X).Adj ⟨a, ha⟩ ⟨a + Pi.single d 1, hb⟩ := by
    intro a d ha hb
    refine (SimpleGraph.addCayley_adj' S a (a + Pi.single d 1)).2 ⟨fun h ↦ ?_,
      ⟨Pi.single d 1, ⟨d, rfl⟩, Or.inl rfl⟩⟩
    exact single_one_ne_zero_of_two_le (by omega) d
      (add_left_cancel (h.symm.trans (add_zero a).symm))
  have m0 : Pi.single ν 1 ∈ X := by simp [hX]
  have m1 : Pi.single ν 1 + Pi.single κ 1 ∈ X := by simp [hX]
  have m2 : Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1 ∈ X := by simp [hX]
  have m3 : Pi.single μ 1 + Pi.single κ 1 ∈ X := by simp [hX]
  have m4 : Pi.single μ 1 ∈ X := by simp [hX]
  have r01 := (hadj _ κ m0 m1).reachable
  have r12 := (hadj _ μ m1 m2).reachable
  have e32 : (Pi.single μ (1 : ZMod Nc) + Pi.single κ 1 + Pi.single ν 1 : ι → ZMod Nc) =
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1 := by abel
  have r32 : ((SimpleGraph.addCayley S).induce X).Reachable ⟨_, m3⟩ ⟨_, m2⟩ := by
    have h := (hadj _ ν m3 (e32 ▸ m2)).reachable
    convert h using 2
    exact e32.symm
  have r43 := (hadj _ κ m4 m3).reachable
  have r02 := r01.trans r12
  have r03 := r02.trans r32.symm
  have r04 := r03.trans r43.symm
  have : Nonempty X := ⟨⟨_, m0⟩⟩
  refine SimpleGraph.Connected.mk (fun x y ↦ ?_)
  have hr : ∀ z : X, ((SimpleGraph.addCayley S).induce X).Reachable ⟨_, m0⟩ z := by
    rintro ⟨z, hz⟩
    simp only [hX, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact r01
    · exact r02
    · exact r03
    · exact r04
  exact (hr x).symm.trans (hr y)

/-- **The twice-shrunk interior of the five cubes is empty** (`X̃^{-2}` of CMP 109 (1.16),
`cubeInterior 2`): every cube of the family has index `1` in the direction `μ` or `ν`, and every
cube has indices `0` or `1` there, so the shift by `e_μ + e_ν` leaves the family (`N ≥ 3`). -/
theorem cubeInterior_two_fiveCubes_eq_empty (h3 : 3 ≤ Nc) {μ ν κ : ι} (hμν : μ ≠ ν)
    (hμκ : μ ≠ κ) (hνκ : ν ≠ κ) :
    cubeInterior 2 (({Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single μ 1 + Pi.single κ 1,
      Pi.single μ 1} : Finset (ι → ZMod Nc)) : Set (ι → ZMod Nc)) = ∅ := by
  have : Fact (1 < Nc) := ⟨by omega⟩
  have h20 : (2 : ZMod Nc) ≠ 0 := fun h ↦ by
    have := (ZMod.natCast_eq_zero_iff 2 Nc).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h21 : (2 : ZMod Nc) ≠ 1 := fun h ↦ by
    have h' : ((2 : ℕ) : ZMod Nc) = ((1 : ℕ) : ZMod Nc) := by exact_mod_cast h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h'
    omega
  have h10 : (1 : ZMod Nc) ≠ 0 := one_ne_zero
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have hmem := hc (Pi.single μ 1 + Pi.single ν 1) fun i ↦ by
    by_cases hi : i = μ
    · subst hi
      simp [hμν]
    · by_cases hj : i = ν
      · subst hj
        simp [hi]
      · simp [hi, hj]
  have hc0 := hc 0 fun i ↦ by simp
  have h0fun : (fun i ↦ (((0 : ι → ℤ) i : ℤ) : ZMod Nc)) = 0 := funext fun i ↦ by simp
  rw [h0fun, add_zero] at hc0
  have key : ∀ x ∈ ({Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single μ 1 + Pi.single κ 1,
      Pi.single μ 1} : Finset (ι → ZMod Nc)), (x μ = 0 ∨ x μ = 1) ∧ (x ν = 0 ∨ x ν = 1) ∧
      (x μ = 1 ∨ x ν = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp [hμν, hμν.symm, hμκ, hνκ]
  have hcx : c ∈ ({Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single μ 1 + Pi.single κ 1,
      Pi.single μ 1} : Finset (ι → ZMod Nc)) :=
    Finset.mem_coe.1 hc0
  have hdx : (c + fun i ↦ (((Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) i : ℤ) : ZMod Nc)) ∈
      ({Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single μ 1 + Pi.single κ 1,
      Pi.single μ 1} : Finset (ι → ZMod Nc)) :=
    Finset.mem_coe.1 hmem
  obtain ⟨-, -, h1⟩ := key c hcx
  obtain ⟨hμ', hν', -⟩ := key _ hdx
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν,
    Pi.single_eq_of_ne hμν.symm] at hμ' hν'
  push_cast at hμ' hν'
  rcases h1 with h1 | h1
  · rw [h1] at hμ'
    rcases hμ' with h | h
    · exact h20 (by rw [← h]; ring)
    · exact h21 (by rw [← h]; ring)
  · rw [h1] at hν'
    rcases hν' with h | h
    · exact h20 (by rw [← h]; ring)
    · exact h21 (by rw [← h]; ring)

end Cubes

section Exclusion

/-- **Companion 4 of the class on the intersecting plaquettes, at `w = -1`: the F3 pair is
excluded at every representative** (reviews RV114 F3, RV117 A1, A3; coordinator ruling 38). A
READING throughout: the class `IsRegularDecompositionMeets` is the reading of CMP 109 (1.11)–(1.14)
on the intersecting plaquettes (R3 of review RV117). COMPILED, on the torus `(ℤ/T)^ι`,
`T = towerSize L N K`, cubes of side `M L^j ≥ 2`, `3 M L^j ≤ T`, `μ < ν < κ`, `w ∈ SU(n)`: there
are five cubes `Xc` of `π_j` (consecutive ones sharing a wall) and a field `V` such that
* `Xc` is a localization domain (`IsLocalizationDomain`, CMP 109 p. 257) with empty
  twice-shrunk interior `X̃^{-2}` (so (1.16) bounds nothing at this family);
* a plaquette with a corner in the domain has holonomy `w`;
* WEAKER THAN THE REVIEW'S STATEMENT, at `w = -1` only (and `n` nonempty): for all constants with
  `α₀ ξ² ≤ 1`, NO gauge transformation `u` with values in the units and no decomposition `U`, `A′`
  makes the transformed pair a member of `IsRegularDecompositionMeets` (through its extension
  clause (1.14): two intersecting plaquettes of every extension have
  `‖∂W(p₁) - 1‖ + ‖∂W(p₂) - 1‖ ≥ 2`). For a general `w` the review's threshold
  `‖w − 1‖ ≥ 2 α₀ ξ² + e^{6 ξ α₁} − 1` through (1.11) is by hand, NOT compiled;
* the pair lies in `balabanSet` (the Lean class (i)–(iii), plaquettes lying on the domain; the
  tower condition by vacuity) at every class constant `εᵥ ≤ ‖w - 1‖ / 2`, with no axial
  continuation and no real axial minimiser. -/
theorem exists_wallConnected_mem_balabanSet_not_isRegularDecompositionMeets {μ ν κ : ι}
    (hμν : μ < ν) (hνκ : ν < κ) {M j : ℕ} (hs : 2 ≤ M * L ^ j)
    (hT : 3 * (M * L ^ j) ≤ towerSize L N K) (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) (V : LevelField ι n L N K),
      IsLocalizationDomain (cubeCount (towerSize L N K) M L j) Xc ∧
      cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j))) = ∅ ∧
      (∃ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        p.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) ∧
          plaquetteHolonomy (Pi.single · 1) V p = w) ∧
      ((w : Matrix n n ℂ) = -1 → Nonempty n → ∀ (ξ α₀ α₁ γ₀ : ℝ) (side : ℕ) (b : ℝ),
        α₀ * ξ ^ 2 ≤ 1 → ∀ (u : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ)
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
  have hs0 : 0 < M * L ^ j := lt_of_lt_of_le (by norm_num) hs
  have hNc3 : 3 ≤ cubeCount (towerSize L N K) M L j := (Nat.le_div_iff_mul_le hs0).2 hT
  obtain ⟨Xc, V, ⟨c₀, c₁, c₂, c₃, c₄, hX, h0, h4, h1, h2, -, h34⟩, ⟨p, hpM, hpw, -⟩, hR3, H⟩ :=
    exists_wallConnected_mem_balabanSet_forall_gaugeTransform hμν hνκ hs hT w
  subst h0 h4 h1 h2 h34
  refine ⟨Xc, V, ?_, ?_, ⟨p, hpM, hpw⟩, fun hw hn ξ α₀ α₁ γ₀ side b hc u U A' hmem ↦ ?_, H⟩
  · rw [hX]
    exact isLocalizationDomain_fiveCubes hNc3 μ ν κ
  · rw [hX]
    exact cubeInterior_two_fiveCubes_eq_empty hNc3 hμν.ne (hμν.trans hνκ).ne hνκ.ne
  · obtain ⟨p₁, p₂, hp₁, hp₂, hsum⟩ := hR3 hw hn
    obtain ⟨-, -, -, -, ⟨W, -, hW, h14⟩, -⟩ := hmem
    have e₁ := h14 p₁ hp₁
    have e₂ := h14 p₂ hp₂
    have e₃ := hsum u W hW
    linarith

end Exclusion

end LatticeGauge.LargeField
