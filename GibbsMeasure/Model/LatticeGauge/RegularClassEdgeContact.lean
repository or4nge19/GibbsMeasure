/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# An edge contact in the regular class: the plaquettes on the domain and the cube gauge per box

Review RV114 finding F3 (coordinator ruling 34 item 3), the part on the conditions (i)–(iii) of
T. Bałaban, CMP 109 (1987), (1.11)–(1.14). The regular class `IsRegularDecomposition` reads (1.11)
and (1.14) on the plaquettes LYING ON the set of sites `Ξ` (`PlaquettesNearOne`,
`LatticePlaquette.IsOn`: the four links meet `Ξ`), while CMP 109 p. 250 names the plaquettes
INTERSECTING `X` (a corner in `X`, `LatticePlaquette.Meets`; which plaquettes "on X" in (1.11),
(1.14) ranges over is a READING, three readings, review RV117 A1). This file shows, for a
general lattice `X` with unit steps `e`, that a field with a non-trivial holonomy around a
codimension-2 edge of `Ξ` satisfies (i)–(iii) as formalised.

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

The local configuration (Example X of review RV111): sites `z`, `A = z + e ν`, `B = z + e μ`,
`y = z + e μ + e ν` with `A, B ∈ Ξ`, `z, y ∉ Ξ`, and no other neighbour of `z` or of `y` in `Ξ`
(`z - e d ∉ Ξ`; `z + e d ∈ Ξ` only for `d ∈ {μ, ν}`; `y + e d ∉ Ξ`; `y - e d ∈ Ξ` only for
`d ∈ {μ, ν}`); the field is `w` on the link `A → y`, `w⁻¹` on the link `z → A`, `1` elsewhere.

* `plaquetteHolonomy_eq_one_of_isOn_of_edge`: every plaquette lying on `Ξ` has holonomy `1` (the
  only one through the two non-unit links is the square at `z` in the directions `μ, ν`);
* `plaquettesNearOne_of_edge`: the plaquette clause of (1.11) and (1.14) at every radius `c > 0`;
* `update_mem_latticeBox`, `notMem_latticeBox_of_edge`: a box of the torus `(ℤ/T)^ι` is a product
  set, so a box inside `Ξ` containing `A` does not contain `B` (else it contains `y`);
* `hasCubeGauge_of_edge`: the cube gauge condition (1.12) with a gauge PER BOX (`w` at `y` and `z`
  for a box containing `A`, `1` otherwise) and `Y = 0`; no single gauge serves every box;
* `isRegularDecomposition_of_edge`: the pair `(U, 0)` with `A′ = 0` is a regular decomposition
  (i)–(iii) at all positive radii;
* `meets_and_plaquetteHolonomy_eq_of_edge`: the plaquette at `A` in the directions `μ, ν` meets
  `Ξ` (a corner in `Ξ`: an intersecting plaquette, CMP 109 p. 250) and has holonomy `w`.
-/

@[expose] public section

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] (e : ι → X)

section Holonomy

/-- **Every plaquette lying on `Ξ` has holonomy `1` at an edge-contact field** (review RV114 F3;
`LatticePlaquette.IsOn`, the reading of CMP 109 (1.11), (1.14) in `PlaquettesNearOne`). With
`A = z + e ν`, `B = z + e μ` in `Ξ`, `z`, `y = z + e μ + e ν` outside, no other neighbour of `z`
or `y` in `Ξ`, and a field `V` equal to `w` on `A → y`, `w⁻¹` on `z → A` and `1` elsewhere, every
plaquette whose four links meet `Ξ` has holonomy `1`: a plaquette lying on `Ξ` through one of the
two non-unit links is the square at `z` in the directions `μ < ν`, of holonomy `w⁻¹ w = 1`. -/
theorem plaquetteHolonomy_eq_one_of_isOn_of_edge {G : Type*} [Group G] {Ξ : Set X} {μ ν : ι}
    (hμν : μ < ν) {z : X} (hA : z + e ν ∈ Ξ) (hB : z + e μ ∈ Ξ) (hz : z ∉ Ξ)
    (hy : z + e μ + e ν ∉ Ξ) (hzn : ∀ d, z - e d ∉ Ξ) (hzp : ∀ d, z + e d ∈ Ξ → d = μ ∨ d = ν)
    (hyp : ∀ d, z + e μ + e ν + e d ∉ Ξ) (hyn : ∀ d, z + e μ + e ν - e d ∈ Ξ → d = μ ∨ d = ν)
    {w : G} {V : LatticeLink X ι → G} (hVw : V ⟨z + e ν, μ⟩ = w) (hVw' : V ⟨z, ν⟩ = w⁻¹)
    (hV1 : ∀ l, l ≠ ⟨z + e ν, μ⟩ → l ≠ ⟨z, ν⟩ → V l = 1) {p : LatticePlaquette X ι}
    (hp : p.IsOn e Ξ) : plaquetteHolonomy e V p = 1 := by
  have hzA : z ≠ z + e ν := fun h ↦ hz (by rw [h]; exact hA)
  have hzB : z + e μ ≠ z := fun h ↦ hz (by rw [← h]; exact hB)
  have hyc : z + e ν + e μ = z + e μ + e ν := add_right_comm _ _ _
  have hP₀ : plaquetteHolonomy e V ⟨z, μ, ν, hμν⟩ = 1 := by
    have e1 : V ⟨z, μ⟩ = 1 := hV1 _ (fun h ↦ hzA (congrArg LatticeLink.site h))
      (fun h ↦ hμν.ne (congrArg LatticeLink.dir h))
    have e2 : V ⟨z + e μ, ν⟩ = 1 := hV1 _ (fun h ↦ hμν.ne' (congrArg LatticeLink.dir h))
      (fun h ↦ hzB (congrArg LatticeLink.site h))
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [e1, e2, hVw, hVw']
    simp
  obtain ⟨s, d1, d2, h12⟩ := p
  simp only [LatticePlaquette.IsOn, LatticeLink.Meets] at hp
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hp
  by_cases hP : s = z ∧ d1 = μ ∧ d2 = ν
  · have hpz : (⟨s, d1, d2, h12⟩ : LatticePlaquette X ι) = ⟨z, μ, ν, hμν⟩ := by
      obtain ⟨rfl, rfl, rfl⟩ := hP
      rfl
    rw [hpz]
    exact hP₀
  have n1a : (⟨s, d1⟩ : LatticeLink X ι) ≠ ⟨z + e ν, μ⟩ := by
    intro h
    obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
    rw [hs, hd, hyc] at hm2
    rcases hm2 with hm | hm
    · exact hy hm
    · exact hyp d2 hm
  have n1b : (⟨s, d1⟩ : LatticeLink X ι) ≠ ⟨z, ν⟩ := by
    intro h
    obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
    rw [hs] at hm4
    rcases hm4 with hm | hm
    · exact hz hm
    · rcases hzp d2 hm with h2 | h2
      · rw [hd, h2] at h12
        exact lt_asymm hμν h12
      · rw [hd, h2] at h12
        exact lt_irrefl _ h12
  have n2a : (⟨s + e d1, d2⟩ : LatticeLink X ι) ≠ ⟨z + e ν, μ⟩ := by
    intro h
    obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
    have hs' : s = z + e ν - e d1 := eq_sub_of_add_eq hs
    rw [hd] at hm3 h12
    rcases hm3 with hm | hm
    · rw [hs', show z + e ν - e d1 + e μ = z + e μ + e ν - e d1 by abel] at hm
      rcases hyn d1 hm with h1 | h1
      · rw [h1] at h12
        exact lt_irrefl _ h12
      · rw [h1] at h12
        exact lt_asymm hμν h12
    · rw [hs', show z + e ν - e d1 + e μ + e d1 = z + e μ + e ν by abel] at hm
      exact hy hm
  have n2b : (⟨s + e d1, d2⟩ : LatticeLink X ι) ≠ ⟨z, ν⟩ := by
    intro h
    obtain ⟨hs, -⟩ := LatticeLink.mk.inj h
    rcases hm1 with hm | hm
    · rw [eq_sub_of_add_eq hs] at hm
      exact hzn d1 hm
    · rw [hs] at hm
      exact hz hm
  have n3a : (⟨s + e d2, d1⟩ : LatticeLink X ι) ≠ ⟨z + e ν, μ⟩ := by
    intro h
    obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
    have hs' : s = z + e ν - e d2 := eq_sub_of_add_eq hs
    rw [hd] at hm2 h12
    rcases hm2 with hm | hm
    · rw [hs', show z + e ν - e d2 + e μ = z + e μ + e ν - e d2 by abel] at hm
      rcases hyn d2 hm with h2 | h2
      · rw [h2] at h12
        exact lt_irrefl _ h12
      · exact hP ⟨by rw [hs', h2, add_sub_cancel_right], hd, h2⟩
    · rw [hs', show z + e ν - e d2 + e μ + e d2 = z + e μ + e ν by abel] at hm
      exact hy hm
  have n3b : (⟨s + e d2, d1⟩ : LatticeLink X ι) ≠ ⟨z, ν⟩ := by
    intro h
    obtain ⟨hs, -⟩ := LatticeLink.mk.inj h
    rcases hm4 with hm | hm
    · rw [eq_sub_of_add_eq hs] at hm
      exact hzn d2 hm
    · rw [hs] at hm
      exact hz hm
  have n4a : (⟨s, d2⟩ : LatticeLink X ι) ≠ ⟨z + e ν, μ⟩ := by
    intro h
    obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
    rw [hs, hd, hyc] at hm3
    rcases hm3 with hm | hm
    · exact hy hm
    · exact hyp d1 hm
  have n4b : (⟨s, d2⟩ : LatticeLink X ι) ≠ ⟨z, ν⟩ := by
    intro h
    obtain ⟨hs, hd⟩ := LatticeLink.mk.inj h
    rcases hm1 with hm | hm
    · rw [hs] at hm
      exact hz hm
    · rw [hs] at hm
      rcases hzp d1 hm with h1 | h1
      · exact hP ⟨hs, h1, hd⟩
      · rw [h1, hd] at h12
        exact lt_irrefl _ h12
  simp only [plaquetteHolonomy, squareHolonomy]
  rw [hV1 _ n1a n1b, hV1 _ n2a n2b, hV1 _ n3a n3b, hV1 _ n4a n4b]
  simp

/-- **The plaquette at `A` meets `Ξ` and carries the holonomy `w`** (CMP 109 p. 250 names the
plaquettes INTERSECTING `X`; `LatticePlaquette.Meets`): at the edge-contact field the square at
`A = z + e ν` in the directions `μ < ν` has the corner `A ∈ Ξ` and holonomy `w`.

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
reading on the plaquettes whose four bonds intersect `X`, the Lean class, it satisfies (i)–(iii). -/
theorem meets_and_plaquetteHolonomy_eq_of_edge {G : Type*} [Group G] {Ξ : Set X} {μ ν : ι}
    (hμν : μ < ν) {z : X} (hA : z + e ν ∈ Ξ) (hz : z ∉ Ξ) (hyz : z + e μ + e ν ≠ z)
    (hν : e ν ≠ 0) {w : G} {V : LatticeLink X ι → G} (hVw : V ⟨z + e ν, μ⟩ = w)
    (hV1 : ∀ l, l ≠ ⟨z + e ν, μ⟩ → l ≠ ⟨z, ν⟩ → V l = 1) :
    (⟨z + e ν, μ, ν, hμν⟩ : LatticePlaquette X ι).Meets e Ξ ∧
      plaquetteHolonomy e V ⟨z + e ν, μ, ν, hμν⟩ = w := by
  refine ⟨Or.inl hA, ?_⟩
  have hAz : z + e ν ≠ z := fun h ↦ hz (by rw [← h]; exact hA)
  have e2 : V ⟨z + e ν + e μ, ν⟩ = 1 := hV1 _ (fun h ↦ hμν.ne' (congrArg LatticeLink.dir h))
    (fun h ↦ hyz ((add_right_comm _ _ _).trans (congrArg LatticeLink.site h)))
  have e3 : V ⟨z + e ν + e ν, μ⟩ = 1 := hV1 _
    (fun h ↦ hν (add_left_cancel ((congrArg LatticeLink.site h).trans (add_zero _).symm)))
    (fun h ↦ hμν.ne (congrArg LatticeLink.dir h))
  have e4 : V ⟨z + e ν, ν⟩ = 1 := hV1 _ (fun h ↦ hμν.ne' (congrArg LatticeLink.dir h))
    (fun h ↦ hAz (congrArg LatticeLink.site h))
  simp only [plaquetteHolonomy, squareHolonomy]
  rw [hVw, e2, e3, e4]
  simp

end Holonomy

section Box

omit [LinearOrder ι] in
/-- **A lattice box of the torus is a product set**: with two of its sites `x`, `x'` the box of
`(ℤ/T)^ι` contains the site with the coordinate `μ` of `x'` and the other coordinates of `x`. -/
theorem update_mem_latticeBox [Fintype ι] [DecidableEq ι] {T : ℕ} {x₀ x x' : ι → ZMod T}
    {S : ℕ} (hx : x ∈ latticeBox (Pi.single · 1) x₀ S) (hx' : x' ∈ latticeBox (Pi.single · 1) x₀ S)
    (μ : ι) : Function.update x μ (x' μ) ∈ latticeBox (Pi.single · 1) x₀ S := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨t', ht', rfl⟩ := hx'
  have hsum : ∀ (t : ι → ℕ) (ν : ι),
      (∑ i, t i • (Pi.single i 1 : ι → ZMod T)) ν = (t ν : ZMod T) := fun t ν ↦ by
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨Function.update t μ (t' μ), fun i ↦ ?_, funext fun ν ↦ ?_⟩
  · rcases eq_or_ne i μ with rfl | h
    · rw [Function.update_self]
      exact ht' i
    · rw [Function.update_of_ne h]
      exact ht i
  · rcases eq_or_ne ν μ with rfl | h
    · rw [Function.update_self, Pi.add_apply, Pi.add_apply, hsum, hsum, Function.update_self]
    · rw [Function.update_of_ne h, Pi.add_apply, Pi.add_apply, hsum, hsum,
        Function.update_of_ne h]

omit [LinearOrder ι] in
/-- **A box of the torus inside `Ξ` containing `A = z + e ν` does not contain `B = z + e μ`** when
`y = z + e μ + e ν ∉ Ξ` (a box is a product set, `update_mem_latticeBox`). -/
theorem notMem_latticeBox_of_edge [Fintype ι] [DecidableEq ι] {T : ℕ} {Ξ : Set (ι → ZMod T)}
    {μ ν : ι} (hμν : μ ≠ ν) {z : ι → ZMod T} (hy : z + Pi.single μ 1 + Pi.single ν 1 ∉ Ξ)
    {x₀ : ι → ZMod T} {S : ℕ} (hsub : latticeBox (Pi.single · 1) x₀ S ⊆ Ξ)
    (hA : z + Pi.single ν 1 ∈ latticeBox (Pi.single · 1) x₀ S) :
    z + Pi.single μ 1 ∉ latticeBox (Pi.single · 1) x₀ S := fun hB ↦ by
  have hu : Function.update (z + Pi.single ν 1) μ ((z + Pi.single μ 1 : ι → ZMod T) μ) =
      z + Pi.single μ 1 + Pi.single ν 1 := by
    funext d
    rcases eq_or_ne d μ with rfl | h
    · simp [Pi.single_eq_of_ne hμν]
    · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
  have h := update_mem_latticeBox hA hB μ
  rw [hu] at h
  exact hy (hsub h)

end Box

section Regular

variable [Fintype ι] [CStarAlgebra A]

omit [Fintype ι] in
/-- **The plaquette clause of (1.11) and (1.14) at an edge-contact field** (`PlaquettesNearOne`, the
plaquettes lying on `Ξ`), at every radius `c > 0`: `plaquetteHolonomy_eq_one_of_isOn_of_edge` for
the unitary field `U` read in the units. -/
theorem plaquettesNearOne_of_edge {Ξ : Set X} {μ ν : ι} (hμν : μ < ν) {z : X}
    (hA : z + e ν ∈ Ξ) (hB : z + e μ ∈ Ξ) (hz : z ∉ Ξ) (hy : z + e μ + e ν ∉ Ξ)
    (hzn : ∀ d, z - e d ∉ Ξ) (hzp : ∀ d, z + e d ∈ Ξ → d = μ ∨ d = ν)
    (hyp : ∀ d, z + e μ + e ν + e d ∉ Ξ) (hyn : ∀ d, z + e μ + e ν - e d ∈ Ξ → d = μ ∨ d = ν)
    {w : unitary A} {U : LatticeLink X ι → unitary A} (hUw : U ⟨z + e ν, μ⟩ = w)
    (hUw' : U ⟨z, ν⟩ = w⁻¹) (hU1 : ∀ l, l ≠ ⟨z + e ν, μ⟩ → l ≠ ⟨z, ν⟩ → U l = 1) {c : ℝ}
    (hc : 0 < c) : PlaquettesNearOne e Ξ c (Unitary.toUnits ∘ U) := by
  intro p hp
  rw [plaquetteHolonomy_eq_one_of_isOn_of_edge e hμν hA hB hz hy hzn hzp hyp hyn
    (w := Unitary.toUnits w) (V := Unitary.toUnits ∘ U) (by rw [Function.comp_apply, hUw])
    (by rw [Function.comp_apply, hUw', map_inv])
    (fun l h1 h2 ↦ by rw [Function.comp_apply, hU1 l h1 h2, map_one]) hp]
  simpa using hc

/-- **The cube gauge condition (1.12) at an edge-contact field, with a gauge per box**
(`HasCubeGauge`, CMP 109 (1.12) on the links meeting each box): if no box of side at most `side`
inside `Ξ` contains both `A = z + e ν` and `B = z + e μ` (on the torus:
`notMem_latticeBox_of_edge`), then for every box the gauge equal to `w` at `y = z + e μ + e ν`
and `z` (if the box contains `A`) or the unit gauge (otherwise) brings every link meeting the box
to `1 = exp (i ξ 0)`. No single gauge serves all boxes (with `u(y) = w` the link `B → y` becomes
`w⁻¹`). -/
theorem hasCubeGauge_of_edge {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))}
    {Ξ : Set X} {μ ν : ι} {z : X} (hA : z + e ν ∈ Ξ) (hz : z ∉ Ξ) (hy : z + e μ + e ν ∉ Ξ)
    (hzn : ∀ d, z - e d ∉ Ξ) (hzp : ∀ d, z + e d ∈ Ξ → d = μ ∨ d = ν)
    (hyp : ∀ d, z + e μ + e ν + e d ∉ Ξ) (hyn : ∀ d, z + e μ + e ν - e d ∈ Ξ → d = μ ∨ d = ν)
    {side : ℕ} (hAB : ∀ (x₀ : X) (s : ℕ), s ≤ side → latticeBox e x₀ s ⊆ Ξ →
      z + e ν ∈ latticeBox e x₀ s → z + e μ ∉ latticeBox e x₀ s)
    {w : unitary A} (hw : w ∈ G) {U : LatticeLink X ι → unitary A} (hUw : U ⟨z + e ν, μ⟩ = w)
    (hUw' : U ⟨z, ν⟩ = w⁻¹) (hU1 : ∀ l, l ≠ ⟨z + e ν, μ⟩ → l ≠ ⟨z, ν⟩ → U l = 1) {ξ b : ℝ}
    (hb : 0 < b) : HasCubeGauge e G hG Ξ ξ side b U := by
  classical
  intro x₀ s hs hsub
  have hexp : ∀ l, selfAdjoint.expUnitary (ξ • (0 : LatticeLink X ι → selfAdjoint A) l) = 1 :=
    fun l ↦ by simp [selfAdjoint.expUnitary_zero]
  have hY : ∀ l, ‖((0 : LatticeLink X ι → selfAdjoint A) l : A)‖ < b ∧
      Complex.I • (((0 : LatticeLink X ι → selfAdjoint A) l : A)) ∈ Unitary.lieAlgebra G hG :=
    fun l ↦ ⟨by simpa using hb, by simp [zero_mem]⟩
  have hgrad : ∀ (l : LatticeLink X ι) (ν' : ι),
      ‖latticeGrad e ξ (fun l ↦ (((0 : LatticeLink X ι → selfAdjoint A) l : A))) ν' l‖ < b :=
    fun _ _ ↦ by simpa [latticeGrad_apply] using hb
  have hAy : z + e ν + e μ = z + e μ + e ν := add_right_comm _ _ _
  by_cases hAb : z + e ν ∈ latticeBox e x₀ s
  · have hBb : z + e μ ∉ latticeBox e x₀ s := hAB x₀ s hs hsub hAb
    refine ⟨fun x ↦ if x = z + e μ + e ν ∨ x = z then w else 1, 0, fun x ↦ ?_,
      fun l hl ↦ ⟨?_, (hY l).1, (hY l).2⟩, fun l ν' _ ↦ hgrad l ν'⟩
    · dsimp only
      split_ifs
      · exact hw
      · exact G.one_mem
    rw [hexp l, gaugeTransform_apply]
    have hl' : l.site ∈ latticeBox e x₀ s ∨ l.site + e l.dir ∈ latticeBox e x₀ s := hl
    have hAyne : z + e ν ≠ z + e μ + e ν := fun h ↦ hy (by rw [← h]; exact hA)
    have hAzne : z + e ν ≠ z := fun h ↦ hz (by rw [← h]; exact hA)
    by_cases h1 : l = ⟨z + e ν, μ⟩
    · subst h1
      simp [hUw, hAy, hAyne, hAzne]
    by_cases h2 : l = ⟨z, ν⟩
    · subst h2
      simp [hUw', hAyne, hAzne]
    -- every other link meeting the box avoids `y` and `z` at both ends
    obtain ⟨x, d⟩ := l
    have hxb : x ∈ latticeBox e x₀ s ∨ x + e d ∈ latticeBox e x₀ s := hl'
    have hsy : x ≠ z + e μ + e ν := by
      intro hx
      rw [hx] at hxb
      rcases hxb with hb' | hb'
      · exact hy (hsub hb')
      · exact hyp d (hsub hb')
    have hsz : x ≠ z := by
      intro hx
      rw [hx] at hxb
      rcases hxb with hb' | hb'
      · exact hz (hsub hb')
      · rcases hzp d (hsub hb') with hd | hd
        · rw [hd] at hb'
          exact hBb hb'
        · exact h2 (by rw [hx, hd])
    have hty : x + e d ≠ z + e μ + e ν := by
      intro ht
      have hx : x = z + e μ + e ν - e d := eq_sub_of_add_eq ht
      rcases hxb with hb' | hb'
      · have hm : z + e μ + e ν - e d ∈ Ξ := by
          rw [← hx]
          exact hsub hb'
        rcases hyn d hm with hd | hd
        · exact h1 (by rw [hx, hd, show z + e μ + e ν - e μ = z + e ν by abel])
        · rw [hx, hd, show z + e μ + e ν - e ν = z + e μ by abel] at hb'
          exact hBb hb'
      · rw [ht] at hb'
        exact hy (hsub hb')
    have htz : x + e d ≠ z := by
      intro ht
      have hx : x = z - e d := eq_sub_of_add_eq ht
      rcases hxb with hb' | hb'
      · rw [hx] at hb'
        exact hzn d (hsub hb')
      · rw [ht] at hb'
        exact hz (hsub hb')
    simp [hU1 _ h1 h2, hsy, hsz, hty, htz]
  · refine ⟨1, 0, fun _ ↦ G.one_mem, fun l hl ↦ ⟨?_, (hY l).1, (hY l).2⟩,
      fun l ν' _ ↦ hgrad l ν'⟩
    rw [hexp l, gaugeTransform_apply]
    have hl' : l.site ∈ latticeBox e x₀ s ∨ l.site + e l.dir ∈ latticeBox e x₀ s := hl
    have h1 : l ≠ ⟨z + e ν, μ⟩ := by
      rintro rfl
      rcases hl' with hb' | hb'
      · exact hAb hb'
      · have hb'' : z + e ν + e μ ∈ Ξ := hsub hb'
        rw [hAy] at hb''
        exact hy hb''
    have h2 : l ≠ ⟨z, ν⟩ := by
      rintro rfl
      rcases hl' with hb' | hb'
      · exact hz (hsub hb')
      · exact hAb hb'
    simp [hU1 _ h1 h2]

/-- **An edge-contact pair is a regular decomposition** (CMP 109 (1.11)–(1.14) as formalised,
`IsRegularDecomposition`; review RV114 F3 and B3): under the neighbour hypotheses of
`plaquetteHolonomy_eq_one_of_isOn_of_edge`, the box hypothesis of `hasCubeGauge_of_edge`, a
`G`-valued `w`, and positive radii `α₀ ξ²`, `α₁`, `γ₀` and cube-gauge bound `b`, the pair
`(U, 0)` of the edge-contact field `U` (read in the units) and the zero current, with `A′ = 0`,
satisfies (i)–(iii) on `Ξ`.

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
reading on the plaquettes whose four bonds intersect `X`, the Lean class, it satisfies (i)–(iii). -/
theorem isRegularDecomposition_of_edge {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))} {Ξ : Set X} {μ ν : ι} (hμν : μ < ν) {z : X}
    (hA : z + e ν ∈ Ξ) (hB : z + e μ ∈ Ξ) (hz : z ∉ Ξ) (hy : z + e μ + e ν ∉ Ξ)
    (hzn : ∀ d, z - e d ∉ Ξ) (hzp : ∀ d, z + e d ∈ Ξ → d = μ ∨ d = ν)
    (hyp : ∀ d, z + e μ + e ν + e d ∉ Ξ) (hyn : ∀ d, z + e μ + e ν - e d ∈ Ξ → d = μ ∨ d = ν)
    {side : ℕ} (hAB : ∀ (x₀ : X) (s : ℕ), s ≤ side → latticeBox e x₀ s ⊆ Ξ →
      z + e ν ∈ latticeBox e x₀ s → z + e μ ∉ latticeBox e x₀ s)
    {w : unitary A} (hw : w ∈ G) {U : LatticeLink X ι → unitary A} (hUw : U ⟨z + e ν, μ⟩ = w)
    (hUw' : U ⟨z, ν⟩ = w⁻¹) (hU1 : ∀ l, l ≠ ⟨z + e ν, μ⟩ → l ≠ ⟨z, ν⟩ → U l = 1)
    {ξ α₀ α₁ γ₀ b : ℝ} (hc : 0 < α₀ * ξ ^ 2) (hα₁ : 0 < α₁) (hγ₀ : 0 < γ₀) (hb : 0 < b) :
    IsRegularDecomposition e G hG Ξ ξ α₀ α₁ γ₀ side b U 0 (Unitary.toUnits ∘ U, 0) := by
  have hpl : PlaquettesNearOne e Ξ (α₀ * ξ ^ 2) (Unitary.toUnits ∘ U) :=
    plaquettesNearOne_of_edge e hμν hA hB hz hy hzn hzp hyp hyn hUw hUw' hU1 hc
  refine ⟨fun l ↦ ?_, fun l _ ↦ ⟨zero_mem _, ?_⟩,
    ⟨hpl, hasCubeGauge_of_edge e hA hz hy hzn hzp hyp hyn hAB hw hUw hUw' hU1 hb⟩,
    ⟨fun l _ ↦ by simpa using hα₁, fun l ν' _ ↦ by simpa using hα₁⟩, hpl,
    fun l _ ↦ ⟨zero_mem _, by simpa using hγ₀⟩⟩
  · by_cases h1 : l = ⟨z + e ν, μ⟩
    · rw [h1, hUw]
      exact hw
    by_cases h2 : l = ⟨z, ν⟩
    · rw [h2, hUw']
      exact G.inv_mem hw
    rw [hU1 l h1 h2]
    exact G.one_mem
  · simp [twistedField_zero]

end Regular

end LatticeGauge
