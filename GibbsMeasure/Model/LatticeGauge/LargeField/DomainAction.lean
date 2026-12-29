/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepNormalisation

/-!
# The Wilson action on a domain

T. Bałaban, CMP 102 (1985) 277, (5): the variational problem of the background field is posed
for **fields on `Ω₀`**, with the action

  `A(U) = ∑_{p ⊂ Ω₀} (1 - Re tr U(∂p))`,

the sum over the plaquettes contained in `Ω₀`, "all four vertices of `p` belong to `Ω₀`" (CMP 102b
p. 278).

* `LatticePlaquette.corners` (in `WilsonSymmetry`): the four vertices of a plaquette;
  `LatticePlaquette.meets_iff_exists_mem_corners`: a plaquette meets a set (`Meets`, a corner in
  it, the convention of the small-field sets, CMP 99 (1985) 75, p. 77) iff one of its corners lies
  in it; `meets_of_corners_subset`: a contained plaquette meets.
* `domainWilsonAction Ω₀ U`: the Wilson action on `Ω₀` of a field of a level of the tower.
* `domainWilsonAction_univ`: on the whole torus it is the Wilson action `levelWilsonAction`.
* CMP 102b (5) carries the factor `η^{d-4}` on every plaquette: the source's action is
  `η^{d-4}` times `domainWilsonAction` (`sum_zpow_mul_eq_zpow_mul_domainWilsonAction`), the same at
  `d = 4` (`zpow_card_sub_four_eq_one`), and with the same minimisers for every `d` and `η > 0`.
* `domainWilsonAction_gaugeTransform`: it is gauge invariant.
* `domainLinks`, `domainWilsonAction_congr`: the action on `Ω₀` reads only the links of the
  plaquettes contained in `Ω₀`. Both end points of these lie in `Ω₀`
  (`endpoints_mem_of_mem_domainLinks`): they are among CMP 102b's configurations on `Ω₀`, the
  links meeting `Ω₀` (p. 278, `domainLinks_subset_setOf_meets`). The links of a plaquette
  meeting `Y` are read by the action on any `Ξ ⊇ closedStar Y` (`links_subset_domainLinks`).
* `closedStar Ω₀`: the corners of the plaquettes meeting `Ω₀`. With the exterior frozen (fields
  agreeing off the links meeting `Ω₀`) the whole-torus action and (5) **on the closed star of
  `Ω₀`**, or on any larger set, differ by a constant
  (`levelWilsonAction_sub_domainWilsonAction_congr`). On `Ω₀` itself they do not: a plaquette
  straddling the boundary of `Ω₀` reads links meeting `Ω₀` and is not summed by (5) on `Ω₀`.
* `LatticePlaquette.corners_subset_cubeSites_of_meets`: a plaquette with a corner over the
  `1`-interior of a set of cubes is contained in the set (`exists_cubeIndex_add_eq`: neighbouring
  sites lie in neighbouring cubes).

## Why the domain form

On the whole torus with `Ω₀` a proper subset, the constrained problem of the carrier's
whole-torus action has flat minima of zero action that are not gauge equivalent (research note
RS14, the counterexample with an empty domain): uniqueness of the critical orbit holds for the
problem on `Ω₀` (CMP 102b Theorem 1), not in the whole-torus form.
-/

@[expose] public section

open Finset

namespace LatticeGauge

section Congr

variable {X ι : Type*} [AddCommGroup X] [LT ι]

/-- The holonomy of a plaquette meeting no site of `Ξ` reads the field only on the links with both
end points outside `Ξ`. -/
theorem plaquetteHolonomy_congr_of_not_meets {G : Type*} [Group G]
    {e : ι → X} {Ξ : Set X} {V V' : LatticeLink X ι → G}
    (h : ∀ l : LatticeLink X ι, ¬ l.Meets e Ξ → V l = V' l) {p : LatticePlaquette X ι}
    (hp : ¬ p.Meets e Ξ) :
    plaquetteHolonomy e V p = plaquetteHolonomy e V' p := by
  simp only [LatticePlaquette.Meets, not_or] at hp
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hp
  have h₂' : p.site + e p.dir2 + e p.dir1 ∉ Ξ := by rwa [add_right_comm]
  simp only [plaquetteHolonomy, squareHolonomy]
  rw [h _ (by simp only [LatticeLink.Meets, not_or]; exact ⟨h₀, h₁⟩),
    h _ (by simp only [LatticeLink.Meets, not_or]; exact ⟨h₁, h₃⟩),
    h _ (by simp only [LatticeLink.Meets, not_or]; exact ⟨h₂, h₂'⟩),
    h _ (by simp only [LatticeLink.Meets, not_or]; exact ⟨h₀, h₂⟩)]

end Congr

section Links

variable {X ι : Type*} [AddCommGroup X] [DecidableEq X] [LT ι] [DecidableEq ι]

/-- The holonomy of a plaquette is read on its four links. -/
theorem plaquetteHolonomy_congr_of_links {G : Type*} [Group G] {e : ι → X}
    {V V' : LatticeLink X ι → G} {p : LatticePlaquette X ι} (h : ∀ l ∈ p.links e, V l = V' l) :
    plaquetteHolonomy e V p = plaquetteHolonomy e V' p := by
  simp only [plaquetteHolonomy, squareHolonomy]
  rw [h _ (by simp [LatticePlaquette.mem_links]), h _ (by simp [LatticePlaquette.mem_links]),
    h _ (by simp [LatticePlaquette.mem_links]), h _ (by simp [LatticePlaquette.mem_links])]

end Links

section Corners

variable {X ι : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι]

/-- **A plaquette meets `Ξ` iff one of its corners lies in `Ξ`.** -/
theorem LatticePlaquette.meets_iff_exists_mem_corners {e : ι → X} {Ξ : Set X}
    {p : LatticePlaquette X ι} : p.Meets e Ξ ↔ ∃ y ∈ p.corners e, y ∈ Ξ := by
  simp only [LatticePlaquette.Meets, corners_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left]

/-- **A plaquette contained in `Ξ` meets `Ξ`.** -/
theorem LatticePlaquette.meets_of_corners_subset {e : ι → X} {Ξ : Set X}
    {p : LatticePlaquette X ι} (h : p.corners e ⊆ Ξ) : p.Meets e Ξ := by
  have hs : p.site ∈ p.corners e := by
    rw [corners_eq]
    exact Set.mem_insert _ _
  exact LatticePlaquette.meets_iff_exists_mem_corners.2 ⟨p.site, hs, h hs⟩

/-- **The closed star of `Ω₀`**: the corners of the plaquettes with a corner in `Ω₀`. It is the
smallest set containing every plaquette meeting `Ω₀` (`closedStar_subset_iff`). -/
def closedStar (e : ι → X) (Ω₀ : Set X) : Set X :=
  {x | ∃ p : LatticePlaquette X ι, p.Meets e Ω₀ ∧ x ∈ p.corners e}

/-- A set contains the closed star of `Ω₀` iff it contains every plaquette meeting `Ω₀`. -/
theorem closedStar_subset_iff {e : ι → X} {Ω₀ Ξ : Set X} :
    closedStar e Ω₀ ⊆ Ξ ↔ ∀ p : LatticePlaquette X ι, p.Meets e Ω₀ → p.corners e ⊆ Ξ :=
  ⟨fun h p hp _ hx ↦ h ⟨p, hp, hx⟩, fun h _ ⟨p, hp, hx⟩ ↦ h p hp hx⟩

/-- A plaquette meeting `Ω₀` is contained in the closed star of `Ω₀`. -/
theorem LatticePlaquette.corners_subset_closedStar {e : ι → X} {Ω₀ : Set X}
    {p : LatticePlaquette X ι} (hp : p.Meets e Ω₀) : p.corners e ⊆ closedStar e Ω₀ :=
  closedStar_subset_iff.1 le_rfl p hp

/-- **A plaquette has a corner** (its site). -/
theorem LatticePlaquette.corners_nonempty {e : ι → X} (p : LatticePlaquette X ι) :
    (p.corners e).Nonempty :=
  ⟨p.site, by rw [corners_eq]; exact Set.mem_insert _ _⟩

variable [DecidableEq ι]

/-- **The links of the plaquettes contained in `Ξ`** (all four corners in `Ξ`): the links read by
the action on `Ξ` (CMP 102b (5), `domainWilsonAction_congr`). Both end points of each lie in `Ξ`
(`endpoints_mem_of_mem_domainLinks`). -/
def domainLinks (e : ι → X) (Ξ : Set X) : Set (LatticeLink X ι) :=
  {l | ∃ p : LatticePlaquette X ι, p.corners e ⊆ Ξ ∧ l ∈ p.links e}

/-- **Both end points of a link read by the action on `Ξ` lie in `Ξ`.** -/
theorem endpoints_mem_of_mem_domainLinks {e : ι → X} {Ξ : Set X} {l : LatticeLink X ι}
    (hl : l ∈ domainLinks e Ξ) : l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ := by
  obtain ⟨p, hp, hlp⟩ := hl
  rw [corners_eq] at hp
  rw [LatticePlaquette.mem_links] at hlp
  rcases hlp with rfl | rfl | rfl | rfl <;> exact ⟨hp (by simp), hp (by simp [add_right_comm])⟩

/-- **The links read by the action on `Ξ` meet `Ξ`**: they are among CMP 102b's configurations on
`Ξ`, the bonds with an end point in `Ξ` (p. 278). -/
theorem domainLinks_subset_setOf_meets {e : ι → X} {Ξ : Set X} :
    domainLinks e Ξ ⊆ {l : LatticeLink X ι | l.Meets e Ξ} :=
  fun _ hl ↦ Or.inl (endpoints_mem_of_mem_domainLinks hl).1

/-- **The links of a plaquette meeting `Y` are read by the action on any `Ξ` containing the closed
star of `Y`.** -/
theorem LatticePlaquette.links_subset_domainLinks {e : ι → X} {Y Ξ : Set X}
    (hY : closedStar e Y ⊆ Ξ) {p : LatticePlaquette X ι} (hp : p.Meets e Y) :
    ∀ l ∈ p.links e, l ∈ domainLinks e Ξ :=
  fun _ hl ↦ ⟨p, (corners_subset_closedStar hp).trans hY, hl⟩

end Corners

section Cubes

/-- **The cube of the next site** on `ℤ/m`: with `m / s` cubes of side `s` (the last one
absorbing the remainder), the cube of `a + 1` is that of `a` or the next one. -/
theorem natCast_val_add_one_div_eq_or {m : ℕ} [NeZero m] (s : ℕ) (a : ZMod m) :
    (((a + 1).val / s : ℕ) : ZMod (m / s)) = ((a.val / s : ℕ) : ZMod (m / s)) ∨
      (((a + 1).val / s : ℕ) : ZMod (m / s)) = ((a.val / s : ℕ) : ZMod (m / s)) + 1 := by
  have ha := ZMod.val_lt a
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
  rcases Nat.lt_or_ge 1 m with hm | hm
  · rw [Nat.mod_eq_of_lt hm]
    rcases Nat.lt_or_ge (a.val + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h, Nat.succ_div]
      split_ifs
      · exact Or.inr (by push_cast; rfl)
      · exact Or.inl (by simp)
    · have h' : a.val + 1 = m := by omega
      have hm' := (Nat.succ_div (a := a.val) (b := s)).symm
      rw [h', Nat.mod_self, Nat.zero_div, Nat.cast_zero]
      rw [h'] at hm'
      split_ifs at hm' with hs
      · refine Or.inr ?_
        rw [← Nat.cast_add_one, hm', ZMod.natCast_self]
      · refine Or.inl ?_
        rw [add_zero] at hm'
        rw [hm', ZMod.natCast_self]
  · have h1 : m = 1 := by have := NeZero.pos m; omega
    subst h1
    exact Or.inl (by simp [Subsingleton.elim a 0])

/-- **The cube of a neighbouring site** on `(ℤ/m)^ι`: moving a site by a vector with entries in
`{-1, 0, 1}` moves its cube (side `s`, `m / s` per direction) by such a vector. -/
theorem exists_cubeIndex_add_eq {ι : Type*} {m : ℕ} [NeZero m] (s : ℕ) (x : ι → ZMod m)
    {w : ι → ℤ} (hw : ∀ i, |w i| ≤ 1) :
    ∃ t : ι → ℤ, (∀ i, |t i| ≤ 1) ∧
      cubeIndex s (m / s) (x + fun i ↦ (w i : ZMod m)) =
        cubeIndex s (m / s) x + fun i ↦ (t i : ZMod (m / s)) := by
  have key (i : ι) : ∃ t : ℤ, |t| ≤ 1 ∧ (((x i + (w i : ZMod m)).val / s : ℕ) : ZMod (m / s)) =
      (((x i).val / s : ℕ) : ZMod (m / s)) + (t : ZMod (m / s)) := by
    obtain h | h | h : w i = -1 ∨ w i = 0 ∨ w i = 1 := by have := abs_le.1 (hw i); omega
    · have := natCast_val_add_one_div_eq_or s (x i - 1)
      rw [sub_add_cancel] at this
      rw [h, Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]
      rcases this with h' | h'
      · exact ⟨0, by simp, by rw [h']; simp⟩
      · exact ⟨-1, by simp, by rw [h']; push_cast; ring⟩
    · exact ⟨0, by simp, by rw [h]; simp⟩
    · rw [h, Int.cast_one]
      rcases natCast_val_add_one_div_eq_or s (x i) with h' | h'
      · exact ⟨0, by simp, by rw [h']; simp⟩
      · exact ⟨1, by simp, by rw [h']; push_cast; rfl⟩
  choose t ht hx using key
  exact ⟨t, ht, funext fun i ↦ hx i⟩

variable {ι : Type*} [LinearOrder ι]

/-- The corners of a plaquette of `(ℤ/m)^ι` are its site plus a `{0, 1}`-vector. -/
theorem LatticePlaquette.exists_eq_site_add_of_mem_corners [Fintype ι] {m : ℕ}
    {p : LatticePlaquette (ι → ZMod m) ι} {z : ι → ZMod m} (hz : z ∈ p.corners (Pi.single · 1)) :
    ∃ b : ι → ℤ, (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧ z = p.site + fun i ↦ (b i : ZMod m) := by
  have hcast (μ : ι) : (fun i ↦ ((Pi.single μ (1 : ℤ) : ι → ℤ) i : ZMod m)) = Pi.single μ 1 := by
    funext i
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have hne : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
  rw [corners_eq] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨0, fun i ↦ by simp, by funext i; simp⟩
  · refine ⟨Pi.single p.dir1 1, fun i ↦ ?_, by rw [hcast]⟩
    simp only [Pi.single_apply]
    split_ifs <;> simp
  · refine ⟨Pi.single p.dir2 1, fun i ↦ ?_, by rw [hcast]⟩
    simp only [Pi.single_apply]
    split_ifs <;> simp
  · refine ⟨Pi.single p.dir1 1 + Pi.single p.dir2 1, fun i ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs with h₁ h₂ <;> first | exact absurd (h₁.symm.trans h₂) hne | simp
    · rw [add_assoc, ← hcast, ← hcast]
      funext i
      simp

/-- **A plaquette with a corner over the `1`-interior of a set of cubes lies over the set**: on
`(ℤ/m)^ι`, with the cubes of side `s` (`m / s` per direction), every corner of a plaquette with a
corner in the sites of `cubeInterior 1 Xc` lies in the sites of `Xc`. -/
theorem LatticePlaquette.corners_subset_cubeSites_of_meets [Fintype ι] {m s : ℕ} [NeZero m]
    {Xc : Set (ι → ZMod (m / s))} {p : LatticePlaquette (ι → ZMod m) ι}
    (hp : p.Meets (Pi.single · 1) (cubeSites s (m / s) (cubeInterior 1 Xc))) :
    p.corners (Pi.single · 1) ⊆ cubeSites s (m / s) Xc := by
  obtain ⟨y, hy, hyX⟩ := LatticePlaquette.meets_iff_exists_mem_corners.1 hp
  intro z hz
  obtain ⟨b, hb, rfl⟩ := LatticePlaquette.exists_eq_site_add_of_mem_corners hy
  obtain ⟨b', hb', rfl⟩ := LatticePlaquette.exists_eq_site_add_of_mem_corners hz
  have hw : ∀ i, |(b' - b) i| ≤ 1 := fun i ↦ by
    have := hb i
    have := hb' i
    simp only [Pi.sub_apply, abs_le]
    omega
  obtain ⟨t, ht, hidx⟩ := exists_cubeIndex_add_eq s (p.site + fun i ↦ (b i : ZMod m)) hw
  have heq : (p.site + fun i ↦ (b i : ZMod m)) + (fun i ↦ ((b' - b) i : ZMod m)) =
      p.site + fun i ↦ (b' i : ZMod m) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    abel
  change cubeIndex s (m / s) _ ∈ Xc
  rw [← heq, hidx]
  exact hyX t ht

end Cubes

namespace LargeField

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-! ### The action on a domain -/

section Action

open Classical in
/-- **The Wilson action on a domain** `Ω₀` (CMP 102b (5)): `∑_{p ⊂ Ω₀} (1 - Re tr U(∂p))`,
normalised trace, over the plaquettes all four corners of which lie in `Ω₀`. -/
noncomputable def domainWilsonAction {m : ℕ} (Ω₀ : Set (ι → ZMod (towerSize L N m)))
    (U : LevelField ι n L N m) : ℝ :=
  ∑ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
    if p.corners (Pi.single · 1) ⊆ Ω₀ then
      normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p)
    else 0

/-- **On the whole torus** the action on the domain is the Wilson action. -/
theorem domainWilsonAction_univ {m : ℕ} (U : LevelField ι n L N m) :
    domainWilsonAction Set.univ U = levelWilsonAction U := by
  simp only [domainWilsonAction, Set.subset_univ, ↓reduceIte, levelWilsonAction,
    EffectiveActionData.plaquetteAction]

/-- **The action on a domain reads only the links of the plaquettes contained in it**
(`domainLinks`). -/
theorem domainWilsonAction_congr {m : ℕ} (Ω₀ : Set (ι → ZMod (towerSize L N m)))
    {U U' : LevelField ι n L N m} (h : ∀ l ∈ domainLinks (Pi.single · 1) Ω₀, U l = U' l) :
    domainWilsonAction Ω₀ U = domainWilsonAction Ω₀ U' := by
  unfold domainWilsonAction
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · have hU : ∀ l ∈ p.links (Pi.single · 1),
        toUnitaryLevelField U l = toUnitaryLevelField U' l :=
      fun l hl ↦ congrArg Matrix.specialUnitaryGroup.toUnitary (h l ⟨p, hp, hl⟩)
    rw [plaquetteHolonomy_congr_of_links hU]
  · rfl

/-- **CMP 102b (5) with its factor** `η^{d-4}`: the source's action on `Ω₀` at spacing `η` is
`η^{d-4}` times `domainWilsonAction`. -/
theorem sum_zpow_mul_eq_zpow_mul_domainWilsonAction {m : ℕ} (η : ℝ)
    (Ω₀ : Set (ι → ZMod (towerSize L N m))) (U : LevelField ι n L N m) :
    (open Classical in ∑ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      if p.corners (Pi.single · 1) ⊆ Ω₀ then η ^ ((Fintype.card ι : ℤ) - 4) *
        normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p)
      else 0) = η ^ ((Fintype.card ι : ℤ) - 4) * domainWilsonAction Ω₀ U := by
  classical
  rw [domainWilsonAction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

omit [Fintype n] [DecidableEq n] [NeZero L] [NeZero N] [DecidableEq ι] [LinearOrder ι] in
/-- At `d = 4` the factor `η^{d-4}` of CMP 102b (5) is `1`. -/
theorem zpow_card_sub_four_eq_one (h : Fintype.card ι = 4) (η : ℝ) :
    η ^ ((Fintype.card ι : ℤ) - 4) = 1 := by
  rw [h]
  norm_num

/-- **The action on a domain is gauge invariant.** -/
theorem domainWilsonAction_gaugeTransform {m : ℕ} (Ω₀ : Set (ι → ZMod (towerSize L N m)))
    (u : (ι → ZMod (towerSize L N m)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N m) :
    domainWilsonAction Ω₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      domainWilsonAction Ω₀ U := by
  simp only [domainWilsonAction, toUnitaryLevelField_gaugeTransform,
    plaquetteHolonomy_gaugeTransform]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs
  · simp only [normalizedWilsonEnergy, Submonoid.coe_mul, Function.comp_apply]
    rw [Matrix.trace_mul_comm, ← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
      OneMemClass.coe_one, one_mul]
  · rfl

/-- **The exterior part reads only the exterior links, on the closed star** (the frozen-exterior
problem is CMP 102b (5) on the closed star of `Ω₀`): if `U` and `U'` agree on the links with no end
point in `Ω₀` and `Ξ` contains the closed star of `Ω₀`, then `levelWilsonAction U -
domainWilsonAction Ξ U` is the same for `U` and `U'`. With a frozen exterior the whole-torus action
and the action on `Ξ` differ by a constant. At `Ξ = Ω₀` the argument fails: a plaquette with a
corner in `Ω₀` and one outside reads a link meeting `Ω₀` and is not summed by `domainWilsonAction
Ω₀`. Witnesses for `Ξ`: `closedStar (Pi.single · 1) Ω₀` (`le_rfl`), `Set.univ`. -/
theorem levelWilsonAction_sub_domainWilsonAction_congr {m : ℕ}
    {Ω₀ Ξ : Set (ι → ZMod (towerSize L N m))} (hΞ : closedStar (Pi.single · 1) Ω₀ ⊆ Ξ)
    {U U' : LevelField ι n L N m} (h : ∀ l, ¬ l.Meets (Pi.single · 1) Ω₀ → U l = U' l) :
    levelWilsonAction U - domainWilsonAction Ξ U =
      levelWilsonAction U' - domainWilsonAction Ξ U' := by
  classical
  have hsplit (V : LevelField ι n L N m) : levelWilsonAction V - domainWilsonAction Ξ V =
      ∑ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        if p.corners (Pi.single · 1) ⊆ Ξ then 0 else normalizedWilsonEnergy n
          (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField V) p) := by
    simp only [levelWilsonAction, EffectiveActionData.plaquetteAction, domainWilsonAction,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · rfl
  · have hU : ∀ l, ¬ l.Meets (Pi.single · 1) Ω₀ →
        toUnitaryLevelField U l = toUnitaryLevelField U' l :=
      fun l hl ↦ congrArg Matrix.specialUnitaryGroup.toUnitary (h l hl)
    rw [plaquetteHolonomy_congr_of_not_meets hU
      fun hm ↦ hp ((LatticePlaquette.corners_subset_closedStar hm).trans hΞ)]

end Action

end LargeField

end LatticeGauge
