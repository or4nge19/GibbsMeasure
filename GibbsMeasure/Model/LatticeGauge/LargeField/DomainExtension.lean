/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.RegularPair

/-!
# Configurations on a domain and the fixed-exterior slice (DOMAIN-ACTION-X, (2.6))

T. Bałaban, CMP 102 (1985) 277, p. 278 and (5): the background field is a configuration **on
`Ω₀`**, given on the bonds with an end point in `Ω₀` (`LatticeLink.Meets`). The carrier's fields
live on the whole torus. Research note RS14 §2.2 (repair (2)) relates the two through a fixed
exterior `E`: the fields agreeing with `E` on the links with no end point in `Ω₀`
(`AgreesOffDomain`), the **fixed-exterior slice**.

* `restrictToDomain`, `extendFromDomain`: the restriction of a field to the links meeting `Ω₀`,
  and the extension of a configuration on `Ω₀` by `E`. They are inverse bijections between the
  configurations on `Ω₀` and the slice (`frozenExteriorEquiv`, RS14 (2.6) at the level of
  configurations): `restrictToDomain_extendFromDomain`, `extendFromDomain_restrictToDomain`.
* `levelWilsonAction_extendFromDomain` (RS14 (2.5) on the slice): the whole-torus action of an
  extension is its action on the **closed star** of `Ω₀` (or on any larger `Ξ`) plus the constant
  `S(E) - S_Ξ(E)` (`levelWilsonAction_sub_domainWilsonAction_congr`).
* `isMinOn_extendFromDomain_iff`: hence an extension minimises the whole-torus action on a
  constraint set intersected with the slice iff the configuration minimises the action on such a
  `Ξ` of its extension on the pulled-back constraint set: the frozen-exterior problem of the
  carrier is CMP 102b (5) **on the closed star of `Ω₀`**, not (5) on `Ω₀` (the plaquettes
  straddling the boundary of `Ω₀` read the configuration and are not summed by (5) on `Ω₀`).
* `mixedData_extendFromDomain` (**data preservation**): for a domain sequence with `Ω₀ = Ω 0` and
  separation `ϱ ≥ L`, the mixed data of an extension do not depend on the exterior
  (`mixedData_congr_of_meets`, DATA-X).
* `AgreesOffDomain.gaugeTransform`: the gauge transformations equal to `1` off `Ω₀` preserve the
  slice.
* `plaquetteHolonomy_extendFromDomain_of_not_meets`: a plaquette with no corner in `Ω₀` reads only
  the exterior; the exterior clauses of the regularity conditions are conditions on `E` alone, and
  the boundary plaquettes (a corner in `Ω₀`) read both `E` and the configuration (the "boundary
  traces" of RS14 (2.6)), through their links with no end point in `Ω₀`.
* **The current clause splits likewise**: at a link whose staples have no corner in `Ω₀`
  (`not_meets_of_mem_pathLinks_stapleWord`), the current and the holomorphic current of a field of
  the slice are those of `E` (`AgreesOffDomain.current_eq`, from
  the locality of the transports `AgreesOffDomain.pathHolonomy_eq`). Hence membership of a field
  of the slice in `domainRegularSet` is the exterior clauses for `E` and the boundary clauses
  for the field (`AgreesOffDomain.mem_preimage_domainRegularSet_iff`).

**What is not claimed.** The slice is not the carrier's unconstrained competitor set: on the whole
torus with `Ω 0 ≠ univ` the orbit uniqueness is false (RS14 (2.4a)), and the action on the closed
star of `Ω₀` reads links with no end point in `Ω₀`, so it depends on the boundary traces of `E`;
the identification of the minimisers is within one slice, and with (5) on the closed star.
-/

@[expose] public section

namespace LatticeGauge

/-! ### Configurations on a domain -/

section Slice

variable {X ι G : Type*} [AddCommGroup X] (e : ι → X)

/-- **The fixed-exterior slice**: `U` agrees with `E` on every link with no end point in `Ω₀`. -/
def AgreesOffDomain (Ω₀ : Set X) (E U : LatticeLink X ι → G) : Prop :=
  ∀ l, ¬ l.Meets e Ω₀ → U l = E l

/-- **The configuration on `Ω₀`** of a field: its values on the links meeting `Ω₀` (CMP 102b
p. 278). -/
def restrictToDomain (Ω₀ : Set X) (U : LatticeLink X ι → G) :
    {l : LatticeLink X ι // l.Meets e Ω₀} → G :=
  fun l ↦ U l

open Classical in
/-- **The extension of a configuration on `Ω₀` by the exterior `E`.** -/
noncomputable def extendFromDomain (Ω₀ : Set X) (E : LatticeLink X ι → G)
    (V : {l : LatticeLink X ι // l.Meets e Ω₀} → G) : LatticeLink X ι → G :=
  fun l ↦ if h : l.Meets e Ω₀ then V ⟨l, h⟩ else E l

variable {e} {Ω₀ : Set X} {E : LatticeLink X ι → G}

theorem extendFromDomain_apply_of_meets (V : {l : LatticeLink X ι // l.Meets e Ω₀} → G)
    {l : LatticeLink X ι} (hl : l.Meets e Ω₀) : extendFromDomain e Ω₀ E V l = V ⟨l, hl⟩ := by
  classical
  simp only [extendFromDomain, dite_eq_left hl]

theorem extendFromDomain_apply_of_not_meets (V : {l : LatticeLink X ι // l.Meets e Ω₀} → G)
    {l : LatticeLink X ι} (hl : ¬ l.Meets e Ω₀) : extendFromDomain e Ω₀ E V l = E l := by
  classical
  simp only [extendFromDomain, dite_eq_right hl]

theorem agreesOffDomain_extendFromDomain (V : {l : LatticeLink X ι // l.Meets e Ω₀} → G) :
    AgreesOffDomain e Ω₀ E (extendFromDomain e Ω₀ E V) :=
  fun _ hl ↦ extendFromDomain_apply_of_not_meets V hl

@[simp]
theorem restrictToDomain_extendFromDomain (V : {l : LatticeLink X ι // l.Meets e Ω₀} → G) :
    restrictToDomain e Ω₀ (extendFromDomain e Ω₀ E V) = V :=
  funext fun l ↦ extendFromDomain_apply_of_meets V l.2

theorem extendFromDomain_restrictToDomain {U : LatticeLink X ι → G}
    (hU : AgreesOffDomain e Ω₀ E U) : extendFromDomain e Ω₀ E (restrictToDomain e Ω₀ U) = U := by
  funext l
  by_cases hl : l.Meets e Ω₀
  · rw [extendFromDomain_apply_of_meets _ hl]
    rfl
  · rw [extendFromDomain_apply_of_not_meets _ hl, hU l hl]

/-- Two extensions by different exteriors agree on the links meeting `Ω₀`. -/
theorem extendFromDomain_apply_congr {E' : LatticeLink X ι → G}
    (V : {l : LatticeLink X ι // l.Meets e Ω₀} → G) {l : LatticeLink X ι} (hl : l.Meets e Ω₀) :
    extendFromDomain e Ω₀ E V l = extendFromDomain e Ω₀ E' V l := by
  rw [extendFromDomain_apply_of_meets V hl, extendFromDomain_apply_of_meets V hl]

/-- **The gauge transformations equal to `1` off `Ω₀` preserve the slice**: a link with no end point
in `Ω₀` is not moved. -/
theorem AgreesOffDomain.gaugeTransform {H : Type*} [Group H] {E U : LatticeLink X ι → H}
    (hU : AgreesOffDomain e Ω₀ E U) {u : X → H} (hu : ∀ x ∉ Ω₀, u x = 1) :
    AgreesOffDomain e Ω₀ E (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) := by
  intro l hl
  simp only [LatticeLink.Meets, not_or] at hl
  have hs := hu _ hl.1
  have ht : u (LatticeLink.target e l) = 1 := hu _ hl.2
  rw [gaugeTransform_apply, hs, ht, one_mul, inv_one, mul_one]
  exact hU l (by simp only [LatticeLink.Meets, not_or]; exact hl)

variable (e Ω₀ E) in
/-- **The configurations on `Ω₀` are the fixed-exterior slice** (RS14 (2.6) at the level of
configurations): extension and restriction are inverse bijections. -/
noncomputable def frozenExteriorEquiv :
    ({l : LatticeLink X ι // l.Meets e Ω₀} → G) ≃
      {U : LatticeLink X ι → G // AgreesOffDomain e Ω₀ E U} where
  toFun V := ⟨extendFromDomain e Ω₀ E V, agreesOffDomain_extendFromDomain V⟩
  invFun U := restrictToDomain e Ω₀ U.1
  left_inv V := restrictToDomain_extendFromDomain V
  right_inv U := Subtype.ext (extendFromDomain_restrictToDomain U.2)

end Slice

/-! ### The currents on the slice -/

section Staples

variable {X ι G : Type*} [AddCommGroup X] {e : ι → X} {Ω₀ : Set X}

theorem AgreesOffDomain.comp {H : Type*} {E U : LatticeLink X ι → G}
    (hU : AgreesOffDomain e Ω₀ E U) (f : G → H) : AgreesOffDomain e Ω₀ (f ∘ E) (f ∘ U) :=
  fun l hl ↦ congrArg f (hU l hl)

/-- **A transport along a word avoiding `Ω₀` reads only the exterior.** -/
theorem AgreesOffDomain.pathHolonomy_eq [Group G] {E U : LatticeLink X ι → G}
    (hU : AgreesOffDomain e Ω₀ E U) {x : X} {w : List (ι × Bool)}
    (hw : ∀ m ∈ pathLinks e x w, ¬ m.Meets e Ω₀) :
    pathHolonomy e U x w = pathHolonomy e E x w :=
  pathHolonomy_congr fun m hm ↦ hU m (hw m hm)

/-- **A link whose staples have no corner in `Ω₀`**: no link of a staple of `l` meets `Ω₀`
(the end points of the staple links are the corners of the plaquettes through `l`). -/
theorem not_meets_of_mem_pathLinks_stapleWord {l : LatticeLink X ι}
    (hc : ∀ ν, l.site ∉ Ω₀ ∧ l.site + e l.dir ∉ Ω₀ ∧ l.site + e ν ∉ Ω₀ ∧
      l.site + e l.dir + e ν ∉ Ω₀ ∧ l.site - e ν ∉ Ω₀ ∧ l.site + e l.dir - e ν ∉ Ω₀)
    (ν : ι) (b : Bool) : ∀ m ∈ pathLinks e l.site (stapleWord l.dir ν b), ¬ m.Meets e Ω₀ := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hc ν
  have s₁ : l.site + e l.dir + e ν - e l.dir = l.site + e ν := by abel
  have s₂ : l.site + e ν + e l.dir = l.site + e l.dir + e ν := by abel
  have s₃ : l.site + e l.dir - e ν - e l.dir = l.site - e ν := by abel
  have s₄ : l.site + e l.dir - e ν + e ν = l.site + e l.dir := by abel
  have s₅ : l.site - e ν + e l.dir = l.site + e l.dir - e ν := by abel
  have s₆ : l.site - e ν + e ν = l.site := by abel
  have s₇ : l.site + e ν - e ν = l.site := by abel
  intro m hm
  cases b <;>
    simp only [stapleWord, pathLinks_cons, pathLinks_nil, stepLink, stepTarget, ↓reduceIte,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, List.mem_cons, List.not_mem_nil,
      or_false] at hm <;>
    rcases hm with rfl | rfl | rfl | rfl <;>
    simp only [LatticeLink.Meets, not_or, s₁, s₂, s₃, s₄, s₅, s₆, s₇] <;>
    tauto

variable {A : Type*} [CStarAlgebra A] [Fintype ι]

/-- **The current clause splits on the slice** (RS14 (2.6)): at a link whose staples meet no
site of `Ω₀`, the current of a field of the slice, unitary or `G^c`-valued, is that of the
exterior `E`. -/
theorem AgreesOffDomain.current_eq {Γ : Type*} [Group Γ] [MulAction Γ A] (proj : A →L[ℂ] A)
    (ξ : ℝ) {E U : LatticeLink X ι → Γ}
    (hU : AgreesOffDomain e Ω₀ E U) {l : LatticeLink X ι}
    (hl : ∀ ν b, ∀ m ∈ pathLinks e l.site (stapleWord l.dir ν b), ¬ m.Meets e Ω₀) :
    current e proj ξ U l = current e proj ξ E l := by
  unfold current
  congr 1
  exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [hU.pathHolonomy_eq (hl ν b)]

end Staples

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-! ### The action on the slice -/

section Action

variable [DecidableEq ι] [NeZero L] [NeZero N] {m : ℕ} {Ω₀ : Set (ι → ZMod (towerSize L N m))}
  {E : LevelField ι n L N m}

/-- **RS14 (2.5) on the fixed-exterior slice, with CMP 102b (5) on the closed star of `Ω₀`**: the
whole-torus action of an extension is its action on any `Ξ` containing the closed star of `Ω₀` plus
the constant `S(E) - S_Ξ(E)`. -/
theorem levelWilsonAction_extendFromDomain {Ξ : Set (ι → ZMod (towerSize L N m))}
    (hΞ : closedStar (Pi.single · 1) Ω₀ ⊆ Ξ)
    (V : {l : LatticeLink (ι → ZMod (towerSize L N m)) ι // l.Meets (Pi.single · 1) Ω₀} →
      Matrix.specialUnitaryGroup n ℂ) :
    levelWilsonAction (extendFromDomain (Pi.single · 1) Ω₀ E V) =
      domainWilsonAction Ξ (extendFromDomain (Pi.single · 1) Ω₀ E V) +
        (levelWilsonAction E - domainWilsonAction Ξ E) := by
  have h := levelWilsonAction_sub_domainWilsonAction_congr hΞ
    (U := extendFromDomain (Pi.single · 1) Ω₀ E V) (U' := E)
    (agreesOffDomain_extendFromDomain V)
  linarith

/-- **The frozen-exterior problem is CMP 102b (5) on the closed star of `Ω₀`**: an extension
minimises the whole-torus action on `S` intersected with the fixed-exterior slice iff the
configuration minimises the action on `Ξ ⊇ closedStar Ω₀` of its extension on the configurations
whose extension lies in `S`. -/
theorem isMinOn_extendFromDomain_iff {Ξ : Set (ι → ZMod (towerSize L N m))}
    (hΞ : closedStar (Pi.single · 1) Ω₀ ⊆ Ξ) (S : Set (LevelField ι n L N m))
    (V : {l : LatticeLink (ι → ZMod (towerSize L N m)) ι // l.Meets (Pi.single · 1) Ω₀} →
      Matrix.specialUnitaryGroup n ℂ) :
    IsMinOn levelWilsonAction (S ∩ {U | AgreesOffDomain (Pi.single · 1) Ω₀ E U})
        (extendFromDomain (Pi.single · 1) Ω₀ E V) ↔
      IsMinOn (fun V' ↦ domainWilsonAction Ξ (extendFromDomain (Pi.single · 1) Ω₀ E V'))
        {V' | extendFromDomain (Pi.single · 1) Ω₀ E V' ∈ S} V := by
  simp only [isMinOn_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h V' hV'
    have h1 := h _ ⟨hV', agreesOffDomain_extendFromDomain V'⟩
    rw [levelWilsonAction_extendFromDomain hΞ, levelWilsonAction_extendFromDomain hΞ] at h1
    linarith
  · intro h U ⟨hUS, hUE⟩
    have hU := extendFromDomain_restrictToDomain hUE
    have h1 := h (restrictToDomain (Pi.single · 1) Ω₀ U) (by rw [hU]; exact hUS)
    rw [← hU, levelWilsonAction_extendFromDomain hΞ, levelWilsonAction_extendFromDomain hΞ]
    linarith

end Action

/-! ### The data and the regularity on the slice -/

section Data

/-- **The data of an extension do not depend on the exterior** (data preservation of RS14 (2.6)):
for a domain sequence with separation `ϱ ≥ L`, the mixed data of the extensions of a configuration
on `Ω 0` by two exteriors agree (`mixedData_congr_of_meets`, DATA-X). -/
theorem mixedData_extendFromDomain [NeZero L] [NeZero N] {K M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) (E E' : LevelField ι n L N K)
    (V : {l : LatticeLink (ι → ZMod (towerSize L N K)) ι //
      l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))} →
        Matrix.specialUnitaryGroup n ℂ) :
    mixedData Ω (extendFromDomain (Pi.single · 1) (Ω 0 : Set _) E V) =
      mixedData Ω (extendFromDomain (Pi.single · 1) (Ω 0 : Set _) E' V) :=
  mixedData_congr_of_meets hΩ hϱ fun _ hl ↦ extendFromDomain_apply_congr V hl

omit [Fintype ι] [Fintype n] [DecidableEq n] in
/-- **A plaquette with no corner in `Ω₀` reads only the exterior**: the exterior clauses of the
regularity conditions of an extension are conditions on `E` alone. -/
theorem plaquetteHolonomy_extendFromDomain_of_not_meets {m : ℕ}
    {Ω₀ : Set (ι → ZMod (towerSize L N m))} {G : Type*} [Group G]
    (E : LatticeLink (ι → ZMod (towerSize L N m)) ι → G)
    (V : {l : LatticeLink (ι → ZMod (towerSize L N m)) ι // l.Meets (Pi.single · 1) Ω₀} → G)
    {p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι} (hp : ¬ p.Meets (Pi.single · 1) Ω₀) :
    plaquetteHolonomy (Pi.single · 1) (extendFromDomain (Pi.single · 1) Ω₀ E V) p =
      plaquetteHolonomy (Pi.single · 1) E p :=
  plaquetteHolonomy_congr_of_not_meets (fun _ hl ↦ extendFromDomain_apply_of_not_meets V hl) hp

end Data

/-! ### The small-field set on the slice -/

section SmallField

open scoped Matrix.Norms.L2Operator

variable [DecidableEq ι] [NeZero L] [NeZero N] {K : ℕ}

/-- **The small-field set on domains splits on the fixed-exterior slice** (RS14 (2.6), the
regularity clauses of CMP 102b (2) on `Ω₀`): for `U` agreeing with `E` off `Ω₀`, `U` is in
`domainRegularSet ε εl Ω k` iff the **exterior clauses** hold for `E` (the plaquettes with no
corner in `Ω₀`, the currents at the links whose staples meet no site of `Ω₀`) and the
**boundary clauses** hold for `U` (the other plaquettes and links, which read `U` on `Ω₀` and the
boundary traces of `E`). -/
theorem _root_.LatticeGauge.AgreesOffDomain.mem_preimage_domainRegularSet_iff {ε εl : ℕ → ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {k : ℕ}
    {Ω₀ : Set (ι → ZMod (towerSize L N K))} {E U : LevelField ι n L N K}
    (hU : AgreesOffDomain (Pi.single · 1) Ω₀ E U) :
    U ∈ ((domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω k Set.univ).preimage
        toUnitaryLevelField) ↔
      ((∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, ¬ p.Meets (Pi.single · 1) Ω₀ →
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField E) p :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ <
          ε (plaquetteLayer (Pi.single · 1) k Ω p) *
            levelSpacing L (plaquetteLayer (Pi.single · 1) k Ω p) ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (∀ ν b, ∀ m ∈ pathLinks (Pi.single · 1) l.site (stapleWord l.dir ν b),
          ¬ m.Meets (Pi.single · 1) Ω₀) →
        ‖current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1 (toUnitaryLevelField E) l‖ <
          εl (linkLayer (Pi.single · 1) k Ω l) *
            levelSpacing L (linkLayer (Pi.single · 1) k Ω l) ^ 3)) ∧
      ((∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.Meets (Pi.single · 1) Ω₀ →
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ <
          ε (plaquetteLayer (Pi.single · 1) k Ω p) *
            levelSpacing L (plaquetteLayer (Pi.single · 1) k Ω p) ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ¬ (∀ ν b, ∀ m ∈ pathLinks (Pi.single · 1) l.site (stapleWord l.dir ν b),
          ¬ m.Meets (Pi.single · 1) Ω₀) →
        ‖current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1 (toUnitaryLevelField U) l‖ <
          εl (linkLayer (Pi.single · 1) k Ω l) *
            levelSpacing L (linkLayer (Pi.single · 1) k Ω l) ^ 3)) := by
  have hT : AgreesOffDomain (Pi.single · 1) Ω₀ (toUnitaryLevelField E) (toUnitaryLevelField U) :=
    hU.comp _
  have hp (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (h : ¬ p.Meets (Pi.single · 1) Ω₀) :
      plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p =
        plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField E) p :=
    plaquetteHolonomy_congr_of_not_meets (fun l hl ↦ hT l hl) h
  rw [Set.mem_preimage, mem_domainRegularSet_univ]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨fun p hpm ↦ ?_, fun l hl ↦ ?_⟩, fun p _ ↦ h₁ p, fun l _ ↦ h₂ l⟩
    · rw [← hp p hpm]; exact h₁ p
    · rw [← hT.current_eq _ _ hl]; exact h₂ l
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨fun p ↦ ?_, fun l ↦ ?_⟩
    · by_cases hpm : p.Meets (Pi.single · 1) Ω₀
      · exact h₃ p hpm
      · rw [hp p hpm]; exact h₁ p hpm
    · by_cases hl : ∀ ν b, ∀ m ∈ pathLinks (Pi.single · 1) l.site (stapleWord l.dir ν b),
          ¬ m.Meets (Pi.single · 1) Ω₀
      · rw [hT.current_eq _ _ hl]; exact h₂ l hl
      · exact h₄ l hl

end SmallField

end LargeField

end LatticeGauge
