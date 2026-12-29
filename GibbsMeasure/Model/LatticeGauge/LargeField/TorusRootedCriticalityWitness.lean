/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TorusRootedCriticality
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTower
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary

/-!
# A curved critical field of a torus-rooted cube tower

The cut-off of a pure gauge at the links meeting a box is curved at the corner plaquette of the
box. With this, the criticality transfer to the torus-rooted tower of a sub-tower
(`LargeField.isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration`) has a joint
witness on a proper cube tower at a curved field.

* `plaquetteHolonomy_eq_of_eq_gaugeTransform_one_of_meets`: the holonomy of the cut-off;
* `LargeField.isCriticalConfiguration_ite_zero_univ_of_eq_gaugeTransform_one`: the cut-off of a
  pure gauge is critical in its torus-rooted fibre;
* `LargeField.exists_isCriticalConfiguration_ite_zero_univ_plaquetteHolonomy_ne_one`:
  the witness.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [LinearOrder ι]

/-- The corner `c + (r - 1)` of the box `c + [-r, r)^ι` lies in it. -/
theorem add_natCast_pred_mem_torusBox [Fintype ι] {T : ℕ} [NeZero T] {r : ℕ} (hr : 0 < r)
    (hT : 2 * r < T) (c : ι → ZMod T) :
    (c + fun _ ↦ ((r - 1 : ℕ) : ZMod T)) ∈ torusBox (c - fun _ ↦ (r : ZMod T)) (2 * r) := by
  rw [mem_torusBox_iff_val]
  intro ν
  have h : (c + fun _ ↦ ((r - 1 : ℕ) : ZMod T) : ι → ZMod T) ν -
      (c - fun _ ↦ (r : ZMod T) : ι → ZMod T) ν =
      ((2 * r - 1 : ℕ) : ZMod T) := by
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show 2 * r - 1 = (r - 1) + r by omega, Nat.cast_add]
    ring
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A site whose `μ`-coordinate is `c μ + r` lies outside the box `c + [-r, r)^ι` (`2 r < T`). -/
theorem notMem_torusBox_of_apply_eq_add [Fintype ι] {T : ℕ} [NeZero T] {r : ℕ} (hT : 2 * r < T)
    {c y : ι → ZMod T} {μ : ι} (hy : y μ = c μ + (r : ZMod T)) :
    y ∉ torusBox (c - fun _ ↦ (r : ZMod T)) (2 * r) := by
  rw [mem_torusBox_iff_val]
  intro h
  have h1 := h μ
  have h2 : y μ - (c - fun _ ↦ (r : ZMod T) : ι → ZMod T) μ = ((2 * r : ℕ) : ZMod T) := by
    rw [hy]
    simp only [Pi.sub_apply]
    push_cast
    ring
  rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt hT] at h1
  exact lt_irrefl _ h1

/-- **The cut-off of a pure gauge at a corner plaquette**: if `W` is the gauge transform of `1` by
`u` on the links meeting `Ξ` and `1` on the others, the plaquette at `x ∈ Ξ` whose other three
corners lie outside `Ξ` has holonomy `u x (u (x + e μ))⁻¹ u (x + e ν) (u x)⁻¹`. -/
theorem plaquetteHolonomy_eq_of_eq_gaugeTransform_one_of_meets {X G : Type*} [AddCommGroup X]
    [Group G] (e : ι → X) {Ξ : Set X} {u : X → G} {W : LatticeLink X ι → G}
    (hW : ∀ l, l.Meets e Ξ → W l = gaugeTransform LatticeLink.site (LatticeLink.target e) u 1 l)
    (hW' : ∀ l, ¬ l.Meets e Ξ → W l = 1) {p : LatticePlaquette X ι} (hx : p.site ∈ Ξ)
    (h₁ : p.site + e p.dir1 ∉ Ξ) (h₂ : p.site + e p.dir2 ∉ Ξ)
    (h₃ : p.site + e p.dir1 + e p.dir2 ∉ Ξ) :
    plaquetteHolonomy e W p =
      u p.site * (u (p.site + e p.dir1))⁻¹ * u (p.site + e p.dir2) * (u p.site)⁻¹ := by
  have a₁ := hW ⟨p.site, p.dir1⟩ (Or.inl hx)
  have a₂ := hW' ⟨p.site + e p.dir1, p.dir2⟩ (by
    simp only [LatticeLink.Meets, not_or]
    exact ⟨h₁, h₃⟩)
  have a₃ := hW' ⟨p.site + e p.dir2, p.dir1⟩ (by
    simp only [LatticeLink.Meets, not_or]
    exact ⟨h₂, by rw [add_right_comm]; exact h₃⟩)
  have a₄ := hW ⟨p.site, p.dir2⟩ (Or.inl hx)
  simp only [plaquetteHolonomy, squareHolonomy, a₁, a₂, a₃, a₄, gaugeTransform,
    LatticeLink.target_mk, Pi.one_apply, mul_one, inv_one]
  group

namespace LargeField

/-- **The cut-off of a pure gauge is critical in its torus-rooted fibre**: for a domain sequence
`C` with blocks of side `M ∣ N`, separation `ϱ ≥ |ι| (L M + 2)` and `K ≥ 1`, and any gauge `u`, a
field equal to `u · 1` on the links meeting `C₀` is critical for the action on the torus over its
data on the torus-rooted tower `Ĉ` (the flat field is critical on `Ĉ`;
`isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration`). -/
theorem isCriticalConfiguration_ite_zero_univ_of_eq_gaugeTransform_one [Fintype ι]
    {L N K : ℕ} [NeZero L] [NeZero N] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : ℕ} {ϱ : ℝ} {C : ℕ → Finset (BareSite ι L N K)} (hC : IsDomainSequence L N K M ϱ C)
    (hMN : M ∣ N) (hϱ : (Fintype.card ι : ℝ) * (L * M + 2) ≤ ϱ) (hK : 1 ≤ K)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) {U₁ : LevelField ι n L N K}
    (hU₁ : ∀ l : LatticeLink (BareSite ι L N K) ι,
      l.Meets (Pi.single · 1) (↑(C 0) : Set (BareSite ι L N K)) →
        U₁ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l) :
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction (Set.univ : Set (BareSite ι L N K)))
      (mixedData (fun j ↦ if j = 0 then univ else C j)) Set.univ
      (mixedData (fun j ↦ if j = 0 then univ else C j) U₁) U₁ := by
  have hmem : toUnitaryLevelField (1 : LevelField ι n L N K) ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ (1 : ℝ))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ if j = 0 then univ else C j) K Set.univ := by
    rw [toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ (plaquetteDivergence_one _ 1) (NeZero.pos L) _ _ _
      (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos)
  have h1 := one_mem_rowCriticalSet (fun j ↦ if j = 0 then univ else C j)
    (retainedBonds L N K (fun j ↦ if j = 0 then univ else C j))
    (fun j (V : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) V)
  have hU := (isCriticalConfiguration_iff_of_mem_domainRegularSet
    (continuous_plaquetteDivergence _ 1) hmem
    (M := mixedData (fun j ↦ if j = 0 then univ else C j))
    (V := mixedData (fun j ↦ if j = 0 then univ else C j) 1)).2 h1
  have hsub : ∀ j ≤ K, C j ⊆ (fun j ↦ if j = 0 then univ else C j) j := by
    intro j _
    change C j ⊆ if j = 0 then univ else C j
    split_ifs
    · exact subset_univ _
    · exact subset_rfl
  exact isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration hC hMN hϱ hK hsub hU u
    (fun l hl ↦ hU₁ l (Or.inl ((mem_innerBonds (Pi.single · 1)).1 hl).1)) (Set.mem_univ _)

/-- **A curved joint witness of `isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration`**
on `(ℤ/2N)⁴` for every `N ≥ 67` (`L = 2`, depth `1`) and every colour type with two colours. `C` is
the cube tower of the boxes of radii `66` and `34` about `0` (blocks of side `1`, separation `16`),
so `C₀` is not the torus; the flat field is critical on the torus-rooted tower `Ĉ`, and `u` is
`g ≠ 1` at one site and `1` elsewhere. The field `U₁` equal to `u · 1` on the links meeting `C₀`
and to `1` on the others is critical on the torus over its `Ĉ`-data and has a plaquette with
holonomy `≠ 1`.
Exercises: (iii) NON-DEGENERACY: `C₀` is a proper box and `U₁` is curved, in the same statement. -/
theorem exists_isCriticalConfiguration_ite_zero_univ_plaquetteHolonomy_ne_one
    {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n] {N : ℕ} [NeZero N] (hN : 67 ≤ N) :
    ∃ (C : ℕ → Finset (BareSite (Fin 4) 2 N 1))
      (u : BareSite (Fin 4) 2 N 1 → Matrix.specialUnitaryGroup n ℂ)
      (U₁ : LevelField (Fin 4) n 2 N 1) (p : LatticePlaquette (BareSite (Fin 4) 2 N 1) (Fin 4)),
      IsDomainSequence 2 N 1 1 16 C ∧ (∃ y, y ∉ C 0) ∧
      (∀ l : LatticeLink (BareSite (Fin 4) 2 N 1) (Fin 4),
        l.Meets (Pi.single · 1) (↑(C 0) : Set (BareSite (Fin 4) 2 N 1)) →
          U₁ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l) ∧
      (∀ l : LatticeLink (BareSite (Fin 4) 2 N 1) (Fin 4),
        ¬ l.Meets (Pi.single · 1) (↑(C 0) : Set (BareSite (Fin 4) 2 N 1)) → U₁ l = 1) ∧
      IsCriticalConfiguration (fun (W : LevelField (Fin 4) n 2 N 1) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (BareSite (Fin 4) 2 N 1)))
        (mixedData (fun j ↦ if j = 0 then univ else C j)) Set.univ
        (mixedData (fun j ↦ if j = 0 then univ else C j) U₁) U₁ ∧
      plaquetteHolonomy (Pi.single · 1) U₁ p ≠ 1 := by
  classical
  obtain ⟨g, hg, -⟩ := Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt_of_nontrivial
    (n := n) (r := 1) one_pos
  have hg1 : g ≠ 1 := by
    rintro rfl
    simp at hg
  have hr0 : cubeTowerOuterRadius 2 1 16 1 0 = 66 := by norm_num [cubeTowerOuterRadius_zero]
  have hT : 2 * 66 < towerSize 2 N 1 := by rw [towerSize_eq, pow_one]; omega
  obtain ⟨C, hCdef⟩ : ∃ C : ℕ → Finset (BareSite (Fin 4) 2 N 1), C = fun j ↦ torusBox
      ((0 : BareSite (Fin 4) 2 N 1) - fun _ ↦
        (cubeTowerOuterRadius 2 1 16 1 j : ZMod (towerSize 2 N 1)))
      (2 * cubeTowerOuterRadius 2 1 16 1 j) := ⟨_, rfl⟩
  have hC0 : C 0 = torusBox ((0 : BareSite (Fin 4) 2 N 1) - fun _ ↦
      ((66 : ℕ) : ZMod (towerSize 2 N 1))) (2 * 66) := by
    simp only [hCdef, hr0]
  have hC : IsDomainSequence 2 N 1 1 16 C := by
    have h := isDomainSequence_cubeTowerOuterBox (ι := Fin 4) (L := 2) (N := N) (k := 1)
      (M := 1) (A := 16) (P := 1) (q := 1) le_rfl (one_dvd _) (one_dvd _) (one_dvd _)
      (c := (0 : BareSite (Fin 4) 2 N 1)) (fun _ ↦ by simp) (by rw [hr0]; exact hT.le)
    rw [hCdef]
    simpa only [Nat.cast_ofNat] using h
  have hy (y : BareSite (Fin 4) 2 N 1) (μ : Fin 4)
      (h : y μ = ((66 : ℕ) : ZMod (towerSize 2 N 1))) :
      y ∉ (↑(C 0) : Set (BareSite (Fin 4) 2 N 1)) := by
    rw [Finset.mem_coe, hC0]
    exact notMem_torusBox_of_apply_eq_add hT (μ := μ) (by rw [h, Pi.zero_apply, zero_add])
  have hCne : ∃ y, y ∉ C 0 := by
    refine ⟨fun _ ↦ ((66 : ℕ) : ZMod (towerSize 2 N 1)), ?_⟩
    have h := hy (fun _ ↦ ((66 : ℕ) : ZMod (towerSize 2 N 1))) 0 rfl
    rwa [Finset.mem_coe] at h
  obtain ⟨x, hxdef⟩ : ∃ x : BareSite (Fin 4) 2 N 1,
      x = 0 + fun _ ↦ ((66 - 1 : ℕ) : ZMod (towerSize 2 N 1)) := ⟨_, rfl⟩
  have hx : x ∈ (↑(C 0) : Set (BareSite (Fin 4) 2 N 1)) := by
    rw [Finset.mem_coe, hC0, hxdef]
    exact add_natCast_pred_mem_torusBox (T := towerSize 2 N 1) (r := 66) (by norm_num) hT 0
  have h₁ : x + Pi.single 0 1 ∉ (↑(C 0) : Set (BareSite (Fin 4) 2 N 1)) :=
    hy _ 0 (by rw [hxdef]; norm_num)
  have h₂ : x + Pi.single 1 1 ∉ (↑(C 0) : Set (BareSite (Fin 4) 2 N 1)) :=
    hy _ 1 (by rw [hxdef]; norm_num)
  have h₃ : x + Pi.single 0 1 + Pi.single 1 1 ∉ (↑(C 0) : Set (BareSite (Fin 4) 2 N 1)) :=
    hy _ 0 (by rw [hxdef]; norm_num [Pi.single_apply])
  let u : BareSite (Fin 4) 2 N 1 → Matrix.specialUnitaryGroup n ℂ :=
    fun y ↦ if y = x + Pi.single 0 1 then g else 1
  let U₁ : LevelField (Fin 4) n 2 N 1 := fun l ↦
    if l.Meets (Pi.single · 1) (↑(C 0) : Set (BareSite (Fin 4) 2 N 1)) then
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l else 1
  have hW : ∀ l : LatticeLink (BareSite (Fin 4) 2 N 1) (Fin 4),
      l.Meets (Pi.single · 1) (↑(C 0) : Set (BareSite (Fin 4) 2 N 1)) →
        U₁ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l :=
    fun _ hl ↦ ite_eq_left hl
  have hW' : ∀ l : LatticeLink (BareSite (Fin 4) 2 N 1) (Fin 4),
      ¬ l.Meets (Pi.single · 1) (↑(C 0) : Set (BareSite (Fin 4) 2 N 1)) → U₁ l = 1 :=
    fun _ hl ↦ ite_eq_right hl
  let p : LatticePlaquette (BareSite (Fin 4) 2 N 1) (Fin 4) := ⟨x, 0, 1, by decide⟩
  refine ⟨C, u, U₁, p, hC, hCne, hW, hW', ?_, ?_⟩
  · exact isCriticalConfiguration_ite_zero_univ_of_eq_gaugeTransform_one hC (one_dvd N)
      (by norm_num) le_rfl u hW
  · have hne1 : x ≠ x + Pi.single 0 1 := fun h ↦ h₁ (by rw [← h]; exact hx)
    have hne2 : x + Pi.single 1 1 ≠ x + Pi.single 0 1 := by
      have : Fact (1 < towerSize 2 N 1) := ⟨by rw [towerSize_eq, pow_one]; omega⟩
      intro h
      have h' := congrFun h 0
      simp at h'
    have hu0 : u x = 1 := ite_eq_right hne1
    have hu1 : u (x + Pi.single 0 1) = g := ite_eq_left rfl
    have hu2 : u (x + Pi.single 1 1) = 1 := ite_eq_right hne2
    rw [plaquetteHolonomy_eq_of_eq_gaugeTransform_one_of_meets _ hW hW' (p := p) hx h₁ h₂ h₃]
    change u x * (u (x + Pi.single 0 1))⁻¹ * u (x + Pi.single 1 1) * (u x)⁻¹ ≠ 1
    rw [hu0, hu1, hu2]
    simpa using hg1

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.add_natCast_pred_mem_torusBox'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.add_natCast_pred_mem_torusBox

/-- info:
'LatticeGauge.notMem_torusBox_of_apply_eq_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.notMem_torusBox_of_apply_eq_add

/-- info:
'LatticeGauge.plaquetteHolonomy_eq_of_eq_gaugeTransform_one_of_meets'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.plaquetteHolonomy_eq_of_eq_gaugeTransform_one_of_meets

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_ite_zero_univ_of_eq_gaugeTransform_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_ite_zero_univ_of_eq_gaugeTransform_one

/-- info:
'LatticeGauge.LargeField.exists_isCriticalConfiguration_ite_zero_univ_plaquetteHolonomy_ne_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_isCriticalConfiguration_ite_zero_univ_plaquetteHolonomy_ne_one
