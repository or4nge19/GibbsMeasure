/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentation
public import GibbsMeasure.Model.LatticeGauge.LargeField.LevelDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature
public import GibbsMeasure.Mathlib.Topology.Order.CompactSublevel
public import GibbsMeasure.Model.LatticeGauge.FlatPath

/-!
# Nested minimal configurations near the flat field on a fixed torus

T. Bałaban, CMP 109 (1987) 249, (1.1): the minimal configurations `U_k(V)` of the Wilson action
among the fields of the small-field set (1.2) whose `k`-fold block average is `V`; register HT-C in
its form on `k + 1` levels (J2). On a FIXED torus every coarse field of small Wilson action has a
minimal configuration, and the minimal configurations are nested: a minimal configuration of the
`(k + 1)`-fold average is one of the `k`-fold average of its own `k`-fold average. The smallness is
not uniform in the torus or the depth: this is NOT CMP 102b Theorem 1 (uniform constants,
uniqueness of the critical orbit; lgt leaf `exists_minimalOrbit_and_unique_criticalOrbit`).

* `plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero`, `levelWilsonAction_eq_zero_of_forall`:
  a field is flat iff its Wilson action vanishes; `levelWilsonAction_le_card_mul_of_forall`: a field
  whose plaquettes are `1` or plaquettes of `V` has action at most its number of plaquettes times
  that of `V`.
* `plaquetteHolonomy_straightTransport_eq_one`: the straight transports of a flat field form a
  flat coarse field (its transports along permuted words agree,
  `LatticeGauge.pathHolonomy_eq_of_perm_of_flat`).
* `plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_eq_one`: **the double-contour average
  (0.4) of a flat field is flat**, on tori of every side (the loops of (0.4) and the coarse
  plaquettes are transports along permuted words, `norm_pathHolonomy_sub_le_of_perm` at `δ = 0`).
  Flat fields lie in its domain (`mem_torusSpecialUnitaryBlockAverageDomain_of_flat`) and in the
  small-field set (`mem_preimage_smallFieldSet_of_flat`: their staples are `1`, so their current
  vanishes).
* `exists_pos_forall_levelWilsonAction_lt_imp_mem`: an open set of fields containing the flat
  fields contains every field of small Wilson action (compactness,
  `Continuous.exists_gt_forall_lt_imp_mem`).
* `exists_pos_levelWilsonAction_levelAverage_lt`: for one-step maps continuous on an open set
  containing the flat fields and sending them to flat fields, the `k`-fold average sends fields of
  small action to fields of small action and is continuous there, with NO condition on the side of
  the torus (the quantitative `LevelDomain.mapsTo_levelAverage_and_continuousOn` needs
  `2 ((2 d + 3) L + 1) ≤ L N`, which fails at the coarsest level `(ℤ/2)^ι` of the tower over `2`).
* `exists_levelAverage_eq_levelWilsonAction_le`: iterated lifts with action bounds; at (0.4) the
  face-constant extension (`exists_torusSpecialUnitaryBlockAverageMap_eq`, CMP 102b (11)),
  `exists_torusSpecialUnitaryBlockAverageMap_eq_levelWilsonAction_le`.
* `exists_isMinimalConfiguration_levelAverage_of_flat`: **existence and nesting for every family
  of one-step maps with these properties**; existence by the minimum of the action on the compact
  part of the fibre of `V` below the action of a lift, nesting through `levelAverage_succ_left`;
  `forall_lt_exists_isMinimalConfiguration_levelAverage_of_flat`: the same in the indexing of the
  lgt leaves (level `k + 1` of a tower of `p` levels).
* `eventuallyChosen_isMinimalConfiguration_levelAverage`: the statement of the lgt leaf
  `exists_isMinimalConfiguration_levelAverage` (`Challenge/LatticeGauge/Owed.lean`) as printed, at
  the double-contour average.
-/

@[expose] public section

open Filter Topology Set
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-! ### Flat fields and the Wilson action -/

section Flat

omit [Fintype ι] in
/-- The plaquette holonomy of the `U(n)` image of a field of a level. -/
theorem plaquetteHolonomy_toUnitaryLevelField {m : ℕ} (U : LevelField ι n L N m)
    (p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι) :
    plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p =
      Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) := by
  simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]

omit [Fintype ι] [LinearOrder ι] in
/-- The normalised Wilson energy of `1` vanishes. -/
theorem normalizedWilsonEnergy_one [Nonempty n] :
    normalizedWilsonEnergy n (1 : unitary (Matrix n n ℂ)) = 0 := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [normalizedWilsonEnergy, Matrix.trace_one, hn]

variable [NeZero L] [NeZero N]

/-- **The Wilson action of a level is nonnegative.** -/
theorem levelWilsonAction_nonneg {m : ℕ} (U : LevelField ι n L N m) :
    0 ≤ levelWilsonAction U :=
  Finset.sum_nonneg fun _ _ ↦ normalizedWilsonEnergy_nonneg _

/-- **The energy of one plaquette is at most the Wilson action.** -/
theorem normalizedWilsonEnergy_le_levelWilsonAction {m : ℕ} (U : LevelField ι n L N m)
    (p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι) :
    normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p) ≤
      levelWilsonAction U :=
  Finset.single_le_sum (f := fun q ↦ normalizedWilsonEnergy n
    (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) q))
    (fun _ _ ↦ normalizedWilsonEnergy_nonneg _) (Finset.mem_univ p)

/-- **A field of nonpositive Wilson action is flat**: every plaquette holonomy is `1`. -/
theorem plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero {m : ℕ} {U : LevelField ι n L N m}
    (hU : levelWilsonAction U ≤ 0) (p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι) :
    plaquetteHolonomy (Pi.single · 1) U p = 1 := by
  have h0 : ∀ q ∈ (Finset.univ : Finset (LatticePlaquette (ι → ZMod (towerSize L N m)) ι)),
      0 ≤ normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) q) :=
    fun _ _ ↦ normalizedWilsonEnergy_nonneg _
  have hs : ∑ q, normalizedWilsonEnergy n
      (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) q) = 0 :=
    le_antisymm hU (Finset.sum_nonneg h0)
  have h1 := eq_one_of_normalizedWilsonEnergy_eq_zero
    ((Finset.sum_eq_zero_iff_of_nonneg h0).1 hs p (Finset.mem_univ p))
  rw [plaquetteHolonomy_toUnitaryLevelField] at h1
  exact Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective (h1.trans (map_one _).symm)

/-- **A flat field has Wilson action `0`.** -/
theorem levelWilsonAction_eq_zero_of_forall [Nonempty n] {m : ℕ} {U : LevelField ι n L N m}
    (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) : levelWilsonAction U = 0 := by
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [plaquetteHolonomy_toUnitaryLevelField, hU p, map_one, normalizedWilsonEnergy_one]

/-- **A field whose plaquettes are `1` or plaquettes of another field `V`** has Wilson action at
most the number of its plaquettes times that of `V`. -/
theorem levelWilsonAction_le_card_mul_of_forall [Nonempty n] {m m' : ℕ}
    {W : LevelField ι n L N m'} {V : LevelField ι n L N m}
    (hp : ∀ p, plaquetteHolonomy (Pi.single · 1) W p = 1 ∨
      ∃ q, plaquetteHolonomy (Pi.single · 1) W p = plaquetteHolonomy (Pi.single · 1) V q) :
    levelWilsonAction W ≤
      Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N m')) ι) * levelWilsonAction V := by
  have hle (p : LatticePlaquette (ι → ZMod (towerSize L N m')) ι) :
      normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1)
        (toUnitaryLevelField W) p) ≤ levelWilsonAction V := by
    rw [plaquetteHolonomy_toUnitaryLevelField]
    rcases hp p with h | ⟨q, h⟩
    · rw [h, map_one, normalizedWilsonEnergy_one]
      exact levelWilsonAction_nonneg V
    · rw [h, ← plaquetteHolonomy_toUnitaryLevelField]
      exact normalizedWilsonEnergy_le_levelWilsonAction V q
  calc levelWilsonAction W
      = ∑ p, normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1)
          (toUnitaryLevelField W) p) := rfl
    _ ≤ ∑ _p : LatticePlaquette (ι → ZMod (towerSize L N m')) ι, levelWilsonAction V :=
        Finset.sum_le_sum fun p _ ↦ hle p
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Flat

/-! ### The double-contour average of a flat field -/

section Average

variable [NeZero L]

omit [Fintype ι] in
/-- **The straight transports of a flat field form a flat coarse field**, on every torus: the
two halves of a coarse plaquette are transports along permuted words
(`LatticeGauge.pathHolonomy_eq_of_perm_of_flat`). -/
theorem plaquetteHolonomy_straightTransport_eq_one {M : ℕ} [NeZero M]
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) (p : LatticePlaquette (ι → ZMod M) ι) :
    plaquetteHolonomy (Pi.single · 1) (fun c : LatticeLink (ι → ZMod M) ι ↦
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
        (List.replicate L (c.dir, true))) p = 1 := by
  have happ (y : ι → ZMod (L * M)) (μ ν : ι) :
      pathHolonomy (Pi.single · 1) U y (List.replicate L (μ, true)) *
          pathHolonomy (Pi.single · 1) U (y + L • Pi.single μ 1) (List.replicate L (ν, true)) =
        pathHolonomy (Pi.single · 1) U y
          (List.replicate L (μ, true) ++ List.replicate L (ν, true)) := by
    rw [pathHolonomy_append, pathEnd_replicate]
  obtain ⟨z, μ, ν, hμν⟩ := p
  simp only [plaquetteHolonomy, squareHolonomy, torusBlockCenter_add_single]
  have key := (happ (torusBlockCenter L M z) μ ν).trans
    ((pathHolonomy_eq_of_perm_of_flat hU List.perm_append_comm _).trans
      (happ (torusBlockCenter L M z) ν μ).symm)
  calc _ = (pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) (List.replicate L (μ, true)) *
          pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z + L • Pi.single μ 1)
            (List.replicate L (ν, true))) *
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) (List.replicate L (ν, true)) *
          pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z + L • Pi.single ν 1)
            (List.replicate L (μ, true)))⁻¹ := by group
    _ = 1 := by rw [key, mul_inv_cancel]

/-- **The double-contour average of a flat field is flat**, on every torus (no condition on its
side): every loop of (0.4) is the transport along a word followed by the inverse transport along a
permuted word, hence `1` (`norm_pathHolonomy_blockLoopWord_sub_one_le` at `δ = 0`), so the
generator vanishes and the average on `c` is the transport along the straight path of `c`
(`plaquetteHolonomy_straightTransport_eq_one`). -/
theorem plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_eq_one {M : ℕ} [NeZero M]
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) (p : LatticePlaquette (ι → ZMod M) ι) :
    plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L M U) p = 1 := by
  have hU' : ∀ q : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) q : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ 0 := fun q ↦ by
    rw [coe_plaquetteHolonomy_toUnitary U q (Pi.single · 1), hU q]
    simp
  have hg (c : LatticeLink (ι → ZMod M) ι) : torusSpecialUnitaryBlockGenerator L M U c = 0 := by
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator_eq_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    simp only [loopIndex, Finset.mem_sigma, Finset.mem_product] at ht
    have h := norm_pathHolonomy_blockLoopWord_sub_one_le hU' le_rfl (L := L) (μ := c.dir)
      ht.2.1 ht.2.2 (torusBlockCenter L M c.site)
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    rw [show pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) = 1 from Subtype.ext h, Unitary.argSelfAdjoint_one]
    simp
  have he : Matrix.specialUnitaryGroup.expTracelessPart (0 : selfAdjoint (Matrix n n ℂ)) = 1 := by
    refine Subtype.ext ?_
    rw [Matrix.specialUnitaryGroup.coe_expTracelessPart]
    simp
  have havg : torusSpecialUnitaryBlockAverageMap L M U = fun c ↦
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
        (List.replicate L (c.dir, true)) := by
    funext c
    simp only [torusSpecialUnitaryBlockAverageMap, hg, he, one_mul]
  rw [havg]
  exact plaquetteHolonomy_straightTransport_eq_one hU p

omit [NeZero L] in
/-- **A flat field lies in the domain of the double-contour average**: its plaquettes are within
any `ε > 0` of `1` (`smallPlaquetteSet_subset_torusBlockAverageDomain`). -/
theorem mem_torusSpecialUnitaryBlockAverageDomain_of_flat {M : ℕ}
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) :
    U ∈ torusSpecialUnitaryBlockAverageDomain L M := by
  obtain ⟨ε, hε, hεL⟩ := exists_pos_mul_lt one_pos ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2)
  refine smallPlaquetteSet_subset_torusBlockAverageDomain hε hεL fun p ↦ ?_
  rw [coe_plaquetteHolonomy_toUnitary U p (Pi.single · 1), hU p]
  simpa using hε

end Average

/-! ### The small-field set of a level near the flat fields -/

section SmallField

omit [Fintype ι] [LinearOrder ι] in
/-- The `U(n)` image of the fields of a level is continuous. -/
theorem continuous_toUnitaryLevelField (m : ℕ) :
    Continuous (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m)) :=
  continuous_pi fun l ↦
    Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l)

variable [NeZero L] [NeZero N]

/-- **The small-field set of a level is open.** -/
theorem isOpen_preimage_smallFieldSet (m : ℕ) (ε₀ η : ℝ) :
    IsOpen ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ η).preimage
      (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := m))) :=
  (isOpen_smallFieldSet (X := ι → ZMod (towerSize L N m)) (A := Matrix n n ℂ)
    (e := fun μ ↦ Pi.single μ 1) (proj := Matrix.tracelessPartCLM n) ε₀ η).preimage
      (continuous_toUnitaryLevelField m)

omit [NeZero L] [NeZero N] in
/-- **A flat field lies in the small-field set** (CMP 109 (1.2)) at every `ε₀ > 0` and spacing
`η ≠ 0`: its plaquettes are `1` and so are its staples, whose imaginary parts, hence its current,
vanish. -/
theorem mem_preimage_smallFieldSet_of_flat {m : ℕ} {ε₀ η : ℝ} (hε₀ : 0 < ε₀) (hη : η ≠ 0)
    {U : LevelField ι n L N m} (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) :
    U ∈ (smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ η).preimage
      toUnitaryLevelField := by
  have hU' : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) q : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ 0 := fun q ↦ by
    rw [plaquetteHolonomy_toUnitaryLevelField, hU q, map_one]
    simp
  refine ⟨fun q ↦ ?_, fun l ↦ ?_⟩
  · rw [plaquetteHolonomy_toUnitaryLevelField, hU q, map_one]
    simpa using (by positivity : 0 < ε₀ * η ^ 2)
  · have hs (ν : ι) (b : Bool) : pathHolonomy (Pi.single · 1) (toUnitaryLevelField U) l.site
        (stapleWord l.dir ν b) = 1 := by
      have hw : stapleWord l.dir ν b =
          [(l.dir, true), (ν, b)] ++ FreeGroup.invRev [(ν, b), (l.dir, true)] := by
        simp [stapleWord, FreeGroup.invRev]
      have hperm : [(l.dir, true), (ν, b)].Perm [(ν, b), (l.dir, true)] := List.Perm.swap _ _ _
      rw [hw, pathHolonomy_append_invRev _ (pathEnd_eq_of_perm hperm _)]
      have h := norm_pathHolonomy_sub_le_of_perm hU' le_rfl hperm l.site
      rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h
      rw [Subtype.ext h, mul_inv_cancel]
    have him : ((imaginaryPart (1 : Matrix n n ℂ) : selfAdjoint (Matrix n n ℂ)) :
        Matrix n n ℂ) = 0 := by
      rw [(IsSelfAdjoint.one (Matrix n n ℂ)).imaginaryPart]
      rfl
    rw [current_unitary]
    simp only [hs, OneMemClass.coe_one, him, map_zero, Finset.sum_const_zero, smul_zero,
      norm_zero]
    exact hε₀

end SmallField

/-! ### Small action: a neighbourhood of the flat fields -/

section Sublevel

variable [NeZero L] [NeZero N]

/-- **An open set containing the flat fields contains every field of small Wilson action** (the
fields of a level form a compact space, `Continuous.exists_gt_forall_lt_imp_mem`). -/
theorem exists_pos_forall_levelWilsonAction_lt_imp_mem {m : ℕ} {O : Set (LevelField ι n L N m)}
    (hO : IsOpen O) (h : ∀ U, levelWilsonAction U = 0 → U ∈ O) :
    ∃ s > 0, ∀ U, levelWilsonAction U < s → U ∈ O :=
  (LargeField.continuous_levelWilsonAction m).exists_gt_forall_lt_imp_mem hO fun U hU ↦
    h U (le_antisymm hU (levelWilsonAction_nonneg U))

/-- **One averaging step on fields of small action**: for a one-step map continuous on an open set
`D` of fields that contains the flat fields and sends them to flat fields, every field of small
enough action lies in `D` and its average has action below a given `η > 0`. -/
theorem exists_pos_forall_levelWilsonAction_map_lt {j : ℕ}
    {A : LevelField ι n L N (j + 1) → LevelField ι n L N j} {D : Set (LevelField ι n L N (j + 1))}
    (hD : IsOpen D) (hflat : ∀ U, levelWilsonAction U = 0 → U ∈ D ∧ levelWilsonAction (A U) = 0)
    (hA : ContinuousOn A D) {η : ℝ} (hη : 0 < η) :
    ∃ s > 0, ∀ U, levelWilsonAction U < s → U ∈ D ∧ levelWilsonAction (A U) < η := by
  have hO : IsOpen (D ∩ (levelWilsonAction ∘ A) ⁻¹' Iio η) :=
    ((LargeField.continuous_levelWilsonAction j).comp_continuousOn hA).isOpen_inter_preimage hD
      isOpen_Iio
  obtain ⟨s, hs, h⟩ := exists_pos_forall_levelWilsonAction_lt_imp_mem hO fun U hU ↦
    ⟨(hflat U hU).1, by
      rw [Set.mem_preimage, Function.comp_apply, Set.mem_Iio, (hflat U hU).2]
      exact hη⟩
  exact ⟨s, hs, h⟩

end Sublevel

/-! ### The iterated averages and their lifts -/

section Iterate

variable [NeZero L] [NeZero N]

/-- **`k` averaging steps on fields of small action**: for one-step maps `A j`, each continuous on
an open set containing the flat fields of level `j + 1` and sending them to flat fields, for every
`η > 0` the `k`-fold average maps the fields of small enough action to fields of action below `η`
and is continuous there. No condition on the side of the torus. -/
theorem exists_pos_levelWilsonAction_levelAverage_lt
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (hA : ∀ j, ∃ D : Set (LevelField ι n L N (j + 1)), IsOpen D ∧
      (∀ U, levelWilsonAction U = 0 → U ∈ D ∧ levelWilsonAction (A j U) = 0) ∧
        ContinuousOn (A j) D) (m : ℕ) :
    ∀ (k : ℕ) {η : ℝ}, 0 < η → ∃ s > 0,
      (∀ U : LevelField ι n L N (m + k), levelWilsonAction U < s →
        levelWilsonAction (fun c ↦ levelAverage L N m k U c A) < η) ∧
      ContinuousOn (fun (U : LevelField ι n L N (m + k)) c ↦ levelAverage L N m k U c A)
        {U | levelWilsonAction U < s}
  | 0, η, hη => ⟨η, hη, fun _ hU ↦ hU,
      show ContinuousOn (fun U : LevelField ι n L N m ↦ U) _ from continuous_id.continuousOn⟩
  | k + 1, η, hη => by
    obtain ⟨s, hs, hlt, hcont⟩ := exists_pos_levelWilsonAction_levelAverage_lt A hA m k hη
    obtain ⟨D, hD, hflat, hAc⟩ := hA (m + k)
    obtain ⟨s', hs', h'⟩ := exists_pos_forall_levelWilsonAction_map_lt hD hflat hAc hs
    refine ⟨s', hs', fun U hU ↦ hlt _ (h' U hU).2, ?_⟩
    exact hcont.comp (hAc.mono fun U hU ↦ (h' U hU).1) fun U hU ↦ (h' U hU).2

/-- **Iterated lifts**: if every field of level `j` is the average `A j W` of a field `W` of level
`j + 1` with `S(W) ≤ C_j S(V)`, every field of level `m` is the `k`-fold average of a field of level
`m + k` with action at most `C S(V)`. -/
theorem exists_levelAverage_eq_levelWilsonAction_le
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (hlift : ∀ j, ∃ C : ℝ, ∀ V : LevelField ι n L N j, ∃ W : LevelField ι n L N (j + 1),
      A j W = V ∧ levelWilsonAction W ≤ C * levelWilsonAction V) (m : ℕ) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ V : LevelField ι n L N m, ∃ W : LevelField ι n L N (m + k),
      (fun c ↦ levelAverage L N m k W c A) = V ∧ levelWilsonAction W ≤ C * levelWilsonAction V
  | 0 => ⟨1, fun V ↦ ⟨V, rfl, (one_mul _).ge⟩⟩
  | k + 1 => by
    obtain ⟨C, hC⟩ := exists_levelAverage_eq_levelWilsonAction_le A hlift m k
    obtain ⟨C', hC'⟩ := hlift (m + k)
    refine ⟨max C' 0 * C, fun V ↦ ?_⟩
    obtain ⟨W₀, hW₀, hW₀a⟩ := hC V
    obtain ⟨W, hW, hWa⟩ := hC' W₀
    refine ⟨W, ?_, ?_⟩
    · change (fun c ↦ levelAverage L N m k (A (m + k) W) c A) = V
      rw [hW]
      exact hW₀
    · calc levelWilsonAction W ≤ C' * levelWilsonAction W₀ := hWa
        _ ≤ max C' 0 * levelWilsonAction W₀ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (levelWilsonAction_nonneg _)
        _ ≤ max C' 0 * (C * levelWilsonAction V) :=
          mul_le_mul_of_nonneg_left hW₀a (le_max_right _ _)
        _ = max C' 0 * C * levelWilsonAction V := by ring

/-- The Wilson action of fields equal across equal levels. -/
theorem levelWilsonAction_congr_heq {a b : ℕ} (h : a = b) {U : LevelField ι n L N a}
    {U' : LevelField ι n L N b} (hU : HEq U U') : levelWilsonAction U = levelWilsonAction U' := by
  subst h
  rw [eq_of_heq hU]

end Iterate

/-! ### The double-contour average along the tower -/

section DoubleContour

variable [NeZero L] [NeZero N]

/-- **The double-contour average (0.4) of level `j`** is continuous on an open set of fields of
level `j + 1` containing the flat fields (its domain), and sends flat fields to flat fields. -/
theorem exists_isOpen_flat_continuousOn_torusSpecialUnitaryBlockAverageMap [Nonempty n] (j : ℕ) :
    ∃ D : Set (LevelField ι n L N (j + 1)), IsOpen D ∧
      (∀ U, levelWilsonAction U = 0 → U ∈ D ∧
        levelWilsonAction (torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) = 0) ∧
      ContinuousOn (torusSpecialUnitaryBlockAverageMap L (towerSize L N j)) D := by
  refine ⟨torusSpecialUnitaryBlockAverageDomain L (towerSize L N j),
    (isOpen_torusBlockAverageDomain (ι := ι) (A := Matrix n n ℂ) (L := L)
      (N := towerSize L N j)).preimage (continuous_toUnitaryField (L := L) (N := towerSize L N j)),
    fun U hU ↦ ?_, continuousOn_torusSpecialUnitaryBlockAverageMap⟩
  have hflat := plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero hU.le
  exact ⟨mem_torusSpecialUnitaryBlockAverageDomain_of_flat hflat,
    levelWilsonAction_eq_zero_of_forall
      (plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_eq_one hflat)⟩

/-- **Every field of level `j` is the double-contour average of a field of level `j + 1`** whose
Wilson action is at most the number of fine plaquettes times its own: the face-constant extension
(`exists_torusSpecialUnitaryBlockAverageMap_eq`, CMP 102b (11)), whose plaquettes are `1` or coarse
plaquettes, on tori of every side. -/
theorem exists_torusSpecialUnitaryBlockAverageMap_eq_levelWilsonAction_le [Nonempty n] (j : ℕ) :
    ∃ C : ℝ, ∀ V : LevelField ι n L N j, ∃ W : LevelField ι n L N (j + 1),
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W = V ∧
        levelWilsonAction W ≤ C * levelWilsonAction V := by
  refine ⟨Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι), fun V ↦ ?_⟩
  obtain ⟨W₀, hW, hp⟩ := exists_torusSpecialUnitaryBlockAverageMap_eq (L := L)
    (M := towerSize L N j) V
  set W : LevelField ι n L N (j + 1) := W₀ with hW₀
  exact ⟨W, hW, levelWilsonAction_le_card_mul_of_forall (W := W) (V := V)
    fun p ↦ (hp p).imp id fun h ↦ ⟨_, h⟩⟩

end DoubleContour

/-! ### Nested minimal configurations -/

section Nested

variable [NeZero L] [NeZero N] [Nonempty n]

omit [Nonempty n] in
/-- **Minimal configurations of small coarse fields exist and are nested**, for one-step maps `A`
with the two properties of the double-contour average (continuity on an open set containing the
flat fields, which they send to flat fields; lifts with action at most a constant times the
coarse action), on a fixed torus, at every `ε₀ > 0`. For every `δ > 0` there is `δ' > 0` such
that every field `V` of level `m` with Wilson action below `δ'`:
* has a minimal configuration (CMP 109 (1.1)) of the `j`-fold average in the small-field set of
  spacing `L^{-j}`: the action attains its minimum on the compact set of fields of the fibre of `V`
  with action at most that of a lift of `V`, and a field of small action lies in the small-field
  set;
* and every such minimal configuration `U`, `j = j' + 1`, read on level `m' + j'`, `m' = m + 1`, is
  a minimal configuration of the `j'`-fold average of level `m'` in the small-field set of spacing
  `L^{-j'}` for its own average, whose action is below `δ`: a competitor of smaller action than
  `U` has small action, hence lies in the small-field set of spacing `L^{-j}`, and its `j`-fold
  average is `A m` of its `j'`-fold average (`levelAverage_succ_left`), which is that of `U`. -/
theorem exists_isMinimalConfiguration_levelAverage_of_flat
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (hA : ∀ j, ∃ D : Set (LevelField ι n L N (j + 1)), IsOpen D ∧
      (∀ U, levelWilsonAction U = 0 → U ∈ D ∧ levelWilsonAction (A j U) = 0) ∧
        ContinuousOn (A j) D)
    (hlift : ∀ j, ∃ C : ℝ, ∀ V : LevelField ι n L N j, ∃ W : LevelField ι n L N (j + 1),
      A j W = V ∧ levelWilsonAction W ≤ C * levelWilsonAction V)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {m j m' j' : ℕ} (hm : m' = m + 1) (hj : j = j' + 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ V : LevelField ι n L N m, levelWilsonAction V < δ' →
      (∃ U, IsMinimalConfiguration levelWilsonAction (fun U c ↦ levelAverage L N m j U c A)
        ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
          (levelSpacing L j)).preimage toUnitaryLevelField) V U) ∧
      ∀ U, IsMinimalConfiguration levelWilsonAction (fun U c ↦ levelAverage L N m j U c A)
          ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
            (levelSpacing L j)).preimage toUnitaryLevelField) V U →
        ∃ U' : LevelField ι n L N (m' + j'), HEq U' U ∧
          levelWilsonAction (fun c ↦ levelAverage L N m' j' U' c A) < δ ∧
          IsMinimalConfiguration levelWilsonAction (fun U c ↦ levelAverage L N m' j' U c A)
            ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
              (levelSpacing L j')).preimage toUnitaryLevelField)
            (fun c ↦ levelAverage L N m' j' U' c A) U' := by
  subst hm hj
  have hη (i : ℕ) : levelSpacing L i ≠ 0 := (levelSpacing_pos (NeZero.pos L) i).ne'
  obtain ⟨s₁, hs₁, hR₁⟩ := exists_pos_forall_levelWilsonAction_lt_imp_mem
    (isOpen_preimage_smallFieldSet (ι := ι) (n := n) (L := L) (N := N) (m + (j' + 1)) ε₀
      (levelSpacing L (j' + 1))) fun U hU ↦ mem_preimage_smallFieldSet_of_flat hε₀ (hη _)
        (plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero hU.le)
  obtain ⟨s₀, hs₀, hR₀⟩ := exists_pos_forall_levelWilsonAction_lt_imp_mem
    (isOpen_preimage_smallFieldSet (ι := ι) (n := n) (L := L) (N := N) (m + 1 + j') ε₀
      (levelSpacing L j')) fun U hU ↦ mem_preimage_smallFieldSet_of_flat hε₀ (hη _)
        (plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero hU.le)
  obtain ⟨s₂, hs₂, -, hcont⟩ := exists_pos_levelWilsonAction_levelAverage_lt A hA m (j' + 1) one_pos
  obtain ⟨s₃, hs₃, hlt, -⟩ := exists_pos_levelWilsonAction_levelAverage_lt A hA (m + 1) j' hδ
  obtain ⟨C, hC⟩ := exists_levelAverage_eq_levelWilsonAction_le A hlift m (j' + 1)
  set s := min (min s₀ s₁) (min s₂ s₃) with hs_def
  have hs : 0 < s := lt_min (lt_min hs₀ hs₁) (lt_min hs₂ hs₃)
  have hs0 : s ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hs1 : s ≤ s₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hs2 : s ≤ s₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ s₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hc : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨s / (max C 0 + 1), by positivity, fun V hV ↦ ?_⟩
  obtain ⟨W, hW, hWa⟩ := hC V
  have hWs : levelWilsonAction W < s := by
    have h1 : levelWilsonAction W ≤ max C 0 * levelWilsonAction V :=
      hWa.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (levelWilsonAction_nonneg V))
    have h2 : max C 0 * levelWilsonAction V ≤ max C 0 * (s / (max C 0 + 1)) :=
      mul_le_mul_of_nonneg_left hV.le hc
    have h3 : max C 0 * (s / (max C 0 + 1)) < s := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hWR : W ∈ (smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
      (levelSpacing L (j' + 1))).preimage toUnitaryLevelField := hR₁ W (hWs.trans_le hs1)
  refine ⟨?_, fun U hU ↦ ?_⟩
  · -- existence: the minimum on a compact part of the fibre
    have hcl : IsClosed {U : LevelField ι n L N (m + (j' + 1)) |
        levelWilsonAction U ≤ levelWilsonAction W} :=
      isClosed_le (LargeField.continuous_levelWilsonAction _) continuous_const
    have hco : ContinuousOn (fun (U : LevelField ι n L N (m + (j' + 1))) c ↦
        levelAverage L N m (j' + 1) U c A) {U | levelWilsonAction U ≤ levelWilsonAction W} :=
      hcont.mono fun U hU ↦ (lt_of_le_of_lt hU hWs).trans_le hs2
    have hF := (hco.preimage_isClosed_of_isClosed hcl (isClosed_singleton (x := V))).isCompact
    obtain ⟨U₀, hU₀, hmin⟩ := hF.exists_isMinOn
      ⟨W, (le_rfl : levelWilsonAction W ≤ levelWilsonAction W), hW⟩
      (LargeField.continuous_levelWilsonAction _).continuousOn
    refine ⟨U₀, hR₁ U₀ ((lt_of_le_of_lt hU₀.1 hWs).trans_le hs1), hU₀.2, fun U _ hUV ↦ ?_⟩
    by_cases h : levelWilsonAction U ≤ levelWilsonAction W
    · exact isMinOn_iff.1 hmin U ⟨h, hUV⟩
    · exact hU₀.1.trans (not_le.1 h).le
  · -- nesting
    obtain ⟨-, hUV, hUmin⟩ := hU
    have hUs : levelWilsonAction U < s := (hUmin W hWR hW).trans_lt hWs
    have e : m + (j' + 1) = m + 1 + j' := by omega
    have hUU' : HEq U (cast (congrArg (LevelField ι n L N) e) U) := (cast_heq _ _).symm
    have hact : levelWilsonAction (cast (congrArg (LevelField ι n L N) e) U) =
        levelWilsonAction U := (levelWilsonAction_congr_heq e hUU').symm
    refine ⟨cast (congrArg (LevelField ι n L N) e) U, cast_heq _ _,
      hlt _ (hact.trans_lt (hUs.trans_le hs3)),
      hR₀ _ (hact.trans_lt (hUs.trans_le hs0)), rfl, fun U'' hU''R hU''V ↦ ?_⟩
    rw [hact]
    by_cases h : levelWilsonAction U'' < s
    · have h''' : HEq (cast (congrArg (LevelField ι n L N) e.symm) U'') U'' := cast_heq _ _
      have hact''' := levelWilsonAction_congr_heq e h'''
      have hV''' : (fun c ↦ levelAverage L N m (j' + 1)
          (cast (congrArg (LevelField ι n L N) e.symm) U'') c A) = V :=
        (levelAverage_succ_left m A j' _ _ h''').trans ((congrArg (A m) hU''V).trans
          ((levelAverage_succ_left m A j' U _ hUU').symm.trans hUV))
      exact (hUmin _ (hR₁ _ (hact'''.trans_lt (h.trans_le hs1))) hV''').trans hact'''.le
    · exact hUs.le.trans (not_lt.1 h)

omit [Nonempty n] in
/-- **Nested minimal configurations on the tower of `p` levels**, for one-step maps `A` with the
properties of `exists_isMinimalConfiguration_levelAverage_of_flat`, in the indexing of the lgt
leaves (`Challenge/LatticeGauge/Owed.lean`): at every level `k < p` and for every `δ > 0`, every
block field of level `k + 1` (the field of `p - (k + 1)` block steps) with small enough Wilson
action has a minimal configuration in the small-field set of spacing `L^{-(k+1)}`, and each of its
minimal configurations, read on the finest level, is a minimal configuration of level `k` of its
own `k`-fold average, whose action is below `δ`. -/
theorem forall_lt_exists_isMinimalConfiguration_levelAverage_of_flat
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (hA : ∀ j, ∃ D : Set (LevelField ι n L N (j + 1)), IsOpen D ∧
      (∀ U, levelWilsonAction U = 0 → U ∈ D ∧ levelWilsonAction (A j U) = 0) ∧
        ContinuousOn (A j) D)
    (hlift : ∀ j, ∃ C : ℝ, ∀ V : LevelField ι n L N j, ∃ W : LevelField ι n L N (j + 1),
      A j W = V ∧ levelWilsonAction W ≤ C * levelWilsonAction V)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ p k : ℕ, k < p → ∀ δ : ℝ, 0 < δ → ∃ δ' > 0,
      ∀ V : LevelField ι n L N (p - (k + 1)), levelWilsonAction V < δ' →
        (∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U c ↦ levelAverage L N (p - (k + 1)) (p - (p - (k + 1))) U c A)
          ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
            (levelSpacing L (p - (p - (k + 1))))).preimage toUnitaryLevelField) V U) ∧
        ∀ U, IsMinimalConfiguration levelWilsonAction
            (fun U c ↦ levelAverage L N (p - (k + 1)) (p - (p - (k + 1))) U c A)
            ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
            (levelSpacing L (p - (p - (k + 1))))).preimage toUnitaryLevelField) V U →
          ∃ U' : LevelField ι n L N (p - k + (p - (p - k))),
            toFinest (Nat.sub_le p k) U' = toFinest (Nat.sub_le p (k + 1)) U ∧
            levelWilsonAction (fun c ↦ levelAverage L N (p - k) (p - (p - k)) U' c A) < δ ∧
            IsMinimalConfiguration levelWilsonAction
              (fun U c ↦ levelAverage L N (p - k) (p - (p - k)) U c A)
              ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
                (levelSpacing L (p - (p - k)))).preimage toUnitaryLevelField)
              (fun c ↦ levelAverage L N (p - k) (p - (p - k)) U' c A) U' := by
  intro p k hkp δ hδ
  obtain ⟨δ', hδ', H⟩ := exists_isMinimalConfiguration_levelAverage_of_flat A hA hlift hε₀
    (m := p - (k + 1)) (j := p - (p - (k + 1))) (m' := p - k) (j' := p - (p - k))
    (by omega) (by omega) hδ
  refine ⟨δ', hδ', fun V hV ↦ ⟨(H V hV).1, fun U hU ↦ ?_⟩⟩
  obtain ⟨U', hU', h1, h2⟩ := (H V hV).2 U hU
  exact ⟨U', congrArg toUnitaryLevelField
    (eq_of_heq ((cast_heq _ _).trans (hU'.trans (cast_heq _ _).symm))), h1, h2⟩

end Nested

/-! ### Bałaban's parameters -/

/-- **Minimal configurations near the flat field are nested, at CMP 109's double-contour average
(0.4)** — the statement of the lgt leaf `exists_isMinimalConfiguration_levelAverage`
(`Challenge/LatticeGauge/Owed.lean`; register HT-C in its form on `k + 1` levels, J2) as printed:
far enough along the order of choice (only `ε₀ > 0` is read), on every torus `(ℤ/2L^p)⁴` and at
every level `k < p`, for every `δ > 0` there is `δ' > 0` such that every block field of level
`k + 1` with Wilson action below `δ'` has a minimal configuration (CMP 109 (1.1)) in the small-field
set of spacing `L^{-(k+1)}`, and each of its minimal configurations, read on the finest level, is
a minimal configuration of level `k` of its own `k`-fold average, whose action is below `δ`.
`δ'` depends on the torus and on `k`: this is the fixed-torus statement of the leaf, NOT CMP 102b
Theorem 1 (whose constants are uniform in the torus, the depth and the domains, and which asserts
the uniqueness of the critical orbit; leaf `exists_minimalOrbit_and_unique_criticalOrbit`).
Proof: `forall_lt_exists_isMinimalConfiguration_levelAverage_of_flat` at the double-contour
average. -/
theorem eventuallyChosen_isMinimalConfiguration_levelAverage (N : ℕ) (hN : 2 ≤ N) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L], ∀ p k : ℕ, k < p → ∀ δ : ℝ, 0 < δ → ∃ δ' > 0,
      ∀ V : LevelField (Fin 4) (Fin N) L 2 (p - (k + 1)), levelWilsonAction V < δ' →
        (∃ U, IsMinimalConfiguration levelWilsonAction
          (levelAverage L 2 (p - (k + 1)) (p - (p - (k + 1))))
          ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀
            (levelSpacing L (p - (p - (k + 1))))).preimage toUnitaryLevelField) V U) ∧
        ∀ U, IsMinimalConfiguration levelWilsonAction
            (levelAverage L 2 (p - (k + 1)) (p - (p - (k + 1))))
            ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀
            (levelSpacing L (p - (p - (k + 1))))).preimage toUnitaryLevelField) V U →
          ∃ U' : LevelField (Fin 4) (Fin N) L 2 (p - k + (p - (p - k))),
            toFinest (Nat.sub_le p k) U' = toFinest (Nat.sub_le p (k + 1)) U ∧
            levelWilsonAction (levelAverage L 2 (p - k) (p - (p - k)) U') < δ ∧
            IsMinimalConfiguration levelWilsonAction (levelAverage L 2 (p - k) (p - (p - k)))
              ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀
                (levelSpacing L (p - (p - k)))).preimage toUnitaryLevelField)
              (levelAverage L 2 (p - k) (p - (p - k)) U') U' := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  refine EventuallyChosen.basic.mono fun L 𝔭 _ h ↦ ?_
  intro _
  exact forall_lt_exists_isMinimalConfiguration_levelAverage_of_flat (ι := Fin 4) (n := Fin N)
    (L := L) (N := 2)
    (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U)
    exists_isOpen_flat_continuousOn_torusSpecialUnitaryBlockAverageMap
    exists_torusSpecialUnitaryBlockAverageMap_eq_levelWilsonAction_le h.2.2.2.2.2.1

end LatticeGauge.LargeField
