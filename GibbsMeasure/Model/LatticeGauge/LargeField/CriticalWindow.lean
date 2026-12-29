/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.Polish.AnalyticGraph
import GibbsMeasure.Model.LatticeGauge.LargeField.VariationalTheorem

/-!
# The critical configuration of the step is Borel on its window at a general domain sequence

D2 (b5) at a general domain sequence, the double-contour average, `SU(n)`, `L ≥ 2`. The critical
configuration `domainStepCritical Ω m` of the step creating level `m` is a choice off the links
that its window reads (the links of level `m + 1` whose block lies in `Ω_{K-m}`). On those links, at
the data with (7) of T. Bałaban, CMP 102 (1985), 277, it does not depend on the choice, by the
uniqueness of the critical orbit, and no measurable selection theorem is used: the restriction to
the window has an analytic graph.

* `measurableSet_setOf_mixedCurvatureSmall`, `measurableSet_setOf_isDomainMinimiser`: the data with
  (7), and the pairs (data, minimiser) of the region problem (5)–(6), form Borel sets.
* `measurable_windowAxialAverage` (**D2 (b5) (ii)**): the average on level `m + 1` in the axial
  gauge of the step, read on the window links, is a Borel function of the finest field.
* `domainStepCritical_eq_of_isDomainMinimiser`: on the window, at data with (7),
  `domainStepCritical Ω m Φ` is the axial gauge of the average of ANY minimiser.
* `measurable_domainStepCritical_window` (**D2 (b5) (iii)**): the restriction of
  `domainStepCritical Ω m` to the window links on the data with (7) is Borel.
* `orbit_unique_univ`: at `Ω_j = T`, the orbit clause of the reductions of
  `…LargeField.LevelDomain` on the coarse fields with (7).
* `measurableSet_fluctuationSmallSet_of_window`: the fluctuation test (3.16) of CMP 119 of a cube
  of the window, from the Borel measurability on the window;
  `measurableSet_mixedCurvatureSmall_inter_fluctuationSmallSet`: at the data with (7).

The constants are bound before the volume, the depth and the domain sequence. The volume condition
`2 ((2 d + 3) L + 1) ≤ L N_m` is of the argument, not of the source.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-! ### The data with (7) -/

/-- **The value of the mixed data on a bond is Borel** in the data (`mixedLink`: the data, the
block average of the data of the next level, or `1`). -/
theorem measurable_mixedLink {K : ℕ} (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    Measurable fun Φ : MixedField ι n L N K Ω ↦ mixedLink Ω Φ i b := by
  have hext (i' : Fin (K + 1)) : Measurable fun Φ : MixedField ι n L N K Ω ↦
      extendRetained Ω Φ i' := by
    refine measurable_pi_iff.2 fun b' ↦ ?_
    unfold extendRetained
    by_cases h : b' ∈ retainedBonds L N K Ω i'
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp (measurable_pi_apply i')
    · simp only [h, ↓reduceDIte]
      exact measurable_const
  unfold mixedLink
  by_cases h : b ∈ retainedBonds L N K Ω i
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp (measurable_pi_apply i)
  · by_cases hi : (i : ℕ) + 1 ≤ K
    · simp only [h, hi, ↓reduceDIte]
      exact (measurable_pi_apply b).comp (measurable_torusSpecialUnitaryBlockAverageMap.comp
        (hext _))
    · simp only [h, hi, ↓reduceDIte]
      exact measurable_const

/-- **The data with CMP 102b (7) form a Borel set**: finitely many strict bounds on the holonomies
of Borel links (`measurable_mixedLink`). -/
theorem measurableSet_setOf_mixedCurvatureSmall {K : ℕ}
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (ε₁ : ℝ) :
    MeasurableSet {Φ : MixedField ι n L N K Ω | MixedCurvatureSmall Ω ε₁ Φ} := by
  have hH (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) :
      Measurable fun Φ : MixedField ι n L N K Ω ↦
        ‖((mixedHolonomy Ω Φ i p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ := by
    have hc : Continuous fun V : LevelField ι n L N i ↦
        ‖((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ := by
      simp only [plaquetteHolonomy_eq_pathHolonomy]
      exact ((continuous_subtype_val.comp (continuous_pathHolonomy
        (G := Matrix.specialUnitaryGroup n ℂ) (e := fun x : ι ↦ (Pi.single x 1 :
          ι → ZMod (towerSize L N i))) p.site (plaquetteWord p))).sub continuous_const).norm
    exact hc.measurable.comp (measurable_pi_iff.2 fun b ↦ measurable_mixedLink Ω i b)
  unfold MixedCurvatureSmall
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (hH i p) measurable_const

/-! ### The minimisers of the region problem -/

/-- **The pairs (data, minimiser) of the region problem of the step form a Borel set** at a
general domain sequence (CMP 102b (5)–(6) on `Ω₀`, the space (6) at the constant threshold `ε₀`,
Bałaban's `D⋆ ∂U`): the region class is open (`isOpen_domainRegularSet`), the constraint is
continuous on it (`continuousOn_mixedData_domainRegularSet`, separation `ϱ ≥ (7 d + 9) L`,
smallness at `L² ε₀`) and the action is continuous
(`measurableSet_setOf_isMinimalConfiguration_of_continuousOn`). -/
theorem measurableSet_setOf_isDomainMinimiser [Nonempty n] {K M k : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (7 * Fintype.card ι + 9) * (L : ℝ) ≤ ϱ) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N (K - k)) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) < 1) :
    MeasurableSet {p : MixedField ι n L N K (truncatedDomains Ω k) × LevelField ι n L N K |
      IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
        (truncatedDomains Ω k 0 : Set (ι → ZMod (towerSize L N K))) p.1 p.2} := by
  have hR : IsOpen ((domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (truncatedDomains Ω k) k
      (truncatedDomains Ω k 0 : Set (ι → ZMod (towerSize L N K)))).preimage
        (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))) :=
    (isOpen_domainRegularSet (X := ι → ZMod (towerSize L N K)) (A := Matrix n n ℂ)
      (Pi.single · 1) (continuous_plaquetteDivergence (Pi.single · 1) 1) L _ _ _ k _).preimage
      (continuous_pi fun l ↦
        Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l))
  exact measurableSet_setOf_isMinimalConfiguration_of_continuousOn hR
    (continuousOn_mixedData_domainRegularSet hΩ hϱ hL hN hε₀ hC hεn _ _)
    (continuous_domainWilsonAction _)

/-- At each site the contour gauge is a measurable function of the level field. -/
theorem measurable_contourGauge_apply (x : ι → ZMod (L * N)) :
    Measurable fun V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
      contourGauge L N V x := by
  classical
  by_cases hx : x ∈ Set.range (torusBlockCenter L N)
  · simp only [contourGauge, hx, ↓reduceIte]
    exact measurable_const
  · simp only [contourGauge_of_not_mem _ hx]
    exact measurable_specialUnitaryContourLieMean (L := L) (N := N)
      (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x)

/-- info: 'LatticeGauge.LargeField.measurable_contourGauge_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.measurable_contourGauge_apply

/-- **D2 (b5) (ii): the axial gauge of the average on the window links is Borel** in the finest
field: on the links of level `m + 1` whose block lies in `Ω_{K-m}` (`domainCoarseSites`), the
average on level `m + 1` put into the axial gauge of the step (`domainContourGauge`, CMP 109
(2.3)); `1` on the other links. The averages are Borel (`measurable_finestAverage`) and so are the
contour variables (`measurable_specialUnitaryContourLieMean`). -/
theorem measurable_windowAxialAverage {K : ℕ} (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (m : ℕ) :
    Measurable fun (U : LevelField ι n L N K)
        (b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) ↦
      if torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m then
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (domainContourGauge L N Ω m fun b' ↦ finestAverage L N (m + 1) U b')
          (fun b' ↦ finestAverage L N (m + 1) U b') b
      else 1 := by
  classical
  have hV : Measurable fun (U : LevelField ι n L N K) b' ↦ finestAverage L N (m + 1) U b' :=
    measurable_finestAverage_of_measurable (fun _ ↦ measurable_torusSpecialUnitaryBlockAverageMap)
      (m + 1)
  have hu (x : ι → ZMod (towerSize L N (m + 1))) : Measurable fun U : LevelField ι n L N K ↦
      domainContourGauge L N Ω m (fun b' ↦ finestAverage L N (m + 1) U b') x := by
    by_cases h : torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m
    · simp only [domainContourGauge, h, ↓reduceIte]
      exact (measurable_contourGauge_apply (L := L) (N := towerSize L N m) x).comp hV
    · simp only [domainContourGauge, h, ↓reduceIte]
      exact measurable_const
  refine measurable_pi_iff.2 fun b ↦ ?_
  by_cases hb : torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m
  · simp only [hb, ↓reduceIte, gaugeTransform_apply]
    exact ((hu _).mul ((measurable_pi_apply b).comp hV)).mul (hu _).inv
  · simp only [hb, ↓reduceIte]
    exact measurable_const


/-! ### The critical configuration on the window -/

/-- **On the links read by the window the critical configuration of the step is the axial gauge of
the average of ANY minimiser** (D2 at a general domain sequence): there are `ϱ₀` and `a > 0`, bound
before the volume, the depth and the domain sequence, such that for data `Φ` with (7) at `a` and
`ε₀ ≤ a`, for every minimiser `U` of the region problem of the step, `domainStepCritical Ω m Φ` is
the contour gauge of the average of `U` on level `m + 1` on every link whose site lies in a block of
`Ω_{K-m}`: the choice in `domainStepCritical` does not matter there. -/
theorem domainStepCritical_eq_of_isDomainMinimiser [Nonempty ι] [Nonempty n] (hL : 2 ≤ L) :
    ∃ ϱ₀ a : ℝ, 0 < a ∧ ∀ {N K m M : ℕ} [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      m < K → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → ∀ ε₀ ≤ a,
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (K - m)),
      MixedCurvatureSmall (truncatedDomains Ω (K - m)) a Φ → ∀ U : LevelField ι n L N K,
      IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) (K - m)
        (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) Φ U →
      ∀ b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
        torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m →
        (domainStepCritical L N ε₀ Ω m Φ) b =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (domainContourGauge L N Ω m fun b' ↦ finestAverage L N (m + 1) U b')
            (fun b' ↦ finestAverage L N (m + 1) U b') b := by
  obtain ⟨ϱ₀, a, ha, H⟩ := exists_gaugeTransform_eq_of_isCriticalConfiguration (ι := ι) (n := n) hL
  refine ⟨max ϱ₀ (max L (Fintype.card ι + 1)), a, ha, ?_⟩
  intro N K m M _ ϱ Ω hmK hϱ hΩ ε₀ hε Φ hΦ U hU b hb
  simp only [max_le_iff] at hϱ
  have hex : ∃ U', IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) (K - m)
      (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) Φ U' := ⟨U, hU⟩
  have h0 : truncatedDomains Ω (K - m) 0 = Ω 0 := truncatedDomains_of_le (Nat.zero_le _)
  have hV := hex.choose_spec
  unfold domainStepCritical
  rw [dite_eq_left hex]
  generalize hex.choose = V at hV ⊢
  unfold IsDomainMinimiser at hU hV
  rw [h0] at hU hV
  obtain ⟨u, hu, hl⟩ := H hϱ.1 hΩ (K - m) (Nat.sub_le _ _) Φ hΦ ε₀ hε U V
    (isCriticalConfiguration_of_isMinimalConfiguration_of_le le_rfl hU)
    (isCriticalConfiguration_of_isMinimalConfiguration_of_le le_rfl hV)
  exact gaugeTransform_domainContourGauge_eq_of_meets hmK hΩ hϱ.2.1 hϱ.2.2 hu hl b hb

open Classical in
/-- **D2 (b5) (iii): the critical configuration of the step is Borel on its window** at a general
domain sequence, the double-contour average, `L ≥ 2`. There are `ϱ₀` and `a₀, B₃ > 0`, bound before
the volume, the depth and the domain sequence, such that for `B₃ ε₁ ≤ ε₀ ≤ a₀` and a torus of level
`m` with `2 ((2 d + 3) L + 1) ≤ L N_m`, the map sending mixed data with (7) at `ε₁` to the
restriction of `domainStepCritical Ω m` (CMP 109 (2.2)–(2.3), the `V^{(k)}` of CMP 119 (3.10)) to
the links read by its window (`domainStepWindow`: the links of level `m + 1` whose block lies in
`Ω_{K-m}`), and other data to `1`, is Borel.

Its graph is the union of the image of the Borel set of pairs (data with (7), minimiser) under the
Borel map `(Φ, U) ↦ (Φ, axial average of U on the window)` and of a Borel set: an analytic set, so
the map is Borel (`measurable_of_analyticSet_graph`, Suslin). Off the window the value of
`domainStepCritical` is a choice; off the data with (7) the source asserts no uniqueness. -/
theorem measurable_domainStepCritical_window [Nonempty ι] [Nonempty n] (hL : 2 ≤ L) :
    ∃ ϱ₀ a₀ B₃ : ℝ, 0 < a₀ ∧ 0 < B₃ ∧ ∀ {N K m M : ℕ} [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      m < K → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m →
    ∀ {ε₁ ε₀ : ℝ}, 0 < ε₀ → B₃ * ε₁ ≤ ε₀ → ε₀ ≤ a₀ →
    Measurable fun Φ : MixedField ι n L N K (truncatedDomains Ω (K - m)) ↦
      if MixedCurvatureSmall (truncatedDomains Ω (K - m)) ε₁ Φ then
        (fun b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦
          if torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m then
            (domainStepCritical L N ε₀ Ω m Φ) b else 1)
      else 1 := by
  obtain ⟨ϱ₁, a₁, B₃, ha₁, hB₃, H₁⟩ :=
    exists_isDomainMinimiser_of_mixedCurvatureSmall (ι := ι) (n := n) hL
  obtain ⟨ϱ₂, a₂, ha₂, H₂⟩ := domainStepCritical_eq_of_isDomainMinimiser (ι := ι) (n := n) hL
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ,
    c = 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ,
    c = 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 2
  refine ⟨max (max ϱ₁ ϱ₂) ((7 * Fintype.card ι + 9) * (L : ℝ)),
    min (min a₁ (min a₂ (B₃ * a₂))) (min (1 / (3 * c₁ * L ^ 2)) (1 / (2 * c₂ * L ^ 2))), B₃,
    by positivity, hB₃, ?_⟩
  intro N K m M _ ϱ Ω hmK hϱ' hΩ hN ε₁ ε₀ hε₀ h₁ h₂
  simp only [max_le_iff] at hϱ'
  simp only [le_min_iff] at h₂
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hϱ⟩ := hϱ'
  obtain ⟨⟨hε₁a, hε₂a, hεB⟩, hC, hεn⟩ := h₂
  have hεa : ε₁ ≤ a₂ := (mul_le_mul_iff_right₀ hB₃).1 (h₁.trans hεB)
  replace hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3 := by
    rw [← hc₁]
    have h := (le_div_iff₀ (by positivity)).1 hC
    linarith
  replace hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) < 1 := by
    rw [← hc₂]
    have h := (le_div_iff₀ (by positivity)).1 hεn
    linarith
  have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N (K - (K - m)) := by
    rwa [Nat.sub_sub_self hmK.le]
  have hex (Φ : MixedField ι n L N K (truncatedDomains Ω (K - m)))
      (h7 : MixedCurvatureSmall (truncatedDomains Ω (K - m)) ε₁ Φ) :
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) (K - m)
        (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) Φ U := by
    rw [truncatedDomains_of_le (Nat.zero_le _)]
    exact H₁ hϱ₁ hΩ (K - m) (Nat.sub_le _ _) ε₁ ε₀ hε₀ h₁ hε₁a Φ h7
  have hMin := measurableSet_setOf_isDomainMinimiser (k := K - m) hΩ hϱ hL hN' hε₀ hC hεn
  have hwin := measurable_windowAxialAverage (ι := ι) (n := n) (L := L) (N := N) Ω m
  set Q := {Φ : MixedField ι n L N K (truncatedDomains Ω (K - m)) |
    MixedCurvatureSmall (truncatedDomains Ω (K - m)) ε₁ Φ} with hQdef
  have hQ : MeasurableSet Q := measurableSet_setOf_mixedCurvatureSmall _ ε₁
  set win : LevelField ι n L N K → LevelField ι n L N (m + 1) := fun U b ↦
      if torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m then
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (domainContourGauge L N Ω m fun b' ↦ finestAverage L N (m + 1) U b')
          (fun b' ↦ finestAverage L N (m + 1) U b') b
      else 1 with hwindef
  set F : MixedField ι n L N K (truncatedDomains Ω (K - m)) → LevelField ι n L N (m + 1) :=
    fun Φ ↦ if MixedCurvatureSmall (truncatedDomains Ω (K - m)) ε₁ Φ then
        (fun b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦
          if torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m then
            (domainStepCritical L N ε₀ Ω m Φ) b else 1)
      else 1 with hFdef
  -- on `Q` the value is the window of any minimiser; off `Q` it is `1`
  have hFQ (Φ : MixedField ι n L N K (truncatedDomains Ω (K - m))) (h7 :
      MixedCurvatureSmall (truncatedDomains Ω (K - m)) ε₁ Φ) (U : LevelField ι n L N K)
      (hU : IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) (K - m)
        (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) Φ U) :
      F Φ = win U := by
    funext b
    simp only [hFdef, hwindef, h7, ↓reduceIte]
    by_cases hb : torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m
    · simp only [hb, ↓reduceIte]
      exact H₂ hmK hϱ₂ hΩ ε₀ hε₂a Φ (fun i p hp ↦ (h7 i p hp).trans_le hεa) U hU b hb
    · simp only [hb, ↓reduceIte]
  have hFn (Φ : MixedField ι n L N K (truncatedDomains Ω (K - m))) (hΦ : Φ ∉ Q) : F Φ = 1 :=
    ite_eq_right hΦ
  -- the graph is analytic
  have hgraph : (Set.range fun Φ ↦ (Φ, F Φ)) =
      ((fun p : MixedField ι n L N K (truncatedDomains Ω (K - m)) × LevelField ι n L N K ↦
        (p.1, win p.2)) '' {p | p.1 ∈ Q ∧
          IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
            (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) (K - m)
            (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) p.1 p.2}) ∪
        Qᶜ ×ˢ {1} := by
    ext ⟨Φ, w⟩
    constructor
    · rintro ⟨Φ', hΦ'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hΦ'
      by_cases hΦ : Φ' ∈ Q
      · obtain ⟨U, hU⟩ := hex Φ' hΦ
        exact Or.inl ⟨(Φ', U), ⟨hΦ, hU⟩, Prod.ext rfl (hFQ Φ' hΦ U hU).symm⟩
      · exact Or.inr ⟨hΦ, hFn Φ' hΦ⟩
    · rintro (⟨⟨Φ', U⟩, ⟨hQ', hU⟩, hp⟩ | ⟨hΦ, hw⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨Φ', Prod.ext rfl (hFQ Φ' hQ' U hU)⟩
      · exact ⟨Φ, Prod.ext rfl ((hFn Φ hΦ).trans (Set.mem_singleton_iff.1 hw).symm)⟩
  have : BorelSpace (MixedField ι n L N K (truncatedDomains Ω (K - m)) ×
      LevelField ι n L N (m + 1)) := Prod.borelSpace
  have hA₁ : AnalyticSet ((fun p : MixedField ι n L N K (truncatedDomains Ω (K - m)) ×
      LevelField ι n L N K ↦ (p.1, win p.2)) '' {p | p.1 ∈ Q ∧
        IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω (K - m)) (K - m)
          (truncatedDomains Ω (K - m) 0 : Set (ι → ZMod (towerSize L N K))) p.1 p.2}) :=
    ((hQ.preimage measurable_fst).inter hMin).analyticSet_image
      (measurable_fst.prodMk (hwin.comp measurable_snd))
  have hA₂ : AnalyticSet (Qᶜ ×ˢ ({1} : Set (LevelField ι n L N (m + 1)))) :=
    (hQ.compl.prod (measurableSet_singleton (1 : LevelField ι n L N (m + 1)))).analyticSet
  have hA : AnalyticSet (Set.range fun Φ ↦ (Φ, F Φ)) := by
    rw [hgraph, Set.union_eq_iUnion]
    exact AnalyticSet.iUnion fun b ↦ by cases b <;> assumption
  exact measurable_of_analyticSet_graph hA

/-! ### The whole torus -/

/-- **The orbit clause of the reductions of `…LargeField.LevelDomain`** (`Ω_j = T`, finest level
`m + 1 + k`): there is `a > 0`, bound before the volume and the depth, such that for `ε₀ ≤ a` the
minimal configurations (in the space (6) at `ε₀`) of every coarse field of level `m` with plaquettes
within `a` of `1` form one orbit of the gauge transformations equal to `1` at the centres of the
blocks of level `m`. The set of those coarse fields is open
(`isOpen_setOf_mixedCurvatureSmall_levelMixedField`). -/
theorem orbit_unique_univ [Nonempty ι] [Nonempty n] (hL : 2 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ {N m k : ℕ} [NeZero N], ∀ ε₀ ≤ a,
    ∀ W ∈ {W : LevelField ι n L N m | MixedCurvatureSmall
        (truncatedDomains (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N (m + 1 + k)))))
          (m + 1 + k - m)) a (levelMixedField L N m W)},
      ∀ U U' : LevelField ι n L N (m + 1 + k),
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U →
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
          (levelAverage L N (m + 1) k U)) ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
          (fun _ ↦ Finset.univ) (k + 1) Set.univ).preimage toUnitaryLevelField) W U' →
      ∃ u : (ι → ZMod (towerSize L N (m + 1 + k))) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (levelCenter L N (m + 1) k (torusBlockCenter L (towerSize L N m) z)) = 1) ∧
        U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  obtain ⟨ϱ₀, a, ha, H⟩ := exists_gaugeTransform_eq_of_isCriticalConfiguration (ι := ι) (n := n) hL
  refine ⟨a, ha, fun {N m k} _ ε₀ hε W hW U U' hU hU' ↦ ?_⟩
  obtain ⟨u, hu, hl⟩ := H le_rfl (isDomainSequence_univ (m + 1 + k) 1 ϱ₀) (m + 1 + k - m)
    (Nat.sub_le _ _) _ hW ε₀ hε U U'
    (isCriticalConfiguration_of_isMinimalConfiguration_of_le le_rfl
      ((isDomainMinimiser_levelMixedField_iff W U).2 hU))
    (isCriticalConfiguration_of_isMinimalConfiguration_of_le le_rfl
      ((isDomainMinimiser_levelMixedField_iff W U').2 hU'))
  refine ⟨u, fun z ↦ ?_, funext fun l ↦ hl l (Or.inl (Finset.mem_coe.2 (Finset.mem_univ _)))⟩
  rw [← towerLift_eq_levelCenter_torusBlockCenter]
  exact hu m (by omega) z (mem_levelSites_truncatedDomains_univ (by omega) z)

/-! ### The fluctuation test on a cube of the window -/

open Classical in
/-- **The fluctuation test (3.16) of a cube in the window is Borel on the data where the window
restriction of the critical configuration is Borel** (CMP 119 (1988) 243, (3.16) at a general
domain sequence; a REDUCTION: the Borel measurability of the restriction on `D` is the hypothesis,
proved at the double-contour average in `measurable_domainStepCritical_window`): for measurable
one-step maps `A`, a Borel set `D` of mixed data on which the restriction of `domainStepCritical`
to the window links (extended by `1`) is Borel, and a cube `c` whose test links (an end point over
the cubes within two layers of `c`) all lie in the window (their blocks in `Ω_{K-m}`), the finest
fields whose mixed data lie in `D` and which pass the test of `c` form a Borel set. The test reads
`V^{(k)}` only on the window, where the source defines it. -/
theorem measurableSet_fluctuationSmallSet_of_window {K : ℕ} (ε₀ : ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ)
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, Measurable (A j))
    {D : Set (MixedField ι n L N K (truncatedDomains Ω (K - m)))} (hD : MeasurableSet D)
    (hcrit : Measurable fun Φ ↦ if Φ ∈ D then
      (fun b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦
        if torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m then
          domainStepCritical L N (n := n) ε₀ Ω m Φ A b else 1) else 1)
    (s Nc : ℕ) (A₀ A₁ : ℝ) (p₀ : ℕ) (g : ℕ → ℝ) (c : ι → ZMod Nc)
    (hc : ∀ b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
      (b.site ∈ cubeFineSites L N (m := m) s Nc 2 c ∨
        b.site + Pi.single b.dir 1 ∈ cubeFineSites L N (m := m) s Nc 2 c) →
      torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m) :
    MeasurableSet ({U | (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) ∈ D} ∩
      fluctuationSmallSet L N (n := n) ε₀ Ω m s Nc A₀ A₁ p₀ g c A) := by
  set G : MixedField ι n L N K (truncatedDomains Ω (K - m)) → LevelField ι n L N (m + 1) :=
    fun Φ ↦ if Φ ∈ D then
      (fun b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦
        if torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m then
          domainStepCritical L N (n := n) ε₀ Ω m Φ A b else 1) else 1 with hGdef
  have hT : Continuous (Matrix.specialUnitaryGroup.toUnitary (n := n)) :=
    Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous
  have hM := measurable_mixedData_of_measurable hA (truncatedDomains Ω (K - m))
  have hf (b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) :
      Measurable fun U : LevelField ι n L N K ↦
        ‖Unitary.argSelfAdjoint
          (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N (m + 1) U b A) *
            star (Matrix.specialUnitaryGroup.toUnitary
              (G (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) b)))‖ := by
    have h₁ := hT.measurable.comp
      ((measurable_pi_apply b).comp (measurable_finestAverage_of_measurable (K := K) hA (m + 1)))
    have h₂ := hT.measurable.comp ((measurable_pi_apply b).comp (hcrit.comp hM))
    exact (Matrix.measurable_argSelfAdjoint.comp
      (h₁.mul (continuous_star.measurable.comp h₂))).norm
  have hS : MeasurableSet {U : LevelField ι n L N K |
      ∀ b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
        (b.site ∈ cubeFineSites L N (m := m) s Nc 2 c ∨
          b.site + Pi.single b.dir 1 ∈ cubeFineSites L N (m := m) s Nc 2 c) →
        ‖Unitary.argSelfAdjoint
          (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N (m + 1) U b A) *
            star (Matrix.specialUnitaryGroup.toUnitary
              (G (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) b)))‖ <
          fluctuationThreshold A₀ A₁ p₀ (g (K - (m + 1)))} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hf b) measurable_const
  have e : {U | (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) ∈ D} ∩
      fluctuationSmallSet L N (n := n) ε₀ Ω m s Nc A₀ A₁ p₀ g c A =
      {U | (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) ∈ D} ∩
        {U : LevelField ι n L N K | ∀ b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
          (b.site ∈ cubeFineSites L N (m := m) s Nc 2 c ∨
            b.site + Pi.single b.dir 1 ∈ cubeFineSites L N (m := m) s Nc 2 c) →
          ‖Unitary.argSelfAdjoint
            (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N (m + 1) U b A) *
              star (Matrix.specialUnitaryGroup.toUnitary
                (G (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) b)))‖ <
            fluctuationThreshold A₀ A₁ p₀ (g (K - (m + 1)))} := by
    ext U
    refine and_congr_right fun hU ↦ ?_
    have hU' : (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b' A) ∈ D := hU
    simp only [fluctuationSmallSet, Set.mem_ofPred_eq]
    refine forall_congr' fun b ↦ imp_congr_right fun hb ↦ ?_
    simp only [hGdef, hU', ↓reduceIte, hc b hb]
  rw [e]
  exact (hD.preimage hM).inter hS

/-- **The fluctuation test (3.16) of a cube in the window is Borel on the source's data** at a
general domain sequence (CMP 119 (1988) 243, (3.16), the double-contour average): at the constants
and volumes of `measurable_domainStepCritical_window`, for a cube `c` whose test links lie in the
window, the finest fields whose mixed data have (7) at `ε₁` and which pass the test of `c` form a
Borel set. -/
theorem measurableSet_mixedCurvatureSmall_inter_fluctuationSmallSet [Nonempty ι] [Nonempty n]
    (hL : 2 ≤ L) :
    ∃ ϱ₀ a₀ B₃ : ℝ, 0 < a₀ ∧ 0 < B₃ ∧ ∀ {N K m M : ℕ} [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      m < K → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m →
    ∀ {ε₁ ε₀ : ℝ}, 0 < ε₀ → B₃ * ε₁ ≤ ε₀ → ε₀ ≤ a₀ →
    ∀ (s Nc : ℕ) (A₀ A₁ : ℝ) (p₀ : ℕ) (g : ℕ → ℝ) (c : ι → ZMod Nc),
      (∀ b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
        (b.site ∈ cubeFineSites L N (m := m) s Nc 2 c ∨
          b.site + Pi.single b.dir 1 ∈ cubeFineSites L N (m := m) s Nc 2 c) →
        torusBlockIndex L (towerSize L N m) b.site ∈ domainCoarseSites Ω m) →
      MeasurableSet ({U : LevelField ι n L N K | MixedCurvatureSmall
          (truncatedDomains Ω (K - m)) ε₁
          (fun i b' ↦ mixedData (truncatedDomains Ω (K - m)) U i b')} ∩
        fluctuationSmallSet L N (n := n) ε₀ Ω m s Nc A₀ A₁ p₀ g c) := by
  obtain ⟨ϱ₀, a₀, B₃, ha₀, hB₃, H⟩ := measurable_domainStepCritical_window (ι := ι) (n := n) hL
  exact ⟨ϱ₀, a₀, B₃, ha₀, hB₃, fun hmK hϱ hΩ hN _ _ hε₀ h₁ h₂ s Nc A₀ A₁ p₀ g c hc ↦
    measurableSet_fluctuationSmallSet_of_window _ _ _
      (fun _ ↦ measurable_torusSpecialUnitaryBlockAverageMap)
      (measurableSet_setOf_mixedCurvatureSmall _ _) (H hmK hϱ hΩ hN hε₀ h₁ h₂) s Nc A₀ A₁ p₀ g c hc⟩

end LatticeGauge.LargeField
