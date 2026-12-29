/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureTorusConfiguration
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRealMinimiser
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerCoverNaturality
public import GibbsMeasure.Model.LatticeGauge.LargeField.NestedMinimum

/-!
# Minimising the Wilson action on mixed fibres

The mixed data are continuous even at the boundary of the small plaquette profile.
The radius is independent of the period and tower height. This lets one apply compactness
to a closed part of the fibre without assuming continuity across the logarithm cut.
-/

@[expose] public section

open Filter Topology Matrix.specialUnitaryGroup
open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

/-- Continuity of a function of finitely many special unitaries can be checked in the
exponential chart. The target need not admit coordinates. -/
theorem continuousAt_of_comp_expTracelessPart_mul {Λ n Y : Type*} [Finite Λ] [Fintype n]
    [DecidableEq n] [TopologicalSpace Y] {U : Λ → specialUnitaryGroup n ℂ}
    {f : (Λ → specialUnitaryGroup n ℂ) → Y}
    (h : ContinuousAt (fun x : Λ → tracelessSelfAdjoint n ↦
      f fun l ↦ expTracelessPart (tracelessToSelfAdjoint n (x l)) * U l) 0) :
    ContinuousAt f U := by
  obtain ⟨ch, O, hd, h0, hO, hinv⟩ := exists_localInverse_expTracelessPart_mul U
  have hc : ContinuousAt (fun V : Λ → specialUnitaryGroup n ℂ ↦ fun l ↦ (V l : Matrix n n ℂ)) U :=
    (continuous_pi fun l ↦ continuous_subtype_val.comp (continuous_apply l)).continuousAt
  rw [← h0] at h
  refine ((h.comp hd.continuousAt).comp hc).congr ?_
  filter_upwards [hc.eventually hO] with V hV
  exact congrArg f (hinv V hV)

end Matrix.specialUnitaryGroup

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- At every point of the closed plaquette profile the mixed data are continuous as a
function on the entire field space. No divergence bound or lower bound on the period enters. -/
theorem exists_continuousAt_mixedData (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ U : LevelField ι n L N K,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          a * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω p) ^ 2) →
      ContinuousAt (fun V i b ↦ mixedData Ω V i b) U := by
  obtain ⟨a, ha, H⟩ := exists_analyticAt_mixedData_expTracelessPart_mul (ι := ι) (n := n) hL
  refine ⟨a, ha, ?_⟩
  intro N _ K M ϱ Ω hΩ hϱ U hU
  have h := H N K M ϱ Ω hΩ hϱ U a ha.le le_rfl fun p ↦ by
    simpa only [plaquetteHolonomy_toUnitaryLevelField, Matrix.specialUnitaryGroup.coe_toUnitary]
      using hU p
  refine continuousAt_of_comp_expTracelessPart_mul ?_
  refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun b ↦ ?_
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.2
    (continuousAt_pi.1 (continuousAt_pi.1 h.continuousAt i) b)

/-- The constraint need only be continuous below the action of one competitor.
The resulting minimum compares with the entire fibre in the class. -/
theorem _root_.LatticeGauge.exists_isMinimalConfiguration_of_sublevel
    {C D : Type*} [TopologicalSpace C] [TopologicalSpace D] [T1Space D]
    {S : C → ℝ} {M : C → D} {R : Set C} {V : D} {W : C} (hW : W ∈ R) (hV : M W = V)
    (hc : IsCompact {U ∈ R | S U ≤ S W}) (hs : ContinuousOn S {U ∈ R | S U ≤ S W})
    (hm : ContinuousOn M {U ∈ R | S U ≤ S W}) :
    ∃ U, IsMinimalConfiguration S M R V U := by
  let T := {U ∈ R | S U ≤ S W}
  have hT : IsCompact (T ∩ M ⁻¹' {V}) := by
    have h := (isClosed_singleton (x := V)).preimage hm.domRestrict
    have : CompactSpace T := isCompact_iff_compactSpace.mp hc
    have heq : Subtype.val '' ((T.domRestrict M) ⁻¹' {V}) = T ∩ M ⁻¹' {V} := by
      ext x
      exact ⟨fun ⟨y, hy, e⟩ ↦ e ▸ ⟨y.property, hy⟩, fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    rw [← heq]
    exact h.isCompact.image continuous_subtype_val
  obtain ⟨U, hU, hmin⟩ := hT.exists_isMinOn ⟨W, ⟨hW, le_rfl⟩, hV⟩
    (hs.mono Set.inter_subset_left)
  refine ⟨U, hU.1.1, hU.2, fun U' hU' hV' ↦ ?_⟩
  rcases le_total (S U') (S W) with h | h
  · exact isMinOn_iff.1 hmin U' ⟨⟨hU', h⟩, hV'⟩
  · exact hU.1.2.trans h

/-- Uniform compactness argument for the closed class. At any layer cut the observable on
links and its bounds are arbitrary. Only the plaquette profile controls continuity of the
data. The conclusion minimises over the closure of the class with the exact data imposed. -/
theorem exists_isMinimalConfiguration_closure (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
        LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
        (ε εl : ℕ → ℝ), (∀ j ≤ K, ε j ≤ a) →
      let R := (domainRegularSet (Pi.single · 1) S L ε εl Ω K Set.univ).preimage
        (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
      ∀ (Φ : MixedField ι n L N K Ω) (W : LevelField ι n L N K),
        W ∈ closure R → mixedData Ω W = Φ →
      ∃ U, IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω) (closure R) Φ U := by
  obtain ⟨a, ha, H⟩ := exists_continuousAt_mixedData (ι := ι) (n := n) hL
  refine ⟨a, ha, ?_⟩
  intro N _ K M ϱ Ω hΩ hϱ S ε εl hε R Φ W hW hΦ
  have hc := continuous_domainWilsonAction (ι := ι) (n := n) (L := L) (N := N) (m := K) Set.univ
  refine exists_isMinimalConfiguration_of_sublevel hW hΦ
    (isClosed_closure.inter (isClosed_le hc continuous_const)).isCompact hc.continuousOn ?_
  intro U hU
  refine (H hΩ hϱ U fun p ↦ ?_).continuousWithinAt
  refine closure_minimal (s := R) ?_
    (isClosed_le (continuous_norm_plaquetteHolonomy_sub_one p) continuous_const) hU.1
  intro V hV
  exact (hV.1 p (LatticePlaquette.meets_univ _ _)).le.trans
    (mul_le_mul_of_nonneg_right (hε _ (plaquetteLayer_le _ _ _ _)) (sq_nonneg _))

variable [Nonempty n]

section Energy

variable {N K : ℕ} [NeZero N]

omit [Nonempty n] in
/-- One exact competitor with a pointwise plaquette bound at every cut.
The loss in the preparation is paid once, independently of the depth. -/
theorem exists_norm_plaquetteHolonomy_sub_one_lt_of_mixedCurvatureSmall {M k : ℕ} {ϱ ε : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hroot : Ω 0 = Finset.univ) (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ)
    (hk : k ≤ K) (Φ : MixedField ι n L N K (truncatedDomains Ω k))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω k) ε Φ) :
    ∃ W : LevelField ι n L N K, (fun i b ↦ mixedData (truncatedDomains Ω k) W i b) = Φ ∧
      ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ <
          (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε := by
  obtain ⟨Ψ, htop, hΨ, hstep⟩ := exists_preparedTower hΩ hϱ k hk Φ hΦ
  obtain ⟨W, hW, hp⟩ := (hΨ 0 (Nat.zero_le _)).exists_torusConfiguration
  have hall (j : ℕ) (hj : j ≤ k) :
      (fun i b ↦ mixedData (truncatedDomains Ω j) W i b) = Ψ j := by
    induction j with
    | zero => exact mixedData_truncatedDomains_zero_eq_of_forall_apply_eq hW
    | succ j ih => exact hstep j hj W (ih (Nat.le_of_succ_le hj))
  refine ⟨W, (hall k le_rfl).trans htop, ?_⟩
  intro p
  exact hp p (isMixedPlaquette_truncatedDomains_zero_last (by
    rw [hroot, Finset.coe_univ]
    exact LatticePlaquette.meets_univ _ _))

/-- At every mixed datum, a preparation at depth zero gives a competitor. Its total action
is bounded by the number of finest plaquettes times half the squared preparation bound. -/
theorem exists_levelWilsonAction_le_of_mixedCurvatureSmall {M k : ℕ} {ϱ ε : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hroot : Ω 0 = Finset.univ) (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ)
    (hk : k ≤ K) (Φ : MixedField ι n L N K (truncatedDomains Ω k))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω k) ε Φ) :
    ∃ W : LevelField ι n L N K, (fun i b ↦ mixedData (truncatedDomains Ω k) W i b) = Φ ∧
      levelWilsonAction W ≤ Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) *
        (((1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε) ^ 2 / 2) := by
  obtain ⟨W, hW, hp⟩ :=
    exists_norm_plaquetteHolonomy_sub_one_lt_of_mixedCurvatureSmall hΩ hroot hϱ hk Φ hΦ
  refine ⟨W, hW, ?_⟩
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p _ ↦ (normalizedWilsonEnergy_le_norm_sub_one_sq _).trans ?_
  rw [plaquetteHolonomy_toUnitaryLevelField, Matrix.specialUnitaryGroup.coe_toUnitary]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hp p).le 2) (by norm_num)

/-- A Wilson sublevel bounds every plaquette and its divergence. The two thresholds can
be chosen independently at each layer. -/
theorem mem_domainRegularSet_of_levelWilsonAction {k : ℕ} {δ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ε εl : ℕ → ℝ}
    (hδ : 0 ≤ δ) (hp : ∀ j ≤ k, δ < ε j * levelSpacing L j ^ 2)
    (hl : ∀ j ≤ k, Fintype.card ι * (2 * δ) < εl j * levelSpacing L j ^ 3)
    {U : LevelField ι n L N K} (hU : 2 * Fintype.card n * levelWilsonAction U ≤ δ ^ 2) :
    toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L ε εl Ω k Set.univ := by
  have h (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ :=
    le_of_sq_le_sq ((norm_sub_one_sq_le_normalizedWilsonEnergy _).trans
      ((mul_le_mul_of_nonneg_left (normalizedWilsonEnergy_le_levelWilsonAction U p)
        (by positivity)).trans hU)) hδ
  refine ⟨fun p _ ↦ (h p).trans_lt (hp _ (plaquetteLayer_le _ _ _ _)), fun l _ ↦ ?_⟩
  exact (norm_plaquetteDivergence_le_of_meets _ hδ _ l fun p _ _ ↦ h p).trans_lt
    (hl _ (linkLayer_le _ _ _ _))

end Energy

/-- The sublevel below one low-action competitor gives a global minimiser on the exact
mixed fibre. The minimiser belongs to the strict class and remains minimal, hence critical,
in every larger window. The radius `a` is uniform, the total action condition depends on
the layer count. -/
theorem exists_minimal_critical_of_levelWilsonAction (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ {k : ℕ}, k ≤ K → ∀ {δ b : ℝ}, 0 ≤ δ → b ≤ a →
      δ < b * levelSpacing L k ^ 2 → Fintype.card ι * (2 * δ) < b * levelSpacing L k ^ 3 →
      ∀ (Φ : MixedField ι n L N K (truncatedDomains Ω k)) (W : LevelField ι n L N K),
      mixedData (truncatedDomains Ω k) W = Φ → 2 * Fintype.card n * levelWilsonAction W ≤ δ ^ 2 →
      ∃ U : LevelField ι n L N K,
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData (truncatedDomains Ω k))
          Set.univ Φ U ∧
        ∀ e ≥ b, let R := (domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData (truncatedDomains Ω k))
          R Φ U ∧
        IsCriticalConfiguration (fun (V : LevelField ι n L N K) l ↦ (V l : Matrix n n ℂ))
          (domainWilsonAction Set.univ) (mixedData (truncatedDomains Ω k)) R Φ U := by
  obtain ⟨a, ha, H⟩ := exists_continuousAt_mixedData (ι := ι) (n := n) hL
  refine ⟨a, ha, ?_⟩
  intro N _ K M ϱ Ω hΩ hϱ k hk δ b hδ hb hp hl Φ W hW hS
  have hb₀ : 0 ≤ b := nonneg_of_mul_nonneg_left (hδ.trans hp.le)
    (pow_pos (levelSpacing_pos (NeZero.pos L) k) 2)
  have hc := continuous_domainWilsonAction (ι := ι) (n := n) (L := L) (N := N) (m := K) Set.univ
  have hsub (V : LevelField ι n L N K)
      (hV : domainWilsonAction Set.univ V ≤ domainWilsonAction Set.univ W) :
      toUnitaryLevelField V ∈ domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ b) (fun _ ↦ b)
        (truncatedDomains Ω k) k Set.univ := by
    rw [domainWilsonAction_univ, domainWilsonAction_univ] at hV
    exact mem_domainRegularSet_of_levelWilsonAction hδ
      (fun _ hj ↦ hp.trans_le (antitone_const_mul_levelSpacing_pow NeZero.one_le hb₀ 2 hj))
      (fun _ hj ↦ hl.trans_le (antitone_const_mul_levelSpacing_pow NeZero.one_le hb₀ 3 hj))
      ((mul_le_mul_of_nonneg_left hV (by positivity)).trans hS)
  have hM : ContinuousOn (fun (V : LevelField ι n L N K) i b ↦
      mixedData (truncatedDomains Ω k) V i b)
      {V ∈ Set.univ | domainWilsonAction Set.univ V ≤ domainWilsonAction Set.univ W} := by
    intro V hV
    refine (H (isDomainSequence_truncatedDomains hΩ k) hϱ V fun p ↦ ?_).continuousWithinAt
    have h := hsub V hV.2
    rw [← domainRegularSet_truncatedDomains hk] at h
    exact (h.1 p (LatticePlaquette.meets_univ _ _)).le.trans
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  obtain ⟨U, hU⟩ := exists_isMinimalConfiguration_of_sublevel
    (M := mixedData (truncatedDomains Ω k)) (Set.mem_univ W) hW
    (isClosed_univ.inter (isClosed_le hc continuous_const)).isCompact hc.continuousOn hM
  refine ⟨U, hU, ?_⟩
  intro e he R
  have hmin : IsMinimalConfiguration (domainWilsonAction Set.univ)
      (mixedData (truncatedDomains Ω k)) R Φ U :=
    ⟨domainRegularSet_mono (fun _ ↦ he) (fun _ ↦ he) _ (hsub U (hU.2.2 W trivial hW)),
      hU.2.1, fun V _ hV ↦ hU.2.2 V trivial hV⟩
  obtain ⟨f, hf, heq⟩ := exists_differentiable_domainWilsonAction
    (ι := ι) (n := n) (L := L) (N := N) (m := K) Set.univ
  exact ⟨hmin, hmin.isCriticalConfiguration heq hf.differentiableAt⟩

/-- For fixed period and depth the preparation bound suffices at every cut.
The loss accounts for the number of plaquettes and the smallest link scale. -/
theorem exists_minimal_critical_of_mixedCurvatureSmall_fixed (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {N : ℕ} [NeZero N] (K : ℕ), ∃ B > 0,
      ∀ {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K M ϱ Ω → Ω 0 = Finset.univ →
      (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k ≤ K, ∀ ε : ℝ, 0 < ε → B * ε ≤ a →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε Φ →
      ∃ U : LevelField ι n L N K,
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData (truncatedDomains Ω k))
          Set.univ Φ U ∧
        ∀ e ≥ B * ε, let R := (domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData (truncatedDomains Ω k))
          R Φ U ∧
        IsCriticalConfiguration (fun (V : LevelField ι n L N K) l ↦ (V l : Matrix n n ℂ))
          (domainWilsonAction Set.univ) (mixedData (truncatedDomains Ω k)) R Φ U := by
  obtain ⟨a, ha, H⟩ := exists_minimal_critical_of_levelWilsonAction (ι := ι) (n := n) hL
  refine ⟨a, ha, ?_⟩
  intro N _ K
  let C := 1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
  let m := (Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) : ℝ)
  let D := Real.sqrt (Fintype.card n * m) * C
  have hD : 0 ≤ D := by unfold D C; positivity
  have hs := levelSpacing_pos (NeZero.pos L) K
  let B := max (D / levelSpacing L K ^ 2) (Fintype.card ι * (2 * D) / levelSpacing L K ^ 3) + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  intro M ϱ Ω hΩ hroot hϱ hsep k hk ε hε he Φ hΦ
  obtain ⟨W, hW, hS⟩ :=
    exists_levelWilsonAction_le_of_mixedCurvatureSmall hΩ hroot hϱ hk Φ hΦ
  refine H hΩ hsep hk (mul_nonneg hD hε.le) he ?_ ?_ Φ W hW ?_
  · have h : D / levelSpacing L K ^ 2 < B :=
      (le_max_left _ _).trans_lt (lt_add_one _)
    have h' := (div_lt_iff₀ (pow_pos hs 2)).1 h
    refine lt_of_lt_of_le ?_ (antitone_const_mul_levelSpacing_pow NeZero.one_le
      (mul_pos hB hε).le 2 hk)
    change D * ε < B * ε * levelSpacing L K ^ 2
    rw [mul_right_comm B ε]
    exact mul_lt_mul_of_pos_right h' hε
  · have h : Fintype.card ι * (2 * D) / levelSpacing L K ^ 3 < B :=
      (le_max_right _ _).trans_lt (lt_add_one _)
    have h' := (div_lt_iff₀ (pow_pos hs 3)).1 h
    refine lt_of_lt_of_le ?_ (antitone_const_mul_levelSpacing_pow NeZero.one_le
      (mul_pos hB hε).le 3 hk)
    calc
      _ = Fintype.card ι * (2 * D) * ε := by ring
      _ < B * levelSpacing L K ^ 3 * ε := mul_lt_mul_of_pos_right h' hε
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
    change 2 * (Fintype.card n : ℝ) * (m * ((C * ε) ^ 2 / 2)) ≤ (D * ε) ^ 2
    have hm : 0 ≤ (Fintype.card n : ℝ) * m := by unfold m; positivity
    unfold D
    rw [mul_pow (Real.sqrt _ * C), mul_pow (Real.sqrt _), Real.sq_sqrt hm]
    exact le_of_eq (by ring)

open Abelian in
/-- For a fixed finest torus on the cover, small mixed curvature downstairs gives a
global minimum on the pulled-back fibre, minimal and critical in every window above
`B * ε`. The bound `a` precedes all periods and depths. The loss `B` depends on the finest
cover and depth, but is common to all its divisors, domain sequences and cuts. -/
theorem exists_minimal_critical_pullbackMixedField (hL : 2 ≤ L) :
    ∃ a > 0, ∀ {P : ℕ} [NeZero P] (K : ℕ), ∃ B > 0,
      ∀ {N : ℕ} [NeZero N] {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
        (hNP : N ∣ P) (hΩ : IsDomainSequence L N K M ϱ Ω), Ω 0 = Finset.univ →
      (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k ≤ K, ∀ ε : ℝ, 0 < ε → B * ε ≤ a →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε Φ →
      let Ω' := fun j ↦ Finset.univ.filter
        (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · ∈ truncatedDomains Ω k j)
      let Ψ := pullbackMixedField hNP (isDomainSequence_truncatedDomains hΩ k) Φ
      ∃ U : LevelField ι n L P K,
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω') Set.univ Ψ U ∧
        ∀ e ≥ B * ε, let R := (domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          Ω' k Set.univ).preimage toUnitaryLevelField
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U ∧
        IsCriticalConfiguration (fun (V : LevelField ι n L P K) l ↦ (V l : Matrix n n ℂ))
          (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U := by
  obtain ⟨a, ha, H⟩ := exists_minimal_critical_of_mixedCurvatureSmall_fixed (ι := ι) (n := n) hL
  refine ⟨a, ha, ?_⟩
  intro P _ K
  obtain ⟨B, hB, H⟩ := H (N := P) K
  refine ⟨B, hB, ?_⟩
  intro N _ M ϱ Ω hNP hΩ hroot hϱ hsep k hk ε hε he Φ hΦ Ω' Ψ
  have hX := hΩ.filter_torusReduce hNP
  have hr : Finset.univ.filter
      (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω 0) = Finset.univ := by
    simp [hroot]
  have hΨ : MixedCurvatureSmall Ω' ε Ψ :=
    (mixedCurvatureSmall_pullbackMixedField_iff hNP
      (isDomainSequence_truncatedDomains hΩ k) ε Φ).2 hΦ
  have hmin := H hX hr hϱ hsep k hk ε hε he
  rw [truncatedDomains_filter_torusReduce hNP] at hmin
  exact hmin Ψ hΨ

end LatticeGauge.LargeField
