/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverFlat
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverLiftProfile
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitTorusConfigurationZero

/-!
# Descent on mixed fibres

Minimise on the closure of the exact fibre in a fixed outer window. Strict descent
outside a smaller window gives attainment there. A nonzero first variation against
each inequivalent competitor of no larger action then excludes other critical orbits.

The preparation uses the same curvature loss at **every** intermediate cut.
Only one enlargement by the link scale is needed in the smallness condition.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- Only boundary points or points outside the desired set need admit a strict improvement.
The constraint need not extend continuously to the boundary. -/
theorem exists_isMinimalConfiguration_of_descent {C D : Type*} [TopologicalSpace C]
    {S : C → ℝ} {M : C → D} {R T : Set C} {V : D}
    (hT : T ⊆ R) (hne : {U ∈ R | M U = V}.Nonempty)
    (hc : IsCompact (closure {U ∈ R | M U = V}))
    (hs : ContinuousOn S (closure {U ∈ R | M U = V}))
    (hd : ∀ U ∈ closure {U ∈ R | M U = V}, (U ∈ T ∧ M U = V) ∨
      ∃ W ∈ R, M W = V ∧ S W < S U) :
    ∃ U ∈ T, IsMinimalConfiguration S M R V U := by
  obtain ⟨U, hu, hm⟩ := hc.exists_isMinOn hne.closure hs
  rcases hd U hu with ⟨ht, hv⟩ | ⟨W, hw, hv, hl⟩
  · exact ⟨U, ht, hT ht, hv, fun W hw he ↦ hm (subset_closure ⟨hw, he⟩)⟩
  · exact (hl.not_ge (hm (subset_closure ⟨hw, hv⟩))).elim

/-- A nonstationary field admits a curve in the actual fibre with nonzero first variation. -/
theorem exists_hasDerivAt_of_not_isCriticalConfiguration {C D E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {j : C → E} {S : C → ℝ} {M : C → D}
    {R : Set C} {V : D} {U : C} {F : E → ℝ} (hF : ∀ W, S W = F (j W))
    (hf : DifferentiableAt ℝ F (j U)) (hu : U ∈ R) (hv : M U = V)
    (hn : ¬ IsCriticalConfiguration j S M R V U) :
    ∃ γ : ℝ → C, γ 0 = U ∧ (∀ᶠ t in 𝓝 0, γ t ∈ R ∧ M (γ t) = V) ∧
      DifferentiableAt ℝ (fun t ↦ j (γ t)) 0 ∧
      ∃ d ≠ (0 : ℝ), HasDerivAt (fun t ↦ S (γ t)) d 0 := by
  by_contra h
  apply hn
  refine ⟨hu, hv, fun γ hγ he hd ↦ ?_⟩
  have hc : DifferentiableAt ℝ (fun t ↦ S (γ t)) 0 := by
    simp only [hF]
    rw [← hγ] at hf
    exact hf.comp 0 hd
  have hz : deriv (fun t ↦ S (γ t)) 0 = 0 := by
    by_contra hne
    exact h ⟨γ, hγ, he, hd, _, hne, hc.hasDerivAt⟩
  simpa only [hz] using hc.hasDerivAt

end LatticeGauge

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]
local notation "X" => ι → ZMod (towerSize L N K)
local notation "J" => (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
local notation "𝒜" => (domainWilsonAction (L := L) (N := N) (m := K)
  (ι := ι) (n := n) Set.univ)
local notation "T" => gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))

/-- The two descent tests are local to one cut. The first is only used on a
nonempty fibre. The second compares an arbitrary competitor with one in the
smaller class. The same field minimises in every intermediate window. -/
theorem exists_minimal_critical_unique_of_descent
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (X)} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {a B : ℝ} (hB : 1 ≤ B)
    (hd : 4 * (Fintype.card ι : ℝ) ≤ B) :
    let R : ℕ → ℝ → Set (LevelField ι n L N K) := fun k e ↦
      (domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ)
        (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e) Ω k Set.univ).preimage toUnitaryLevelField
    (∀ k ≤ K, ∀ e : ℝ, 0 < e → B * e ≤ a →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) e Φ →
      let F := fun (W : LevelField ι n L N K) i b ↦ mixedData (truncatedDomains Ω k) W i b
      (∀ U ∈ closure {W ∈ R k a | F W = Φ}, (U ∈ R k (B * e) ∧ F U = Φ) ∨
        ∃ W ∈ R k a, F W = Φ ∧ 𝒜 W < 𝒜 U) ∧
      ∀ U ∈ R k a, F U = Φ → ∀ V ∈ R k (B * e), F V = Φ → 𝒜 V ≤ 𝒜 U →
        (¬ ∃ u : (X) → Matrix.specialUnitaryGroup n ℂ,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
            u (towerLift L N K i z) = 1) ∧ U = T u V) →
        ∃ γ : ℝ → LevelField ι n L N K, γ 0 = U ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ R k a ∧ F (γ t) = Φ) ∧
          DifferentiableAt ℝ (fun t ↦ J (γ t)) 0 ∧
          ∃ d ≠ (0 : ℝ), HasDerivAt (fun t ↦ 𝒜 (γ t)) d 0) →
    ∀ k ≤ K, ∀ ε : ℝ, 0 < ε →
      (L : ℝ) ^ 3 * (B * ((1 + 4 * (1 + Real.pi) *
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε)) ≤ a →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε Φ →
      ∃ U : LevelField ι n L N K, ∀ e, B * ε ≤ e → e ≤ a →
        IsMinimalConfiguration 𝒜 (mixedData (truncatedDomains Ω k)) (R k e) Φ U ∧
        IsCriticalConfiguration J 𝒜 (mixedData (truncatedDomains Ω k)) (R k e) Φ U ∧
        ∀ V, IsCriticalConfiguration J 𝒜 (mixedData (truncatedDomains Ω k)) (R k e) Φ V →
          ∃ u : (X) → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
              u (towerLift L N K i z) = 1) ∧ V = T u U := by
  intro R h k hk ε hε he Φ hΦ
  let C := 1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hec := le_mul_of_one_le_left hε.le hc
  have hpos : 0 < C * ε := hε.trans_le hec
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hb : B * (C * ε) ≤ a := (le_mul_of_one_le_left (mul_pos hB' hpos).le
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ L from NeZero.one_le) : (1 : ℝ) ≤ L)
      (n := 3))).trans he
  have ha := (mul_le_mul_of_nonneg_left hec hB'.le).trans hb
  have hmono (r : ℕ) {x y : ℝ} (hxy : x ≤ y) : R r x ⊆ R r y :=
    Set.preimage_mono (domainRegularSet_mono (fun _ ↦ hxy) (fun _ ↦ hxy) _)
  have H (r : ℕ) (hr : r ≤ K) (e : ℝ) (hp : 0 < e) (he : B * e ≤ a)
      (Ψ : MixedField ι n L N K (truncatedDomains Ω r))
      (hs : MixedCurvatureSmall (truncatedDomains Ω r) e Ψ)
      (hne : {W ∈ R r a | mixedData (truncatedDomains Ω r) W = Ψ}.Nonempty) :=
    exists_isMinimalConfiguration_of_descent (hmono r he) hne isClosed_closure.isCompact
      (continuous_domainWilsonAction Set.univ).continuousOn (h r hr e hp he Ψ hs).1
  obtain ⟨Ψ, htop, hΨ, hstep⟩ := exists_preparedTower hΩ hϱ k hk Φ hΦ
  have hex : ∀ r ≤ k, {W ∈ R r a | mixedData (truncatedDomains Ω r) W = Ψ r}.Nonempty := by
    intro r
    induction r with
    | zero =>
      intro _
      obtain ⟨W, hw, hw'⟩ := exists_mem_preimage_domainRegularSet_zero
        (S := plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun W l δ hδ hW ↦ (norm_plaquetteDivergence_le_of_meets _ hδ W l hW).trans (by
          have : (0 : ℝ) ≤ Fintype.card ι * δ := mul_nonneg (Nat.cast_nonneg _) hδ
          linarith)) Set.univ hpos hB hd (Ψ 0) (hΨ 0 (Nat.zero_le _))
      exact ⟨W, hmono 0 hb hw, hw'⟩
    | succ r ih =>
      intro hr
      have hr' := Nat.le_of_succ_le hr
      obtain ⟨W, hw, hm⟩ := H r (hr'.trans hk) _ hpos hb _ (hΨ r hr') (ih hr')
      exact ⟨W, hmono _ he (Set.preimage_mono (domainRegularSet_const_subset_succ
        NeZero.one_le (mul_pos hB' hpos).le (hΩ.antitone r (hr.trans hk)) _) hw),
        hstep r hr W hm.2.1⟩
  have hne := hex k le_rfl
  rw [htop] at hne
  obtain ⟨U, hu, hm⟩ := H k hk ε hε ha Φ hΦ hne
  obtain ⟨f, hf, heq⟩ := exists_differentiable_domainWilsonAction
    (ι := ι) (n := n) (L := L) (N := N) (m := K) Set.univ
  refine ⟨U, fun e he₁ he₀ ↦ ?_⟩
  have hmin : IsMinimalConfiguration 𝒜 (mixedData (truncatedDomains Ω k)) (R k e) Φ U :=
    ⟨hmono _ he₁ hu, hm.2.1, fun V hv ↦ hm.2.2 V (hmono _ he₀ hv)⟩
  refine ⟨hmin, hmin.isCriticalConfiguration heq hf.differentiableAt, fun V hv ↦ ?_⟩
  by_contra hn
  have hv' := hmono _ he₀ hv.1
  obtain ⟨γ, hγ, hg, hj, d, hne, hd⟩ :=
    (h k hk ε hε ha Φ hΦ).2 V hv' hv.2.1 U hu hm.2.1 (hm.2.2 V hv' hv.2.1) hn
  have hv₀ : toUnitaryLevelField V ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
      (fun _ ↦ e) (fun _ ↦ e) Ω k Set.univ := hv.1
  have hc := (isCriticalConfiguration_iff_of_mem_domainRegularSet (U := V)
    (continuous_plaquetteDivergence (Pi.single · 1) 1) hv₀).mp hv
  exact hne (hd.unique (hc.2.2 γ hγ (hg.mono fun _ ht ↦ ⟨trivial, ht.2⟩) hj))

end LatticeGauge.LargeField

namespace LatticeGauge.LargeField

open Abelian

/-- For sufficiently small plaquette bounds, limits in an exact mixed fibre
retain their data, uniformly in the torus, depth and cut. The link observable
and its bounds play no role. -/
theorem exists_mixedData_eq_of_mem_closure {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ {k : ℕ}, k ≤ K →
      let E := LatticeLink (ι → ZMod (towerSize L N K)) ι
      ∀ (S : (E → unitary (Matrix n n ℂ)) → E → Matrix n n ℂ) (ε εl : ℕ → ℝ),
      (∀ p, ε (plaquetteLayer (Pi.single · 1) k Ω p) ≤ c) →
      let R := (domainRegularSet (Pi.single · 1) S L ε εl Ω k Set.univ).preimage
        (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
      let F := fun (W : LevelField ι n L N K) i b ↦ mixedData (truncatedDomains Ω k) W i b
      ∀ Φ, ∀ U ∈ closure {W ∈ R | F W = Φ}, F U = Φ := by
  obtain ⟨c, hc, H⟩ := exists_continuousAt_mixedData (ι := ι) (n := n) hL
  refine ⟨c, hc, ?_⟩
  intro N _ K M ϱ Ω hΩ hϱ k hk E S ε εl hε R F Φ U hu
  have hcont : ContinuousAt F U := by
    refine H (isDomainSequence_truncatedDomains hΩ k) hϱ U fun p ↦ ?_
    refine closure_minimal ?_
      (isClosed_le (continuous_norm_plaquetteHolonomy_sub_one p) continuous_const) hu
    intro Z hz
    have hp : plaquetteLayer (Pi.single · 1) K (truncatedDomains Ω k) p =
        plaquetteLayer (Pi.single · 1) k Ω p := by
      simp only [plaquetteLayer, layer_truncatedDomains hk, layer_truncatedDomains_self]
    have hz' := hz.1.1 p (LatticePlaquette.meets_univ _ _)
    rw [hp]
    exact hz'.le.trans (mul_le_mul_of_nonneg_right (hε p) (sq_nonneg _))
  have hsub : F '' {Z ∈ R | F Z = Φ} ⊆ {Φ} := by
    rintro _ ⟨Z, hz, rfl⟩
    exact hz.2
  exact closure_minimal hsub isClosed_singleton (mem_closure_image hcont hu)

section Energy

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L : ℕ} [NeZero L]

local notation "R" => (fun {N : ℕ} [NeZero N] {K : ℕ}
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) (e : ℝ) ↦
  Set.preimage (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
    (domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ)
      (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e) Ω k Set.univ))

/-- A single low-action trial field suffices for the first descent test. Its
admissibility follows from its action, even if the data are curved. -/
theorem exists_descent_of_levelWilsonAction (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ {k : ℕ}, k ≤ K →
      ∀ {a b δ : ℝ}, a ≤ c → 0 ≤ δ →
      δ < b * levelSpacing L k ^ 2 → Fintype.card ι * (2 * δ) < b * levelSpacing L k ^ 3 →
      let F := fun (W : LevelField ι n L N K) i x ↦ mixedData (truncatedDomains Ω k) W i x
      ∀ Φ, ∀ W, F W = Φ → 2 * Fintype.card n * levelWilsonAction W ≤ δ ^ 2 →
      ∀ U ∈ closure {V ∈ R Ω k a | F V = Φ}, F U = Φ ∧
        (U ∈ R Ω k b ∨ (W ∈ R Ω k b ∧ F W = Φ ∧ domainWilsonAction Set.univ W <
          domainWilsonAction Set.univ U)) := by
  obtain ⟨c, hc, H⟩ := exists_mixedData_eq_of_mem_closure (ι := ι) (n := n) hL
  refine ⟨c, hc, ?_⟩
  intro N _ K M ϱ Ω hΩ hϱ k hk a b δ ha hδ hp hl F Φ W hW hw U hu
  refine ⟨H hΩ hϱ hk (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
    (fun _ ↦ a) (fun _ ↦ a) (fun _ ↦ ha) Φ U hu, ?_⟩
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left (hδ.trans hp.le)
    (pow_pos (levelSpacing_pos (NeZero.pos L) k) 2)
  have h (V : LevelField ι n L N K) (hv : levelWilsonAction V ≤ levelWilsonAction W) :
      V ∈ R Ω k b :=
    mem_domainRegularSet_of_levelWilsonAction hδ
      (fun _ hj ↦ hp.trans_le (antitone_const_mul_levelSpacing_pow NeZero.one_le hb 2 hj))
      (fun _ hj ↦ hl.trans_le (antitone_const_mul_levelSpacing_pow NeZero.one_le hb 3 hj))
      ((mul_le_mul_of_nonneg_left hv (by positivity)).trans hw)
  rw [domainWilsonAction_univ, domainWilsonAction_univ]
  exact (le_or_gt (levelWilsonAction U) (levelWilsonAction W)).imp (h U) fun ht ↦
    ⟨h W le_rfl, hW, ht⟩

/-- For flat data the first test holds at every positive inner radius. The
number of plaquettes occurs only in a bound tending to zero. -/
theorem exists_descent_of_flat (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      Ω 0 = univ → (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ {k : ℕ}, k ≤ K → ∀ {a b : ℝ}, 0 < b → a ≤ c →
      let F := fun (W : LevelField ι n L N K) i x ↦ mixedData (truncatedDomains Ω k) W i x
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      (∀ i p, IsMixedPlaquette (truncatedDomains Ω k) i p →
        mixedHolonomy (truncatedDomains Ω k) Φ i p = 1) →
      ∀ U ∈ closure {V ∈ R Ω k a | F V = Φ}, F U = Φ ∧
        (U ∈ R Ω k b ∨ ∃ W ∈ R Ω k b, F W = Φ ∧ domainWilsonAction Set.univ W <
          domainWilsonAction Set.univ U) := by
  obtain ⟨c, hc, H⟩ := exists_descent_of_levelWilsonAction (ι := ι) (n := n) hL
  refine ⟨c, hc, ?_⟩
  intro N _ K M ϱ Ω hΩ hroot hϱ hsep k hk a b hb ha F Φ hΦ U hu
  have ht := levelSpacing_pos (NeZero.pos L) k
  have hl : Tendsto (fun δ : ℝ ↦ (Fintype.card ι : ℝ) * (2 * δ)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun δ : ℝ ↦ (Fintype.card ι : ℝ) * (2 * δ)) := by fun_prop
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < b * levelSpacing L k ^ 2 ∧
      (Fintype.card ι : ℝ) * (2 * δ) < b * levelSpacing L k ^ 3 :=
    eventually_mem_nhdsWithin.and (((gt_mem_nhds (mul_pos hb (pow_pos ht 2)) :
      ∀ᶠ δ in 𝓝 (0 : ℝ), δ < _).filter_mono nhdsWithin_le_nhds).and
        (hl.eventually (gt_mem_nhds (mul_pos hb (pow_pos ht 3)))))
  obtain ⟨δ, hδ, hp, hq⟩ := hsmall.exists
  let m := (Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) : ℝ)
  let C := 1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
  have hlim : Tendsto (fun e : ℝ ↦ 2 * Fintype.card n * (m * ((C * e) ^ 2 / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun e : ℝ ↦ 2 * Fintype.card n * (m * ((C * e) ^ 2 / 2))) := by
      fun_prop
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨ε, hε, he⟩ := (eventually_mem_nhdsWithin.and
    (hlim.eventually (gt_mem_nhds (pow_pos hδ 2)))).exists
  obtain ⟨W, hw, hw'⟩ := exists_levelWilsonAction_le_of_mixedCurvatureSmall
    (ε := ε) hΩ hroot hϱ hk Φ fun i p hp ↦ by
      rw [hΦ i p hp]
      simpa using (show 0 < ε from hε)
  obtain ⟨hf, hs⟩ := H hΩ hsep hk ha hδ.le hp hq Φ W hw
    ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans he.le) U hu
  exact ⟨hf, hs.imp_right fun h ↦ ⟨W, h⟩⟩

end Energy

/-- Fix the direction type and structure group. Two descent tests at positive cuts
on unit-block sequences suffice for one window over all periods, covers and depths.
Preparation and the change of link scale each enter the data threshold once. -/
theorem exists_minimal_critical_unique_pullbackMixedField_of_descent
    (ι n : Type*) [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
    (L : ℕ) [NeZero L]
    (h : ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧ 4 * (Fintype.card ι : ℝ) ≤ B ∧
      (2 ≤ Fintype.card ι →
      ∀ {N : ℕ} [NeZero N] {K : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K 1 ϱ Ω → Ω 0 = univ →
      (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k ≤ K, 0 < k → ∀ e : ℝ, 0 < e → B * e ≤ a →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) e Φ →
      let F := fun (W : LevelField ι n L N K) i b ↦ mixedData (truncatedDomains Ω k) W i b
      let S := domainWilsonAction (L := L) (N := N) (m := K) (ι := ι) (n := n) Set.univ
      let R := fun x ↦ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ x) (fun _ ↦ x)
        Ω k Set.univ).preimage
          (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
      (∀ U ∈ closure {W ∈ R a | F W = Φ}, (U ∈ R (B * e) ∧ F U = Φ) ∨
        ∃ W ∈ R a, F W = Φ ∧ S W < S U) ∧
      ∀ U ∈ R a, F U = Φ → ∀ V ∈ R (B * e), F V = Φ → S V ≤ S U →
        (¬ ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
          (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
            u (towerLift L N K i z) = 1) ∧
          U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) →
        ∃ γ : ℝ → LevelField ι n L N K, γ 0 = U ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ R a ∧ F (γ t) = Φ) ∧
          DifferentiableAt ℝ (fun t l ↦ (γ t l : Matrix n n ℂ)) 0 ∧
          ∃ δ ≠ (0 : ℝ), HasDerivAt (fun t ↦ S (γ t)) δ 0)) :
    ∃ a₀ a₁ B₃ : ℝ, 0 < a₀ ∧ 0 < a₁ ∧ 0 < B₃ ∧ B₃ * a₁ ≤ a₀ ∧
      ∀ {N P : ℕ} [NeZero N] [NeZero P] {K M : ℕ} {ϱ : ℝ}
        {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
        (hNP : N ∣ P) (hΩ : IsDomainSequence L N K M ϱ Ω), Ω 0 = univ →
      (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ k ≤ K, ∀ ε : ℝ, 0 < ε → ε ≤ a₁ →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε Φ →
      let Ω' := fun j ↦ univ.filter
        (torusReduce ι (towerSize_dvd_towerSize (L := L) hNP K) · ∈ truncatedDomains Ω k j)
      let Ψ := pullbackMixedField hNP (isDomainSequence_truncatedDomains hΩ k) Φ
      ∃ U : LevelField ι n L P K, ∀ e, B₃ * ε ≤ e → e ≤ a₀ →
        let R := (domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          Ω' k Set.univ).preimage toUnitaryLevelField
        let J := fun (W : LevelField ι n L P K) l ↦ (W l : Matrix n n ℂ)
        IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U ∧
        IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω') R Ψ U ∧
        ∀ V, IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω') R Ψ V →
          ∃ u : (ι → ZMod (towerSize L P K)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L P K Ω' i, u (towerLift L P K i z) = 1) ∧
            V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  obtain ⟨a, B, ha, hB, hd, H⟩ := h
  have hb : 0 < B := zero_lt_one.trans_le hB
  let C := 1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
  have hc : 0 < C := by unfold C; positivity
  let D := (L : ℝ) ^ 3 * (B * C)
  have hD : 0 < D := mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) 3) (mul_pos hb hc)
  refine ⟨a, min (a / B) (a / D), B, ha, lt_min (div_pos ha hb) (div_pos ha hD), hb,
    (mul_comm _ _).trans_le ((le_div_iff₀ hb).mp (min_le_left _ _)), ?_⟩
  intro N P _ _ K M ϱ Ω hNP hΩ hr hϱ hs k hk ε hε he Φ hΦ Ω' Ψ
  by_cases hdim : 2 ≤ Fintype.card ι
  case neg =>
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨U, hu, hf⟩ :=
      exists_minimal_critical_unique_pullbackMixedField_of_subsingleton hNP hΩ hr hϱ hk Φ
    refine ⟨U, fun e he' _ ↦ ?_⟩
    have hw := hu k e ((mul_pos hb hε).trans_le he')
    exact ⟨hw.1, hw.2, fun V hv ↦ hf V hv.2.1⟩
  have hX := hΩ.filter_torusReduce hNP
  have hr' : univ.filter
      (torusReduce ι (towerSize_dvd_towerSize hNP K) · ∈ Ω 0) = univ := by simp [hr]
  have hsmall : (L : ℝ) ^ 3 * (B * (C * ε)) ≤ a := by
    rw [← mul_assoc B, ← mul_assoc, mul_comm _ ε]
    exact (le_div_iff₀ hD).mp (le_min_iff.mp he).2
  have hmin := exists_minimal_critical_unique_of_descent (n := n) (a := a) hX hϱ hB hd
    (by
      intro j hj
      rcases j with _ | j
      · intro t ht _ V hV F
        -- At cut zero the mixed datum fixes every link.
        obtain ⟨W, hw, hwV⟩ := exists_mem_preimage_domainRegularSet_zero
          (S := plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
          (fun W l δ hδ hW ↦ (norm_plaquetteDivergence_le_of_meets _ hδ W l hW).trans (by
            have : (0 : ℝ) ≤ Fintype.card ι * δ := mul_nonneg (Nat.cast_nonneg _) hδ
            linarith)) Set.univ ht hB hd V hV
        have hsingle (Z : LevelField ι n L P K) (hz : F Z = V) : Z = W := by
          funext l
          exact apply_eq_of_mixedData_truncatedDomains_zero_eq (hz.trans hwV.symm)
            (Or.inl (by simp [hr']))
        constructor
        · intro U hu
          have heq : U ∈ ({W} : Set _) :=
            closure_minimal (by exact fun Z hz ↦ hsingle Z hz.2) isClosed_singleton hu
          have : U = W := heq
          rw [this]
          exact Or.inl ⟨hw, hwV⟩
        · intro U _ hu Z _ hz _ hn
          exact (hn ⟨1, fun _ _ _ _ ↦ rfl, by
            rw [gaugeTransform_one, hsingle U hu, hsingle Z hz]⟩).elim
      · exact H hdim hX hr' hϱ hs (j + 1) hj (Nat.succ_pos _)) k hk ε hε hsmall
  rw [truncatedDomains_filter_torusReduce hNP] at hmin
  obtain ⟨U, hu⟩ := hmin Ψ ((mixedCurvatureSmall_pullbackMixedField_iff hNP
    (isDomainSequence_truncatedDomains hΩ k) ε Φ).2 hΦ)
  refine ⟨U, fun e he₁ he₀ ↦ ?_⟩
  have hw := hu e he₁ he₀
  dsimp only [Ω'] at hw ⊢
  simp only [← truncatedDomains_filter_torusReduce hNP, domainRegularSet_truncatedDomains_self]
    at hw ⊢
  exact hw

end LatticeGauge.LargeField
