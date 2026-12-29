/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanSetOfFlat
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRealMinimiserOf

/-!
# The literal reading of (iv) and the flat witness for a family of one-step maps

T. Bałaban, CMP 109 (1987) 249, (iv), p. 262, with the averaging operation a variable (the
`Continuation` and `Literal` sections of `BalabanDomains` and `BalabanParameters.isAdmissibleAt_one`
are the case of the double-contour average (0.4); coordinator ruling of 2026-11-15 on BAL-AVG,
item 3). The first three proofs read no average: they hold for **every** family `A` of one-step
maps. The flat witness of the domains reads the maps through DATA-X only, which holds for every
two-block-local family (`one_mem_balabanSetOf_of_twoBlock`).

* `IsAxialContinuationOf.eqOn_domainLinks`: two axial continuations of the maps `A` agree on the
  links read by the action, if the real axial minimiser of `A` is unique (every `A`).
* `balabanSetOf_eq_balabanSetWith`: with Bałaban's functions `Φ` (axial continuations of `A`) and
  a unique real axial minimiser of `A`, the every-continuation reading `balabanSetOf … A` is the
  literal reading `balabanSetWith Φ` (which has no map argument: `Φ` replaces the maps; every `A`).
* `isAxialContinuationOf_one_of_empty`: the witness of these hypotheses on the empty set (every
  `A`).
* `BalabanParameters.flatPair_mem_analyticityDomainsOf`,
  `BalabanParameters.isAdmissibleAt_analyticityDomainsOf_one`: the flat pair lies in Bałaban's
  domains of every two-block-local family `T`, at every level (the conclusion of CMP 109 p. 262
  at the flat field); at (0.4), at [CA]'s extended block average and at the Lie mean (the
  `example`s).
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-! ### The axial continuations of a family of one-step maps -/

section Continuation

/-- **Two axial continuations of the one-step maps `A` agree on the links read by the action**
(the identity theorem from the real points,
`AnalyticOnNhd.eqOn_of_preconnected_of_eventually_ofReal`, through the coordinates
`realFormPiEquiv`), if the real axial minimiser of `A` is unique on
`domainLinks Ω₀` along an open preconnected tube through `0`; for every family `A`. At the
double-contour average (0.4) it is `IsAxialContinuation.eqOn_domainLinks` (the `rfl` bridges). -/
theorem IsAxialContinuationOf.eqOn_domainLinks {ε₀ ξ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n)}
    {F F' : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n) (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hT0 : 0 ∈ T) (huniq : HasUniqueAxialMinimiserOf ε₀ ξ Ω U T A)
    (hF : IsAxialContinuationOf ε₀ ξ Ω U T F A) (hF' : IsAxialContinuationOf ε₀ ξ Ω U T F' A) :
    ∀ B ∈ T, ∀ l ∈ domainLinks (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))),
      F B l = F' B l := by
  have hreal : ∀ B ∈ T, (∀ l, (B l : Matrix n n ℂ) ∈ (tracelessSubmodule n).realForm) →
      ∀ l ∈ domainLinks (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))),
        (F B l : Matrix n n ℂ) = (F' B l : Matrix n n ℂ) := by
    intro B hB hBr l hl
    obtain ⟨V, hV⟩ := exists_levelField_twistedField (ξ := ξ) hU hBr
    obtain ⟨W, hW, hFW⟩ := hF.2 B hB hBr V fun l _ ↦ hV l
    obtain ⟨W', hW', hFW'⟩ := hF'.2 B hB hBr V fun l _ ↦ hV l
    rw [hFW l hl, hFW' l hl, huniq B hB hBr V (fun l _ ↦ hV l) W W' hW hW' l hl]
  intro B hB l hl
  let E := Submodule.realFormPiEquiv (fun _ hx ↦ star_mem_tracelessSubmodule hx)
    (Module.finBasis ℝ (tracelessSubmodule n).realForm)
    (LatticeLink (ι → ZMod (towerSize L N K)) ι)
  have hEc : Continuous E.symm := E.symm.toLinearMap.continuous_of_finiteDimensional
  have hEc' : Continuous E := E.toLinearMap.continuous_of_finiteDimensional
  have hS : IsOpen (E.symm ⁻¹' T) := hTo.preimage hEc
  have hSc : IsPreconnected (E.symm ⁻¹' T) := by
    have h : E.symm ⁻¹' T = E '' T := (E.image_eq_preimage_symm T).symm
    rw [h]
    exact hTc.image _ hEc'.continuousOn
  have han (G : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
      (hG : AnalyticOnNhd ℂ (fun B l ↦ (G B l : Matrix n n ℂ)) T) :
      AnalyticOnNhd ℂ (fun z ↦ (G (E.symm z) l : Matrix n n ℂ)) (E.symm ⁻¹' T) := by
    intro z hz
    have h1 : AnalyticAt ℂ (fun B ↦ (G B l : Matrix n n ℂ)) (E.symm z) :=
      ((ContinuousLinearMap.proj l : (LatticeLink (ι → ZMod (towerSize L N K)) ι →
        Matrix n n ℂ) →L[ℂ] Matrix n n ℂ).analyticAt _).comp (hG _ hz)
    exact h1.comp ((LinearEquiv.toContinuousLinearEquiv E.symm).toContinuousLinearMap.analyticAt z)
  have hz (k : ℕ) : Complex.ofRealPi (0 : Fin k → ℝ) = 0 := funext fun _ ↦ Complex.ofReal_zero
  have h0 : Complex.ofRealPi (0 : Fin _ → ℝ) ∈ E.symm ⁻¹' T := by
    rw [Set.mem_preimage, hz, map_zero]
    exact hT0
  have hev : ∀ᶠ y in 𝓝 (0 : Fin _ → ℝ), (F (E.symm (Complex.ofRealPi y)) l : Matrix n n ℂ) =
      (F' (E.symm (Complex.ofRealPi y)) l : Matrix n n ℂ) := by
    have hcont : Continuous fun y : Fin _ → ℝ ↦ E.symm (Complex.ofRealPi y) :=
      hEc.comp (continuous_pi fun k ↦ Complex.continuous_ofReal.comp (continuous_apply k))
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hTo.mem_nhds h0)] with y hy
    exact hreal _ hy (fun l' ↦ Submodule.coe_realFormPiEquiv_symm_ofRealPi_mem _ _ _ y l') l hl
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventually_ofReal (han F hF.1) (han F' hF'.1)
    hSc hS h0 hev (show E B ∈ E.symm ⁻¹' T by simpa using hB)
  simp only [LinearEquiv.symm_apply_apply] at hEq
  exact Units.ext hEq

/-- At the double-contour average (0.4), `IsAxialContinuationOf.eqOn_domainLinks` is
`IsAxialContinuation.eqOn_domainLinks` (the `rfl` bridges). -/
example {ε₀ ξ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n)}
    {F F' : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n) (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hT0 : 0 ∈ T) (huniq : HasUniqueAxialMinimiser ε₀ ξ Ω U T)
    (hF : IsAxialContinuation ε₀ ξ Ω U T F) (hF' : IsAxialContinuation ε₀ ξ Ω U T F') :
    ∀ B ∈ T, ∀ l ∈ domainLinks (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))),
      F B l = F' B l :=
  IsAxialContinuationOf.eqOn_domainLinks (A := fun j (U : LevelField ι n L N (j + 1)) ↦
    torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) hU hTo hTc hT0 huniq hF hF'

end Continuation

/-! ### The literal reading of (iv) for a family of one-step maps -/

section Literal

/-- **The literal reading of the tower condition (iv) of the maps `A`**: with Bałaban's functions —
a family `Φ m U` of axial continuations of `A` along the twist tubes — and the localised CMP 102b
Theorem 1 for `A` (a unique real axial minimiser of `A` on `domainLinks`, HT-C) at the
decompositions of (i)–(iii), the every-continuation / every-minimiser reading `balabanSetOf … A` is
the literal reading `balabanSetWith Φ`; for every family `A`. `balabanSetWith` has no map argument:
the functions `Φ` carry the maps. At the double-contour average (0.4) it is
`balabanSet_eq_balabanSetWith` (the `example` below). -/
theorem balabanSetOf_eq_balabanSetWith {ε₀ ϱ b α₀ α₁ : ℝ} {M₁ M j : ℕ} {side : ℕ → ℕ}
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))} (hα₁ : 0 < α₁)
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (Φ : ℕ → (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
        LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (hΦ : ∀ U A' P, IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
        (levelSpacing L j) α₀ α₁ α₀ (side j) b U A' P → ∀ m, 1 ≤ m → m ≤ j →
      IsAxialContinuationOf ε₀ (levelSpacing L j)
          (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁
            (domainSites (towerSize L N K) M L j Xc)) (Φ m U) A ∧
        HasUniqueAxialMinimiserOf ε₀ (levelSpacing L j)
          (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁
            (domainSites (towerSize L N K) M L j Xc)) A) :
    balabanSetOf L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc A =
      balabanSetWith L N K Φ b side M α₀ α₁ j Xc := by
  set Ξ := domainSites (towerSize L N K) M L j Xc with hΞ
  -- a plaquette meeting `X̃^{-2}` is contained in `Ω 0 = X`
  have hin (m : ℕ) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (hp : p.Meets (Pi.single · 1) (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j)
        (cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))))) :
      p.corners (Pi.single · 1) ⊆
        (maximalDomainsUpTo L N K M₁ ϱ Ξ m 0 : Set (ι → ZMod (towerSize L N K))) := by
    rw [coe_maximalDomainsUpTo_zero M₁ ϱ Ξ m]
    exact LatticePlaquette.corners_subset_cubeSites_of_meets
      (hp.mono (cubeSites_mono _ _ (cubeInterior_anti (by norm_num) _)))
  have h0 : 0 ∈ twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ :=
    zero_mem_twistTube _ _ hα₁ Ξ
  -- a real field with the data of `U`, and `Φ m U 0` on it
  have hlift (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      (m : ℕ) (V : LevelField ι n L N K)
      (hV : ∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l) :
      ∀ l, l.Meets (Pi.single · 1)
          (maximalDomainsUpTo L N K M₁ ϱ Ξ m 0 : Set (ι → ZMod (towerSize L N K))) →
        (V l : Matrix n n ℂ) = (twistedField (levelSpacing L j)
          (fun l ↦ ((0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) l :
            Matrix n n ℂ)) U l : Matrix n n ℂ) := by
    intro l hl
    rw [coe_maximalDomainsUpTo_zero] at hl
    rw [twistedField_coe_zero, Function.comp_apply, Unitary.val_toUnits_apply]
    exact toUnitaryLevelField_eq_iff.1 (hV l hl)
  ext P
  constructor
  · rintro ⟨u, hu, U, A', hd, htc⟩
    refine ⟨u, hu, U, A', hd, fun m hm1 hmj ↦ ?_⟩
    obtain ⟨hcont, -⟩ := hΦ U A' _ hd m hm1 hmj
    obtain ⟨hF, hR⟩ := htc m hm1 hmj
    refine ⟨hF _ hcont, ?_⟩
    obtain ⟨V, hV⟩ := exists_levelField_twistedField (ξ := levelSpacing L j) hd.1
      (B := 0) (fun _ ↦ Submodule.zero_mem _)
    have hVU : ∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l := by
      intro l _
      rw [toUnitaryLevelField_eq_iff, hV l, twistedField_coe_zero]
      simp
    obtain ⟨W, hW, hΦW⟩ := hcont.2 0 h0 (fun _ ↦ Submodule.zero_mem _) V (hlift U m V hVU)
    exact (towerBounds_congr _ _ _ _ (closedStar_subset_iff.2 (hin m)) fun l hl ↦ Units.ext
      ((coe_toUnits_toUnitaryLevelField W l).trans (hΦW l hl).symm)).1 (hR V hVU W hW)
  · rintro ⟨u, hu, U, A', hd, hb⟩
    refine ⟨u, hu, U, A', hd, fun m hm1 hmj ↦ ⟨fun F hF ↦ ?_, fun V hV W hW ↦ ?_⟩⟩
    · obtain ⟨hcont, huniq⟩ := hΦ U A' _ hd m hm1 hmj
      have heq := IsAxialContinuationOf.eqOn_domainLinks hd.1 (isOpen_twistTube _ _ α₁ Ξ)
        (isPreconnected_twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ)
        h0 huniq hF hcont
      have hB₀ := twistParam_mem_twistTube (Pi.single · 1) (tracelessSubmodule n) hα₁
        (fun l hl ↦ hd.2.2.2.1.1 l hl)
      exact (towerBounds_congr _ _ _ _ (closedStar_subset_iff.2 (hin m))
        fun l hl ↦ heq _ hB₀ l hl).2 (hb m hm1 hmj).1
    · obtain ⟨hcont, huniq⟩ := hΦ U A' _ hd m hm1 hmj
      obtain ⟨W₀, hW₀, hΦW₀⟩ := hcont.2 0 h0 (fun _ ↦ Submodule.zero_mem _) V (hlift U m V hV)
      have hWW := huniq 0 h0 (fun _ ↦ Submodule.zero_mem _) V (hlift U m V hV) W W₀ hW hW₀
      refine (towerBounds_congr _ _ _ _ (closedStar_subset_iff.2 (hin m))
        fun l hl ↦ ?_).2 (hb m hm1 hmj).2
      refine Units.ext ?_
      rw [coe_toUnits_toUnitaryLevelField, hWW l hl, hΦW₀ l hl]

/-- **Witness for the hypotheses of `balabanSetOf_eq_balabanSetWith`** (they are consistent, for
every family `A`): on the empty set of sites, for `ε₀ > 0` and `ϱ ≥ 0`, the constant family `1` is
an axial continuation of `A` along every tube (the flat field has the empty data, zero action on
`Ω₀ = ∅` and no block of `Ω₀`), and the real axial minimiser of `A` is unique on
`domainLinks ∅ = ∅`. At (0.4) it is `isAxialContinuation_one_of_empty`. -/
theorem isAxialContinuationOf_one_of_empty {ε₀ ξ ϱ : ℝ} (hε₀ : 0 < ε₀) (hϱ : 0 ≤ ϱ)
    {M₁ m : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    IsAxialContinuationOf ε₀ ξ (maximalDomainsUpTo L N K M₁ ϱ ∅ m) U T (fun _ _ ↦ 1) A ∧
      HasUniqueAxialMinimiserOf ε₀ ξ (maximalDomainsUpTo L N K M₁ ϱ ∅ m) U T A := by
  have hΩ (k : ℕ) :
      maximalDomainsUpTo L N K M₁ ϱ (∅ : Set (ι → ZMod (towerSize L N K))) m k = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y ↦ ?_
    unfold maximalDomainsUpTo truncatedDomains
    split_ifs
    · exact notMem_maximalDomains_of_forall_notMem hϱ (fun x hx ↦ by simp at hx) k y
    · exact Finset.notMem_empty y
  have hlinks : ∀ l, l ∉ domainLinks (Pi.single · 1)
      (maximalDomainsUpTo L N K M₁ ϱ (∅ : Set (ι → ZMod (towerSize L N K))) m 0 :
        Set (ι → ZMod (towerSize L N K))) := by
    rintro l ⟨p, hp, -⟩
    obtain ⟨y, hy⟩ := p.corners_nonempty (e := (Pi.single · 1))
    simpa [hΩ] using hp hy
  have hS (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1 1 l = 0 :=
    plaquetteDivergence_one _ _ l
  have h1 : (1 : LevelField ι n L N K) ∈ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (maximalDomainsUpTo L N K M₁ ϱ (∅ : Set (ι → ZMod (towerSize L N K))) m) K
      (↑(maximalDomainsUpTo L N K M₁ ϱ (∅ : Set (ι → ZMod (towerSize L N K))) m 0) :
        Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField :=
    one_mem_preimage_domainRegularSet hS _ K _ (fun _ _ ↦ hε₀) fun _ _ ↦ hε₀
  refine ⟨⟨analyticOnNhd_const, fun B _ _ V _ ↦ ⟨1, ⟨⟨h1, ?_, fun U' _ _ ↦ ?_⟩,
    fun m' _ x _ hx ↦ ?_⟩,
    fun l hl ↦ absurd hl (hlinks l)⟩⟩,
    fun B _ _ V _ W W' _ _ l hl ↦ absurd hl (hlinks l)⟩
  · funext i b
    have hb := ((mem_retainedBonds).1 b.2).1
    simp [levelSites, hΩ] at hb
  · have hc (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
        p.corners (Pi.single · 1) ≠ ∅ :=
      p.corners_nonempty.ne_empty
    simp [domainWilsonAction, hΩ, hc]
  · simp [domainCoarseSites, hΩ] at hx

/-- At the double-contour average (0.4), `isAxialContinuationOf_one_of_empty` is
`isAxialContinuation_one_of_empty` (the `rfl` bridges). -/
example {ε₀ ξ ϱ : ℝ} (hε₀ : 0 < ε₀) (hϱ : 0 ≤ ϱ) {M₁ m : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n)) :
    IsAxialContinuation ε₀ ξ (maximalDomainsUpTo L N K M₁ ϱ ∅ m) U T (fun _ _ ↦ 1) ∧
      HasUniqueAxialMinimiser ε₀ ξ (maximalDomainsUpTo L N K M₁ ϱ ∅ m) U T :=
  isAxialContinuationOf_one_of_empty hε₀ hϱ U T fun j (U : LevelField ι n L N (j + 1)) ↦
    torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U

/-- At the double-contour average (0.4), `balabanSetOf_eq_balabanSetWith` is
`balabanSet_eq_balabanSetWith`, statement for statement (the `rfl` bridges
`balabanSetOf_torusSpecialUnitaryBlockAverageMap`,
`isAxialContinuationOf_torusSpecialUnitaryBlockAverageMap`,
`hasUniqueAxialMinimiserOf_torusSpecialUnitaryBlockAverageMap`). -/
example {ε₀ ϱ b α₀ α₁ : ℝ} {M₁ M j : ℕ} {side : ℕ → ℕ}
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))} (hα₁ : 0 < α₁)
    (Φ : ℕ → (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
        LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (hΦ : ∀ U A' P, IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
        (levelSpacing L j) α₀ α₁ α₀ (side j) b U A' P → ∀ m, 1 ≤ m → m ≤ j →
      IsAxialContinuation ε₀ (levelSpacing L j)
          (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁
            (domainSites (towerSize L N K) M L j Xc)) (Φ m U) ∧
        HasUniqueAxialMinimiser ε₀ (levelSpacing L j)
          (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁
            (domainSites (towerSize L N K) M L j Xc))) :
    balabanSet L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc =
      balabanSetWith L N K Φ b side M α₀ α₁ j Xc :=
  balabanSetOf_eq_balabanSetWith (A := fun j (U : LevelField ι n L N (j + 1)) ↦
    torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) hα₁ Φ hΦ

end Literal

end LargeField

/-! ### The flat pair in the domains of two-block-local maps -/

namespace BalabanParameters

/-- **The flat pair lies in Bałaban's domains of the one-step maps `T`**
(`LargeField.one_mem_balabanSetOf_of_twoBlock`) when `ε₀` and the constants of (1.12)–(1.14) are
positive, `L ≤ R₁` and `M₁ ≤ M` (the hypotheses of `flatPair_mem_analyticityDomains`), whenever
each `T j` on a coarse link reads only the links with both end points in the two blocks of the
link (`hT`). At (0.4) it is `flatPair_mem_analyticityDomains` (the `example` below). -/
theorem flatPair_mem_analyticityDomainsOf {N L : ℕ} [NeZero N] [NeZero L]
    (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m')
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (hT : ∀ j (c : LatticeLink (Fin 4 → ZMod (towerSize L 2 j)) (Fin 4))
      (V V' : LevelField (Fin 4) (Fin N) L 2 (j + 1)),
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L 2 (j + 1))) (Fin 4),
        (torusBlockIndex L (towerSize L 2 j) l.site = c.site ∨
          torusBlockIndex L (towerSize L 2 j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → T j V c = T j V' c)
    (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))) :
    flatPair _ _ _ ∈ 𝔭.analyticityDomainsOf N L p T j Xc := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hLm : (0 : ℝ) < ((L ^ 𝔭.m' : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)
  exact LargeField.one_mem_balabanSetOf_of_twoBlock hε₀ h𝔭.2.2 h𝔭.2.1
    (mul_pos (mul_pos (mul_pos h𝔭.1 hL) hLm) h𝔭.2.2) hr₁ ((pow_dvd_pow L hm₁).mul_right _) hT

/-- **The conclusion of CMP 109 p. 262 holds at the flat field for the domains of the one-step
maps `T`**: the real pair of the flat configuration lies in Bałaban's domains of `T` at every
level, whenever `T` is two-block local (`flatPair_mem_analyticityDomainsOf`). At (0.4) it is
`isAdmissibleAt_one`. -/
theorem isAdmissibleAt_analyticityDomainsOf_one {N L : ℕ} [NeZero N] [NeZero L]
    (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m')
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (hT : ∀ j (c : LatticeLink (Fin 4 → ZMod (towerSize L 2 j)) (Fin 4))
      (V V' : LevelField (Fin 4) (Fin N) L 2 (j + 1)),
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L 2 (j + 1))) (Fin 4),
        (torusBlockIndex L (towerSize L 2 j) l.site = c.site ∨
          torusBlockIndex L (towerSize L 2 j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → T j V c = T j V' c) :
    IsAdmissibleAt (n := towerSize L 2 p) (M := L ^ 𝔭.m') (L := L)
      (Matrix.tracelessPartCLM (Fin N)) (𝔭.analyticityDomainsOf N L p T) j 1 := by
  intro Xc _
  have h : realPair (towerSize L 2 p) L (Matrix.tracelessPartCLM (Fin N)) j 1 =
      flatPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ) := by
    refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
    · simp [realPair, flatPair]
    · simp [realPair, flatPair]
  rw [h]
  exact 𝔭.flatPair_mem_analyticityDomainsOf p j hε₀ h𝔭 hr₁ hm₁ hT Xc

/-- At the double-contour average (0.4) (two-block local,
`LargeField.torusSpecialUnitaryBlockAverageMap_apply_congr_of_twoBlock`),
`flatPair_mem_analyticityDomainsOf` gives `flatPair_mem_analyticityDomains` (the `rfl` bridge
`analyticityDomainsOf_torusSpecialUnitaryBlockAverageMap`). -/
example {N L : ℕ} [NeZero N] [NeZero L] (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m')
    (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))) :
    flatPair _ _ _ ∈ 𝔭.analyticityDomains N L p j Xc :=
  𝔭.flatPair_mem_analyticityDomainsOf p j hε₀ h𝔭 hr₁ hm₁
    (T := fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U)
    LargeField.torusSpecialUnitaryBlockAverageMap_apply_congr_of_twoBlock Xc

/-- At [CA]'s extended block average (every tolerance `r`, `ε` and threshold `ω`: the maps of the
steps of lgt's leaf) and at the Lie mean (every threshold `ω'`), the flat field is admissible for
Bałaban's domains of the steps (`torusSpecialUnitaryExtendedBlockAverageMap_apply_congr`,
`lieMeanExtendedBlockAverageMap_apply_congr`). -/
example {N L : ℕ} [NeZero N] [NeZero L] (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') (r ε ω ω' : ℝ) :
    IsAdmissibleAt (n := towerSize L 2 p) (M := L ^ 𝔭.m') (L := L)
        (Matrix.tracelessPartCLM (Fin N))
        (𝔭.analyticityDomainsOf N L p fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) j 1 ∧
      IsAdmissibleAt (n := towerSize L 2 p) (M := L ^ 𝔭.m') (L := L)
        (Matrix.tracelessPartCLM (Fin N))
        (𝔭.analyticityDomainsOf N L p fun j ↦
          lieMeanExtendedBlockAverageMap ω' L (towerSize L 2 j)) j 1 :=
  ⟨𝔭.isAdmissibleAt_analyticityDomainsOf_one p j hε₀ h𝔭 hr₁ hm₁
      (fun j _ _ _ h ↦ torusSpecialUnitaryExtendedBlockAverageMap_apply_congr
        (M := towerSize L 2 j) h),
    𝔭.isAdmissibleAt_analyticityDomainsOf_one p j hε₀ h𝔭 hr₁ hm₁
      (fun j _ _ _ h ↦ lieMeanExtendedBlockAverageMap_apply_congr (N := towerSize L 2 j) h)⟩

end BalabanParameters

end LatticeGauge
