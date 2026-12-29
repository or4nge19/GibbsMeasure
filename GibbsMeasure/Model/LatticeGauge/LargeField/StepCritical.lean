/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageChart

/-!
# The critical configurations of the first step

The objects of the critical configurations of the small-field step (CMP 109 (2.2)–(2.3): for
every coarse field with a minimal configuration, the image under `M^k` of one, in the contour gauge,
all averaged contour variables `1`). The predicate is `IsDomainStepCritical` and the constructed
choice `domainStepCritical` (`…LargeField.DomainStep`), on the whole torus at the domains
`Ω_j = T` (`…LargeField.DomainCritical`). This file supplies the contour gauge, the selected
background and the minimal configurations of the first step `k = 0` near the flat field (research
note RS12, leaf J2).

* **The contour gauge** (`contourGauge`, defined with the step in `SmallFieldStep`, and
  `contourGaugeFix`): the transformation equal to the averaged contour variable `𝐔(y, x)(U)` off
  the block centres and `1` at them, `𝐔` the mean (0.10) in `sl(n, ℂ)`
  (`specialUnitaryContourLieMean`). It keeps the block average, the Wilson action and the
  small-field set; after it every averaged contour variable is `1`
  (`specialUnitaryContourLieMean_contourGaugeFix`); it is measurable (`measurable_contourGaugeFix`);
  a gauge transform of `B`, `1` at the centres, in the contour gauge is the contour gauge of `B`
  (`eq_contourGaugeFix`). On every torus and every field: no tolerance.
* **The selected background** (`selectedBackground`): `exp (i Z(X))` linkwise, `Z(X)` the
  axial-gauge background field of the coarse `𝔰𝔲(n)` field `X` (`chartBackground`, as in the local
  fibre chart `BlockAverageChart.lean`). Near the flat field it minimises the Wilson action among
  the fields with small plaquettes and average `exp (i X)`, every minimiser being a gauge
  transform of it (`eventually_selectedBackground_isMin`, CMP 102 Theorem 1 for `SU(n)`, the
  carrier's `IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform_map`), for
  every coarse constraint `G` and averaging map `M` with the hypotheses of that theorem: the
  double-contour average (0.4) and [CA]'s extended map
  (`eventually_selectedBackground_isMin_extendedBlockAverageMap`).
* **Gauge covariance of the iterated averages** (`levelAverage_gaugeTransform`, the instance of
  `levelAverage_gaugeTransform_of_covariant` for any gauge-covariant one-step maps): `M^k` of a
  gauge transform is the gauge transform of `M^k` by the gauge read at the iterated block centres
  (`levelCenter`, inverted by `levelIndex`).
* **The first step** (`exists_isMinimalConfiguration_iff`): uniformly in the class bound `ε₀`, the
  torus, the small-field class and `(G, M)` as above with `M` continuous on the fields with
  plaquettes within `ε₀ L⁻²` of `1` (at (0.4): `2 (d + 1)² ε₀ < 1`), near the flat field a field is
  a minimal configuration of `exp (i X)` on the small-field set (1.2) at spacing `L⁻¹`, in the
  contour gauge, iff it is the contour gauge of the selected background.
  On a level of the tower (`isMinimalConfiguration_levelAverage_zero_iff`: the normalised Wilson
  action is `n⁻¹` times the plaquette action) this gives **J2 at `k = 0`**
  (`exists_domainStepCritical_univ_zero`, `…LargeField.DomainCritical`): on the open
  neighbourhood `A = {exp (i X) : ‖X‖ < δ}` of the flat coarse field every critical
  configuration equals the measurable map `crit₀`, the contour gauge of the selected background
  read through a measurable logarithm
  (`eventually_exists_measurable_contourGaugeFix_selectedBackground`,
  `eventually_exists_measurable_log`).

**Not here.** For `k ≥ 1` the identification of `crit W = M^k(U_{k+1}(W))` near the flat field
needs the minimiser on `k + 1` levels, CMP 102b Theorem 1
(`exists_minimal_and_unique_critical_of_mixedCurvatureSmall`, `…LargeField.VariationalTheorem`; the
consequence for `domainStepCritical` is in `…LargeField.CriticalWindow`). Off `A` (large coarse
fields, or coarse fields with
non-trivial holonomies) the minimisers are not identified; under the orbit clause the Borel choice
is `…LargeField.CriticalSelection` and `…LargeField.LevelDomain`, without it a Borel totalisation
needs a measurable selection theorem, not in Mathlib.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

section ContourGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The contour gauge** (CMP 109 (2.3), `G = 0`) of a special unitary field: its transform by
`contourGauge`, `1` at the block centres. -/
noncomputable def contourGaugeFix
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ :=
  gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (contourGauge L N U) U

/-- **The contour gauge keeps the block average.** -/
theorem torusSpecialUnitaryBlockAverageMap_contourGaugeFix
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryBlockAverageMap L N (contourGaugeFix L N U) =
      torusSpecialUnitaryBlockAverageMap L N U := by
  rw [contourGaugeFix, torusSpecialUnitaryBlockAverageMap_gaugeTransform]
  funext c
  simp

/-- **The contour gauge keeps the Wilson action.** -/
theorem plaquetteAction_contourGaugeFix
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
        Finset.univ (toUnitaryField (contourGaugeFix L N U)) =
      plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
        Finset.univ (toUnitaryField U) :=
  plaquetteAction_toUnitaryField_gaugeTransform _ U

/-- A site is the centre of its block plus the offset, as a sum of multiples of the unit
vectors. -/
theorem torusBlockCenter_add_sum_zsmul (x : ι → ZMod (L * N)) :
    torusBlockCenter L N (torusBlockIndex L N x) +
      ∑ μ, torusBlockOffset L N x μ • (Pi.single μ 1 : ι → ZMod (L * N)) = x := by
  rw [sum_zsmul_single_one]
  exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x

/-- **The averaged contour variables in the contour gauge are `1`** (CMP 109 (2.3)), on every
torus and every field: off the block centres, `𝐔(y, x)(u U) = 𝐔(y, x)(U) 𝐔(y, x)(U)⁻¹`
(`specialUnitaryContourLieMean_gaugeTransform`). -/
theorem specialUnitaryContourLieMean_contourGaugeFix
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    {x : ι → ZMod (L * N)} (hx : x ∉ Set.range (torusBlockCenter L N)) :
    specialUnitaryContourLieMean (contourGaugeFix L N U)
      (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1 := by
  rw [contourGaugeFix, specialUnitaryContourLieMean_gaugeTransform,
    torusBlockCenter_add_sum_zsmul, contourGauge_torusBlockCenter, contourGauge_of_not_mem U hx]
  simp

/-- **A gauge transform of `B` in the contour gauge is the contour gauge of `B`**, on every torus:
a transformation equal to `1` at the block centres after which the averaged contour variables are
`1` is `contourGauge` (`specialUnitaryContourLieMean_gaugeTransform`). -/
theorem eq_contourGaugeFix
    (B : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (hu : ∀ z, u (torusBlockCenter L N z) = 1)
    (hc : ∀ x ∉ Set.range (torusBlockCenter L N), specialUnitaryContourLieMean
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u B)
        (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u B =
      contourGaugeFix L N B := by
  have hu' : u = contourGauge L N B := by
    funext x
    by_cases hx : x ∈ Set.range (torusBlockCenter L N)
    · obtain ⟨z, rfl⟩ := hx
      rw [hu, contourGauge_torusBlockCenter]
    · have h := hc x hx
      rw [specialUnitaryContourLieMean_gaugeTransform, torusBlockCenter_add_sum_zsmul, hu,
        one_mul, mul_inv_eq_one] at h
      rw [contourGauge_of_not_mem B hx]
      exact h.symm
  rw [hu', contourGaugeFix]

omit [NeZero L] in
/-- **The contour gauge is measurable** on every torus (`measurable_specialUnitaryContourLieMean`).
-/
theorem measurable_contourGaugeFix :
    Measurable (contourGaugeFix (ι := ι) (n := n) L N) := by
  have hu (x : ι → ZMod (L * N)) : Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ ↦ contourGauge L N U x := by
    by_cases hx : x ∈ Set.range (torusBlockCenter L N)
    · simp only [contourGauge, hx, ↓reduceIte]
      exact measurable_const
    · simp only [contourGauge, hx, ↓reduceIte]
      exact measurable_specialUnitaryContourLieMean _ _
  refine measurable_pi_iff.2 fun l ↦ ?_
  simp only [contourGaugeFix, gaugeTransform_apply]
  exact ((hu _).mul (measurable_pi_apply l)).mul (hu _).inv

end ContourGauge

/-! ### The selected background -/

section Background

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

open Matrix.specialUnitaryGroup

variable (n L N o) in
/-- **The selected background** of an `𝔰𝔲(n)`-valued coarse field `X` for the coarse constraint
`G` (at (0.4) `coarseLogC L N`, at (0.12) `barycentricCoarseLogC L N r`): linkwise `exp (i Z)`, `Z`
the `𝔰𝔲(n)` part of the axial-gauge background field of `X` (`chartBackground`). -/
noncomputable def selectedBackground
    (G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)
    (X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ :=
  fun l ↦ expI (lieProj n _ (chartBackground n L N o G (lieIncl n _ X)) l)

theorem continuousAt_selectedBackground (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    ContinuousAt (selectedBackground n L N o G) 0 :=
  continuousAt_pi.2 fun l ↦ continuous_expI.continuousAt.comp
    ((continuous_apply l).continuousAt.comp ((lieProj n _).continuous.continuousAt.comp
      ((analyticAt_chartBackground ho ho' hG).continuousAt.comp_of_eq
        (lieIncl n _).continuous.continuousAt (map_zero _))))

theorem selectedBackground_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    selectedBackground n L N o G 0 = 1 := by
  funext l
  apply Subtype.ext
  simp [selectedBackground, chartBackground_zero ho ho' hG]

/-- **The selected background is the minimiser up to gauge** (CMP 102, Theorem 1 for `SU(n)`,
`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform_map`) for a coarse
constraint `G` and an averaging map `M` with the hypotheses of that theorem (at (0.4)
`coarseLogC` and `torusSpecialUnitaryBlockAverageMap`, the hypotheses
`exists_coarseLogC_eq_of_torusSpecialUnitaryBlockAverageMap_eq`, … of
`IsSpecialUnitaryBackgroundFieldChart.eventually_isMinOn_gaugeTransform`; at (0.12) and at [CA]'s
extended map `eventually_selectedBackground_isMin_extendedBlockAverageMap`): for `X` near `0`
`M` of the selected background is `exp (i X)`, and among the special unitary fields with every
plaquette within `ε` of `1` and `M U = exp (i X)` it minimises the Wilson action, every minimiser
being a gauge transform of it by a transformation equal to `1` at the block centres. -/
theorem eventually_selectedBackground_isMin (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    {ε : ℝ} (hε : 0 < ε)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε}) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      M (selectedBackground n L N o G X) = (fun c ↦ expI (X c)) ∧
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ ε) →
        M U = (fun c ↦ expI (X c)) →
        plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
            Finset.univ (toUnitaryField (selectedBackground n L N o G X)) ≤
          plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
            Finset.univ (toUnitaryField U) ∧
        (plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
            Finset.univ (toUnitaryField U) =
          plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ)
            Finset.univ (toUnitaryField (selectedBackground n L N o G X)) →
          ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ z, u (torusBlockCenter L N z) = 1) ∧
            U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (selectedBackground n L N o G X)) := by
  have hψ := isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := n)
    (L := L) (N := N) ho ho' hG
  have hφ : Tendsto (fun X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n ↦
      tracelessProj n _ (lieIncl n _ X)) (𝓝 0) (𝓝 0) := by
    have h := ((tracelessProj n (LatticeLink (ι → ZMod N) ι)).continuous.comp
      (lieIncl n (LatticeLink (ι → ZMod N) ι)).continuous).tendsto 0
    simpa [Function.comp_def] using h
  filter_upwards [hφ.eventually (hψ.eventually_isMinOn_map hG hGs hGt hGM hMG ha ho ho' hε hMc),
    hφ.eventually (hψ.eventually_isMinOn_gaugeTransform_map hG hGs hGt hGM hMG ha hc ho ho' hε
      hMc)] with X h1 h2
  have hmem := lieIncl_mem_tracelessFields X
  have hb : tracelessProj n _ (lieIncl n _ X) = ⟨_, hmem⟩ := tracelessProj_of_mem hmem
  have hbs : fieldStar ((tracelessProj n _ (lieIncl n _ X) :
      tracelessFields n (LatticeLink (ι → ZMod N) ι)) : LatticeLink (ι → ZMod N) ι →
        Matrix n n ℂ) = tracelessProj n _ (lieIncl n _ X) := by
    rw [hb]
    exact fieldStar_lieIncl X
  obtain ⟨hZ, hBK, -⟩ := h1 hbs
  obtain ⟨_, hmin⟩ := h2 hbs
  have hW : specialUnitaryField _ hbs (tracelessProj n _ (lieIncl n _ X)).2 =
      fun c ↦ expI (X c) := by
    funext c
    apply Subtype.ext
    simp [hb]
  have hB : specialUnitaryField _ hZ (coe_mem_tracelessFields o _) =
      selectedBackground n L N o G X := by
    funext l
    apply Subtype.ext
    have h := congrFun (lieIncl_lieProj hZ (coe_mem_tracelessFields o _)) l
    simp only [coe_specialUnitaryField, selectedBackground, coe_expI]
    rw [← lieIncl_apply]
    exact congrArg (fun a : Matrix n n ℂ ↦ NormedSpace.exp (Complex.I • a)) h.symm
  refine ⟨hB ▸ hW ▸ hBK.2.2, fun U hU hMU ↦ ?_⟩
  rw [← hW] at hMU
  rw [← hB]
  exact hmin U hU hMU

end Background



/-! ### The iterated block centres and the gauge covariance of the iterated averages -/

section Tower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The iterated block centre** from level `m` to level `m + k`. -/
def levelCenter (m : ℕ) :
    (k : ℕ) → (ι → ZMod (towerSize L N m)) → ι → ZMod (towerSize L N (m + k))
  | 0 => id
  | k + 1 => fun z ↦ torusBlockCenter L (towerSize L N (m + k)) (levelCenter m k z)

variable (L N) in
/-- **The iterated block index** from level `m + k` to level `m`. -/
def levelIndex (m : ℕ) :
    (k : ℕ) → (ι → ZMod (towerSize L N (m + k))) → ι → ZMod (towerSize L N m)
  | 0 => id
  | k + 1 => fun x ↦ levelIndex m k (torusBlockIndex L (towerSize L N (m + k)) x)

omit [Fintype ι] [LinearOrder ι] in
theorem levelIndex_levelCenter (m k : ℕ) (z : ι → ZMod (towerSize L N m)) :
    levelIndex L N m k (levelCenter L N m k z) = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change levelIndex L N m k (torusBlockIndex L (towerSize L N (m + k))
      (torusBlockCenter L (towerSize L N (m + k)) (levelCenter L N m k z))) = z
    rw [torusBlockIndex_torusBlockCenter, ih]

omit [NeZero L] [NeZero N] in
/-- **The iterated averages by gauge-covariant one-step maps are gauge covariant**: under a gauge
transformation `u` of level `m + k`, the average on level `m` moves by `u` at the iterated block
centres (`levelCenter`). -/
theorem levelAverage_gaugeTransform_of_covariant
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U)) (m : ℕ) :
    ∀ (k : ℕ) (u : (ι → ZMod (towerSize L N (m + k))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (m + k)),
      (fun c ↦ levelAverage L N m k
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c A) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ levelCenter L N m k) (fun c ↦ levelAverage L N m k U c A)
  | 0, _, _ => rfl
  | k + 1, u, U => by
    change (fun c ↦ levelAverage L N m k (A (m + k)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) c A) = _
    rw [hA (m + k) u U]
    exact levelAverage_gaugeTransform_of_covariant hA m k _ _

/-- **Gauge covariance of the iterated block average** (the double-contour average (0.4):
`levelAverage_gaugeTransform_of_covariant` at
`torusSpecialUnitaryBlockAverageMap_gaugeTransform`). -/
theorem levelAverage_gaugeTransform (m k : ℕ)
    (u : (ι → ZMod (towerSize L N (m + k))) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N (m + k)) :
    levelAverage L N m k
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ levelCenter L N m k) (levelAverage L N m k U) :=
  levelAverage_gaugeTransform_of_covariant
    (fun _ u U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u U) m k u U

end Tower

/-! ### The first step -/

section StepZero

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

open Matrix.specialUnitaryGroup

omit [LinearOrder ι] in
/-- The competitor bound `((d + 1) L)² · 2 ε₀ L⁻² < 1` from `2 (d + 1)² ε₀ < 1`. -/
theorem competitorBound_of_lt {ε₀ : ℝ}
    (hε₀' : 2 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1) :
    (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) < 1 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) =
      2 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ := by
    simp only [levelSpacing, pow_one]
    push_cast
    field_simp
  rw [h]
  exact hε₀'

/-- **The minimal configurations of the first step in the contour gauge** (CMP 109 (2.2)–(2.3),
`k = 0`, on the torus `(ℤ/LN)^ι` over `(ℤ/N)^ι`): uniformly in the class bound `ε₀ > 0`, the
torus `(ℤ/LN)^ι`, the class `R` below, the coarse constraint `G` and the averaging map `M` with
the hypotheses of `eventually_selectedBackground_isMin` (at (0.4) `coarseLogC`,
`torusSpecialUnitaryBlockAverageMap`; at [CA]'s extended map
`eventually_selectedBackground_isMin_extendedBlockAverageMap`),
`M` continuous on the fields with every plaquette within `ε₀ L⁻²` of `1`: near the flat field, a
field is a minimal configuration of the coarse field `exp (i X)` for the Wilson action
`∑_p Re Tr (1 - U(∂p))` and `M` on a small-field class `R` at spacing `L⁻¹`, in the contour gauge,
iff it is the contour gauge of the selected background of `G`. The class is any open, gauge
invariant set of fields containing the flat field whose plaquettes are within `ε₀ L⁻²` of `1`:
the space (6) of CMP 102b on the torus (link observable `D⋆ ∂U`, the class of
`IsDomainStepCritical`; `isDomainStepCritical_univ_zero_eq`) and the small-field set
(1.2) of CMP 109 (`isOpen_smallFieldSet`, `one_mem_smallFieldSet`,
`gaugeTransform_mem_smallFieldSet_iff`, `smallFieldSet_subset_smallPlaquetteSet`). -/
theorem exists_isMinimalConfiguration_iff (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ (ε₀ : ℝ) (N : ℕ) [NeZero N]
      (R : Set (LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ))), 0 < ε₀ → IsOpen R →
      1 ∈ R →
      (∀ (u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ)) U,
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈ R ↔ U ∈ R) →
      R ⊆ smallPlaquetteSet (Pi.single · 1) (ε₀ * levelSpacing L 1 ^ 2) →
      ∀ (G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
          LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)
        (M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
          LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ),
      (G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
        ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) →
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c)) →
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
          G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)) →
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
            G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr) →
      (∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
          ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
            (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
            M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b) →
      (∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
            ‖((torusBlockAverageMap L N (toUnitaryField U) c : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ) →
      (∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) →
          ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
            M U) →
      ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L 1 ^ 2} →
      ∃ δ > 0, ∀ X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n, ‖X‖ < δ →
        ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
          (IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
                (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField V))
              M (toUnitaryField ⁻¹' R) (fun c ↦ expI (X c)) U ∧
            ∀ x ∉ Set.range (torusBlockCenter L N), specialUnitaryContourLieMean U
              (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1) ↔
          U = contourGaugeFix L N (selectedBackground n L N o G X) := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  intro ε₀ N _ R hε₀ hRo hR1 hRg hRp G M hG hGs hGt hGM hMG ha hc hMc
  have hpos : 0 < ε₀ * levelSpacing L 1 ^ 2 := by positivity
  have hR : ∀ᶠ X in 𝓝 0, toUnitaryField (selectedBackground n L N o G X) ∈ R := by
    have h0 : toUnitaryField (selectedBackground n L N o G 0) ∈ R := by
      rw [selectedBackground_zero ho ho' hG]
      have h1 : toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
          Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun l ↦ map_one _
      rw [h1]
      exact hR1
    have hsc := continuousAt_selectedBackground ho ho' hG
    exact (continuous_toUnitaryField.continuousAt.comp hsc).preimage_mem_nhds (hRo.mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hR.and (eventually_selectedBackground_isMin ho ho' hG hGs hGt hGM hMG ha hc hpos hMc))
  refine ⟨δ, hδ, fun X hX U ↦ ?_⟩
  obtain ⟨hBR, hBM, hmin⟩ := hball (by rwa [dist_zero_right])
  have hplaq {V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
      (hV : toUnitaryField V ∈ R) (q : LatticePlaquette (ι → ZMod (L * N)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L 1 ^ 2 := by
    have h := hRp hV q
    rw [coe_plaquetteHolonomy_toUnitaryField] at h
    exact h.le
  constructor
  · rintro ⟨⟨hUR, hUM, hUmin⟩, hUc⟩
    obtain ⟨hle, hS⟩ := hmin U (hplaq hUR) hUM
    obtain ⟨u, hu1, rfl⟩ := hS (le_antisymm (hUmin _ hBR hBM) hle)
    exact eq_contourGaugeFix _ u hu1 hUc
  · rintro rfl
    refine ⟨⟨?_, ?_, fun U' hU' hM' ↦ ?_⟩, fun x hx ↦
      specialUnitaryContourLieMean_contourGaugeFix _ hx⟩
    · rw [Set.mem_preimage, contourGaugeFix, toUnitaryField_gaugeTransform]
      exact (hRg _ _).2 hBR
    · rw [contourGaugeFix, hc _ (contourGauge_torusBlockCenter _)]
      exact hBM
    · beta_reduce
      rw [plaquetteAction_contourGaugeFix]
      exact (hmin U' (hplaq hU') hM').1

/-- The Wilson action of a level `m + 1` with the normalised trace is `n⁻¹` times the plaquette
action `∑_p Re Tr (1 - U(∂p))` of the fields of the torus over level `m`. -/
theorem levelWilsonAction_succ_eq [Nonempty n] {m : ℕ} (U : LevelField ι n L N (m + 1 + 0)) :
    levelWilsonAction U = (Fintype.card n : ℝ)⁻¹ * plaquetteAction (Pi.single · 1)
      (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ
        (toUnitaryField (L := L) (N := towerSize L N m) U) :=
  levelWilsonAction_eq U

/-- **The minimal configurations of the first step of a level** (CMP 109 (2.2), `k = 0`) are the
minimal configurations for the plaquette action `∑_p Re Tr (1 - U(∂p))` on the torus over the
level, for every averaging map `M` (the double-contour average (0.4), [CA]'s extended map) and on
every class `R` of fields: the normalised Wilson action is a positive multiple of it. -/
theorem isMinimalConfiguration_levelAverage_zero_iff [Nonempty n] {m : ℕ}
    {M : (LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.specialUnitaryGroup n ℂ}
    {R : Set (LatticeLink (ι → ZMod (towerSize L N (m + 1 + 0))) ι → unitary (Matrix n n ℂ))}
    (W : LevelField ι n L N m) (U : LevelField ι n L N (m + 1 + 0)) :
    IsMinimalConfiguration levelWilsonAction (fun U ↦ M (levelAverage L N (m + 1) 0 U))
        (R.preimage toUnitaryLevelField) W U ↔
      IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
          (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ
            (toUnitaryField (L := L) (N := towerSize L N m) V))
        M (toUnitaryField ⁻¹' R) W U := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ)⁻¹ := by positivity
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun U' ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_))
  rw [levelWilsonAction_succ_eq, levelWilsonAction_succ_eq]
  exact mul_le_mul_iff_right₀ hcard

/-- **The selected background is continuous near the flat field.** -/
theorem exists_isOpen_continuousOn_selectedBackground (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    ∃ s : Set (LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n), IsOpen s ∧ 0 ∈ s ∧
      ContinuousOn (selectedBackground n L N o G) s := by
  have hI : Tendsto (lieIncl n (LatticeLink (ι → ZMod N) ι)) (𝓝 0) (𝓝 0) := by
    simpa using (lieIncl n (LatticeLink (ι → ZMod N) ι)).continuous.tendsto 0
  have h : ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      ContinuousAt (selectedBackground n L N o G) X := by
    filter_upwards [hI.eventually
      (analyticAt_chartBackground (n := n) (L := L) (N := N) ho ho' hG).eventually_analyticAt]
      with X hX
    exact continuousAt_pi.2 fun l ↦ continuous_expI.continuousAt.comp
      ((continuous_apply l).continuousAt.comp ((lieProj n _).continuous.continuousAt.comp
        (hX.continuousAt.comp (lieIncl n _).continuous.continuousAt)))
  exact ⟨interior {X | ContinuousAt (selectedBackground n L N o G) X}, isOpen_interior,
    mem_interior_iff_mem_nhds.2 h,
    fun X hX ↦ (interior_subset hX : ContinuousAt _ X).continuousWithinAt⟩

/-- **A Borel selection of the contour gauge of the selected background**: for all small `δ`, a
measurable map from the coarse fields to the fine fields equal to the contour gauge of
the selected background at the coarse fields `exp (i X)`, `‖X‖ < δ`, which form an open and
measurable set (through the measurable logarithm `eventually_exists_measurable_log`). -/
theorem eventually_exists_measurable_contourGaugeFix_selectedBackground (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ crit₀ : (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) →
          LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        Measurable crit₀ ∧
        IsOpen ((fun X c ↦ expI (X c)) '' Set.pi univ fun _ : LatticeLink (ι → ZMod N) ι ↦
          ball (0 : Matrix.tracelessSelfAdjoint n) δ) ∧
        MeasurableSet ((fun X c ↦ expI (X c)) '' Set.pi univ fun _ : LatticeLink (ι → ZMod N) ι ↦
          ball (0 : Matrix.tracelessSelfAdjoint n) δ) ∧
        ∀ X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n, ‖X‖ < δ →
          crit₀ (fun c ↦ expI (X c)) =
            contourGaugeFix L N (selectedBackground n L N o (coarseLogC L N) X) := by
  obtain ⟨s, hs, hs0, hcont⟩ := exists_isOpen_continuousOn_selectedBackground (n := n) (L := L)
    (N := N) ho ho' (G := coarseLogC L N)
      ⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hs 0 hs0
  have hε := measurable_contourGaugeFix (ι := ι) (n := n) (L := L) (N := N)
  filter_upwards [eventually_exists_measurable_log (n := n) (ι := LatticeLink (ι → ZMod N) ι),
    Ioo_mem_nhdsGT hδ₁] with δ hlog hδ
  obtain ⟨lg, hlg, hexp, hopen, himg⟩ := hlog
  classical
  have hF : Measurable (s.piecewise (selectedBackground n L N o (coarseLogC L N)) fun _ ↦ 1) := by
    refine measurable_pi_iff.2 fun l ↦ ?_
    have h : (fun X ↦ s.piecewise (selectedBackground n L N o (coarseLogC L N)) (fun _ ↦ 1) X
        l) =
        s.piecewise (fun X ↦ selectedBackground n L N o (coarseLogC L N) X l) fun _ ↦ 1 := by
      funext X
      by_cases hX : X ∈ s <;> simp [Set.piecewise, hX]
    rw [h]
    exact ContinuousOn.measurable_piecewise ((continuous_apply l).comp_continuousOn hcont)
      continuousOn_const hs.measurableSet
  refine ⟨contourGaugeFix L N ∘
      s.piecewise (selectedBackground n L N o (coarseLogC L N)) (fun _ ↦ 1) ∘ lg,
    hε.comp (hF.comp hlg), hopen, himg, fun X hX ↦ ?_⟩
  have hXpi : X ∈ Set.pi univ fun _ : LatticeLink (ι → ZMod N) ι ↦
      ball (0 : Matrix.tracelessSelfAdjoint n) δ :=
    fun l _ ↦ mem_ball_zero_iff.2 ((norm_le_pi_norm X l).trans_lt hX)
  have hXs : X ∈ s := hball (mem_ball_zero_iff.2 (hX.trans hδ.2))
  rw [Function.comp_apply, Function.comp_apply, hexp X hXpi, Set.piecewise_eq_of_mem _ _ _ hXs]

end StepZero

end LatticeGauge.LargeField
