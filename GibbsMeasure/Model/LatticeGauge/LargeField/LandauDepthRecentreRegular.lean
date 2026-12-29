/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeBranch
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeCoefficients
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeDepth
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeRetained
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeUniform
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRecentre
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataSubmersion
public import GibbsMeasure.Model.LatticeGauge.LargeField.RetainedRowAnalytic

/-!
# Criticality at the recentred special unitary background

T. Bałaban, CMP 102 (1985) 277–309, p. 299, before (141): the procedure is applied with the
critical configuration `U_k` in place of `U₀`, and the new functional is critical at `0`.
Let `W` and `W₁ = g · exp (i y₁) W` be regular special unitary backgrounds, with `y₁` small and
in the Landau gauge of `W`. The uniform Landau step at `W` carries the class of twists of `W₁`
near `0` into the class of twists of `W` near `y₁`, analytically, with the normaliser quotient
that matches the new data. The thresholds precede the torus, the domains and both backgrounds.

* `exists_towerNewNormalizer_twistField_mem_range`: the new normalisers of small `𝔤`-valued
  twists of a regular special unitary background are special unitary.
* `exists_isCriticalConfiguration_zero_of_recentred`: criticality of `y₁` in the class of
  `𝔤`-valued twists with the new data at `W` gives criticality of `0` with the new data at `W₁`.
-/

@[expose] public section

open Finset Filter Topology Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The new normalisers of small `𝔤`-valued twists of a regular special unitary background are
special unitary**, on every level site. The thresholds precede the torus and the domains. -/
theorem exists_towerNewNormalizer_twistField_mem_range {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (U : LevelField ι n L N K)
      (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (β : ℝ),
    0 ≤ β → β ≤ ε → toUnitaryLevelField U ∈
      domainRegularSet (Pi.single · 1) H L (fun _ ↦ β) (fun _ ↦ β) Ω K Set.univ →
    ∀ Y : FineField ι A L N K, (∀ l, (Y l : A) ∈ 𝔤) →
    (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ τ) →
    ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, towerNewNormalizer contourFamily
      (toUnitaryLevelField U) (twistField (toUnitaryLevelField U) Y) i z ∈
        (Matrix.specialUnitaryGroup.toUnitary (n := n)).range := by
  have hreal (u i j) :
      starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : A) = (b j : A) := (htr (b j).2).1
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star, hj]
  obtain ⟨ν, ϱ₀, ε, hε, τ, hτ, _, _, normal⟩ :=
    exists_normalisedLandauStep_specialUnitary_bounds (ι := ι) b htr p hpb σ
      (exists_tracelessCoordinates_unitaryConj b htr hge p hpb σ hU) hreal hL one_pos one_pos
  refine ⟨ν, ϱ₀, ε, hε, τ, hτ, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X U H β hβ hβε hreg Y hY hYw i hi z hz
  let Z' : LatticeLink X ι → tracelessSelfAdjoint n := fun j ↦ ⟨Y j, htr (hY j)⟩
  let V' : LevelField ι n L N K := fun j ↦ Matrix.specialUnitaryGroup.expTracelessPart
    (Matrix.tracelessToSelfAdjoint n (Z' j)) * U j
  have heq : toUnitaryLevelField V' = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘
        (1 : X → SU)) (twistField (toUnitaryLevelField U) Y) := by
    rw [show Matrix.specialUnitaryGroup.toUnitary ∘ (1 : X → SU) = 1 from
      funext fun _ ↦ map_one _, gaugeTransform_one]
    exact toUnitaryLevelField_expTracelessPart_mul U Z'
  have hW (l) : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (toUnitaryLevelField U l)) :=
    fun _ hy ↦ hge (Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint _ (htr hy))
  have h := (normal hN hϱ hg hΩ H β U V' (toUnitaryLevelField U) Y 1 0 hβ hβε rfl
    hreg heq hW hYw hτ.le).1 i hi z hz
  simpa only [Pi.one_apply, map_one, one_mul] using h

/-- **Criticality of `0` at the recentred background** (Bałaban, CMP 102 (1985), p. 299).
There are `x₀ > 0`, `ε > 0`, `ϱ₀` and `ν` such that the following holds on every torus with
`ν ≤ N`, for every domain sequence with separation `ϱ₀ ≤ ϱ` and `Ω₀` the whole torus. Let `W`
and `W₁` be special unitary backgrounds in the regularity class at thresholds at most `ε`. Let
`y₁` be `𝔤`-valued, with weighted size and weighted background divergence at most `x₀`, in the
Landau gauge `R (p ∘ div_W y₁) = 0`, and let `W₁ = g · exp (i y₁) W` for a special unitary
gauge `g`. Then for every trace-like `τ` and plaquette set `P`, criticality of `y₁` for the
action of `exp (i y) W` in the class `C` of `𝔤`-valued twists, with the new data at `W`, gives
criticality of `0` for the action of `exp (i y) W₁` in `C`, with the new data at `W₁`. -/
theorem exists_isCriticalConfiguration_zero_of_recentred {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ x₀ > 0, ∃ ε > 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (U₀ : LevelField ι n L N K)
      (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (β : ℝ),
    let W := toUnitaryLevelField U₀
    0 ≤ β → β ≤ ε →
    W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ β) (fun _ ↦ β) Ω K Set.univ →
    let w := layerScale L K Ω
    let Q := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z σ)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q a
    let C := {y : FineField ι A L N K | ∀ l, (y l : A) ∈ 𝔤}
    let data := fun (V : LatticeLink X ι → unitary A) (y : FineField ι A L N K)
      (i : Fin (K + 1)) (c : ↥(retainedBonds L N K Ω i)) ↦
        towerNewCoord contourFamily V i y c.1
    ∀ y₁ ∈ C, (∀ l, w l.site * ‖(y₁ l : A)‖ ≤ x₀) →
    (∀ x, w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W y₁ x‖ ≤ x₀) →
    R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y₁ q.1.1)) = 0 →
    ∀ (g : X → SU) (U₁ : LevelField ι n L N K)
      (H₁ : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (β₁ : ℝ),
    let W₁ := toUnitaryLevelField U₁
    W₁ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Matrix.specialUnitaryGroup.toUnitary ∘ g) (twistField W y₁) →
    0 ≤ β₁ → β₁ ≤ ε →
    W₁ ∈ domainRegularSet (Pi.single · 1) H₁ L (fun _ ↦ β₁) (fun _ ↦ β₁) Ω K Set.univ →
    ∀ (τ : A →L[ℝ] ℝ), (∀ x y, τ (x * y) = τ (y * x)) →
    ∀ P : Finset (LatticePlaquette X ι),
    IsCriticalConfiguration id (fun y ↦ plaquetteAction (Pi.single · 1) τ P (twistField W y))
      (data W) C (data W y₁) y₁ →
    IsCriticalConfiguration id (fun y ↦ plaquetteAction (Pi.single · 1) τ P (twistField W₁ y))
      (data W₁) C (data W₁ 0) 0 := by
  classical
  obtain ⟨c, hc, α, hα, η, hη, ε₁, hε₁, ϱ₁, ν₁, graph⟩ :=
    exists_analyticWithinAt_normalisedLandauStep_uniform (ι := ι) b htr hge p hp hpb σ
      hCσ hσ hU hL ha
  obtain ⟨ν₂, ϱ₂, ε₂, hε₂, τ₂, hτ₂, hnorm⟩ :=
    exists_towerNewNormalizer_twistField_mem_range (ι := ι) b htr hge p hp hpb σ hU hL
  obtain ⟨ν₃, ϱ₃, ε₃, hε₃, τ₃, hτ₃, branch⟩ :=
    exists_analyticAt_coe_towerNewNormalizer_of_regular (ι := ι) A hL
  obtain ⟨ε₄, hε₄, row⟩ :=
    exists_analyticAt_coe_towerNewAverage_apply_of_mem_retainedBonds (ι := ι) A hL
  obtain ⟨ra, hra, chart⟩ := exists_analyticAt_argSelfAdjoint_mul_star_of_eq_twistField (ι := ι) A
  have hn : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨x₀, hx₀d⟩ : ∃ x₀ : ℝ,
      x₀ = min (min (c / 3) (τ₂ / 2)) (min τ₃ (min (ra / 2) (1 / Fintype.card n))) :=
    ⟨_, rfl⟩
  have hx₀ : 0 < x₀ := by rw [hx₀d]; positivity
  have hxc : 3 * x₀ ≤ c := by
    have h : x₀ ≤ c / 3 := by rw [hx₀d]; exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hxτ₂ : 2 * x₀ ≤ τ₂ := by
    have h : x₀ ≤ τ₂ / 2 := by rw [hx₀d]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hxτ₃ : x₀ ≤ τ₃ := by rw [hx₀d]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hxra : x₀ < ra := by
    have h : x₀ ≤ ra / 2 := by
      rw [hx₀d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hxn' : x₀ ≤ 1 / Fintype.card n := by
    rw [hx₀d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hxn : x₀ < 2 / Fintype.card n := hxn'.trans_lt (by gcongr; norm_num)
  have hxπ : x₀ < Real.pi := (hxn'.trans ((div_le_one (by positivity)).mpr hn)).trans_lt
    (by linarith [Real.pi_gt_three])
  refine ⟨x₀, hx₀, min (min ε₁ ε₂) (min ε₃ ε₄), by positivity,
    max (max ϱ₁ ϱ₂) (max ϱ₃ (max (2 * (((Fintype.card ι : ℝ) + 1) *
      (3 * ((Fintype.card ι : ℝ) + 2) + 5 * L + 2)) * L) (2 * Fintype.card ι * L))),
    max (max ν₁ ν₂) (max ν₃ (2 * ((2 * Fintype.card ι + 3) * L + 1))), ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X U₀ H β W hβ hε hreg w Q R C data y₁ hy₁ hy₁w hy₁d hy₁L
    g U₁ H₁ β₁ W₁ hW₁ hβ₁ hεβ₁ hreg₁ τ hτ P hcrit
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩ := (and_congr max_le_iff max_le_iff).mp (max_le_iff.mp hN)
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hϱ₃, hϱ'⟩ := (and_congr max_le_iff max_le_iff).mp (max_le_iff.mp hϱ)
  obtain ⟨hϱ₄, hϱ₅⟩ := max_le_iff.mp hϱ'
  obtain ⟨⟨he₁, he₂⟩, he₃, -⟩ := (and_congr le_min_iff le_min_iff).mp (le_min_iff.mp hε)
  obtain ⟨⟨-, hf₂⟩, hf₃, hf₄⟩ := (and_congr le_min_iff le_min_iff).mp (le_min_iff.mp hεβ₁)
  obtain ⟨g', hg'⟩ : ∃ g' : X → unitary A, Matrix.specialUnitaryGroup.toUnitary ∘ g = g' :=
    ⟨_, rfl⟩
  rw [hg'] at hW₁
  have hy₁n (l : LatticeLink X ι) : ‖(y₁ l : A)‖ ≤ x₀ :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_layerScale NeZero.one_le _)).trans (hy₁w l)
  -- the gauge-corrected fields, their logarithms at `W` and the normaliser quotient
  let Xf : FineField ι A L N K → LatticeLink X ι → unitary A := fun t ↦
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g'⁻¹ (twistField W₁ t)
  let Zf : FineField ι A L N K → FineField ι A L N K :=
    fun t l ↦ Unitary.argSelfAdjoint (Xf t l * star (W l))
  let R₀ : FineField ι A L N K → (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A :=
    fun t i z ↦ (towerNewNormalizer contourFamily W (twistField W y₁) i z)⁻¹ *
      levelGaugeN A L N K g'⁻¹ i z *
      (towerNewNormalizer contourFamily W₁ (twistField W₁ t) i z)⁻¹ *
      (levelGaugeN A L N K g'⁻¹ i z)⁻¹ * towerNewNormalizer contourFamily W (Xf t) i z
  have hXf0 : Xf 0 = twistField W y₁ := by
    change gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g'⁻¹
      (twistField W₁ 0) = _
    rw [twistField_zero, hW₁, gaugeTransform_inv_gaugeTransform]
  have hXfa (l : LatticeLink X ι) : AnalyticAt ℝ (fun t ↦ (Xf t l : A)) 0 := by
    simp only [Xf, gaugeTransform_apply, Submonoid.coe_mul]
    exact (analyticAt_const.mul (analyticAt_coe_twistField W₁ l 0)).mul analyticAt_const
  obtain ⟨hZfa, hZ0, hZtw, hsmall⟩ := chart W hXfa y₁ hXf0 fun l ↦ (hy₁n l).trans_lt hxra
  replace hZfa : AnalyticAt ℝ Zf 0 := hZfa
  replace hZ0 : Zf 0 = y₁ := hZ0
  have hR₀0 (i : ℕ) (z : ι → ZMod (towerSize L N i)) : R₀ 0 i z = 1 := by
    simp only [R₀, twistField_zero, towerNewNormalizer_self, hXf0, Pi.one_apply, inv_one,
      mul_one, mul_inv_cancel_right, inv_mul_cancel]
  have hR₀a : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      AnalyticAt ℝ (fun t ↦ (R₀ t i z : A)) 0 := by
    intro i hi z hz
    have h₂ := branch hN₃ hϱ₃ hg hΩ W₁ hβ₁ hf₃ hreg₁ (V := twistField W₁) (x := 0)
      (fun l ↦ analyticAt_coe_twistField W₁ l 0) 0 rfl (fun l ↦ by simp [hτ₃.le]) i hi z hz
    have h₃ := branch hN₃ hϱ₃ hg hΩ W hβ he₃ hreg (V := Xf) (x := 0) hXfa y₁ hXf0
      (fun l ↦ (hy₁w l).trans hxτ₃) i hi z hz
    simp only [R₀, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    exact ((analyticAt_const.mul
      (((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _).comp h₂)).mul
        analyticAt_const).mul h₃
  -- the branch of the new averages of `W₁` near `0`
  have hbr : ∀ᶠ t in 𝓝 (0 : FineField ι A L N K), ∀ (i : Fin (K + 1))
      (bd : ↥(retainedBonds L N K Ω i)),
      ‖(towerNewAverage contourFamily W₁ (twistField W₁ t) i bd.1 : A) -
        levelFieldN A L N K W₁ i bd.1‖ < 2 := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun bd ↦ ?_
    have hr := row (hN₄.trans (Nat.le_mul_of_pos_left N (NeZero.pos L))) hϱ₄ hg hΩ
      (Set.subset_univ _) hβ₁ hf₄ hreg₁ i bd
    exact (hr.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simp [towerNewAverage_self]))
  -- the open conditions at `0`
  have hct (l : LatticeLink X ι) : Continuous fun t : FineField ι A L N K ↦ (t l : A) :=
    continuous_subtype_val.comp (continuous_apply l)
  have hev : ∀ᶠ t in 𝓝 (0 : FineField ι A L N K),
      (∀ l, ‖((Xf t l * star (W l) : unitary A) : A) - 1‖ < 2 / Fintype.card n) ∧
      twistField W (Zf t) = Xf t ∧
      (∀ l, w l.site * ‖(Zf t l : A)‖ < 2 * x₀) ∧
      (∀ x, w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W (Zf t) x‖ < 2 * x₀) ∧
      (∀ l, w l.site * ‖(t l : A)‖ < τ₂) ∧
      ∀ (i : Fin (K + 1)) (z : ↥(levelSites L N K Ω i)), ‖(R₀ t i z : A) - 1‖ < x₀ := by
    have h₂ : ∀ᶠ t in 𝓝 (0 : FineField ι A L N K), ∀ l, w l.site * ‖(Zf t l : A)‖ < 2 * x₀ :=
      eventually_all.mpr fun l ↦ (continuousAt_const.mul
        ((hct l).continuousAt.comp hZfa.continuousAt).norm).eventually (gt_mem_nhds (by
          change w l.site * ‖(Zf 0 l : A)‖ < 2 * x₀
          rw [hZ0]
          linarith [hy₁w l]))
    have h₃ : ∀ᶠ t in 𝓝 (0 : FineField ι A L N K),
        ∀ x, w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W (Zf t) x‖ < 2 * x₀ :=
      eventually_all.mpr fun x ↦ (continuousAt_const.mul
        (analyticAt_backgroundDivergence (Pi.single · 1) W hZfa x).continuousAt.norm).eventually
        (gt_mem_nhds (by
          change w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W (Zf 0) x‖ < 2 * x₀
          rw [hZ0]
          linarith [hy₁d x]))
    have h₄ : ∀ᶠ t in 𝓝 (0 : FineField ι A L N K), ∀ l, w l.site * ‖(t l : A)‖ < τ₂ :=
      eventually_all.mpr fun l ↦ (continuousAt_const.mul (hct l).continuousAt.norm).eventually
        (gt_mem_nhds (by simp [hτ₂]))
    have h₅ : ∀ᶠ t in 𝓝 (0 : FineField ι A L N K),
        ∀ (i : Fin (K + 1)) (z : ↥(levelSites L N K Ω i)), ‖(R₀ t i z : A) - 1‖ < x₀ :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun z ↦
        (((hR₀a i (Nat.le_of_lt_succ i.2) z z.2).continuousAt.sub
          continuousAt_const).norm.eventually (gt_mem_nhds (by
            change ‖(R₀ 0 i z : A) - 1‖ < x₀
            rw [hR₀0]
            simpa using hx₀)))
    exact (hsmall _ fun l ↦ (hy₁n l).trans_lt hxn).and (hZtw.and (h₂.and (h₃.and (h₄.and h₅))))
  obtain ⟨O, hO, hOc⟩ := Filter.eventually_iff_exists_mem.mp hev
  let S := C ∩ O
  have hS : S ∈ 𝓝[C] (0 : FineField ι A L N K) := inter_mem_nhdsWithin C hO
  have hC0 : (0 : FineField ι A L N K) ∈ C := fun l ↦ by simp
  have hS0 : (0 : FineField ι A L N K) ∈ S := ⟨hC0, mem_of_mem_nhds hO⟩
  -- special unitary values
  let rng := (Matrix.specialUnitaryGroup.toUnitary (n := n)).range
  have hg'r (x : X) : g'⁻¹ x ∈ rng := by
    rw [Pi.inv_apply, ← hg']
    exact inv_mem (MonoidHom.mem_range.mpr ⟨g x, rfl⟩)
  have hφr (t : FineField ι A L N K) (ht : t ∈ C) (l : LatticeLink X ι) :
      Xf t l * star (W l) ∈ rng := by
    have hexp : selfAdjoint.expUnitary (t l) ∈ rng :=
      MonoidHom.mem_range.mpr ⟨Matrix.specialUnitaryGroup.expTracelessPart (t l),
        Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero (htr (ht l)).2⟩
    change g'⁻¹ l.site * (selfAdjoint.expUnitary (t l) * W₁ l) *
      (g'⁻¹ (l.target (Pi.single · 1)))⁻¹ * star (W l) ∈ rng
    rw [Unitary.star_eq_inv]
    exact mul_mem (mul_mem (mul_mem (hg'r _) (mul_mem hexp
      (MonoidHom.mem_range.mpr ⟨U₁ l, rfl⟩))) (inv_mem (hg'r _)))
        (inv_mem (MonoidHom.mem_range.mpr ⟨U₀ l, rfl⟩))
  have hZg (t : FineField ι A L N K) (ht : t ∈ S) (l : LatticeLink X ι) : (Zf t l : A) ∈ 𝔤 := by
    obtain ⟨s, hs⟩ := MonoidHom.mem_range.mp (hφr t ht.1 l)
    have hsu : ((Xf t l * star (W l) : unitary A) : A) ∈ SU := by
      rw [← hs]
      exact s.2
    exact hge (Matrix.mem_tracelessSelfAdjoint.mpr ⟨(Zf t l).2,
      Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt hsu ((hOc t ht.2).1 l)⟩)
  have hR₀r (t : FineField ι A L N K) (ht : t ∈ S) :
      ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, R₀ t i z ∈ rng := by
    intro i hi z hz
    obtain ⟨-, htw, hZt, -, htt, -⟩ := hOc t ht.2
    have h₁ : towerNewNormalizer contourFamily W (twistField W y₁) i z ∈ rng :=
      hnorm hN₂ hϱ₂ hg hΩ U₀ H β hβ he₂ hreg y₁ hy₁ (fun l ↦ (hy₁w l).trans (by linarith))
        i hi z hz
    have h₂ : towerNewNormalizer contourFamily W₁ (twistField W₁ t) i z ∈ rng :=
      hnorm hN₂ hϱ₂ hg hΩ U₁ H₁ β₁ hβ₁ hf₂ hreg₁ t ht.1 (fun l ↦ (htt l).le) i hi z hz
    have h₃ : towerNewNormalizer contourFamily W (twistField W (Zf t)) i z ∈ rng :=
      hnorm hN₂ hϱ₂ hg hΩ U₀ H β hβ he₂ hreg (Zf t) (hZg t ht) (fun l ↦ (hZt l).le.trans hxτ₂)
        i hi z hz
    rw [htw] at h₃
    have hl : levelGaugeN A L N K g'⁻¹ i z ∈ rng := by
      rw [levelGaugeN_eq _ hi]
      exact hg'r _
    exact mul_mem (mul_mem (mul_mem (mul_mem (inv_mem h₁) hl) (inv_mem h₂)) (inv_mem hl)) h₃
  -- the uniform Landau step at `W`
  have hz0 : ∀ Dt : ScaledSupData ℂ {x : X × κ // x.1 ∈ (univ : Finset X)} Empty ℂ,
      ‖ofFun Dt (0 : {x : X × κ // x.1 ∈ (univ : Finset X)} → ℂ)‖ = 0 := fun _ ↦ norm_zero
  obtain ⟨lf, V, hgph⟩ := graph hN₁ hϱ₁ hg hΩ U₀ H β hβ he₁ hreg Zf (fun _ ↦ 0) R₀
    (fun _ ↦ 2 * x₀) (fun _ ↦ x₀) S (by
      intro t ht
      obtain ⟨-, -, hZt, hdt, -, hRt⟩ := hOc t ht.2
      refine ⟨mul_nonneg zero_le_two hx₀.le, hx₀.le, ?_, hZg t ht, fun l ↦ (hZt l).le,
        fun x ↦ (hdt x).le, mulVec_zero _, star_zero _, hR₀r t ht,
        fun i hi z hz ↦ (hRt ⟨i, Nat.lt_succ_of_le hi⟩ ⟨z, hz⟩).le⟩
      simp only [hz0]
      linarith)
  -- the solution at `0` is `0`, with output `y₁`
  have hu0 (s₀ : selfAdjoint A) (h : (s₀ : A) = 0) : selfAdjoint.expUnitary (-s₀) = 1 := by
    rw [show s₀ = 0 from Subtype.ext h, neg_zero, selfAdjoint.expUnitary_zero]
  have hq0 (v : X → unitary A) (hv : ∀ x, v x = 1) : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      towerNormalizerQuotient contourFamily W v (twistField W (Zf 0)) i z = R₀ 0 i z := by
    intro i hi z _
    rw [show v = 1 from funext hv, hR₀0]
    simp [towerNormalizerQuotient, levelGaugeN_eq _ hi, gaugeTransform_one]
  have hout0 (v : X → unitary A) (hv : ∀ x, v x = 1) :
      (fun j ↦ Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (twistField W (Zf 0)) j * (W j)⁻¹)) = y₁ := by
    rw [show v = 1 from funext hv, gaugeTransform_one, hZ0]
    funext j
    change Unitary.argSelfAdjoint (selfAdjoint.expUnitary (y₁ j) * W j * (W j)⁻¹) = y₁ j
    rw [mul_inv_cancel_right]
    exact argSelfAdjoint_expUnitary ((hy₁n j).trans_lt hxπ)
  have hdiv0 (v : X → unitary A) (hv : ∀ x, v x = 1) :
      R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W
        (fun j ↦ Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) v (twistField W (Zf 0)) j * (W j)⁻¹)) q.1.1)) =
        0 := by
    rw [hout0 v hv]
    exact hy₁L
  obtain ⟨-, huniq, -, hV0, -, -, -, han⟩ := hgph 0 hS0
  have hm0 := huniq 0 ⟨mem_closedBall_self hα.le, by rw [toFun_zero, star_zero],
    fun i hi z hz ↦ hq0 _ (fun x ↦ hu0 _ (by simp)) i hi z hz,
    hdiv0 _ (fun x ↦ hu0 _ (by simp))⟩
  have hΨ0 : V 0 = y₁ := by
    rw [hV0, ← hm0]
    exact hout0 _ (fun x ↦ hu0 _ (by simp))
  have hVd : DifferentiableWithinAt ℝ V S 0 :=
    (han hZfa analyticAt_const hR₀a).2.differentiableWithinAt.mono (Set.subset_insert _ _)
  -- the gauge correction along the class
  have hex (t : FineField ι A L N K) : ∃ v : X → unitary A, t ∈ S →
      twistField W (V t) = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        v (Xf t) ∧ ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
          towerNormalizerQuotient contourFamily W v (Xf t) i z = R₀ t i z := by
    by_cases ht : t ∈ S
    · obtain ⟨⟨-, -, hT, -⟩, -, -, -, -, htw, -, -⟩ := hgph t ht
      rw [← (hOc t ht.2).2.1]
      exact ⟨_, fun _ ↦ ⟨htw, hT⟩⟩
    · exact ⟨1, fun h ↦ absurd h ht⟩
  choose h hh using hex
  exact isCriticalConfiguration_zero_of_background_normalizer hg hΩ hϱ₅
    isContourChoice_contourFamily W W₁ g' y₁ hW₁ τ hτ P C S hC0 hS V h hΨ0 hVd
    (fun t ht ↦ ⟨fun l ↦ (hgph t ht).2.2.2.2.1 l, (hh t ht).1, (hh t ht).2⟩) hbr hcrit

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_towerNewNormalizer_twistField_mem_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_towerNewNormalizer_twistField_mem_range

/-- info:
'LatticeGauge.LargeField.exists_isCriticalConfiguration_zero_of_recentred' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isCriticalConfiguration_zero_of_recentred
