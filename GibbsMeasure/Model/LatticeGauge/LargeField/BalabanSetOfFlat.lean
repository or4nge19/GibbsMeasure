/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOf
public import GibbsMeasure.Model.LatticeGauge.LargeField.LieMeanLocality

/-!
# The flat pair lies in Bałaban's spaces for two-block-local one-step maps

The witness of `balabanSetOf` and `BalabanParameters.analyticityDomainsOf` away from the
double-contour average (0.4) (where `one_mem_balabanSet`, `flatPair_mem_analyticityDomains` and the
`rfl` bridges are the witness): for one-step maps `A` that read on a coarse link only the links
with both end points in the two blocks of the link (the hypothesis of
`mixedData_congr_of_meets_of_twoBlock`), the flat pair `(1, 0)` lies in Bałaban's spaces whose
tower condition (iv) is read through `A`; in particular for [CA]'s Lie-mean `𝓜` at every threshold
(`lieMeanExtendedBlockAverageMap_apply_congr`).

* `plaquetteHolonomy_eq_one_of_isDomainMinimiser_mixedData_one`: a minimiser on the domain for
  the data by `A` of the flat field is flat on the plaquettes contained in `Ω₀`, for every `A`.
* `one_mem_balabanSetOf_of_twoBlock`, `one_mem_balabanSetOf_lieMean`.
* `BalabanParameters.flatPair_mem_analyticityDomainsOf_lieMean`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **A minimiser for the data of the flat field by the one-step maps `A` is flat on the domain**,
for every `A`: the flat field has these data, so the action of the minimiser on `Ω 0` is `0`
(`domainWilsonAction_one`), and every plaquette contained in `Ω 0` has trivial holonomy; for every
link observable `S` vanishing at the flat field. At (0.4) it is
`plaquetteHolonomy_eq_one_of_isDomainMinimiser`. -/
theorem plaquetteHolonomy_eq_one_of_isDomainMinimiser_mixedData_one [Nonempty n] {ε₀ : ℝ}
    (hε₀ : 0 < ε₀)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {W : LevelField ι n L N K}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hW : IsDomainMinimiser S (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K)))
      (fun i b ↦ mixedData Ω 1 i b A) W A) (hS : ∀ l, S 1 l = 0)
    {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K)))) :
    plaquetteHolonomy (Pi.single · 1) (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) p =
      1 := by
  have h0 : domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) W = 0 :=
    le_antisymm ((hW.2.2 1 (one_mem_preimage_domainRegularSet hS Ω K _ (fun _ _ ↦ hε₀)
        fun _ _ ↦ hε₀)
      rfl).trans
      (domainWilsonAction_one _).le) (domainWilsonAction_nonneg _ W)
  unfold domainWilsonAction at h0
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ ?_).1 h0 p (Finset.mem_univ p)
  · simp only [hp, ↓reduceIte] at hterm
    rw [plaquetteHolonomy_toUnits, eq_one_of_normalizedWilsonEnergy_eq_zero hterm, map_one]
  · split_ifs
    exacts [normalizedWilsonEnergy_nonneg _, le_rfl]

/-- **Witness of `balabanSetOf` for two-block-local one-step maps**: the flat pair `(1, 0)` lies in
Bałaban's spaces whose tower condition (iv) is read through `A`, for positive constants, separation
`ϱ ≥ L` and big blocks `M₁` dividing the cubes `M L^j` of `X`, whenever each `A j` on a coarse link
reads only the links with both end points in the two blocks of the link: every axial continuation
is flat at `0` (a minimiser for the flat data has zero action), and so is every real axial
minimiser for a field equal to `1` on the links meeting `X`, whose data by `A` are those of the flat
field (DATA-X for such maps, `mixedData_congr_of_meets_of_twoBlock`). -/
theorem one_mem_balabanSetOf_of_twoBlock [Nonempty n] {ε₀ ϱ b α₀ α₁ : ℝ} {M₁ M j : ℕ}
    {side : ℕ → ℕ} {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))} (hε₀ : 0 < ε₀)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hb : 0 < b) (hϱ : (L : ℝ) ≤ ϱ) (hM : M₁ ∣ M * L ^ j)
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c) :
    ((1, 0) : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) ∈
      balabanSetOf L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc A := by
  set Ξ := domainSites (towerSize L N K) M L j Xc with hΞ
  have hξ : 0 < levelSpacing L j := levelSpacing_pos (NeZero.pos L) j
  have hc : 0 < α₀ * levelSpacing L j ^ 2 := by positivity
  have hϱ0 : 0 ≤ ϱ := le_trans (Nat.cast_nonneg L) hϱ
  -- a plaquette meeting `X̃^{-2}` is contained in `Ω 0 = X`
  have hin (m : ℕ) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (hp : p.Meets (Pi.single · 1) (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j)
        (cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))))) :
      p.corners (Pi.single · 1) ⊆
        (maximalDomainsUpTo L N K M₁ ϱ Ξ m 0 : Set (ι → ZMod (towerSize L N K))) := by
    rw [coe_maximalDomainsUpTo_zero M₁ ϱ Ξ m]
    exact LatticePlaquette.corners_subset_cubeSites_of_meets
      (hp.mono (cubeSites_mono _ _ (cubeInterior_anti (by norm_num) _)))
  refine ⟨1, fun _ ↦ Subgroup.one_mem _, 1, 0, ?_, fun m hm1 hmj ↦ ⟨fun F hF ↦ ?_,
    fun V hV W hW ↦ ?_⟩⟩
  · rw [pairGaugeTransform_one]
    refine ⟨fun _ ↦ (specialUnitarySubgroup n).one_mem, fun l _ ↦ ⟨zero_mem _, ?_⟩,
      ⟨plaquettesNearOne_one _ hc, hasCubeGauge_one _ hb⟩,
      ⟨fun l _ ↦ by simpa using hα₁, fun l ν _ ↦ by simpa using hα₁⟩,
      fun p _ ↦ by simpa [plaquetteHolonomy, squareHolonomy] using hc,
      fun l _ ↦ ⟨zero_mem _, by simpa using hα₀⟩⟩
    rw [twistedField_zero]
    simp
  · have hc₂ : 0 < α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
      positivity
    rw [twistParam_zero]
    obtain ⟨W, hW, hFW⟩ := hF.2 0 (zero_mem_twistTube _ _ hα₁ Ξ) (fun _ ↦ Submodule.zero_mem _) 1
      (fun l _ ↦ by rw [twistedField_coe_zero]; simp)
    refine (towerBounds_congr _ _ _ _ (closedStar_subset_iff.2 (hin m)) fun l hl ↦
      Units.ext ((hFW l hl).trans (coe_toUnits_toUnitaryLevelField W l).symm)).2 ?_
    exact towerBounds_of_flat _ _ hc hc₂
      fun p hp ↦ plaquetteHolonomy_eq_one_of_isDomainMinimiser_mixedData_one hε₀ hW.1
        (fun l ↦ plaquetteDivergence_one _ _ l) (hin m p hp)
  · have hc₂ : 0 < α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
      positivity
    -- the maximal subsequence of `X` is a domain sequence (`X` is a union of cubes of side `M₁`)
    have hΞ' : ∀ x y : ι → ZMod (towerSize L N K), (∀ μ, (x μ).val / M₁ = (y μ).val / M₁) →
        x ∈ Ξ → y ∈ Ξ := by
      obtain ⟨c, hc⟩ := hM
      intro x y hxy hx
      have hidx : cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) y =
          cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) x := by
        funext μ
        simp only [cubeIndex, hc, ← Nat.div_div_eq_div_mul, hxy μ]
      change cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) y ∈
        (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))
      rw [hidx]
      exact hx
    have hΩ : IsDomainSequence L N K M₁ ϱ (maximalDomainsUpTo L N K M₁ ϱ Ξ m) := by
      unfold maximalDomainsUpTo
      refine isDomainSequence_truncatedDomains (isDomainSequence_maximalDomains hϱ0 ?_) m
      intro x y hxy hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hΞ' x y (by simpa using hxy) hx
    -- DATA-X for `A`: the data of `V` are those of the flat field
    have hV1 : ∀ l, l.Meets (Pi.single · 1)
        (maximalDomainsUpTo L N K M₁ ϱ Ξ m 0 : Set (ι → ZMod (towerSize L N K))) →
          V l = (1 : LevelField ι n L N K) l := by
      intro l hl
      rw [coe_maximalDomainsUpTo_zero] at hl
      exact Subtype.ext (by simpa using toUnitaryLevelField_eq_iff.1 (hV l hl))
    rw [mixedData_congr_of_meets_of_twoBlock hΩ hϱ hA hV1] at hW
    exact towerBounds_of_flat _ _ hc hc₂
      fun p hp ↦ plaquetteHolonomy_eq_one_of_isDomainMinimiser_mixedData_one hε₀ hW.1
        (fun l ↦ plaquetteDivergence_one _ _ l) (hin m p hp)

/-- **Witness at [CA]'s Lie mean**: the flat pair lies in Bałaban's spaces whose tower condition
(iv) is read through `𝓜 = lieMeanExtendedBlockAverageMap ω L` on every level, at every threshold
`ω` (two-block locality: `lieMeanExtendedBlockAverageMap_apply_congr`). -/
theorem one_mem_balabanSetOf_lieMean [Nonempty n] {ε₀ ϱ b α₀ α₁ : ℝ} {M₁ M j : ℕ}
    {side : ℕ → ℕ} {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))} (hε₀ : 0 < ε₀)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hb : 0 < b) (hϱ : (L : ℝ) ≤ ϱ) (hM : M₁ ∣ M * L ^ j)
    (ω : ℝ) :
    ((1, 0) : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) ∈
      balabanSetOf L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc
        (fun j ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N j)) :=
  one_mem_balabanSetOf_of_twoBlock hε₀ hα₀ hα₁ hb hϱ hM
    (fun j _ _ _ hV ↦ lieMeanExtendedBlockAverageMap_apply_congr (N := towerSize L N j) hV)

end LargeField

/-- **The flat pair lies in Bałaban's domains of [CA]'s Lie mean** (`one_mem_balabanSetOf_lieMean`)
when `ε₀` and the constants of (1.12)–(1.14) are positive, `L ≤ R₁` and `M₁ ≤ M`, at every
threshold `ω`: the hypotheses of `BalabanParameters.flatPair_mem_analyticityDomains`. -/
theorem BalabanParameters.flatPair_mem_analyticityDomainsOf_lieMean {N L : ℕ} [NeZero N]
    [NeZero L] (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') (ω : ℝ)
    (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))) :
    flatPair _ _ _ ∈ 𝔭.analyticityDomainsOf N L p
      (fun j ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L 2 j)) j Xc := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hLm : (0 : ℝ) < ((L ^ 𝔭.m' : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)
  exact LargeField.one_mem_balabanSetOf_lieMean hε₀ h𝔭.2.2 h𝔭.2.1
    (mul_pos (mul_pos (mul_pos h𝔭.1 hL) hLm) h𝔭.2.2) hr₁ ((pow_dvd_pow L hm₁).mul_right _) ω

end LatticeGauge
