/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurrentRemainder
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinearizingBackground
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogLie
public import Mathlib.Algebra.Lie.Classical
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogMul
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLipschitz
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# Stability of the regularity class under twists: the logarithmic jets

T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985), 389
(CMP 99b), p. 396–397: if `U` satisfies the regularity conditions (3.35)–(3.36) (on every class
cube a gauge `u` with `U^u = e^{i η A}` and small value, gradient and curl-curl `∂⋆∂A`) and the
twist `U′ = e^{i η A′}` satisfies (3.37)–(3.38) (value, covariant gradient and covariant
curl-curl `D_U⋆ D_U A′`), then `U′U` satisfies (3.35)–(3.36) with `α₀` replaced by
`O(1)(α₀ + α₁)`. Bałaban defers the proof to "another paper"; it is reconstructed in rs17 §53.

* `regularTwist_log_jet_bounds` (rs17 (53.1) ⇒ (53.2)): the frame form, for
  `b = -i log (e^{i z} e^{i a})` (`mulChart`), with constants depending on `A` and `d` only,
  uniform in the lattice, the spacing and the set of sites.
* `twistedField_regularJet`: the class statement on one cube, in the gauge `u` of (3.35)
  (`gaugeTransform_twistedField`, `covariantGrad_gaugeTransform`, `curlAdjointCurl_gaugeTransform`,
  `curlAdjointCurl_congr_background`), with `B` in every closed, `Ad_u`-invariant complex Lie
  subalgebra `𝔤c` containing `Y` and `A′` (`NormedSpace.exists_localLog_exp_mul_exp_mem`); the
  `SU(n)` witness `twistedField_regularJet_traceless` (`𝔰𝔩(n, ℂ)`).
* Ingredients: the flat curl-curl through first differences (`norm_covariantCurlAdjoint_one_le`,
  rs17 (53.7)); the covariant minus the flat curl-curl
  (`norm_covariantCurlAdjoint_sub_covariantCurlAdjoint_one_le`, (53.4)–(53.5)); the Lipschitz bound
  of the BCH defect (`NormedSpace.exists_norm_localLog_exp_mul_exp_sub_sub_le`, (53.6)).
* The current clause (rs17 (53.10a)): `current_le_of_local_log_jet`,
  `norm_current_le_of_local_log_jet` (`norm_currentRemainder_le_scaled` at the flat background; the
  frame removed by `norm_current_gaugeTransform`). The plaquette clause (53.8) is
  `norm_plaquetteHolonomy_expField_sub_one_le_curl` on the jets (the curl of a square is a
  difference of two first differences); it is not restated here.

**Not here.** The membership of the critical branch in the class (rs17 §53.5, (53.11): the
dual-scale multiplier bound, Divergences D-l), which these theorems take as jet hypotheses; the
assembly into `domainRegularSet` (`mem_domainRegularSet_iff`, consumer side).
-/

@[expose] public section

open NormedSpace
open Complex (I)

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### Conjugations -/

/-- `‖u z u⋆ - v z v⋆‖ ≤ 2 ‖u - v‖ ‖z‖`. -/
theorem norm_unitaryConj_sub_unitaryConj_le (u v : unitary A) (z : A) :
    ‖unitaryConj u z - unitaryConj v z‖ ≤ 2 * ‖(u : A) - v‖ * ‖z‖ := by
  have e : unitaryConj u z - unitaryConj v z =
      ((u : A) - v) * z * star (u : A) + (v : A) * z * star ((u : A) - v) := by
    rw [unitaryConj_apply, unitaryConj_apply, star_sub]
    noncomm_ring
  have h₁ : ‖((u : A) - v) * z * star (u : A)‖ ≤ ‖(u : A) - v‖ * ‖z‖ := by
    rw [show star (u : A) = ((star u : unitary A) : A) from rfl, CStarRing.norm_mul_coe_unitary]
    exact norm_mul_le _ _
  have h₂ : ‖(v : A) * z * star ((u : A) - v)‖ ≤ ‖z‖ * ‖(u : A) - v‖ := by
    rw [mul_assoc, CStarRing.norm_coe_unitary_mul]
    exact (norm_mul_le _ _).trans_eq (by rw [norm_star])
  rw [e]
  linarith [norm_add_le (((u : A) - v) * z * star (u : A)) ((v : A) * z * star ((u : A) - v))]

/-- The defects `D(u, y) = u y u⋆ - y` of two conjugations:
`‖D(u, y) - D(u′, y′)‖ ≤ 2 ‖u - u′‖ ‖y‖ + 2 ‖u′ - 1‖ ‖y - y′‖`. -/
theorem norm_unitaryConj_sub_sub_unitaryConj_sub_le (u u' : unitary A) (y y' : A) :
    ‖(unitaryConj u y - y) - (unitaryConj u' y' - y')‖ ≤
      2 * ‖(u : A) - u'‖ * ‖y‖ + 2 * ‖(u' : A) - 1‖ * ‖y - y'‖ := by
  have e : (unitaryConj u y - y) - (unitaryConj u' y' - y') =
      (unitaryConj u y - unitaryConj u' y) + (unitaryConj u' (y - y') - (y - y')) := by
    rw [map_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_unitaryConj_sub_unitaryConj_le u u' y)
    (norm_unitaryConj_sub_le u' (y - y')))

theorem norm_coe_inv_unitary_sub_one (u : unitary A) : ‖((u⁻¹ : unitary A) : A) - 1‖ =
    ‖(u : A) - 1‖ := by
  have h : star ((u : A) - 1) = star (u : A) - 1 := by rw [star_sub, star_one]
  rw [← Unitary.star_eq_inv, Unitary.coe_star, ← h, norm_star]

/-! ### Scalings of the jets -/

section Scaling

variable [AddCommGroup X] (e : ι → X)

theorem mul_norm_latticeGrad {η : ℝ} (hη : 0 < η) (Y : LatticeLink X ι → A) (ν : ι)
    (l : LatticeLink X ι) :
    η * ‖latticeGrad e η Y ν l‖ = ‖Y ⟨l.site + e ν, l.dir⟩ - Y l‖ := by
  rw [latticeGrad_apply, norm_smul, norm_inv, Real.norm_of_nonneg hη.le, ← mul_assoc,
    mul_inv_cancel₀ hη.ne', one_mul]

theorem mul_norm_covariantGrad {η : ℝ} (hη : 0 < η) (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
    η * ‖covariantGrad e η W Y ν l‖ =
      ‖unitaryConj (W ⟨l.site, ν⟩) (Y ⟨l.site + e ν, l.dir⟩) - Y l‖ := by
  rw [← smul_covariantGrad e hη.ne', norm_smul, Real.norm_of_nonneg hη.le]

variable [Fintype ι] [LinearOrder ι]

theorem pow_three_mul_norm_curlAdjointCurl {η : ℝ} (hη : 0 < η) (W : LatticeLink X ι → unitary A)
    (h : LatticeLink X ι → A) (l : LatticeLink X ι) :
    η ^ 3 * ‖curlAdjointCurl e W η h l‖ =
      ‖covariantCurlAdjoint e W (covariantExtCurl e W h) l‖ := by
  rw [curlAdjointCurl, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

end Scaling

/-! ### The curl-curl through first differences -/

section Curl

variable [AddCommGroup X] [Fintype ι] [LinearOrder ι] (e : ι → X)

/-- **The flat curl-curl is bounded by the first differences**: `‖d₁⋆ d₁ h‖ ≤ 4 d g` at a link
whose staple sites lie in `S`, if every first difference `h(l′ + e ν) - h(l′)` with both sites in
`S` is at most `g` (rs17 (53.7)): each component is a sum over `ν` of two backward differences of
first differences. -/
theorem norm_covariantCurlAdjoint_one_le {S : Set X} {h : LatticeLink X ι → A} {g : ℝ}
    (hg : ∀ ν (l' : LatticeLink X ι), l'.site ∈ S → l'.site + e ν ∈ S →
      ‖h ⟨l'.site + e ν, l'.dir⟩ - h l'‖ ≤ g)
    (l : LatticeLink X ι)
    (hS : ∀ ν, l.site ∈ S ∧ l.site + e l.dir ∈ S ∧ l.site + e ν ∈ S ∧ l.site - e ν ∈ S ∧
      l.site + e l.dir - e ν ∈ S) :
    ‖covariantCurlAdjoint e (1 : LatticeLink X ι → unitary A)
        (covariantExtCurl e (1 : LatticeLink X ι → unitary A) h) l‖ ≤ Fintype.card ι * (4 * g) := by
  rw [covariantCurlAdjoint_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  obtain ⟨hx, hxμ, hxν, hxν', hxμν⟩ := hS ν
  set x := l.site
  set μ := l.dir
  have hc : x - e ν + e ν = x := sub_add_cancel _ _
  have hc' : x + e μ - e ν + e ν = x + e μ := sub_add_cancel _ _
  have e₁ := hg ν ⟨x - e ν, μ⟩ hxν' (by rw [hc]; exact hx)
  have e₂ := hg ν ⟨x + e μ - e ν, ν⟩ hxμν (by rw [hc']; exact hxμ)
  have e₃ := hg ν ⟨x, μ⟩ hx hxν
  have e₄ := hg ν ⟨x - e ν, ν⟩ hxν' (by rw [hc]; exact hx)
  simp only [hc, hc'] at e₁ e₂ e₄
  have key : skewPlaquette (covariantExtCurl e (1 : LatticeLink X ι → unitary A) h) x μ ν -
      unitaryConj ((1 : LatticeLink X ι → unitary A) ⟨x - e ν, ν⟩)⁻¹
        (skewPlaquette (covariantExtCurl e (1 : LatticeLink X ι → unitary A) h) (x - e ν) μ ν) =
      (h ⟨x, μ⟩ - h ⟨x - e ν, μ⟩) + (h ⟨x + e μ, ν⟩ - h ⟨x + e μ - e ν, ν⟩) -
        (h ⟨x + e ν, μ⟩ - h ⟨x, μ⟩) - (h ⟨x, ν⟩ - h ⟨x - e ν, ν⟩) := by
    simp only [skewPlaquette_covariantExtCurl, covariantSquareCurl_apply, Pi.one_apply, inv_one,
      unitaryConj_one_apply, hc, show x - e ν + e μ = x + e μ - e ν by abel]
    abel
  rw [key]
  have h4 (p q r s : A) : ‖p + q - r - s‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ + ‖s‖ :=
    (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) _)
  linarith [h4 (h ⟨x, μ⟩ - h ⟨x - e ν, μ⟩) (h ⟨x + e μ, ν⟩ - h ⟨x + e μ - e ν, ν⟩)
    (h ⟨x + e ν, μ⟩ - h ⟨x, μ⟩) (h ⟨x, ν⟩ - h ⟨x - e ν, ν⟩)]

/-- **The covariant curl-curl minus the flat one** (rs17 (53.4)–(53.5)): at a link whose staple
sites lie in `S`, if on `S` the background is within `ε` of `1` with first differences at most
`δ`, and the field `h` has values at most `r`, flat first differences at most `g` and covariant
first differences at most `γ`, then
`‖D_W⋆ T_W h - d₁⋆ d₁ h‖ ≤ d (4 ε γ + 4 (δ r + ε g))`. Only first differences of `W` and `h`
occur. -/
theorem norm_covariantCurlAdjoint_sub_covariantCurlAdjoint_one_le
    (W : LatticeLink X ι → unitary A) {S : Set X} {h : LatticeLink X ι → A} {ε δ r g γ : ℝ}
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ S → ‖(W l' : A) - 1‖ ≤ ε)
    (hWg : ∀ ν (l' : LatticeLink X ι), l'.site ∈ S → l'.site + e ν ∈ S →
      ‖(W ⟨l'.site + e ν, l'.dir⟩ : A) - W l'‖ ≤ δ)
    (hh : ∀ l' : LatticeLink X ι, l'.site ∈ S → ‖h l'‖ ≤ r)
    (hhg : ∀ ν (l' : LatticeLink X ι), l'.site ∈ S → l'.site + e ν ∈ S →
      ‖h ⟨l'.site + e ν, l'.dir⟩ - h l'‖ ≤ g)
    (hhc : ∀ ν (l' : LatticeLink X ι), l'.site ∈ S →
      ‖unitaryConj (W ⟨l'.site, ν⟩) (h ⟨l'.site + e ν, l'.dir⟩) - h l'‖ ≤ γ)
    (l : LatticeLink X ι)
    (hS : ∀ ν, l.site ∈ S ∧ l.site + e l.dir ∈ S ∧ l.site + e ν ∈ S ∧ l.site - e ν ∈ S ∧
      l.site + e l.dir - e ν ∈ S) :
    ‖covariantCurlAdjoint e W (covariantExtCurl e W h) l -
        covariantCurlAdjoint e (1 : LatticeLink X ι → unitary A)
          (covariantExtCurl e (1 : LatticeLink X ι → unitary A) h) l‖ ≤
      Fintype.card ι * (4 * ε * γ + 4 * (δ * r + ε * g)) := by
  rw [covariantCurlAdjoint_apply, covariantCurlAdjoint_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  obtain ⟨hx, hxμ, hxν, hxν', hxμν⟩ := hS ν
  set x := l.site
  set μ := l.dir
  have hc : x - e ν + e ν = x := sub_add_cancel _ _
  have hc' : x + e μ - e ν + e ν = x + e μ := sub_add_cancel _ _
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hW ⟨x, μ⟩ hx)
  have hr : 0 ≤ r := (norm_nonneg _).trans (hh ⟨x, μ⟩ hx)
  set c := covariantSquareCurl e W h (x - e ν) μ ν
  set u := W ⟨x - e ν, ν⟩
  have key : (skewPlaquette (covariantExtCurl e W h) x μ ν -
        unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (skewPlaquette (covariantExtCurl e W h) (x - e ν) μ ν)) -
      (skewPlaquette (covariantExtCurl e (1 : LatticeLink X ι → unitary A) h) x μ ν -
        unitaryConj ((1 : LatticeLink X ι → unitary A) ⟨x - e ν, ν⟩)⁻¹
          (skewPlaquette (covariantExtCurl e (1 : LatticeLink X ι → unitary A) h) (x - e ν) μ ν)) =
      ((unitaryConj (W ⟨x, μ⟩) (h ⟨x + e μ, ν⟩) - h ⟨x + e μ, ν⟩) -
          (unitaryConj (W ⟨x - e ν, μ⟩) (h ⟨x + e μ - e ν, ν⟩) - h ⟨x + e μ - e ν, ν⟩)) -
        ((unitaryConj (W ⟨x, ν⟩) (h ⟨x + e ν, μ⟩) - h ⟨x + e ν, μ⟩) -
          (unitaryConj u (h ⟨x, μ⟩) - h ⟨x, μ⟩)) -
        (unitaryConj u⁻¹ c - c) := by
    simp only [skewPlaquette_covariantExtCurl, c, u]
    simp only [covariantSquareCurl_apply, Pi.one_apply, inv_one, unitaryConj_one_apply, hc,
      show x - e ν + e μ = x + e μ - e ν by abel]
    abel
  rw [key]
  -- the three pieces
  have hc₀ : ‖c‖ ≤ 2 * γ := by
    have h₁ := hhc μ ⟨x - e ν, ν⟩ hxν'
    have h₂ := hhc ν ⟨x - e ν, μ⟩ hxν'
    have e₀ := smul_covariantGrad_sub_eq_covariantSquareCurl e W one_ne_zero h (x - e ν) μ ν
    rw [smul_covariantGrad e one_ne_zero, smul_covariantGrad e one_ne_zero] at e₀
    simp only at e₀ h₁ h₂
    rw [show c = _ from e₀.symm]
    linarith [norm_sub_le (unitaryConj (W ⟨x - e ν, μ⟩) (h ⟨x - e ν + e μ, ν⟩) - h ⟨x - e ν, ν⟩)
      (unitaryConj (W ⟨x - e ν, ν⟩) (h ⟨x - e ν + e ν, μ⟩) - h ⟨x - e ν, μ⟩)]
  have p₃ : ‖unitaryConj u⁻¹ c - c‖ ≤ 4 * ε * γ := by
    refine (norm_unitaryConj_sub_le _ _).trans ?_
    rw [norm_coe_inv_unitary_sub_one]
    have hu := hW ⟨x - e ν, ν⟩ hxν'
    nlinarith [norm_nonneg c, norm_nonneg ((u : A) - 1)]
  have p₁ := norm_unitaryConj_sub_sub_unitaryConj_sub_le (W ⟨x, μ⟩) (W ⟨x - e ν, μ⟩)
    (h ⟨x + e μ, ν⟩) (h ⟨x + e μ - e ν, ν⟩)
  have p₂ := norm_unitaryConj_sub_sub_unitaryConj_sub_le (W ⟨x, ν⟩) u (h ⟨x + e ν, μ⟩) (h ⟨x, μ⟩)
  have g₁ := hWg ν ⟨x - e ν, μ⟩ hxν' (by rw [hc]; exact hx)
  have g₂ := hWg ν ⟨x - e ν, ν⟩ hxν' (by rw [hc]; exact hx)
  have g₃ := hhg ν ⟨x + e μ - e ν, ν⟩ hxμν (by rw [hc']; exact hxμ)
  have g₄ := hhg ν ⟨x, μ⟩ hx hxν
  simp only [hc, hc'] at g₁ g₂ g₃ g₄
  have v₁ := hh ⟨x + e μ, ν⟩ hxμ
  have v₂ := hh ⟨x + e ν, μ⟩ hxν
  have w₁ := hW ⟨x - e ν, μ⟩ hxν'
  have w₂ := hW ⟨x - e ν, ν⟩ hxν'
  have q₁ : ‖(unitaryConj (W ⟨x, μ⟩) (h ⟨x + e μ, ν⟩) - h ⟨x + e μ, ν⟩) -
      (unitaryConj (W ⟨x - e ν, μ⟩) (h ⟨x + e μ - e ν, ν⟩) - h ⟨x + e μ - e ν, ν⟩)‖ ≤
      2 * δ * r + 2 * ε * g := by
    refine p₁.trans ?_
    have := mul_le_mul g₁ v₁ (norm_nonneg _) ((norm_nonneg _).trans g₁)
    have := mul_le_mul w₁ g₃ (norm_nonneg _) hε
    linarith
  have q₂ : ‖(unitaryConj (W ⟨x, ν⟩) (h ⟨x + e ν, μ⟩) - h ⟨x + e ν, μ⟩) -
      (unitaryConj u (h ⟨x, μ⟩) - h ⟨x, μ⟩)‖ ≤ 2 * δ * r + 2 * ε * g := by
    refine p₂.trans ?_
    have := mul_le_mul g₂ v₂ (norm_nonneg _) ((norm_nonneg _).trans g₂)
    have := mul_le_mul w₂ g₄ (norm_nonneg _) hε
    linarith
  have h3 (p q s : A) : ‖p - q - s‖ ≤ ‖p‖ + ‖q‖ + ‖s‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  linarith [h3 ((unitaryConj (W ⟨x, μ⟩) (h ⟨x + e μ, ν⟩) - h ⟨x + e μ, ν⟩) -
          (unitaryConj (W ⟨x - e ν, μ⟩) (h ⟨x + e μ - e ν, ν⟩) - h ⟨x + e μ - e ν, ν⟩))
    ((unitaryConj (W ⟨x, ν⟩) (h ⟨x + e ν, μ⟩) - h ⟨x + e ν, μ⟩) -
          (unitaryConj u (h ⟨x, μ⟩) - h ⟨x, μ⟩)) (unitaryConj u⁻¹ c - c)]

end Curl

/-! ### Gauge covariance of the covariant jets -/

section Gauge

variable [AddCommGroup X] (e : ι → X) (u : X → unitary A) (U : LatticeLink X ι → unitary A)

/-- **Gauge covariance of the covariant gradient**: `∇_{U^u}(R(u) h) = R(u) ∇_U h`. -/
theorem covariantGrad_gaugeTransform (ξ : ℝ) (h : LatticeLink X ι → A) (ν : ι)
    (l : LatticeLink X ι) :
    covariantGrad e ξ (gaugeTransform LatticeLink.site (LatticeLink.target e) u U)
        (frameConjC u h) ν l = unitaryConj (u l.site) (covariantGrad e ξ U h ν l) := by
  rw [covariantGrad_apply, covariantGrad_apply, ← unitaryConj_apply, ← unitaryConj_apply,
    map_smul, map_sub]
  simp only [frameConjC_apply, gaugeTransform_apply, LatticeLink.target_mk,
    ← unitaryConj_mul_apply, inv_mul_cancel_right]

/-- **Gauge covariance of the covariant curl of a square**: `T_{U^u}(R(u) h) = Ad_{u(x)} T_U h`. -/
theorem covariantSquareCurl_gaugeTransform (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covariantSquareCurl e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U)
        (frameConjC u h) x μ ν = unitaryConj (u x) (covariantSquareCurl e U h x μ ν) := by
  simp only [covariantSquareCurl_apply, frameConjC_apply, gaugeTransform_apply,
    LatticeLink.target_mk, map_add, map_sub, ← unitaryConj_mul_apply, inv_mul_cancel_right]

/-- **The gauge transform of a twisted configuration** (CMP 99b (3.28)–(3.29)):
`(U′U)^u = exp (i ξ R(u) A′) U^u`, `R(u) = frameConjC u`. -/
theorem gaugeTransform_twistedField (ξ : ℝ) (A' : LatticeLink X ι → A) (l : LatticeLink X ι) :
    gaugeTransform LatticeLink.site (LatticeLink.target e) (Unitary.toUnits ∘ u)
        (twistedField ξ A' U) l =
      expField (frameConjC u fun l ↦ (ξ : ℂ) • A' l) l *
        Unitary.toUnits (gaugeTransform LatticeLink.site (LatticeLink.target e) u U l) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hinv (v : unitary A) : (((Unitary.toUnits v)⁻¹ : Aˣ) : A) = star (v : A) := by
    rw [← map_inv, Unitary.val_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]
  have hc : I • unitaryConj (u l.site) ((ξ : ℂ) • A' l) =
      ((Unitary.toUnits (u l.site) : Aˣ) : A) * ((ξ : ℂ) • I • A' l) *
        (((Unitary.toUnits (u l.site))⁻¹ : Aˣ) : A) := by
    rw [hinv, Unitary.val_toUnits_apply, unitaryConj_apply]
    simp only [mul_smul_comm, smul_mul_assoc]
    exact smul_comm _ _ _
  ext
  rw [gaugeTransform_apply, gaugeTransform_apply]
  simp only [Units.val_mul]
  rw [coe_expField, frameConjC_apply, hc, NormedSpace.exp_units_conj]
  simp only [twistedField, Function.comp_apply, Units.val_mul, coe_expUnit, hinv,
    Unitary.val_toUnits_apply, map_mul, map_inv]
  simp only [mul_assoc]
  rw [← mul_assoc (star (u l.site : A)) (u l.site : A), Unitary.coe_star_mul_self, one_mul]

variable [Fintype ι] [LinearOrder ι]

/-- **Gauge covariance of the curl-curl**: `D_{U^u}⋆ D_{U^u} (R(u) h) = R(u) D_U⋆ D_U h`. -/
theorem curlAdjointCurl_gaugeTransform (ξ : ℝ) (h : LatticeLink X ι → A) (l : LatticeLink X ι) :
    curlAdjointCurl e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) ξ
        (frameConjC u h) l = unitaryConj (u l.site) (curlAdjointCurl e U ξ h l) := by
  rw [curlAdjointCurl_eq, curlAdjointCurl_eq, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [covariantSquareCurl_gaugeTransform, covariantSquareCurl_gaugeTransform, map_sub]
  congr 1
  simp only [gaugeTransform_apply, LatticeLink.target_mk, sub_add_cancel, ← unitaryConj_mul_apply]
  congr 1
  group

/-- **The curl-curl at `l` reads the background on the links at `l.site` and `l.site - e ν`.** -/
theorem curlAdjointCurl_congr_background {W W' : LatticeLink X ι → unitary A} {S : Set X}
    (hW : ∀ l' : LatticeLink X ι, l'.site ∈ S → W l' = W' l') (ξ : ℝ) (h : LatticeLink X ι → A)
    (l : LatticeLink X ι) (hS : ∀ ν, l.site ∈ S ∧ l.site - e ν ∈ S) :
    curlAdjointCurl e W ξ h l = curlAdjointCurl e W' ξ h l := by
  rw [curlAdjointCurl_eq, curlAdjointCurl_eq]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  obtain ⟨hx, hxν⟩ := hS ν
  simp only [covariantSquareCurl_apply]
  rw [hW ⟨l.site, l.dir⟩ hx, hW ⟨l.site, ν⟩ hx, hW ⟨l.site - e ν, l.dir⟩ hxν,
    hW ⟨l.site - e ν, ν⟩ hxν]

end Gauge

/-! ### The jets of the logarithm of a twisted frame -/

section Jet

variable [Fintype ι] [LinearOrder ι]

variable (ι A) in
/-- **rs17 (53.1) ⇒ (53.2)**, the jets of `b = -i log (e^{i z} e^{i a})` (`mulChart a z`): there
are `ρ > 0` and `C`, depending on `A` and `d = card ι` only, such that for `0 < η ≤ ℓ`,
`0 ≤ r₀, r₁ ≤ ρ`, on every lattice and every set of sites `S`: if a frame field `a` (self-adjoint,
`W = e^{i a}`) and a twist `z` (complex) obey, on the links with a site in `S`,
`‖a‖ ≤ (η/ℓ) r₀`, `η ‖∇^η a‖ ≤ (η/ℓ)² r₀`, `η³ ‖d₁⋆ d₁ a‖ ≤ (η/ℓ)³ r₀` (flat) and
`‖z‖ ≤ (η/ℓ) r₁`, `η ‖∇^η_W z‖ ≤ (η/ℓ)² r₁`, `η³ ‖D_W⋆ D_W z‖ ≤ (η/ℓ)³ r₁` (covariant), the
curl-curls at the links whose staple sites lie in `S`, then
`e^{i b} = e^{i z} e^{i a}` and `b` obeys the flat bounds with `C (r₀ + r₁)`, the gradient on cells
with both sites in `S`, the curl-curl at links whose staple sites lie in `S`. Here `a = η A`,
`z = η Ad_u A′`, `m = ℓ/η`, and `curlAdjointCurl e W η` is `D_W⋆ D_W` at spacing `η` for fields in
the units `η A`. Only first differences of `a, z` and the BCH defect enter the curl-curl: the
defect `n(a, z)` costs `‖∇n‖ = O(r₀ r₁ m⁻³)` (`exists_norm_localLog_exp_mul_exp_sub_sub_le`), and
`‖d₁⋆ d₁ n‖ ≤ 4 d ‖∇n‖` (`norm_covariantCurlAdjoint_one_le`); the covariant and the flat
curl-curl differ by `O(r₀ r₁ m⁻³)` (`norm_covariantCurlAdjoint_sub_covariantCurlAdjoint_one_le`).

This is the frame form of the stability claim of CMP 99b p. 396–397; the class statement, in
the gauge of (3.35), is `twistedField_regularJet`. rs17 §53 has `C_d = 2^{16}(d + 1)` for the
explicit logarithm series; here `C` comes from the analytic local logarithm (the source's `O(1)`).
The complex twist is allowed. -/
theorem regularTwist_log_jet_bounds :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ {X : Type*} [AddCommGroup X] (e : ι → X) {η ℓ r₀ r₁ : ℝ}, 0 < η →
      η ≤ ℓ → 0 ≤ r₀ → 0 ≤ r₁ → r₀ ≤ ρ → r₁ ≤ ρ → ∀ {S : Set X}
      (a : LatticeLink X ι → selfAdjoint A) (z : LatticeLink X ι → A),
      (∀ l : LatticeLink X ι, l.site ∈ S → ‖a l‖ ≤ η / ℓ * r₀) →
      (∀ ν (l : LatticeLink X ι), l.site ∈ S →
        η * ‖latticeGrad e η (fun l ↦ (a l : A)) ν l‖ ≤ (η / ℓ) ^ 2 * r₀) →
      (∀ l : LatticeLink X ι, (∀ ν, l.site ∈ S ∧ l.site + e l.dir ∈ S ∧ l.site + e ν ∈ S ∧
          l.site - e ν ∈ S ∧ l.site + e l.dir - e ν ∈ S) →
        η ^ 3 * ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η (fun l ↦ (a l : A)) l‖ ≤
          (η / ℓ) ^ 3 * r₀) →
      (∀ l : LatticeLink X ι, l.site ∈ S → ‖z l‖ ≤ η / ℓ * r₁) →
      (∀ ν (l : LatticeLink X ι), l.site ∈ S →
        η * ‖covariantGrad e η (fun l ↦ selfAdjoint.expUnitary (a l)) z ν l‖ ≤
          (η / ℓ) ^ 2 * r₁) →
      (∀ l : LatticeLink X ι, (∀ ν, l.site ∈ S ∧ l.site + e l.dir ∈ S ∧ l.site + e ν ∈ S ∧
          l.site - e ν ∈ S ∧ l.site + e l.dir - e ν ∈ S) →
        η ^ 3 * ‖curlAdjointCurl e (fun l ↦ selfAdjoint.expUnitary (a l)) η z l‖ ≤
          (η / ℓ) ^ 3 * r₁) →
      (∀ l : LatticeLink X ι, l.site ∈ S →
        expField (mulChart (fun l ↦ (a l : A)) z) l =
            expField z l * expField (fun l ↦ (a l : A)) l ∧
          ‖mulChart (fun l ↦ (a l : A)) z l‖ ≤ η / ℓ * (C * (r₀ + r₁))) ∧
      (∀ ν (l : LatticeLink X ι), l.site ∈ S → l.site + e ν ∈ S →
        η * ‖latticeGrad e η (mulChart (fun l ↦ (a l : A)) z) ν l‖ ≤
          (η / ℓ) ^ 2 * (C * (r₀ + r₁))) ∧
      ∀ l : LatticeLink X ι, (∀ ν, l.site ∈ S ∧ l.site + e l.dir ∈ S ∧ l.site + e ν ∈ S ∧
          l.site - e ν ∈ S ∧ l.site + e l.dir - e ν ∈ S) →
        η ^ 3 * ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η
          (mulChart (fun l ↦ (a l : A)) z) l‖ ≤
          (η / ℓ) ^ 3 * (C * (r₀ + r₁)) := by
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, -, hB⟩ :=
    NormedSpace.exists_norm_localLog_exp_mul_exp_sub_sub_le A
  refine ⟨min ρB 1, lt_min hρB one_pos, 30 * (Fintype.card ι + 1) * (1 + CB), by positivity, ?_⟩
  intro X _ e η ℓ r₀ r₁ hη hηℓ hr₀ hr₁ hr₀ρ hr₁ρ S a z ha hag hac hz hzg hzc
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  set t := η / ℓ with ht
  have ht0 : 0 < t := div_pos hη hℓ
  have ht1 : t ≤ 1 := (div_le_one hℓ).2 hηℓ
  have hr₀1 : r₀ ≤ 1 := hr₀ρ.trans (min_le_right _ _)
  have hr₁1 : r₁ ≤ 1 := hr₁ρ.trans (min_le_right _ _)
  have htr₀ : t * r₀ ≤ r₀ := mul_le_of_le_one_left hr₀ ht1
  have htr₁ : t * r₁ ≤ r₁ := mul_le_of_le_one_left hr₁ ht1
  set ac : LatticeLink X ι → A := fun l ↦ (a l : A) with hac_def
  set W : LatticeLink X ι → unitary A := fun l ↦ selfAdjoint.expUnitary (a l) with hW_def
  set b := mulChart ac z with hb_def
  -- the hypotheses at unit spacing
  have na (l : LatticeLink X ι) (hl : l.site ∈ S) : ‖ac l‖ ≤ t * r₀ := ha l hl
  have ga (ν : ι) (l : LatticeLink X ι) (hl : l.site ∈ S) :
      ‖ac ⟨l.site + e ν, l.dir⟩ - ac l‖ ≤ t ^ 2 * r₀ := by
    rw [← mul_norm_latticeGrad e hη]
    exact hag ν l hl
  have nz (l : LatticeLink X ι) (hl : l.site ∈ S) : ‖z l‖ ≤ t * r₁ := hz l hl
  have cz (ν : ι) (l : LatticeLink X ι) (hl : l.site ∈ S) :
      ‖unitaryConj (W ⟨l.site, ν⟩) (z ⟨l.site + e ν, l.dir⟩) - z l‖ ≤ t ^ 2 * r₁ := by
    rw [← mul_norm_covariantGrad e hη]
    exact hzg ν l hl
  have sa (l : LatticeLink X ι) (hl : l.site ∈ S) : ‖I • ac l‖ ≤ ρB := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (na l hl).trans (htr₀.trans (hr₀ρ.trans (min_le_left _ _)))
  have sz (l : LatticeLink X ι) (hl : l.site ∈ S) : ‖I • z l‖ ≤ ρB := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (nz l hl).trans (htr₁.trans (hr₁ρ.trans (min_le_left _ _)))
  -- the background
  have nW (l : LatticeLink X ι) (hl : l.site ∈ S) : ‖(W l : A) - 1‖ ≤ t * r₀ :=
    (Unitary.norm_expUnitary_sub_one_le (a l)).trans (na l hl)
  have gW (ν : ι) (l : LatticeLink X ι) (hl : l.site ∈ S) (hl₂ : l.site + e ν ∈ S) :
      ‖(W ⟨l.site + e ν, l.dir⟩ : A) - W l‖ ≤ 3 * (t ^ 2 * r₀) := by
    have h := norm_exp_sub_exp_le (I • ac l) (I • ac ⟨l.site + e ν, l.dir⟩)
    rw [← smul_sub] at h
    simp only [norm_smul, Complex.norm_I, one_mul] at h
    have hm : max ‖ac l‖ ‖ac ⟨l.site + e ν, l.dir⟩‖ ≤ 1 :=
      max_le ((na l hl).trans (htr₀.trans hr₀1))
        ((na ⟨l.site + e ν, l.dir⟩ hl₂).trans (htr₀.trans hr₀1))
    have he : Real.exp (max ‖ac l‖ ‖ac ⟨l.site + e ν, l.dir⟩‖) ≤ 3 :=
      (Real.exp_le_exp.2 hm).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    simp only [W, selfAdjoint.expUnitary_coe]
    exact h.trans (mul_le_mul he (ga ν l hl) (norm_nonneg _) (by norm_num))
  -- the flat gradient of the twist
  have fz (ν : ι) (l : LatticeLink X ι) (hl : l.site ∈ S) (hl₂ : l.site + e ν ∈ S) :
      ‖z ⟨l.site + e ν, l.dir⟩ - z l‖ ≤ t ^ 2 * r₁ + 2 * (t * r₀) * (t * r₁) := by
    have e₀ : z ⟨l.site + e ν, l.dir⟩ - z l =
        (unitaryConj (W ⟨l.site, ν⟩) (z ⟨l.site + e ν, l.dir⟩) - z l) -
          (unitaryConj (W ⟨l.site, ν⟩) (z ⟨l.site + e ν, l.dir⟩) - z ⟨l.site + e ν, l.dir⟩) := by
      abel
    rw [e₀]
    refine (norm_sub_le _ _).trans (add_le_add (cz ν l hl) ?_)
    refine (norm_unitaryConj_sub_le _ _).trans ?_
    have := mul_le_mul (nW ⟨l.site, ν⟩ hl) (nz ⟨l.site + e ν, l.dir⟩ hl₂) (norm_nonneg _)
      (by positivity)
    linarith
  -- the BCH defect `n = b - z - a`
  have hn (l : LatticeLink X ι) : b l - z l - ac l =
      -(I • (localLog ℂ A (exp (I • z l) * exp (I • ac l)) - I • z l - I • ac l)) := by
    simp only [b, mulChart, smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    abel
  have hbsplit : b = ac + z + fun l ↦ b l - z l - ac l := by
    funext l
    simp only [Pi.add_apply]
    abel
  have nn (l : LatticeLink X ι) (hl : l.site ∈ S) :
      ‖b l - z l - ac l‖ ≤ CB * (t * r₁) * (t * r₀) := by
    have h := (hB _ _ (sz l hl) (sa l hl)).2.2.1
    simp only [norm_smul, Complex.norm_I, one_mul] at h
    rw [hn, norm_neg, norm_smul, Complex.norm_I, one_mul]
    refine h.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (nz l hl) (na l hl) (norm_nonneg _)
      (by positivity)) hCB
  have gn (ν : ι) (l : LatticeLink X ι) (hl : l.site ∈ S) (hl₂ : l.site + e ν ∈ S) :
      ‖(b ⟨l.site + e ν, l.dir⟩ - z ⟨l.site + e ν, l.dir⟩ - ac ⟨l.site + e ν, l.dir⟩) -
        (b l - z l - ac l)‖ ≤ 4 * CB * (t ^ 3 * (r₀ * r₁)) := by
    rw [hn, hn, neg_sub_neg, ← smul_sub, norm_smul, Complex.norm_I, one_mul, norm_sub_rev]
    have h := (hB _ _ (sz ⟨l.site + e ν, l.dir⟩ hl₂) (sa ⟨l.site + e ν, l.dir⟩ hl₂)).2.2.2 _ _
      (sz l hl) (sa l hl)
    rw [← smul_sub, ← smul_sub] at h
    simp only [norm_smul, Complex.norm_I, one_mul] at h
    refine h.trans ?_
    have h₁ := mul_le_mul (na ⟨l.site + e ν, l.dir⟩ hl₂) (fz ν l hl hl₂) (norm_nonneg _)
      (by positivity)
    have h₂ := mul_le_mul (nz l hl) (ga ν l hl) (norm_nonneg _) (by positivity)
    have hP : 0 ≤ t ^ 3 * (r₀ * r₁) := by positivity
    have h₃ : t * r₀ * (t ^ 2 * r₁ + 2 * (t * r₀) * (t * r₁)) + t * r₁ * (t ^ 2 * r₀) ≤
        4 * (t ^ 3 * (r₀ * r₁)) := by
      linarith [mul_le_mul_of_nonneg_left hr₀1 hP]
    calc _ ≤ CB * (t * r₀ * (t ^ 2 * r₁ + 2 * (t * r₀) * (t * r₁)) + t * r₁ * (t ^ 2 * r₀)) :=
          mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hCB
      _ ≤ CB * (4 * (t ^ 3 * (r₀ * r₁))) := mul_le_mul_of_nonneg_left h₃ hCB
      _ = 4 * CB * (t ^ 3 * (r₀ * r₁)) := by ring
  -- the constants
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set C : ℝ := 30 * (d + 1) * (1 + CB) with hC
  have hdC : 0 ≤ d * CB := mul_nonneg hd0 hCB
  have hC₁ : 1 + CB ≤ C := by linarith
  have hC₂ : 3 + 4 * CB ≤ C := by linarith
  have hC₃ : 1 + d * (28 + 16 * CB) ≤ C := by linarith
  have hσ : 0 ≤ r₀ + r₁ := add_nonneg hr₀ hr₁
  refine ⟨fun l hl ↦ ⟨?_, ?_⟩, fun ν l hl hl₂ ↦ ?_, fun l hS ↦ ?_⟩
  · obtain ⟨-, h2, -⟩ := hB _ _ (sz l hl) (sa l hl)
    exact Units.ext (by simp only [coe_expField, Units.val_mul]; exact exp_I_smul_mulChart h2)
  · have e₀ : b l = ac l + z l + (b l - z l - ac l) := by abel
    rw [e₀]
    have h₁ := mul_le_mul_of_nonneg_left (htr₁.trans hr₁1)
      (by positivity : 0 ≤ CB * (t * r₀))
    calc _ ≤ ‖ac l‖ + ‖z l‖ + ‖b l - z l - ac l‖ := norm_add₃_le
      _ ≤ t * r₀ + t * r₁ + CB * (t * r₁) * (t * r₀) := by
          gcongr
          exacts [na l hl, nz l hl, nn l hl]
      _ ≤ (1 + CB) * (t * (r₀ + r₁)) := by
          linarith [mul_nonneg hCB (mul_nonneg ht0.le hr₁)]
      _ ≤ C * (t * (r₀ + r₁)) := mul_le_mul_of_nonneg_right hC₁ (by positivity)
      _ = t * (C * (r₀ + r₁)) := by ring
  · rw [mul_norm_latticeGrad e hη]
    set l₂ : LatticeLink X ι := ⟨l.site + e ν, l.dir⟩
    have e₀ : b l₂ - b l = (ac l₂ - ac l) + (z l₂ - z l) +
        ((b l₂ - z l₂ - ac l₂) - (b l - z l - ac l)) := by abel
    rw [e₀]
    have h₁ : t ^ 2 * r₀ * r₁ ≤ t ^ 2 * r₁ := by
      linarith [mul_le_mul_of_nonneg_left hr₀1 (by positivity : 0 ≤ t ^ 2 * r₁)]
    have h₂ : t ^ 3 * (r₀ * r₁) ≤ t ^ 2 * r₀ := by
      linarith [mul_le_mul_of_nonneg_left (htr₁.trans hr₁1) (by positivity : 0 ≤ t ^ 2 * r₀)]
    calc _ ≤ ‖ac l₂ - ac l‖ + ‖z l₂ - z l‖ + ‖(b l₂ - z l₂ - ac l₂) - (b l - z l - ac l)‖ :=
          norm_add₃_le
      _ ≤ t ^ 2 * r₀ + (t ^ 2 * r₁ + 2 * (t * r₀) * (t * r₁)) +
          4 * CB * (t ^ 3 * (r₀ * r₁)) := by
          gcongr
          exacts [ga ν l hl, fz ν l hl hl₂, gn ν l hl hl₂]
      _ ≤ (3 + 4 * CB) * (t ^ 2 * (r₀ + r₁)) := by
          linarith [mul_le_mul_of_nonneg_left h₂ hCB, mul_nonneg hCB (by positivity :
            0 ≤ t ^ 2 * r₁), (by positivity : 0 ≤ t ^ 2 * r₀)]
      _ ≤ C * (t ^ 2 * (r₀ + r₁)) := mul_le_mul_of_nonneg_right hC₂ (by positivity)
      _ = t ^ 2 * (C * (r₀ + r₁)) := by ring
  · obtain ⟨hx, -, -, -, -⟩ := hS l.dir
    rw [pow_three_mul_norm_curlAdjointCurl e hη, hbsplit]
    simp only [map_add, Pi.add_apply]
    have T₁ : ‖covariantCurlAdjoint e (1 : LatticeLink X ι → unitary A)
        (covariantExtCurl e (1 : LatticeLink X ι → unitary A) ac) l‖ ≤ t ^ 3 * r₀ := by
      rw [← pow_three_mul_norm_curlAdjointCurl e hη]
      exact hac l hS
    have T₂w : ‖covariantCurlAdjoint e W (covariantExtCurl e W z) l‖ ≤ t ^ 3 * r₁ := by
      rw [← pow_three_mul_norm_curlAdjointCurl e hη]
      exact hzc l hS
    have T₂d := norm_covariantCurlAdjoint_sub_covariantCurlAdjoint_one_le e W nW gW nz fz
      (fun ν l' hl' ↦ cz ν l' hl') l hS
    have T₂ : ‖covariantCurlAdjoint e (1 : LatticeLink X ι → unitary A)
        (covariantExtCurl e (1 : LatticeLink X ι → unitary A) z) l‖ ≤ t ^ 3 * r₁ +
        d * (4 * (t * r₀) * (t ^ 2 * r₁) + 4 * (3 * (t ^ 2 * r₀) * (t * r₁) +
          t * r₀ * (t ^ 2 * r₁ + 2 * (t * r₀) * (t * r₁)))) := by
      refine (norm_le_norm_add_norm_sub' _
        (covariantCurlAdjoint e W (covariantExtCurl e W z) l)).trans ?_
      rw [norm_sub_rev]
      exact add_le_add T₂w T₂d
    have T₃ := norm_covariantCurlAdjoint_one_le e (h := fun l ↦ b l - z l - ac l)
      (g := 4 * CB * (t ^ 3 * (r₀ * r₁))) gn l hS
    have hP0 : 0 ≤ t ^ 3 * (r₀ * r₁) := by positivity
    have hQ : 4 * (t * r₀) * (t ^ 2 * r₁) + 4 * (3 * (t ^ 2 * r₀) * (t * r₁) +
        t * r₀ * (t ^ 2 * r₁ + 2 * (t * r₀) * (t * r₁))) ≤ 28 * (t ^ 3 * (r₀ * r₁)) := by
      linarith [mul_le_mul_of_nonneg_left hr₀1 hP0]
    have hPσ : t ^ 3 * (r₀ * r₁) ≤ t ^ 3 * (r₀ + r₁) := by
      linarith [mul_le_mul_of_nonneg_left hr₁1 (by positivity : 0 ≤ t ^ 3 * r₀),
        (by positivity : 0 ≤ t ^ 3 * r₁)]
    have hT := norm_add₃_le.trans (add_le_add (add_le_add T₁ (T₂.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hQ hd0)))) T₃)
    refine hT.trans ?_
    have hσ3 : 0 ≤ t ^ 3 * (r₀ + r₁) := by positivity
    linarith [mul_le_mul_of_nonneg_left hPσ hd0,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPσ hCB) hd0,
      mul_le_mul_of_nonneg_right hC₃ hσ3]

attribute [local instance 100] LieRing.ofAssociativeRing in
variable (ι A) in
/-- **The stability of the regularity class of CMP 99b p. 396–397 under twists**, on one class
cube (a set of sites `S`, in the stencil convention: values and gradients on the links with a site
in `S`, curl-curls at the links whose staple sites lie in `S`). There are `ρ > 0` and `C`,
depending on `A` and `d = card ι` only, such that for `0 < η ≤ ℓ` (`ℓ = L^j η`) and
`0 ≤ r₀, r₁ ≤ ρ`: if `U` is `G`-valued with a gauge `u` on `S` in which `U^u = e^{i η Y}` with
`|Y| ≤ r₀/ℓ`, `|∇^η Y| ≤ r₀/ℓ²`, `|∂^η⋆ ∂^η Y| ≤ r₀/ℓ³` ((3.35)–(3.36), `r₀ = O(1) M α₀`), and the
twist `A′` obeys `|A′| ≤ r₁/ℓ`, `|∇^η_U A′| ≤ r₁/ℓ²`, `|D^η_U⋆ D^η_U A′| ≤ r₁/ℓ³` ((3.37)–(3.38),
`r₁ = α₁`), then in the same gauge `(U′U)^u = e^{i η B}` (`twistedField`) with `B` obeying
(3.35)–(3.36) with `C (r₀ + r₁)`: `α₀` is replaced by `O(1)(α₀ + α₁)`. Bałaban states this and
defers the proof ("we will prove in another paper"); rs17 §53 reconstructs it. The complex
twist `A′` is allowed, and the bounds are non-strict (with strict hypotheses on a nonempty cube,
`r₀ + r₁ > 0` and `C + 1` gives the strict ones). Proof: the frame form
`regularTwist_log_jet_bounds` at `a = η Y`, `z = η R(u) A′` (`gaugeTransform_twistedField`,
`covariantGrad_gaugeTransform`, `curlAdjointCurl_gaugeTransform`).

`B` is `𝔤^c`-valued (the last conjunct): for every closed complex Lie subalgebra `𝔤c` (commutator
bracket) invariant under conjugation by the gauge `u`, `Y, A′ ∈ 𝔤c` on the cube give `B ∈ 𝔤c`, by
the membership half of the Baker–Campbell–Hausdorff theorem
(`NormedSpace.exists_localLog_exp_mul_exp_mem`, radius uniform in `𝔤c`). The complexified Lie
algebra `Unitary.complexLieAlgebra G hG` of a closed `G ⊆ U(A)` is one, for a `G`-valued gauge
(`Unitary.isClosed_complexLieAlgebra`, `Unitary.mul_mul_star_mem_complexLieAlgebra`); witnesses:
`𝔤c = ⊤` for `U(A)` (`Unitary.complexLieAlgebra_top`), `twistedField_regularJet_traceless` for
`SU(n)`. -/
theorem twistedField_regularJet :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ {X : Type*} [AddCommGroup X] (e : ι → X) {η ℓ r₀ r₁ : ℝ}, 0 < η →
      η ≤ ℓ → 0 ≤ r₀ → 0 ≤ r₁ → r₀ ≤ ρ → r₁ ≤ ρ → ∀ {S : Set X}
      (U : LatticeLink X ι → unitary A) (u : X → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
      (A' : LatticeLink X ι → A),
      (∀ l : LatticeLink X ι, l.site ∈ S →
        gaugeTransform LatticeLink.site (LatticeLink.target e) u U l =
          selfAdjoint.expUnitary (η • Y l) ∧ ‖Y l‖ ≤ r₀ / ℓ) →
      (∀ ν (l : LatticeLink X ι), l.site ∈ S →
        ‖latticeGrad e η (fun l ↦ (Y l : A)) ν l‖ ≤ r₀ / ℓ ^ 2) →
      (∀ l : LatticeLink X ι, (∀ ν, l.site ∈ S ∧ l.site + e l.dir ∈ S ∧ l.site + e ν ∈ S ∧
          l.site - e ν ∈ S ∧ l.site + e l.dir - e ν ∈ S) →
        ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η (fun l ↦ η • (Y l : A)) l‖ ≤
          r₀ / ℓ ^ 3) →
      (∀ l : LatticeLink X ι, l.site ∈ S → ‖A' l‖ ≤ r₁ / ℓ) →
      (∀ ν (l : LatticeLink X ι), l.site ∈ S → ‖covariantGrad e η U A' ν l‖ ≤ r₁ / ℓ ^ 2) →
      (∀ l : LatticeLink X ι, (∀ ν, l.site ∈ S ∧ l.site + e l.dir ∈ S ∧ l.site + e ν ∈ S ∧
          l.site - e ν ∈ S ∧ l.site + e l.dir - e ν ∈ S) →
        ‖curlAdjointCurl e U η (fun l ↦ η • A' l) l‖ ≤ r₁ / ℓ ^ 3) →
      ∃ B : LatticeLink X ι → A,
        (∀ l : LatticeLink X ι, l.site ∈ S →
          gaugeTransform LatticeLink.site (LatticeLink.target e) (Unitary.toUnits ∘ u)
              (twistedField η A' U) l = expField (fun l ↦ η • B l) l ∧
            ‖B l‖ ≤ C * (r₀ + r₁) / ℓ) ∧
        (∀ ν (l : LatticeLink X ι), l.site ∈ S → l.site + e ν ∈ S →
          ‖latticeGrad e η B ν l‖ ≤ C * (r₀ + r₁) / ℓ ^ 2) ∧
        (∀ l : LatticeLink X ι, (∀ ν, l.site ∈ S ∧ l.site + e l.dir ∈ S ∧ l.site + e ν ∈ S ∧
            l.site - e ν ∈ S ∧ l.site + e l.dir - e ν ∈ S) →
          ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η (fun l ↦ η • B l) l‖ ≤
            C * (r₀ + r₁) / ℓ ^ 3) ∧
        ∀ 𝔤c : LieSubalgebra ℂ A, IsClosed (𝔤c : Set A) →
          (∀ x, ∀ a ∈ 𝔤c, (u x : A) * a * star (u x : A) ∈ 𝔤c) →
          ∀ l : LatticeLink X ι, l.site ∈ S → (Y l : A) ∈ 𝔤c → A' l ∈ 𝔤c → B l ∈ 𝔤c := by
  obtain ⟨ρ, hρ, C, hC, hJ⟩ := regularTwist_log_jet_bounds ι A
  obtain ⟨ρL, hρL, hL⟩ : ∃ ρL > 0, ∀ {𝔥 : LieSubalgebra ℂ A}, IsClosed (𝔥 : Set A) →
      ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, ‖x‖ < ρL → ‖y‖ < ρL →
        NormedSpace.localLog ℂ A (NormedSpace.exp y * NormedSpace.exp x) ∈ 𝔥 := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact ⟨1, one_pos, fun {𝔥} _ _ _ _ _ _ _ ↦ by convert 𝔥.zero_mem⟩
    · exact NormedSpace.exists_localLog_exp_mul_exp_mem
  refine ⟨min ρ (ρL / 2), lt_min hρ (by positivity), C, hC, ?_⟩
  intro X _ e η ℓ r₀ r₁ hη hηℓ hr₀ hr₁ hr₀ρ' hr₁ρ' S U u Y A' hU hYg hYc hA hAg hAc
  have hr₀ρ : r₀ ≤ ρ := hr₀ρ'.trans (min_le_left _ _)
  have hr₁ρ : r₁ ≤ ρ := hr₁ρ'.trans (min_le_left _ _)
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  set a : LatticeLink X ι → selfAdjoint A := fun l ↦ η • Y l with ha_def
  set z : LatticeLink X ι → A := frameConjC u fun l ↦ (η : ℂ) • A' l with hz_def
  set W : LatticeLink X ι → unitary A := fun l ↦ selfAdjoint.expUnitary (a l) with hW_def
  set V := gaugeTransform LatticeLink.site (LatticeLink.target e) u U with hV_def
  have hWV (l : LatticeLink X ι) (hl : l.site ∈ S) : W l = V l := (hU l hl).1.symm
  have hac : (fun l ↦ (a l : A)) = fun l ↦ η • (Y l : A) := rfl
  have hzη : z = frameConjC u fun l ↦ η • A' l := by
    simp only [hz_def, Complex.coe_smul]
  have hη3 : 0 < η ^ 3 := by positivity
  have hlg (Z : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
      latticeGrad e η (fun l ↦ η • Z l) ν l = η • latticeGrad e η Z ν l := by
    simp only [latticeGrad_apply, smul_sub, smul_comm η η⁻¹]
  have hcg (ν : ι) (l : LatticeLink X ι) :
      covariantGrad e η U (fun l ↦ η • A' l) ν l = η • covariantGrad e η U A' ν l := by
    simp only [covariantGrad_apply, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm η η⁻¹]
  obtain ⟨h₁, h₂, h₃⟩ := hJ e hη hηℓ hr₀ hr₁ hr₀ρ hr₁ρ (S := S) a z
    (fun l hl ↦ by
      change ‖η • (Y l : A)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hη.le]
      calc η * ‖Y l‖ ≤ η * (r₀ / ℓ) := mul_le_mul_of_nonneg_left (hU l hl).2 hη.le
        _ = η / ℓ * r₀ := by ring)
    (fun ν l hl ↦ by
      rw [hac, hlg, norm_smul, Real.norm_of_nonneg hη.le]
      calc η * (η * ‖latticeGrad e η (fun l ↦ (Y l : A)) ν l‖) ≤ η * (η * (r₀ / ℓ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hYg ν l hl) hη.le) hη.le
        _ = (η / ℓ) ^ 2 * r₀ := by field_simp)
    (fun l hl ↦ by
      rw [hac]
      calc η ^ 3 * ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η
            (fun l ↦ η • (Y l : A)) l‖
          ≤ η ^ 3 * (r₀ / ℓ ^ 3) :=
            mul_le_mul_of_nonneg_left (hYc l hl) hη3.le
        _ = (η / ℓ) ^ 3 * r₀ := by field_simp)
    (fun l hl ↦ by
      rw [hzη, frameConjC_apply, norm_unitaryConj_apply, norm_smul, Real.norm_of_nonneg hη.le]
      calc η * ‖A' l‖ ≤ η * (r₁ / ℓ) := mul_le_mul_of_nonneg_left (hA l hl) hη.le
        _ = η / ℓ * r₁ := by ring)
    (fun ν l hl ↦ by
      have e₀ : covariantGrad e η W z ν l = covariantGrad e η V z ν l := by
        simp only [covariantGrad_apply, hWV ⟨l.site, ν⟩ hl]
      rw [e₀, hzη, hV_def, covariantGrad_gaugeTransform, norm_unitaryConj_apply, hcg, norm_smul,
        Real.norm_of_nonneg hη.le]
      calc η * (η * ‖covariantGrad e η U A' ν l‖) ≤ η * (η * (r₁ / ℓ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAg ν l hl) hη.le) hη.le
        _ = (η / ℓ) ^ 2 * r₁ := by field_simp)
    (fun l hl ↦ by
      have e₀ : curlAdjointCurl e W η z l = curlAdjointCurl e V η z l :=
        curlAdjointCurl_congr_background e hWV η z l fun ν ↦ ⟨(hl ν).1, (hl ν).2.2.2.1⟩
      rw [e₀, hzη, hV_def, curlAdjointCurl_gaugeTransform, norm_unitaryConj_apply]
      calc η ^ 3 * ‖curlAdjointCurl e U η (fun l ↦ η • A' l) l‖ ≤ η ^ 3 * (r₁ / ℓ ^ 3) :=
            mul_le_mul_of_nonneg_left (hAc l hl) hη3.le
        _ = (η / ℓ) ^ 3 * r₁ := by field_simp)
  set b := mulChart (fun l ↦ (a l : A)) z with hb
  have hBb : (fun l ↦ η • (η⁻¹ • b l)) = b := by
    funext l
    rw [smul_smul, mul_inv_cancel₀ hη.ne', one_smul]
  refine ⟨fun l ↦ η⁻¹ • b l, fun l hl ↦ ⟨?_, ?_⟩, fun ν l hl hl₂ ↦ ?_, fun l hl ↦ ?_, ?_⟩
  · rw [hBb, (h₁ l hl).1, gaugeTransform_twistedField, ← hz_def, ← hV_def, ← hWV l hl]
    congr 1
    ext
    simp [W, coe_expField, selfAdjoint.expUnitary_coe]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hη.le]
    calc η⁻¹ * ‖b l‖ ≤ η⁻¹ * (η / ℓ * (C * (r₀ + r₁))) :=
          mul_le_mul_of_nonneg_left (h₁ l hl).2 (inv_nonneg.2 hη.le)
      _ = C * (r₀ + r₁) / ℓ := by field_simp
  · have h := h₂ ν l hl hl₂
    have e₀ : latticeGrad e η (fun l ↦ η⁻¹ • b l) ν l = η⁻¹ • latticeGrad e η b ν l := by
      simp only [latticeGrad_apply, smul_sub]
    rw [e₀, norm_smul, norm_inv, Real.norm_of_nonneg hη.le]
    calc η⁻¹ * ‖latticeGrad e η b ν l‖ = (η ^ 2)⁻¹ * (η * ‖latticeGrad e η b ν l‖) := by
          field_simp
      _ ≤ (η ^ 2)⁻¹ * ((η / ℓ) ^ 2 * (C * (r₀ + r₁))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = C * (r₀ + r₁) / ℓ ^ 2 := by field_simp
  · rw [hBb]
    have h := h₃ l hl
    calc ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η b l‖
        = (η ^ 3)⁻¹ * (η ^ 3 * ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η b l‖) := by
          field_simp
      _ ≤ (η ^ 3)⁻¹ * ((η / ℓ) ^ 3 * (C * (r₀ + r₁))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = C * (r₀ + r₁) / ℓ ^ 3 := by field_simp
  · intro 𝔤c hcl hAd l hl hY hA'
    have hℓ : 0 < ℓ := hη.trans_le hηℓ
    have hη1 : η / ℓ ≤ 1 := (div_le_one hℓ).2 hηℓ
    have hρ₀ : r₀ < ρL := by linarith [hr₀ρ'.trans (min_le_right _ _)]
    have hρ₁ : r₁ < ρL := by linarith [hr₁ρ'.trans (min_le_right _ _)]
    have hz𝔤 : z l ∈ 𝔤c := by
      rw [hzη, frameConjC_apply, unitaryConj_apply]
      exact hAd _ _ (𝔤c.toSubmodule.smul_of_tower_mem η hA')
    have ha𝔤 : (a l : A) ∈ 𝔤c := 𝔤c.toSubmodule.smul_of_tower_mem η hY
    have hna : ‖Complex.I • (a l : A)‖ < ρL := by
      rw [norm_smul, Complex.norm_I, one_mul]
      change ‖η • (Y l : A)‖ < ρL
      rw [norm_smul, Real.norm_of_nonneg hη.le]
      calc η * ‖Y l‖ ≤ η * (r₀ / ℓ) := mul_le_mul_of_nonneg_left (hU l hl).2 hη.le
        _ = η / ℓ * r₀ := by ring
        _ ≤ r₀ := mul_le_of_le_one_left hr₀ hη1
        _ < ρL := hρ₀
    have hnz : ‖Complex.I • z l‖ < ρL := by
      rw [norm_smul, Complex.norm_I, one_mul, hzη, frameConjC_apply, norm_unitaryConj_apply,
        norm_smul, Real.norm_of_nonneg hη.le]
      calc η * ‖A' l‖ ≤ η * (r₁ / ℓ) := mul_le_mul_of_nonneg_left (hA l hl) hη.le
        _ = η / ℓ * r₁ := by ring
        _ ≤ r₁ := mul_le_of_le_one_left hr₁ hη1
        _ < ρL := hρ₁
    have hb𝔤 : b l ∈ 𝔤c := by
      rw [hb]
      exact 𝔤c.neg_mem (𝔤c.smul_mem _ (hL hcl _ (𝔤c.smul_mem _ ha𝔤) _
        (𝔤c.smul_mem _ hz𝔤) hna hnz))
    exact 𝔤c.toSubmodule.smul_of_tower_mem η⁻¹ hb𝔤

end Jet

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The `𝔤^c` hypotheses of `twistedField_regularJet` for `SU(n)`**: the traceless matrices
`𝔰𝔩(n, ℂ)` (`LieAlgebra.SpecialLinear.sl n ℂ`) are closed and invariant under conjugation by
every unitary. For `U(A)` they hold for `𝔤c = ⊤`. -/
theorem twistedField_regularJet_traceless :
    IsClosed (LieAlgebra.SpecialLinear.sl n ℂ : Set (Matrix n n ℂ)) ∧
      ∀ u : unitary (Matrix n n ℂ), ∀ a ∈ LieAlgebra.SpecialLinear.sl n ℂ,
        (u : Matrix n n ℂ) * a * star (u : Matrix n n ℂ) ∈ LieAlgebra.SpecialLinear.sl n ℂ := by
  refine ⟨Submodule.closed_of_finiteDimensional (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule,
    fun u a ha ↦ ?_⟩
  · change a ∈ LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ) at ha
    change _ ∈ LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ)
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply] at ha ⊢
    rw [Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem u.prop, one_mul, ha]

end SpecialUnitary

/-! ### The current of a real field with small logarithmic jets -/

section Current

variable [AddCommGroup X] [Fintype ι] [LinearOrder ι] (e : ι → X) (proj : A →L[ℂ] A)

omit [AddCommGroup X] [Fintype ι] [LinearOrder ι] in
/-- On a self-adjoint field `Y`, the exponential field is the unitary field `e^{i Y}`. -/
theorem expField_coe_selfAdjoint (Y : LatticeLink X ι → selfAdjoint A) :
    expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ (1 : LatticeLink X ι → unitary A)) =
      Unitary.toUnits ∘ fun l ↦ selfAdjoint.expUnitary (Y l) := by
  funext l
  ext
  simp [coe_expField, selfAdjoint.expUnitary_coe]

/-- **The current of a real field with small jets** (rs17 (53.10a), (53.8)–(53.10)): for
`0 < η ≤ ℓ`, `R ∈ [0, 1]`, a projection `π` commuting with the adjoint action and fixing the
self-adjoint field `Y` on the links with a site in `S`, if there `‖Y‖ ≤ (η/ℓ) R` and
`η ‖∇^η Y‖ ≤ (η/ℓ)² R`, and at a link `l` whose staple sites lie in `S`
`η³ ‖d₁⋆ d₁ Y‖ ≤ (η/ℓ)³ R`, then the current of `e^{i Y}` at spacing `η` obeys
`ℓ³ ‖J - d₁⋆ d₁ Y‖ ≤ C_F R²` and `ℓ³ ‖J‖ ≤ R + C_F R²`, `C_F = 2 (d - 1) ‖π‖ (37 + 32 e⁴/3)`:
`norm_currentRemainder_le_scaled` at the flat background (no staple defect). For the logarithm
`Y = b` of a twisted frame (`regularTwist_log_jet_bounds`) this is the current clause of the
class at `R = C (r₀ + r₁)`; the frame is removed by `norm_current_le_of_local_log_jet`. -/
theorem current_le_of_local_log_jet
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Y : LatticeLink X ι → selfAdjoint A)
    (l : LatticeLink X ι) {S : Set X}
    (hS : ∀ ν, l.site ∈ S ∧ l.site + e l.dir ∈ S ∧ l.site + e ν ∈ S ∧ l.site - e ν ∈ S ∧
      l.site + e l.dir - e ν ∈ S)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ S → proj (Y l') = Y l')
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hY : ∀ l' : LatticeLink X ι, l'.site ∈ S → ‖Y l'‖ ≤ η / ℓ * R)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ S →
      η * ‖latticeGrad e η (fun l ↦ (Y l : A)) ν l'‖ ≤ (η / ℓ) ^ 2 * R)
    (hc : η ^ 3 * ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η (fun l ↦ (Y l : A)) l‖ ≤
      (η / ℓ) ^ 3 * R) :
    ℓ ^ 3 * ‖current e proj η (fun l ↦ selfAdjoint.expUnitary (Y l)) l -
        curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η (fun l ↦ (Y l : A)) l‖ ≤
      2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3) * R ^ 2 ∧
    ℓ ^ 3 * ‖current e proj η (fun l ↦ selfAdjoint.expUnitary (Y l)) l‖ ≤
      R + 2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3) * R ^ 2 := by
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have h := norm_currentRemainder_le_scaled e proj 1 hproj hη hηℓ (fun l ↦ (Y l : A)) l hS hπ
    hR0 hR1 le_rfl zero_le_one hY (fun ν l' hl' ↦ by rw [covariantGrad_one]; exact hg ν l' hl')
    (fun ν b ↦ by simp)
  rw [currentRemainder_unitary, expField_coe_selfAdjoint, current_toUnits, current_one, sub_zero,
    zero_add, ← pow_two] at h
  refine ⟨h, ?_⟩
  have hdd : ℓ ^ 3 * ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η
      (fun l ↦ (Y l : A)) l‖ ≤ R := by
    have e₀ : ℓ ^ 3 * ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η
        (fun l ↦ (Y l : A)) l‖ = (ℓ / η) ^ 3 *
          (η ^ 3 * ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η
            (fun l ↦ (Y l : A)) l‖) := by
      field_simp
    rw [e₀]
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
    field_simp
  have htri := norm_le_norm_add_norm_sub' (current e proj η (fun l ↦
    selfAdjoint.expUnitary (Y l)) l)
    (curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η (fun l ↦ (Y l : A)) l)
  have := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ℓ ^ 3)
  rw [mul_add] at this
  linarith

/-- **The frame is removed** (rs17 §53.4): if in a gauge `u` the configuration is `e^{i Y}` on the
links of the staples through `l`, the bounds of `current_le_of_local_log_jet` hold for the
current of `U` itself (`norm_current_gaugeTransform`). -/
theorem norm_current_le_of_local_log_jet
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    {η ℓ : ℝ} (hη : 0 < η) (hηℓ : η ≤ ℓ) (Y : LatticeLink X ι → selfAdjoint A)
    (l : LatticeLink X ι) {S : Set X}
    (hS : ∀ ν, l.site ∈ S ∧ l.site + e l.dir ∈ S ∧ l.site + e ν ∈ S ∧ l.site - e ν ∈ S ∧
      l.site + e l.dir - e ν ∈ S)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ S → proj (Y l') = Y l')
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hY : ∀ l' : LatticeLink X ι, l'.site ∈ S → ‖Y l'‖ ≤ η / ℓ * R)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ S →
      η * ‖latticeGrad e η (fun l ↦ (Y l : A)) ν l'‖ ≤ (η / ℓ) ^ 2 * R)
    (hc : η ^ 3 * ‖curlAdjointCurl e (1 : LatticeLink X ι → unitary A) η (fun l ↦ (Y l : A)) l‖ ≤
      (η / ℓ) ^ 3 * R)
    (u : X → unitary A) (U : LatticeLink X ι → unitary A)
    (hU : ∀ ν b, ∀ m ∈ pathLinks e l.site (stapleWord l.dir ν b),
      gaugeTransform LatticeLink.site (LatticeLink.target e) u U m =
        selfAdjoint.expUnitary (Y m)) :
    ℓ ^ 3 * ‖current e proj η U l‖ ≤
      R + 2 * (Fintype.card ι - 1) * ‖proj‖ * (37 + 32 * Real.exp 4 / 3) * R ^ 2 := by
  have hJ : current e proj η (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) l =
      current e proj η (fun l ↦ selfAdjoint.expUnitary (Y l)) l := by
    unfold current
    congr 1
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pathHolonomy_congr (hU ν b)]
  rw [← norm_current_gaugeTransform proj η hproj u U l, hJ]
  exact (current_le_of_local_log_jet e proj hproj hη hηℓ Y l hS hπ hR0 hR1 hY hg hc).2

end Current

end LatticeGauge
